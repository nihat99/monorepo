//! Fails when the production code of a crate differs from a pinned upstream baseline.
//!
//! The formal work must not change what ships. This compares every production source file at the
//! working tree with the same file at the baseline revision in `.github/formal-baseline`, after
//! [`normalize`] removed the items that only the formal and fuzz builds compile (items under
//! `cfg(lawful)`, `cfg(test)` and the like), formatting and, by default, doc comments.
//! Visibility changes are not ignored, and are reported apart from other changes.
//!
//! Crates in `.github/formal-production-exempt.toml` are not checked yet. The exemption is a
//! ratchet: a crate whose production code matches the baseline must leave the list.
//!
//!   production-diff                  check; exit 1 on a violation or a stale exemption
//!   production-diff --report         print the changes of every crate; exit 0
//!   production-diff --write-exempt   exempt exactly the crates that differ now
//!   --base <rev>   compare with <rev> instead of the pinned baseline
//!   --docs         compare doc comments too
//!   --list         list every scanned crate with its status

mod normalize;

use normalize::normalize;
use similar::{ChangeTag, TextDiff};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::{Command, exit},
};

const BASELINE: &str = ".github/formal-baseline";
const EXEMPT: &str = ".github/formal-production-exempt.toml";

/// Path components and file names that are not production code: formal modules, fuzz glue, tests
/// and benchmarks, all of which sit behind a formal or test cfg on their `mod` declaration.
const NOT_PRODUCTION_DIRS: &[&str] =
    &["formal", "fuzz", "test", "tests", "benches", "verification"];
const NOT_PRODUCTION_FILES: &[&str] = &[
    "formal.rs",
    "fuzz.rs",
    "test.rs",
    "tests.rs",
    "conformance.rs",
];

fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let output = Command::new("git")
        .current_dir(root)
        .args(args)
        .output()
        .map_err(|err| format!("git {args:?}: {err}"))?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(format!(
            "git {args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

/// The crate directory of a production source file, or `None` if the path is not one.
fn crate_of(path: &str) -> Option<&str> {
    if !path.ends_with(".rs") || path.starts_with('.') {
        return None;
    }
    let (krate, rest) = path.split_once("/src/")?;
    let mut parts = rest.split('/').peekable();
    while let Some(part) = parts.next() {
        if parts.peek().is_some() {
            if NOT_PRODUCTION_DIRS.contains(&part) {
                return None;
            }
        } else if NOT_PRODUCTION_FILES.contains(&part) {
            return None;
        }
    }
    if krate
        .split('/')
        .any(|part| NOT_PRODUCTION_DIRS.contains(&part))
    {
        return None;
    }
    Some(krate)
}

#[derive(Default)]
struct Args {
    report: bool,
    write_exempt: bool,
    docs: bool,
    list: bool,
    base: Option<String>,
}

#[derive(Default)]
struct FileChange {
    /// Changed lines of the normalized file: (removed, added).
    removed: usize,
    added: usize,
    /// The change is gone once visibilities are erased from both sides? Then it is only a
    /// visibility change.
    visibility_only: bool,
    diff: String,
}

fn unified(base: &str, head: &str) -> (FileChange, String) {
    let diff = TextDiff::from_lines(base, head);
    let mut change = FileChange::default();
    for op in diff.iter_all_changes() {
        match op.tag() {
            ChangeTag::Delete => change.removed += 1,
            ChangeTag::Insert => change.added += 1,
            ChangeTag::Equal => {}
        }
    }
    let text = diff
        .unified_diff()
        .context_radius(2)
        .header("baseline", "head")
        .to_string();
    (change, text)
}

fn main() {
    let mut args = Args::default();
    let mut raw = std::env::args().skip(1);
    while let Some(arg) = raw.next() {
        match arg.as_str() {
            "--report" => args.report = true,
            "--write-exempt" => args.write_exempt = true,
            "--docs" => args.docs = true,
            "--list" => args.list = true,
            "--base" => args.base = raw.next(),
            other => {
                eprintln!("unknown argument {other}; see the header of main.rs");
                exit(2);
            }
        }
    }
    match run(&args) {
        Ok(ok) => exit(if ok { 0 } else { 1 }),
        Err(err) => {
            eprintln!("error: {err}");
            exit(2);
        }
    }
}

fn run(args: &Args) -> Result<bool, String> {
    let root = PathBuf::from(
        String::from_utf8_lossy(&git(Path::new("."), &["rev-parse", "--show-toplevel"])?)
            .trim()
            .to_string(),
    );
    let base = match &args.base {
        Some(base) => base.clone(),
        None => fs::read_to_string(root.join(BASELINE))
            .map_err(|err| format!("{BASELINE}: {err}"))?
            .lines()
            .find(|line| !line.trim().is_empty() && !line.starts_with('#'))
            .ok_or_else(|| format!("{BASELINE} names no revision"))?
            .trim()
            .to_string(),
    };
    let commit = format!("{base}^{{commit}}");
    git(&root, &["rev-parse", "--verify", "--quiet", &commit]).map_err(|_| {
        format!("baseline {base} is not in this clone; fetch its history (git fetch --unshallow)")
    })?;

    // Every production file that exists at the baseline or at the working tree.
    let mut paths: BTreeSet<String> = BTreeSet::new();
    for listing in [
        git(&root, &["ls-tree", "-r", "--name-only", &base])?,
        git(
            &root,
            &["ls-files", "--cached", "--others", "--exclude-standard"],
        )?,
    ] {
        for line in String::from_utf8_lossy(&listing).lines() {
            if crate_of(line).is_some() {
                paths.insert(line.to_string());
            }
        }
    }

    // The crates that are scanned, with their number of production files.
    let mut scanned: BTreeMap<&str, usize> = BTreeMap::new();
    for path in &paths {
        *scanned
            .entry(crate_of(path).expect("filtered"))
            .or_default() += 1;
    }

    let mut crates: BTreeMap<String, BTreeMap<String, Result<FileChange, String>>> =
        BTreeMap::new();
    for path in &paths {
        let krate = crate_of(path).expect("filtered").to_string();
        let head = fs::read_to_string(root.join(path)).ok();
        let old = git(&root, &["show", &format!("{base}:{path}")])
            .ok()
            .map(|bytes| String::from_utf8_lossy(&bytes).into_owned());
        if head == old {
            continue;
        }
        let norm = |source: &Option<String>, visibility: bool| match source {
            Some(source) => normalize(source, args.docs, visibility),
            None => Ok(String::new()),
        };
        let result = (|| {
            let (old_norm, head_norm) = (norm(&old, false)?, norm(&head, false)?);
            if old_norm == head_norm {
                return Ok(None);
            }
            let (mut change, diff) = unified(&old_norm, &head_norm);
            change.diff = diff;
            change.visibility_only = norm(&old, true)? == norm(&head, true)?;
            Ok::<_, String>(Some(change))
        })();
        match result {
            Ok(Some(change)) => {
                crates
                    .entry(krate)
                    .or_default()
                    .insert(path.clone(), Ok(change));
            }
            Ok(None) => {}
            Err(err) => {
                crates
                    .entry(krate)
                    .or_default()
                    .insert(path.clone(), Err(err));
            }
        }
    }

    let exempt_text = fs::read_to_string(root.join(EXEMPT)).unwrap_or_default();
    let exempt_table: toml::Table = exempt_text
        .parse()
        .map_err(|err| format!("{EXEMPT}: {err}"))?;
    let list = |key: &str| -> BTreeSet<String> {
        exempt_table
            .get(key)
            .and_then(|value| value.as_array())
            .into_iter()
            .flatten()
            .filter_map(|value| value.as_str().map(str::to_string))
            .collect()
    };
    let exempt_crates = list("crates");
    let exempt_files = list("files");

    if args.write_exempt {
        let mut out = String::from(
            "# Crates whose production code may still differ from the baseline in\n\
             # .github/formal-baseline. Remove a crate once its diff is empty (the check fails if\n\
             # it stays), and never add one: new differences must be gated behind cfg(lawful).\n\
             crates = [\n",
        );
        for krate in crates.keys() {
            out.push_str(&format!("  \"{krate}\",\n"));
        }
        out.push_str(
            "]\n\n# Single files exempt from the check, with a reason as a comment.\nfiles = []\n",
        );
        fs::write(root.join(EXEMPT), out).map_err(|err| err.to_string())?;
        println!("{EXEMPT}: exempting {} crates", crates.len());
        return Ok(true);
    }

    let github = std::env::var_os("GITHUB_ACTIONS").is_some();
    let mut violations = 0usize;
    println!(
        "{:<34} {:>5} {:>6} {:>6}  status",
        "crate", "files", "-lines", "+lines"
    );
    for (krate, files) in &crates {
        let (mut removed, mut added) = (0, 0);
        for change in files.values().flatten() {
            removed += change.removed;
            added += change.added;
        }
        let is_exempt = exempt_crates.contains(krate);
        println!(
            "{krate:<34} {:>5} {removed:>6} {added:>6}  {}",
            files.len(),
            if is_exempt {
                "exempt"
            } else if files.keys().all(|path| exempt_files.contains(path)) {
                "files exempt"
            } else {
                "VIOLATION"
            }
        );
        for (path, change) in files {
            let file_exempt = is_exempt || exempt_files.contains(path);
            match change {
                Err(err) => {
                    println!("  {path}: cannot parse: {err}");
                    if !file_exempt {
                        violations += 1;
                    }
                }
                Ok(change) => {
                    let kind = if change.visibility_only {
                        "visibility change"
                    } else {
                        "production change"
                    };
                    if file_exempt && !args.report {
                        continue;
                    }
                    if !file_exempt {
                        violations += 1;
                        if github {
                            println!(
                                "::error file={path}::{kind} outside cfg(lawful): -{} +{} normalized lines",
                                change.removed, change.added
                            );
                        }
                    }
                    println!("  {path}: {kind} (-{} +{})", change.removed, change.added);
                    if !file_exempt || args.report {
                        for line in change.diff.lines().take(if args.report { 40 } else { 200 }) {
                            println!("    {line}");
                        }
                    }
                }
            }
        }
    }

    let mut stale = 0usize;
    for krate in &exempt_crates {
        if !crates.contains_key(krate) {
            stale += 1;
            println!("STALE: {krate} matches the baseline; remove it from {EXEMPT}");
            if github {
                println!(
                    "::error file={EXEMPT}::{krate} matches the baseline; remove it from the exempt list"
                );
            }
        }
    }
    println!(
        "{} crates differ, {violations} violations, {stale} stale exemptions",
        crates.len()
    );
    let exempt_scanned: Vec<&str> = scanned
        .keys()
        .copied()
        .filter(|krate| exempt_crates.contains(*krate))
        .collect();
    println!(
        "scanned {} crates ({} production files): {} checked, {} exempt ({})",
        scanned.len(),
        scanned.values().sum::<usize>(),
        scanned.len() - exempt_scanned.len(),
        exempt_scanned.len(),
        exempt_scanned.join(", ")
    );
    if args.list {
        for (krate, files) in &scanned {
            let status = if exempt_crates.contains(*krate) {
                "exempt"
            } else {
                "checked"
            };
            println!("  {krate:<36} {files:>4} files  {status}");
        }
    }
    Ok(args.report || (violations == 0 && stale == 0))
}
