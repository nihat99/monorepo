# Formal verification

Each target proves claims about production Rust in Lean, the same way: the claims are Rust
functions that return `true`, in a `formal` module beside the code under proof; Charon and
Aeneas extract that code and the module to Lean, from a crate here that compiles them unchanged or
from the production crate itself; and Lean proves that every claim returns `true` on every input.

| Directory | What it holds |
| --- | --- |
| [`proofs/`](proofs) | The Lean proofs that [cargo lawful](https://github.com/vicsn/cargo-lawful) checks (`artifacts` of `lawful.toml`): `CommonwareStorage`, the proofs of every claim of `commonware-storage` (`Merkle/` for the Merkle and keyless QMDB claims, `Qmdb/` for the others), and `CommonwareParallel`, those of `commonware-parallel`. |
| [`lean/`](lean) | What the targets that cargo lawful does not check yet share: `#check_claims` (`Check.lean`, trusted), the result-monad prelude every extraction includes (`Prelude.lean`, trusted), lemmas about programs that return (`Result.lean`), specs of slice `==` (`Slice.lean`), and `#claim_coverage` for the coverage report (`Coverage.lean`). |
| [`merkle/`](merkle/README.md) | Merkle proofs, and the encoding and binding of QMDB keyless operations, which are stated over Merkle proofs. |
| [`qmdb/`](qmdb/README.md) | QMDB's floor walk, index chains and exclusion proofs. |
| [`sake/`](sake/README.md) | The SAKE handshake against a Dolev-Yao attacker. |
| [`sake_public/`](sake_public/README.md) | What SAKE's public steps accept, and when the listener draws its secret, for every BLAKE3 and X25519 that returns. |
| [`parallel/`](parallel/README.md) | That `Sequential`'s `fold` passes no result of `reduce_op` to `fold_op` and drops, repeats or reorders no item. |
| [`coding/`](coding/README.md) | The commitment and decode guarantees of the Reed-Solomon coding scheme, for every hash, vector commitment and MDS code. |
| [`reed_solomon/`](reed_solomon/README.md) | The Reed-Solomon codec over GF(2^16): the public field product, the `Scalar` engine's chunk primitives, and MDS recovery of both rates on shards of one field element. |
| [`coverage/`](coverage) | Which public entrypoints reach proved functions, for every target (`run.sh`), how much of what each claim runs is trusted (`trusted.sh`), and which public library functions each claim calls (`public.sh`). |

No extraction is committed: it is derived from the Rust, so it is written to the Cargo target
directory and rebuilt from there.

The claims of `commonware-storage` (the targets `merkle` and `qmdb`) and of
`commonware-parallel` (the target `parallel`) are checked by cargo lawful, configured by
`lawful.toml` at the repository root:

```sh
cargo lawful check -p commonware-storage -p commonware-parallel
```

For each package it finds every function of every `formal::claims` module, extracts the crate
once from all of them (with `--cfg lawful` and the features of its table in `lawful.toml`) into
`target/lawful`, and builds the proofs of `proofs/<Lib>` (`CommonwareStorage`,
`CommonwareParallel`) against it, which import it as `<Lib>.Gen.Funs`. Its root module, which it
writes, runs `#check_claims` on each module of claims. `merkle/check.sh`, `qmdb/check.sh` and
`parallel/check.sh` run the targets' Rust checks and then cargo lawful.

Every other target `T` has the crate `T/Cargo.toml` and `T/src/lib.rs`, or, if it is extracted
from the production crate (SAKE's public steps), the file `T/production.args`, and optionally
`T/release` and `T/aeneas.args`; the Lean package `T/lean` (library `CommonwareT`, its proofs,
`Holds.lean` with one `<claim>.holds` theorem per claim, and a root file whose `#check_claims`
lists the claims), and `T/check.sh`, which runs the target's Rust checks and then `prove.sh T`.

- `extract.sh T` extracts target `T` with the pinned Charon and Aeneas: its crate, or the
  production crate with `--cfg lawful` and the arguments of `T/production.args`, into
  `target/verification/T/CommonwareT/Gen`, which `T/lean/lakefile.toml` builds as the library
  `Gen`. For the production crate it also writes `Gen/{Types,Funs}External.lean`, which declare
  as `opaque` the standard library items that Aeneas neither extracts nor models; a proof holds
  for every definition of them, so they trust nothing.
- `prove.sh T [LAKE_TARGET...]` extracts again and builds the Lean, failing on an error or
  `sorry`.

Every check runs `#check_claims` on each `formal::claims` module. It fails unless every
function of that module has a theorem `<claim>.holds` stating exactly that, for all arguments, the
claim returns `ok true`, assuming only that the functions of the trait implementations it is given
return (those of the implementations it requires included, such as the `PartialEq` beneath a
`Digest`), and depending on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. So the
theorem also says that the claim terminates on every input; a claim's kind ignores that.

The trusted base of every target is Charon, Aeneas and its Lean library, Lean, and
`{Check,Prelude}.lean`: cargo lawful's `LawfulCheck` for `commonware-storage` and
`commonware-parallel`, `lean/CommonwareVerification` for the other targets. Everything else in Lean is checked proof.
Both Aeneas parts come from the [vicsn fork of Aeneas](https://github.com/vicsn/aeneas): for
`commonware-storage` and `commonware-parallel`, the release and the Lean library that the version
of cargo lawful named in
`lawful.toml` pins (the binary of its `rust-models` branch, which contains every release below);
for a target with its own crate, the binary is the release `build-f45e8f5` of its
`commonware-trusted-reductions` branch; for a target extracted from the production crate, it is
the release `build-c9b289a` of its `commonware-production-merkle` branch (`sake_public`: the
release its file `release` names, `build-20db1d0` of the `commonware-public-api` branch, which
bundles the Charon of the branch of that name and can also abstract the external functions of
trait implementations), which bundles the
Charon of the `commonware-hide-traits` branch of the
[vicsn fork of Charon](https://github.com/vicsn/charon) (`extract.sh` says how to install both). The Lean library is the `commonware-lean-models-merkle`
branch of the Aeneas fork at the revision each `lakefile.toml` names. They add to upstream Aeneas
models of the std items that production calls, and the binaries also fix the translation of
loops, nested borrows and the trait items production uses.

Each target's README says only what is specific to it: which production code the claims run,
what they state, what they assume and what they leave out. What this README says (the method,
`#check_claims`, the trusted base, the layout and the style below) it does not repeat.

## Layout of a formal module

Aeneas names every extracted function after its module path (`formal.environment.model.symbolic.commit`), so a
formal module's files are also how the proofs name what they prove. Every formal module follows
the same rules, which `just check-formal-layout` checks:

1. `formal.rs` sits beside the code under proof and declares the files of `formal/`.
2. The files of `formal/` are named for their role:

   | File | Holds | Review |
   | --- | --- | --- |
   | `claims.rs` (required) | The claims, and nothing else: each is `fn claim(env: &E, input: &inputs::Claim) -> bool`, or `fn claim(input: &inputs::Claim) -> bool` when it runs on no trait. | All of it. |
   | `claims/inputs.rs` | One struct per claim, named for it, holding everything the claim quantifies over except its environment. Fields are owned, and the struct derives `Arbitrary` under `cfg_attr(feature = "arbitrary", ...)`, so the fuzzer drives the claim through the same entry point. | All of it. |
   | `claims/terms.rs` | What the claims are stated in, such as what a collision is. | All of it. |
   | `claims/attacker.rs` | What the adversary controls: forged proofs and messages, what it derives, how it schedules. | All of it: it bounds what is quantified over. |
   | `environment.rs` | Declares `environment/`: what the claims run on. | |
   | `environment/model.rs` | What the claims run on or compare with that production does not compute: symbolic instances, honest structures, reference definitions. | All of it: these are the assumptions. |
   | `environment/harness.rs` | Plumbing that runs production's code for the claims, adding no assumption. | Little. |
   | `environment/extract.rs` | Searches that find what a claim reports, such as a collision, which the claim checks. | None. |
   | `fuzz.rs` | Glue that runs the claims under a fuzzer: an `Arbitrary` `Claim` enum with one variant per input, `check`, production's environments, and comparisons with production. | As tests. |
   | `tests.rs` | Tests that run the claims on production. | As tests. |

   The input structs live in `claims/inputs.rs`, not `claims.rs`, because `#check_claims` rejects any constant of the claims namespace that is
   not a claim. The environment is a separate argument, not a field of the input, because
   `#check_claims` grants its "returns" hypotheses only for the function fields of an argument
   and of the trait implementations it requires,
   and because a fuzzer runs a claim on a fixed production environment. The hash model that every
   target shares is `cryptography/src/formal/environment.rs`, reached as `crate::formal_hash`; a
   formal module with only an `environment`, such as that one, needs no `claims.rs`.

3. A file that outgrows itself becomes a directory of the same name beside it, whose files are
   named for what they hold: `environment/model.rs` declares `model/symbolic.rs` and
   `model/trace.rs`, never `model_trace.rs`.
4. Every file is declared by its parent as `#[path = "<parent>/<name>.rs"] mod <name>;`, so its
   name is its module's name. The verification crates include `formal.rs` through `#[path]`,
   which is why every declaration needs one.
5. Names are snake_case.

## Style

These rules apply to every target, so that a reader who has audited one can audit the next. A
rule that a tool checks says so; the rest are for review.

### Claims

1. A claim states a property of production, and runs production's function, never a copy of it.
   `model.rs` holds only what production does not compute (an honest structure, a symbolic
   instance, an attacker). Where Aeneas rejects production's code and forces a restated copy, the
   claim's doc comment names the rejection.
2. A claim holds for every implementation of its traits whose functions return, which is all that
   `#check_claims` assumes. Where an assumption such as "the hash has no collisions" would be
   needed, the claim returns `true` on a counterexample that `claims::terms` checks (two terms
   that collide), instead of assuming it away.
3. A claim with a hypothesis checks it first and returns `true` when it fails:
   `if !hypothesis { return true; }`, then the conclusion. Each check is a named function of
   `terms` or `harness`, so the claim reads as its English statement.
4. A property about what production does not do on a path ("draws its secret only after the
   signature verifies") is stated by running production with an argument that panics when it is
   used (`Unavailable` in SAKE). Aeneas extracts a panic as failure, so the claim returns
   `true` only if that path never reaches it.
5. A claim function contains no loop: Aeneas extracts a loop as a function of its own, which
   `#check_claims` would count as a claim. Loops go in `terms` or `harness`.
6. Types the claims extract derive `Debug`, `PartialEq` or `Eq` only through
   `#[cfg_attr(test, derive(...))]`, so their extraction does not pull in the formatting
   machinery.
7. A claim's name is snake_case and says what it guarantees (`listen_draws_after_verifying`,
   `decode_rejects_duplicates`), not a number or a technique.
8. Every claim runs on production in a test (`formal/tests.rs`) or a fuzz target
   (`formal/fuzz.rs`), so a claim that is false on production fails a test before it fails a proof.
9. Every claim calls a public library function of production, so that it is about code that
   production's users run. A claim's *production frontier* is what the claim and its plumbing
   reach first outside the formal modules: the walk starts at the claim, goes through every
   function of `formal.rs` and `formal/` except the assumptions, so through the statement
   (`claims.rs`, `claims/`: claims, terms, inputs) and the plumbing (`environment/harness`,
   `environment/extract` and any other formal file), and stops at the first function defined
   anywhere else. It neither enters nor counts a function of the assumptions, the attacker
   (`claims/attacker.rs`, `claims/attacker/`) and the model (`environment/model` and the
   shared hash model `formal/environment.rs`), the same roles as in the doc comments' last line
   (below): a public function that only the model calls is part of what the model assumes, not
   of what the claim runs on production. Passing a trait implementation to a function does not
   call its methods. A
   *public library function* is a function, method or trait method that
   the users of its crate can call: one that the crate's rustdoc JSON (the pinned nightly, default
   features) documents, so reachable through public paths from the crate root, re-exports
   included and `#[doc(hidden)]` items excluded. A method of a trait implementation also counts
   when rustdoc documents its type and its trait (or the trait is of another crate), because
   rustdoc leaves out the implementations of a type that only a public type alias names.
   `Drop::drop` never counts. A claim that calls none names the entrypoint it stands for in its doc
   comment (below) and is listed, with that reason, in
   [`coverage/public-exceptions.txt`](coverage/public-exceptions.txt).
   `verification/coverage/public.sh` (also run by `trusted.sh --check` and
   `just check-public-entrypoints`) prints the public functions each claim calls, and fails on an
   unlisted claim that calls none, and on a listed claim that calls one, no longer exists, or
   whose doc comment gives another reason.

### Doc comments of claims

A claim's doc comment has the form

```text
/// **Title.** (Kind.) Statement, in terms of the arguments, with every exception named. Why the
/// statement matters and why it is not trivial.
/// Depends P% on trusted code (statement S%, assumptions A%, plumbing H%) of N lines.
```

- The title is a short sentence in the present tense stating the property. Properties are not
  numbered, here or in a README: a number goes stale as soon as a claim is merged or removed. A
  claim is referred to by its name.
- The kind is `Safety`, `Liveness` or `Safety and liveness`, judged by what the claim says
  about production, not by the fact that Lean proves it returns `true`. A claim that rules out
  a wrong value, acceptance, rejection or disagreement is safety; naming which error a call
  returns is still safety. A claim that also promises that production succeeds (decode returns
  `Ok`, an honest run completes) is safety and liveness. A run that shows a state is reachable
  is liveness (a reachability witness).
- The statement names the arguments in backticks and gives every way out the claim allows
  ("unless the listener's identity key leaked earlier", "or the two shards collide"). A
  reader must be able to tell from it alone when the claim says nothing.
- The last sentences say why the claim is worth proving: which attack, misuse or wrong result it
  rules out, or which caller or other claim relies on it; and why it does not hold for a trivial
  reason (its hypothesis is satisfiable by an honest run, a weaker implementation would break it,
  or it pins down a value rather than its type). A claim that cannot say this is merged into its
  neighbour or removed.
- The last line says how much of what the claim runs an auditor must read rather than Lean
  proves about production: of the source lines of the claim and of every extracted function it
  reaches, the share in formal modules (`formal.rs` and `formal/`), against production elsewhere
  in the repository. It splits that share by the role of each file in the layout above:
  the statement (`claims.rs` and the rest of `claims/`), the assumptions
  (`claims/attacker.rs`, `environment/model` and the shared hash model) and plumbing
  (`environment/harness` and `environment/extract`), each a share of all `N` lines. Lines of
  Rust's core library count as neither, and the trait implementations a claim is given are not
  reached. `verification/coverage/trusted.sh --write` writes this line and `--check` fails if
  it is stale. In this line only, *trusted* means the formal modules, not the trusted base above.
- A claim that calls no public library function (rule 9 of Claims) says, before that line,
  which public entrypoint it stands for and why it does not call it:
  ``Public entrypoint: `path` (not called: reason)``. Its line in
  `coverage/public-exceptions.txt` gives the start of that reason.

### Lean

1. Every Lean file other than `Gen/` opens with a `/-! # Title` docstring that says what it
   proves ("Proves `claim` of `path/to/claims.rs`.") or what it states about which
   production function, and ends with "Checked; nothing here is trusted." A trusted file says
   that it is trusted and why it must be.
2. Each claim `c` has one theorem `c_true`, stating that `c` returns `ok true`, in the
   proof file named for its property; `Holds.lean` derives `c.holds` from it and nothing else.
3. `Gen/` is never edited by hand or committed: cargo lawful or `extract.sh` writes it to the
   Cargo target directory on every check.
4. No `sorry`, no `axiom`, and no dependence on axioms beyond `propext`, `Classical.choice`
   and `Quot.sound` (cargo lawful, `prove.sh` and `#check_claims` check this).
5. Prove what each production step returns as an equation or spec, then assemble the claim from
   those, rather than unfolding a whole run in one proof.
6. Helper lemma names cannot collide once `Holds.lean` imports every file: give a file's specs
   their own namespace or a name specific to the file.
7. `set_option` stays at the top of the file that needs it, never in a shared file.

### READMEs

A target's README has these sections, in this order, so that the same question is in the same
place in every target:

1. `# <What is proved>, proved in Lean`, then a paragraph naming the production files and
   functions the claims run, linked, and a link to this README for the method.
2. `## What an auditor reads`: each file of the formal module and how much review it needs,
   in the order of the layout table above.
3. `## What is proved`: a table with the columns `Property`, `Claims` and `Kind`, one row per
   property, unnumbered. The kinds are defined above; the README explains a label only where
   applying the definition to this target is not obvious.
4. Sections of their own for whatever a reader needs to trust a row: an encoding, an algebraic
   assumption, why a key is signed.
5. `## What is not proved`: a table with the columns `Gap` and `Why`. Everything production
   does that the claims do not reach is a row: the production instance of each trait, glue,
   codecs, I/O, time.
6. `## Running it`: the `check.sh` command and what it runs beyond the Rust tests and
   `prove.sh`, such as a fuzz target or a coverage section.

Every claim appears in the README's table, with the same kind as its doc comment. A README holds
no count that changes as claims are added (of claims, theorems or lines); it names them instead.

### Prose

These apply to READMEs, doc comments and Lean docstrings alike.

- State what is true now, in the present tense. Do not narrate history ("previously", "now
  also") or hedge ("should", "we believe").
- Write for an auditor who knows the production code and not the proofs. Say *production* for
  the code that ships, *claim* for a Rust function that returns `true`, *model* for what the
  claims assume, *harness* for plumbing, and *trusted* only for the trusted base above.
- Every sentence that says something is guaranteed names the claim or theorem that guarantees
  it; every sentence that says something is not guaranteed belongs in "What is not proved".
- Name code in backticks and link files relatively. Use plain ASCII in Rust comments and in
  Markdown outside code; Lean code may use Unicode.
- Prefer short words and short sentences; one idea per sentence.
