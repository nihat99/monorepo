# Formal verification

Each target proves claims about production Rust in Lean, the same way: the claims are Rust
functions that return `true`, in a `formal` module beside the code under proof; Charon and
Aeneas extract the production crate, from that module's claims, to Lean; and Lean proves that
every claim returns `true` on every input. [cargo lawful](https://github.com/vicsn/cargo-lawful)
does all three for every package, configured by `lawful.toml` at the repository root:

```sh
cargo lawful check                            # every package with claims
cargo lawful check -p commonware-cryptography # one package
```

Keep [aeneas-models](https://github.com/vicsn/aeneas-models) beside this checkout.
Its `proofs/<Lib>` directories hold the handwritten Lean libraries, and its `models/` directory the
models of third-party crates that `lawful.toml` names. Override the location of the proofs with
`--artifacts PATH`. Use the cargo-lawful version in `lawful.toml` and put its checkout on `PATH`.

Run `just check-formal` for the Rust tests, storage fuzz targets and proofs. Use
`just test-formal` or `just fuzz-formal 10` to run only the tests or fuzz each target
for ten seconds (default 60). For proofs alone, use the commands above.
After extraction, `cargo lawful coverage --check` checks the generated claim comments.
Use `--write` to refresh them or `--reverse` to trace public entrypoints with Dylint.

Cargo lawful compiles with `--cfg lawful` and no extra features. It extracts each crate
once into `target/lawful` and generates a root module that runs `#check_claims` for
each module of claims. The proof libraries import the extraction as `<Lib>.Gen.Funs`.

| Claims | Scope |
| --- | --- |
| [merkle](../storage/src/merkle/formal/README.md) | Merkle proofs, and the encoding and binding of QMDB keyless operations, which are stated over Merkle proofs. |
| [qmdb](../storage/src/qmdb/formal/README.md) | QMDB's floor walk, index chains and exclusion proofs. |
| [sake](../cryptography/src/handshake/sake/formal/README.md) | The SAKE handshake against a Dolev-Yao attacker. |
| [sake public](../cryptography/src/handshake/sake/formal/PUBLIC.md) | What SAKE's public steps accept, and when the listener draws its secret, for every BLAKE3 and X25519 that returns. |
| [parallel](../parallel/src/formal/README.md) | That `Sequential`'s `fold` passes no result of `reduce_op` to `fold_op` and drops, repeats or reorders no item. |
| [coding](../coding/src/reed_solomon/formal/README.md) | The commitment and decode guarantees of a model of the Reed-Solomon coding scheme, for every hash, vector commitment and MDS code. Of production, only `check` is proved to match the model. |
| [reed solomon](../cryptography/src/reed_solomon/formal/README.md) | The Reed-Solomon codec over GF(2^16): the public field product, and that the public encoders and decoders of both rates with the `Scalar` engine restore the original bytes from any sufficient set of shards. |

`#check_claims` fails unless every function of a `formal::claims` module has a theorem
`<claim>.holds` stating exactly that, for all arguments, the claim returns `ok true`, assuming
only that the functions of the trait implementations it is given return (those of the
implementations it requires included, such as the `PartialEq` beneath a `Digest`), and depending
on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. So the theorem also says that
the claim terminates on every input; a claim's kind ignores that.

The trusted base of every target is Charon, Aeneas and its Lean library, Lean, cargo lawful's
`LawfulCheck/{Check,Prelude}.lean`, the models of third-party crates, and the
[assumptions of `lawful.toml`](#what-the-options-assume). Everything else in Lean is checked proof.
Charon and Aeneas are the build of the [vicsn fork of Aeneas](https://github.com/vicsn/aeneas) that
`release` in `lawful.toml` names. They add to upstream Aeneas models of the std items that production
calls, and fix the translation of loops, closures, nested borrows, array indexing and the trait items
production uses.

Each target's README says only what is specific to it: which production code the claims run,
what they state, what they assume and what they leave out. What this README says (the method,
`#check_claims`, the trusted base, the layout and the style below) it does not repeat.

## What the options assume

The options of `lawful.toml` that change what the extraction says, and what each assumes. Every
assumption is audited, not proved. A target's README says where its claims rely on one.

| Option | Effect | Assumption |
| --- | --- | --- |
| `-abstract-externals` | A function becomes an argument of the claims. | It returns on every input and is deterministic. The claims hold for every such function. |
| `-assume-pure-drop` | Dropping a value of the type does nothing. | The drop has no effect that a claim observes, such as wiping memory. |
| `--tracing-off` | The macros of the `tracing` crate do nothing and do not evaluate their fields, as with its feature `max_level_off`. | The events change nothing that a claim observes. |
| `--inline` | A function is inlined at each of its calls. | For a default method of a trait: every implementation that overrides it does the same. |
| `--inline-mut-closures` | Calls that pass a value holding a mutable borrow, such as a closure that captures one, are inlined. | None. |
| `--inline-mut` | Names the functions whose bodies `--inline-mut-closures` may use. They stay opaque elsewhere. | For a default method or a generic implementation: the overriding or specialized ones, such as those of `Zip` and `Enumerate`, do the same. |
| `--keep-called-closures` | A closure that only the function defining it calls stays a function. | None. |
| `--dissolve-traits` | The methods of a trait's implementations become plain functions, and the trait is removed. | None: Charon reports an error if a function that is generic over the trait remains. |

`--opaque` and `--hide-traits` assume nothing: a proof that needs what they remove fails.

The models of `bytes` and `fixedbitset` in `aeneas-models` are safe Rust that replaces the crates in the
extraction. The assumption is that the crates behave like them: `Bytes` and `BytesMut` as vectors of
bytes, whose allocation does not fail and whose capacity and sharing are not observable, and
`FixedBitSet` as a vector of booleans. Differential tests in that repository compare each model with
its crate.

Reading a `LazyLock` or `OnceLock` static is extracted as running its initializer. The assumption is
that the initializer is deterministic and has no effect but its result.

Cargo lawful extracts each crate for the host and with its default features. Code for another
`target_arch` or without `std` is not in the extraction.

## What has no proof

[`unproved.toml`](unproved.toml) lists the public functions that no claim calls, and those that the
claims cover only in part, with the reasons. `just check-formal-public`, which `just lint` runs,
fails if a public function in its scope has neither a claim nor an entry, or if an entry is out of
date. It compares rustdoc with the `Link to production` lines of the claims, so it needs no
extraction. A function whose model is `TESTED ONLY` counts as having no claim. Its scope is the coding
scheme and the Reed-Solomon codec.

The check sees that a claim calls a function, not what the claim says about it. A claim that covers
some engine, strategy or input only belongs under `[[partial]]`, which needs a reviewer.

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
   | Other files of `environment/` | A model of production's code (`rules.rs`, `proof.rs`), or runs of production's public API (`production.rs`, `codec.rs`). | A model that claims are stated over: all of it, as the target's README says. |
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
   name is its module's name.
5. Names are snake_case.
6. A formal module compiles with `cfg(lawful)`, which cargo lawful sets, and no feature: the
   `#[cfg]` of `mod formal;` (or of the `stability_scope!` around it) and of an import from a
   formal module, other than its fuzz glue, names `lawful`. Features such as `fuzz` also compile
   `Arbitrary` derives, which Aeneas cannot translate.
7. A formal module with claims has `#![cfg_attr(lawful, allow(dead_code))]`: cargo lawful compiles
   it for the claims alone, without the tests and the fuzzer that call the rest.

8. Document each `-abstract-externals` pattern from `lawful.toml` in a row of the
   `## What is not proved` table in the relevant formal module's Markdown guide.

## Style

These rules apply to every target, so that a reader who has audited one can audit the next. A
rule that a tool checks says so; the rest are for review.

### Claims

1. A claim states a property of production, and runs production's function, never a copy of it.
   `model.rs` holds only what production does not compute (an honest structure, a symbolic
   instance, an attacker). Where a claim runs a model of production's code instead, its doc comment
   says so. Either another claim proves that production does what the model does, or the target's
   README says under "What is not proved" that nothing but tests compares them.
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
   `Drop::drop` never counts. A claim that neither calls one nor runs a model proved to match one
   explains why in its generated doc comment. The reason lives in
   [`public-exceptions.txt`](public-exceptions.txt).
   `cargo lawful coverage` (also run by `just check-public-entrypoints`) prints how each claim is
   linked to production, and fails on an unlisted claim without such a link, and on a listed claim that has one, no longer exists, or
   whose doc comment gives another reason.

### Doc comments of claims

A claim's doc comment has the form

```text
/// **Title.** (Kind.) Statement, in terms of the arguments, with every exception named. Why the
/// statement matters and why it is not trivial.
/// Link to production: ...
/// Depends P% on formal code (statement S%, assumptions A%, plumbing H%) of N lines.
```

- The title is a short sentence in the present tense stating the property. Properties are not
  numbered, here or in a README: a number goes stale as soon as a claim is merged or removed. A
  claim is referred to by its name.
- The kind is `Safety`, `Liveness`, `Safety and liveness` or `Refinement`, judged by what the claim says
  about production, not by the fact that Lean proves it returns `true`. A claim that rules out
  a wrong value, acceptance, rejection or disagreement is safety; naming which error a call
  returns is still safety. A claim that also promises that production succeeds (decode returns
  `Ok`, an honest run completes) is safety and liveness. A run that shows a state is reachable
  is liveness (a reachability witness). A claim that production's function and the model's give the
  same result on every input is a refinement.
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
  (`environment/harness`, `environment/extract` and any other file of the module, including a model
  such as `environment/rules.rs`), each a share of all `N` lines. Lines of
  Rust's core library count as neither, and the trait implementations a claim is given are not
  reached. `cargo lawful coverage --write` writes this line and `--check` fails if
  it is stale. A claim about a model depends 100% on formal code, whether or not the model is linked to
  production: the line before says that.
- The line before it says how the claim is linked to the public library functions of production.
  `cargo lawful coverage` writes and checks it too. It has these parts, each only if it applies:

  | Part | Meaning |
  | --- | --- |
  | `calls F` | The claim runs production's `F`. |
  | `F proved (C)` | The claim runs a model of `F`, and the refinement claim `C` proves that production's `F` does what the model does. The claim holds for production as far as the instances it runs the model on stand for production's, which the target's README discusses. |
  | `F TESTED ONLY` | The claim runs a model of `F` that no claim links to production: only tests or fuzzing compare the two. What the claim says about `F` is not proved of production. |
  | `M MODEL ONLY` | The claim runs the model function `M`, which stands for no public function. |
  | `no proved link (...)` | The claim has neither of the first two parts, for the reason in `public-exceptions.txt`. |

  The proved links come from [`public-refinements.txt`](public-refinements.txt), and coverage checks each
  against the extraction. The other two come from [`public-models.txt`](public-models.txt), which also names
  the helpers in the files of the models. Coverage fails if a claim runs a function of such a file that
  is in neither list. It can not see whether a test compares a model with production, nor that a file
  which neither list names holds a model: a reviewer has to check both.

### Lean

1. Every Lean file other than `Gen/` opens with a `/-! # Title` docstring that says what it
   proves ("Proves `claim` of `path/to/claims.rs`.") or what it states about which
   production function, and ends with "Checked; nothing here is trusted." A trusted file says
   that it is trusted and why it must be.
2. Each claim `c` has one theorem `c_true`, stating that `c` returns `ok true`, in the
   proof file named for its property; `Holds.lean` derives `c.holds` from it and nothing else.
3. `Gen/` is never edited by hand or committed: cargo lawful writes it to the Cargo target
   directory on every check.
4. No `sorry`, no `axiom`, and no dependence on axioms beyond `propext`, `Classical.choice`
   and `Quot.sound` (cargo lawful and `#check_claims` check this).
5. Prove what each production step returns as an equation or spec, then assemble the claim from
   those, rather than unfolding a whole run in one proof.
6. Helper lemma names cannot collide once the root module imports every file of a package: give a file's specs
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
   applying the definition to this target is not obvious. A target with claims about a model has a
   table for each group, under a heading that says it: claims that hold for production, and claims
   that hold for the model only, those whose doc comment says `TESTED ONLY` or `MODEL ONLY`.
4. Sections of their own for whatever a reader needs to trust a row: an encoding, an algebraic
   assumption, why a key is signed.
5. `## What is not proved`: a table with the columns `Gap` and `Why`. Everything production
   does that the claims do not reach is a row: the production instance of each trait, glue,
   codecs, I/O, time.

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
