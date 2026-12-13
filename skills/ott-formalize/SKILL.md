---
name: ott-formalize
description: Turn an open problem from targets/open-type-theory/CATALOGUE.md into proving targets. That means trusted Lean definitions with proved sanity lemmas, known results as calibration targets, and one workspace per direction of the open question. Use when asked to formalize a problem, add one as a target, or extend the target library.
---

# Formalize an open problem as targets

A formal statement of an open problem is only worth attacking if it says what the source says. Most of this job is making the definitions demonstrably faithful. The worked example is problem `bomega` in `targets/open-type-theory/`: read `shared/Support/BOmega.lean` and its three workspaces before you start.

## Steps

1. **Pick the entry** in `targets/open-type-theory/CATALOGUE.md`. Fetch the primary source (a paper on arXiv HTML, or the TLCA problem page) and quote the exact statement and definitions, with their numbers. If the entry is marked unverified or its status predates 2020, check it first with the `ott-survey` skill. If it's solved, record that in the catalogue and stop.
2. **Plan the dependencies.** The judge builds against Lean core and the pinned Mathlib only: no cslib, no other packages. Everything else gets defined in `targets/open-type-theory/shared/Support/<Name>.lean`. Keep it to what the statements and the known results need. Porting definitions from cslib (Apache-2.0) with attribution is fine.
3. **Write the trusted file** `shared/Support/<Name>.lean`. It needs:
   - a module docstring with the source, the verbatim statement, the references, what's known and what's open;
   - each definition with a docstring citing the source's definition number or wording;
   - the predicates the statements use (for example `IsFixedPointCombinator`), so each statement reads like the source;
   - **sanity lemmas, all proved:** one showing the definitions aren't too weak (something the source says holds does hold), and one showing they aren't trivial (something that must fail does fail). Wherever the formal statement differs from the textbook form, add a lemma proving the two equivalent. The models are `fixedPoint_red`, `not_conv_var` and `isFixedPointCombinator_iff` in `BOmega.lean`.
   - no `sorry` and no `axiom`. `judge.sh --check` rejects a `Support/` file that even mentions `sorry`.
4. **Create the workspaces** `targets/open-type-theory/<id>/`. Each id is `<problem>_<claim>` in snake case, and the theorem has the same name:
   - for the open question, one workspace for the statement and one for its negation;
   - for each known result about the same objects, one calibration workspace;
   - in each workspace:
     - `Challenge.lean`: imports `Support.<Name>`; a docstring saying OPEN or KNOWN, with sources and any sibling target; the theorem ending in `:= by` and then `  sorry`;
     - `Submission.lean`: identical to the Challenge;
     - `config.json`: `{"theorem_names": ["<id>"], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}`;
     - the trusted file as a relative symlink: `ln -s ../../shared/Support/<Name>.lean targets/open-type-theory/<id>/Support/<Name>.lean`.
5. **Check:**
   - `bash targets/lean.sh targets/open-type-theory/<id>` on each workspace should print only the `sorry` warning;
   - `bash targets/judge.sh --check targets/open-type-theory/<id>...` should print `CHECKED` for every workspace;
   - add the ids to the `problems` list in `targets/open-type-theory.json` and bump its `revision`. This keeps the targets runnable by the benchmark runner too.
6. **Update the catalogue:** set the status to formalized, and list the target ids, the trusted file, and anything from the source you couldn't capture.
7. **Hand over the attack command.** `bash targets/judge.sh --pin <open workspaces...>` prints the digest of the trusted inputs and a ready-to-paste `/task` line. Include that line in your reply.

Don't change a trusted file after its targets have been attacked. Notes and proofs would then refer to different definitions. Add a new file or a new problem instead, and say so in the catalogue.
