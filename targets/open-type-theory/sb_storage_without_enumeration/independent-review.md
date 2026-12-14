# Independent review: storage without λ-enumeration

**No mathematical defect found.** The construction excludes every closed enumerator of the resulting set of β-classes, not just programs that fail to respect the supplied order. The same proper Church operator works on the entire chosen subfamily.

## 1. Formalization fidelity

This is a project witness. [Statman–Barendregt, Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf) says “`V = {F cₙ | n ∈ ℕ}ᵝ`” with `F` closed; [Nour, §3.1](../sources/nour-arxiv-0905.0574.txt#L283-L289) uses `O θₙ f ≻ f τₙ`, with a fixed closed `τₙ =β dₙ` for all presentations at that index. The [challenge](Challenge.lean) asks for one injective family of closed β-normal terms satisfying proper storage but violating the λ-term side of Lemma 11. `isEnumerator_iff` in [the trusted library](Support/StatmanBarendregt.lean) proves both directions of the comparison with equality of β-closures among closed terms. The Church inputs to an enumerator are step-first `c k`; the witness members happen to be base-first `church j`, which are used consistently in every output test. No computability claim about the host map `d : ℕ → Term` is made.

## 2. Proof soundness

The [shared proof](Submission/StorageWithoutEnumeration.lean) lists finite syntax, not merely terms with a known normalization procedure. Listing a candidate more than once is harmless; surjectivity, not injectivity of the listing, is needed. This is a host-language countability argument; the list is not a λ-enumerator of the witness. Choose exactly one member of each Church pair `(2i, 2i+1)` according to whether candidate `Eᵢ` outputs the even class. When it does, the chosen odd term excludes the even output. An output cannot re-enter the family through another pair: if `church (2i) =β church (f j)`, Church normality and injectivity give `2i = f j`, and the pair bounds force `i = j`. When the candidate never outputs the even class it misses the selected member at `i`. These checks use respectively the no-junk and no-omission halves of `IsEnumerator`, so reordering and repetitions provide no escape. Proper storage is inherited by selecting at each `i` exactly the original Church payload and run for `f i`; this does not parameterize the operator by the non-effective selection. The source-only replay returned `ACCEPTED` at 2026-12-14 04:14:43 UTC (statement comparison, axiom policy, Lean and NanoDa); the probes and critical declarations use only the permitted axioms.

## 3. Attempts to break it

- **Try the ambient Church enumerator.** [`ambient_enumerator_iff`](notes/adversarial-proofs/Checks.lean) shows precisely that `flipArgs` enumerates a Church subfamily iff its index map is surjective. The diagonal leaves one hole in every pair, so the ambient program emits junk. This check does not use the judged witness or purport to exclude other programs by itself.
- **Try a different enumerator after deleting an index.** [`tail_enumerable`](notes/adversarial-proofs/Checks.lean) gives a genuine enumerator for the Church tail omitting zero. Restricting to an arbitrary proper subfamily does not suffice; the proof must use the case split at each candidate’s own pair, which applies even to enumerators that reorder their outputs or produce nonnormal presentations.

Replay from the repository root with `bash targets/open-type-theory/sb_storage_without_enumeration/notes/adversarial-proofs/check.sh`. It judges a source-only copy under the trusted pin and separately checks the probes and axioms.
