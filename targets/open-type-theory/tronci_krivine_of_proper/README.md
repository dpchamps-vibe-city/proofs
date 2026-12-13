# Every proper storage operator is a Krivine storage operator

**A proper storage operator already satisfies the Krivine storage condition, with the same operator and payloads.** The [Lean calibration](Submission.lean) needs no assumptions about the family beyond the proper storage hypothesis.

```lean
theorem tronci_krivine_of_proper :
    ∀ (d : Nat → Term) (O : Term), IsStorageOperator d O → IsKrivineStorageOperator d O
```

[Proper storage](Support/Tronci.lean) requires one closed payload per β-class, delivered by head reduction on every convertible presentation. [The Krivine condition](Support/TronciKrivine.lean) allows an open template per index, still convertible to the representative before substitution, whose substitutions may depend on the presentation. This is a calibration of [Nour, *On Storage Operators*, §§3–5](https://arxiv.org/abs/0905.1099); it does not claim that every Krivine operator is proper.

## 1. Reuse the proper payload via the identity substitution

The trusted lemma `IsStorageOperator.krivine` in [TronciKrivine.lean](Support/TronciKrivine.lean) takes the proper payload as the Krivine template. The identity substitution fixes it, so the original head trace is the required one. The [submission](Submission.lean) applies that lemma directly.

## Proof and verification

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC. Statement comparison, the permitted-axiom check, Lean default and NanoDa passed. From the repository root:

```sh
ws=targets/open-type-theory/tronci_krivine_of_proper
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect fc1f36c1dd39121ed5c45e84af02cc5cbd801978845c660bca984ec83b749ee4 "$ws"
```
