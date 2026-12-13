# sb_quotation_implies_separable — research notes

Status: solved; pinned judge `ACCEPTED` on the proof source.

## Construction

Use tagged constructors modulo 3 and an injective pairing `2^a * (2*b+1)`. Interpret the quoted Church tree by closed arithmetic handlers on the base-first Church numerals of `Support.Tronci`. Compose the fold with the given `Q` and `flipArgs` to meet the output convention of `Separable`. The given indices appear only in the Lean proof, not as inputs to the constructed λ-term.

## Decisive lemmas in Submission.lean

- `treePair_inj`, `treeCode_injective`: parity cancellation and constructor tags isolate children.
- `pairN_conv`: seed the Church iteration with the odd part and double once per power of two.
- `sub3_inst`, `syntaxCode_fold`, `foldBody_conv`: three successive β-instantiations of the quoted tree agree with simultaneous substitution for the three handler variables. The rest is structural induction.
- `sepD_closed`, `sb_quotation_implies_separable`: a closed separator that evaluates the computed labels on the given family.

## Scope and definition checks

The support code packages variable indices as base-first Church numerals and uses three handlers in variable/application/abstraction order. `flip_church` gives the step-first numerals in the conclusion. Injectivity depends on the computed numeric encoding, not on any assumption that `Q` returns a label or that the family is effectively indexed. Only the quoted representative is used, never the syntax of an arbitrary presentation. No definition issue was found.

## Integration log

- The DeepSeek worker developed the parity, arithmetic and fold infrastructure in scratch. The final fold was completed by naming the two intermediate binder bodies, avoiding precedence issues in the dependent substitution terms.
- The first pinned run found the theorem inside namespace `SBQuote`; the challenge names it at the root. Restoring that name (no change in type) made the statement, axiom and two kernel checks pass.
