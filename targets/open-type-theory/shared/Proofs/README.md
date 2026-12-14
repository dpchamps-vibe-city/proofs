# Shared proof modules

The Tronci and Statman–Barendregt workspaces share canonical sources under [`Tronci/Submission/`](Tronci/Submission/). Each workspace is still standalone for the judge. Its root `Submission.lean` imports a named `Submission.<Module>`, and [`sync.sh`](sync.sh) copies that workspace's transitive `Submission.*` imports into its `Submission/` directory. To combine results, import the named modules, not the workspace roots (all of those roots have the same Lean module name).

From the repository root:

```bash
bash targets/open-type-theory/shared/Proofs/sync.sh
bash targets/open-type-theory/shared/Proofs/sync.sh --check
```

Edit the canonical files before syncing. Sync deletes workspace helper sources outside the import closure; do not run it alongside a workspace editor. [`tronci_storage_implies_adequacy`](../../tronci_storage_implies_adequacy/) retains its standalone proof and historical helper graph and is not synced. For combined proofs, [`Submission.StorageImpliesAdequacy`](Tronci/Submission/StorageImpliesAdequacy.lean) proves the same declaration using the shared reader, equality test and successor search. [`Submission.TermListing`](Tronci/Submission/TermListing.lean) supplies the common countability argument for the three diagonal witnesses. [`QueryTag`](Tronci/Submission/QueryTag.lean) and [`HeadStack`](Tronci/Submission/HeadStack.lean) own declarations formerly duplicated across the paint, query, and η simulations, so those branches can be imported together.

## Pinned rejudge after extracting named modules

On 2026-12-14 UTC all 17 existing workspaces below passed pinned rejudging in two batches (six stale verdicts, then the other eleven). Both new witnesses also passed, and a separate Lean build imported all 19 named results together. The following equivalent full-group pin was recorded before the extraction; the order is part of the digest. There is no `--any`: every workspace must pass.

```bash
base=targets/open-type-theory
bash targets/judge.sh --expect 56d60d68ade50a3df56ad472afc610c5ce066b82bccce28c43139c1b32bf35ae \
  "$base/tronci_adequacy_implies_storage" \
  "$base/tronci_nonadequate_numeral_system" \
  "$base/tronci_storage_implies_adequacy" \
  "$base/tronci_storage_implies_discriminator" \
  "$base/tronci_storage_successor_implies_full_adequacy" \
  "$base/tronci_storage_iff_quotation" \
  "$base/tronci_krivine_of_proper" \
  "$base/tronci_krivine_storage_implies_adequacy" \
  "$base/sb_storage_equivalences" \
  "$base/sb_quotation_implies_separable" \
  "$base/sb_separable_implies_delta" \
  "$base/sb_delta_implies_separable" \
  "$base/sb_separable_implies_adequate" \
  "$base/sb_adequate_implies_separable" \
  "$base/sb_delta_implies_storage" \
  "$base/sb_delta_without_storage" \
  "$base/sb_delta_without_separation"
```
