<div align="center">

# Qatlib · Computational certificates

[简体中文](README.zh.md) · [Run a check](https://github.com/quantum-atlas-ai/qatlib-certificates/actions/workflows/certificates.yml) · [Catalogue](catalogue.json) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

</div>

This library provides computational certificates for [Qatlib](https://github.com/quantum-atlas-ai/qatlib). It includes local Lean 4 proofs and references to pinned upstream releases. Certificates are optional and independent of the default Qatlib build. See the [paper library](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) for papers and findings.

The [verification workflow](.github/workflows/certificates.yml) runs only when you select a target manually. Successful runs publish a GitHub Actions artifact.

## Choose a target

Open **Actions → Certificates → Run workflow**, select `main` and choose a target. Leave optional fields empty except where specified.

| Target | What gets checked and delivered |
| --- | --- |
| `catalogue` | The signed Gibbs bundle, referenced MUB files and both Armillary release indexes. Excludes the large Armillary archives. No Lean compilation. |
| `mub` | [NoFourMUBLean snapshot](https://github.com/quantum-atlas-ai/NoFourMUBLean/tree/certificates-snapshot-2026-12-16), including its toolchain, lock, selected Lean statements and a consumer. Four-basis exclusion in dimension six remains open in this snapshot. |
| `arm-9053` | [9053 proof release](https://github.com/quantum-atlas-ai/armillary-lean/releases/tag/proof-9053-v1), including its SHA-256 file and 312 MB proof archive. |
| `arm-p181` | [p181 proof release](https://github.com/quantum-atlas-ai/armillary-lean/releases/tag/p181-proof-v1). Enter one decimal shard number from 0 to 15. Includes the common archive, full manifest and selected shard. All sixteen shards are needed for full upstream replay. |
| `gibbs` | Archived Lean outputs for 213 [Gibbs finite models](Qatlib/Papers/GibbsSampl26/FiniteModels) and 68 shared prerequisites. Original output names, receipt, audit, declaration mapping and source hashes accompany the bundle. |
| `tao` | Build a [standalone Lean check](Certificates/MUB/TaoMinors.lean) of the Eisenstein-coordinate determinants of all 400 positional minors of the Tao matrix, then compile an ordinary consumer and check its two source theorems for unexpected axioms. |
| `gibbs-source` | Enter `REBUILD 213` in the confirmation field. Materialize 68 exact shared sources, build the selected 281 modules and their aggregate with locked upstream dependencies, run lint, audit all project declarations and check a consumer. This expensive job has a 350-minute limit. |

Check the run summary and download its artifact within 30 days. The report states which files and claims were checked. For downloaded artifacts, extract the ZIP, run `sha256sum --check --quiet SHA256SUMS` inside the extracted directory and compare the SHA-256 of SHA256SUMS with the run summary. A successful reference check does not attest to a new Lean proof. Each upstream tag must still resolve to the pinned commit. The workflow hashes the specified files and never runs scripts from external repositories.

## Gibbs provenance

The baseline is [Qatlib v2026.12.9](https://github.com/quantum-atlas-ai/qatlib/tree/5f72bfa81db6e7b64c60b39397577722c660e150), Lean 4.35.0, and [Metadata v4.0.6](https://github.com/quantum-atlas-ai/qatlib-metadata/tree/d8d189276c3e11fe328f5908eab90ef652e12d97). [Evidence](metadata/GibbsSampl26/provenance.json) maps 2,116 declarations to 1,293 supplemental results. One historical assessment uses a conditional result. The original paper is [Leng, Jiang and Lin](https://arxiv.org/abs/2604.22996v2). These finite calculations establish only the scope of their Lean statements.

The bundle preserves the public [receipt](https://lake-cache.quantum-atlas.ai/verification/quantum-atlas-ai/qatlib/b9ea9c35115311fbbd1e1ce6c1a3725cec5379de/receipt.json) and [signature](https://lake-cache.quantum-atlas.ai/verification/quantum-atlas-ai/qatlib/b9ea9c35115311fbbd1e1ce6c1a3725cec5379de/receipt.sig) of the original full release. Verify the public key against an independently trusted copy before relying on it. The SHA-256 fingerprint of the PEM file is `c4febd5384344dede495e9ba83f35403f03565317ce7324c96f1a1aa29e39331`. The signed audit covers the original library. The bundle selects 281 archives and derives a subset mapping. A fresh build has a separate report.

## Local use

Python 3.11+, Git, OpenSSL 3 and curl are sufficient to check references. Use a fresh output directory.

~~~sh
python3 -B -m unittest discover -s tests -v
python3 -B scripts/certificates.py check
python3 -B scripts/certificates.py catalogue --out delivery
~~~

The signed release path requires byte-identical sources. Keep this checkout separate from Qatlib installations that already provide the same module names. To build here, first run `python3 -B scripts/certificates.py prepare` to populate the pinned shared modules. The fresh workflow does this automatically. New independent proofs live in `Certificates/` with consumers in `verification/`. Give each new proof an explicit target and a separate artifact. Keep upstream release attachments in their original repositories.

Distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and the upstream licenses for attribution.
