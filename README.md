# Cubic Blue Phases Beat Every One-Dimensional Pattern in Strongly Chiral Liquid Crystals at Certain Temperatures

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/DCWFH.CJHKV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25735279  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25667704

## Abstract

When a strongly chiral liquid crystal is cooled from the isotropic liquid, its molecules can order in a one-dimensional helix, the cholesteric state, or in a three-dimensional cubic crystal of orientations, a blue phase. In the Landau-de Gennes theory the two have been compared since the 1980s by computing with finitely many Fourier modes, or numerically. We prove such a comparison without any truncation of the one-dimensional states. For all elastic constants for which the gradient energy is coercive, we give explicit open regions of chirality and temperature in which a cubic blue phase has strictly lower energy than the isotropic liquid and than every one-dimensional periodic state, whatever its period, its Fourier harmonics and its biaxiality. We do this for two cubic structures: O⁸ (space group I4₁32), the symmetry of blue phase I, and O⁵ (space group I432). Above a chirality threshold, which is explicit and depends on the elastic constants, the regions contain explicit intervals of the reduced temperature that are the same for all elastic constants. We add two bounds to the known decomposition of the gradient energy into helicity modes. One is a sharp inequality for the cubic term of the energy, which limits how much this term can lower the energy of a one-dimensional state. The other is a lower bound for the energy of all periodic states in three dimensions, and it also gives a temperature above which the isotropic liquid is the only minimizer. We do not decide which three-dimensional structure has the least energy.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_cubic_blue_phases/tree/main/lean

All main theorems of the paper (Theorems 1 and 2, equations (3.2)–(3.7); theorem numbers identical in versions 1 and 2, with the coercive cone (3.1) taken as a hypothesis) are formally proved in Lean 4 (`v4.37.1`) in 6 compared statements (`6` direct, `0` conditional) using only Lean's three standard axioms, with no external results assumed, no step of the paper's own argument assumed, no custom axioms, no external computer checks, and no `native_decide`, verified against `RegistryChallenge.lean` with `lake comparator` and independently checked with `nanoda`. Neither the paper nor this formalization claims global optimality of `O⁵` or `O⁸` among all three-dimensional periodic lattices, or supremacy outside the explicit open regions; crystallographic space-group actions, Section 5 numerical illustrations, and Section 6 remarks/open question are not formalized. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cubic_blue_phases/

## Contents

- `paper/cubic_blue_phases_beat_one_dimensional_states_v2.pdf`: the paper (v2, 10 pages).
- `paper/cubic_blue_phases_beat_one_dimensional_states_v2.tex`: its LaTeX source.
- `paper/fig1_blue_phases.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cubic_blue_phases/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_cubic_blue_phases/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 21:25:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981746** (`2026-12-26 22:34:42 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cubic_blue_phases/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_cubic_blue_phases/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 02:04:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cubic_blue_phases/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_cubic_blue_phases/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (20 files: lean/) | RFC 3161 (DigiCert): `2026-12-29 01:30:39 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 01:30 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
