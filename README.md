# Ahlswede–Khachatrian Complete Intersection Theorem (Erdős Problem 83, Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalization of the Ahlswede–Khachatrian Complete
Intersection Theorem (`Erdos83.erdos_83.variants.ahlswede_khachatrian`) for
[Erdős Problem 83](https://www.erdosproblems.com/83), structured as a Palomar Challenge/Solution
pair depending only on canonical Mathlib (`v4.36.0`), with the theorem statement copied verbatim
from `FormalConjectures/ErdosProblems/83.lean` (`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Entry

- **Complete Intersection Theorem (`Erdos83.erdos_83.variants.ahlswede_khachatrian`)**:
  - Challenge: `Erdos83AKProofs/AK/Challenge.lean`
  - Solution: `Erdos83AKProofs/AK/Solution.lean`
  - Comparator config: `Erdos83AKProofs/AK/comparator.json`
  - Metadata: `Erdos83AKProofs/AK/formalization.yaml`
  - Supporting modules:
    - `Erdos83AKProofs/Shifting.lean` (left-compression via `UV.compression`, potential drop,
      classical Erdős–Ko–Rado by shifting induction)
    - `Erdos83AKProofs/GeneratingSets.lean` (generating cone, minimal generating set, extent,
      disjoint prefix-slice counting)
    - `Erdos83AKProofs/PushingPulling.lean` (top-generator rigidity, pair-swap parity and
      uniformity, coordinate-averaging extent bound)
    - `Erdos83AKProofs/AKCore.lean` (coordinate-reversed complementation duality, prefix symmetry
      transfer, structure theorem `F ⊆ ℱ_{t, r}`)

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

The proved theorem depends only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
