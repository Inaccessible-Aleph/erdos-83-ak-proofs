/-
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos83AKProofs.Shifting

/-!
# Generating Sets, Extent, and Prefix-Slice Counting

This module implements the Ahlswede–Khachatrian (1997) generating-set representation for a
`k`-uniform family `F` on `Fin m`:

* `Erdos83AK.upset`: the `k`-uniform upset `𝒰_k(E) = {A ∈ [m]^(k) | E ⊆ A}`.
* `Erdos83AK.genCone`: the generating cone `𝒞(F) = {E | |E| ≤ k ∧ 𝒰_k(E) ⊆ F}`.
* `Erdos83AK.minGen`: the inclusion-minimal generating set `g(F) = min_⊆ 𝒞(F)`.
* `Erdos83AK.extent` and `Erdos83AK.familyExtent`: the 1-indexed extent `ℓ = max_{E ∈ g(F)}
  (max E + 1)`, so every `E ∈ g(F)` lies in `prefixFinset m ℓ = [0, ℓ)`.
* `Erdos83AK.prefixBasis`, `Erdos83AK.slice`, `Erdos83AK.liftBasis`: exact disjoint slice
  decomposition `F = ⨆_{B ∈ ℬ} slice k ℓ B` with `|slice k ℓ B| = (m - ℓ).choose (k - |B|)`.
-/

@[expose] public section

namespace Erdos83AK

open Finset

/-- The initial segment `{i : Fin m | (i : ℕ) < ℓ}` inside `Fin m`. -/
def prefixFinset (m ℓ : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < ℓ

/-- The `k`-uniform upset `𝒰_k(E)` consisting of all `k`-subsets of `Fin m` containing `E`. -/
def upset {m : ℕ} (k : ℕ) (E : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun A : Finset (Fin m) ↦ A.card = k ∧ E ⊆ A

/-- The generating cone `𝒞(F)` of all subsets `E` of size `≤ k` whose `k`-upset lies in `F`. -/
def genCone {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun E : Finset (Fin m) ↦ E.card ≤ k ∧ upset k E ⊆ F

/-- The inclusion-minimal generating set `g(F)` of `F`. -/
def minGen {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  (genCone k F).filter fun E ↦ ∀ E' ∈ genCone k F, E' ⊆ E → E' = E

/-- The 1-indexed extent of `E`: `max(E) + 1` if `E` is nonempty, and `0` if `E = ∅`. -/
def extent {m : ℕ} (E : Finset (Fin m)) : ℕ :=
  if h : E.Nonempty then (E.max' h : ℕ) + 1 else 0

/-- The maximum extent `ℓ = s⁺(F)` across all minimal generators `E ∈ minGen k F`. -/
def familyExtent {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) : ℕ :=
  (minGen k F).sup extent

/-- The `ℓ`-prefix basis `ℬ`: all subsets `B ⊆ [0, ℓ)` of size `≤ k` containing a minimal
generator of `F`. -/
def prefixBasis {m : ℕ} (k ℓ : ℕ) (F : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  (prefixFinset m ℓ).powerset.filter fun B ↦ B.card ≤ k ∧ ∃ E ∈ minGen k F, E ⊆ B

/-- The `k`-uniform slice `𝒟_ℓ(B)` of all `k`-sets whose intersection with `[0, ℓ)` equals `B`. -/
def slice {m : ℕ} (k ℓ : ℕ) (B : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun A : Finset (Fin m) ↦ A.card = k ∧ A ∩ prefixFinset m ℓ = B

/-- The `k`-uniform family lifted from a prefix basis `ℬ` by taking the union of its slices. -/
def liftBasis {m : ℕ} (k ℓ : ℕ) (ℬ : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  ℬ.biUnion (slice k ℓ)

/--
For any two subsets `E₁, E₂ ⊆ Fin m` of cardinality at most `k` (with `k ≤ m`), there exist
`k`-element supersets `A ⊇ E₁` and `B ⊇ E₂` whose intersection has cardinality at most
`max (E₁ ∩ E₂).card (2 * k - m)`.

- **Intuition**: let `U = univ \ (E₁ ∪ E₂)`. If `(k - |E₁|) + (k - |E₂|) ≤ |U|`, extend `E₁` and
  `E₂` using disjoint subsets of `U`, giving `A ∩ B = E₁ ∩ E₂`. Otherwise, cover all of `U` by
  `A ∪ B` (taking remaining elements from `E₂ \ E₁` and `E₁ \ E₂`), giving `A ∪ B = univ` and
  hence `|A ∩ B| = 2 * k - m`.
- **Necessity of hypotheses**:
  - Without `E₁.card ≤ k` or `E₂.card ≤ k`, `upset k Eᵢ` is empty.
  - Without `k ≤ m`, no `k`-subset of `Fin m` exists.
-/
lemma exists_inter_card_le_max {m k : ℕ} (hkm : k ≤ m) {E₁ E₂ : Finset (Fin m)}
    (h₁ : E₁.card ≤ k) (h₂ : E₂.card ≤ k) :
    ∃ A ∈ upset k E₁, ∃ B ∈ upset k E₂, (A ∩ B).card ≤ max (E₁ ∩ E₂).card (2 * k - m) := by
  let U : Finset (Fin m) := Finset.univ \ (E₁ ∪ E₂)
  let a : ℕ := k - E₁.card
  let b : ℕ := k - E₂.card
  have hU_card : U.card = m - (E₁ ∪ E₂).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hUE₁ : Disjoint E₁ U :=
    disjoint_left.mpr fun x hx hU ↦ (mem_sdiff.mp hU).2 (mem_union_left E₂ hx)
  have hUE₂ : Disjoint E₂ U :=
    disjoint_left.mpr fun x hx hU ↦ (mem_sdiff.mp hU).2 (mem_union_right E₁ hx)
  by_cases hab : a + b ≤ U.card
  · obtain ⟨A', hA'U, hA'c⟩ := exists_subset_card_eq (by omega : a ≤ U.card)
    have hbU : b ≤ (U \ A').card := by
      rw [card_sdiff_of_subset hA'U, hA'c]
      omega
    obtain ⟨B', hB'U, hB'c⟩ := exists_subset_card_eq hbU
    have hB'U' : B' ⊆ U := hB'U.trans sdiff_subset
    have hA'B' : Disjoint A' B' :=
      disjoint_right.mpr fun x hxB hxA ↦ (mem_sdiff.mp (hB'U hxB)).2 hxA
    refine ⟨E₁ ∪ A', ?_, E₂ ∪ B', ?_, ?_⟩
    · rw [upset, mem_filter]
      refine ⟨mem_univ _, ?_, subset_union_left⟩
      rw [card_union_of_disjoint (hUE₁.mono_right hA'U), hA'c]
      omega
    · rw [upset, mem_filter]
      refine ⟨mem_univ _, ?_, subset_union_left⟩
      rw [card_union_of_disjoint (hUE₂.mono_right hB'U'), hB'c]
      omega
    · have hinter : (E₁ ∪ A') ∩ (E₂ ∪ B') = E₁ ∩ E₂ := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx₁ | hxA', hx₂ | hxB'⟩
          · exact ⟨hx₁, hx₂⟩
          · exact absurd hx₁ (disjoint_right.mp hUE₁ (hB'U' hxB'))
          · exact absurd hx₂ (disjoint_right.mp hUE₂ (hA'U hxA'))
          · exact absurd hxB' (disjoint_left.mp hA'B' hxA')
        · rintro ⟨hx₁, hx₂⟩
          exact ⟨Or.inl hx₁, Or.inl hx₂⟩
      rw [hinter]
      exact le_max_left _ _
  · obtain ⟨U₁, hU₁U, hU₁c⟩ := exists_subset_card_eq (Nat.min_le_right a U.card)
    have hrem : (U \ U₁).card ≤ min b U.card := by
      rw [card_sdiff_of_subset hU₁U, hU₁c]
      omega
    have hWle : min b U.card - (U \ U₁).card ≤ U₁.card := by
      rw [card_sdiff_of_subset hU₁U, hU₁c]
      omega
    obtain ⟨W, hWU₁, hWc⟩ := exists_subset_card_eq hWle
    let U₂ : Finset (Fin m) := (U \ U₁) ∪ W
    have hU₂U : U₂ ⊆ U := union_subset sdiff_subset (hWU₁.trans hU₁U)
    have hU₂c : U₂.card = min b U.card := by
      have hdisjW : Disjoint (U \ U₁) W :=
        disjoint_left.mpr fun x hx hxW ↦ (mem_sdiff.mp hx).2 (hWU₁ hxW)
      rw [card_union_of_disjoint hdisjW, hWc]
      omega
    have hU₁₂ : U₁ ∪ U₂ = U := by
      ext x
      simp only [U₂, mem_union, mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, _⟩ | hx)
        · exact hU₁U hx
        · exact hx
        · exact hU₁U (hWU₁ hx)
      · intro hx
        by_cases hx₁ : x ∈ U₁
        · exact Or.inl hx₁
        · exact Or.inr (Or.inl ⟨hx, hx₁⟩)
    have hE₁₂_card1 : (E₁ ∪ E₂).card = E₁.card + (E₂ \ E₁).card := by
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_right]
    have hE₁₂_card2 : (E₁ ∪ E₂).card = E₂.card + (E₁ \ E₂).card := by
      rw [union_comm, ← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_right]
    have hE₁₂_le : (E₁ ∪ E₂).card ≤ m := by
      simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (E₁ ∪ E₂))
    have hD₁le : a - min a U.card ≤ (E₂ \ E₁).card := by omega
    have hD₂le : b - min b U.card ≤ (E₁ \ E₂).card := by omega
    obtain ⟨D₁, hD₁sub, hD₁c⟩ := exists_subset_card_eq hD₁le
    obtain ⟨D₂, hD₂sub, hD₂c⟩ := exists_subset_card_eq hD₂le
    let A : Finset (Fin m) := (E₁ ∪ U₁) ∪ D₁
    let B : Finset (Fin m) := (E₂ ∪ U₂) ∪ D₂
    have hAc : A.card = k := by
      have hd1 : Disjoint E₁ U₁ := hUE₁.mono_right hU₁U
      have hd2 : Disjoint (E₁ ∪ U₁) D₁ := by
        rw [disjoint_union_left]
        refine ⟨disjoint_right.mpr fun x hxD hxE₁ ↦ (mem_sdiff.mp (hD₁sub hxD)).2 hxE₁, ?_⟩
        exact (hUE₂.symm.mono_left hU₁U).mono_right (hD₁sub.trans sdiff_subset)
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hU₁c, hD₁c]
      omega
    have hBc : B.card = k := by
      have hd1 : Disjoint E₂ U₂ := hUE₂.mono_right hU₂U
      have hd2 : Disjoint (E₂ ∪ U₂) D₂ := by
        rw [disjoint_union_left]
        refine ⟨disjoint_right.mpr fun x hxD hxE₂ ↦ (mem_sdiff.mp (hD₂sub hxD)).2 hxE₂, ?_⟩
        exact (hUE₁.symm.mono_left hU₂U).mono_right (hD₂sub.trans sdiff_subset)
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hU₂c, hD₂c]
      omega
    have huniv : A ∪ B = Finset.univ := by
      ext x
      simp only [mem_univ, iff_true]
      by_cases hx₁ : x ∈ E₁
      · exact mem_union_left B (mem_union_left D₁ (mem_union_left U₁ hx₁))
      · by_cases hx₂ : x ∈ E₂
        · exact mem_union_right A (mem_union_left D₂ (mem_union_left U₂ hx₂))
        · have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ x, by simp [hx₁, hx₂]⟩
          rw [← hU₁₂, mem_union] at hxU
          rcases hxU with hxU₁ | hxU₂
          · exact mem_union_left B (mem_union_left D₁ (mem_union_right E₁ hxU₁))
          · exact mem_union_right A (mem_union_left D₂ (mem_union_right E₂ hxU₂))
    refine ⟨A, mem_filter.mpr ⟨mem_univ _, hAc, subset_union_left.trans subset_union_left⟩,
      B, mem_filter.mpr ⟨mem_univ _, hBc, subset_union_left.trans subset_union_left⟩, ?_⟩
    have hci := card_union_add_card_inter A B
    rw [huniv, card_univ, Fintype.card_fin, hAc, hBc] at hci
    exact (by omega : (A ∩ B).card ≤ 2 * k - m).trans (le_max_right _ _)

/--
When `2 * k - t < m`, the generating cone `genCone k F` of any `t`-intersecting family `F` is
itself `t`-intersecting.

- **Intuition**: if `E₁, E₂ ∈ genCone k F` had `|E₁ ∩ E₂| < t`, then `exists_inter_card_le_max`
  would produce `A ∈ upset k E₁ ⊆ F` and `B ∈ upset k E₂ ⊆ F` with `|A ∩ B| < t`, contradicting
  `IsTIntersecting t F`.
- **Necessity of hypotheses**:
  - Without `2 * k - t < m`, take `m = 2 * k - t`: then `F = [m]^(k)` is `t`-intersecting and
    `∅ ∈ genCone k F`, violating `t ≤ (∅ ∩ ∅).card` for `t ≥ 1`.
-/
lemma genCone_tIntersecting {m k t : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hI : IsTIntersecting t F) :
    IsTIntersecting t (genCone k F) := by
  intro E₁ hE₁ E₂ hE₂
  obtain ⟨_, h₁c, h₁u⟩ := mem_filter.mp hE₁
  obtain ⟨_, h₂c, h₂u⟩ := mem_filter.mp hE₂
  obtain ⟨A, hA, B, hB, hle⟩ := exists_inter_card_le_max hkm h₁c h₂c
  have htAB : t ≤ (A ∩ B).card := hI A (h₁u hA) B (h₂u hB)
  omega

/--
When `2 * k - t < m` and `F` is `t`-intersecting, every `E ∈ genCone k F` has size at least `t`.

- **Intuition**: apply `genCone_tIntersecting` to the pair `(E, E)`.
- **Necessity of hypotheses**: same counterexample as `genCone_tIntersecting` (`∅ ∈ genCone k F`
  when `m = 2 * k - t`).
-/
lemma card_ge_t_of_mem_genCone {m k t : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hI : IsTIntersecting t F) {E : Finset (Fin m)}
    (hE : E ∈ genCone k F) : t ≤ E.card := by
  simpa using genCone_tIntersecting hkm hm hI E hE E hE

/--
The generating cone `genCone k F` is upward-closed up to cardinality `k`.

- **Intuition**: `E ⊆ E'` implies `upset k E' ⊆ upset k E ⊆ F`.
- **Necessity of hypotheses**: `E'.card ≤ k` is part of the definition of `genCone k F`.
-/
lemma genCone_superset {m k : ℕ} {F : Finset (Finset (Fin m))} {E E' : Finset (Fin m)}
    (hE : E ∈ genCone k F) (hsub : E ⊆ E') (hcard : E'.card ≤ k) : E' ∈ genCone k F := by
  obtain ⟨_, _, hu⟩ := mem_filter.mp hE
  refine mem_filter.mpr ⟨mem_univ _, hcard, fun A hA ↦ hu ?_⟩
  obtain ⟨_, hAc, hEA⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨mem_univ _, hAc, hsub.trans hEA⟩

/--
If `F` is left-compressed, then its generating cone `genCone k F` is also left-compressed.

- **Intuition**: given `E ∈ genCone k F`, `i < j`, `i ∉ E`, `j ∈ E`, let `E' = insert i (E.erase
  j)` and take `A ∈ upset k E'`. If `j ∈ A`, then `E ⊆ A` so `A ∈ F`. If `j ∉ A`, then
  `B = insert j (A.erase i)` satisfies `B ∈ upset k E ⊆ F`, and left-compression of `F` yields
  `A = insert i (B.erase j) ∈ F`.
- **Necessity of hypotheses**: without `IsLeftCompressed F`, `F = {{1}}` (`k = 1, m = 2`) has
  `{1} ∈ genCone 1 F` but `{0} ∉ genCone 1 F`.
-/
lemma genCone_leftCompressed {m k : ℕ} {F : Finset (Finset (Fin m))}
    (hL : IsLeftCompressed F) : IsLeftCompressed (genCone k F) := by
  intro i j hij E hE hi hj
  obtain ⟨_, hEc, hEu⟩ := mem_filter.mp hE
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · rw [card_insert_of_notMem (fun h ↦ hi (mem_of_mem_erase h)), card_erase_add_one hj]
    exact hEc
  · intro A hA
    obtain ⟨_, hAc, hE'A⟩ := mem_filter.mp hA
    by_cases hjA : j ∈ A
    · refine hEu (mem_filter.mpr ⟨mem_univ _, hAc, fun x hxE ↦ ?_⟩)
      by_cases hxj : x = j
      · exact hxj ▸ hjA
      · exact hE'A (mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxE⟩))
    · have hiA : i ∈ A := hE'A (mem_insert_self i _)
      let B : Finset (Fin m) := insert j (A.erase i)
      have hBc : B.card = k := by
        rw [card_insert_of_notMem (fun h ↦ hjA (mem_of_mem_erase h)), card_erase_add_one hiA, hAc]
      have hEB : E ⊆ B := by
        intro x hxE
        by_cases hxj : x = j
        · exact hxj ▸ mem_insert_self j _
        · have hxi : x ≠ i := fun h ↦ hi (h ▸ hxE)
          have hxE' : x ∈ A := hE'A (mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxE⟩))
          exact mem_insert_of_mem (mem_erase.mpr ⟨hxi, hxE'⟩)
      have hBF : B ∈ F := hEu (mem_filter.mpr ⟨mem_univ _, hBc, hEB⟩)
      have hiB : i ∉ B := by
        simp [B, ne_of_lt hij]
      have hjB : j ∈ B := mem_insert_self j _
      have hshift : insert i (B.erase j) ∈ F := hL hij B hBF hiB hjB
      have hEq : insert i (B.erase j) = A := by
        ext x
        simp only [B, mem_insert, mem_erase]
        constructor
        · rintro (rfl | ⟨hxj, rfl | ⟨_, hxA⟩⟩)
          · exact hiA
          · exact absurd rfl hxj
          · exact hxA
        · intro hxA
          by_cases hxi : x = i
          · exact Or.inl hxi
          · have hxj : x ≠ j := fun h ↦ hjA (h ▸ hxA)
            exact Or.inr ⟨hxj, Or.inr ⟨hxi, hxA⟩⟩
      rwa [hEq] at hshift

/-- Every minimal generator belongs to the generating cone. -/
lemma minGen_subset_genCone {m k : ℕ} (F : Finset (Finset (Fin m))) :
    minGen k F ⊆ genCone k F :=
  filter_subset _ _

/-- Distinct elements of `minGen k F` are incomparable under subset inclusion. -/
lemma minGen_antichain {m k : ℕ} {F : Finset (Finset (Fin m))} {E₁ E₂ : Finset (Fin m)}
    (h₁ : E₁ ∈ minGen k F) (h₂ : E₂ ∈ minGen k F) (hsub : E₁ ⊆ E₂) : E₁ = E₂ :=
  (mem_filter.mp h₂).2 E₁ (mem_filter.mp h₁).1 hsub

/--
Every element of `genCone k F` contains at least one minimal generator in `minGen k F`.

- **Intuition**: pick a subset `E' ⊆ E` in `genCone k F` of minimum cardinality; any `E'' ⊆ E'`
  in `genCone k F` has `|E''| ≥ |E'|`, hence `E'' = E'`.
- **Necessity of hypotheses**: `E ∈ genCone k F` guarantees nonemptiness of `{E' ∈ genCone k F |
  E' ⊆ E}`.
-/
lemma exists_minGen_subset_of_mem_genCone {m k : ℕ} {F : Finset (Finset (Fin m))}
    {E : Finset (Fin m)} (hE : E ∈ genCone k F) :
    ∃ E₀ ∈ minGen k F, E₀ ⊆ E := by
  let S : Finset (Finset (Fin m)) := (genCone k F).filter fun E' ↦ E' ⊆ E
  have hES : E ∈ S := mem_filter.mpr ⟨hE, Subset.refl E⟩
  obtain ⟨E₀, hE₀S, hmin⟩ := exists_min_image S Finset.card ⟨E, hES⟩
  obtain ⟨hE₀c, hE₀sub⟩ := mem_filter.mp hE₀S
  refine ⟨E₀, mem_filter.mpr ⟨hE₀c, fun E' hE' hsub ↦ ?_⟩, hE₀sub⟩
  have hE'S : E' ∈ S := mem_filter.mpr ⟨hE', hsub.trans hE₀sub⟩
  exact eq_of_subset_of_card_le hsub (hmin E' hE'S)

/--
For a `k`-uniform family `F`, a set `A` belongs to `F` if and only if `|A| = k` and `A` contains
some minimal generator `E ∈ minGen k F`.

- **Intuition**: if `A ∈ F`, then `A ∈ genCone k F` (`upset k A = {A}`), so
  `exists_minGen_subset_of_mem_genCone` finds `E ⊆ A` in `minGen k F`. Conversely, `E ∈ minGen k F`
  implies `A ∈ upset k E ⊆ F`.
- **Necessity of hypotheses**: without `IsUniform k F`, a member `A ∈ F` with `|A| ≠ k` cannot
  satisfy `A.card = k`.
-/
lemma mem_iff_exists_minGen {m k : ℕ} {F : Finset (Finset (Fin m))} (hU : IsUniform k F)
    (A : Finset (Fin m)) :
    A ∈ F ↔ A.card = k ∧ ∃ E ∈ minGen k F, E ⊆ A := by
  constructor
  · intro hA
    have hAc : A.card = k := hU A hA
    have hAg : A ∈ genCone k F := by
      refine mem_filter.mpr ⟨mem_univ _, le_of_eq hAc, fun B hB ↦ ?_⟩
      obtain ⟨_, hBc, hAB⟩ := mem_filter.mp hB
      have hEq : A = B := eq_of_subset_of_card_le hAB (by omega)
      exact hEq ▸ hA
    exact ⟨hAc, exists_minGen_subset_of_mem_genCone hAg⟩
  · rintro ⟨hAc, E, hE, hEA⟩
    exact (mem_filter.mp (minGen_subset_genCone F hE)).2.2 (mem_filter.mpr ⟨mem_univ _, hAc, hEA⟩)

/--
If a `k`-uniform family `F` is nonempty, then `minGen k F` is nonempty.

- **Intuition**: any `A ∈ F` contains a minimal generator by `mem_iff_exists_minGen`.
- **Necessity of hypotheses**: for `F = ∅`, `genCone k ∅ = ∅` (when `k ≤ m`), so `minGen k ∅ = ∅`.
-/
lemma minGen_nonempty {m k : ℕ} {F : Finset (Finset (Fin m))} (hU : IsUniform k F)
    (hne : F.Nonempty) : (minGen k F).Nonempty := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨_, E, hE, _⟩ := (mem_iff_exists_minGen hU A).mp hA
  exact ⟨E, hE⟩

/--
Every element of `E` lies in `prefixFinset m (extent E)`, and hence every `E ∈ minGen k F` is a
subset of `prefixFinset m (familyExtent k F)`.

- **Intuition**: by definition of `extent`, every `x ∈ E` satisfies `x ≤ E.max' _ < extent E ≤
  familyExtent k F`.
- **Necessity of hypotheses**: `E ∈ minGen k F` ensures `extent E ≤ familyExtent k F`.
-/
lemma subset_prefixFinset_of_mem_minGen {m k : ℕ} {F : Finset (Finset (Fin m))}
    {E : Finset (Fin m)} (hE : E ∈ minGen k F) :
    E ⊆ prefixFinset m (familyExtent k F) := by
  intro x hx
  rw [prefixFinset, mem_filter]
  refine ⟨mem_univ x, ?_⟩
  have hne : E.Nonempty := ⟨x, hx⟩
  have hle1 : (x : ℕ) ≤ (E.max' hne : ℕ) := le_max' E x hx
  have hle2 : extent E ≤ familyExtent k F := le_sup (f := extent) hE
  simp only [extent, dite_eq_left hne] at hle2
  omega

/-- The extent `familyExtent k F` never exceeds `m`. -/
lemma familyExtent_le {m k : ℕ} (F : Finset (Finset (Fin m))) :
    familyExtent k F ≤ m := by
  refine Finset.sup_le fun E _ ↦ ?_
  unfold extent
  split_ifs with hne
  · exact (E.max' hne).isLt
  · exact Nat.zero_le m

/--
Whenever `familyExtent k F > 0`, there exists a minimal generator `E ∈ minGen k F` containing the
top coordinate `s = ⟨familyExtent k F - 1, _⟩`.

- **Intuition**: since `minGen k F` is finite and its `sup extent` is positive, the supremum is
  attained at some nonempty `E ∈ minGen k F`, whose maximum element is `familyExtent k F - 1`.
- **Necessity of hypotheses**: if `familyExtent k F = 0` (e.g. `minGen k F = ∅` or `{∅}`), no
  generator contains any coordinate.
-/
lemma exists_top_mem_minGen {m k : ℕ} {F : Finset (Finset (Fin m))}
    (hpos : 0 < familyExtent k F) :
    ∃ E ∈ minGen k F, (⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩ : Fin m) ∈ E := by
  have hne : (minGen k F).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [familyExtent, h] at hpos
  obtain ⟨E, hE, hmax⟩ := exists_max_image (minGen k F) extent hne
  have hEq : extent E = familyExtent k F :=
    le_antisymm (le_sup (f := extent) hE) (Finset.sup_le hmax)
  have hEne : E.Nonempty := by
    by_contra h
    simp [extent, h] at hEq
    omega
  have hval : (E.max' hEne : ℕ) = familyExtent k F - 1 := by
    simp only [extent, dite_eq_left hEne] at hEq
    omega
  have hfin : (⟨familyExtent k F - 1, by have := familyExtent_le (k := k) F; omega⟩ : Fin m) =
      E.max' hEne := Fin.ext hval.symm
  exact ⟨E, hE, hfin ▸ max'_mem E hEne⟩

/--
The cardinality of `prefixFinset m ℓ` is `min m ℓ`, and its complement has cardinality `m - ℓ`.
-/
lemma card_compl_prefixFinset (m ℓ : ℕ) :
    (Finset.univ \ prefixFinset m ℓ).card = m - ℓ := by
  have hpre : (prefixFinset m ℓ).card = min m ℓ := by
    have hcard : (prefixFinset m ℓ).card = (Finset.univ : Finset (Fin (min m ℓ))).card := by
      refine card_bij (fun x hx ↦ ⟨x.1, Nat.lt_min.mpr ⟨x.2, (mem_filter.mp hx).2⟩⟩) ?_ ?_ ?_
      · intro _ _
        exact mem_univ _
      · intro x _ y _ hxy
        exact Fin.ext (congrArg (Fin.val : Fin (min m ℓ) → ℕ) hxy)
      · intro y _
        refine ⟨⟨y.1, lt_of_lt_of_le y.2 (Nat.min_le_left _ _)⟩, ?_, Fin.ext rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le y.2 (Nat.min_le_right _ _)⟩
    rw [hcard, card_univ, Fintype.card_fin]
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hpre]
  omega

/--
For every `B ⊆ prefixFinset m ℓ` with `B.card ≤ k`, the slice `slice k ℓ B` has exact cardinality
`(m - ℓ).choose (k - B.card)`.

- **Intuition**: a `k`-set `A` with `A ∩ [0, ℓ) = B` is uniquely determined by its tail
  `C = A \ [0, ℓ)`, an arbitrary `(k - |B|)`-subset of `univ \ [0, ℓ)` (which has size `m - ℓ`).
- **Necessity of hypotheses**:
  - Without `B ⊆ prefixFinset m ℓ`, `slice k ℓ B = ∅` while `(m - ℓ).choose (k - |B|)` can be `> 0`.
  - Without `B.card ≤ k`, `slice k ℓ B = ∅` while `k - B.card = 0` in `ℕ` gives `.choose 0 = 1`.
-/
lemma card_slice {m k ℓ : ℕ} {B : Finset (Fin m)}
    (hB : B ⊆ prefixFinset m ℓ) (hBk : B.card ≤ k) :
    (slice k ℓ B).card = (m - ℓ).choose (k - B.card) := by
  let P : Finset (Fin m) := prefixFinset m ℓ
  let T : Finset (Finset (Fin m)) := (Finset.univ \ P).powersetCard (k - B.card)
  have hbij : (slice k ℓ B).card = T.card := by
    refine card_bij (fun A _ ↦ A \ P) ?_ ?_ ?_
    · intro A hA
      obtain ⟨_, hAc, hAP⟩ := mem_filter.mp hA
      rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ A) (Subset.refl P), ?_⟩
      have hsplit : (A \ P).card + (A ∩ P).card = A.card := card_sdiff_add_card_inter A P
      rw [hAP, hAc] at hsplit
      omega
    · intro A₁ hA₁ A₂ hA₂ hEq
      have h1 : A₁ ∩ P = B := (mem_filter.mp hA₁).2.2
      have h2 : A₂ ∩ P = B := (mem_filter.mp hA₂).2.2
      rw [← sdiff_union_inter A₁ P, ← sdiff_union_inter A₂ P, hEq, h1, h2]
    · intro C hC
      obtain ⟨hCsub, hCc⟩ := mem_powersetCard.mp hC
      have hdisj : Disjoint B C :=
        disjoint_right.mpr fun x hxC hxB ↦ (mem_sdiff.mp (hCsub hxC)).2 (hB hxB)
      have hCP : C ∩ P = ∅ := by
        ext x
        simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hxC hxP
        exact (mem_sdiff.mp (hCsub hxC)).2 hxP
      refine ⟨B ∪ C, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hdisj, hCc]
        omega
      · rw [union_inter_distrib_right, inter_eq_left.mpr hB, hCP, union_empty]
      · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hB, empty_union]
        exact sdiff_eq_self_iff_disjoint.mpr (disjoint_iff_inter_eq_empty.mpr hCP)
  rw [hbij, card_powersetCard, card_compl_prefixFinset]

/-- Every set in `liftBasis k ℓ ℬ` has cardinality `k`. -/
lemma isUniform_liftBasis {m k ℓ : ℕ} (ℬ : Finset (Finset (Fin m))) :
    IsUniform k (liftBasis k ℓ ℬ) := by
  intro A hA
  obtain ⟨B, _, hAB⟩ := mem_biUnion.mp hA
  exact (mem_filter.mp hAB).2.1

/--
If a prefix basis `ℬ` is `t`-intersecting, then its lift `liftBasis k ℓ ℬ` is `t`-intersecting.

- **Intuition**: if `A₁ ∈ slice k ℓ B₁` and `A₂ ∈ slice k ℓ B₂`, then `B₁ ∩ B₂ ⊆ A₁ ∩ A₂`.
- **Necessity of hypotheses**: without `IsTIntersecting t ℬ`, two sets in `ℬ` with small
  intersection can lift to `k`-sets with intersection `< t` when `m - ℓ` is large.
-/
lemma isTIntersecting_liftBasis {m k ℓ t : ℕ} {ℬ : Finset (Finset (Fin m))}
    (hI : IsTIntersecting t ℬ) : IsTIntersecting t (liftBasis k ℓ ℬ) := by
  intro A₁ hA₁ A₂ hA₂
  obtain ⟨B₁, hB₁, hA₁B₁⟩ := mem_biUnion.mp hA₁
  obtain ⟨B₂, hB₂, hA₂B₂⟩ := mem_biUnion.mp hA₂
  have h1 : B₁ ⊆ A₁ := (mem_filter.mp hA₁B₁).2.2 ▸ inter_subset_left
  have h2 : B₂ ⊆ A₂ := (mem_filter.mp hA₂B₂).2.2 ▸ inter_subset_left
  exact (hI B₁ hB₁ B₂ hB₂).trans (card_le_card (inter_subset_inter h1 h2))

/--
For any family `ℬ` of subsets of `prefixFinset m ℓ` of size at most `k`, the lifted family
`liftBasis k ℓ ℬ` has exact cardinality `∑ B ∈ ℬ, (m - ℓ).choose (k - B.card)`.

- **Intuition**: the slices `slice k ℓ B` are pairwise disjoint because `A ∩ [0, ℓ)` uniquely
  recovers `B`, and each slice has cardinality `(m - ℓ).choose (k - |B|)` by `card_slice`.
- **Necessity of hypotheses**: same as `card_slice` for every `B ∈ ℬ`.
-/
lemma card_liftBasis {m k ℓ : ℕ} {ℬ : Finset (Finset (Fin m))}
    (hℬ : ∀ B ∈ ℬ, B ⊆ prefixFinset m ℓ ∧ B.card ≤ k) :
    (liftBasis k ℓ ℬ).card = ∑ B ∈ ℬ, (m - ℓ).choose (k - B.card) := by
  rw [liftBasis, card_biUnion]
  · exact sum_congr rfl fun B hB ↦ card_slice (hℬ B hB).1 (hℬ B hB).2
  · intro B₁ _ B₂ _ hne
    exact disjoint_left.mpr fun A hA₁ hA₂ ↦
      hne ((mem_filter.mp hA₁).2.2.symm.trans (mem_filter.mp hA₂).2.2)

/--
A `k`-uniform family `F` is recovered identically as `liftBasis k ℓ (prefixBasis k ℓ F)` for
`ℓ = familyExtent k F`.

- **Intuition**: every minimal generator `E ∈ minGen k F` lies inside `prefixFinset m ℓ`, so
  `E ⊆ A` depends solely on `B = A ∩ prefixFinset m ℓ`, giving `A ∈ F ↔ B ∈ prefixBasis k ℓ F`.
- **Necessity of hypotheses**:
  - Without `IsUniform k F`, `liftBasis` only collects `k`-subsets.
  - Using any `ℓ < familyExtent k F` would miss generators containing elements `≥ ℓ`.
-/
lemma liftBasis_prefixBasis_eq {m k : ℕ} {F : Finset (Finset (Fin m))} (hU : IsUniform k F) :
    liftBasis k (familyExtent k F) (prefixBasis k (familyExtent k F) F) = F := by
  ext A
  rw [liftBasis, mem_biUnion, mem_iff_exists_minGen hU]
  constructor
  · rintro ⟨B, hB, hAB⟩
    obtain ⟨_, _, E, hE, hEB⟩ := mem_filter.mp hB
    obtain ⟨_, hAc, hAP⟩ := mem_filter.mp hAB
    exact ⟨hAc, E, hE, hEB.trans (hAP ▸ inter_subset_left)⟩
  · rintro ⟨hAc, E, hE, hEA⟩
    let B : Finset (Fin m) := A ∩ prefixFinset m (familyExtent k F)
    refine ⟨B, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_, E, hE, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, hAc, rfl⟩⟩
    · exact (card_le_card inter_subset_left).trans (le_of_eq hAc)
    · exact subset_inter hEA (subset_prefixFinset_of_mem_minGen hE)

end Erdos83AK
