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

public import Erdos83AKProofs.PushingPulling

/-!
# Complementation Duality and the Ahlswede–Khachatrian Structure Theorem

This module closes the core structural theorem for maximum left-compressed `k`-uniform
`t`-intersecting families `F` on `Fin m` (`2 ≤ t < k`, `2 * k - t + 2 ≤ m`):

* `Erdos83AK.franklFamily`: the canonical `(t, r)`-Frankl family
  `ℱ_{t, r} = {A ∈ [m]^(k) | |A ∩ [0, t + 2r)| ≥ t + r}`.
* `Erdos83AK.dualFamily`: the coordinate-reversed complement `A ↦ univ \ rev(A)`, which maps a
  maximum left-compressed `(k, t)`-family to a maximum left-compressed
  `(m - k, m + t - 2 * k)`-family.
* `Erdos83AK.isSymmetricOnPrefix_of_dualExtent`: if `dualFamily F` has extent `ℓ̃`, then `F` is
  invariant under all permutations of `Fin m` fixing `[m - ℓ̃, m)` pointwise.
* `Erdos83AK.ak_structure_theorem`: combining `extent_bound` for `F` and `dualFamily F` yields
  `ℓ + ℓ̃ ≤ m + 2` (with same parity as `m`), forcing symmetry on `[0, ℓ)` or `[0, ℓ - 2)` and
  hence `F ⊆ franklFamily m k t r` for some `r : ℕ`.
-/

@[expose] public section

namespace Erdos83AK

open Finset

/-- The canonical `(t, r)`-Frankl family of `k`-subsets of `Fin m` containing at least `t + r`
elements from the initial segment `[0, t + 2 * r)`. -/
def franklFamily (m k t r : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun A : Finset (Fin m) ↦
    A.card = k ∧ t + r ≤ (A.filter fun i : Fin m ↦ (i : ℕ) < t + 2 * r).card

/-- The coordinate-reversed complement `A ↦ univ \ rev(A)` on `Fin m`. -/
def dualSet {m : ℕ} (A : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ \ A.map Fin.revPerm.toEmbedding

/-- The dual family `F̃ = {univ \ rev(A) | A ∈ F}`. -/
def dualFamily {m : ℕ} (F : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  F.image dualSet

/-- `F` is symmetric on the initial segment `[0, u)` if it is closed under every permutation of
`Fin m` that fixes all coordinates `x ≥ u`. -/
def IsSymmetricOnPrefix {m : ℕ} (u : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), (∀ x : Fin m, u ≤ (x : ℕ) → σ x = x) →
    ∀ A ∈ F, A.map σ.toEmbedding ∈ F

private lemma mem_dualSet {m : ℕ} {A : Finset (Fin m)} {x : Fin m} :
    x ∈ dualSet A ↔ x.rev ∉ A := by
  simp only [dualSet, mem_sdiff, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    Fin.revPerm_apply]
  constructor
  · intro h hx
    exact h ⟨x.rev, hx, Fin.rev_rev x⟩
  · rintro h ⟨y, hy, hyx⟩
    exact h (by rw [← hyx, Fin.rev_rev]; exact hy)

private lemma card_prefixFinset_eq {m ℓ : ℕ} (h : ℓ ≤ m) :
    (prefixFinset m ℓ).card = ℓ := by
  have hc := card_compl_prefixFinset m ℓ
  have hs := card_sdiff_of_subset (subset_univ (prefixFinset m ℓ))
  rw [card_univ, Fintype.card_fin] at hs
  have hle : (prefixFinset m ℓ).card ≤ m := by
    simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (prefixFinset m ℓ))
  omega

/-- `dualSet` is an involution on `Finset (Fin m)`. -/
lemma dualSet_involutive {m : ℕ} : Function.Involutive (@dualSet m) := by
  intro A
  ext x
  simp [mem_dualSet, Fin.rev_rev]

/-- `dualSet A` has cardinality `m - A.card`. -/
lemma card_dualSet {m : ℕ} (A : Finset (Fin m)) : (dualSet A).card = m - A.card := by
  rw [dualSet, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_map]

/-- `dualFamily` is an involution on `Finset (Finset (Fin m))` and preserves cardinality. -/
lemma dualFamily_involutive {m : ℕ} : Function.Involutive (@dualFamily m) := by
  intro F
  ext A
  simp only [dualFamily, mem_image]
  constructor
  · rintro ⟨B, ⟨C, hCF, rfl⟩, hBC⟩
    rw [dualSet_involutive C] at hBC
    exact hBC ▸ hCF
  · intro hA
    exact ⟨dualSet A, ⟨A, hA, rfl⟩, dualSet_involutive A⟩

lemma card_dualFamily {m : ℕ} (F : Finset (Finset (Fin m))) : (dualFamily F).card = F.card :=
  card_image_of_injective F dualSet_involutive.injective

private lemma isUniform_dualFamily {m k : ℕ} {F : Finset (Finset (Fin m))}
    (hU : IsUniform k F) : IsUniform (m - k) (dualFamily F) := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  rw [card_dualSet, hU A hA]

private lemma isTIntersecting_dualFamily {m k t : ℕ} {F : Finset (Finset (Fin m))}
    (hU : IsUniform k F) (hI : IsTIntersecting t F) :
    IsTIntersecting (m + t - 2 * k) (dualFamily F) := by
  intro B₁ hB₁ B₂ hB₂
  obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
  obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
  have hEq : dualSet A₁ ∩ dualSet A₂ = Finset.univ \ (A₁ ∪ A₂).map Fin.revPerm.toEmbedding := by
    ext x
    simp only [mem_inter, mem_dualSet, mem_sdiff, mem_univ, true_and, mem_map, mem_union,
      Equiv.coe_toEmbedding, Fin.revPerm_apply]
    constructor
    · rintro ⟨h1, h2⟩ ⟨y, hy1 | hy2, hyx⟩
      · exact h1 (by rw [← hyx, Fin.rev_rev]; exact hy1)
      · exact h2 (by rw [← hyx, Fin.rev_rev]; exact hy2)
    · intro h
      exact ⟨fun h1 ↦ h ⟨x.rev, Or.inl h1, Fin.rev_rev x⟩,
        fun h2 ↦ h ⟨x.rev, Or.inr h2, Fin.rev_rev x⟩⟩
  rw [hEq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_map]
  have hci := card_union_add_card_inter A₁ A₂
  rw [hU A₁ hA₁, hU A₂ hA₂] at hci
  have ht := hI A₁ hA₁ A₂ hA₂
  omega

/--
`dualFamily` maps a `k`-uniform `t`-intersecting family to an `(m - k)`-uniform
`(m + t - 2 * k)`-intersecting family, preserving both maximality and left-compression.

- **Intuition**:
  - Cardinality: `|univ \ rev(A)| = m - k`.
  - Intersection: `|(univ \ rev(A)) ∩ (univ \ rev(B))| = m - |A ∪ B| = m + |A ∩ B| - 2k`.
  - Maximality: `dualFamily` is a cardinality-preserving involution between the two classes.
  - Left-compression: `i < j` implies `rev(j) < rev(i)`, and `i ∉ dualSet A ∧ j ∈ dualSet A`
    translates to `rev(j) ∉ A ∧ rev(i) ∈ A`, so left-shifting `A` at `(rev j, rev i)` yields the
    left-shift of `dualSet A` at `(i, j)`.
- **Necessity of hypotheses**: `2 * k - t ≤ m` ensures `m + t - 2 * k` does not truncate in `ℕ`
  when inverting the correspondence `(m - k, m + t - 2 * k) ↦ (k, t)`.
-/
lemma isMaxTIntersecting_dualFamily {m k t : ℕ} (hkm : k ≤ m) (h2 : 2 * k - t ≤ m)
    {F : Finset (Finset (Fin m))} (hM : IsMaxTIntersecting k t F) :
    IsMaxTIntersecting (m - k) (m + t - 2 * k) (dualFamily F) := by
  refine ⟨isUniform_dualFamily hM.1, isTIntersecting_dualFamily hM.1 hM.2.1, ?_⟩
  intro G hUG hIG
  have hU' : IsUniform k (dualFamily G) := by
    have h := isUniform_dualFamily hUG
    have hk : m - (m - k) = k := by omega
    rwa [hk] at h
  have hI' : IsTIntersecting t (dualFamily G) := by
    have h := isTIntersecting_dualFamily hUG hIG
    have ht : m + (m + t - 2 * k) - 2 * (m - k) = t := by omega
    rwa [ht] at h
  rw [card_dualFamily, ← card_dualFamily G]
  exact hM.2.2 (dualFamily G) hU' hI'

lemma isLeftCompressed_dualFamily {m : ℕ} {F : Finset (Finset (Fin m))}
    (hL : IsLeftCompressed F) : IsLeftCompressed (dualFamily F) := by
  intro i j hij B hB hiB hjB
  obtain ⟨A, hAF, rfl⟩ := mem_image.mp hB
  have hiA : i.rev ∈ A := by
    by_contra h
    exact hiB (mem_dualSet.mpr h)
  have hjA : j.rev ∉ A := mem_dualSet.mp hjB
  have hrev_lt : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hA'F : insert j.rev (A.erase i.rev) ∈ F := hL hrev_lt A hAF hjA hiA
  refine mem_image.mpr ⟨insert j.rev (A.erase i.rev), hA'F, ?_⟩
  ext x
  simp only [mem_dualSet, mem_insert, mem_erase, not_or, not_and]
  have hij_ne : i ≠ j := ne_of_lt hij
  constructor
  · rintro ⟨hxj, hxi⟩
    by_cases h : x = i
    · exact Or.inl h
    · refine Or.inr ⟨fun hxj' ↦ hxj (by rw [hxj']), ?_⟩
      exact hxi (fun h' ↦ h (Fin.rev_injective h'))
  · rintro (rfl | ⟨hxj, hxA⟩)
    · exact ⟨fun h ↦ hij_ne (Fin.rev_injective h), fun h ↦ absurd rfl h⟩
    · exact ⟨fun h ↦ hxj (Fin.rev_injective h), fun _ ↦ hxA⟩

/--
Symmetry transfer from the dual extent: if `F` is `k`-uniform and `ℓ̃ = familyExtent (m - k)
(dualFamily F)`, then `F` is symmetric on the prefix `[0, m - ℓ̃)`.

- **Intuition**: every minimal generator of `dualFamily F` lies in `[0, ℓ̃)`, so membership in
  `dualFamily F` depends only on coordinates `< ℓ̃`. Any permutation `σ` fixing `[m - ℓ̃, m)`
  pointwise conjugates under `Fin.revPerm` to a permutation fixing `[0, ℓ̃)` pointwise, which
  therefore preserves `dualFamily F` and hence `F`.
- **Necessity of hypotheses**: `IsUniform k F` ensures `dualFamily F` is `(m - k)`-uniform and
  governed by `minGen (m - k) (dualFamily F)`.
-/
lemma isSymmetricOnPrefix_of_dualExtent {m k : ℕ} {F : Finset (Finset (Fin m))}
    (hU : IsUniform k F) :
    IsSymmetricOnPrefix (m - familyExtent (m - k) (dualFamily F)) F := by
  let ℓd := familyExtent (m - k) (dualFamily F)
  intro σ hσ A hA
  have hUd : IsUniform (m - k) (dualFamily F) := isUniform_dualFamily hU
  have hBd : dualSet A ∈ dualFamily F := mem_image.mpr ⟨A, hA, rfl⟩
  obtain ⟨_, E, hEm, hEB⟩ := (mem_iff_exists_minGen hUd (dualSet A)).mp hBd
  have hB'd : dualSet (A.map σ.toEmbedding) ∈ dualFamily F := by
    rw [mem_iff_exists_minGen hUd]
    refine ⟨?_, E, hEm, ?_⟩
    · rw [card_dualSet, card_map, hU A hA]
    · intro y hyE
      have hypre : (y : ℕ) < ℓd := (mem_filter.mp (subset_prefixFinset_of_mem_minGen hEm hyE)).2
      have hrev_ge : m - ℓd ≤ (y.rev : ℕ) := by
        rw [Fin.val_rev]
        omega
      have hfix : σ y.rev = y.rev := hσ y.rev hrev_ge
      rw [mem_dualSet]
      intro hyA
      obtain ⟨z, hzA, hzy⟩ := mem_map.mp hyA
      have hz_eq : z = y.rev := σ.injective (hzy.trans hfix.symm)
      exact mem_dualSet.mp (hEB hyE) (hz_eq ▸ hzA)
  have hmem : A.map σ.toEmbedding ∈ dualFamily (dualFamily F) :=
    mem_image.mpr ⟨dualSet (A.map σ.toEmbedding), hB'd, dualSet_involutive _⟩
  rwa [dualFamily_involutive F] at hmem

/--
Prefix symmetry of `F` transfers directly to its generating cone `genCone k F`.

- **Intuition**: `upset k (E.map σ) = (upset k E).image (·.map σ)`, so if `σ` preserves `F` and
  `upset k E ⊆ F`, then `upset k (E.map σ) ⊆ F`.
- **Necessity of hypotheses**: `IsSymmetricOnPrefix u F` is the exact symmetry inherited by
  `genCone k F`.
-/
lemma genCone_symmetric_of_symmetric {m k u : ℕ} {F : Finset (Finset (Fin m))}
    (hS : IsSymmetricOnPrefix u F) : IsSymmetricOnPrefix u (genCone k F) := by
  intro σ hσ E hE
  obtain ⟨_, hEc, hEu⟩ := mem_filter.mp hE
  refine mem_filter.mpr ⟨mem_univ _, by rw [card_map]; exact hEc, fun A hA ↦ ?_⟩
  obtain ⟨_, hAc, hEA⟩ := mem_filter.mp hA
  let A₀ : Finset (Fin m) := A.map σ.symm.toEmbedding
  have hA₀u : A₀ ∈ upset k E := by
    refine mem_filter.mpr ⟨mem_univ _, by rw [card_map]; exact hAc, fun x hxE ↦ ?_⟩
    exact mem_map.mpr ⟨σ x, hEA (mem_map.mpr ⟨x, hxE, rfl⟩), σ.symm_apply_apply x⟩
  have hA₀F : A₀ ∈ F := hEu hA₀u
  have hmap : A₀.map σ.toEmbedding = A := by
    ext x
    simp only [A₀, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨z, hzA, rfl⟩, rfl⟩
      simpa using hzA
    · intro hxA
      exact ⟨σ.symm x, ⟨x, hxA, rfl⟩, σ.apply_symm_apply x⟩
  rw [← hmap]
  exact hS σ hσ A₀ hA₀F

/--
Given two subsets `S₁, S₂ ⊆ prefixFinset m u` of cardinalities `p` and `q`, there exists a
permutation `σ` of `Fin m` fixing all coordinates `≥ u` such that
`(S₁ ∩ S₂.map σ).card = p + q - u` (truncated at `0` in `ℕ`).

- **Intuition**: inside `prefixFinset m u` (size `u`), pick a target subset `T ⊆ prefixFinset m u`
  of size `q` taking as many elements as possible from `prefixFinset m u \ S₁` (size `u - p`)
  first, and only `p + q - u` elements from `S₁`. Since `|S₂| = |T|` and `|U \ S₂| = |U \ T|`,
  glue bijections `S₂ ≃ T` and `U \ S₂ ≃ U \ T` with `id` outside `U` into a permutation `σ`.
- **Necessity of hypotheses**: without `S₁, S₂ ⊆ prefixFinset m u`, `σ` cannot move elements
  outside `[0, u)`.
-/
lemma exists_perm_min_inter {m u : ℕ} (hu : u ≤ m) {S₁ S₂ : Finset (Fin m)}
    (h₁ : S₁ ⊆ prefixFinset m u) (h₂ : S₂ ⊆ prefixFinset m u) :
    ∃ σ : Equiv.Perm (Fin m), (∀ x : Fin m, u ≤ (x : ℕ) → σ x = x) ∧
      (S₁ ∩ S₂.map σ.toEmbedding).card = S₁.card + S₂.card - u := by
  let U : Finset (Fin m) := prefixFinset m u
  have hUc : U.card = u := card_prefixFinset_eq hu
  have h₁c : S₁.card ≤ u := hUc ▸ card_le_card h₁
  have h₂c : S₂.card ≤ u := hUc ▸ card_le_card h₂
  let c : ℕ := S₁.card + S₂.card - u
  let d : ℕ := S₂.card - c
  have hcle : c ≤ S₁.card := by omega
  have hdle : d ≤ (U \ S₁).card := by
    rw [card_sdiff_of_subset h₁, hUc]
    omega
  obtain ⟨T₁, hT₁S₁, hT₁c⟩ := exists_subset_card_eq hcle
  obtain ⟨T₂, hT₂U, hT₂c⟩ := exists_subset_card_eq hdle
  let T : Finset (Fin m) := T₁ ∪ T₂
  have hdisjT : Disjoint T₁ T₂ :=
    disjoint_right.mpr fun x hxT₂ hxT₁ ↦ (mem_sdiff.mp (hT₂U hxT₂)).2 (hT₁S₁ hxT₁)
  have hTU : T ⊆ U := union_subset (hT₁S₁.trans h₁) (hT₂U.trans sdiff_subset)
  have hTc : T.card = S₂.card := by
    rw [card_union_of_disjoint hdisjT, hT₁c, hT₂c]
    omega
  have hS₁T : S₁ ∩ T = T₁ := by
    ext x
    simp only [T, mem_inter, mem_union]
    constructor
    · rintro ⟨hx₁, hxT₁ | hxT₂⟩
      · exact hxT₁
      · exact absurd hx₁ (mem_sdiff.mp (hT₂U hxT₂)).2
    · intro hxT₁
      exact ⟨hT₁S₁ hxT₁, Or.inl hxT₁⟩
  have hcard1 : Fintype.card {x : Fin m // x ∈ S₂} = Fintype.card {x : Fin m // x ∈ T} := by
    simp only [Fintype.card_coe, hTc]
  have h₂U : S₂ ⊆ U := h₂
  have hcard2 : Fintype.card {x : Fin m // x ∈ U \ S₂} = Fintype.card {x : Fin m // x ∈ U \ T} := by
    simp only [Fintype.card_coe, card_sdiff_of_subset h₂U, card_sdiff_of_subset hTU, hTc]
  let e₁ : {x : Fin m // x ∈ S₂} ≃ {x : Fin m // x ∈ T} := Fintype.equivOfCardEq hcard1
  let e₂ : {x : Fin m // x ∈ U \ S₂} ≃ {x : Fin m // x ∈ U \ T} := Fintype.equivOfCardEq hcard2
  let f : Fin m → Fin m := fun x ↦
    if h1 : x ∈ S₂ then (e₁ ⟨x, h1⟩).1
    else if h2 : x ∈ U \ S₂ then (e₂ ⟨x, h2⟩).1
    else x
  let g : Fin m → Fin m := fun y ↦
    if h1 : y ∈ T then (e₁.symm ⟨y, h1⟩).1
    else if h2 : y ∈ U \ T then (e₂.symm ⟨y, h2⟩).1
    else y
  have hleft : Function.LeftInverse g f := by
    intro x
    dsimp only [f, g]
    split_ifs with h1 h2 h3 h4 h5
    · exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, h1⟩)
    · exact absurd (e₁ ⟨x, h1⟩).2 h2
    · exact absurd (e₁ ⟨x, h1⟩).2 h2
    · exact absurd (mem_sdiff.mp (e₂ ⟨x, h4⟩).2).2 (not_not.mpr h5)
    · exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, h4⟩)
    · exact absurd (e₂ ⟨x, h4⟩).2 ‹_›
    · exact absurd (hTU ‹x ∈ T›) (fun hxU ↦ h4 (mem_sdiff.mpr ⟨hxU, h1⟩))
    · exact absurd (mem_sdiff.mp ‹x ∈ U \ T›).1 (fun hxU ↦ h4 (mem_sdiff.mpr ⟨hxU, h1⟩))
    · rfl
  have hright : Function.RightInverse g f := by
    intro y
    dsimp only [f, g]
    split_ifs with h1 h2 h3 h4 h5
    · exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, h1⟩)
    · exact absurd (e₁.symm ⟨y, h1⟩).2 h2
    · exact absurd (e₁.symm ⟨y, h1⟩).2 h2
    · exact absurd (mem_sdiff.mp (e₂.symm ⟨y, h4⟩).2).2 (not_not.mpr h5)
    · exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, h4⟩)
    · exact absurd (e₂.symm ⟨y, h4⟩).2 ‹_›
    · exact absurd (h₂ ‹y ∈ S₂›) (fun hyU ↦ h4 (mem_sdiff.mpr ⟨hyU, h1⟩))
    · exact absurd (mem_sdiff.mp ‹y ∈ U \ S₂›).1 (fun hyU ↦ h4 (mem_sdiff.mpr ⟨hyU, h1⟩))
    · rfl
  let σ : Equiv.Perm (Fin m) := ⟨f, g, hleft, hright⟩
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    have hxU : x ∉ U := by
      simp only [U, prefixFinset, mem_filter, mem_univ, true_and]
      omega
    have hxS₂ : x ∉ S₂ := fun h ↦ hxU (h₂ h)
    have hxUS₂ : x ∉ U \ S₂ := fun h ↦ hxU (mem_sdiff.mp h).1
    change f x = x
    simp [f, hxS₂, hxU]
  · have hmap : S₂.map σ.toEmbedding = T := by
      ext y
      rw [mem_map]
      constructor
      · rintro ⟨x, hxS₂, rfl⟩
        change f x ∈ T
        simp only [f, dite_eq_left hxS₂]
        exact (e₁ ⟨x, hxS₂⟩).2
      · intro hyT
        refine ⟨(e₁.symm ⟨y, hyT⟩).1, (e₁.symm ⟨y, hyT⟩).2, ?_⟩
        change f (e₁.symm ⟨y, hyT⟩).1 = y
        simp only [f, dite_eq_left (e₁.symm ⟨y, hyT⟩).2]
        exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hyT⟩)
    rw [hmap, hS₁T, hT₁c]

/--
Base case `r = 0`: if `familyExtent k F = t`, then `F ⊆ franklFamily m k t 0`.

- **Intuition**: every `E ∈ minGen k F` satisfies `E ⊆ [0, t)` and `|E| ≥ t`, so `|E| = t` and
  every `A ∈ F` contains `E ⊆ [0, t)`, giving `|A ∩ [0, t)| ≥ t`.
- **Necessity of hypotheses**: `2 * k - t < m` guarantees `|E| ≥ t` for every `E ∈ minGen k F`.
-/
lemma subset_frankl_of_extent_eq_t {m k t : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hU : IsUniform k F) (hI : IsTIntersecting t F)
    (hℓ : familyExtent k F = t) :
    F ⊆ franklFamily m k t 0 := by
  intro A hA
  obtain ⟨hAc, E, hEm, hEA⟩ := (mem_iff_exists_minGen hU A).mp hA
  have hEt : t ≤ E.card := card_ge_t_of_mem_genCone hkm hm hI (minGen_subset_genCone F hEm)
  have hEpre : E ⊆ prefixFinset m t := hℓ ▸ subset_prefixFinset_of_mem_minGen hEm
  have hsub : E ⊆ A.filter fun i : Fin m ↦ (i : ℕ) < t + 2 * 0 := by
    intro x hx
    exact mem_filter.mpr ⟨hEA hx, by simpa using (mem_filter.mp (hEpre hx)).2⟩
  exact mem_filter.mpr ⟨mem_univ A, hAc, by simpa using hEt.trans (card_le_card hsub)⟩

/--
Dual base case `r̃ = 0`: if `familyExtent (m - k) (dualFamily F) = m + t - 2 * k`, then
`F ⊆ franklFamily m k t (k - t)`.

- **Intuition**: every `B ∈ dualFamily F` contains `[0, m + t - 2k)`, meaning every `A ∈ F` is
  disjoint from `[2k - t, m)` and thus contained in `[0, 2k - t) = [0, t + 2(k - t))` with
  `|A| = k = t + (k - t)`.
- **Necessity of hypotheses**: `1 ≤ t`, `t ≤ k`, and `2 * k - t < m` ensure `t' = m + t - 2k`
  satisfies `2 * (m - k) - t' < m`, so `genCone (m - k) (dualFamily F)` is `t'`-intersecting.
-/
lemma subset_frankl_of_dualExtent_eq_t' {m k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hkm : k ≤ m)
    (hm : 2 * k - t < m) {F : Finset (Finset (Fin m))}
    (hU : IsUniform k F) (hI : IsTIntersecting t F)
    (hℓd : familyExtent (m - k) (dualFamily F) = m + t - 2 * k) :
    F ⊆ franklFamily m k t (k - t) := by
  let t' : ℕ := m + t - 2 * k
  have hUd := isUniform_dualFamily hU
  have hId := isTIntersecting_dualFamily hU hI
  intro A hA
  have hBd : dualSet A ∈ dualFamily F := mem_image.mpr ⟨A, hA, rfl⟩
  obtain ⟨_, E, hEm, hEB⟩ := (mem_iff_exists_minGen hUd (dualSet A)).mp hBd
  have hEt' : t' ≤ E.card := card_ge_t_of_mem_genCone (by omega) (by omega) hId
    (minGen_subset_genCone _ hEm)
  have hEpre : E ⊆ prefixFinset m t' := by
    simpa [t', hℓd] using subset_prefixFinset_of_mem_minGen hEm
  have hEeq : E = prefixFinset m t' :=
    eq_of_subset_of_card_le hEpre (by rw [card_prefixFinset_eq (by omega)]; exact hEt')
  have hAfilt : A.filter (fun i : Fin m ↦ (i : ℕ) < t + 2 * (k - t)) = A := by
    rw [filter_eq_self]
    intro x hxA
    have hxnot : x.rev ∉ prefixFinset m t' := by
      intro hmem
      exact mem_dualSet.mp (hEB (hEeq ▸ hmem)) (by simpa using hxA)
    simp only [prefixFinset, mem_filter, mem_univ, true_and, not_lt, Fin.val_rev] at hxnot
    omega
  refine mem_filter.mpr ⟨mem_univ A, hU A hA, ?_⟩
  rw [hAfilt, hU A hA]
  omega

/--
Full-prefix symmetry closure: if `familyExtent k F = t + 2 * r` and `F` is symmetric on
`[0, t + 2 * r)`, then `F ⊆ franklFamily m k t r`.

- **Intuition**: for any `E ∈ minGen k F`, `E ⊆ [0, t + 2r)`. By `exists_perm_min_inter` and
  prefix symmetry of `genCone k F`, there is a permutation `σ` fixing `[t + 2r, m)` with
  `E.map σ ∈ genCone k F` and `|E ∩ E.map σ| = 2 * |E| - (t + 2r)`. Since `genCone k F` is
  `t`-intersecting (`t ≥ 1`), `2 * |E| - (t + 2r) ≥ t` forces `|E| ≥ t + r`, hence `F ⊆ ℱ_{t, r}`.
- **Necessity of hypotheses**: `2 * k - t < m` guarantees `genCone k F` is `t`-intersecting, and
  `1 ≤ t` ensures `2 * |E| - (t + 2r) ≥ t` does not hold vacuously by `ℕ` truncation.
-/
lemma subset_frankl_of_symmetric_prefix {m k t r : ℕ} (ht : 1 ≤ t) (hkm : k ≤ m)
    (hm : 2 * k - t < m) {F : Finset (Finset (Fin m))} (hU : IsUniform k F)
    (hI : IsTIntersecting t F) (hℓ : familyExtent k F = t + 2 * r)
    (hS : IsSymmetricOnPrefix (t + 2 * r) F) :
    F ⊆ franklFamily m k t r := by
  have hle_m : t + 2 * r ≤ m := hℓ ▸ familyExtent_le (k := k) F
  intro A hA
  obtain ⟨hAc, E, hEm, hEA⟩ := (mem_iff_exists_minGen hU A).mp hA
  have hEpre : E ⊆ prefixFinset m (t + 2 * r) := hℓ ▸ subset_prefixFinset_of_mem_minGen hEm
  obtain ⟨σ, hσ, hinter⟩ := exists_perm_min_inter hle_m hEpre hEpre
  have hEc : E ∈ genCone k F := minGen_subset_genCone F hEm
  have hEσ : E.map σ.toEmbedding ∈ genCone k F := genCone_symmetric_of_symmetric hS σ hσ E hEc
  have hge := genCone_tIntersecting hkm hm hI E hEc (E.map σ.toEmbedding) hEσ
  rw [hinter] at hge
  have hsub : E ⊆ A.filter fun i : Fin m ↦ (i : ℕ) < t + 2 * r := by
    intro x hx
    exact mem_filter.mpr ⟨hEA hx, (mem_filter.mp (hEpre hx)).2⟩
  exact mem_filter.mpr ⟨mem_univ A, hAc, (by omega : t + r ≤ E.card).trans (card_le_card hsub)⟩

private lemma card_inter_U_ge_of_mem_xy {m k t r : ℕ} (ht : 2 ≤ t) (hkm : k ≤ m)
    (hm : 2 * k - t < m) (hr : 1 ≤ r) (hle_m : t + 2 * r ≤ m)
    {F : Finset (Finset (Fin m))} (hI : IsTIntersecting t F) (hL : IsLeftCompressed F)
    (hS : IsSymmetricOnPrefix (t + 2 * r - 2) F)
    {D : Finset (Fin m)} (hDc : D ∈ genCone k F) (hDpre : D ⊆ prefixFinset m (t + 2 * r))
    (hxD : (⟨t + 2 * r - 2, by omega⟩ : Fin m) ∈ D)
    (hyD : (⟨t + 2 * r - 1, by omega⟩ : Fin m) ∈ D) :
    t + r - 2 ≤ (D ∩ prefixFinset m (t + 2 * r - 2)).card := by
  let u : ℕ := t + 2 * r - 2
  let U : Finset (Fin m) := prefixFinset m u
  let x : Fin m := ⟨u, by omega⟩
  let y : Fin m := ⟨u + 1, by omega⟩
  have hxD' : x ∈ D := hxD
  have hyD' : y ∈ D := by
    have : y = ⟨t + 2 * r - 1, by omega⟩ := Fin.ext (by dsimp [y, u]; omega)
    exact this ▸ hyD
  have hxy : x ≠ y := fun h ↦ by have := congrArg Fin.val h; dsimp [x, y] at this; omega
  by_contra hlt
  change ¬ t + r - 2 ≤ (D ∩ U).card at hlt
  have hple : (D ∩ U).card ≤ t + r - 3 := by omega
  have hUc : U.card = u := card_prefixFinset_eq (by omega)
  have hrem : 2 ≤ (U \ (D ∩ U)).card := by
    rw [card_sdiff_of_subset inter_subset_right, hUc]
    omega
  obtain ⟨P, hPU, hPc⟩ := exists_subset_card_eq hrem
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hPc
  have haU : a ∈ U := (mem_sdiff.mp (hPU (mem_insert_self a {b}))).1
  have haD : a ∉ D := fun h ↦
    (mem_sdiff.mp (hPU (mem_insert_self a {b}))).2 (mem_inter.mpr ⟨h, haU⟩)
  have hbU : b ∈ U := (mem_sdiff.mp (hPU (mem_insert_of_mem (mem_singleton_self b)))).1
  have hbD : b ∉ D := fun h ↦
    (mem_sdiff.mp (hPU (mem_insert_of_mem (mem_singleton_self b)))).2 (mem_inter.mpr ⟨h, hbU⟩)
  have ha_lt_x : a < x := (mem_filter.mp haU).2
  have hb_lt_y : b < y := by
    change (b : ℕ) < u + 1
    have hbU' : (b : ℕ) < u := (mem_filter.mp hbU).2
    omega
  let D₁ : Finset (Fin m) := insert a (D.erase x)
  have hD₁c : D₁ ∈ genCone k F := genCone_leftCompressed hL ha_lt_x D hDc haD hxD'
  have hbD₁ : b ∉ D₁ := by
    simp only [D₁, mem_insert, mem_erase, not_or]
    exact ⟨hab.symm, fun h ↦ hbD h.2⟩
  have hyD₁ : y ∈ D₁ := mem_insert_of_mem (mem_erase.mpr ⟨hxy.symm, hyD'⟩)
  let D₂ : Finset (Fin m) := insert b (D₁.erase y)
  have hD₂c : D₂ ∈ genCone k F := genCone_leftCompressed hL hb_lt_y D₁ hD₁c hbD₁ hyD₁
  have hD₂U : D₂ ⊆ U := by
    intro z hz
    simp only [D₂, D₁, mem_insert, mem_erase] at hz
    rcases hz with rfl | ⟨hzy, rfl | ⟨hzx, hzD⟩⟩
    · exact hbU
    · exact haU
    · have hzpre := (mem_filter.mp (hDpre hzD)).2
      have hne1 : (z : ℕ) ≠ u := fun h ↦ hzx (Fin.ext h)
      have hne2 : (z : ℕ) ≠ u + 1 := fun h ↦ hzy (Fin.ext h)
      exact mem_filter.mpr ⟨mem_univ z, by omega⟩
  have hD_split : D = (D ∩ U) ∪ {x, y} := by
    ext z
    simp only [mem_union, mem_inter, mem_insert, mem_singleton]
    constructor
    · intro hzD
      by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      · by_cases hzy : z = y
        · exact Or.inr (Or.inr hzy)
        · have hzpre := (mem_filter.mp (hDpre hzD)).2
          have hne1 : (z : ℕ) ≠ u := fun h ↦ hzx (Fin.ext h)
          have hne2 : (z : ℕ) ≠ u + 1 := fun h ↦ hzy (Fin.ext h)
          exact Or.inl ⟨hzD, mem_filter.mpr ⟨mem_univ z, by omega⟩⟩
    · rintro (⟨hzD, _⟩ | rfl | rfl)
      · exact hzD
      · exact hxD'
      · exact hyD'
  have hDcard : D.card = (D ∩ U).card + 2 := by
    have hdisj : Disjoint (D ∩ U) {x, y} := by
      rw [disjoint_right]
      intro z hz hDU
      have hzlt : (z : ℕ) < u := (mem_filter.mp (mem_inter.mp hDU).2).2
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · dsimp [x] at hzlt; omega
      · dsimp [y] at hzlt; omega
    conv_lhs => rw [hD_split]
    rw [card_union_of_disjoint hdisj, card_pair hxy]
  have hD₂card : D₂.card = (D ∩ U).card + 2 := by
    have h1 : D₁.card = D.card := by
      rw [card_insert_of_notMem (fun h ↦ haD (mem_of_mem_erase h)), card_erase_add_one hxD']
    have h2 : D₂.card = D₁.card := by
      rw [card_insert_of_notMem (fun h ↦ hbD₁ (mem_of_mem_erase h)), card_erase_add_one hyD₁]
    omega
  obtain ⟨σ, hσ, hinter⟩ := exists_perm_min_inter (by omega : u ≤ m) inter_subset_right hD₂U
  have hD₂σ : D₂.map σ.toEmbedding ∈ genCone k F :=
    genCone_symmetric_of_symmetric hS σ hσ D₂ hD₂c
  have hD₂σU : D₂.map σ.toEmbedding ⊆ U := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    by_contra hnot
    have hwge : u ≤ (σ w : ℕ) := by
      simp only [U, prefixFinset, mem_filter, mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hfix : σ (σ w) = σ w := hσ (σ w) hwge
    have hweq : σ w = w := σ.injective hfix
    have hwU : (w : ℕ) < u := (mem_filter.mp (hD₂U hw)).2
    rw [hweq] at hwge
    omega
  have hinter_eq : D ∩ D₂.map σ.toEmbedding = (D ∩ U) ∩ D₂.map σ.toEmbedding := by
    ext z
    simp only [mem_inter]
    exact ⟨fun ⟨hzD, hzσ⟩ ↦ ⟨⟨hzD, hD₂σU hzσ⟩, hzσ⟩, fun ⟨⟨hzD, _⟩, hzσ⟩ ↦ ⟨hzD, hzσ⟩⟩
  have hge := genCone_tIntersecting hkm hm hI D hDc _ hD₂σ
  rw [hinter_eq, hinter, hD₂card] at hge
  change t ≤ (D ∩ U).card + ((D ∩ U).card + 2) - u at hge
  omega

/--
Near-full-prefix symmetry closure (`ℓ + ℓ̃ = m + 2`): if `familyExtent k F = t + 2 * r` (`r ≥ 1`,
`t + r ≤ k`) and `F` is symmetric on `U = [0, t + 2 * r - 2)`, then either
`F ⊆ franklFamily m k t (r - 1)` or `F ⊆ franklFamily m k t r`.

- **Intuition**: let `x = t + 2r - 2`, `y = t + 2r - 1`. Examine whether there exists
  `D ∈ genCone k F` with `D ⊆ [0, t + 2r)`, `x, y ∈ D`, and `|D ∩ U| = t + r - 2`:
  - If NO such `D` exists, then every `E ∈ minGen k F` must have `|E ∩ U| ≥ t + r - 1` (else
    `E ∪ {x, y}` has size `≤ t + r ≤ k` and belongs to `genCone k F`, contradicting
    `card_inter_U_ge_of_mem_xy`), giving `F ⊆ ℱ_{t, r - 1}`.
  - If such a `D` exists, then for every `E ∈ minGen k F`, permuting `D ∩ U` inside `U` via
    `exists_perm_min_inter` gives `(|E ∩ U| - r) + |E ∩ {x, y}| ≥ t` (with `t ≥ 2`), while
    `card_inter_U_ge_of_mem_xy` handles `|E ∩ {x, y}| = 2`, forcing `|E| ≥ t + r` in all cases
    and hence `F ⊆ ℱ_{t, r}`.
- **Necessity of hypotheses**:
  - `2 ≤ t` is essential in the `|E ∩ {x, y}| = 1` branch (`t - 1 ≥ 1 > 0`).
  - `t + r ≤ k` ensures `E ∪ {x, y}` stays inside `genCone k F` (size `≤ k`).
-/
lemma subset_frankl_of_symmetric_prefix_sub_two {m k t r : ℕ} (ht : 2 ≤ t) (hkm : k ≤ m)
    (hm : 2 * k - t < m) (hr : 1 ≤ r) (htrk : t + r ≤ k)
    {F : Finset (Finset (Fin m))} (hU : IsUniform k F) (hI : IsTIntersecting t F)
    (hL : IsLeftCompressed F)
    (hℓ : familyExtent k F = t + 2 * r) (hS : IsSymmetricOnPrefix (t + 2 * r - 2) F) :
    F ⊆ franklFamily m k t (r - 1) ∨ F ⊆ franklFamily m k t r := by
  have hle_m : t + 2 * r ≤ m := hℓ ▸ familyExtent_le (k := k) F
  let u : ℕ := t + 2 * r - 2
  let U : Finset (Fin m) := prefixFinset m u
  let x : Fin m := ⟨u, by omega⟩
  let y : Fin m := ⟨u + 1, by omega⟩
  have hxy : x ≠ y := fun h ↦ by have := congrArg Fin.val h; dsimp [x, y] at this; omega
  have hxU : x ∉ U := by simp [U, prefixFinset, x]
  have hyU : y ∉ U := by simp only [U, prefixFinset, mem_filter, mem_univ, true_and, y]; omega
  by_cases hD : ∃ D ∈ genCone k F, D ⊆ prefixFinset m (t + 2 * r) ∧
      x ∈ D ∧ y ∈ D ∧ (D ∩ U).card = t + r - 2
  · right
    obtain ⟨D, hDc, hDpre, hxD, hyD, hDUc⟩ := hD
    intro A hA
    obtain ⟨hAc, E, hEm, hEA⟩ := (mem_iff_exists_minGen hU A).mp hA
    have hEc : E ∈ genCone k F := minGen_subset_genCone F hEm
    have hEpre : E ⊆ prefixFinset m (t + 2 * r) := hℓ ▸ subset_prefixFinset_of_mem_minGen hEm
    have hEsplit : E = (E ∩ U) ∪ (E ∩ {x, y}) := by
      ext z
      simp only [mem_union, mem_inter, mem_insert, mem_singleton]
      constructor
      · intro hzE
        by_cases hzx : z = x
        · exact Or.inr ⟨hzE, Or.inl hzx⟩
        · by_cases hzy : z = y
          · exact Or.inr ⟨hzE, Or.inr hzy⟩
          · have hzpre := (mem_filter.mp (hEpre hzE)).2
            have hne1 : (z : ℕ) ≠ u := fun h ↦ hzx (Fin.ext h)
            have hne2 : (z : ℕ) ≠ u + 1 := fun h ↦ hzy (Fin.ext h)
            exact Or.inl ⟨hzE, mem_filter.mpr ⟨mem_univ z, by omega⟩⟩
      · rintro (⟨hzE, _⟩ | ⟨hzE, _⟩) <;> exact hzE
    have hEdisj : Disjoint (E ∩ U) (E ∩ {x, y}) := by
      rw [disjoint_right]
      intro z hz1 hz2
      have h1 := (mem_inter.mp hz1).2
      have h2 := (mem_inter.mp hz2).2
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact hxU h2
      · exact hyU h2
    have hEcard : E.card = (E ∩ U).card + (E ∩ {x, y}).card := by
      conv_lhs => rw [hEsplit]
      exact card_union_of_disjoint hEdisj
    have hExy_le : (E ∩ {x, y}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans (by rw [card_pair hxy])
    have hEge : t + r ≤ E.card := by
      by_cases h2 : (E ∩ {x, y}).card = 2
      · have hxy_sub : ({x, y} : Finset (Fin m)) ⊆ E := by
          have heq := eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hxy, h2])
          exact heq ▸ inter_subset_left
        have hxE : (⟨t + 2 * r - 2, by omega⟩ : Fin m) ∈ E := hxy_sub (mem_insert_self x {y})
        have hyE : (⟨t + 2 * r - 1, by omega⟩ : Fin m) ∈ E := by
          have : (⟨t + 2 * r - 1, by omega⟩ : Fin m) = y := Fin.ext (by dsimp [y, u]; omega)
          exact this ▸ hxy_sub (mem_insert_of_mem (mem_singleton_self y))
        have hEU := card_inter_U_ge_of_mem_xy ht hkm hm hr hle_m hI hL hS hEc hEpre hxE hyE
        change t + r - 2 ≤ (E ∩ U).card at hEU
        omega
      · obtain ⟨σ, hσ, hinter⟩ :=
          exists_perm_min_inter (by omega : u ≤ m) (S₁ := E ∩ U) (S₂ := D ∩ U)
            inter_subset_right inter_subset_right
        have hDσ : D.map σ.toEmbedding ∈ genCone k F :=
          genCone_symmetric_of_symmetric hS σ hσ D hDc
        have hge := genCone_tIntersecting hkm hm hI E hEc _ hDσ
        have hsub : E ∩ D.map σ.toEmbedding ⊆ ((E ∩ U) ∩ (D ∩ U).map σ.toEmbedding) ∪
            (E ∩ {x, y}) := by
          intro z hz
          obtain ⟨hzE, hzDσ⟩ := mem_inter.mp hz
          rw [hEsplit, mem_union] at hzE
          rcases hzE with hzEU | hzExy
          · refine mem_union_left _ (mem_inter.mpr ⟨hzEU, ?_⟩)
            obtain ⟨w, hwD, rfl⟩ := mem_map.mp hzDσ
            refine mem_map.mpr ⟨w, mem_inter.mpr ⟨hwD, ?_⟩, rfl⟩
            by_contra hwU
            have hwge : u ≤ (w : ℕ) := by
              simp only [U, prefixFinset, mem_filter, mem_univ, true_and, not_lt] at hwU
              exact hwU
            have hfix := hσ w hwge
            have hltw : (σ w : ℕ) < u := (mem_filter.mp (mem_inter.mp hzEU).2).2
            rw [hfix] at hltw
            omega
          · exact mem_union_right _ hzExy
        have hcle := (hge.trans (card_le_card hsub)).trans (card_union_le _ _)
        rw [hinter, hDUc] at hcle
        omega
    have hsub : E ⊆ A.filter fun i : Fin m ↦ (i : ℕ) < t + 2 * r := by
      intro z hz
      exact mem_filter.mpr ⟨hEA hz, (mem_filter.mp (hEpre hz)).2⟩
    exact mem_filter.mpr ⟨mem_univ A, hAc, hEge.trans (card_le_card hsub)⟩
  · left
    intro A hA
    obtain ⟨hAc, E, hEm, hEA⟩ := (mem_iff_exists_minGen hU A).mp hA
    have hEc : E ∈ genCone k F := minGen_subset_genCone F hEm
    have hEpre : E ⊆ prefixFinset m (t + 2 * r) := hℓ ▸ subset_prefixFinset_of_mem_minGen hEm
    have hEUge : t + (r - 1) ≤ (E ∩ U).card := by
      by_contra hlt
      let D : Finset (Fin m) := (E ∩ U) ∪ {x, y}
      have hED : E ⊆ D := by
        intro z hzE
        by_cases hzx : z = x
        · exact mem_union_right _ (hzx ▸ mem_insert_self x {y})
        · by_cases hzy : z = y
          · exact mem_union_right _ (by rw [hzy]; exact mem_insert_of_mem (mem_singleton_self y))
          · have hzpre := (mem_filter.mp (hEpre hzE)).2
            have hne1 : (z : ℕ) ≠ u := fun h ↦ hzx (Fin.ext h)
            have hne2 : (z : ℕ) ≠ u + 1 := fun h ↦ hzy (Fin.ext h)
            exact mem_union_left _ (mem_inter.mpr ⟨hzE, mem_filter.mpr ⟨mem_univ z, by omega⟩⟩)
      have hdisj : Disjoint (E ∩ U) {x, y} := by
        rw [disjoint_right]
        intro z hz hEU
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxU (mem_inter.mp hEU).2
        · exact hyU (mem_inter.mp hEU).2
      have hDcard : D.card ≤ k := by
        rw [card_union_of_disjoint hdisj, card_pair hxy]
        omega
      have hDc : D ∈ genCone k F := genCone_superset hEc hED hDcard
      have hDpre : D ⊆ prefixFinset m (t + 2 * r) := by
        intro z hz
        rw [mem_union] at hz
        rcases hz with hzEU | hzxy
        · exact hEpre (mem_inter.mp hzEU).1
        · simp only [mem_insert, mem_singleton] at hzxy
          rcases hzxy with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ x, by dsimp [x, u]; omega⟩
          · exact mem_filter.mpr ⟨mem_univ y, by dsimp [y, u]; omega⟩
      have hxD : (⟨t + 2 * r - 2, by omega⟩ : Fin m) ∈ D :=
        mem_union_right _ (mem_insert_self x {y})
      have hyD' : y ∈ D := mem_union_right _ (mem_insert_of_mem (mem_singleton_self y))
      have hyD : (⟨t + 2 * r - 1, by omega⟩ : Fin m) ∈ D := by
        have : (⟨t + 2 * r - 1, by omega⟩ : Fin m) = y := Fin.ext (by dsimp [y, u]; omega)
        exact this ▸ hyD'
      have hDUeq : D ∩ U = E ∩ U := by
        ext z
        simp only [D, mem_inter, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hzEU | rfl | rfl, hzU⟩
          · exact hzEU
          · exact absurd hzU hxU
          · exact absurd hzU hyU
        · intro hzEU
          exact ⟨Or.inl hzEU, hzEU.2⟩
      have hge := card_inter_U_ge_of_mem_xy ht hkm hm hr hle_m hI hL hS hDc hDpre hxD hyD
      change t + r - 2 ≤ (D ∩ U).card at hge
      exact hD ⟨D, hDc, hDpre, hxD, hyD', by rw [hDUeq] at hge ⊢; omega⟩
    have hsub : E ∩ U ⊆ A.filter fun i : Fin m ↦ (i : ℕ) < t + 2 * (r - 1) := by
      intro z hz
      obtain ⟨hzE, hzU⟩ := mem_inter.mp hz
      have hzlt : (z : ℕ) < u := (mem_filter.mp hzU).2
      exact mem_filter.mpr ⟨hEA hzE, by omega⟩
    exact mem_filter.mpr ⟨mem_univ A, hAc, hEUge.trans (card_le_card hsub)⟩

/--
Ahlswede–Khachatrian Structure Theorem (`2 ≤ t < k`, `2 * k - t + 2 ≤ m`): every maximum
left-compressed `k`-uniform `t`-intersecting family `F` on `Fin m` is contained in some canonical
Frankl family `franklFamily m k t r`.

- **Intuition**: apply `extent_bound` to both `F` (getting `ℓ = t + 2r`) and `dualFamily F`
  (getting `ℓ̃ = t' + 2r̃` with `t' = m + t - 2k ≥ 2`). Handle `r = 0` and `r̃ = 0` directly;
  when `r ≥ 1` and `r̃ ≥ 1`, summing the two extent bounds and cancelling `m + 2t - 2k - 2 ≥ 2`
  yields `r + r̃ ≤ k - t + 1`, hence `ℓ + ℓ̃ ≤ m + 2` (and `t + r ≤ k`). If `r + r̃ ≤ k - t`,
  then `ℓ ≤ m - ℓ̃` and `subset_frankl_of_symmetric_prefix` finishes; if `r + r̃ = k - t + 1`,
  then `ℓ - 2 = m - ℓ̃` and `subset_frankl_of_symmetric_prefix_sub_two` finishes.
- **Necessity of hypotheses**:
  - `2 * k - t + 2 ≤ m` ensures both `t' = m + t - 2k ≥ 2` and strictness in `extent_bound`.
  - `IsMaxTIntersecting` and `IsLeftCompressed` are required by `extent_bound`.
-/
theorem ak_structure_theorem {m k t : ℕ} (ht : 2 ≤ t) (htk : t < k) (hm : 2 * k - t + 2 ≤ m)
    {F : Finset (Finset (Fin m))} (hM : IsMaxTIntersecting k t F) (hL : IsLeftCompressed F) :
    ∃ r : ℕ, F ⊆ franklFamily m k t r := by
  have hkm : k ≤ m := by omega
  have hm' : 2 * k - t < m := by omega
  obtain ⟨r, hℓ, hr_ineq⟩ := extent_bound ht htk hm hM hL
  let k' : ℕ := m - k
  let t' : ℕ := m + t - 2 * k
  have hMd : IsMaxTIntersecting k' t' (dualFamily F) :=
    isMaxTIntersecting_dualFamily hkm (by omega) hM
  have hLd : IsLeftCompressed (dualFamily F) := isLeftCompressed_dualFamily hL
  obtain ⟨r', hℓ', hr'_ineq⟩ :=
    extent_bound (m := m) (k := k') (t := t') (by omega) (by omega) (by omega) hMd hLd
  by_cases hr0 : r = 0
  · refine ⟨0, subset_frankl_of_extent_eq_t hkm hm' hM.1 hM.2.1 ?_⟩
    omega
  · by_cases hr'0 : r' = 0
    · refine ⟨k - t, subset_frankl_of_dualExtent_eq_t' (by omega) (by omega) hkm hm' hM.1 hM.2.1 ?_⟩
      dsimp [k', t'] at hℓ'
      omega
    · have hr1 : 1 ≤ r := by omega
      have hr'1 : 1 ≤ r' := by omega
      have h1 := hr_ineq hr1
      have h2 := hr'_ineq hr'1
      let C : ℕ := m + 2 * t - 2 * k - 2
      have hC_pos : 0 < C := by omega
      have hC_eq : m + 2 * t' - 2 * k' - 2 = C := by omega
      have hkt_eq : k' - t' + 1 = k - t + 1 := by omega
      rw [hC_eq, hkt_eq] at h2
      have hsum_ineq : (r + r') * C ≤ (k - t + 1) * C := by
        have hadd := Nat.add_le_add h1 h2
        have hlhs : (r + r') * C = r * C + r' * C := by ring
        have hrhs : (t - 1) * (k - t + 1) + (t' - 1) * (k - t + 1) = (k - t + 1) * C := by
          have htt' : (t - 1) + (t' - 1) = C := by omega
          calc (t - 1) * (k - t + 1) + (t' - 1) * (k - t + 1)
              = ((t - 1) + (t' - 1)) * (k - t + 1) := by ring
            _ = C * (k - t + 1) := by rw [htt']
            _ = (k - t + 1) * C := by ring
        rw [hlhs, ← hrhs]
        exact hadd
      have hrr' : r + r' ≤ k - t + 1 := Nat.le_of_mul_le_mul_right hsum_ineq hC_pos
      have hsym_base : IsSymmetricOnPrefix (m - (t' + 2 * r')) F := by
        have h := isSymmetricOnPrefix_of_dualExtent hM.1
        rwa [hℓ'] at h
      by_cases hle : r + r' ≤ k - t
      · have hS : IsSymmetricOnPrefix (t + 2 * r) F := fun σ hσ ↦
          hsym_base σ (fun x hx ↦ hσ x (by omega))
        exact ⟨r, subset_frankl_of_symmetric_prefix (by omega) hkm hm' hM.1 hM.2.1 hℓ hS⟩
      · have hS : IsSymmetricOnPrefix (t + 2 * r - 2) F := fun σ hσ ↦
          hsym_base σ (fun x hx ↦ hσ x (by omega))
        rcases subset_frankl_of_symmetric_prefix_sub_two ht hkm hm' hr1 (by omega)
            hM.1 hM.2.1 hL hℓ hS with hsub1 | hsub2
        · exact ⟨r - 1, hsub1⟩
        · exact ⟨r, hsub2⟩

end Erdos83AK
