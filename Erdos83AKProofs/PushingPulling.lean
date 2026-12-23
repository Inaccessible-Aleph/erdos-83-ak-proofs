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

public import Erdos83AKProofs.GeneratingSets

/-!
# Ahlswede–Khachatrian Pushing–Pulling Engine

This module implements the two pushing–pulling perturbations on the top coordinate
`s = familyExtent k F - 1` of a maximum-size left-compressed `k`-uniform `t`-intersecting family
`F` (when `2 ≤ t < k` and `2 * k - t + 2 ≤ m`):

1. **Pair-swap pushing–pulling** (`pairSwap_tIntersecting`, `topGen_card_eq_mid`): splits the top
   generators `G₁ = {E ∈ minGen k F | s ∈ E}` by cardinality into `G₁(i)` and `G₁(j)` for
   `i + j = ℓ + t`, `i ≠ j`. Comparing the two swapped `t`-intersecting families against the
   strict binomial inequality `choose_mul_choose_lt` forces `ℓ = t + 2 * r` and `|E| = t + r` for
   every `E ∈ G₁`.
2. **Coordinate-averaging pushing–pulling** (`coordPull_tIntersecting`, `extent_bound`): for each
   coordinate `x < s`, discards `G₁` sets containing `x` and pulls down those missing `x`.
   Summing over all `x < s` yields the fundamental Ahlswede–Khachatrian extent inequality
   `r * (m - 2 * k + 2 * t - 2) ≤ (t - 1) * (k - t + 1)`.
-/

@[expose] public section

namespace Erdos83AK

open Finset

/-- The boundary minimal generators `G₁ = {E ∈ minGen k F | s ∈ E}` containing coordinate `s`. -/
def topGen {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) (s : Fin m) : Finset (Finset (Fin m)) :=
  (minGen k F).filter fun E ↦ s ∈ E

/-- Boundary minimal generators of exact cardinality `i`: `G₁(i)`. -/
def topGenCard {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) (s : Fin m) (i : ℕ) :
    Finset (Finset (Fin m)) :=
  (topGen k F s).filter fun E ↦ E.card = i

/-- Boundary minimal generators containing a second coordinate `x`: `G_{1, x}`. -/
def topGenMem {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) (s x : Fin m) :
    Finset (Finset (Fin m)) :=
  (topGen k F s).filter fun E ↦ x ∈ E

/-- Pulling a collection `R` of sets containing `s` down by erasing `s` from each member. -/
def pullDown {m : ℕ} (s : Fin m) (R : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  R.image fun E ↦ E.erase s

private lemma card_prefixFinset_of_le {m ℓ : ℕ} (h : ℓ ≤ m) :
    (prefixFinset m ℓ).card = ℓ := by
  have hc := card_compl_prefixFinset m ℓ
  have hs := card_sdiff_of_subset (subset_univ (prefixFinset m ℓ))
  rw [card_univ, Fintype.card_fin] at hs
  have hle : (prefixFinset m ℓ).card ≤ m := by
    simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (prefixFinset m ℓ))
  omega

/--
Crucial left-compression rigidity (AK 1997): if `E₁, E₂ ∈ topGen k F s` (where `s = ℓ - 1` and
`ℓ = familyExtent k F`) satisfy `(E₁ ∩ E₂).card = t`, then `E₁ ∪ E₂ = prefixFinset m ℓ` and hence
`E₁.card + E₂.card = ℓ + t`.

- **Intuition**: if some `x < s` missed both `E₁` and `E₂`, left-compression of `genCone k F`
  would place `E₁' = insert x (E₁.erase s)` in `genCone k F`, yet `|E₁' ∩ E₂| = t - 1`,
  contradicting `genCone_tIntersecting`.
- **Necessity of hypotheses**:
  - Without `IsLeftCompressed F`, `E₁ = {0, 2}, E₂ = {0, 2}` or non-shifted sets can miss `1 < 2`.
  - Without `2 * k - t < m`, `genCone k F` need not be `t`-intersecting.
-/
lemma union_eq_prefix_of_inter_eq_t {m k t : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hI : IsTIntersecting t F) (hL : IsLeftCompressed F)
    {hpos : 0 < familyExtent k F}
    {E₁ E₂ : Finset (Fin m)}
    (h₁ : E₁ ∈ topGen k F ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩)
    (h₂ : E₂ ∈ topGen k F ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩)
    (hint : (E₁ ∩ E₂).card = t) :
    E₁ ∪ E₂ = prefixFinset m (familyExtent k F) ∧ E₁.card + E₂.card = familyExtent k F + t := by
  let ℓ := familyExtent k F
  let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
  have h₁m : E₁ ∈ minGen k F := (mem_filter.mp h₁).1
  have h₁s : s ∈ E₁ := (mem_filter.mp h₁).2
  have h₂m : E₂ ∈ minGen k F := (mem_filter.mp h₂).1
  have h₂s : s ∈ E₂ := (mem_filter.mp h₂).2
  have hunion : E₁ ∪ E₂ = prefixFinset m ℓ := by
    refine Subset.antisymm
      (union_subset (subset_prefixFinset_of_mem_minGen h₁m)
        (subset_prefixFinset_of_mem_minGen h₂m)) ?_
    intro x hx
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hxlt_ℓ : (x : ℕ) < ℓ := (mem_filter.mp hx).2
    have hxs : x ≠ s := fun h ↦ hnot.1 (h ▸ h₁s)
    have hlt : x < s := by
      change (x : ℕ) < ℓ - 1
      have hne : (x : ℕ) ≠ ℓ - 1 := fun h ↦ hxs (Fin.ext h)
      omega
    have hE₁' : insert x (E₁.erase s) ∈ genCone k F :=
      genCone_leftCompressed hL hlt E₁ (minGen_subset_genCone F h₁m) hnot.1 h₁s
    have hinter : insert x (E₁.erase s) ∩ E₂ = (E₁ ∩ E₂).erase s := by
      ext y
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hys, hy₁⟩, hy₂⟩
        · exact absurd hy₂ hnot.2
        · exact ⟨hys, hy₁, hy₂⟩
      · rintro ⟨hys, hy₁, hy₂⟩
        exact ⟨Or.inr ⟨hys, hy₁⟩, hy₂⟩
    have hge := genCone_tIntersecting hkm hm hI _ hE₁' E₂ (minGen_subset_genCone F h₂m)
    rw [hinter] at hge
    have hs12 : s ∈ E₁ ∩ E₂ := mem_inter.mpr ⟨h₁s, h₂s⟩
    have herase := card_erase_add_one hs12
    omega
  refine ⟨hunion, ?_⟩
  have hci := card_union_add_card_inter E₁ E₂
  rw [hunion, hint, card_prefixFinset_of_le (familyExtent_le (k := k) F)] at hci
  exact hci.symm

/--
In a maximum left-compressed `k`-uniform `t`-intersecting family with `familyExtent k F > t`,
every top generator `E₁ ∈ topGen k F s` has a partner `E₂ ∈ topGen k F s` with `(E₁ ∩ E₂).card = t`
(and hence `E₁.card + E₂.card = ℓ + t`).

- **Intuition**: if `|E₁ ∩ E₂| ≥ t + 1` held for every `E₂ ∈ topGen k F s` (including `E₂ = E₁`),
  then adding `upset k (E₁.erase s)` to `F` would remain `t`-intersecting while strictly enlarging
  `F` (since `E₁` is minimal in `genCone k F`, so `upset k (E₁.erase s) ⊄ F`), contradicting
  maximality of `F`.
- **Necessity of hypotheses**:
  - Without maximality, a non-maximum family can keep a redundant generator containing `s`.
  - Without `t < familyExtent k F`, when `ℓ = t` the unique generator `[0, t)` has `E₁ = E₂`
    (actually `E₁ = E₂` would still satisfy `|E₁ ∩ E₁| = t`, so `t < ℓ` only rules out `E₁ = E₂`).
-/
lemma exists_partner_of_mem_topGen {m k t : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hM : IsMaxTIntersecting k t F)
    (hpos : 0 < familyExtent k F)
    {E₁ : Finset (Fin m)}
    (h₁ : E₁ ∈ topGen k F ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩) :
    ∃ E₂ ∈ topGen k F ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩, (E₁ ∩ E₂).card = t := by
  let ℓ := familyExtent k F
  let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
  have h₁m : E₁ ∈ minGen k F := (mem_filter.mp h₁).1
  have h₁s : s ∈ E₁ := (mem_filter.mp h₁).2
  by_contra hno
  push Not at hno
  have hge1 : ∀ E₂ ∈ topGen k F s, t + 1 ≤ (E₁ ∩ E₂).card := by
    intro E₂ hE₂
    have hge := genCone_tIntersecting hkm hm hM.2.1 E₁ (minGen_subset_genCone F h₁m)
      E₂ (minGen_subset_genCone F (mem_filter.mp hE₂).1)
    have hne := hno E₂ hE₂
    omega
  let E₁' : Finset (Fin m) := E₁.erase s
  let F' : Finset (Finset (Fin m)) := F ∪ upset k E₁'
  have hUF' : IsUniform k F' := by
    intro A hA
    rw [mem_union] at hA
    rcases hA with hAF | hAu
    · exact hM.1 A hAF
    · exact (mem_filter.mp hAu).2.1
  have hmix : ∀ A ∈ F, ∀ B ∈ upset k E₁', t ≤ (A ∩ B).card := by
    intro A hA B hB
    obtain ⟨_, E₂, hE₂m, hE₂A⟩ := (mem_iff_exists_minGen hM.1 A).mp hA
    have hE₁'B : E₁' ⊆ B := (mem_filter.mp hB).2.2
    by_cases hs₂ : s ∈ E₂
    · have hge := hge1 E₂ (mem_filter.mpr ⟨hE₂m, hs₂⟩)
      have hsub : (E₁ ∩ E₂).erase s ⊆ A ∩ B := by
        intro x hx
        rw [mem_erase, mem_inter] at hx
        exact mem_inter.mpr ⟨hE₂A hx.2.2, hE₁'B (mem_erase.mpr ⟨hx.1, hx.2.1⟩)⟩
      have her := card_erase_add_one (mem_inter.mpr ⟨h₁s, hs₂⟩)
      exact (by omega : t ≤ ((E₁ ∩ E₂).erase s).card).trans (card_le_card hsub)
    · have hsub : E₁ ∩ E₂ ⊆ A ∩ B := by
        intro x hx
        rw [mem_inter] at hx
        have hxs : x ≠ s := fun h ↦ hs₂ (h ▸ hx.2)
        exact mem_inter.mpr ⟨hE₂A hx.2, hE₁'B (mem_erase.mpr ⟨hxs, hx.1⟩)⟩
      have hge := genCone_tIntersecting hkm hm hM.2.1 E₁ (minGen_subset_genCone F h₁m)
        E₂ (minGen_subset_genCone F hE₂m)
      exact hge.trans (card_le_card hsub)
  have hIF' : IsTIntersecting t F' := by
    intro A hA B hB
    rw [mem_union] at hA hB
    rcases hA with hAF | hAu
    · rcases hB with hBF | hBu
      · exact hM.2.1 A hAF B hBF
      · exact hmix A hAF B hBu
    · rcases hB with hBF | hBu
      · rw [inter_comm]
        exact hmix B hBF A hAu
      · have hsub : E₁' ⊆ A ∩ B := subset_inter (mem_filter.mp hAu).2.2 (mem_filter.mp hBu).2.2
        have hself := hge1 E₁ h₁
        rw [inter_self] at hself
        have her := card_erase_add_one h₁s
        have hE₁'c : E₁'.card = (E₁.erase s).card := rfl
        exact (by omega : t ≤ E₁'.card).trans (card_le_card hsub)
  have hnot_cone : E₁' ∉ genCone k F := by
    intro hmem
    have hEq : E₁.erase s = E₁ := (mem_filter.mp h₁m).2 E₁' hmem (erase_subset s E₁)
    exact notMem_erase s E₁ (by rw [hEq]; exact h₁s)
  have hE₁'k : E₁'.card ≤ k :=
    (card_le_card (erase_subset s E₁)).trans (mem_filter.mp (minGen_subset_genCone F h₁m)).2.1
  have hnot_sub : ¬ upset k E₁' ⊆ F := fun hsub ↦
    hnot_cone (mem_filter.mpr ⟨mem_univ _, hE₁'k, hsub⟩)
  rw [not_subset] at hnot_sub
  obtain ⟨A, hAu, hAnF⟩ := hnot_sub
  have hlt : F.card < F'.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,
      fun h ↦ hAnF (h ▸ mem_union_right F hAu)⟩)
  exact absurd (hM.2.2 F' hUF' hIF') (not_le.mpr hlt)

/--
Pulling down any subset `R ⊆ topGen k F s` produces a family disjoint from `prefixBasis k ℓ F`
of the exact same cardinality `R.card`.

- **Intuition**: `E ↦ E.erase s` is injective on sets containing `s`; if `E.erase s` belonged to
  `prefixBasis k ℓ F`, it would contain some `E' ∈ minGen k F`, contradicting `minGen_antichain`.
- **Necessity of hypotheses**: `R ⊆ topGen k F s` ensures both `s ∈ E` (injectivity) and
  minimality of `E ∈ minGen k F` (disjointness).
-/
lemma pullDown_disjoint_and_card {m k : ℕ} {F : Finset (Finset (Fin m))} {s : Fin m}
    {R : Finset (Finset (Fin m))} (hR : R ⊆ topGen k F s) :
    Disjoint (pullDown s R) (prefixBasis k (familyExtent k F) F) ∧
      (pullDown s R).card = R.card := by
  constructor
  · rw [disjoint_left]
    intro B hBp hBb
    obtain ⟨E, hER, rfl⟩ := mem_image.mp hBp
    have hEt := hR hER
    have hEm : E ∈ minGen k F := (mem_filter.mp hEt).1
    have hEs : s ∈ E := (mem_filter.mp hEt).2
    obtain ⟨_, _, E', hE'm, hE'sub⟩ := mem_filter.mp hBb
    have hEq := minGen_antichain hE'm hEm (hE'sub.trans (erase_subset s E))
    exact notMem_erase s E (hE'sub (hEq.symm ▸ hEs))
  · refine card_image_of_injOn fun E₁ hE₁ E₂ hE₂ hEq ↦ ?_
    have hs₁ : s ∈ E₁ := (mem_filter.mp (hR hE₁)).2
    have hs₂ : s ∈ E₂ := (mem_filter.mp (hR hE₂)).2
    rw [← insert_erase hs₁, ← insert_erase hs₂, hEq]

private lemma mixed_pullDown_inter_ge {m k t : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hI : IsTIntersecting t F) (hL : IsLeftCompressed F)
    (hpos : 0 < familyExtent k F)
    {E₁ B₂ : Finset (Fin m)}
    (h₁ : E₁ ∈ topGen k F ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩)
    (hB₂ : B₂ ∈ prefixBasis k (familyExtent k F) F)
    (hno_eq : ∀ E₂ ∈ topGen k F ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩,
      E₂ ⊆ B₂ → (E₁ ∩ E₂).card = t → E₂ ≠ B₂) :
    t ≤ (E₁.erase ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩ ∩ B₂).card := by
  let ℓ := familyExtent k F
  let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
  have h₁m : E₁ ∈ minGen k F := (mem_filter.mp h₁).1
  have h₁s : s ∈ E₁ := (mem_filter.mp h₁).2
  obtain ⟨hB₂pow, _, E₂, hE₂m, hE₂B₂⟩ := mem_filter.mp hB₂
  have hB₂pre : B₂ ⊆ prefixFinset m ℓ := mem_powerset.mp hB₂pow
  have hge := genCone_tIntersecting hkm hm hI E₁ (minGen_subset_genCone F h₁m)
    E₂ (minGen_subset_genCone F hE₂m)
  by_cases hs₂ : s ∈ E₂
  · have h₂t : E₂ ∈ topGen k F s := mem_filter.mpr ⟨hE₂m, hs₂⟩
    by_cases hteq : (E₁ ∩ E₂).card = t
    · have hunion := (union_eq_prefix_of_inter_eq_t hkm hm hI hL (hpos := hpos) h₁ h₂t hteq).1
      have hne : E₂ ≠ B₂ := hno_eq E₂ h₂t hE₂B₂ hteq
      have hssub : E₂ ⊂ B₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hE₂B₂, hne⟩
      obtain ⟨y, hyB₂, hyE₂⟩ := exists_of_ssubset hssub
      have hypre : y ∈ E₁ ∪ E₂ := hunion ▸ hB₂pre hyB₂
      have hyE₁ : y ∈ E₁ := (mem_union.mp hypre).resolve_right hyE₂
      have hys : y ≠ s := fun h ↦ hyE₂ (h ▸ hs₂)
      have hsub : insert y ((E₁ ∩ E₂).erase s) ⊆ E₁.erase s ∩ B₂ := by
        intro z hz
        rw [mem_insert] at hz
        rcases hz with rfl | hz
        · exact mem_inter.mpr ⟨mem_erase.mpr ⟨hys, hyE₁⟩, hyB₂⟩
        · rw [mem_erase, mem_inter] at hz
          exact mem_inter.mpr ⟨mem_erase.mpr ⟨hz.1, hz.2.1⟩, hE₂B₂ hz.2.2⟩
      have hynot : y ∉ (E₁ ∩ E₂).erase s := fun h ↦ hyE₂ (mem_inter.mp (mem_of_mem_erase h)).2
      have hcard : (insert y ((E₁ ∩ E₂).erase s)).card = t := by
        rw [card_insert_of_notMem hynot, card_erase_add_one (mem_inter.mpr ⟨h₁s, hs₂⟩), hteq]
      exact hcard ▸ card_le_card hsub
    · have hsub : (E₁ ∩ E₂).erase s ⊆ E₁.erase s ∩ B₂ := by
        intro z hz
        rw [mem_erase, mem_inter] at hz
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨hz.1, hz.2.1⟩, hE₂B₂ hz.2.2⟩
      have her := card_erase_add_one (mem_inter.mpr ⟨h₁s, hs₂⟩)
      exact (by omega : t ≤ ((E₁ ∩ E₂).erase s).card).trans (card_le_card hsub)
  · have hsub : E₁ ∩ E₂ ⊆ E₁.erase s ∩ B₂ := by
      intro z hz
      rw [mem_inter] at hz
      have hzs : z ≠ s := fun h ↦ hs₂ (h ▸ hz.2)
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨hzs, hz.1⟩, hE₂B₂ hz.2⟩
    exact hge.trans (card_le_card hsub)

private lemma basis_swap_card_ineq {m k t : ℕ} {F : Finset (Finset (Fin m))}
    (hM : IsMaxTIntersecting k t F) {s : Fin m}
    {R_del R_pull : Finset (Finset (Fin m))} {c_del c_pull : ℕ}
    (hdel_sub : R_del ⊆ topGen k F s) (hpull_sub : R_pull ⊆ topGen k F s)
    (hdel_c : ∀ E ∈ R_del, E.card = c_del)
    (hpull_c : ∀ E ∈ R_pull, E.card = c_pull)
    (hI' : IsTIntersecting t ((prefixBasis k (familyExtent k F) F \ R_del) ∪ pullDown s R_pull)) :
    R_pull.card * (m - familyExtent k F).choose (k - (c_pull - 1)) ≤
      R_del.card * (m - familyExtent k F).choose (k - c_del) := by
  let ℓ := familyExtent k F
  let ℬ := prefixBasis k ℓ F
  let ℬ' := (ℬ \ R_del) ∪ pullDown s R_pull
  have hRdel_ℬ : R_del ⊆ ℬ := by
    intro E hE
    have hEm : E ∈ minGen k F := (mem_filter.mp (hdel_sub hE)).1
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_prefixFinset_of_mem_minGen hEm),
      (mem_filter.mp (minGen_subset_genCone F hEm)).2.1, E, hEm, Subset.refl E⟩
  have hℬ_ok : ∀ B ∈ ℬ, B ⊆ prefixFinset m ℓ ∧ B.card ≤ k := fun B hB ↦
    ⟨mem_powerset.mp (mem_filter.mp hB).1, (mem_filter.mp hB).2.1⟩
  have hpull_ok : ∀ B ∈ pullDown s R_pull, B ⊆ prefixFinset m ℓ ∧ B.card ≤ k := by
    intro B hB
    obtain ⟨E, hER, rfl⟩ := mem_image.mp hB
    have hEm : E ∈ minGen k F := (mem_filter.mp (hpull_sub hER)).1
    exact ⟨(erase_subset s E).trans (subset_prefixFinset_of_mem_minGen hEm),
      (card_le_card (erase_subset s E)).trans
        (mem_filter.mp (minGen_subset_genCone F hEm)).2.1⟩
  have hℬ'_ok : ∀ B ∈ ℬ', B ⊆ prefixFinset m ℓ ∧ B.card ≤ k := by
    intro B hB
    rw [mem_union] at hB
    rcases hB with hB1 | hB2
    · exact hℬ_ok B (mem_sdiff.mp hB1).1
    · exact hpull_ok B hB2
  have ⟨hdisj_full, hcard_pull⟩ := pullDown_disjoint_and_card hpull_sub
  have hdisj : Disjoint (ℬ \ R_del) (pullDown s R_pull) :=
    hdisj_full.symm.mono_left sdiff_subset
  have hF_card : F.card = ∑ B ∈ ℬ, (m - ℓ).choose (k - B.card) := by
    rw [← liftBasis_prefixBasis_eq hM.1, card_liftBasis hℬ_ok]
  have hF'_card : (liftBasis k ℓ ℬ').card =
      (∑ B ∈ ℬ \ R_del, (m - ℓ).choose (k - B.card)) +
        ∑ B ∈ pullDown s R_pull, (m - ℓ).choose (k - B.card) := by
    rw [card_liftBasis hℬ'_ok, sum_union hdisj]
  have hsplit : (∑ B ∈ ℬ \ R_del, (m - ℓ).choose (k - B.card)) +
      (∑ B ∈ R_del, (m - ℓ).choose (k - B.card)) =
      ∑ B ∈ ℬ, (m - ℓ).choose (k - B.card) := by
    rw [sum_sdiff hRdel_ℬ]
  have hsum_del : ∑ B ∈ R_del, (m - ℓ).choose (k - B.card) =
      R_del.card * (m - ℓ).choose (k - c_del) := by
    rw [sum_congr rfl fun B hB ↦ by rw [hdel_c B hB], sum_const, smul_eq_mul]
  have hsum_pull : ∑ B ∈ pullDown s R_pull, (m - ℓ).choose (k - B.card) =
      R_pull.card * (m - ℓ).choose (k - (c_pull - 1)) := by
    have hcard_each : ∀ B ∈ pullDown s R_pull, B.card = c_pull - 1 := by
      intro B hB
      obtain ⟨E, hER, rfl⟩ := mem_image.mp hB
      have hsE : s ∈ E := (mem_filter.mp (hpull_sub hER)).2
      have hEc : E.card = c_pull := hpull_c E hER
      have her := card_erase_add_one hsE
      omega
    rw [sum_congr rfl fun B hB ↦ by rw [hcard_each B hB], sum_const, smul_eq_mul, hcard_pull]
  have hmax : (liftBasis k ℓ ℬ').card ≤ F.card :=
    hM.2.2 _ (isUniform_liftBasis ℬ') (isTIntersecting_liftBasis hI')
  change R_pull.card * (m - ℓ).choose (k - (c_pull - 1)) ≤
    R_del.card * (m - ℓ).choose (k - c_del)
  omega

/--
Pair-swap pushing–pulling preserves `t`-intersection: for `i ≠ j` with `i + j = ℓ + t`, removing
`G₁(j)` from the prefix basis `ℬ` and adding `pullDown s G₁(i)` yields a `t`-intersecting basis.

- **Intuition**:
  - Two pulled-down sets `E₁ \ {s}, E₂ \ {s}` from `G₁(i)` cannot have `|E₁ ∩ E₂| = t`, since
    that would force `2 * i = ℓ + t = i + j`, contradicting `i ≠ j`.
  - For `B₁ = E₁ \ {s}` (`E₁ ∈ G₁(i)`) and `B₂ ∈ ℬ \ G₁(j)` containing `E₂ ∈ minGen k F`, the
    only tight case is `s ∈ E₂` and `|E₁ ∩ E₂| = t`, which forces `E₁ ∪ E₂ = [0, ℓ)` and
    `|E₂| = j`, so `E₂ ∈ G₁(j)`; since `B₂ ∉ G₁(j)`, `E₂ ⊊ B₂`, and any `x ∈ B₂ \ E₂` must lie
    in `E₁ \ {s} = B₁`, recovering the `t`-th common element!
- **Necessity of hypotheses**:
  - Without `i ≠ j`, two sets in `G₁(i)` with `|E₁ ∩ E₂| = t` drop to intersection `t - 1`.
  - Without `i + j = ℓ + t`, the tight partner `E₂` of `E₁ ∈ G₁(i)` would not be removed in `G₁(j)`.
-/
lemma pairSwap_tIntersecting {m k t i j : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hI : IsTIntersecting t F) (hL : IsLeftCompressed F)
    (hpos : 0 < familyExtent k F) (hij : i ≠ j) (hsum : i + j = familyExtent k F + t) :
    let ℓ := familyExtent k F
    let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
    IsTIntersecting t ((prefixBasis k ℓ F \ topGenCard k F s j) ∪
      pullDown s (topGenCard k F s i)) := by
  intro ℓ s B₁ hB₁ B₂ hB₂
  rw [mem_union] at hB₁ hB₂
  have hmix : ∀ A ∈ pullDown s (topGenCard k F s i),
      ∀ B ∈ prefixBasis k ℓ F \ topGenCard k F s j, t ≤ (A ∩ B).card := by
    intro A hA B hB
    obtain ⟨E₁, hE₁, rfl⟩ := mem_image.mp hA
    have hE₁t : E₁ ∈ topGen k F s := (mem_filter.mp hE₁).1
    have hE₁c : E₁.card = i := (mem_filter.mp hE₁).2
    refine mixed_pullDown_inter_ge hkm hm hI hL hpos hE₁t (mem_sdiff.mp hB).1 ?_
    intro E₂ hE₂t _ hteq hEq
    have hc := (union_eq_prefix_of_inter_eq_t hkm hm hI hL (hpos := hpos) hE₁t hE₂t hteq).2
    have hE₂j : E₂ ∈ topGenCard k F s j := mem_filter.mpr ⟨hE₂t, by omega⟩
    exact (mem_sdiff.mp hB).2 (hEq ▸ hE₂j)
  rcases hB₁ with h1 | h1
  · rcases hB₂ with h2 | h2
    · obtain ⟨_, _, E₁, hE₁m, hE₁B₁⟩ := mem_filter.mp (mem_sdiff.mp h1).1
      obtain ⟨_, _, E₂, hE₂m, hE₂B₂⟩ := mem_filter.mp (mem_sdiff.mp h2).1
      exact (genCone_tIntersecting hkm hm hI E₁ (minGen_subset_genCone F hE₁m)
        E₂ (minGen_subset_genCone F hE₂m)).trans (card_le_card (inter_subset_inter hE₁B₁ hE₂B₂))
    · rw [inter_comm]
      exact hmix B₂ h2 B₁ h1
  · rcases hB₂ with h2 | h2
    · exact hmix B₁ h1 B₂ h2
    · obtain ⟨E₁, hE₁, rfl⟩ := mem_image.mp h1
      obtain ⟨E₂, hE₂, rfl⟩ := mem_image.mp h2
      have hE₁t : E₁ ∈ topGen k F s := (mem_filter.mp hE₁).1
      have hE₂t : E₂ ∈ topGen k F s := (mem_filter.mp hE₂).1
      have hE₁c : E₁.card = i := (mem_filter.mp hE₁).2
      have hE₂c : E₂.card = i := (mem_filter.mp hE₂).2
      have hge := genCone_tIntersecting hkm hm hI E₁
        (minGen_subset_genCone F (mem_filter.mp hE₁t).1)
        E₂ (minGen_subset_genCone F (mem_filter.mp hE₂t).1)
      have hne : (E₁ ∩ E₂).card ≠ t := by
        intro hteq
        have hc := (union_eq_prefix_of_inter_eq_t hkm hm hI hL (hpos := hpos) hE₁t hE₂t hteq).2
        omega
      have her := card_erase_add_one
        (mem_inter.mpr ⟨(mem_filter.mp hE₁t).2, (mem_filter.mp hE₂t).2⟩)
      have hEq : E₁.erase s ∩ E₂.erase s = (E₁ ∩ E₂).erase s := by
        ext x
        simp only [mem_inter, mem_erase]
        tauto
      rw [hEq]
      omega

/--
Maximality of `F` under the pair-swap perturbation yields the cardinality inequality
`|G₁(i)| * (m - ℓ).choose (k - i + 1) ≤ |G₁(j)| * (m - ℓ).choose (k - j)`.

- **Intuition**: lifting the `t`-intersecting basis from `pairSwap_tIntersecting` produces a
  `k`-uniform `t`-intersecting family of size `|F| - |G₁(j)| * C(m - ℓ, k - j) + |G₁(i)| *
  C(m - ℓ, k - (i - 1))`, which cannot exceed `|F|` by maximality.
- **Necessity of hypotheses**: requires `1 ≤ i` (automatic for `E ∈ G₁(i)` since `s ∈ E`) and
  `i ≤ k`, `j ≤ k` (automatic for nonempty `G₁(i), G₁(j)`).
-/
lemma pairSwap_ineq {m k t i j : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hM : IsMaxTIntersecting k t F) (hL : IsLeftCompressed F)
    (hpos : 0 < familyExtent k F) (hi : 1 ≤ i) (hik : i ≤ k)
    (hij : i ≠ j) (hsum : i + j = familyExtent k F + t) :
    let ℓ := familyExtent k F
    let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
    (topGenCard k F s i).card * (m - ℓ).choose (k - i + 1) ≤
      (topGenCard k F s j).card * (m - ℓ).choose (k - j) := by
  intro ℓ s
  have hI' := pairSwap_tIntersecting hkm hm hM.2.1 hL hpos hij hsum
  have hineq := basis_swap_card_ineq hM (s := s)
    (R_del := topGenCard k F s j) (R_pull := topGenCard k F s i) (c_del := j) (c_pull := i)
    (filter_subset _ _) (filter_subset _ _)
    (fun _ h ↦ (mem_filter.mp h).2) (fun _ h ↦ (mem_filter.mp h).2) hI'
  have hsub : k - (i - 1) = k - i + 1 := by omega
  rwa [hsub] at hineq

/--
Strict binomial product inequality: whenever `b + 2 ≤ N - a` and `a + 2 ≤ N - b`,
`N.choose a * N.choose b < N.choose (a + 1) * N.choose (b + 1)`.

- **Intuition**: multiply both sides by `(a + 1) * (b + 1) > 0` and apply
  `Nat.choose_succ_right_eq` twice; the RHS becomes `(N - a) * (N - b) * C(N, a) * C(N, b)`, which
  strictly exceeds `(a + 1) * (b + 1) * C(N, a) * C(N, b)` because `C(N, a), C(N, b) > 0` and
  `N - a > b + 1`, `N - b > a + 1`.
- **Necessity of hypotheses**: when `N - a = b + 1` and `N - b = a + 1` (corresponding to the
  boundary `m = 2 * k - t + 1`), exact equality holds by `Nat.choose_symm`!
-/
lemma choose_mul_choose_lt {N a b : ℕ} (ha : b + 2 ≤ N - a) (hb : a + 2 ≤ N - b) :
    N.choose a * N.choose b < N.choose (a + 1) * N.choose (b + 1) := by
  have hca : 0 < N.choose a := Nat.choose_pos (by omega)
  have hcb : 0 < N.choose b := Nat.choose_pos (by omega)
  have h1 := Nat.choose_succ_right_eq N a
  have h2 := Nat.choose_succ_right_eq N b
  have hprod : N.choose (a + 1) * N.choose (b + 1) * ((a + 1) * (b + 1)) =
      N.choose a * N.choose b * ((N - a) * (N - b)) := by
    calc N.choose (a + 1) * N.choose (b + 1) * ((a + 1) * (b + 1))
        = (N.choose (a + 1) * (a + 1)) * (N.choose (b + 1) * (b + 1)) := by ring
      _ = (N.choose a * (N - a)) * (N.choose b * (N - b)) := by rw [h1, h2]
      _ = N.choose a * N.choose b * ((N - a) * (N - b)) := by ring
  have hlt_fac : (a + 1) * (b + 1) < (N - a) * (N - b) := by nlinarith
  have hlt_all : N.choose a * N.choose b * ((a + 1) * (b + 1)) <
      N.choose (a + 1) * N.choose (b + 1) * ((a + 1) * (b + 1)) := by
    rw [hprod]
    exact Nat.mul_lt_mul_of_pos_left hlt_fac (Nat.mul_pos hca hcb)
  exact Nat.lt_of_mul_lt_mul_right hlt_all

/--
Parity and uniformity of top generators (AK 1997): for `2 ≤ t < k` and `2 * k - t + 2 ≤ m`, if
`F` is a maximum left-compressed `k`-uniform `t`-intersecting family with `t < familyExtent k F`,
then `familyExtent k F = t + 2 * r` for some `r ≥ 1` and every `E ∈ topGen k F s` has exact
cardinality `t + r`.

- **Intuition**: if any `E₁ ∈ topGen k F s` had `2 * |E₁| ≠ ℓ + t`, its partner `E₂` from
  `exists_partner_of_mem_topGen` would have `j = ℓ + t - i ≠ i`, making both `G₁(i)` and `G₁(j)`
  nonempty. Multiplying `pairSwap_ineq` for `(i, j)` and `(j, i)` and cancelling `|G₁(i)|*|G₁(j)|`
  contradicts `choose_mul_choose_lt` (since `2 * k - t + 2 ≤ m` guarantees `N - a ≥ b + 2`).
- **Necessity of hypotheses**:
  - Without `2 * k - t + 2 ≤ m`, at `m = 2 * k - t + 1` the binomial inequality can be an equality.
  - Without `t < familyExtent k F`, `r = 0` occurs (the `t`-star `ℱ_{t, 0}`).
-/
lemma topGen_card_eq_mid {m k t : ℕ} (htk : t < k) (hm : 2 * k - t + 2 ≤ m)
    {F : Finset (Finset (Fin m))} (hM : IsMaxTIntersecting k t F) (hL : IsLeftCompressed F)
    (hlt : t < familyExtent k F) :
    ∃ r : ℕ, 1 ≤ r ∧ familyExtent k F = t + 2 * r ∧
      ∀ E ∈ topGen k F ⟨familyExtent k F - 1, by
        have := familyExtent_le (k := k) F; omega⟩, E.card = t + r := by
  let ℓ := familyExtent k F
  have hpos : 0 < ℓ := by omega
  have hkm : k ≤ m := by omega
  have hm' : 2 * k - t < m := by omega
  let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
  have hmid : ∀ E₁ ∈ topGen k F s, 2 * E₁.card = ℓ + t := by
    intro E₁ hE₁
    by_contra hne
    obtain ⟨E₂, hE₂, hteq⟩ := exists_partner_of_mem_topGen hkm hm' hM hpos hE₁
    have hsum := (union_eq_prefix_of_inter_eq_t hkm hm' hM.2.1 hL (hpos := hpos) hE₁ hE₂ hteq).2
    let i := E₁.card
    let j := E₂.card
    have hij : i ≠ j := by omega
    have hi1 : 1 ≤ i := card_pos.mpr ⟨s, (mem_filter.mp hE₁).2⟩
    have hj1 : 1 ≤ j := card_pos.mpr ⟨s, (mem_filter.mp hE₂).2⟩
    have hik : i ≤ k :=
      (mem_filter.mp (minGen_subset_genCone F (mem_filter.mp hE₁).1)).2.1
    have hjk : j ≤ k :=
      (mem_filter.mp (minGen_subset_genCone F (mem_filter.mp hE₂).1)).2.1
    have hc₁ : 0 < (topGenCard k F s i).card :=
      card_pos.mpr ⟨E₁, mem_filter.mpr ⟨hE₁, rfl⟩⟩
    have hc₂ : 0 < (topGenCard k F s j).card :=
      card_pos.mpr ⟨E₂, mem_filter.mpr ⟨hE₂, rfl⟩⟩
    have hineq1 := pairSwap_ineq hkm hm' hM hL hpos hi1 hik hij hsum
    have hineq2 := pairSwap_ineq hkm hm' hM hL hpos hj1 hjk hij.symm (by omega)
    have hmul : ((topGenCard k F s i).card * (topGenCard k F s j).card) *
        ((m - ℓ).choose (k - i + 1) * (m - ℓ).choose (k - j + 1)) ≤
        ((topGenCard k F s i).card * (topGenCard k F s j).card) *
        ((m - ℓ).choose (k - i) * (m - ℓ).choose (k - j)) := by
      have h12 := Nat.mul_le_mul hineq1 hineq2
      calc ((topGenCard k F s i).card * (topGenCard k F s j).card) *
            ((m - ℓ).choose (k - i + 1) * (m - ℓ).choose (k - j + 1))
          = ((topGenCard k F s i).card * (m - ℓ).choose (k - i + 1)) *
            ((topGenCard k F s j).card * (m - ℓ).choose (k - j + 1)) := by ring
        _ ≤ ((topGenCard k F s j).card * (m - ℓ).choose (k - j)) *
            ((topGenCard k F s i).card * (m - ℓ).choose (k - i)) := h12
        _ = ((topGenCard k F s i).card * (topGenCard k F s j).card) *
            ((m - ℓ).choose (k - i) * (m - ℓ).choose (k - j)) := by ring
    have hle := Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hc₁ hc₂)
    have hlt_ch := choose_mul_choose_lt (N := m - ℓ) (a := k - i) (b := k - j) (by omega) (by omega)
    omega
  obtain ⟨E₀, hE₀m, hE₀s⟩ := exists_top_mem_minGen (k := k) (F := F) hpos
  have hE₀t : E₀ ∈ topGen k F s := mem_filter.mpr ⟨hE₀m, hE₀s⟩
  have hE₀2 := hmid E₀ hE₀t
  refine ⟨E₀.card - t, by omega, by omega, fun E hE ↦ ?_⟩
  have hE2 := hmid E hE
  omega

/--
Coordinate-pull pushing–pulling preserves `t`-intersection: for any coordinate `x < s`, removing
`G_{1, x}` from the prefix basis `ℬ` and pulling down `G₁ \ G_{1, x}` yields a `t`-intersecting
basis.

- **Intuition**:
  - Two pulled-down sets `E₁ \ {s}, E₂ \ {s}` missing `x` have `x ∉ E₁ ∪ E₂`, so
    `E₁ ∪ E₂ ≠ [0, ℓ)`, hence `|E₁ ∩ E₂| ≥ t + 1` by `union_eq_prefix_of_inter_eq_t`.
  - For `B₁ = E₁ \ {s}` (`x ∉ E₁`) and `B₂ ∈ ℬ \ G_{1, x}` containing `E₂ ∈ minGen k F`, if
    `s ∈ E₂` and `|E₁ ∩ E₂| = t`, then `E₁ ∪ E₂ = [0, ℓ)` forces `x ∈ E₂`, so `E₂ ∈ G_{1, x}`;
    hence `E₂ ⊊ B₂`, and any `y ∈ B₂ \ E₂` lies in `E₁ \ {s} = B₁`, giving `|B₁ ∩ B₂| ≥ t`.
- **Necessity of hypotheses**: `x < s` ensures `x ∈ prefixFinset m ℓ`, so `x ∉ E₁ ∪ E₂` rules out
  `E₁ ∪ E₂ = prefixFinset m ℓ`.
-/
lemma coordPull_tIntersecting {m k t : ℕ} (hkm : k ≤ m) (hm : 2 * k - t < m)
    {F : Finset (Finset (Fin m))} (hI : IsTIntersecting t F) (hL : IsLeftCompressed F)
    (hpos : 0 < familyExtent k F)
    (x : Fin m) (hx : (x : ℕ) < familyExtent k F - 1) :
    let ℓ := familyExtent k F
    let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
    IsTIntersecting t ((prefixBasis k ℓ F \ topGenMem k F s x) ∪
      pullDown s (topGen k F s \ topGenMem k F s x)) := by
  intro ℓ s B₁ hB₁ B₂ hB₂
  have hxpre : x ∈ prefixFinset m ℓ := mem_filter.mpr ⟨mem_univ x, by omega⟩
  rw [mem_union] at hB₁ hB₂
  have hmix : ∀ A ∈ pullDown s (topGen k F s \ topGenMem k F s x),
      ∀ B ∈ prefixBasis k ℓ F \ topGenMem k F s x, t ≤ (A ∩ B).card := by
    intro A hA B hB
    obtain ⟨E₁, hE₁, rfl⟩ := mem_image.mp hA
    have hE₁t : E₁ ∈ topGen k F s := (mem_sdiff.mp hE₁).1
    have hxE₁ : x ∉ E₁ := fun h ↦ (mem_sdiff.mp hE₁).2 (mem_filter.mpr ⟨hE₁t, h⟩)
    refine mixed_pullDown_inter_ge hkm hm hI hL hpos hE₁t (mem_sdiff.mp hB).1 ?_
    intro E₂ hE₂t _ hteq hEq
    have hunion := (union_eq_prefix_of_inter_eq_t hkm hm hI hL (hpos := hpos) hE₁t hE₂t hteq).1
    have hxE₂ : x ∈ E₂ := (mem_union.mp (hunion.symm ▸ hxpre)).resolve_left hxE₁
    exact (mem_sdiff.mp hB).2 (hEq ▸ mem_filter.mpr ⟨hE₂t, hxE₂⟩)
  rcases hB₁ with h1 | h1
  · rcases hB₂ with h2 | h2
    · obtain ⟨_, _, E₁, hE₁m, hE₁B₁⟩ := mem_filter.mp (mem_sdiff.mp h1).1
      obtain ⟨_, _, E₂, hE₂m, hE₂B₂⟩ := mem_filter.mp (mem_sdiff.mp h2).1
      exact (genCone_tIntersecting hkm hm hI E₁ (minGen_subset_genCone F hE₁m)
        E₂ (minGen_subset_genCone F hE₂m)).trans (card_le_card (inter_subset_inter hE₁B₁ hE₂B₂))
    · rw [inter_comm]
      exact hmix B₂ h2 B₁ h1
  · rcases hB₂ with h2 | h2
    · exact hmix B₁ h1 B₂ h2
    · obtain ⟨E₁, hE₁, rfl⟩ := mem_image.mp h1
      obtain ⟨E₂, hE₂, rfl⟩ := mem_image.mp h2
      have hE₁t : E₁ ∈ topGen k F s := (mem_sdiff.mp hE₁).1
      have hE₂t : E₂ ∈ topGen k F s := (mem_sdiff.mp hE₂).1
      have hxE₁ : x ∉ E₁ := fun h ↦ (mem_sdiff.mp hE₁).2 (mem_filter.mpr ⟨hE₁t, h⟩)
      have hxE₂ : x ∉ E₂ := fun h ↦ (mem_sdiff.mp hE₂).2 (mem_filter.mpr ⟨hE₂t, h⟩)
      have hge := genCone_tIntersecting hkm hm hI E₁
        (minGen_subset_genCone F (mem_filter.mp hE₁t).1)
        E₂ (minGen_subset_genCone F (mem_filter.mp hE₂t).1)
      have hne : (E₁ ∩ E₂).card ≠ t := by
        intro hteq
        have hunion := (union_eq_prefix_of_inter_eq_t hkm hm hI hL (hpos := hpos) hE₁t hE₂t hteq).1
        exact (mem_union.mp (hunion.symm ▸ hxpre)).elim hxE₁ hxE₂
      have her := card_erase_add_one
        (mem_inter.mpr ⟨(mem_filter.mp hE₁t).2, (mem_filter.mp hE₂t).2⟩)
      have hEq : E₁.erase s ∩ E₂.erase s = (E₁ ∩ E₂).erase s := by
        ext z
        simp only [mem_inter, mem_erase]
        tauto
      rw [hEq]
      omega

/--
For each coordinate `x < s`, maximality of `F` under `coordPull_tIntersecting` gives
`(|G₁| - |G_{1, x}|) * C(m - ℓ, k - (t + r) + 1) ≤ |G_{1, x}| * C(m - ℓ, k - (t + r))`.

- **Intuition**: lifting the `t`-intersecting basis from `coordPull_tIntersecting` replaces
  `|G_{1, x}|` slices of cardinality `C(m - ℓ, k - (t + r))` by `|G₁| - |G_{1, x}|` slices of
  cardinality `C(m - ℓ, k - (t + r) + 1)`; maximality forces the net change to be `≤ 0`.
- **Necessity of hypotheses**: `∀ E ∈ G₁, E.card = t + r` ensures all removed and pulled-down sets
  have uniform binomial slice weights.
-/
lemma coordPull_ineq {m k t r : ℕ} (ht : 2 ≤ t) (htk : t < k) (hm : 2 * k - t + 2 ≤ m)
    {F : Finset (Finset (Fin m))} (hM : IsMaxTIntersecting k t F) (hL : IsLeftCompressed F)
    (hℓ : familyExtent k F = t + 2 * r) (hr : 1 ≤ r)
    (hunif : ∀ E ∈ topGen k F ⟨familyExtent k F - 1, by
      have := familyExtent_le (k := k) F; omega⟩, E.card = t + r)
    (x : Fin m) (hx : (x : ℕ) < familyExtent k F - 1) :
    let ℓ := familyExtent k F
    let s : Fin m := ⟨ℓ - 1, by have := familyExtent_le (k := k) F; omega⟩
    ((topGen k F s).card - (topGenMem k F s x).card) * (m - ℓ).choose (k - (t + r) + 1) ≤
      (topGenMem k F s x).card * (m - ℓ).choose (k - (t + r)) := by
  intro ℓ s
  have hpos : 0 < ℓ := by omega
  have hkm : k ≤ m := by omega
  have hm' : 2 * k - t < m := by omega
  have hI' := coordPull_tIntersecting hkm hm' hM.2.1 hL hpos x hx
  have hineq := basis_swap_card_ineq hM (s := s)
    (R_del := topGenMem k F s x) (R_pull := topGen k F s \ topGenMem k F s x)
    (c_del := t + r) (c_pull := t + r)
    (filter_subset _ _) sdiff_subset
    (fun E hE ↦ hunif E (filter_subset _ _ hE))
    (fun E hE ↦ hunif E (mem_sdiff.mp hE).1) hI'
  have hsub_mem : topGenMem k F s x ⊆ topGen k F s := filter_subset _ _
  rw [card_sdiff_of_subset hsub_mem] at hineq
  have htrk : t + r ≤ k := by
    obtain ⟨E₀, hE₀m, hE₀s⟩ := exists_top_mem_minGen (k := k) (F := F) hpos
    have hE₀t : E₀ ∈ topGen k F s := mem_filter.mpr ⟨hE₀m, hE₀s⟩
    have h1 := hunif E₀ hE₀t
    have h2 := (mem_filter.mp (minGen_subset_genCone F hE₀m)).2.1
    omega
  have hsub : k - (t + r - 1) = k - (t + r) + 1 := by omega
  rwa [hsub] at hineq

/--
Fundamental Ahlswede–Khachatrian extent inequality: for `2 ≤ t < k` and `2 * k - t + 2 ≤ m`, any
maximum left-compressed `k`-uniform `t`-intersecting family `F` has `familyExtent k F = t + 2 * r`
for some `r : ℕ`, and whenever `1 ≤ r`,
`r * (m + 2 * t - 2 * k - 2) ≤ (t - 1) * (k - t + 1)`.

- **Intuition**: if `ℓ = t`, take `r = 0`. Otherwise `t < ℓ`, so `topGen_card_eq_mid` gives
  `ℓ = t + 2 * r` (`r ≥ 1`) with every `E ∈ G₁` of size `t + r`. Summing `coordPull_ineq` over
  all `ℓ - 1 = t + 2 * r - 1` coordinates `x < s`, each `E ∈ G₁` contains exactly `t + r - 1`
  such coordinates and misses `r` of them. Cancelling `|G₁| > 0` yields
  `r * C(m - ℓ, k - t - r + 1) ≤ (t + r - 1) * C(m - ℓ, k - t - r)`, which simplifies via
  `Nat.choose_succ_right_eq` to `r * (m + 2 * t - 2 * k - 2) ≤ (t - 1) * (k - t + 1)`.
- **Necessity of hypotheses**:
  - Without `2 ≤ t`, at `t = 1` the RHS is `0`, forcing `r = 0` (which actually holds for EKR too!).
  - Without `2 * k - t + 2 ≤ m`, at `m = 2 * k - t + 1` parity `ℓ = t + 2 * r` is not forced by
    `topGen_card_eq_mid`.
-/
theorem extent_bound {m k t : ℕ} (ht : 2 ≤ t) (htk : t < k) (hm : 2 * k - t + 2 ≤ m)
    {F : Finset (Finset (Fin m))} (hM : IsMaxTIntersecting k t F) (hL : IsLeftCompressed F) :
    ∃ r : ℕ, familyExtent k F = t + 2 * r ∧
      (1 ≤ r → r * (m + 2 * t - 2 * k - 2) ≤ (t - 1) * (k - t + 1)) := by
  have hkm : k ≤ m := by omega
  have hm' : 2 * k - t < m := by omega
  have hFne : F.Nonempty := by
    let A₀ : Finset (Fin m) := prefixFinset m k
    have hA₀c : A₀.card = k := card_prefixFinset_of_le hkm
    have hle := hM.2.2 {A₀}
      (fun A hA ↦ (mem_singleton.mp hA) ▸ hA₀c)
      (fun A hA B hB ↦ by
        rw [mem_singleton.mp hA, mem_singleton.mp hB, inter_self, hA₀c]
        omega)
    rw [card_singleton] at hle
    exact card_pos.mp (by omega)
  have ht_le_ℓ : t ≤ familyExtent k F := by
    obtain ⟨E, hEm⟩ := minGen_nonempty hM.1 hFne
    have h1 := card_ge_t_of_mem_genCone hkm hm' hM.2.1 (minGen_subset_genCone F hEm)
    have h2 := card_le_card (subset_prefixFinset_of_mem_minGen hEm)
    have h3 := card_prefixFinset_of_le (familyExtent_le (k := k) F)
    omega
  by_cases hteq : familyExtent k F = t
  · exact ⟨0, by omega, fun h ↦ by omega⟩
  · have hlt : t < familyExtent k F := by omega
    obtain ⟨r, hr, hℓ, hunif⟩ := topGen_card_eq_mid htk hm hM hL hlt
    refine ⟨r, hℓ, fun _ ↦ ?_⟩
    let ℓ := familyExtent k F
    have hpos : 0 < ℓ := by omega
    have hℓm : ℓ ≤ m := familyExtent_le (k := k) F
    let s : Fin m := ⟨ℓ - 1, by omega⟩
    let G₁ := topGen k F s
    let P' := prefixFinset m (ℓ - 1)
    have hP'_card : P'.card = ℓ - 1 := card_prefixFinset_of_le (by omega)
    have hG₁_pos : 0 < G₁.card := by
      obtain ⟨E₀, hE₀m, hE₀s⟩ := exists_top_mem_minGen (k := k) (F := F) hpos
      exact card_pos.mpr ⟨E₀, mem_filter.mpr ⟨hE₀m, hE₀s⟩⟩
    have htrk : t + r ≤ k := by
      obtain ⟨E₀, hE₀⟩ := card_pos.mp hG₁_pos
      have h1 := hunif E₀ hE₀
      have h2 := (mem_filter.mp (minGen_subset_genCone F (mem_filter.mp hE₀).1)).2.1
      omega
    have hsum_mem : ∑ x ∈ P', (topGenMem k F s x).card = G₁.card * (t + r - 1) := by
      calc ∑ x ∈ P', (topGenMem k F s x).card
          = ∑ x ∈ P', ∑ E ∈ G₁, if x ∈ E then 1 else 0 := by
            refine sum_congr rfl fun x _ ↦ ?_
            exact card_filter (fun E ↦ x ∈ E) G₁
        _ = ∑ E ∈ G₁, ∑ x ∈ P', if x ∈ E then 1 else 0 := sum_comm
        _ = ∑ E ∈ G₁, (E.erase s).card := by
            refine sum_congr rfl fun E hE ↦ ?_
            rw [← card_filter]
            congr 1
            ext x
            simp only [mem_filter, P', prefixFinset, mem_univ, true_and, mem_erase]
            constructor
            · rintro ⟨hxlt, hxE⟩
              exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [s] at this; omega, hxE⟩
            · rintro ⟨hxs, hxE⟩
              have hxpre := (mem_filter.mp
                (subset_prefixFinset_of_mem_minGen (mem_filter.mp hE).1 hxE)).2
              have hne : (x : ℕ) ≠ ℓ - 1 := fun h ↦ hxs (Fin.ext h)
              exact ⟨by omega, hxE⟩
        _ = ∑ _E ∈ G₁, (t + r - 1) := by
            refine sum_congr rfl fun E hE ↦ ?_
            have hEc := hunif E hE
            have her := card_erase_add_one (mem_filter.mp hE).2
            omega
        _ = G₁.card * (t + r - 1) := by rw [sum_const, smul_eq_mul]
    have hsum_miss : ∑ x ∈ P', (G₁.card - (topGenMem k F s x).card) = G₁.card * r := by
      have hadd : (∑ x ∈ P', (G₁.card - (topGenMem k F s x).card)) +
          ∑ x ∈ P', (topGenMem k F s x).card = ∑ _x ∈ P', G₁.card := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        have hle : (topGenMem k F s x).card ≤ G₁.card := card_le_card (filter_subset _ _)
        omega
      rw [hsum_mem, sum_const, smul_eq_mul, hP'_card] at hadd
      have h1 : (ℓ - 1) * G₁.card = G₁.card * (t + r - 1) + G₁.card * r := by
        have hℓ' : ℓ - 1 = (t + r - 1) + r := by omega
        rw [hℓ']
        ring
      omega
    have hsum_ineq :
        ∑ x ∈ P', (G₁.card - (topGenMem k F s x).card) * (m - ℓ).choose (k - (t + r) + 1) ≤
        ∑ x ∈ P', (topGenMem k F s x).card * (m - ℓ).choose (k - (t + r)) :=
      sum_le_sum fun x hx ↦ coordPull_ineq ht htk hm hM hL hℓ hr hunif x (mem_filter.mp hx).2
    rw [← sum_mul, ← sum_mul, hsum_miss, hsum_mem] at hsum_ineq
    have hcancel : r * (m - ℓ).choose (k - (t + r) + 1) ≤
        (t + r - 1) * (m - ℓ).choose (k - (t + r)) := by
      have h1 : G₁.card * (r * (m - ℓ).choose (k - (t + r) + 1)) ≤
          G₁.card * ((t + r - 1) * (m - ℓ).choose (k - (t + r))) := by
        linarith
      exact Nat.le_of_mul_le_mul_left h1 hG₁_pos
    let N := m - ℓ
    let d := k - (t + r)
    have hch := Nat.choose_succ_right_eq N d
    have hpos_ch : 0 < N.choose d := Nat.choose_pos (by omega)
    have hmul_d : N.choose d * (r * (N - d)) ≤ N.choose d * ((t + r - 1) * (d + 1)) := by
      have h1 : (r * N.choose (d + 1)) * (d + 1) ≤ ((t + r - 1) * N.choose d) * (d + 1) :=
        Nat.mul_le_mul_right (d + 1) hcancel
      calc N.choose d * (r * (N - d))
          = r * (N.choose d * (N - d)) := by ring
        _ = r * (N.choose (d + 1) * (d + 1)) := by rw [← hch]
        _ = (r * N.choose (d + 1)) * (d + 1) := by ring
        _ ≤ ((t + r - 1) * N.choose d) * (d + 1) := h1
        _ = N.choose d * ((t + r - 1) * (d + 1)) := by ring
    have hnd := Nat.le_of_mul_le_mul_left hmul_d hpos_ch
    have hnd_z : (r : ℤ) * ((N - d : ℕ) : ℤ) ≤ ((t + r - 1 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) := by
      exact_mod_cast hnd
    have hN_sub : ((N - d : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) - (r : ℤ) := by omega
    have htr_sub : ((t + r - 1 : ℕ) : ℤ) = (t : ℤ) + (r : ℤ) - 1 := by omega
    have hd_add : ((d + 1 : ℕ) : ℤ) = (k : ℤ) - (t : ℤ) - (r : ℤ) + 1 := by omega
    rw [hN_sub, htr_sub, hd_add] at hnd_z
    have hgoal_z : (r : ℤ) * ((m + 2 * t - 2 * k - 2 : ℕ) : ℤ) ≤
        ((t - 1 : ℕ) : ℤ) * ((k - t + 1 : ℕ) : ℤ) := by
      have h1 : ((m + 2 * t - 2 * k - 2 : ℕ) : ℤ) = (m : ℤ) + 2 * (t : ℤ) - 2 * (k : ℤ) - 2 := by
        omega
      have h2 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      have h3 : ((k - t + 1 : ℕ) : ℤ) = (k : ℤ) - (t : ℤ) + 1 := by omega
      rw [h1, h2, h3]
      nlinarith
    exact_mod_cast hgoal_z

end Erdos83AK
