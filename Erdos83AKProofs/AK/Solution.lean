/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Erdos83AKProofs.AKCore

/-!
# Solution: Ahlswede–Khachatrian Complete Intersection Theorem (Erdős Problem 83)

Sorry-free Lean 4 proof of `Erdos83.erdos_83.variants.ahlswede_khachatrian`, following the
generating-set pushing–pulling method of Ahlswede and Khachatrian [AhKh97] combined with
complementation duality and shifting Erdős–Ko–Rado at the boundary `m = 2 * k - t + 1`.
-/

@[expose] public section

namespace Erdos83

open Finset Erdos83AK

private lemma card_prefix_of_le {m ℓ : ℕ} (h : ℓ ≤ m) : (prefixFinset m ℓ).card = ℓ := by
  have hc := card_compl_prefixFinset m ℓ
  have hs := card_sdiff_of_subset (subset_univ (prefixFinset m ℓ))
  rw [card_univ, Fintype.card_fin] at hs
  have hle : (prefixFinset m ℓ).card ≤ m := by
    simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ (prefixFinset m ℓ))
  omega

/--
Boundary case `m ≤ 2 * k - t`: taking `r = k - t` makes `t + 2 * r = 2 * k - t ≥ m`, so
`franklFamily m k t (k - t)` contains every `k`-subset of `Fin m`.

- **Intuition**: every element `i : Fin m` satisfies `(i : ℕ) < m ≤ t + 2 * (k - t)`, so
  `A.filter (· < t + 2 * (k - t)) = A`, whose cardinality is `k = t + (k - t)`.
- **Necessity of hypotheses**: when `m > 2 * k - t`, `k`-subsets can include elements `≥ 2 * k - t`
  and fail to lie in `franklFamily m k t (k - t)`.
-/
private lemma case_le_two_mul_sub {m k t : ℕ} (htk : t ≤ k) (hm : m ≤ 2 * k - t)
    {F : Finset (Finset (Fin m))} (hU : IsUniform k F) :
    F.card ≤ (franklFamily m k t (k - t)).card := by
  refine card_le_card fun A hA ↦ ?_
  have hfilt : A.filter (fun i : Fin m ↦ (i : ℕ) < t + 2 * (k - t)) = A := by
    rw [filter_eq_self]
    intro i _
    have hi : (i : ℕ) < m := i.isLt
    omega
  refine mem_filter.mpr ⟨mem_univ A, hU A hA, ?_⟩
  rw [hfilt, hU A hA]
  omega

/--
Boundary case `t = k`: a `k`-uniform `k`-intersecting family has at most `1` set, while
`franklFamily m k k 0` contains `{0, ..., k - 1}` and has size `1`.

- **Intuition**: if `A, B ∈ F` have `|A| = |B| = k` and `|A ∩ B| ≥ k`, then `A = B`.
- **Necessity of hypotheses**: `k ≤ m` guarantees `[0, k) ⊆ Fin m` has size `k`.
-/
private lemma case_t_eq_k {m k : ℕ} (hkm : k ≤ m)
    {F : Finset (Finset (Fin m))} (hU : IsUniform k F) (hI : IsTIntersecting k F) :
    F.card ≤ (franklFamily m k k 0).card := by
  have hF1 : F.card ≤ 1 := by
    by_cases hne : F.Nonempty
    · obtain ⟨A, hA⟩ := hne
      have hsub : F ⊆ {A} := by
        intro B hB
        rw [mem_singleton]
        have hAB : k ≤ (A ∩ B).card := hI A hA B hB
        have h1 : A ∩ B = A :=
          eq_of_subset_of_card_le inter_subset_left (by rw [hU A hA]; exact hAB)
        have h2 : A ∩ B = B :=
          eq_of_subset_of_card_le inter_subset_right (by rw [hU B hB]; exact hAB)
        exact h2.symm.trans h1
      exact (card_le_card hsub).trans (by simp)
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le 1
  let A₀ : Finset (Fin m) := prefixFinset m k
  have hA₀c : A₀.card = k := card_prefix_of_le hkm
  have hA₀mem : A₀ ∈ franklFamily m k k 0 := by
    have hfilt : A₀.filter (fun i : Fin m ↦ (i : ℕ) < k + 2 * 0) = A₀ := by
      rw [filter_eq_self]
      intro i hi
      simpa using (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ A₀, hA₀c, ?_⟩
    rw [hfilt, hA₀c]
    omega
  have hge1 : 1 ≤ (franklFamily m k k 0).card := card_pos.mpr ⟨A₀, hA₀mem⟩
  exact hF1.trans hge1

/--
Boundary case `m = 2 * k - t + 1` (`2 ≤ t < k`): taking complements reduces `F` to a
`(k - t + 1)`-uniform `1`-intersecting family on `Fin m`, bounded by `(m - 1).choose (k - t) =
(m - 1).choose k = (franklFamily m k t (k - t)).card` via classical Erdős–Ko–Rado.

- **Intuition**: for `A, B` of size `k` in `Fin m` with `m = 2k - t + 1`, `|A ∩ B| ≥ t` iff
  `|Aᶜ ∩ Bᶜ| ≥ 1`, and `2 * (k - t + 1) ≤ m` because `t ≥ 2`. The Frankl family
  `franklFamily m k t (k - t)` consists of all `k`-subsets of `[0, m - 1)`, of size
  `(m - 1).choose k = (m - 1).choose (k - t)`.
- **Necessity of hypotheses**: `2 ≤ t` guarantees `2 * (k - t + 1) ≤ m`, required by
  `erdos_ko_rado`.
-/
private lemma case_eq_two_mul_sub_add_one {m k t : ℕ} (ht : 2 ≤ t) (htk : t < k)
    (hm : m = 2 * k - t + 1) {F : Finset (Finset (Fin m))}
    (hU : IsUniform k F) (hI : IsTIntersecting t F) :
    F.card ≤ (franklFamily m k t (k - t)).card := by
  let q : ℕ := m - k
  let G : Finset (Finset (Fin m)) := dualFamily F
  have hUG : IsUniform q G := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [card_dualSet, hU A hA]
  have hIG : IsTIntersecting 1 G := by
    intro B₁ hB₁ B₂ hB₂
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
    have hEq : dualSet A₁ ∩ dualSet A₂ = Finset.univ \ (A₁ ∪ A₂).map Fin.revPerm.toEmbedding := by
      ext x
      simp only [dualSet, mem_inter, mem_sdiff, mem_univ, true_and, mem_map, mem_union,
        Equiv.coe_toEmbedding, Fin.revPerm_apply]
      constructor
      · rintro ⟨h1, h2⟩ ⟨y, hy1 | hy2, hyx⟩
        · exact h1 ⟨y, hy1, hyx⟩
        · exact h2 ⟨y, hy2, hyx⟩
      · intro h
        exact ⟨fun ⟨y, hy1, hyx⟩ ↦ h ⟨y, Or.inl hy1, hyx⟩,
          fun ⟨y, hy2, hyx⟩ ↦ h ⟨y, Or.inr hy2, hyx⟩⟩
    rw [hEq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_map]
    have hci := card_union_add_card_inter A₁ A₂
    rw [hU A₁ hA₁, hU A₂ hA₂] at hci
    have ht12 := hI A₁ hA₁ A₂ hA₂
    omega
  have hekr : G.card ≤ (m - 1).choose (q - 1) :=
    erdos_ko_rado m q (by omega) (by omega) G hUG hIG
  have hfrankl : franklFamily m k t (k - t) = (prefixFinset m (m - 1)).powersetCard k := by
    ext A
    simp only [franklFamily, mem_filter, mem_univ, true_and, mem_powersetCard]
    have htr : t + (k - t) = k := by omega
    have ht2r : t + 2 * (k - t) = m - 1 := by omega
    rw [htr, ht2r]
    constructor
    · rintro ⟨hAc, hge⟩
      have hfilt : A.filter (fun i : Fin m ↦ (i : ℕ) < m - 1) = A :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [hAc]; exact hge)
      refine ⟨fun x hx ↦ ?_, hAc⟩
      have hx' : x ∈ A.filter (fun i : Fin m ↦ (i : ℕ) < m - 1) := by rw [hfilt]; exact hx
      exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx').2⟩
    · rintro ⟨hAsub, hAc⟩
      have hfilt : A.filter (fun i : Fin m ↦ (i : ℕ) < m - 1) = A := by
        rw [filter_eq_self]
        intro x hx
        exact (mem_filter.mp (hAsub hx)).2
      exact ⟨hAc, by rw [hfilt, hAc]⟩
  have hcard_f : (franklFamily m k t (k - t)).card = (m - 1).choose k := by
    rw [hfrankl, card_powersetCard, card_prefix_of_le (by omega)]
  have hsym : (m - 1).choose (q - 1) = (m - 1).choose k :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [← card_dualFamily F, hcard_f, ← hsym]
  exact hekr

/--
The complete intersection theorem of Ahlswede and Khachatrian [AhKh97]: for $2\leq t\leq k\leq m$,
every family of $k$-subsets of $[m]$ with pairwise intersections of size at least $t$ is at most
as large as one of the families of all $k$-subsets of $[m]$ containing at least $t+r$ elements of
$\{1,\ldots,t+2r\}$, $r \geq 0$.
-/
theorem erdos_83.variants.ahlswede_khachatrian (m k t : ℕ) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkm : k ≤ m) (F : Finset (Finset (Fin m))) (hF : ∀ A ∈ F, A.card = k)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card) :
    ∃ r : ℕ, F.card ≤ ({A : Finset (Fin m) | A.card = k ∧
      t + r ≤ (A.filter fun i : Fin m => (i : ℕ) < t + 2 * r).card} : Finset _).card := by
  change ∃ r : ℕ, F.card ≤ (franklFamily m k t r).card
  by_cases h1 : m ≤ 2 * k - t
  · exact ⟨k - t, case_le_two_mul_sub htk h1 hF⟩
  · by_cases h2 : t = k
    · subst h2
      exact ⟨0, case_t_eq_k hkm hF hinter⟩
    · by_cases h3 : m = 2 * k - t + 1
      · exact ⟨k - t, case_eq_two_mul_sub_add_one ht (by omega) h3 hF hinter⟩
      · obtain ⟨G, hMG, hLG⟩ := exists_max_leftCompressed m k t
        obtain ⟨r, hsub⟩ := ak_structure_theorem ht (by omega) (by omega) hMG hLG
        exact ⟨r, (hMG.2.2 F hF hinter).trans (card_le_card hsub)⟩

end Erdos83
