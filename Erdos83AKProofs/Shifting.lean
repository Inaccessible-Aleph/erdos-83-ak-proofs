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

public import Mathlib

/-!
# Left-Compression (Shifting) and Classical Erdős–Ko–Rado

This module establishes the left-compression (shifting) machinery for `k`-uniform `t`-intersecting
families on `Fin m`, reusing Mathlib's `UV.compression` along singleton pairs `({i}, {j})`:

* `Erdos83AK.shift`: the single-coordinate left-shift operator `S_{ij}`.
* `Erdos83AK.isTIntersecting_shift`: shifting preserves `t`-intersection for all `t : ℕ`.
* `Erdos83AK.weight_shift_lt`: nontrivial left-shifting (`i < j`) strictly decreases the total
  coordinate-sum potential `weight`.
* `Erdos83AK.exists_leftCompressed_of_uniform_tIntersecting` and
  `Erdos83AK.exists_max_leftCompressed`: existence of left-compressed (and maximum-size
  left-compressed) `k`-uniform `t`-intersecting families.
* `Erdos83AK.erdos_ko_rado`: classical Erdős–Ko–Rado theorem (`t = 1`, `2 * q ≤ m`) via shifting
  induction, used to close the boundary case `m = 2 * k - t + 1` of Ahlswede–Khachatrian.
-/

@[expose] public section

namespace Erdos83AK

open Finset

/-- A set family `F` on `Fin m` is `k`-uniform if every member has cardinality `k`. -/
def IsUniform {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ F, A.card = k

/-- A set family `F` on `Fin m` is `t`-intersecting if every pair of members shares at least `t`
elements. -/
def IsTIntersecting {m : ℕ} (t : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

/-- A set family `F` on `Fin m` is left-compressed (shifted) if replacing a larger element `j ∈ A`
by a smaller element `i ∉ A` keeps `A` inside `F`. -/
def IsLeftCompressed {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  ∀ ⦃i j : Fin m⦄, i < j → ∀ A ∈ F, i ∉ A → j ∈ A → insert i (A.erase j) ∈ F

/-- A set family `F` on `Fin m` is a maximum `k`-uniform `t`-intersecting family if it is
`k`-uniform, `t`-intersecting, and has cardinality at least that of every other such family. -/
def IsMaxTIntersecting {m : ℕ} (k t : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  IsUniform k F ∧ IsTIntersecting t F ∧
    ∀ G : Finset (Finset (Fin m)), IsUniform k G → IsTIntersecting t G → G.card ≤ F.card

/-- The single-coordinate shift operator `S_{ij}`, defined via Mathlib's `UV.compression`. -/
def shift {m : ℕ} (i j : Fin m) (F : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  UV.compression {i} {j} F

/-- Total coordinate-sum potential `Φ(F) = ∑ A ∈ F, ∑ x ∈ A, x`. -/
def weight {m : ℕ} (F : Finset (Finset (Fin m))) : ℕ :=
  ∑ A ∈ F, ∑ x ∈ A, (x : ℕ)

/--
When `i ≠ j`, `i ∉ A`, and `j ∈ A`, `UV.compress {i} {j} A` equals `insert i (A.erase j)`.

- **Intuition**: singleton UV-compression removes `{j}` and inserts `{i}` exactly when `i ∉ A`
  and `j ∈ A`.
- **Necessity of hypotheses**: if `i = j` or `i ∈ A` or `j ∉ A`, `UV.compress {i} {j} A = A`,
  whereas `insert i (A.erase j)` modifies `A` whenever `i ∉ A` and `j ∉ A` (or `i ∈ A` and
  `j ∈ A`).
-/
lemma compress_singleton_eq {m : ℕ} {i j : Fin m} {A : Finset (Fin m)}
    (hij : i ≠ j) (hi : i ∉ A) (hj : j ∈ A) :
    UV.compress {i} {j} A = insert i (A.erase j) := by
  rw [UV.compress_of_disjoint_of_le (by simp [hi]) (by simp [hj])]
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
  constructor
  · rintro ⟨hxA | rfl, hxj⟩
    · exact Or.inr ⟨hxj, hxA⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hxj, hxA⟩)
    · exact ⟨Or.inr rfl, hij⟩
    · exact ⟨Or.inl hxA, hxj⟩

/--
When `i ∈ A` or `j ∉ A`, `UV.compress {i} {j} A` leaves `A` unchanged.

- **Intuition**: the compression condition `Disjoint {i} A ∧ {j} ⊆ A` fails, so `UV.compress`
  falls into its `else` branch.
- **Necessity of hypotheses**: when `i ∉ A` and `j ∈ A` with `i ≠ j`, `UV.compress {i} {j} A`
  replaces `j` with `i` and differs from `A`.
-/
lemma compress_singleton_eq_self {m : ℕ} {i j : Fin m} {A : Finset (Fin m)}
    (h : i ∈ A ∨ j ∉ A) : UV.compress {i} {j} A = A := by
  unfold UV.compress
  split_ifs with hcond
  · rcases h with hi | hj
    · exact absurd hi (Finset.disjoint_left.mp hcond.1 (mem_singleton_self i))
    · exact absurd (hcond.2 (mem_singleton_self j)) hj
  · rfl

/--
Single-coordinate shifting preserves the cardinality of `F`.

- **Intuition**: immediate specialization of `UV.card_compression`.
- **Necessity of hypotheses**: none; holds unconditionally for all `i, j, F`.
-/
lemma card_shift {m : ℕ} (i j : Fin m) (F : Finset (Finset (Fin m))) :
    (shift i j F).card = F.card := by
  unfold shift
  exact UV.card_compression _ _ _

/--
Single-coordinate shifting preserves `k`-uniformity.

- **Intuition**: both `{i}` and `{j}` have cardinality `1`, so `Set.Sized.uvCompression` applies.
- **Necessity of hypotheses**: without `IsUniform k F`, the output is not `k`-uniform (for
  example `F = {{0}}` with `k = 2`).
-/
lemma isUniform_shift {m k : ℕ} (i j : Fin m) {F : Finset (Finset (Fin m))}
    (hF : IsUniform k F) : IsUniform k (shift i j F) := by
  have hsz : (F : Set (Finset (Fin m))).Sized k := fun A hA ↦ hF A (mem_coe.mp hA)
  have hsz' := hsz.uvCompression (u := {i}) (v := {j}) (by simp)
  exact fun A hA ↦ hsz' (mem_coe.mpr hA)

private lemma mem_moved_iff {m : ℕ} {i j : Fin m} (hij : i ≠ j) {F : Finset (Finset (Fin m))}
    {A' : Finset (Fin m)} (hA' : A' ∉ F) {A : Finset (Fin m)} (hA : A ∈ F)
    (heq : UV.compress {i} {j} A = A') :
    i ∉ A ∧ j ∈ A ∧ A' = insert i (A.erase j) := by
  have hne : UV.compress {i} {j} A ≠ A := fun h ↦ hA' (by rw [← heq, h]; exact hA)
  have hi : i ∉ A := fun hi ↦ hne (compress_singleton_eq_self (Or.inl hi))
  have hj : j ∈ A := by
    by_contra hj
    exact hne (compress_singleton_eq_self (Or.inr hj))
  exact ⟨hi, hj, heq.symm.trans (compress_singleton_eq hij hi hj)⟩

private lemma card_insert_erase_eq {m : ℕ} {i j : Fin m} {S : Finset (Fin m)}
    (hi : i ∉ S) (hj : j ∈ S) : (insert i (S.erase j)).card = S.card := by
  rw [card_insert_of_notMem (fun h ↦ hi (mem_of_mem_erase h)), card_erase_add_one hj]

private lemma isTIntersecting_shift_mixed {m t : ℕ} {i j : Fin m} (hij : i ≠ j)
    {F : Finset (Finset (Fin m))} (hF : IsTIntersecting t F)
    {A' B' : Finset (Fin m)} (hA'n : A' ∉ F)
    (hAex : ∃ A ∈ F, UV.compress {i} {j} A = A')
    (hB' : B' ∈ F ∧ UV.compress {i} {j} B' ∈ F) :
    t ≤ (A' ∩ B').card := by
  obtain ⟨A, hA, rfl⟩ := hAex
  obtain ⟨hiA, hjA, hAeq⟩ := mem_moved_iff hij hA'n hA rfl
  rw [hAeq]
  by_cases hjB : j ∈ B'
  · by_cases hiB : i ∈ B'
    · have hEq : insert i (A.erase j) ∩ B' = insert i ((A ∩ B').erase j) := by
        ext x
        simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxj, hxA⟩, hxB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxj, hxA, hxB⟩
        · rintro (rfl | ⟨hxj, hxA, hxB⟩)
          · exact ⟨Or.inl rfl, hiB⟩
          · exact ⟨Or.inr ⟨hxj, hxA⟩, hxB⟩
      rw [hEq, card_insert_erase_eq (fun h ↦ hiA (mem_inter.mp h).1) (mem_inter.mpr ⟨hjA, hjB⟩)]
      exact hF A hA B' hB'.1
    · have hB'' : insert i (B'.erase j) ∈ F := by
        rw [← compress_singleton_eq hij hiB hjB]
        exact hB'.2
      have hsub : A ∩ insert i (B'.erase j) ⊆ insert i (A.erase j) ∩ B' := by
        intro x hx
        rw [mem_inter, mem_insert, mem_erase] at hx
        rcases hx with ⟨hxA, rfl | ⟨hxj, hxB⟩⟩
        · exact absurd hxA hiA
        · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxA⟩), hxB⟩
      exact (hF A hA _ hB'').trans (card_le_card hsub)
  · have hsub : A ∩ B' ⊆ insert i (A.erase j) ∩ B' := by
      intro x hx
      rw [mem_inter] at hx
      have hxj : x ≠ j := fun h ↦ hjB (h ▸ hx.2)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxj, hx.1⟩), hx.2⟩
    exact (hF A hA B' hB'.1).trans (card_le_card hsub)

/--
Single-coordinate shifting preserves the `t`-intersecting property for every `t : ℕ`.

- **Intuition**: given `A', B' ∈ shift i j F`, check the four membership cases (both in `F`,
  both newly shifted from `A, B ∈ F`, or one shifted and one unshifted). In the mixed case with
  `j ∈ B'` and `i ∉ B'`, the unshifted member `B'` must already have `s_{ij}(B') ∈ F`, so
  `A ∩ s_{ij}(B') ⊆ A' ∩ B'` supplies the required `t` common elements.
- **Necessity of hypotheses**:
  - Without `IsTIntersecting t F`, `shift i j F` need not be `t`-intersecting (e.g. `F = {{0},
    {1}}` with `t = 1` stays disjoint when shifted along `(0, 2)`).
-/
lemma isTIntersecting_shift {m t : ℕ} (i j : Fin m) {F : Finset (Finset (Fin m))}
    (hF : IsTIntersecting t F) : IsTIntersecting t (shift i j F) := by
  by_cases hij : i = j
  · subst hij
    simpa [shift, UV.compression_self] using hF
  · intro A' hA' B' hB'
    rw [shift, UV.mem_compression] at hA' hB'
    rcases hA' with hA1 | ⟨hA'n, hAex⟩
    · rcases hB' with hB1 | ⟨hB'n, hBex⟩
      · exact hF A' hA1.1 B' hB1.1
      · rw [inter_comm]
        exact isTIntersecting_shift_mixed hij hF hB'n hBex hA1
    · rcases hB' with hB1 | ⟨hB'n, hBex⟩
      · exact isTIntersecting_shift_mixed hij hF hA'n hAex hB1
      · obtain ⟨A, hA, rfl⟩ := hAex
        obtain ⟨B, hB, rfl⟩ := hBex
        obtain ⟨hiA, hjA, hAeq⟩ := mem_moved_iff hij hA'n hA rfl
        obtain ⟨hiB, hjB, hBeq⟩ := mem_moved_iff hij hB'n hB rfl
        rw [hAeq, hBeq]
        have hEq : insert i (A.erase j) ∩ insert i (B.erase j) =
            insert i ((A ∩ B).erase j) := by
          ext x
          simp only [mem_inter, mem_insert, mem_erase]
          tauto
        rw [hEq, card_insert_erase_eq (fun h ↦ hiA (mem_inter.mp h).1)
          (mem_inter.mpr ⟨hjA, hjB⟩)]
        exact hF A hA B hB

/--
For `i ≠ j`, `F` is fixed by `shift i j` if and only if every `A ∈ F` with `i ∉ A` and `j ∈ A`
already has `insert i (A.erase j) ∈ F`.

- **Intuition**: `shift i j F` replaces `A` by `insert i (A.erase j)` iff the latter is absent
  from `F`, so `shift i j F = F` iff no set moves.
- **Necessity of hypotheses**: when `i = j`, `shift i i F = F` always holds, whereas the RHS is
  vacuously true only because `i ∉ A` and `i ∈ A` cannot both hold.
-/
lemma shift_eq_self_iff {m : ℕ} {i j : Fin m} (hij : i ≠ j) (F : Finset (Finset (Fin m))) :
    shift i j F = F ↔ ∀ A ∈ F, i ∉ A → j ∈ A → insert i (A.erase j) ∈ F := by
  constructor
  · intro hfix A hA hi hj
    have hmem : UV.compress {i} {j} A ∈ shift i j F := UV.compress_mem_compression hA
    rw [hfix, compress_singleton_eq hij hi hj] at hmem
    exact hmem
  · intro hcl
    have hcomp : ∀ A ∈ F, UV.compress {i} {j} A ∈ F := by
      intro A hA
      by_cases hi : i ∈ A
      · rwa [compress_singleton_eq_self (Or.inl hi)]
      · by_cases hj : j ∈ A
        · rw [compress_singleton_eq hij hi hj]
          exact hcl A hA hi hj
        · rwa [compress_singleton_eq_self (Or.inr hj)]
    ext A
    rw [shift, UV.mem_compression]
    constructor
    · rintro (⟨hA, _⟩ | ⟨hAn, B, hB, rfl⟩)
      · exact hA
      · exact absurd (hcomp B hB) hAn
    · intro hA
      exact Or.inl ⟨hA, hcomp A hA⟩

/--
If `i < j` and `shift i j F ≠ F`, then `shift i j` strictly decreases the coordinate-sum
potential `weight`.

- **Intuition**: every moved set `A` has `j` replaced by `i < j`, decreasing its coordinate sum
  by `j - i > 0`, while unmoved sets keep their coordinate sums. Since `shift i j F ≠ F`, at least
  one set moves.
- **Necessity of hypotheses**:
  - Without `i < j`, shifting with `j < i` increases `weight`.
  - Without `shift i j F ≠ F`, `weight (shift i j F) = weight F` (no strict drop).
-/
lemma weight_shift_lt {m : ℕ} {i j : Fin m} (hij : i < j) {F : Finset (Finset (Fin m))}
    (hne : shift i j F ≠ F) : weight (shift i j F) < weight F := by
  let s : Finset (Fin m) → Finset (Fin m) := UV.compress {i} {j}
  let F₁ : Finset (Finset (Fin m)) := F.filter fun A ↦ s A ∈ F
  let F₂ : Finset (Finset (Fin m)) := F.filter fun A ↦ s A ∉ F
  have hdisj : Disjoint F₁ F₂ := disjoint_filter_filter_not F F (fun A ↦ s A ∈ F)
  have hunion : F₁ ∪ F₂ = F := filter_union_filter_not_eq (fun A ↦ s A ∈ F) F
  have hshift_eq : shift i j F = F₁ ∪ F₂.image s := by
    rw [shift, UV.compression, filter_image]
  have hdisj' : Disjoint F₁ (F₂.image s) := by
    rw [disjoint_left]
    intro A hA hA2
    rw [mem_image] at hA2
    obtain ⟨B, hB, rfl⟩ := hA2
    exact (mem_filter.mp hB).2 (mem_filter.mp hA).1
  have hinj : Set.InjOn s ↑F₂ := UV.compress_injOn
  have hF₂ne : F₂.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hF₁ : F₁ = F := by rw [← hunion, h, union_empty]
    apply hne
    rw [hshift_eq, h, image_empty, union_empty, hF₁]
  have hlt : ∀ A ∈ F₂, ∑ x ∈ s A, (x : ℕ) < ∑ x ∈ A, (x : ℕ) := by
    intro A hA
    have hA' := mem_filter.mp hA
    obtain ⟨hiA, hjA, hseq⟩ := mem_moved_iff (ne_of_lt hij) hA'.2 hA'.1 rfl
    rw [hseq, sum_insert (fun h ↦ hiA (mem_of_mem_erase h))]
    have hsum : ∑ x ∈ A.erase j, (x : ℕ) + (j : ℕ) = ∑ x ∈ A, (x : ℕ) :=
      sum_erase_add A (fun x : Fin m ↦ (x : ℕ)) hjA
    have hij' : (i : ℕ) < (j : ℕ) := hij
    omega
  have hsum_lt : ∑ A ∈ F₂, ∑ x ∈ s A, (x : ℕ) < ∑ A ∈ F₂, ∑ x ∈ A, (x : ℕ) :=
    sum_lt_sum_of_nonempty hF₂ne hlt
  unfold weight
  rw [hshift_eq, sum_union hdisj', sum_image (fun A hA B hB hAB ↦ hinj hA hB hAB)]
  conv_rhs => rw [← hunion, sum_union hdisj]
  omega

/--
Every `k`-uniform `t`-intersecting family `F` can be replaced by a left-compressed `k`-uniform
`t`-intersecting family of the exact same cardinality.

- **Intuition**: among the finite nonempty set of `k`-uniform `t`-intersecting families of
  cardinality `F.card`, choose `G` minimizing `weight G`. Any nontrivial left-shift `shift i j G`
  (`i < j`) preserves uniformity, `t`-intersection, and cardinality while strictly lowering
  `weight`, so `G` must be fixed by all left-shifts.
- **Necessity of hypotheses**: without `IsUniform k F` or `IsTIntersecting t F`, the conclusion's
  corresponding properties fail (note `F` itself witnesses nonemptiness of the candidate pool).
-/
lemma exists_leftCompressed_of_uniform_tIntersecting {m k t : ℕ} {F : Finset (Finset (Fin m))}
    (hU : IsUniform k F) (hI : IsTIntersecting t F) :
    ∃ G : Finset (Finset (Fin m)),
      IsUniform k G ∧ IsTIntersecting t G ∧ IsLeftCompressed G ∧ G.card = F.card := by
  classical
  let S : Finset (Finset (Finset (Fin m))) :=
    Finset.univ.filter fun G ↦ IsUniform k G ∧ IsTIntersecting t G ∧ G.card = F.card
  have hFS : F ∈ S := mem_filter.mpr ⟨mem_univ F, hU, hI, rfl⟩
  obtain ⟨G, hGS, hGmin⟩ := exists_min_image S weight ⟨F, hFS⟩
  obtain ⟨_, hGU, hGI, hGcard⟩ := mem_filter.mp hGS
  refine ⟨G, hGU, hGI, ?_, hGcard⟩
  intro i j hij
  have hfix : shift i j G = G := by
    by_contra hne
    have hmem : shift i j G ∈ S := mem_filter.mpr
      ⟨mem_univ _, isUniform_shift i j hGU, isTIntersecting_shift i j hGI,
        (card_shift i j G).trans hGcard⟩
    exact absurd (weight_shift_lt hij hne) (not_lt.mpr (hGmin _ hmem))
  exact (shift_eq_self_iff (ne_of_lt hij) G).mp hfix

/--
For any `m, k, t : ℕ`, there exists a maximum-size `k`-uniform `t`-intersecting family on `Fin m`
which is also left-compressed.

- **Intuition**: the set of all `k`-uniform `t`-intersecting families on `Fin m` is finite and
  nonempty (it contains `∅`), so it has a member `F₀` of maximum cardinality; applying
  `exists_leftCompressed_of_uniform_tIntersecting` to `F₀` yields a left-compressed maximum family.
- **Necessity of hypotheses**: none; `∅` is always `k`-uniform and `t`-intersecting.
-/
lemma exists_max_leftCompressed (m k t : ℕ) :
    ∃ G : Finset (Finset (Fin m)), IsMaxTIntersecting k t G ∧ IsLeftCompressed G := by
  classical
  let T : Finset (Finset (Finset (Fin m))) :=
    Finset.univ.filter fun G ↦ IsUniform k G ∧ IsTIntersecting t G
  have h0T : (∅ : Finset (Finset (Fin m))) ∈ T :=
    mem_filter.mpr ⟨mem_univ _, fun _ h ↦ absurd h (notMem_empty _),
      fun _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨F₀, hF₀T, hF₀max⟩ := exists_max_image T Finset.card ⟨∅, h0T⟩
  obtain ⟨_, hU₀, hI₀⟩ := mem_filter.mp hF₀T
  obtain ⟨G, hUG, hIG, hLG, hcard⟩ := exists_leftCompressed_of_uniform_tIntersecting hU₀ hI₀
  refine ⟨G, ⟨hUG, hIG, ?_⟩, hLG⟩
  intro H hUH hIH
  rw [hcard]
  exact hF₀max H (mem_filter.mpr ⟨mem_univ _, hUH, hIH⟩)

private def projLast {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ A

private lemma mem_projLast {m : ℕ} {A : Finset (Fin (m + 1))} {x : Fin m} :
    x ∈ projLast A ↔ x.castSucc ∈ A := by
  simp [projLast]

private lemma projLast_inter {m : ℕ} (A B : Finset (Fin (m + 1))) :
    projLast (A ∩ B) = projLast A ∩ projLast B := by
  ext x
  simp [mem_projLast]

private lemma map_castSucc_projLast_of_notMem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ A) : (projLast A).map Fin.castSuccEmb = A := by
  ext y
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_projLast.mp hx
  · intro hy
    have hne : y ≠ Fin.last m := fun h ↦ hlast (h ▸ hy)
    refine ⟨y.castPred hne, ?_, Fin.castSucc_castPred y hne⟩
    exact mem_projLast.mpr (by simpa [Fin.castSucc_castPred] using hy)

private lemma map_castSucc_projLast_of_mem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ A) : insert (Fin.last m) ((projLast A).map Fin.castSuccEmb) = A := by
  ext y
  rw [mem_insert, mem_map]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact hlast
    · exact mem_projLast.mp hx
  · intro hy
    by_cases hne : y = Fin.last m
    · exact Or.inl hne
    · refine Or.inr ⟨y.castPred hne, ?_, Fin.castSucc_castPred y hne⟩
      exact mem_projLast.mpr (by simpa [Fin.castSucc_castPred] using hy)

private lemma card_projLast_of_notMem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ A) : (projLast A).card = A.card := by
  rw [← card_map Fin.castSuccEmb, map_castSucc_projLast_of_notMem hlast]

private lemma card_projLast_of_mem {m : ℕ} {A : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ A) : (projLast A).card + 1 = A.card := by
  have hnot : Fin.last m ∉ (projLast A).map Fin.castSuccEmb := by
    rw [mem_map]
    rintro ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  rw [← card_map Fin.castSuccEmb, ← card_insert_of_notMem hnot,
    map_castSucc_projLast_of_mem hlast]

/--
Classical Erdős–Ko–Rado theorem: if `1 ≤ q` and `2 * q ≤ m`, every `q`-uniform `1`-intersecting
family `F` on `Fin m` satisfies `F.card ≤ (m - 1).choose (q - 1)`.

- **Intuition**: strong induction on `m`.
  - If `q = 1`, all singletons in `F` must coincide, so `|F| ≤ 1 = (m - 1).choose 0`.
  - If `2 * q = m`, `F` contains at most one of each complementary pair `{A, Aᶜ}`, giving
    `2 * |F| ≤ (2 * q).choose q = 2 * (2 * q - 1).choose (q - 1)`.
  - If `2 * q < m` and `q ≥ 2`, left-compress `F` and split at the last vertex `s = m - 1`:
    sets missing `s` form a `q`-uniform `1`-intersecting family on `Fin (m - 1)` (bound
    `(m - 2).choose (q - 1)`), while sets containing `s` with `s` removed form a `(q - 1)`-uniform
    `1`-intersecting family on `Fin (m - 1)` by left-compression (bound `(m - 2).choose (q - 2)`).
    Pascal's identity sums the two bounds to `(m - 1).choose (q - 1)`.
- **Necessity of hypotheses**:
  - Without `1 ≤ q`, `F = {∅}` is `0`-uniform and vacuously `1`-intersecting fails; with `t = 0`
    the bound fails.
  - Without `2 * q ≤ m`, for `m = 3, q = 2`, the full family of all `3` pairs is `1`-intersecting
    yet `3 > (3 - 1).choose (2 - 1) = 2`.
-/
theorem erdos_ko_rado (m q : ℕ) (hq : 1 ≤ q) (hm : 2 * q ≤ m)
    (F : Finset (Finset (Fin m))) (hU : IsUniform q F) (hI : IsTIntersecting 1 F) :
    F.card ≤ (m - 1).choose (q - 1) := by
  induction m using Nat.strong_induction_on generalizing q with
  | ind m ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Nat.sub_self, Nat.choose_zero_right]
      by_cases hne : F.Nonempty
      · obtain ⟨A, hA⟩ := hne
        have hsub : F ⊆ {A} := by
          intro B hB
          rw [mem_singleton]
          have hA1 : A.card = 1 := hU A hA
          have hB1 : B.card = 1 := hU B hB
          obtain ⟨a, rfl⟩ := card_eq_one.mp hA1
          obtain ⟨b, rfl⟩ := card_eq_one.mp hB1
          have h1 : 1 ≤ ({a} ∩ {b} : Finset (Fin m)).card := hI {a} hA {b} hB
          obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ({a} ∩ {b} : Finset (Fin m)).card)
          rw [mem_inter, mem_singleton, mem_singleton] at hx
          rw [← hx.2, hx.1]
        exact (card_le_card hsub).trans (by simp)
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
        exact Nat.zero_le 1
    · by_cases heq : 2 * q = m
      · subst heq
        let complF : Finset (Finset (Fin (2 * q))) := F.image fun A ↦ Finset.univ \ A
        have hcompl_card : complF.card = F.card := by
          refine card_image_of_injOn fun A _ B _ hAB ↦ ?_
          ext x
          have hx := Finset.ext_iff.mp hAB x
          simp only [mem_sdiff, mem_univ, true_and] at hx
          tauto
        have hdisj : Disjoint F complF := by
          rw [disjoint_left]
          intro A hA hAc
          rw [mem_image] at hAc
          obtain ⟨B, hB, hBA⟩ := hAc
          have h1 := hI A hA B hB
          have hempty : A ∩ B = ∅ := by
            ext x
            rw [← hBA, mem_inter, mem_sdiff]
            simp
          rw [hempty, card_empty] at h1
          omega
        have hsub : F ∪ complF ⊆ Finset.univ.powersetCard q := by
          intro A hA
          rw [mem_powersetCard]
          refine ⟨subset_univ A, ?_⟩
          rw [mem_union] at hA
          rcases hA with hAF | hAc
          · exact hU A hAF
          · rw [mem_image] at hAc
            obtain ⟨B, hB, rfl⟩ := hAc
            rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hU B hB]
            omega
        have hle : 2 * F.card ≤ (2 * q).choose q := by
          have h1 := card_le_card hsub
          rw [card_union_of_disjoint hdisj, hcompl_card, card_powersetCard, card_univ,
            Fintype.card_fin] at h1
          omega
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
        have hch : (2 * (r + 1)).choose (r + 1) = 2 * (2 * r + 1).choose r := by
          have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
          rw [h1, Nat.choose_succ_succ', Nat.choose_symm_half r]
          omega
        have hsub1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        have hsub2 : r + 1 - 1 = r := by omega
        rw [hsub1, hsub2]
        omega
      · have hq2 : 2 ≤ q := by omega
        have hlt : 2 * q < m := by omega
        obtain ⟨G, hUG, hIG, hLG, hGcard⟩ :=
          exists_leftCompressed_of_uniform_tIntersecting hU hI
        rw [← hGcard]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        let last : Fin (m' + 1) := Fin.last m'
        let G₀ : Finset (Finset (Fin (m' + 1))) := G.filter fun A ↦ last ∉ A
        let G₁ : Finset (Finset (Fin (m' + 1))) := G.filter fun A ↦ last ∈ A
        have hsplit : G₀.card + G₁.card = G.card := by
          have := card_filter_add_card_filter_not (s := G) (fun A ↦ last ∈ A)
          dsimp [G₀, G₁]
          omega
        let H₀ : Finset (Finset (Fin m')) := G₀.image projLast
        let H₁ : Finset (Finset (Fin m')) := G₁.image projLast
        have hH₀_card : H₀.card = G₀.card := by
          refine card_image_of_injOn fun A hA B hB hAB ↦ ?_
          rw [← map_castSucc_projLast_of_notMem (mem_filter.mp hA).2,
            ← map_castSucc_projLast_of_notMem (mem_filter.mp hB).2, hAB]
        have hH₁_card : H₁.card = G₁.card := by
          refine card_image_of_injOn fun A hA B hB hAB ↦ ?_
          rw [← map_castSucc_projLast_of_mem (mem_filter.mp hA).2,
            ← map_castSucc_projLast_of_mem (mem_filter.mp hB).2, hAB]
        have hH₀U : IsUniform q H₀ := by
          intro A' hA'
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
          rw [card_projLast_of_notMem (mem_filter.mp hA).2, hUG A (mem_filter.mp hA).1]
        have hH₀I : IsTIntersecting 1 H₀ := by
          intro A' hA' B' hB'
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
          rw [← projLast_inter, card_projLast_of_notMem
            (fun h ↦ (mem_filter.mp hA).2 (mem_inter.mp h).1)]
          exact hIG A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
        have hH₁U : IsUniform (q - 1) H₁ := by
          intro A' hA'
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
          have hc := card_projLast_of_mem (mem_filter.mp hA).2
          have hAcard := hUG A (mem_filter.mp hA).1
          omega
        have hH₁I : IsTIntersecting 1 H₁ := by
          intro A' hA' B' hB'
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
          have hAG : A ∈ G := (mem_filter.mp hA).1
          have hAlast : last ∈ A := (mem_filter.mp hA).2
          have hBG : B ∈ G := (mem_filter.mp hB).1
          have hBlast : last ∈ B := (mem_filter.mp hB).2
          by_contra hzero
          have hempty : projLast (A ∩ B) = ∅ := by
            rw [projLast_inter]
            exact card_eq_zero.mp (by omega)
          have hABeq : A ∩ B = {last} := by
            rw [← map_castSucc_projLast_of_mem (mem_inter.mpr ⟨hAlast, hBlast⟩), hempty]
            simp [last]
          have hunion_lt : (A ∪ B).card < m' + 1 := by
            have := card_union_add_card_inter A B
            rw [hUG A hAG, hUG B hBG, hABeq, card_singleton] at this
            omega
          have hmiss : (Finset.univ \ (A ∪ B)).Nonempty := by
            rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            omega
          obtain ⟨y, hy⟩ := hmiss
          rw [mem_sdiff, mem_union, not_or] at hy
          have hyA : y ∉ A := hy.2.1
          have hyB : y ∉ B := hy.2.2
          have hylt : y < last := lt_of_le_of_ne (Fin.le_last y) (fun h ↦ hyA (h ▸ hAlast))
          have hA'G : insert y (A.erase last) ∈ G := hLG hylt A hAG hyA hAlast
          have hdisj : insert y (A.erase last) ∩ B = ∅ := by
            ext z
            simp only [mem_inter, mem_insert, mem_erase, notMem_empty, iff_false]
            rintro ⟨rfl | ⟨hzlast, hzA⟩, hzB⟩
            · exact hyB hzB
            · have hzAB : z ∈ A ∩ B := mem_inter.mpr ⟨hzA, hzB⟩
              rw [hABeq, mem_singleton] at hzAB
              exact hzlast hzAB
          have h1 := hIG _ hA'G B hBG
          rw [hdisj, card_empty] at h1
          omega
        have hbound0 : H₀.card ≤ (m' - 1).choose (q - 1) :=
          ih m' (by omega) q hq (by omega) H₀ hH₀U hH₀I
        have hbound1 : H₁.card ≤ (m' - 1).choose (q - 2) :=
          ih m' (by omega) (q - 1) (by omega) (by omega) H₁ hH₁U hH₁I
        have hpasc : (m' - 1).choose (q - 2) + (m' - 1).choose (q - 1) = m'.choose (q - 1) := by
          have hm1 : m' = (m' - 1) + 1 := by omega
          have hq1' : q - 1 = (q - 2) + 1 := by omega
          conv_rhs => rw [hm1, hq1', Nat.choose_succ_succ', ← hq1']
        have hsubm : m' + 1 - 1 = m' := by omega
        rw [hsubm]
        omega

end Erdos83AK
