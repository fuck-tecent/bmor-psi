import Mathlib
import Conjectures.Cuts.Refute68637d58311f602b705edafd.SearchDefs
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Core
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Gmin
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part1a
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part1b
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part2a
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part2b
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part3a
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part3b
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part4a
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part4b
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part5
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part67
import Conjectures.Cuts.Refute68637d58311f602b705edafd.Part89
import Conjectures.Cuts.Refute68637d58311f602b705edafd.FixA
import Conjectures.Cuts.Refute68637d58311f602b705edafd.FixB

/-!
# Refutation of the Disjoint Golomb Rulers Conjecture (`L-arxiv-problems-golomb-host`)

Disproves the Disjoint Golomb Rulers conjecture of Xiu, Fan, and Liang at `(i = 2, j = 9)`
(Hughes 2026 counterexample):
1. `{1..46}` admits two disjoint 9-mark Golomb rulers (`{2,3,7,14,27,29,37,43,46}` and
   `{1,4,10,18,20,33,40,44,45}`), so the least initial interval length satisfies `N ≤ 46`.
2. The 46-element positive integer set `A₀ = {1..47} \ {2}` admits no two disjoint 9-mark
   Golomb rulers (hence no `N`-element subset of `A₀` does either).
-/

namespace GolombRefute

/-! ## Step 1: Bootstrap Optimal Golomb Span Bounds `G(k)` for `k ≤ 8` -/

private lemma gminBound_le3 : ∀ j, j ≤ 3 → GminBound j := by
  intro j hj
  interval_cases j
  · exact gminBound_0
  · exact gminBound_1
  · exact gminBound_2
  · exact gminBound_3

private lemma gminBound_4 : GminBound 4 :=
  gminBound_of_checkRangeY1 (K := 4) le_rfl (by decide) gminBound_le3 fun y1 h1 h2 =>
    checkRangeY1_mem cert_gmin4 h1 h2

private lemma gminBound_le4 : ∀ j, j ≤ 4 → GminBound j := by
  intro j hj
  by_cases h : j = 4
  · subst h; exact gminBound_4
  · exact gminBound_le3 j (by omega)

private lemma gminBound_5 : GminBound 5 :=
  gminBound_of_checkRangeY1 (K := 5) (by decide) (by decide) gminBound_le4 fun y1 h1 h2 =>
    checkRangeY1_mem cert_gmin5 h1 h2

private lemma gminBound_le5 : ∀ j, j ≤ 5 → GminBound j := by
  intro j hj
  by_cases h : j = 5
  · subst h; exact gminBound_5
  · exact gminBound_le4 j (by omega)

private lemma gminBound_6 : GminBound 6 :=
  gminBound_of_checkRangeY1 (K := 6) (by decide) (by decide) gminBound_le5 fun y1 h1 h2 =>
    checkRangeY1_mem cert_gmin6 h1 h2

private lemma gminBound_le6 : ∀ j, j ≤ 6 → GminBound j := by
  intro j hj
  by_cases h : j = 6
  · subst h; exact gminBound_6
  · exact gminBound_le5 j (by omega)

private lemma gminBound_7 : GminBound 7 :=
  gminBound_of_checkRangeY1 (K := 7) (by decide) (by decide) gminBound_le6 fun y1 h1 h2 =>
    checkRangeY1_mem cert_gmin7 h1 h2

private lemma gminBound_le7 : ∀ j, j ≤ 7 → GminBound j := by
  intro j hj
  by_cases h : j = 7
  · subst h; exact gminBound_7
  · exact gminBound_le6 j (by omega)

private lemma gminBound_8 : GminBound 8 :=
  gminBound_of_checkRangeY1 (K := 8) (by decide) (by decide) gminBound_le7 fun y1 h1 h2 => by
    have hhi : (gmin 8 - 1 - gmin 6 - 1) / 2 = 7 := by decide
    rw [hhi] at h2
    by_cases hy : y1 ≤ 2
    · exact checkRangeY1_mem cert_gmin8a h1 hy
    · exact checkRangeY1_mem cert_gmin8b (by omega) h2

private lemma gminBound_le8 : ∀ j, j ≤ 8 → GminBound j := by
  intro j hj
  by_cases h : j = 8
  · subst h; exact gminBound_8
  · exact gminBound_le7 j (by omega)

/-! ## Step 2: Unique Classification of All 9-Mark Rulers of Span `≤ 44` -/

private lemma absurd_zero_skip {y1 lo2 hi2 : ℕ} {t : List ℕ}
    (hcheck : checkSlice 9 44 y1 0 0 lo2 hi2 = true)
    (hl : ValidRuler (0 :: y1 :: t)) (hlen : (0 :: y1 :: t).length = 9)
    (hle : ∀ z ∈ (0 :: y1 :: t), z ≤ 44)
    (hhead : ∀ hne : t ≠ [], lo2 ≤ t.head hne ∧ t.head hne ≤ hi2)
    (hgap : LastGapGt y1 (0 :: y1 :: t)) : False := by
  rcases checkSlice_sound (by decide) (by decide) gminBound_le8 hcheck hl hlen hle hhead hgap with
    ⟨ms_init, hms_eq, hRev0⟩
  have h0_in : 0 ∈ ms_init := by
    cases ms_init with
    | nil =>
      rw [List.nil_append] at hms_eq
      have := congrArg List.length hms_eq
      simp at this
    | cons a r =>
      have := List.cons.inj hms_eq
      rw [← this.1]
      exact List.mem_cons_self ..
  have h46 := (hRev0.2 46).mpr ⟨le_rfl, by simpa using h0_in⟩
  simp at h46

private lemma unique_normalized_nine_le44 {y1 : ℕ} {t : List ℕ}
    (hl : ValidRuler (0 :: y1 :: t)) (hlen : (0 :: y1 :: t).length = 9)
    (hle : ∀ z ∈ (0 :: y1 :: t), z ≤ 44) (hgap : LastGapGt y1 (0 :: y1 :: t)) :
    (0 :: y1 :: t) = [0, 1, 5, 12, 25, 27, 35, 41, 44] := by
  have ⟨⟨hy1_lo, hy1_hi⟩, hy2_bds⟩ :=
    normalized_y1_y2_bounds (K := 9) (maxL := 44) (by decide) gminBound_7 gminBound_6
      hl hlen hle hgap
  have hhi1 : (44 - gmin 7 - 1) / 2 = 9 := by decide
  rw [hhi1] at hy1_hi
  have ht_ne : t ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have ⟨hy2_lo, hy2_hi⟩ := hy2_bds ht_ne
  interval_cases y1
  · -- y1 = 1, y2 ∈ [2, 19]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (1 + 1) - gmin 6) = 19 := by decide
    rw [hhi2] at hy2_hi
    by_cases h1 : t.head ht_ne ≤ 5
    · rcases checkSlice_sound (by decide) (by decide) gminBound_le8 cert_s1_1_2_5 hl hlen hle
          (fun _ => ⟨hy2_lo, h1⟩) hgap with ⟨ms_init, hms_eq, hRev⟩
      have hp_init : ms_init.Pairwise (· < ·) := by
        have hp := hl.1
        rw [hms_eq] at hp
        exact (List.pairwise_append.mp hp).1
      have hms := eq_target_ruler_of_revMarksExact hp_init hRev
      rw [hms_eq, hms]
      rfl
    · by_cases h2 : t.head ht_ne ≤ 8
      · exact False.elim (absurd_zero_skip cert_s1_1_6_8 hl hlen hle (fun _ => ⟨by omega, h2⟩) hgap)
      · by_cases h3 : t.head ht_ne ≤ 11
        · exact False.elim (absurd_zero_skip cert_s1_1_9_11 hl hlen hle (fun _ => ⟨by omega, h3⟩) hgap)
        · exact False.elim (absurd_zero_skip cert_s1_1_12_19 hl hlen hle (fun _ => ⟨by omega, hy2_hi⟩) hgap)
  · -- y1 = 2, y2 ∈ [3, 19]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (2 + 1) - gmin 6) = 19 := by decide
    rw [hhi2] at hy2_hi
    by_cases h1 : t.head ht_ne ≤ 6
    · exact False.elim (absurd_zero_skip cert_s1_2_3_6 hl hlen hle (fun _ => ⟨hy2_lo, h1⟩) hgap)
    · by_cases h2 : t.head ht_ne ≤ 8
      · exact False.elim (absurd_zero_skip cert_s1_2_7_8 hl hlen hle (fun _ => ⟨by omega, h2⟩) hgap)
      · by_cases h3 : t.head ht_ne ≤ 11
        · exact False.elim (absurd_zero_skip cert_s1_2_9_11 hl hlen hle (fun _ => ⟨by omega, h3⟩) hgap)
        · exact False.elim (absurd_zero_skip cert_s1_2_12_19 hl hlen hle (fun _ => ⟨by omega, hy2_hi⟩) hgap)
  · -- y1 = 3, y2 ∈ [4, 19]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (3 + 1) - gmin 6) = 19 := by decide
    rw [hhi2] at hy2_hi
    by_cases h1 : t.head ht_ne ≤ 7
    · exact False.elim (absurd_zero_skip cert_s1_3_4_7 hl hlen hle (fun _ => ⟨hy2_lo, h1⟩) hgap)
    · by_cases h2 : t.head ht_ne ≤ 9
      · exact False.elim (absurd_zero_skip cert_s1_3_8_9 hl hlen hle (fun _ => ⟨by omega, h2⟩) hgap)
      · by_cases h3 : t.head ht_ne ≤ 12
        · exact False.elim (absurd_zero_skip cert_s1_3_10_12 hl hlen hle (fun _ => ⟨by omega, h3⟩) hgap)
        · exact False.elim (absurd_zero_skip cert_s1_3_13_19 hl hlen hle (fun _ => ⟨by omega, hy2_hi⟩) hgap)
  · -- y1 = 4, y2 ∈ [5, 19]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (4 + 1) - gmin 6) = 19 := by decide
    rw [hhi2] at hy2_hi
    by_cases h1 : t.head ht_ne ≤ 7
    · exact False.elim (absurd_zero_skip cert_s1_4_5_7 hl hlen hle (fun _ => ⟨hy2_lo, h1⟩) hgap)
    · by_cases h2 : t.head ht_ne ≤ 10
      · exact False.elim (absurd_zero_skip cert_s1_4_8_10 hl hlen hle (fun _ => ⟨by omega, h2⟩) hgap)
      · by_cases h3 : t.head ht_ne ≤ 13
        · exact False.elim (absurd_zero_skip cert_s1_4_11_13 hl hlen hle (fun _ => ⟨by omega, h3⟩) hgap)
        · exact False.elim (absurd_zero_skip cert_s1_4_14_19 hl hlen hle (fun _ => ⟨by omega, hy2_hi⟩) hgap)
  · -- y1 = 5, y2 ∈ [6, 19]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (5 + 1) - gmin 6) = 19 := by decide
    rw [hhi2] at hy2_hi
    by_cases h1 : t.head ht_ne ≤ 11
    · exact False.elim (absurd_zero_skip cert_s1_5_6_11 hl hlen hle (fun _ => ⟨hy2_lo, h1⟩) hgap)
    · exact False.elim (absurd_zero_skip cert_s1_5_12_19 hl hlen hle (fun _ => ⟨by omega, hy2_hi⟩) hgap)
  · -- y1 = 6, y2 ∈ [7, 19]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (6 + 1) - gmin 6) = 19 := by decide
    rw [hhi2] at hy2_hi
    by_cases h1 : t.head ht_ne ≤ 12
    · exact False.elim (absurd_zero_skip cert_s1_6_7_12 hl hlen hle (fun _ => ⟨hy2_lo, h1⟩) hgap)
    · exact False.elim (absurd_zero_skip cert_s1_6_13_19 hl hlen hle (fun _ => ⟨by omega, hy2_hi⟩) hgap)
  · -- y1 = 7, y2 ∈ [8, 19]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (7 + 1) - gmin 6) = 19 := by decide
    rw [hhi2] at hy2_hi
    exact False.elim (absurd_zero_skip cert_s1_7_8_19 hl hlen hle (fun _ => ⟨hy2_lo, hy2_hi⟩) hgap)
  · -- y1 = 8, y2 ∈ [9, 18]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (8 + 1) - gmin 6) = 18 := by decide
    rw [hhi2] at hy2_hi
    exact False.elim (absurd_zero_skip cert_s1_8_9_18 hl hlen hle (fun _ => ⟨hy2_lo, hy2_hi⟩) hgap)
  · -- y1 = 9, y2 ∈ [10, 17]
    have hhi2 : Nat.min (44 - gmin 7) (44 - (9 + 1) - gmin 6) = 17 := by decide
    rw [hhi2] at hy2_hi
    exact False.elim (absurd_zero_skip cert_s1_9_10_17 hl hlen hle (fun _ => ⟨hy2_lo, hy2_hi⟩) hgap)

private lemma classify_nine_span_le44 {l : List ℕ} (hl : ValidRuler l) (hlen : l.length = 9)
    (hspan : ∀ hne : l ≠ [], l.getLast hne - l.head hne ≤ 44) :
    let a := l.head (by intro h; rw [h] at hlen; simp at hlen)
    l = [a, a + 1, a + 5, a + 12, a + 25, a + 27, a + 35, a + 41, a + 44] ∨
    l = [a, a + 3, a + 9, a + 17, a + 19, a + 32, a + 39, a + 43, a + 44] := by
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  let a := l.head hne
  let L := l.getLast hne - a
  have ha_le : ∀ x ∈ l, a ≤ x := fun x hx => pairwise_lt_head_le hl.1 hne hx
  rcases exists_normalized_ruler (K := 9) (maxL := 44) (by decide) hl hlen hspan with
    ⟨y1, t, hnorm, hnorm_len, hnorm_le, hgap, hrel⟩
  have htarg := unique_normalized_nine_le44 hnorm hnorm_len hnorm_le hgap
  rw [htarg] at hrel
  have hmap_back : (l.map (· - a)).map (a + ·) = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    have := ha_le x hx
    dsimp only [Function.comp_apply, id_eq]
    omega
  rcases hrel with h1 | h2
  · left
    have h1' : l.map (· - a) = [0, 1, 5, 12, 25, 27, 35, 41, 44] := h1.symm
    have hback := congrArg (List.map (a + ·)) h1'
    rw [hmap_back] at hback
    simpa [a] using hback
  · right
    have hL_le : L ≤ 44 := hspan hne
    have hl1_le : ∀ z ∈ l.map (· - a), z ≤ L := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx_last := pairwise_lt_le_getLast hl.1 hne hx
      have := ha_le x hx
      omega
    have hlast_eq : L = 44 := by
      have hlast2 : ((l.map (· - a)).reverse.map (L - ·)).getLast (by simp [hne]) = L := by
        rw [List.getLast_map, List.getLast_reverse]
        cases l with
        | nil => exact absurd rfl hne
        | cons h r => simp [a]
      have hlast_targ : ([0, 1, 5, 12, 25, 27, 35, 41, 44] : List ℕ).getLast (by decide) = 44 := rfl
      have h2' : (l.map (· - a)).reverse.map (L - ·) = [0, 1, 5, 12, 25, 27, 35, 41, 44] := h2.symm
      simpa [h2', hlast_targ] using hlast2.symm
    have hrev_back : ((l.map (· - a)).reverse.map (L - ·)).reverse.map (L - ·) = l.map (· - a) := by
      rw [← List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id (l.map (· - a))]
      apply List.map_congr_left
      intro z hz
      have := hl1_le z hz
      dsimp only [Function.comp_apply, id_eq]
      omega
    have h2' : (l.map (· - a)).reverse.map (L - ·) = [0, 1, 5, 12, 25, 27, 35, 41, 44] := h2.symm
    have hl1_eq := congrArg (fun u => u.reverse.map (L - ·)) h2'
    rw [hrev_back, hlast_eq] at hl1_eq
    have hback := congrArg (List.map (a + ·)) hl1_eq
    rw [hmap_back] at hback
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil] at hback
    simpa [a] using hback

/-! ## Step 3: Exclude Fixed-Endpoint `[1, ..., 46]` Rulers Disjoint from `R₁` -/

private lemma no_nine_ruler_fixed_1_46 {t : List ℕ}
    (hl : ValidRuler (1 :: t ++ [46])) (hlen : t.length = 7)
    (hallow : ∀ z ∈ t, allowR1Mask.testBit z = true) : False := by
  have ht_ne : t ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have h1_lt : 1 < t.head ht_ne := by
    have hp := hl.1
    exact (List.pairwise_cons.mp hp).1 (t.head ht_ne) (List.mem_append_left _ (List.head_mem ht_ne))
  have hl_t46 : ValidRuler (t ++ [46]) := validRuler_sublist (List.sublist_cons_self 1 _) hl
  have hne_t46 : t ++ [46] ≠ [] := by simp
  have hhead_t46 : (t ++ [46]).head hne_t46 = t.head ht_ne := List.head_append_of_ne_nil ht_ne
  have hlast_t46 : (t ++ [46]).getLast hne_t46 = 46 := by simp
  have hb8 := gminBound_8 (t ++ [46]) hl_t46 (by simp [hlen]) hne_t46
  rw [hhead_t46, hlast_t46] at hb8
  have hg8 : gmin 8 = 34 := rfl
  rw [hg8] at hb8
  have hhi : t.head ht_ne ≤ 21 := by omega
  by_cases h1 : t.head ht_ne ≤ 5
  · exact checkFixedSlice_sound gminBound_le8 cert_s2_2_5 hl hlen hallow (fun _ => ⟨by omega, h1⟩)
  · by_cases h2 : t.head ht_ne = 6
    · exact checkFixedSlice_sound gminBound_le8 cert_s2_6_6 hl hlen hallow (fun _ => ⟨by omega, by omega⟩)
    · by_cases h3 : t.head ht_ne = 7
      · exact checkFixedSlice_sound gminBound_le8 cert_s2_7_7 hl hlen hallow (fun _ => ⟨by omega, by omega⟩)
      · by_cases h4 : t.head ht_ne ≤ 10
        · exact checkFixedSlice_sound gminBound_le8 cert_s2_8_10 hl hlen hallow (fun _ => ⟨by omega, h4⟩)
        · exact checkFixedSlice_sound gminBound_le8 cert_s2_11_21 hl hlen hallow (fun _ => ⟨by omega, hhi⟩)

/-! ## Step 4: No Two Disjoint 9-Mark Rulers in `A₀ = {1..47} \ {2}` -/

private def A0 : Finset ℕ := (Finset.Icc 1 47).erase 2

private lemma A0_card : A0.card = 46 := by decide

private lemma no_two_disjoint_nine_in_A0_aux {S₁ S₂ : Finset ℕ}
    (hS₁_sub : S₁ ⊆ A0) (hS₁_card : S₁.card = 9) (hS₁_sid : IsSidonSet S₁)
    (hS₂_sub : S₂ ⊆ A0) (hS₂_card : S₂.card = 9) (hS₂_sid : IsSidonSet S₂)
    (hdisj : Disjoint S₁ S₂) (h1_not : 1 ∉ S₁) : False := by
  let l₁ := S₁.sort (· ≤ ·)
  have hl₁ : ValidRuler l₁ := validRuler_of_isSidonSet hS₁_sid
  have hl₁_len : l₁.length = 9 := by rw [Finset.length_sort, hS₁_card]
  have hl₁_ne : l₁ ≠ [] := by intro h; rw [h] at hl₁_len; simp at hl₁_len
  have hl₁_mem : ∀ x ∈ l₁, 3 ≤ x ∧ x ≤ 47 := by
    intro x hx
    rw [Finset.mem_sort] at hx
    have hxA := hS₁_sub hx
    simp only [A0, Finset.mem_erase, Finset.mem_Icc] at hxA
    have hx1 : x ≠ 1 := fun h => h1_not (h ▸ hx)
    omega
  have hl₁_span : ∀ hne : l₁ ≠ [], l₁.getLast hne - l₁.head hne ≤ 44 := by
    intro hne
    have h1 := (hl₁_mem _ (List.head_mem hne)).1
    have h2 := (hl₁_mem _ (List.getLast_mem hne)).2
    omega
  have hcl₁ := classify_nine_span_le44 hl₁ hl₁_len hl₁_span
  have ha1_ge3 : 3 ≤ l₁.head hl₁_ne := (hl₁_mem _ (List.head_mem hl₁_ne)).1
  have ha1_eq3 : l₁.head hl₁_ne = 3 := by
    rcases hcl₁ with h | h
    · have h44_mem : l₁.head hl₁_ne + 44 ∈ l₁ :=
        Eq.mp (congrArg (l₁.head hl₁_ne + 44 ∈ ·) h.symm) (by simp)
      have := (hl₁_mem _ h44_mem).2; omega
    · have h44_mem : l₁.head hl₁_ne + 44 ∈ l₁ :=
        Eq.mp (congrArg (l₁.head hl₁_ne + 44 ∈ ·) h.symm) (by simp)
      have := (hl₁_mem _ h44_mem).2; omega
  rw [ha1_eq3] at hcl₁
  -- Now prepare l₂ = S₂.sort (· ≤ ·)
  let l₂ := S₂.sort (· ≤ ·)
  have hl₂ : ValidRuler l₂ := validRuler_of_isSidonSet hS₂_sid
  have hl₂_len : l₂.length = 9 := by rw [Finset.length_sort, hS₂_card]
  have hl₂_ne : l₂ ≠ [] := by intro h; rw [h] at hl₂_len; simp at hl₂_len
  have hl₂_mem : ∀ x ∈ l₂, 1 ≤ x ∧ x ≤ 47 ∧ x ≠ 2 ∧ x ∉ l₁ := by
    intro x hx
    rw [Finset.mem_sort] at hx
    have hxA := hS₂_sub hx
    simp only [A0, Finset.mem_erase, Finset.mem_Icc] at hxA
    have hx_not1 : x ∉ l₁ := by
      rw [Finset.mem_sort]
      exact Finset.disjoint_right.mp hdisj hx
    exact ⟨hxA.2.1, hxA.2.2, hxA.1, hx_not1⟩
  rcases hcl₁ with hR1 | hR3
  · -- Case 1: l₁ = [3, 4, 8, 15, 28, 30, 38, 44, 47]
    have h47_in : 47 ∈ l₁ := by rw [hR1]; simp
    have h4_in : 4 ∈ l₁ := by rw [hR1]; simp
    have hl₂_le46 : ∀ x ∈ l₂, x ≤ 46 := by
      intro x hx
      have ⟨_, hle47, _, hnot1⟩ := hl₂_mem x hx
      have : x ≠ 47 := fun h => hnot1 (h ▸ h47_in)
      omega
    by_cases hspan2 : l₂.getLast hl₂_ne - l₂.head hl₂_ne ≤ 44
    · have hcl₂ := classify_nine_span_le44 hl₂ hl₂_len (fun _ => hspan2)
      have hb_ge1 : 1 ≤ l₂.head hl₂_ne := (hl₂_mem _ (List.head_mem hl₂_ne)).1
      have hb_ne2 : l₂.head hl₂_ne ≠ 2 := (hl₂_mem _ (List.head_mem hl₂_ne)).2.2.1
      have hb_le2 : l₂.head hl₂_ne ≤ 2 := by
        rcases hcl₂ with h | h
        · have hm : l₂.head hl₂_ne + 44 ∈ l₂ :=
            Eq.mp (congrArg (l₂.head hl₂_ne + 44 ∈ ·) h.symm) (by simp)
          have := hl₂_le46 _ hm; omega
        · have hm : l₂.head hl₂_ne + 44 ∈ l₂ :=
            Eq.mp (congrArg (l₂.head hl₂_ne + 44 ∈ ·) h.symm) (by simp)
          have := hl₂_le46 _ hm; omega
      have hb_eq1 : l₂.head hl₂_ne = 1 := by omega
      rw [hb_eq1] at hcl₂
      rcases hcl₂ with h | h
      · have h2_in : 2 ∈ l₂ := by rw [h]; simp
        exact (hl₂_mem 2 h2_in).2.2.1 rfl
      · have h4_in2 : 4 ∈ l₂ := by rw [h]; simp
        exact (hl₂_mem 4 h4_in2).2.2.2 h4_in
    · -- Span ≥ 45 inside [1, 46] forces head = 1 and getLast = 46!
      have hhead2_ge1 : 1 ≤ l₂.head hl₂_ne := (hl₂_mem _ (List.head_mem hl₂_ne)).1
      have hlast2_le46 : l₂.getLast hl₂_ne ≤ 46 := hl₂_le46 _ (List.getLast_mem hl₂_ne)
      have hhead2_eq1 : l₂.head hl₂_ne = 1 := by omega
      have hlast2_eq46 : l₂.getLast hl₂_ne = 46 := by omega
      have hdl_ne : l₂.dropLast ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [List.length_dropLast, hl₂_len] at this; simp at this
      have hsplit : l₂ = l₂.dropLast ++ [46] := by
        rw [← hlast2_eq46]; exact (List.dropLast_append_getLast hl₂_ne).symm
      match hm : l₂.dropLast with
      | [] => exact absurd hm hdl_ne
      | a0 :: t =>
        have ha0 : a0 = 1 := by
          have : l₂ = a0 :: (t ++ [46]) := by rw [hsplit, hm]; rfl
          have hh := hhead2_eq1
          simp only [this, List.head_cons] at hh
          exact hh
        subst ha0
        have hl₂_eq : l₂ = 1 :: t ++ [46] := by rw [hsplit, hm]
        have ht_len : t.length = 7 := by
          have := congrArg List.length hl₂_eq
          rw [hl₂_len] at this
          simp at this
          omega
        have ht_allow : ∀ z ∈ t, allowR1Mask.testBit z = true := by
          intro z hz
          have hz2 : z ∈ l₂ := by rw [hl₂_eq]; simp [hz]
          have ⟨hz_ge1, _, hz_ne2, hz_not1⟩ := hl₂_mem z hz2
          have hz_le46 := hl₂_le46 z hz2
          rw [allowR1Mask_iff]
          refine ⟨hz_ge1, hz_le46, ?_⟩
          intro hbad
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbad
          rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hz_ne2 rfl
          · exact hz_not1 (by rw [hR1]; simp)
          · exact hz_not1 (by rw [hR1]; simp)
          · exact hz_not1 (by rw [hR1]; simp)
          · exact hz_not1 (by rw [hR1]; simp)
          · exact hz_not1 (by rw [hR1]; simp)
          · exact hz_not1 (by rw [hR1]; simp)
          · exact hz_not1 (by rw [hR1]; simp)
          · exact hz_not1 (by rw [hR1]; simp)
        exact no_nine_ruler_fixed_1_46 (hl₂_eq ▸ hl₂) ht_len ht_allow
  · -- Case 2: l₁ = [3, 6, 12, 20, 22, 35, 42, 46, 47]
    have h46_in : 46 ∈ l₁ := by rw [hR3]; simp
    have h47_in : 47 ∈ l₁ := by rw [hR3]; simp
    have h20_in : 20 ∈ l₁ := by rw [hR3]; simp
    have hl₂_le45 : ∀ x ∈ l₂, x ≤ 45 := by
      intro x hx
      have ⟨_, hle47, _, hnot1⟩ := hl₂_mem x hx
      have hne46 : x ≠ 46 := fun h => hnot1 (h ▸ h46_in)
      have hne47 : x ≠ 47 := fun h => hnot1 (h ▸ h47_in)
      omega
    have hl₂_span : ∀ hne : l₂ ≠ [], l₂.getLast hne - l₂.head hne ≤ 44 := by
      intro hne
      have h1 := (hl₂_mem _ (List.head_mem hne)).1
      have h2 := hl₂_le45 _ (List.getLast_mem hne)
      omega
    have hcl₂ := classify_nine_span_le44 hl₂ hl₂_len hl₂_span
    have hb_ge1 : 1 ≤ l₂.head hl₂_ne := (hl₂_mem _ (List.head_mem hl₂_ne)).1
    have hb_eq1 : l₂.head hl₂_ne = 1 := by
      rcases hcl₂ with h | h
      · have hm : l₂.head hl₂_ne + 44 ∈ l₂ :=
          Eq.mp (congrArg (l₂.head hl₂_ne + 44 ∈ ·) h.symm) (by simp)
        have := hl₂_le45 _ hm; omega
      · have hm : l₂.head hl₂_ne + 44 ∈ l₂ :=
          Eq.mp (congrArg (l₂.head hl₂_ne + 44 ∈ ·) h.symm) (by simp)
        have := hl₂_le45 _ hm; omega
    rw [hb_eq1] at hcl₂
    rcases hcl₂ with h | h
    · have h2_in : 2 ∈ l₂ := by rw [h]; simp
      exact (hl₂_mem 2 h2_in).2.2.1 rfl
    · have h20_in2 : 20 ∈ l₂ := by rw [h]; simp
      exact (hl₂_mem 20 h20_in2).2.2.2 h20_in

private lemma no_two_disjoint_nine_in_A0 {S₁ S₂ : Finset ℕ}
    (hS₁_sub : S₁ ⊆ A0) (hS₁_card : S₁.card = 9) (hS₁_sid : IsSidonSet S₁)
    (hS₂_sub : S₂ ⊆ A0) (hS₂_card : S₂.card = 9) (hS₂_sid : IsSidonSet S₂)
    (hdisj : Disjoint S₁ S₂) : False := by
  by_cases h1 : 1 ∈ S₁
  · have h1_not2 : 1 ∉ S₂ := Finset.disjoint_left.mp hdisj h1
    exact no_two_disjoint_nine_in_A0_aux hS₂_sub hS₂_card hS₂_sid hS₁_sub hS₁_card hS₁_sid
      hdisj.symm h1_not2
  · exact no_two_disjoint_nine_in_A0_aux hS₁_sub hS₁_card hS₁_sid hS₂_sub hS₂_card hS₂_sid
      hdisj h1

/-! ## Step 5: Explicit Witness for `good (Finset.Icc 1 46)` at `(i = 2, j = 9)` -/

private def W1 : Finset ℕ := {2, 3, 7, 14, 27, 29, 37, 43, 46}
private def W2 : Finset ℕ := {1, 4, 10, 18, 20, 33, 40, 44, 45}

private lemma W1_good : W1 ⊆ Finset.Icc 1 46 ∧ W1.card = 9 ∧ IsSidonSet W1 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold IsSidonSet
  decide

private lemma W2_good : W2 ⊆ Finset.Icc 1 46 ∧ W2.card = 9 ∧ IsSidonSet W2 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold IsSidonSet
  decide

private lemma W1_W2_disj : Disjoint W1 W2 := by decide
private lemma W1_ne_W2 : W1 ≠ W2 := by decide

end GolombRefute

theorem Conjectures.Cuts.Refute68637d58311f602b705edafd : ¬ (by
  classical
  exact
    ∀ i j : ℕ, 0  <  i → 0  <  j →
    let good := fun A : Finset ℕ => ∃ R : Finset (Finset ℕ), R.card=i ∧ (∀ S ∈ R, S ⊆ A ∧ S.card=j ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x+y=u+v → (x=u ∧ y=v) ∨ (x=v ∧ y=u)) ∧ ∀ S ∈ R, ∀ T ∈ R, S ≠ T → Disjoint S T
    ∃ N : ℕ, 0 < N ∧ good (Finset.Icc 1 N) ∧ (∀ m : ℕ, 0 < m → m < N → ¬ good (Finset.Icc 1 m)) ∧ ∀ A : Finset ℕ, (∀ x ∈ A, 0 < x) → A.card=N → good A) := by
  intro hconj
  obtain ⟨N, hN_pos, _, hN_min, hN_all⟩ := hconj 2 9 (by norm_num) (by norm_num)
  have hgood46 :
      ∃ R : Finset (Finset ℕ), R.card = 2 ∧
        (∀ S ∈ R, S ⊆ Finset.Icc 1 46 ∧ S.card = 9 ∧
          ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x + y = u + v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧
        ∀ S ∈ R, ∀ T ∈ R, S ≠ T → Disjoint S T := by
    refine ⟨{GolombRefute.W1, GolombRefute.W2}, ?_, ?_, ?_⟩
    · exact Finset.card_pair GolombRefute.W1_ne_W2
    · intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact GolombRefute.W1_good
      · exact GolombRefute.W2_good
    · intro S hS T hT hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT
      rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
      · exact absurd rfl hne
      · exact GolombRefute.W1_W2_disj
      · exact GolombRefute.W1_W2_disj.symm
      · exact absurd rfl hne
  have hN_le46 : N ≤ 46 := by
    by_contra hgt
    exact hN_min 46 (by norm_num) (by omega) hgood46
  have hN_le_A0 : N ≤ GolombRefute.A0.card := by
    rw [GolombRefute.A0_card]
    exact hN_le46
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hN_le_A0
  have hA_pos : ∀ x ∈ A, 0 < x := by
    intro x hx
    have hx0 := hA_sub hx
    simp only [GolombRefute.A0, Finset.mem_erase, Finset.mem_Icc] at hx0
    omega
  obtain ⟨R, hR_card, hR_mem, hR_disj⟩ := hN_all A hA_pos hA_card
  obtain ⟨S₁, S₂, hne, rfl⟩ := Finset.card_eq_two.mp hR_card
  have ⟨hS₁_sub, hS₁_card, hS₁_sid⟩ := hR_mem S₁ (Finset.mem_insert_self S₁ {S₂})
  have ⟨hS₂_sub, hS₂_card, hS₂_sid⟩ :=
    hR_mem S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂))
  have hdisj := hR_disj S₁ (Finset.mem_insert_self S₁ {S₂})
    S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂)) hne
  exact GolombRefute.no_two_disjoint_nine_in_A0
    (hS₁_sub.trans hA_sub) hS₁_card hS₁_sid
    (hS₂_sub.trans hA_sub) hS₂_card hS₂_sid hdisj
