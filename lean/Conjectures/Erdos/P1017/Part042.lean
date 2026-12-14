import Conjectures.Erdos.P1017.Part041

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- TwoAtomTwoLineVertex
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem not_vertex_of_two_line_covers (x : Coefficients) (hpos : ∀ i, 0 < x i)
    (s₀ s₁ : Finset ℕ) (hcard : s₀.card + s₁.card + 1 ≤ 4)
    (h₀ : ∀ k, countTest k 0 x = 1 → k ∈ s₀)
    (h₁ : ∀ k, countTest k 1 x = 1 → k ∈ s₁)
    (hsupport : ∀ k l, countTest k l x = 1 → (k = 0 ∧ l = 2) ∨ l = 0 ∨ l = 1) :
    x ∉ feasible.extremePoints ℝ := by
  let s := (s₀.image (fun k => (k, 0))) ∪ (s₁.image (fun k => (k, 1))) ∪ {(0, 2)}
  apply not_vertex_of_tight_cover x hpos s
  · have hA := Finset.card_union_le
      (s₀.image (fun k => (k, 0))) (s₁.image (fun k => (k, 1)))
    have hB := Finset.card_union_le
      ((s₀.image (fun k => (k, 0))) ∪ (s₁.image (fun k => (k, 1)))) {(0, 2)}
    have hC := Finset.card_image_le (s := s₀) (f := fun k => (k, 0))
    have hD := Finset.card_image_le (s := s₁) (f := fun k => (k, 1))
    have hsingle : ({(0, 2)} : Finset (ℕ × ℕ)).card = 1 := by simp
    dsimp only [s]
    omega
  · intro k l ht
    simp only [s, Finset.mem_union, Finset.mem_singleton]
    rcases hsupport k l ht with ⟨hk, hl⟩ | hl | hl
    · exact Or.inr (Prod.ext hk hl)
    · subst l
      exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨k, h₀ k ht, rfl⟩))
    · subst l
      exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨k, h₁ k ht, rfl⟩))
theorem two_double_lines_of_vertex (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hpos : ∀ i, 0 < x i)
    (hsupport : ∀ k l, countTest k l x = 1 → (k = 0 ∧ l = 2) ∨ l = 0 ∨ l = 1) :
    (∃ j, countTest j 0 x = 1 ∧ countTest (j + 1) 0 x = 1) ∧
      ∃ k, countTest k 1 x = 1 ∧ countTest (k + 1) 1 x = 1 := by
  have hx := hvertex.1
  constructor
  · by_contra h
    push Not at h
    have hno : ∀ j, ¬(countTest j 0 x = 1 ∧ countTest (j + 1) 0 x = 1) := by
      intro j hj
      exact h j hj.1 hj.2
    obtain ⟨s₀, hc₀, hs₀⟩ := exists_single_line_tight_cover x hx (hpos 2) 0 hno
    obtain ⟨s₁, hc₁, hs₁⟩ := exists_line_tight_cover x hx (hpos 2) 1
    exact not_vertex_of_two_line_covers x hpos s₀ s₁ (by omega) hs₀ hs₁ hsupport hvertex
  · by_contra h
    push Not at h
    have hno : ∀ k, ¬(countTest k 1 x = 1 ∧ countTest (k + 1) 1 x = 1) := by
      intro k hk
      exact h k hk.1 hk.2
    obtain ⟨s₀, hc₀, hs₀⟩ := exists_line_tight_cover x hx (hpos 2) 0
    obtain ⟨s₁, hc₁, hs₁⟩ := exists_single_line_tight_cover x hx (hpos 2) 1 hno
    exact not_vertex_of_two_line_covers x hpos s₀ s₁ (by omega) hs₀ hs₁ hsupport hvertex
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomStrictFamily
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem strict_contact_two_support (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hg : OwnCountGuards x ell) (hq : 1 / 3 < x 3)
    (hv : x 1 = (1 + x 3) / 2) (hcontact : countTest 0 2 x = 1)
    (hr : x 0 < 2 * x 4) :
    ∀ k l, countTest k l x = 1 → (k = 0 ∧ l = 2) ∨ l = 0 ∨ l = 1 := by
  intro k l ht
  by_cases hk : k = 0
  · subst k
    have hs := contact_two_axis_support x hx hq.le
      (hg.q_lt_ell.trans hg.ell_lt_one) hv hcontact l ht
    rcases hs with hs | ⟨_, heq⟩
    · exact Or.inl ⟨rfl, hs⟩
    · linarith
  · have hl : l ≤ 2 := by
      by_contra h
      have hs := contact_two_high_rows_slack x hx ell hg hcontact k l
        (Nat.pos_of_ne_zero hk) (by omega)
      linarith only [hs, ht]
    have hl2 : l ≠ 2 := by
      intro hl2
      subst l
      have hs := contact_two_mixed_two_tight x hx (hg.positive 2) hcontact k
        (Nat.pos_of_ne_zero hk) ht
      linarith [hs.2]
    exact Or.inr (by omega)
theorem strict_contact_two_integer_family (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (ell : ℝ) (hg : OwnCountGuards x ell)
    (hq : 1 / 3 < x 3) (hv : x 1 = (1 + x 3) / 2)
    (hcontact : countTest 0 2 x = 1) (hr : x 0 < 2 * x 4) :
    ∃ j : ℕ, 3 ≤ j ∧
      x 0 = 2 * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      x 2 = 2 / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      x 4 = 2 * ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      x 1 = 1 - 2 / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      x 3 = 1 - 4 / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      ∀ k l, countTest k l x = 1 ↔
        (k = j ∧ l = 0) ∨ (k = j + 1 ∧ l = 0) ∨
          (k = 1 ∧ l = 1) ∨ (k = 2 ∧ l = 1) ∨ (k = 0 ∧ l = 2) := by
  have hx := hvertex.1
  have hsupp := strict_contact_two_support x hx ell hg hq hv hcontact hr
  obtain ⟨⟨j, hj, hj1⟩, ⟨k, hk, hk1⟩⟩ := two_double_lines_of_vertex x hvertex hg.positive hsupp
  obtain ⟨hjpos, hheq, hpJ⟩ := adjacent_line_relations x 0 j (by norm_num) hj hj1
  norm_num at hheq hpJ
  have hvlt : x 1 < 1 := by linarith [hg.q_lt_ell, hg.ell_lt_one]
  have hC : x 1 * (1 : ℝ) - x 3 * 1 * (1 - 1) / 2 < 1 := by linarith
  obtain ⟨hkpos, hrk, hpK⟩ := adjacent_line_relations x 1 k
    (by simpa only [Nat.cast_one] using hC) hk hk1
  norm_num at hrk hpK
  have hkEq : k = 1 := by
    by_contra h
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hprod : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod (hg.positive 2).le
    nlinarith [hg.p_floor, hg.ell_lt_v]
  subst k
  norm_num at hrk hpK
  have hj3 : 3 ≤ j := by
    by_contra h
    have hjr : (j : ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
    have hmul := mul_le_mul_of_nonneg_left hjr (hg.positive 2).le
    nlinarith only [hheq, hrk, hr, hmul]
  have hJpos : 0 < (j : ℝ) * ((j : ℝ) + 1) := by
    have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj3
    positivity
  have hpform : x 2 = 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    apply (eq_div_iff (ne_of_gt hJpos)).mpr
    nlinarith only [hpJ]
  have hhform : x 0 = 2 * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) := by
    rw [hheq, hpform]
    ring
  have hrform : x 4 = 2 * ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by
    apply (eq_div_iff (ne_of_gt hJpos)).mpr
    have hhJ := (eq_div_iff (ne_of_gt hJpos)).mp hhform
    have hpJ' := (eq_div_iff (ne_of_gt hJpos)).mp hpform
    have hrJ := congrArg (fun z : ℝ => z * ((j : ℝ) * ((j : ℝ) + 1))) hrk
    nlinarith only [hhJ, hpJ', hrJ]
  have hvform : x 1 = 1 - 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    rw [hpform] at hpK
    linarith only [hpK]
  have hqform : x 3 = 1 - 4 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    calc
      x 3 = 1 - 2 * x 2 := by linarith only [hv, hpK]
      _ = _ := by rw [hpform]; ring
  refine ⟨j, hj3, hhform, hpform, hrform, hvform, hqform, ?_⟩
  intro k l
  constructor
  · intro ht
    rcases hsupp k l ht with hE | hl | hl
    · exact Or.inr (Or.inr (Or.inr (Or.inr hE)))
    · subst l
      have hc := (tight_line_iff_of_adjacent x (hg.positive 2) 0 j hj hj1 k).mp ht
      rcases hc with hc | hc
      · exact Or.inl ⟨hc, rfl⟩
      · exact Or.inr (Or.inl ⟨hc, rfl⟩)
    · subst l
      have hc := (tight_line_iff_of_adjacent x (hg.positive 2) 1 1 hk hk1 k).mp ht
      rcases hc with hc | hc
      · exact Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hj
    · exact hj1
    · exact hk
    · exact hk1
    · exact hcontact
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomBoundaryVertex
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
private theorem not_vertex_boundary_covers (x : Coefficients) (hpos : ∀ i, 0 < x i)
    (s₀ s₁ : Finset ℕ) (hc : s₀.card + s₁.card + 2 ≤ 4)
    (h₀ : ∀ k, countTest k 0 x = 1 → k ∈ s₀)
    (h₁ : ∀ k, countTest k 1 x = 1 → k ∈ s₁)
    (hs : ∀ k l, countTest k l x = 1 →
      (k = 0 ∧ l = 2) ∨ (k = 1 ∧ l = 2) ∨ l = 0 ∨ l = 1) :
    x ∉ feasible.extremePoints ℝ := by
  let s := (s₀.image (fun k => (k, 0))) ∪ (s₁.image (fun k => (k, 1))) ∪ {(0, 2), (1, 2)}
  apply not_vertex_of_tight_cover x hpos s
  · have hA := Finset.card_union_le
      (s₀.image (fun k => (k, 0))) (s₁.image (fun k => (k, 1)))
    have hB := Finset.card_union_le
      ((s₀.image (fun k => (k, 0))) ∪ (s₁.image (fun k => (k, 1)))) {(0, 2), (1, 2)}
    have hC := Finset.card_image_le (s := s₀) (f := fun k => (k, 0))
    have hD := Finset.card_image_le (s := s₁) (f := fun k => (k, 1))
    have hE : ({(0, 2), (1, 2)} : Finset (ℕ × ℕ)).card = 2 := by norm_num
    dsimp only [s]
    omega
  · intro k l ht
    simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hs k l ht with h | h | h | h
    · exact Or.inr (Or.inl (Prod.ext h.1 h.2))
    · exact Or.inr (Or.inr (Prod.ext h.1 h.2))
    · subst l
      exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨k, h₀ k ht, rfl⟩))
    · subst l
      exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨k, h₁ k ht, rfl⟩))
theorem not_vertex_contact_two_boundary_strict_q (x : Coefficients)
    (hx : x ∈ feasible) (ell : ℝ) (hg : OwnCountGuards x ell)
    (hq : 1 / 3 < x 3) (hv : x 1 = (1 + x 3) / 2)
    (hcontact : countTest 0 2 x = 1) (hr : x 0 = 2 * x 4) :
    x ∉ feasible.extremePoints ℝ := by
  have hp := hg.positive 2
  have hvlt : x 1 < 1 := by linarith [hg.q_lt_ell, hg.ell_lt_one]
  have hsupp : ∀ k l, countTest k l x = 1 →
      (k = 0 ∧ l = 2) ∨ (k = 1 ∧ l = 2) ∨ l = 0 ∨ l = 1 := by
    intro k l ht
    by_cases hk : k = 0
    · subst k
      rcases contact_two_axis_support x hx hq.le
        (hg.q_lt_ell.trans hg.ell_lt_one) hv hcontact l ht with h | ⟨_, heq⟩
      · exact Or.inl ⟨rfl, h⟩
      · linarith
    · have hl : l ≤ 2 := by
        by_contra h
        have hb := contact_two_high_rows_slack x hx ell hg hcontact k l
          (Nat.pos_of_ne_zero hk) (by omega)
        linarith only [hb, ht]
      by_cases hl2 : l = 2
      · subst l
        exact Or.inr (Or.inl ⟨(contact_two_mixed_two_tight x hx hp hcontact k
          (Nat.pos_of_ne_zero hk) ht).1, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  by_cases hdouble : ∃ k, countTest k 1 x = 1 ∧ countTest (k + 1) 1 x = 1
  · obtain ⟨k, hk, hk1⟩ := hdouble
    have hC : x 1 * (1 : ℝ) - x 3 * 1 * (1 - 1) / 2 < 1 := by linarith
    obtain ⟨hkpos, hs, hpen⟩ := adjacent_line_relations x 1 k
      (by simpa only [Nat.cast_one] using hC) hk hk1
    norm_num at hs hpen
    have hkEq : k = 1 := by
      by_contra h
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hprod : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hprod hp.le
      nlinarith [hg.p_floor, hg.ell_lt_v]
    subst k
    norm_num at hs hpen
    have hheq : x 0 = 2 * x 2 := by linarith
    have haxis2 := hx.2.2.1 2 0
    norm_num [countTest_apply] at haxis2
    have hpless : x 2 < 1 / 3 := by
      by_contra h
      have hpEq : x 2 = 1 / 3 := by linarith
      nlinarith [hg.h_lt_ell, hg.ell_lt_v]
    have hRnone : ∀ n, countTest n 0 x ≠ 1 := by
      intro n hn
      have hgap := mul_nonneg hp.le (TightCounts.gap_nonneg 2 n)
      norm_num only [Nat.cast_ofNat] at hgap
      norm_num [countTest_apply, hheq] at hn
      nlinarith only [hgap, hn, hpless]
    obtain ⟨s₁, hc₁, hs₁⟩ := exists_line_tight_cover x hx hp 1
    exact not_vertex_boundary_covers x hg.positive ∅ s₁ (by simp; omega)
      (fun n hn => False.elim (hRnone n hn)) hs₁ hsupp
  · have hno₁ : ∀ k, ¬(countTest k 1 x = 1 ∧ countTest (k + 1) 1 x = 1) := by
      simpa only [not_exists, not_and] using hdouble
    by_cases hRdouble : ∃ j, countTest j 0 x = 1 ∧ countTest (j + 1) 0 x = 1
    · obtain ⟨j, hj, hj1⟩ := hRdouble
      obtain ⟨hjpos, hheq, hpJ⟩ := adjacent_line_relations x 0 j (by norm_num) hj hj1
      norm_num at hheq hpJ
      have h21 := hx.2.2.1 2 1
      norm_num [countTest_apply] at h21
      have hjlt : j ≤ 2 := by
        by_contra h
        have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
        have hmul := mul_le_mul_of_nonneg_left hj3 hp.le
        nlinarith [hg.p_floor, hg.ell_lt_v]
      have hjEq : j = 2 := by
        have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with h | h
        · subst j
          norm_num at hheq hpJ
          linarith [hg.h_lt_ell, hg.ell_lt_v, hg.v_le_one]
        · exact h
      subst j
      norm_num at hheq hpJ
      have hLnone : ∀ k, countTest k 1 x ≠ 1 := by
        intro k hk
        have hs : x 0 - x 4 = x 2 * (1 : ℝ) := by linarith
        have hc := TightCounts.adjacent_tight_of_integer_slope (x 1) (x 0 - x 4)
          (x 2) hp 1 (by simpa only [Nat.cast_one] using hs)
          (fun n => by simpa only [countTest_eq_line, Nat.cast_one, mul_one, sub_self,
            mul_zero, zero_div, sub_zero] using hx.2.2.1 n 1)
          ⟨k, by simpa only [countTest_eq_line, Nat.cast_one, mul_one, sub_self,
            mul_zero, zero_div, sub_zero] using hk⟩
        have hc1 : countTest 1 1 x = 1 := by simpa [countTest_eq_line] using hc.1
        have hc2 : countTest 2 1 x = 1 := by simpa [countTest_eq_line] using hc.2
        exact hno₁ 1 ⟨hc1, hc2⟩
      obtain ⟨s₀, hc₀, hs₀⟩ := exists_line_tight_cover x hx hp 0
      exact not_vertex_boundary_covers x hg.positive s₀ ∅ (by simp; omega)
        hs₀ (fun k hk => False.elim (hLnone k hk)) hsupp
    · have hno₀ : ∀ k, ¬(countTest k 0 x = 1 ∧ countTest (k + 1) 0 x = 1) := by
        simpa only [not_exists, not_and] using hRdouble
      obtain ⟨s₀, hc₀, hs₀⟩ := exists_single_line_tight_cover x hx hp 0 hno₀
      obtain ⟨s₁, hc₁, hs₁⟩ := exists_single_line_tight_cover x hx hp 1 hno₁
      exact not_vertex_boundary_covers x hg.positive s₀ s₁ (by omega) hs₀ hs₁ hsupp
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomBoundaryThird
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem boundary_third_axis_support (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hg : OwnCountGuards x ell) (hv : x 1 = 2 / 3)
    (k : ℕ) (ht : countTest k 0 x = 1) : k = 2 ∨ k = 3 := by
  have hh : x 0 < 2 / 3 := hg.h_lt_ell.trans (by linarith [hg.ell_lt_v])
  have hp : 1 / 6 < x 2 := by linarith [hg.p_floor, hg.ell_lt_v]
  have hk0 : k ≠ 0 := by intro h; simp [h, countTest_apply] at ht
  have hk1 : k ≠ 1 := by
    intro h
    norm_num [h, countTest_apply] at ht
    linarith
  have hk3 : k ≤ 3 := by
    by_contra h
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    have hprev : TightCounts.value 0 (x 0) (x 2) (k - 1) ≤ 1 := by
      simpa [countTest_eq_line] using hx.2.2.1 (k - 1) 0
    have ht' : TightCounts.value 0 (x 0) (x 2) k = 1 := by
      simpa [countTest_eq_line] using ht
    have hpen := penalty_bound_of_tight 0 (x 0) (x 2) k (by omega) hprev ht'
    have hprod : (12 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod (hg.positive 2).le
    nlinarith only [hp, hpen, hmul]
  omega
theorem boundary_third_one_support (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hg : OwnCountGuards x ell) (hv : x 1 = 2 / 3) (hr : x 0 = 2 * x 4)
    (k : ℕ) (ht : countTest k 1 x = 1) : k = 2 := by
  have hh : x 0 < 2 / 3 := hg.h_lt_ell.trans (by linarith [hg.ell_lt_v])
  have hp : 1 / 6 < x 2 := by linarith [hg.p_floor, hg.ell_lt_v]
  have hk0 : k ≠ 0 := by
    intro h
    norm_num [h, countTest_apply] at ht
    linarith
  have hk1 : k ≠ 1 := by
    intro h
    norm_num [h, countTest_apply] at ht
    linarith
  have hk2 : k ≤ 2 := by
    by_contra h
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    have hprev : TightCounts.value (x 1) (x 0 - x 4) (x 2) (k - 1) ≤ 1 := by
      simpa [countTest_eq_line] using hx.2.2.1 (k - 1) 1
    have ht' : TightCounts.value (x 1) (x 0 - x 4) (x 2) k = 1 := by
      simpa [countTest_eq_line] using ht
    have hpen := penalty_bound_of_tight (x 1) (x 0 - x 4) (x 2) k (by omega) hprev ht'
    have hprod : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod (hg.positive 2).le
    nlinarith only [hp, hpen, hmul, hv]
  omega
theorem not_vertex_contact_two_third_boundary (x : Coefficients)
    (hx : x ∈ feasible) (ell : ℝ) (hg : OwnCountGuards x ell)
    (hv : x 1 = 2 / 3) (hcontact : countTest 0 2 x = 1) (hr : x 0 = 2 * x 4) :
    x ∉ feasible.extremePoints ℝ := by
  have hh : x 0 < 2 / 3 := hg.h_lt_ell.trans (by linarith [hg.ell_lt_v])
  have hboth : ¬(countTest 2 0 x = 1 ∧ countTest 3 0 x = 1) := by
    rintro ⟨h2, h3⟩
    norm_num [countTest_apply] at h2 h3
    linarith
  have hR2L : countTest 2 0 x = 1 → ∀ k, countTest k 1 x ≠ 1 := by
    intro h2 k hk
    have hkeq := boundary_third_one_support x hx ell hg hv hr k hk
    subst k
    norm_num [countTest_apply] at h2 hk
    linarith
  intro hvertex
  by_cases hR2 : countTest 2 0 x = 1
  · let v : Coefficients := ![2, 0, 4, 0, 1]
    have hzero := active_direction_eq_zero x hvertex hg.positive v (by
      intro k l ht
      by_cases hk : k = 0
      · subst k
        norm_num [v, countTest_apply]
      · by_cases hl0 : l = 0
        · subst l
          rcases boundary_third_axis_support x hx ell hg hv k ht with h | h
          · subst k
            norm_num [v, countTest_apply]
          · exact False.elim (hboth ⟨hR2, h ▸ ht⟩)
        · by_cases hl1 : l = 1
          · subst l
            exact False.elim (hR2L hR2 k ht)
          · by_cases hl2 : l = 2
            · subst l
              have hkeq := (contact_two_mixed_two_tight x hx (hg.positive 2) hcontact k
                (Nat.pos_of_ne_zero hk) ht).1
              subst k
              norm_num [v, countTest_apply]
            · have hs := contact_two_high_rows_slack x hx ell hg hcontact k l
                (Nat.pos_of_ne_zero hk) (by omega)
              linarith only [hs, ht])
    have h := congrFun hzero 4
    norm_num [v] at h
  · let v : Coefficients := ![2, 0, 2, 0, 1]
    have hzero := active_direction_eq_zero x hvertex hg.positive v (by
      intro k l ht
      by_cases hk : k = 0
      · subst k
        norm_num [v, countTest_apply]
      · by_cases hl0 : l = 0
        · subst l
          rcases boundary_third_axis_support x hx ell hg hv k ht with h | h
          · exact False.elim (hR2 (h ▸ ht))
          · subst k
            norm_num [v, countTest_apply]
        · by_cases hl1 : l = 1
          · subst l
            have hkeq := boundary_third_one_support x hx ell hg hv hr k ht
            subst k
            norm_num [v, countTest_apply]
          · by_cases hl2 : l = 2
            · subst l
              have hkeq := (contact_two_mixed_two_tight x hx (hg.positive 2) hcontact k
                (Nat.pos_of_ne_zero hk) ht).1
              subst k
              norm_num [v, countTest_apply]
            · have hs := contact_two_high_rows_slack x hx ell hg hcontact k l
                (Nat.pos_of_ne_zero hk) (by omega)
              linarith only [hs, ht])
    have h := congrFun hzero 4
    norm_num [v] at h
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomVertexClassification
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
structure IntegerFamily (x : Coefficients) where
  index : ℕ
  index_ge_three : 3 ≤ index
  h_eq : x 0 = 2 * (index : ℝ) / ((index : ℝ) * ((index : ℝ) + 1))
  p_eq : x 2 = 2 / ((index : ℝ) * ((index : ℝ) + 1))
  r_eq : x 4 = 2 * ((index : ℝ) - 1) / ((index : ℝ) * ((index : ℝ) + 1))
  v_eq : x 1 = 1 - 2 / ((index : ℝ) * ((index : ℝ) + 1))
  q_eq : x 3 = 1 - 4 / ((index : ℝ) * ((index : ℝ) + 1))
  tight : ∀ k l, countTest k l x = 1 ↔
    (k = index ∧ l = 0) ∨ (k = index + 1 ∧ l = 0) ∨
      (k = 1 ∧ l = 1) ∨ (k = 2 ∧ l = 1) ∨ (k = 0 ∧ l = 2)
theorem integer_family_of_vertex_contact (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (ell : ℝ) (hg : OwnCountGuards x ell)
    (hcontact : ∃ l, countTest 0 l x = 1) : Nonempty (IntegerFamily x) := by
  have hx := hvertex.1
  rcases smallest_scalar_contact_two_or_three x hx ell hg.ell_half hg.q_lt_ell hg.ell_lt_v
      hcontact with ⟨hqlo, hv, htwo⟩ | ⟨hqlo, hqhi, hv, hthree⟩
  · have hrle := contact_two_r_lower x hx htwo
    rcases lt_or_eq_of_le hrle with hr | hr
    · rcases eq_or_lt_of_le hqlo with hq | hq
      · have hvthird : x 1 = 2 / 3 := by rw [← hq] at hv; linarith
        exact False.elim (not_vertex_contact_two_third_strict x hx ell hg hvthird hr hvertex)
      · obtain ⟨j, hj, hh, hp, hr, hv, hq, ht⟩ :=
          strict_contact_two_integer_family x hvertex ell hg hq hv htwo hr
        exact ⟨⟨j, hj, hh, hp, hr, hv, hq, ht⟩⟩
    · rcases eq_or_lt_of_le hqlo with hq | hq
      · have hvthird : x 1 = 2 / 3 := by rw [← hq] at hv; linarith
        exact False.elim (not_vertex_contact_two_third_boundary x hx ell hg hvthird htwo hr hvertex)
      · exact False.elim
          (not_vertex_contact_two_boundary_strict_q x hx ell hg hq hv htwo hr hvertex)
  · exact False.elim
      (not_vertex_of_scalar_contact_three x hx ell hg hqlo hqhi hv hthree hvertex)
theorem exists_h_maximizing_integer_family {a b u e V : ℝ}
    (hab : a < b) (hb : 0 < b) (hu : 0 < u) (he : 0 < e) (hbu : u < b)
    (hentry : ∃ x ∈ optimalFace a b u e V, 0 < x 0)
    (hmax : ∀ x ∈ feasible, objective a b u e x ≤ V)
    (hown : ∀ x ∈ optimalFace a b u e V, 0 < x 0 → ∃ ell, OwnCountGuards x ell) :
    ∃ x ∈ feasible.extremePoints ℝ, objective a b u e x = V ∧
      (∀ y ∈ optimalFace a b u e V, y 0 ≤ x 0) ∧
      ∃ ell, OwnCountGuards x ell ∧ Nonempty (IntegerFamily x) := by
  obtain ⟨x₀, hx₀, hh₀⟩ := hentry
  obtain ⟨x, hx, hobj, hH⟩ := exists_h_maximizing_optimal_vertex hab hb hu he ⟨x₀, hx₀⟩ hmax
  have hh : 0 < x 0 := hh₀.trans_le (hH x₀ hx₀)
  obtain ⟨ell, hg⟩ := hown x ⟨hx.1, hobj⟩ hh
  have hcontact := exists_scalar_axis_contact_of_optimal hbu he x hx.1 hg.positive
    (fun y hy => (hmax y hy).trans_eq hobj.symm)
  exact ⟨x, hx, hobj, hH, ell, hg, integer_family_of_vertex_contact x hx ell hg hcontact⟩
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomCountMoments
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
structure TightMomentData (x : Coefficients) (a b u e : ℝ) where
  law : Measure (ℕ × ℕ)
  finite : IsFiniteMeasure law
  integrable_first_R : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ)) law
  integrable_first_E : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) law
  integrable_factor_R : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ) * ((z.1 : ℝ) - 1)) law
  integrable_factor_E : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ) * ((z.2 : ℝ) - 1)) law
  integrable_cross : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ) * (z.2 : ℝ)) law
  first_R : (∫ z : ℕ × ℕ, (z.1 : ℝ) ∂law) = (b - a) * u
  first_E : (∫ z : ℕ × ℕ, (z.2 : ℝ) ∂law) = b * e
  factor_R : (∫ z : ℕ × ℕ, (z.1 : ℝ) * ((z.1 : ℝ) - 1) ∂law) = u ^ 2
  factor_E : (∫ z : ℕ × ℕ, (z.2 : ℝ) * ((z.2 : ℝ) - 1) ∂law) = e ^ 2
  cross : (∫ z : ℕ × ℕ, (z.1 : ℝ) * (z.2 : ℝ) ∂law) = u * e
  tight : ∀ᵐ z ∂law, countTest z.1 z.2 x = 1
theorem IntegerFamily.factorial_moment_nonnegative {x : Coefficients}
    (F : IntegerFamily x) {a b u e : ℝ} (D : TightMomentData x a b u e) :
    0 ≤ u ^ 2 - 2 * (u * e - b * e + e ^ 2) -
      ((F.index : ℝ) - 1) * ((b - a) * u - u * e) := by
  let j := F.index
  let P : ℕ × ℕ → ℝ := fun z =>
    (z.1 : ℝ) * ((z.1 : ℝ) - 1) -
      2 * ((z.1 : ℝ) * (z.2 : ℝ) - (z.2 : ℝ) + (z.2 : ℝ) * ((z.2 : ℝ) - 1)) -
      ((j : ℝ) - 1) * ((z.1 : ℝ) - (z.1 : ℝ) * (z.2 : ℝ))
  have hD : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ) * (z.2 : ℝ) - (z.2 : ℝ)) D.law :=
    D.integrable_cross.sub D.integrable_first_E
  have hA : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ) * (z.2 : ℝ) - (z.2 : ℝ) +
      (z.2 : ℝ) * ((z.2 : ℝ) - 1)) D.law :=
    (D.integrable_cross.sub D.integrable_first_E).add D.integrable_factor_E
  have hB : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ) - (z.1 : ℝ) * (z.2 : ℝ)) D.law :=
    D.integrable_first_R.sub D.integrable_cross
  have hC : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ) * ((z.1 : ℝ) - 1) -
      2 * ((z.1 : ℝ) * (z.2 : ℝ) - (z.2 : ℝ) + (z.2 : ℝ) * ((z.2 : ℝ) - 1))) D.law :=
    D.integrable_factor_R.sub (hA.const_mul 2)
  have hP : ∀ᵐ z ∂D.law, 0 ≤ P z := by
    filter_upwards [D.tight] with z hz
    obtain ⟨k, l⟩ := z
    rcases (F.tight k l).mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals dsimp only [P, j]
    all_goals norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat,
      zero_mul, mul_zero, sub_zero, zero_add, one_mul, mul_one]
    all_goals nlinarith [show 0 ≤ (F.index : ℝ) from Nat.cast_nonneg F.index]
  have hnonneg := integral_nonneg_of_ae hP
  change 0 ≤ ∫ z : ℕ × ℕ,
    ((z.1 : ℝ) * ((z.1 : ℝ) - 1) -
      2 * ((z.1 : ℝ) * (z.2 : ℝ) - (z.2 : ℝ) + (z.2 : ℝ) * ((z.2 : ℝ) - 1))) -
      ((j : ℝ) - 1) * ((z.1 : ℝ) - (z.1 : ℝ) * (z.2 : ℝ)) ∂D.law at hnonneg
  rw [integral_sub hC (hB.const_mul ((j : ℝ) - 1)),
    integral_sub D.integrable_factor_R (hA.const_mul 2), integral_const_mul,
    integral_const_mul,
    integral_add hD D.integrable_factor_E,
    integral_sub D.integrable_cross D.integrable_first_E,
    integral_sub D.integrable_first_R D.integrable_cross,
    D.first_R, D.first_E, D.factor_R, D.factor_E, D.cross] at hnonneg
  exact hnonneg
structure OwnCountRows (x : Coefficients) (a b u e ell : ℝ) : Prop where
  BE : (1 - x 1) * b = (ell - x 3) * e + (x 0 - x 4) * u
  BA : (1 + ell) * (b - a) = 2 * x 0 * u + (ell + x 1) * e
  AR : (ell - x 0) * a + (x 0 - 1) * b + (x 0 - x 2) * u + (ell - x 4) * e = 0
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomOwnRowBounds
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
structure FourRegionShiftedRows (x : Coefficients) (a b u e t s ell nu : ℝ) : Prop where
  A : t * b + s * u + ell * (b + u) = nu
  B : t * a + x 0 * u + x 1 * e + ell * (a + u + e) = nu
  R : s * a + x 0 * b - x 2 * u - x 4 * e + ell * (a + b + u + e) = nu
  E : x 1 * b - x 4 * u - x 3 * e + ell * (b + u + e) = nu
theorem FourRegionShiftedRows.ownCountRows {x : Coefficients} {a b u e ell nu : ℝ}
    (h : FourRegionShiftedRows x a b u e 1 (-x 0) ell nu) : OwnCountRows x a b u e ell := by
  constructor
  · nlinarith only [h.A, h.E]
  · nlinarith only [h.A, h.B]
  · nlinarith only [h.A, h.R]
theorem FourRegionShiftedRows.own_E_charge {x : Coefficients} {a b u e ell nu : ℝ}
    (h : FourRegionShiftedRows x a b u e 1 (-x 0) ell nu)
    (hmass : a + b + u + e = 1) :
    (nu - ell) + ell * a = b * x 1 - x 4 * u - x 3 * e := by
  have hm := congrArg (fun z : ℝ => ell * z) hmass
  nlinarith only [h.E, hm]
theorem FourRegionShiftedRows.a_lt_b {x : Coefficients} {a b u e ell nu : ℝ}
    (h : FourRegionShiftedRows x a b u e 1 (-x 0) ell nu)
    (hh : 0 < x 0) (hu : 0 ≤ u) (he : 0 < e)
    (hAR : 0 < ell - x 0) (hBE : 0 < ell + x 1) : a < b := by
  have hell : 0 < ell := by linarith
  have hrow := h.ownCountRows.BA
  have hpos := mul_pos hBE he
  have hnonneg := mul_nonneg hh.le hu
  by_contra hn
  have hprod := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + ell)
    (by linarith : b - a ≤ 0)
  nlinarith only [hrow, hpos, hnonneg, hprod]
theorem linear_gain_nonpos_of_quadratic_budget (L P : ℝ) (hP : 0 ≤ P)
    (hbudget : ∃ eps : ℝ, 0 < eps ∧ ∀ s : ℝ, 0 < s → s ≤ eps →
      s * L - P * s ^ 2 / 2 ≤ 0) : L ≤ 0 := by
  obtain ⟨eps, heps, hbudget⟩ := hbudget
  by_contra h
  have hL : 0 < L := lt_of_not_ge h
  let s := min eps (L / (P + 1))
  have hs : 0 < s := lt_min heps (div_pos hL (by linarith))
  have hseps : s ≤ eps := min_le_left _ _
  have hsmall : s * (P + 1) ≤ L :=
    (le_div_iff₀ (by linarith : 0 < P + 1)).mp (min_le_right _ _)
  have hlinear : 0 < L - P * s / 2 := by nlinarith
  have hgain := mul_pos hs hlinear
  have hmax := hbudget s hs hseps
  nlinarith only [hgain, hmax]
structure CopyGainBudgets (x : Coefficients) (a b ell gamma : ℝ) : Prop where
  RR : ∃ eps : ℝ, 0 < eps ∧ ∀ s : ℝ, 0 < s → s ≤ eps →
    s * (gamma - b * x 2) - x 2 * s ^ 2 / 2 ≤ 0
  EE : ∃ eps : ℝ, 0 < eps ∧ ∀ s : ℝ, 0 < s → s ≤ eps →
    s * (gamma + ell * a - b * x 3) - x 3 * s ^ 2 / 2 ≤ 0
  RE : ∃ eps : ℝ, 0 < eps ∧ ∀ s : ℝ, 0 < s → s ≤ eps →
    s * (gamma + x 0 * a - b * x 4) - x 2 * s ^ 2 / 2 ≤ 0
theorem CopyGainBudgets.penalty_bounds {x : Coefficients} {a b ell gamma : ℝ}
    (h : CopyGainBudgets x a b ell gamma) (hx : x ∈ feasible) :
    gamma ≤ b * x 2 ∧ gamma + ell * a ≤ b * x 3 ∧ gamma + x 0 * a ≤ b * x 4 := by
  have hp := linear_gain_nonpos_of_quadratic_budget _ _ hx.1 h.RR
  have hq := linear_gain_nonpos_of_quadratic_budget _ _ hx.2.1 h.EE
  have hr := linear_gain_nonpos_of_quadratic_budget _ _ hx.1 h.RE
  exact ⟨by linarith, by linarith, by linarith⟩
theorem CopyGainBudgets.strict_penalty_floors {x : Coefficients} {a b ell gamma : ℝ}
    (h : CopyGainBudgets x a b ell gamma) (hx : x ∈ feasible)
    (ha : 0 ≤ a) (hb : 0 < b) (hell : 0 ≤ ell) (hh : 0 ≤ x 0)
    (hbonus : b * (1 - ell) < 2 * gamma) :
    (1 - ell) / 2 < x 2 ∧ (1 - ell) / 2 < x 3 ∧ (1 - ell) / 2 < x 4 := by
  obtain ⟨hp, hq, hr⟩ := h.penalty_bounds hx
  have hq' : gamma ≤ b * x 3 := by nlinarith [mul_nonneg hell ha]
  have hr' : gamma ≤ b * x 4 := by nlinarith [mul_nonneg hh ha]
  have hfloor (z : ℝ) (hz : gamma ≤ b * z) : (1 - ell) / 2 < z := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hb.le
    nlinarith only [hm, hz, hbonus]
  exact ⟨hfloor _ hp, hfloor _ hq', hfloor _ hr'⟩
def filledCountTest (x : Coefficients) (ell : ℝ) : Bool → Bool → ℕ → ℕ → ℝ
  | false, false, k, l => unanchoredTest k l x
  | false, true, k, l => countTest k l x
  | true, false, k, l => -x 0 * k - ell * l + unanchoredTest k l x
  | true, true, k, l => 1 + (x 1 - ell) * l + unanchoredTest k l x
theorem filled_count_tests_of_v_le_ell (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hh : 0 ≤ x 0) (hell : 0 ≤ ell) (hr : 0 ≤ x 4) (hv : x 1 ≤ ell) :
    ∀ A B k l, filledCountTest x ell A B k l ≤ 1 := by
  have hu (k l : ℕ) : unanchoredTest k l x ≤ 0 := by
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      simpa using TightCounts.gap_nonneg 0 k
    have hl : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) := by
      simpa using TightCounts.gap_nonneg 0 l
    have hp := mul_nonneg hx.1 hk
    have hq := mul_nonneg hx.2.1 hl
    have hmix := mul_nonneg (mul_nonneg hr (Nat.cast_nonneg k)) (Nat.cast_nonneg l)
    rw [unanchoredTest_apply]
    nlinarith only [hp, hq, hmix]
  intro A B k l
  cases A <;> cases B
  · exact (hu k l).trans zero_le_one
  · exact hx.2.2.1 k l
  · have hH := mul_nonneg hh (Nat.cast_nonneg k)
    have hE := mul_nonneg hell (Nat.cast_nonneg l)
    change -x 0 * k - ell * l + unanchoredTest k l x ≤ 1
    nlinarith [hu k l]
  · have hchange := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (Nat.cast_nonneg l)
    change 1 + (x 1 - ell) * l + unanchoredTest k l x ≤ 1
    linarith [hu k l]
theorem ell_lt_v_of_forbidden_filled_counts (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hh : 0 ≤ x 0) (hell : 0 ≤ ell) (hr : 0 ≤ x 4)
    (hforbid : ¬∀ A B k l, filledCountTest x ell A B k l ≤ 1) : ell < x 1 := by
  by_contra h
  exact hforbid (filled_count_tests_of_v_le_ell x hx ell hh hell hr (le_of_not_gt h))
theorem neutral_stationary_impossible {x : Coefficients}
    {a b u e ell nu ell' nu' delta : ℝ}
    (ha : 0 < a) (he : 0 < e) (hd : 0 < delta) (hub : u = b)
    (h : FourRegionShiftedRows x a b u e 1 (-x 0) ell nu)
    (h' : FourRegionShiftedRows x a b u e (1 - delta) (-x 0 + delta) ell' nu') : False := by
  have hA := h.A
  have hE := h.E
  have hB := h.B
  have hA' := h'.A
  have hE' := h'.E
  have hB' := h'.B
  rw [hub] at hA hE hB hA' hE' hB'
  have hgap : (ell' - ell) * e = 0 := by nlinarith only [hA, hE, hA', hE']
  have hell : ell' = ell := by
    have hz := (mul_eq_zero.mp hgap).resolve_right (ne_of_gt he)
    linarith only [hz]
  rw [hell] at hA' hB'
  have hnu : nu' = nu := by nlinarith only [hA, hA']
  have hgain := mul_pos ha hd
  nlinarith only [hB, hB', hnu, hgain]
theorem u_lt_b_of_neutral_stationarity {x : Coefficients} {a b u e ell nu : ℝ}
    (hx : x ∈ feasible) (hh : 0 < x 0) (ha : 0 < a) (he : 0 < e) (hub : u ≤ b)
    (h : FourRegionShiftedRows x a b u e 1 (-x 0) ell nu)
    (hneutral : ∀ delta : ℝ, 0 < delta → delta ≤ x 0 → delta ≤ x 2 → u = b →
      ∃ ell' nu', FourRegionShiftedRows x a b u e
        (1 - delta) (-x 0 + delta) ell' nu') : u < b := by
  have hp := p_pos_of_h_pos x hx hh
  by_contra hn
  have heq : u = b := le_antisymm hub (le_of_not_gt hn)
  let delta := min (x 0) (x 2) / 2
  have hd : 0 < delta := half_pos (lt_min hh hp)
  have hdh : delta ≤ x 0 := by
    have hm := min_le_left (x 0) (x 2)
    dsimp only [delta]
    linarith
  have hdp : delta ≤ x 2 := by
    have hm := min_le_right (x 0) (x 2)
    dsimp only [delta]
    linarith
  obtain ⟨ell', nu', h'⟩ := hneutral delta hd hdh hdp heq
  exact neutral_stationary_impossible ha he hd heq h h'
theorem ownCountGuards_of_row_competitors {x : Coefficients} {a b u e ell nu : ℝ}
    (hx : x ∈ feasible) (hh : 0 < x 0) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (he : 0 < e) (hmass : a + b + u + e = 1)
    (hrows : FourRegionShiftedRows x a b u e 1 (-x 0) ell nu)
    (hell : 1 / 2 < ell) (hgamma : 0 < nu - ell)
    (hAR : 0 < ell - x 0) (hRR : 0 < ell - x 2)
    (hEE : 0 < ell - x 3) (hRE : 0 < ell - x 4) (hBE : 0 < ell + x 1)
    (hub : u ≤ b)
    (hneutral : ∀ delta : ℝ, 0 < delta → delta ≤ x 0 → delta ≤ x 2 → u = b →
      ∃ ell' nu', FourRegionShiftedRows x a b u e
        (1 - delta) (-x 0 + delta) ell' nu')
    (hmax : ∀ y ∈ feasible, objective a b u e y ≤ objective a b u e x)
    (hcopy : CopyGainBudgets x a b ell (nu - ell))
    (hbonus : b * (1 - ell) < 2 * (nu - ell))
    (hforbid : ¬∀ A B k l, filledCountTest x ell A B k l ≤ 1) :
    a < b ∧ u < b ∧ OwnCountRows x a b u e ell ∧ OwnCountGuards x ell := by
  have hab := hrows.a_lt_b hh hu he hAR hBE
  have hbu := u_lt_b_of_neutral_stationarity hx hh ha he hub hrows hneutral
  have hell0 : 0 ≤ ell := by linarith
  have hE := hrows.own_E_charge hmass
  obtain ⟨hpos, _⟩ := positive_coefficients_and_contact_of_own_E_row hbu he x hx hh
    ha.le hb.le hu hell0 hgamma hE hmax
  have hv := ell_lt_v_of_forbidden_filled_counts x hx ell hh.le hell0 (hpos 4).le hforbid
  obtain ⟨hp, hq, hr⟩ := hcopy.strict_penalty_floors hx ha.le hb hell0 hh.le hbonus
  have hvone := hx.2.2.1 0 1
  norm_num [countTest_apply] at hvone
  refine ⟨hab, hbu, hrows.ownCountRows, ?_⟩
  exact ⟨hh, hell, by linarith, by linarith, by linarith, by linarith,
    hv, hvone, hp, hq, hr⟩
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomNeutralMove
section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
def neutralBlockCharge (x : Coefficients) (delta : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1 - delta, -x 0 + delta, 0], ![1 - delta, 0, x 0, x 1],
    ![-x 0 + delta, x 0, -x 2, -x 4], ![0, x 1, -x 4, -x 3]]
def neutralCountTest (x : Coefficients) (delta : ℝ) : Bool → Bool → ℕ → ℕ → ℝ
  | false, false, k, l => unanchoredTest k l x
  | false, true, k, l => countTest k l x
  | true, false, k, l => (-x 0 + delta) * k + unanchoredTest k l x
  | true, true, k, l => 1 - delta + delta * k + x 1 * l + unanchoredTest k l x
theorem neutral_block_charge_properties (x : Coefficients) (delta : ℝ) :
    (∀ i j, neutralBlockCharge x delta i j = neutralBlockCharge x delta j i) ∧
      ∀ i j, blockAdjacency i j = false → neutralBlockCharge x delta i j = 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [blockAdjacency, neutralBlockCharge]
theorem neutral_count_tests (x : Coefficients) (hx : x ∈ feasible) (delta : ℝ)
    (hd : 0 ≤ delta) (hdh : delta ≤ x 0) (hdp : delta ≤ x 2) :
    ∀ A B k l, (A = true → l = 0) → neutralCountTest x delta A B k l ≤ 1 := by
  intro A B k l hAE
  cases A <;> cases B
  · exact hx.2.2.2.1 k l
  · exact hx.2.2.1 k l
  · have hl := hAE rfl
    subst l
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      simpa using TightCounts.gap_nonneg 0 k
    have hp := mul_nonneg hx.1 hk
    have hs := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdh) (Nat.cast_nonneg k)
    norm_num [neutralCountTest, unanchoredTest_apply]
    nlinarith only [hp, hs]
  · have hl := hAE rfl
    subst l
    simp only [neutralCountTest, Nat.cast_zero, mul_zero, add_zero]
    by_cases hk0 : k = 0
    · simp [hk0, unanchoredTest_apply]
      exact hd
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hsmall := mul_nonneg (sub_nonneg.mpr hdp) (sub_nonneg.mpr hk1)
      have hbin : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) - 2 * ((k : ℝ) - 1) := by
        by_cases h : k = 1
        · norm_num [h]
        · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
          nlinarith
      have hpen := mul_nonneg hx.1 hbin
      norm_num [unanchoredTest_apply]
      nlinarith only [hsmall, hpen]
theorem neutral_tupleCharge_eq_counts (x : Coefficients) (delta : ℝ)
    {n : ℕ} (v : Fin n → Fin 4) :
    let a : ℝ := PhysicalPrimal.labelCount v 0
    let b : ℝ := PhysicalPrimal.labelCount v 1
    let k : ℝ := PhysicalPrimal.labelCount v 2
    let l : ℝ := PhysicalPrimal.labelCount v 3
    FiniteArity.tupleCharge (neutralBlockCharge x delta) v =
      a * b * (1 - delta) + a * k * (-x 0 + delta) + b * k * x 0 + b * l * x 1 -
        x 2 * k * (k - 1) / 2 - x 3 * l * (l - 1) / 2 - x 4 * k * l := by
  have hterm (i j : Fin n) : (if i = j then 0 else neutralBlockCharge x delta (v i) (v j)) =
      neutralBlockCharge x delta (v i) (v j) -
        if i = j then neutralBlockCharge x delta (v i) (v j) else 0 := by
    by_cases hij : i = j <;> simp [hij]
  change (∑ i, ∑ j, if i = j then 0 else neutralBlockCharge x delta (v i) (v j)) / 2 = _
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [PhysicalPrimal.sum_pairs_by_label,
    PhysicalPrimal.sum_by_label v (fun i => neutralBlockCharge x delta i i)]
  simp [neutralBlockCharge, Fin.sum_univ_succ]
  ring
theorem neutral_tupleCharge_le_one (x : Coefficients) (hx : x ∈ feasible) (delta : ℝ)
    (hd : 0 ≤ delta) (hdh : delta ≤ x 0) (hdp : delta ≤ x 2)
    {n : ℕ} (v : Fin n → Fin 4) (hclique : FiniteArity.TupleClique blockAdjacency v) :
    FiniteArity.tupleCharge (neutralBlockCharge x delta) v ≤ 1 := by
  have ha : PhysicalPrimal.labelCount v 0 ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hclique i j hij
    simp [hi, hj, blockAdjacency] at h
  have hb : PhysicalPrimal.labelCount v 1 ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hclique i j hij
    simp [hi, hj, blockAdjacency] at h
  have hAE : PhysicalPrimal.labelCount v 0 = 1 → PhysicalPrimal.labelCount v 3 = 0 := by
    intro ha
    have hex : ∃ i, v i = 0 := by
      by_contra h
      push Not at h
      simp [PhysicalPrimal.labelCount, h] at ha
    obtain ⟨i, hi⟩ := hex
    have hnot (j : Fin n) : v j ≠ 3 := by
      intro hj
      have hij : i ≠ j := fun h => by simp [h, hj] at hi
      have h := hclique i j hij
      simp [hi, hj, blockAdjacency] at h
    simp [PhysicalPrimal.labelCount, hnot]
  have hcharge := neutral_tupleCharge_eq_counts x delta v
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha | ha
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · have ht := neutral_count_tests x hx delta hd hdh hdp false false
        (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3) (by simp)
      rw [ha, hb] at hcharge
      simp only [neutralCountTest, unanchoredTest_apply] at ht
      simp only [Nat.cast_zero, zero_mul, zero_sub, mul_zero, zero_add] at hcharge
      nlinarith only [hcharge, ht]
    · have ht := neutral_count_tests x hx delta hd hdh hdp false true
        (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3) (by simp)
      rw [ha, hb] at hcharge
      simp only [neutralCountTest, countTest_apply] at ht
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at hcharge
      nlinarith only [hcharge, ht]
  · have hl := hAE ha
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · have ht := neutral_count_tests x hx delta hd hdh hdp true false
        (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3) (by intro _; exact hl)
      rw [ha, hb] at hcharge
      rw [hl] at ht hcharge
      simp only [neutralCountTest, unanchoredTest_apply] at ht
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_sub, mul_zero, one_mul] at hcharge
      nlinarith only [hcharge, ht]
    · have ht := neutral_count_tests x hx delta hd hdh hdp true true
        (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3) (by intro _; exact hl)
      rw [ha, hb] at hcharge
      rw [hl] at ht hcharge
      simp only [neutralCountTest, unanchoredTest_apply] at ht
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_sub, mul_zero, one_mul, mul_one]
        at hcharge
      nlinarith only [hcharge, ht]
theorem neutral_full_scalar_tests (x : Coefficients) (hx : x ∈ feasible) (delta : ℝ)
    (hd : 0 ≤ delta) (hdh : delta ≤ x 0) (hdp : delta ≤ x 2)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 4) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => neutralBlockCharge x delta (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv =>
    neutral_tupleCharge_le_one x hx delta hd hdh hdp (fun i => label (v i)) hv)
theorem neutral_weighted_objective (x : Coefficients) (delta a b u e : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      (![a, b, u, e] i) * (![a, b, u, e] j) * neutralBlockCharge x delta i j) / 2 =
      objective a b u e x + a * (u - b) * delta := by
  simp [neutralBlockCharge, Fin.sum_univ_succ, objective_apply]
  ring
theorem neutral_physicalObjective {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (label : Ω → Fin 4) (hlabel : Measurable label)
    (x : Coefficients) (delta : ℝ) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let u := μ.real (label ⁻¹' {2})
    let e := μ.real (label ⁻¹' {3})
    FiniteCappedSamplingCost.physicalObjective μ
      (fun z w => neutralBlockCharge x delta (label z) (label w)) =
        objective a b u e x + a * (u - b) * delta := by
  let q : Ω × Ω → Fin 4 × Fin 4 := fun p => (label p.1, label p.2)
  have hq : Measurable q := (hlabel.comp measurable_fst).prodMk
    (hlabel.comp measurable_snd)
  have heq : (fun p : Ω × Ω => neutralBlockCharge x delta (label p.1) (label p.2)) =
      fun p => ∑ ij : Fin 4 × Fin 4,
        (q ⁻¹' {ij}).indicator (fun _ => neutralBlockCharge x delta ij.1 ij.2) p := by
    funext p
    simp [q, Set.indicator_apply]
  have hi : (∫ p : Ω × Ω, neutralBlockCharge x delta (label p.1) (label p.2) ∂μ.prod μ) =
      ∑ i : Fin 4, ∑ j : Fin 4, μ.real (label ⁻¹' {i}) * μ.real (label ⁻¹' {j}) *
        neutralBlockCharge x delta i j := by
    rw [heq, integral_finsetSum Finset.univ (fun ij _ =>
      (integrable_const (neutralBlockCharge x delta ij.1 ij.2)).indicator
        (hq (measurableSet_singleton ij)))]
    simp_rw [integral_indicator (hq (measurableSet_singleton _)), setIntegral_const,
      smul_eq_mul]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hpre : q ⁻¹' {(i, j)} = (label ⁻¹' {i}) ×ˢ (label ⁻¹' {j}) := by
      ext p
      simp [q]
    rw [hpre, measureReal_prod_prod]
  have hm : (fun i : Fin 4 => μ.real (label ⁻¹' {i})) =
      ![μ.real (label ⁻¹' {0}), μ.real (label ⁻¹' {1}),
        μ.real (label ⁻¹' {2}), μ.real (label ⁻¹' {3})] := by
    funext i
    fin_cases i <;> rfl
  change (∫ p : Ω × Ω, neutralBlockCharge x delta (label p.1) (label p.2) ∂μ.prod μ) / 2 = _
  rw [hi]
  have hw := neutral_weighted_objective x delta (μ.real (label ⁻¹' {0}))
    (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3}))
  rw [← hm] at hw
  exact hw
theorem neutral_shifted_rows_iff (x : Coefficients) (delta a b u e ell nu : ℝ) :
    (∀ i : Fin 4, (∑ j : Fin 4, (![a, b, u, e] j) *
      (neutralBlockCharge x delta i j + ell * (if blockAdjacency i j = true then 1 else 0))) = nu) ↔
      FourRegionShiftedRows x a b u e (1 - delta) (-x 0 + delta) ell nu := by
  constructor
  · intro h
    constructor
    · have hi := h 0
      norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail] at hi
      nlinarith only [hi]
    · have hi := h 1
      norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail] at hi
      nlinarith only [hi]
    · have hi := h 2
      norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail] at hi
      nlinarith only [hi]
    · have hi := h 3
      norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail] at hi
      nlinarith only [hi]
  · intro h i
    fin_cases i
    · norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail]
      nlinarith only [h.A]
    · norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail]
      nlinarith only [h.B]
    · norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail]
      nlinarith only [h.R]
    · norm_num [neutralBlockCharge, blockAdjacency, Fin.sum_univ_succ,
        Matrix.vecHead, Matrix.vecTail]
      nlinarith only [h.E]
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomPhysicalStationarity
section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integral_four_label_row (label : Ω → Fin 4) (hlabel : Measurable label)
    (f : Fin 4 → ℝ) :
    (∫ z, f (label z) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have heq : (fun z => f (label z)) =
      fun z => ∑ i : Fin 4, (label ⁻¹' {i}).indicator (fun _ => f i) z := by
    funext z
    simp [Set.indicator_apply]
  rw [heq, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
theorem four_fiber_masses_sum_one (label : Ω → Fin 4) (hlabel : Measurable label) :
    μ.real (label ⁻¹' {0}) + μ.real (label ⁻¹' {1}) +
      μ.real (label ⁻¹' {2}) + μ.real (label ⁻¹' {3}) = 1 := by
  have h := integral_four_label_row (μ := μ) label hlabel (fun _ => (1 : ℝ))
  simpa [Fin.sum_univ_succ, add_assoc] using h.symm
theorem finite_weighted_rows_of_stationary (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (K : Fin 4 → Fin 4 → ℝ) (nu : ℝ)
    (hrow : ∀ᵐ z ∂μ, (∫ w, K (label z) (label w) ∂μ) = nu) :
    ∀ i, (∑ j, μ.real (label ⁻¹' {j}) * K i j) = nu := by
  intro i
  obtain ⟨z, hz, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae hrow)
  change label z = i at hz
  rw [hz] at hgood
  exact (integral_four_label_row label hlabel (K i)).symm.trans hgood
theorem finite_shifted_rows_of_fullStationaryClass
    {V : Model Ω μ} {m d c : ℝ} (hV : FullStationaryClass d c V m)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (Y : Fin 4 → Fin 4 → ℝ)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = Y (label p.1) (label p.2)) :
    ∀ i, (∑ j, μ.real (label ⁻¹' {j}) *
      (Y i j - m * (if blockAdjacency i j = true then 1 else 0))) = 2 * (c - m * d) := by
  apply finite_weighted_rows_of_stationary label hlabel hpositive
    (fun i j => Y i j - m * (if blockAdjacency i j = true then 1 else 0))
  filter_upwards [hV.stationary] with z hz
  convert hz using 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun w => by
    change Y (label z) (label w) - m *
      (if blockAdjacency (label z) (label w) = true then 1 else 0) = shiftedMoment V m (z, w)
    rw [shiftedMoment_eq, (hmom (z, w)).1, (hmom (z, w)).2])
theorem fourRegionShiftedRows_of_neutral_stationary
    {V : Model Ω μ} {m d c : ℝ} (hV : FullStationaryClass d c V m)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (delta : ℝ)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = neutralBlockCharge x delta (label p.1) (label p.2)) :
    FourRegionShiftedRows x (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3}))
      (1 - delta) (-x 0 + delta) (-m) (2 * (c - m * d)) := by
  have hrows := finite_shifted_rows_of_fullStationaryClass hV label hlabel hpositive
    (neutralBlockCharge x delta) hmom
  apply (neutral_shifted_rows_iff x delta _ _ _ _ (-m) (2 * (c - m * d))).mp
  intro i
  have hi := hrows i
  have hm : (fun j : Fin 4 => μ.real (label ⁻¹' {j})) =
      ![μ.real (label ⁻¹' {0}), μ.real (label ⁻¹' {1}),
        μ.real (label ⁻¹' {2}), μ.real (label ⁻¹' {3})] := by
    funext j
    fin_cases j <;> rfl
  rw [← hm]
  simpa only [neg_mul, sub_eq_add_neg] using hi
theorem fourRegionShiftedRows_of_block_stationary
    {V : Model Ω μ} {m d c : ℝ} (hV : FullStationaryClass d c V m)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    FourRegionShiftedRows x (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) 1 (-x 0) (-m) (2 * (c - m * d)) := by
  have hzero : neutralBlockCharge x 0 = blockCharge x := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [neutralBlockCharge, blockCharge]
  have hmom0 : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = neutralBlockCharge x 0 (label p.1) (label p.2) := by
    simpa only [hzero] using hmom
  simpa only [sub_zero, add_zero] using
    fourRegionShiftedRows_of_neutral_stationary hV label hlabel hpositive x 0 hmom0
private theorem pair_property_of_positive_labels (label : Ω → Fin 4)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (P : Fin 4 → Fin 4 → Prop)
    (hP : ∀ᵐ p ∂μ.prod μ, P (label p.1) (label p.2)) : ∀ i j, P i j := by
  intro i j
  obtain ⟨z, hz, hpz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hP))
  obtain ⟨w, hw, hpw⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive j).ne' (ae_restrict_of_ae hpz)
  exact hz ▸ hw ▸ hpw
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem strict_present_block_floors_of_fullStationaryClass
    {V : Model Ω μ} {m d c : ℝ} (hV : FullStationaryClass d c V m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (Y : Fin 4 → Fin 4 → ℝ)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = Y (label p.1) (label p.2)) :
    ∀ i j, blockAdjacency i j = true → 0 < Y i j - m := by
  apply pair_property_of_positive_labels label hpositive
    (fun i j => blockAdjacency i j = true → 0 < Y i j - m)
  filter_upwards [(hV.strict_gap_structure hd hgap).strict_support] with p hp hG
  have hm := hmom p
  have hshift : 0 < shiftedMoment V m p := by
    by_contra h
    simp only [hm.1, hG, ite_true, h, ite_false] at hp
    norm_num at hp
  rw [shiftedMoment_eq, hm.1, hm.2, hG] at hshift
  simpa only [ite_true, mul_one] using hshift
theorem own_block_present_floors
    {V : Model Ω μ} {m d c : ℝ} (hV : FullStationaryClass d c V m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    x 0 < -m ∧ x 2 < -m ∧ x 3 < -m ∧ x 4 < -m ∧ 0 < -m + x 1 ∧
      0 < 2 * (c - m * d) + m := by
  have hf := strict_present_block_floors_of_fullStationaryClass hV hd hgap label hpositive
    (blockCharge x) hmom
  have hAR := hf 0 2 rfl
  have hRR := hf 2 2 rfl
  have hEE := hf 3 3 rfl
  have hRE := hf 2 3 rfl
  have hBE := hf 1 3 rfl
  norm_num [blockCharge, Matrix.vecHead, Matrix.vecTail] at hAR hRR hEE hRE hBE
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    (hV.strict_gap_structure hd hgap).gamma_pos⟩
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomNeutralStationarity
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.TwoAtomCountGate
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem exists_neutral_own_rows (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2))
    (delta : ℝ) (hdelta : 0 ≤ delta) (hdh : delta ≤ x 0) (hdp : delta ≤ x 2)
    (hub : μ.real (label ⁻¹' {2}) = μ.real (label ⁻¹' {1})) :
    ∃ ell nu, FourRegionShiftedRows x
      (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3}))
      (1 - delta) (-x 0 + delta) ell nu := by
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hcost : FiniteCappedSamplingCost.physicalObjective μ
      (fun z w => neutralBlockCharge x delta (label z) (label w)) = CappedModel.objective W := by
    have hgain : μ.real (label ⁻¹' {0}) *
        (μ.real (label ⁻¹' {2}) - μ.real (label ⁻¹' {1})) * delta = 0 := by rw [hub]; ring
    rw [neutral_physicalObjective label hlabel x delta, hgain, add_zero]
    rw [← block_physicalObjective (μ := μ) label hlabel x]
    unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
  obtain ⟨hGsym, _, _⟩ := block_charge_properties x
  obtain ⟨hysym, hyzero⟩ := neutral_block_charge_properties x delta
  obtain ⟨V, m', hV, hmomV, _, _⟩ :=
    exists_finite_block_fullStationaryClass_of_full_scalar_optimum W hW.full hopt hphysical
      (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive blockAdjacency hGsym (blockCharge x) (neutralBlockCharge x delta)
      (Eventually.of_forall hmom) hysym hyzero
      (neutral_full_scalar_tests x hx delta hdelta hdh hdp μ label) hcost
  have hV' : FullStationaryClass d c V m' := by
    rwa [hW.density_eq, hW.objective_eq] at hV
  exact ⟨-m', 2 * (c - m' * d),
    fourRegionShiftedRows_of_neutral_stationary hV' label hlabel hpositive x delta hmomV⟩
theorem u_lt_b_of_fullStationaryClass (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hh : 0 < x 0)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2))
    (hub : μ.real (label ⁻¹' {2}) ≤ μ.real (label ⁻¹' {1})) :
    μ.real (label ⁻¹' {2}) < μ.real (label ⁻¹' {1}) := by
  have hrows := fourRegionShiftedRows_of_block_stationary hW label hlabel hpositive x hmom
  have ha : 0 < μ.real (label ⁻¹' {0}) :=
    ENNReal.toReal_pos (hpositive 0).ne' (measure_ne_top _ _)
  have he : 0 < μ.real (label ⁻¹' {3}) :=
    ENNReal.toReal_pos (hpositive 3).ne' (measure_ne_top _ _)
  apply u_lt_b_of_neutral_stationarity hx hh ha he hub hrows
  intro delta hdelta hdh hdp heq
  exact exists_neutral_own_rows hW hd hgap hphysical label hlabel hpositive x hx hmom
    delta hdelta.le hdh hdp heq
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomSmoothWParameters
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.TwoAtomCountGate
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem smoothW_own_parameters (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → CappedModel.objective V - benchmark (density V) ≤
        CappedModel.objective W - benchmark (density W))
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hgraph : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) :
    -m ∈ Ioo (1 / 2 : ℝ) (2 / 3) ∧ 0 < 2 * (c - m * d) + m ∧
      μ.real (label ⁻¹' {1}) < 1 / 2 ∧
      μ.real (label ⁻¹' {1}) * (1 + m) < 2 * (2 * (c - m * d) + m) := by
  obtain ⟨_, _, hell, hdelta, hgamma, hmissing⟩ :=
    hW.smoothW_contact_parameters hd hgap he hactive hglobal
  have hdensity : density W = FiniteCappedSamplingCost.physicalDensity μ
      (fun a b => blockAdjacency (label a) (label b)) := by
    unfold density FiniteCappedSamplingCost.physicalDensity
    congr 1
    exact integral_congr_ae hgraph
  have hformula := block_physicalDensity (μ := μ) label hlabel
  rw [← hdensity, hW.density_eq] at hformula
  have ha : 0 ≤ μ.real (label ⁻¹' {0}) := measureReal_nonneg
  have hb : 0 ≤ μ.real (label ⁻¹' {1}) := measureReal_nonneg
  have hE : 0 ≤ μ.real (label ⁻¹' {3}) := measureReal_nonneg
  have hAE := mul_nonneg ha hE
  have hbhalf : μ.real (label ⁻¹' {1}) < 1 / 2 := by
    by_contra h
    have hlarge : 1 / 2 ≤ μ.real (label ⁻¹' {1}) := le_of_not_gt h
    nlinarith only [hformula, hmissing, hlarge, hAE,
      sq_nonneg (μ.real (label ⁻¹' {0}))]
  have hproduct := mul_nonneg (sub_nonneg.mpr hbhalf.le)
    (show 0 ≤ 1 + m by linarith [hell.2])
  refine ⟨hell, by linarith, hbhalf, ?_⟩
  nlinarith only [hproduct, hdelta, hgamma]
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomPhysicalCopyBudgets
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel
private theorem integral_labels {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [Fintype ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (q : Ω → ι) (hq : Measurable q) (f : ι → ℝ) :
    (∫ z, f (q z) ∂μ) = ∑ i, μ.real (q ⁻¹' {i}) * f i := by
  have he : (fun z => f (q z)) =
      fun z => ∑ i, (q ⁻¹' {i}).indicator (fun _ => f i) z := by
    funext z
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hq (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hq (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem block_property_of_ae {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (q : Ω → ι)
    (hpositive : ∀ i, 0 < μ (q ⁻¹' {i})) (P : ι → ι → Prop)
    (hP : ∀ᵐ p ∂μ.prod μ, P (q p.1) (q p.2)) : ∀ i j, P i j := by
  intro i j
  obtain ⟨x, hx, hpx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hP))
  obtain ⟨z, hz, hpz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive j).ne' (ae_restrict_of_ae hpx)
  exact hx ▸ hz ▸ hpz
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.twoAtom_copy_gain_budgets
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q : Ω → Fin 4) (hq : Measurable q) (hpositive : ∀ i, 0 < μ (q ⁻¹' {i}))
    (x : TwoAtomCountGate.Coefficients) (hx : x ∈ TwoAtomCountGate.feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if TwoAtomCountGate.blockAdjacency (q p.1) (q p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = TwoAtomCountGate.blockCharge x (q p.1) (q p.2))
    (hbody : ∀ᵐ p ∂μ.prod μ,
      q p.1 ≠ 1 → q p.2 ≠ 1 → chargeKernel W p.1 p.2 ≤ 0) :
    TwoAtomCountGate.CopyGainBudgets x (μ.real (q ⁻¹' {0})) (μ.real (q ⁻¹' {1}))
      (-m) (2 * (c - m * d) + m) := by
  let G := TwoAtomCountGate.blockAdjacency
  let C := TwoAtomCountGate.blockCharge x
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := q ⁻¹' {1}
  let mass (i : Fin 4) := μ.real (q ⁻¹' {i})
  let ν := 2 * (c - m * d)
  let gamma := ν + m
  let rY (i j k : Fin 4) : ℝ :=
    if (G i k && G j k) = true then C i k + C j k + C i j * (if k = 1 then 1 else 0)
    else 0
  let rA (i j k : Fin 4) : ℝ := if (G i k && G j k) = true then 1 else 0
  have hI : MeasurableSet I := hq (measurableSet_singleton 1)
  have hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I →
      adjacencyKernel W p.1 p.2 = 0 := by
    exact Eventually.of_forall (fun p hi hj => by
      change q p.1 = 1 at hi
      change q p.2 = 1 at hj
      change W.moment CappedColor.adjacency p = 0
      simp [hmom p, hi, hj, TwoAtomCountGate.blockAdjacency])
  have hcopy := hW.ae_covered_copy_shifted_row_le_stationary hd hgap I hI hind hbody
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hrep : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = G (q p.1) (q p.2) ∧ Y p.1 p.2 = C (q p.1) (q p.2) := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hs,
      PhysicalRepresentative.charge_ae_eq W m hs] with p ha hy
    have he := ha.symm.trans (hmom p).1
    change (if A p.1 p.2 = true then (1 : ℝ) else 0) =
      (if G (q p.1) (q p.2) = true then 1 else 0) at he
    constructor
    · cases hA : A p.1 p.2 <;> cases hG : G (q p.1) (q p.2) <;> simp_all
    · exact hy.trans (hmom p).2
  have hsections := Measure.ae_ae_of_ae_prod hrep
  have hpair : ∀ᵐ p ∂μ.prod μ,
      q p.1 ≠ 1 → q p.2 ≠ 1 → G (q p.1) (q p.2) = true →
      (∑ k, mass k * rY (q p.1) (q p.2) k) -
        m * (∑ k, mass k * rA (q p.1) (q p.2) k) ≤ ν := by
    filter_upwards [hcopy, hrep, Measure.quasiMeasurePreserving_fst.ae hsections,
      Measure.quasiMeasurePreserving_snd.ae hsections] with p hp he hx hy hpx hpy hG
    have h := hp hpx hpy (he.1.trans hG)
    have hrowY : IndependentAtomCopy.rowCharge A Y I p.1 p.2 =ᵐ[μ]
        fun z => rY (q p.1) (q p.2) (q z) := by
      filter_upwards [hx, hy] with z hx hy
      change (if (A p.1 z && A p.2 z) = true then
        Y p.1 z + Y p.2 z + Y p.1 p.2 * I.indicator (fun _ => 1) z else 0) = _
      rw [hx.1, hy.1, hx.2, hy.2, he.2]
      by_cases hz : q z = 1 <;> simp [rY, I, hz]
    have hrowA : IndependentAtomCopy.rowAdjacency A p.1 p.2 =ᵐ[μ]
        fun z => rA (q p.1) (q p.2) (q z) := by
      filter_upwards [hx, hy] with z hx hy
      change (if (A p.1 z && A p.2 z) = true then (1 : ℝ) else 0) = _
      rw [hx.1, hy.1]
    change (∫ z, IndependentAtomCopy.rowCharge A Y I p.1 p.2 z ∂μ) -
      m * (∫ z, IndependentAtomCopy.rowAdjacency A p.1 p.2 z ∂μ) ≤ ν at h
    rw [integral_congr_ae hrowY, integral_congr_ae hrowA,
      integral_labels q hq (rY (q p.1) (q p.2)),
      integral_labels q hq (rA (q p.1) (q p.2))] at h
    exact h
  have hblocks := block_property_of_ae q hpositive
    (fun i j => i ≠ 1 → j ≠ 1 → G i j = true →
      (∑ k, mass k * rY i j k) - m * (∑ k, mass k * rA i j k) ≤ ν) hpair
  have hRR := hblocks 2 2 (by decide) (by decide) (by decide)
  have hEE := hblocks 3 3 (by decide) (by decide) (by decide)
  have hRE := hblocks 2 3 (by decide) (by decide) (by decide)
  have hown (i : Fin 4) :
      (∑ k, mass k * (C i k - m * (if G i k = true then 1 else 0))) = ν := by
    obtain ⟨z, hz, hstat⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hpositive i).ne' (ae_restrict_of_ae hW.stationary)
    have hqz : q z = i := hz
    have heq : (∫ w, shiftedKernel W m z w ∂μ) =
        ∫ w, C i (q w) - m * (if G i (q w) = true then 1 else 0) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w => by
        rw [shiftedKernel, shiftedMoment_eq, (hmom (z, w)).1, (hmom (z, w)).2, hqz])
    rw [heq, integral_labels q hq (fun k => C i k - m * (if G i k = true then 1 else 0))]
      at hstat
    exact hstat
  have hR := hown 2
  have hE := hown 3
  have hmass : mass 0 + mass 1 + mass 2 + mass 3 = 1 := by
    have h := integral_labels (μ := μ) q hq (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, mass, add_assoc] using h.symm
  have hMmass := congrArg (fun v : ℝ => m * v) hmass
  simp [rY, rA, G, C, TwoAtomCountGate.blockAdjacency, TwoAtomCountGate.blockCharge,
    Fin.sum_univ_succ] at hRR hEE hRE hR hE
  have hLRR : gamma - mass 1 * x 2 ≤ 0 := by
    dsimp only [gamma]
    nlinarith only [hRR, hR, hMmass]
  have hLEE : gamma - m * mass 0 - mass 1 * x 3 ≤ 0 := by
    dsimp only [gamma]
    nlinarith only [hEE, hE, hMmass]
  have hLRE : gamma + x 0 * mass 0 - mass 1 * x 4 ≤ 0 := by
    dsimp only [gamma]
    nlinarith only [hRE, hR, hE, hMmass]
  constructor
  · refine ⟨1, by norm_num, ?_⟩
    intro s hs _
    have hl := mul_nonpos_of_nonneg_of_nonpos hs.le hLRR
    have hq := mul_nonneg hx.1 (sq_nonneg s)
    change s * (gamma - mass 1 * x 2) - x 2 * s ^ 2 / 2 ≤ 0
    nlinarith only [hl, hq]
  · refine ⟨1, by norm_num, ?_⟩
    intro s hs _
    have hl := mul_nonpos_of_nonneg_of_nonpos hs.le hLEE
    have hq := mul_nonneg hx.2.1 (sq_nonneg s)
    change s * (gamma + -m * mass 0 - mass 1 * x 3) - x 3 * s ^ 2 / 2 ≤ 0
    nlinarith only [hl, hq]
  · refine ⟨1, by norm_num, ?_⟩
    intro s hs _
    have hl := mul_nonpos_of_nonneg_of_nonpos hs.le hLRE
    have hq := mul_nonneg hx.1 (sq_nonneg s)
    change s * (gamma + x 0 * mass 0 - mass 1 * x 4) - x 2 * s ^ 2 / 2 ≤ 0
    nlinarith only [hl, hq]
end Erdos1017.CappedModel
end
end
-- TwoAtomEStarCompletion
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.TwoAtomCountGate
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem v_gt_ell_of_fullStationaryClass (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpos : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : ∀ i, 0 ≤ x i)
    (V : CappedModel.Model Ω μ) {d c m : ℝ} (hV : CappedModel.FullStationaryClass d c V m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p = (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) : -m < x 1 := by
  let R := label ⁻¹' {1}
  let C := label ⁻¹' {0}
  let F := label ⁻¹' {3}
  have hRC : Disjoint R C := by
    apply Set.disjoint_left.mpr
    intro z hzR hzC
    change label z = 1 at hzR
    change label z = 0 at hzC
    omega
  have hRF : Disjoint R F := by
    apply Set.disjoint_left.mpr
    intro z hzR hzF
    change label z = 1 at hzR
    change label z = 3 at hzF
    omega
  have hCF : Disjoint C F := by
    apply Set.disjoint_left.mpr
    intro z hzC hzF
    change label z = 0 at hzC
    change label z = 3 at hzF
    omega
  have hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → CappedModel.adjacencyKernel V p.1 p.2 = 0 := by
    filter_upwards with p hp hq
    change V.moment CappedColor.adjacency p = 0
    change label p.1 = 1 at hp
    change label p.2 = 1 at hq
    rw [(hmom p).1, hp, hq]
    norm_num [blockAdjacency]
  have hcross : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ F → CappedModel.adjacencyKernel V p.1 p.2 = 0 := by
    filter_upwards with p hp hq
    change V.moment CappedColor.adjacency p = 0
    change label p.1 = 0 at hp
    change label p.2 = 3 at hq
    rw [(hmom p).1, hp, hq]
    norm_num [blockAdjacency]
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → CappedModel.chargeKernel V p.1 p.2 ≤ 0 := by
    filter_upwards with p hp hq
    change label p.1 ≠ 1 at hp
    change label p.2 ≠ 1 at hq
    change V.moment CappedColor.charge p ≤ 0
    rw [(hmom p).2]
    have hi : label p.1 = 0 ∨ label p.1 = 2 ∨ label p.1 = 3 := by omega
    have hj : label p.2 = 0 ∨ label p.2 = 2 ∨ label p.2 = 3 := by omega
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      simp [blockCharge, hi, hj, hx]
  have hconstant : ∀ᵐ p ∂μ.prod μ, p.1 ∈ F → p.2 ∈ R → CappedModel.chargeKernel V p.1 p.2 = x 1 := by
    filter_upwards with p hp hq
    change label p.1 = 3 at hp
    change label p.2 = 1 at hq
    change V.moment CappedColor.charge p = x 1
    rw [(hmom p).2, hp, hq]
    norm_num [blockCharge]
  exact CappedModel.cross_root_charge_gt_of_constant V hV hd hgap R C F
    (hlabel (measurableSet_singleton 0)) (hlabel (measurableSet_singleton 3))
    (hpos 0) (hpos 3) hRC hRF hCF hroot hcross hbody hconstant
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomLowSlopeGate
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem IntegerFamily.q_ge_two_thirds {x : Coefficients} (F : IntegerFamily x) :
    2 / 3 ≤ x 3 := by
  have hj : (3 : ℝ) ≤ F.index := by exact_mod_cast F.index_ge_three
  have hJ : (12 : ℝ) ≤ (F.index : ℝ) * ((F.index : ℝ) + 1) := by nlinarith
  have hJ0 : 0 < (F.index : ℝ) * ((F.index : ℝ) + 1) := by linarith
  have hfrac : 4 / ((F.index : ℝ) * ((F.index : ℝ) + 1)) ≤ (1 / 3 : ℝ) :=
    (div_le_iff₀ hJ0).mpr (by nlinarith)
  rw [F.q_eq]
  linarith
theorem IntegerFamily.not_own_ell_le_two_thirds {x : Coefficients} (F : IntegerFamily x)
    {ell : ℝ} (hg : OwnCountGuards x ell) (hell : ell ≤ 2 / 3) : False := by
  have hq := F.q_ge_two_thirds
  linarith [hg.q_lt_ell]
theorem no_optimal_face_with_own_ell_le_two_thirds {a b u e V : ℝ}
    (hab : a < b) (hb : 0 < b) (hu : 0 < u) (he : 0 < e) (hbu : u < b)
    (hentry : ∃ x ∈ optimalFace a b u e V, 0 < x 0)
    (hmax : ∀ x ∈ feasible, objective a b u e x ≤ V)
    (hown : ∀ x ∈ optimalFace a b u e V, 0 < x 0 →
      ∃ ell, OwnCountGuards x ell ∧ ell ≤ 2 / 3) : False := by
  obtain ⟨x, hx, hobj, hH, _, _, hfamily⟩ := exists_h_maximizing_integer_family
    hab hb hu he hbu hentry hmax (fun x hx hh => by
      obtain ⟨ell, hg, _⟩ := hown x hx hh
      exact ⟨ell, hg⟩)
  obtain ⟨x₀, hx₀, hh₀⟩ := hentry
  have hh : 0 < x 0 := hh₀.trans_le (hH x₀ hx₀)
  obtain ⟨ell, hg, hell⟩ := hown x ⟨hx.1, hobj⟩ hh
  obtain ⟨F⟩ := hfamily
  exact F.not_own_ell_le_two_thirds hg hell
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomSmoothWGate
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.TwoAtomCountGate
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem no_smoothW_four_region (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hepsilon : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → CappedModel.objective V - benchmark (density V) ≤
        CappedModel.objective W - benchmark (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (x₀ : Coefficients) (hx₀ : x₀ ∈ feasible) (hh₀ : 0 < x₀ 0)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x₀ (label p.1) (label p.2))
    (hweak : μ.real (label ⁻¹' {2}) ≤ μ.real (label ⁻¹' {1})) : False := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let u := μ.real (label ⁻¹' {2})
  let e := μ.real (label ⁻¹' {3})
  have hmass : a + b + u + e = 1 := four_fiber_masses_sum_one label hlabel
  have hpos (i : Fin 4) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have ha : 0 < a := hpos 0
  have hb : 0 < b := hpos 1
  have hu : 0 < u := hpos 2
  have he : 0 < e := hpos 3
  have hrows₀ := fourRegionShiftedRows_of_block_stationary hW label hlabel hpositive x₀ hmom
  obtain ⟨hhfloor, _, _, _, hBE, _⟩ := own_block_present_floors hW hd hgap label hpositive x₀ hmom
  have hab : a < b := hrows₀.a_lt_b hh₀ hu.le he (by linarith) hBE
  have hbu : u < b := u_lt_b_of_fullStationaryClass hW hd hgap hphysical
    label hlabel hpositive x₀ hx₀ hh₀ hmom hweak
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmax (x : Coefficients) (hx : x ∈ feasible) : objective a b u e x ≤ c := by
    have h := block_objective_le_full_optimum W hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) x hx
    rwa [hW.objective_eq] at h
  have hvalue : objective a b u e x₀ = c := by
    rw [← block_physicalObjective (μ := μ) label hlabel x₀, ← hW.objective_eq]
    unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
  apply no_optimal_face_with_own_ell_le_two_thirds hab hb hu he hbu
    ⟨x₀, ⟨hx₀, hvalue⟩, hh₀⟩ hmax
  intro x hx hh
  obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
    hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
    label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
    (by simpa only [hW.objective_eq] using hx.2)
  have hV' : FullStationaryClass d c V m' := by
    rwa [hW.density_eq, hW.objective_eq] at hV
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → CappedModel.objective T - benchmark (density T) ≤
        CappedModel.objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV'.objective_eq, hV'.density_eq] using
      hglobal ν T hT
  obtain ⟨hell, hgamma, _, hbonus⟩ := smoothW_own_parameters hV' hd hgap
    hepsilon hactive hglobalV label hlabel (Eventually.of_forall (fun p => (hmomV p).1))
  have hrows := fourRegionShiftedRows_of_block_stationary hV' label hlabel hpositive x hmomV
  obtain ⟨hAR, hRR, hEE, hRE, _, _⟩ := own_block_present_floors hV' hd hgap label hpositive x hmomV
  have hrowE := hrows.own_E_charge hmass
  have hrowE' : (2 * (c - m' * d) + m') + -m' * a = b * x 1 - x 4 * u - x 3 * e := by
    convert hrowE using 1
    ring
  have hmax' (y : Coefficients) (hy : y ∈ feasible) :
      objective a b u e y ≤ objective a b u e x := by
    rw [hx.2]
    exact hmax y hy
  obtain ⟨hcoeff, _⟩ := positive_coefficients_and_contact_of_own_E_row hbu he x hx.1 hh
    ha.le hb.le hu.le (by linarith [hell.1]) hgamma hrowE' hmax'
  have hv := v_gt_ell_of_fullStationaryClass label hlabel hpositive x
    (fun i => (hcoeff i).le) V hV' hd hgap hmomV
  have hbody : ∀ᵐ p ∂μ.prod μ, label p.1 ≠ 1 → label p.2 ≠ 1 →
      chargeKernel V p.1 p.2 ≤ 0 := by
    apply Eventually.of_forall
    intro p hp hq
    change V.moment CappedColor.charge p ≤ 0
    rw [(hmomV p).2]
    have hi : label p.1 = 0 ∨ label p.1 = 2 ∨ label p.1 = 3 := by omega
    have hj : label p.2 = 0 ∨ label p.2 = 2 ∨ label p.2 = 3 := by omega
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      simp [blockCharge, hi, hj, (hcoeff _).le]
  have hcopy := hV'.twoAtom_copy_gain_budgets hd hgap label hlabel hpositive x hx.1 hmomV hbody
  obtain ⟨hp, hq, hr⟩ := hcopy.strict_penalty_floors hx.1 ha.le hb
    (by linarith [hell.1]) hh.le (by simpa only [sub_neg_eq_add] using hbonus)
  have hvone := hx.1.2.2.1 0 1
  norm_num [countTest_apply] at hvone
  refine ⟨-m', ?_, hell.2.le⟩
  exact ⟨hh, hell.1, hAR, hRR, hEE, hRE, hv, hvone, hp, hq, hr⟩
end Erdos1017.TwoAtomCountGate
end
end
-- SelectedCoveredPhysicalCounts
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem UniversalPhysicalPrimal.ae_tight_covered_average
    {S : SelectedHighLowStructure W m} {r : S.I} {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (a : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, PhysicalPrimal.charge
      (Function.uncurry (ConditionalAveraging.charge (μ := μ)
        (S.coveredLabel a) (chargeKernel W))) v = 1 := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hgraph : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) := by
    filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs] with p hg hp
    change W.moment CappedColor.adjacency p = _ at hg
    have he := hp.symm.trans hg
    cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
      cases hH : S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) <;>
      simp_all [A]
  have hcost : PhysicalPrimal.cost P.laws = (∫ p, Y p.1 p.2 ∂μ.prod μ) / 2 := by
    rw [P.cost, ← hW.objective_eq]
    unfold objective
    congr 1
    exact integral_congr_ae ((PhysicalRepresentative.charge_ae_eq W m hs).mono (fun _ hp => hp.symm))
  have ht := PhysicalPrimal.ae_tight_conditional_average P.laws A
    (PhysicalRepresentative.measurable_adjacency W m)
    (S.coveredLabel a) (S.measurable_coveredLabel a) (S.coveredLabel_fibers_positive a hR hE)
    (S.coveredGraph r a) hgraph Y (PhysicalRepresentative.measurable_charge W m)
    (PhysicalRepresentative.charge_mem_Icc W m) (PhysicalRepresentative.charge_zero_of_nonedge W m)
    (PhysicalRepresentative.full_feasible W hW.full m hs hW.deterministic) P.feasible hcost n
  have heq : Function.uncurry (ConditionalAveraging.charge (μ := μ) (S.coveredLabel a) Y) =
      Function.uncurry (ConditionalAveraging.charge (μ := μ) (S.coveredLabel a) (chargeKernel W)) := by
    funext p
    exact ConditionalAveraging.charge_congr_ae (S.coveredLabel a) Y (chargeKernel W)
      (PhysicalRepresentative.charge_ae_eq W m hs) p.1 p.2
  rwa [heq] at ht
theorem exists_covered_tight_physical_primal
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    ∃ P : S.UniversalPhysicalPrimal r c,
      (∀ n, ∀ᵐ v ∂P.laws n, ∃! i, S.ρ (v i) = r.val) ∧
      (∀ n, PhysicalRootReplacement.noRootLaw (P.laws n) {x | S.ρ x = r.val} = 0) ∧
      ∀ n, ∀ᵐ v ∂P.laws n, PhysicalPrimal.charge
        (Function.uncurry (ConditionalAveraging.charge (μ := μ)
          (S.coveredLabel a) (chargeKernel W))) v = 1 := by
  obtain ⟨P, hroot, hnoRoot⟩ := S.exists_rooted_primal_of_zero_body r hW hd hgap hzero
  exact ⟨P, hroot, hnoRoot,
    P.ae_tight_covered_average a hW hd hgap hpair hzero hR hE⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SaturatedPhysicalParentShape
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.PhysicalPrimal.SaturatedParent
private theorem sum_pairIndex_eq_double {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, Y i i = 0) :
    (∑ ij : PairIndex n, Y ij.val.1 ij.val.2) = ∑ i, ∑ j, Y i j := by
  classical
  have h : (∑ ab ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2), Y ab.1 ab.2) =
      ∑ ab : PairIndex n, Y ab.val.1 ab.val.2 := Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
    (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)) (by simp)
    (fun ij => Y ij.1 ij.2)
  rw [Finset.sum_filter] at h
  rw [← h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij, hdiag]
  · simp [hij]
theorem body_pairs_zero {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, Y i j = Y j i) (i j : Fin n) (hij : i ≠ j)
    (hsat : Y i j = 1)
    (hbody : ∀ a b, a ≠ b → a ≠ i → b ≠ i → Y a b ≤ 0)
    (htriangle : ∀ k, k ≠ i → k ≠ j → Y i k + Y j k ≤ 0)
    (htight : (∑ ab : PairIndex n, Y ab.val.1 ab.val.2) = 2) :
    ∀ k l, k ≠ l → k ≠ i → k ≠ j → l ≠ i → l ≠ j → Y k l = 0 := by
  classical
  let w (k : Fin n) : ℝ := if k = i ∨ k = j then 0 else Y i k
  let Z (a b : Fin n) : ℝ :=
    (if a = i then (if b = j then 1 else 0) else 0) +
    (if a = j then (if b = i then 1 else 0) else 0) +
    (if a = i then w b else 0) + (if b = i then w a else 0) -
    (if a = j then w b else 0) - (if b = j then w a else 0)
  have hwi : w i = 0 := by simp [w]
  have hwj : w j = 0 := by simp [w]
  have hdiag (a : Fin n) : Z a a = 0 := by
    by_cases hai : a = i
    · subst a
      simp [Z, hij, hwi]
    · by_cases haj : a = j
      · subst a
        simp [Z, hij.symm, hwj]
      · simp [Z, hai, haj]
  have hZsum : (∑ ab : PairIndex n, Z ab.val.1 ab.val.2) = 2 := by
    rw [sum_pairIndex_eq_double Z hdiag]
    simp [Z, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    norm_num
  have hbound (a b : Fin n) (hab : a ≠ b) : Y a b ≤ Z a b := by
    by_cases hai : a = i
    · subst a
      by_cases hbj : b = j
      · subst b
        simp [Z, hij, hij.symm, hwi, hwj, hsat]
      · have hbi := hab.symm
        simp [Z, hij, hbi, hbj, w]
    · by_cases hbi : b = i
      · subst b
        by_cases haj : a = j
        · subst a
          simp [Z, hij, hij.symm, hwi, hwj, ← hsym i j, hsat]
        · simp [Z, hai, haj, hij, w, hsym a i]
      · by_cases haj : a = j
        · subst a
          have hbj := hab.symm
          have ht := htriangle b hbi hbj
          simp [Z, hij.symm, hbi, hbj, w]
          linarith
        · by_cases hbj : b = j
          · subst b
            have ht := htriangle a hai haj
            have hy := hsym a j
            simp [Z, hij.symm, hai, haj, w]
            linarith
          · simpa [Z, hai, hbi, haj, hbj] using hbody a b hab hai hbi
  have heq : ∀ ab : PairIndex n, Y ab.val.1 ab.val.2 = Z ab.val.1 ab.val.2 := by
    have h := (Finset.sum_eq_sum_iff_of_le
      (fun ab (_ : ab ∈ (Finset.univ : Finset (PairIndex n))) =>
        hbound ab.val.1 ab.val.2 ab.property)).mp (htight.trans hZsum.symm)
    exact fun ab => h ab (Finset.mem_univ _)
  intro k l hkl hki hkj hli hlj
  have he := heq ⟨(k, l), hkl⟩
  simpa [Z, hki, hkj, hli, hlj] using he
theorem outside_pair_eq {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, Y i j = Y j i) (i j : Fin n) (hij : i ≠ j)
    (hsat : Y i j = 1)
    (hbody : ∀ a b, a ≠ b → a ≠ i → b ≠ i → Y a b < 0)
    (htriangle : ∀ k, k ≠ i → k ≠ j → Y i k + Y j k ≤ 0)
    (htight : (∑ ab : PairIndex n, Y ab.val.1 ab.val.2) = 2) :
    ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → k = l := by
  intro k l hki hkj hli hlj
  by_contra hkl
  have hz := body_pairs_zero Y hsym i j hij hsat
    (fun a b hab hai hbi => (hbody a b hab hai hbi).le) htriangle htight
    k l hkl hki hkj hli hlj
  exact (ne_of_lt (hbody k l hkl hki hli)) hz
end Erdos1017.PhysicalPrimal.SaturatedParent
end
end
-- SelectedSaturatedParentCounts
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_body_charge_strictly_negative_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      PhysicalRepresentative.charge W m p.1 p.2 < 0 := by
  have hs := hW.strict_gap_structure hd hgap
  have hb : 0 ≤ μ.real {x | S.ρ x = r.val} := ENNReal.toReal_nonneg
  filter_upwards [S.ae_body_penalty_mass_lower_of_zero_body r hW hd hgap hzero,
    PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
    PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hp hG hY hx hy hA
  have hG' : adjacencyKernel W p.1 p.2 = 1 := by simpa only [adjacencyKernel, hA, ↓reduceIte] using hG
  have hlo := hp hx hy hG'
  rw [← hY] at hlo
  by_contra hn
  have hmul := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (le_of_not_gt hn)
  exact (not_lt_of_ge hmul) (hs.gamma_pos.trans_le hlo)
theorem UniversalPhysicalPrimal.ae_saturated_parent_outside_pair_eq
    {S : SelectedHighLowStructure W m} {r a : S.I} {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ j, S.ρ (v j) = a.val →
      ∃ i, S.ρ (v i) = r.val ∧ i ≠ j ∧
        ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → k = l := by
  let Y := PhysicalRepresentative.charge W m
  let E := {p : Ω × Ω | PhysicalRepresentative.adjacency W m p.1 p.2 = true}
  let good (p : Ω × Ω) : Prop :=
    (S.ρ p.1 = r.val → Y p.1 p.2 = S.rootChargeRow r p.2) ∧
    (S.ρ p.1 = r.val → S.ρ p.2 = a.val → Y p.1 p.2 = 1) ∧
    (S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true → Y p.1 p.2 < 0)
  have hgood : ∀ᵐ p ∂μ.prod μ, good p := by
    filter_upwards [S.ae_root_charge r hW hd hgap, hpair.2,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_body_charge_strictly_negative_of_zero_body r hW hd hgap hzero] with p hr hp he hn
    exact ⟨hr, fun hx hy => he.trans (hp hx hy), hn⟩
  have hparents := PhysicalPrimal.ae_all_pairs_of_balance P.laws
    (PhysicalPrimal.graphDemand μ E) P.feasible.2.2.2 good
    (ae_mono Measure.restrict_le_self hgood) n
  have hN := S.root_neutral_of_zero_body r hW hd hgap hzero
  filter_upwards [hparents, P.ae_parent_meets_of_zero_body hzero n, P.unique_root n,
    P.tight_physical n, P.feasible.2.2.1 n,
    P.ae_saturated_head_cancellation hW hd hgap hN hpair hzero n]
    with v hv hroot huniq ht hc hcancel j hj
  obtain ⟨i, hi⟩ := hroot
  have hij : i ≠ j := by
    intro he
    exact hpair.1 (Subtype.ext (hi.symm.trans (he ▸ hj)))
  have hnotroot (k : Fin n) (hki : k ≠ i) : S.ρ (v k) ≠ r.val :=
    fun hk => hki (huniq k i hk hi)
  have hbody (k l : Fin n) (hkl : k ≠ l) (hki : k ≠ i) (hli : l ≠ i) :
      Y (v k) (v l) < 0 := (hv k l hkl).2.2 (hnotroot k hki) (hnotroot l hli) (hc k l hkl)
  have htriangle (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
      Y (v i) (v k) + Y (v j) (v k) ≤ 0 := by
    have he := hcancel j k hkj.symm hj (hnotroot k hki)
    rw [(hv i k hki.symm).1 hi]
    linarith
  have hsum : (∑ ab : PhysicalPrimal.PairIndex n, Y (v ab.val.1) (v ab.val.2)) = 2 := by
    change (∑ ab : PhysicalPrimal.PairIndex n, Y (v ab.val.1) (v ab.val.2)) / 2 = 1 at ht
    linarith
  exact ⟨i, hi, hij, PhysicalPrimal.SaturatedParent.outside_pair_eq
    (fun k l => Y (v k) (v l)) (fun k l => PhysicalRepresentative.charge_symm W m _ _)
    i j hij ((hv i j hij).2.1 hi hj) hbody htriangle hsum⟩
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem UniversalPhysicalPrimal.ae_covered_label_clique
    {S : SelectedHighLowStructure W m} {r : S.I} {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (a : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i j, i ≠ j →
      S.coveredGraph r a (S.coveredLabel a (v i)) (S.coveredLabel a (v j)) = true := by
  let E := {p : Ω × Ω | PhysicalRepresentative.adjacency W m p.1 p.2 = true}
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hg : ∀ᵐ p ∂PhysicalPrimal.graphDemand μ E,
      S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true := by
    filter_upwards [ae_restrict_of_ae (S.ae_covered_graph r a hW hd hgap hpair hzero),
      ae_restrict_of_ae (PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support), ae_restrict_mem hE] with p hg hp he
    change PhysicalRepresentative.adjacency W m p.1 p.2 = true at he
    rw [he, ite_eq_left rfl] at hp
    have heq := hp.symm.trans hg
    by_contra hn
    simp only [hn, ↓reduceIte] at heq
    norm_num at heq
  exact PhysicalPrimal.ae_all_pairs_of_balance P.laws
    (PhysicalPrimal.graphDemand μ E) P.feasible.2.2.2 _ hg n
theorem UniversalPhysicalPrimal.ae_saturated_parent_count_shape
    {S : SelectedHighLowStructure W m} {r : S.I} {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (a : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, (∃ j, S.ρ (v j) = a.val) →
      PhysicalPrimal.tupleCount {x | S.ρ x = a.val} v = 1 ∧
      PhysicalPrimal.tupleCount (S.D \ S.rootNeighborhood a) v = 0 ∧
      PhysicalPrimal.tupleCount (S.D ∩ S.rootNeighborhood a) v ≤ 1 := by
  filter_upwards [P.ae_saturated_parent_outside_pair_eq hW hd hgap hpair hzero n,
    P.ae_covered_label_clique a hW hd hgap hpair hzero n] with v hout hc hA
  obtain ⟨j, hj⟩ := hA
  obtain ⟨i, hi, hij, hpairs⟩ := hout j hj
  have hjlabel := (S.coveredLabel_eq_inl_iff a a (v j)).mpr hj
  have hAuniq (k : Fin n) (hk : S.ρ (v k) = a.val) : k = j := by
    by_contra hkj
    have he := hc k j hkj
    rw [(S.coveredLabel_eq_inl_iff a a (v k)).mpr hk, hjlabel] at he
    simp [coveredGraph] at he
  have hnoE (k : Fin n) : v k ∉ S.D \ S.rootNeighborhood a := by
    intro hk
    have hkj : k ≠ j := fun he => S.row_ne_atom_of_mem_diffuse (v k) hk.1 a (he ▸ hj)
    have hklabel := (S.coveredLabel_eq_inr_iff a (v k) false).mpr ⟨hk.1, by simp [hk.2]⟩
    have he := hc j k hkj.symm
    rw [hjlabel, hklabel] at he
    simp [coveredGraph] at he
  refine ⟨PhysicalPrimal.tupleCount_eq_one_of_unique _ v ⟨j, hj, hAuniq⟩, ?_, ?_⟩
  · simp [PhysicalPrimal.tupleCount, hnoE]
  · by_cases hR : ∃ k, v k ∈ S.D ∩ S.rootNeighborhood a
    · obtain ⟨k, hk⟩ := hR
      have hu : ∃! l, v l ∈ S.D ∩ S.rootNeighborhood a := by
        refine ⟨k, hk, ?_⟩
        intro l hl
        exact hpairs l k
          (fun he => S.row_ne_atom_of_mem_diffuse (v l) hl.1 r (he ▸ hi))
          (fun he => S.row_ne_atom_of_mem_diffuse (v l) hl.1 a (he ▸ hj))
          (fun he => S.row_ne_atom_of_mem_diffuse (v k) hk.1 r (he ▸ hi))
          (fun he => S.row_ne_atom_of_mem_diffuse (v k) hk.1 a (he ▸ hj))
      exact (PhysicalPrimal.tupleCount_eq_one_of_unique _ v hu).le
    · simp only [not_exists] at hR
      simp [PhysicalPrimal.tupleCount, hR]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredWeakMassOrder
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem covered_R_mass_le_root (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    μ.real (S.D ∩ S.rootNeighborhood a) ≤ μ.real {x | S.ρ x = r.val} := by
  obtain ⟨P, hroot, _⟩ := S.exists_rooted_primal_of_zero_body r hW hd hgap hzero
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let I := {x | S.ρ x = r.val}
  let A := {x | S.ρ x = a.val}
  let R := S.D ∩ S.rootNeighborhood a
  let G := {p : Ω × Ω | PhysicalRepresentative.adjacency W m p.1 p.2 = true}
  let demand := PhysicalPrimal.graphDemand μ G
  let : IsFiniteMeasure demand := by
    dsimp only [demand, PhysicalPrimal.graphDemand]
    infer_instance
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hA : MeasurableSet A := (S.hfibers a.val a.property).1
  have hR : MeasurableSet R := S.hD.inter (S.measurableSet_rootNeighborhood a)
  have hIA : Disjoint I A := Set.disjoint_left.mpr (fun _ hx hy =>
    hpair.1 (Subtype.ext (hx.symm.trans hy)))
  have hAR : Disjoint A R := Set.disjoint_left.mpr (fun x hx hy =>
    S.row_ne_atom_of_mem_diffuse x hy.1 a hx)
  have hcap (n : ℕ) (hn : P.orderCap < n) : P.laws n = 0 := P.capped n (Or.inr hn)
  let θ := PhysicalPrimal.countMeasure P.orderCap P.laws A R
  have hle : ∀ᵐ z ∂θ, (z.1 : ℝ) * (z.2 : ℝ) ≤ (z.1 : ℝ) := by
    apply PhysicalPrimal.ae_countMeasure P.orderCap P.laws A R hA hR
    intro n
    filter_upwards [P.ae_saturated_parent_count_shape a hW hd hgap hpair hzero n]
      with v hv
    by_cases ha : ∃ i, v i ∈ A
    · have hk : (PhysicalPrimal.tupleCount R v : ℝ) ≤ 1 := by
        exact_mod_cast (hv ha).2.2
      have hAc : PhysicalPrimal.tupleCount A v = 1 := (hv ha).1
      rw [hAc, Nat.cast_one, one_mul]
      exact hk
    · have hn : ∀ i, v i ∉ A := by simpa only [not_exists] using ha
      simp [PhysicalPrimal.tupleCount, hn]
  have hi := PhysicalPrimal.integrable_countMeasure P.orderCap P.laws A R hA hR
  have hineq := integral_mono_ae (hi (fun z => (z.1 : ℝ) * (z.2 : ℝ)))
    (hi (fun z => (z.1 : ℝ))) hle
  rw [PhysicalPrimal.countMeasure_cross_moment P.orderCap P.laws A R hA hR hAR
    hcap demand P.feasible.2.2.2,
    PhysicalPrimal.countMeasure_first_moment P.orderCap P.laws I A R hI hA hR hIA
      hroot hcap demand P.feasible.2.2.2] at hineq
  have hIAvalue : demand.real (I ×ˢ A) = μ.real I * μ.real A :=
    PhysicalPrimal.graphDemand_real_rectangle μ G I A hI hA (by
      filter_upwards [S.ae_root_universal_of_zero_body r hW hd hgap hzero] with p hp hx hy
      exact (hp hx).mpr (fun he => hpair.1 (Subtype.ext (he.symm.trans hy))))
  have hARvalue : demand.real (A ×ˢ R) = μ.real A * μ.real R :=
    PhysicalPrimal.graphDemand_real_rectangle μ G A R hA hR (by
      filter_upwards [S.ae_root_adjacency a hW hd hgap] with p hp hx hy
      exact (hp hx).mpr hy.2)
  rw [hIAvalue, hARvalue] at hineq
  have ha : 0 < μ.real A := ENNReal.toReal_pos
    (S.hfibers a.val a.property).2.1.ne' (measure_ne_top _ _)
  dsimp only [I, R] at hineq ⊢
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredSmoothWGate
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_of_two_atoms
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) : False := by
  obtain ⟨V, hV, hmom, hphysical, hh, hx, _⟩ :=
    S.exists_covered_four_region_entry r a hW hd hgap hpair hzero hR hE hatoms
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  apply TwoAtomCountGate.no_smoothW_four_region hV hd hgap he hactive hglobalV hphysical
    (S.coveredFourLabel a) (S.measurable_coveredFourLabel a)
    (S.coveredFourLabel_fibers_positive r a hpair.1 hatoms hR hE)
    (S.coveredEntry r a) hx hh hmom
  obtain ⟨_, hB, hRl, _⟩ := S.coveredFourLabel_fibers r a hpair.1 hatoms
  rw [hB, hRl]
  exact S.covered_R_mass_le_root r a hW hd hgap hpair hzero
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWPositiveRegions
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_of_positive_regions
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  obtain ⟨hell, _, _, hbonus, _⟩ := S.smoothW_covered_contact_guards r a hpair.1
    hW hd hgap he hactive hglobal
  have hatoms := S.covered_atoms_eq_root_or_saturated r a hW hd hgap hpair hzero hR hE
    hell.1 hbonus
  exact S.no_smoothW_zero_body_of_two_atoms r a hW hd hgap he hactive hglobal
    hpair hzero hR hE hatoms
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedAtomicChargeBlocks
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_atomic_charge_block (S : SelectedHighLowStructure W m) (k u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      chargeKernel W p.1 p.2 = S.coveredCountableBoundaryCoefficient (Sum.inl k) (Sum.inl u) := by
  obtain ⟨q, _, _, _, hc⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ k.val u.val
    (S.hfibers k.val k.property).2.1 (S.hfibers u.val u.property).2.1
    (S.hfibers k.val k.property).2.2.2 (S.hfibers u.val u.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W) (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun _ h => h.symm)) hW.moment_mem
  let b := q + m * (if 0 < q then 1 else 0)
  have hb : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      chargeKernel W p.1 p.2 = b := by
    rw [Measure.prod_restrict] at hc
    have h := (ae_restrict_iff' ((S.hfibers k.val k.property).1.prod
      (S.hfibers u.val u.property).1)).mp hc
    exact h.mono (fun _ hp hk hu => (hp ⟨hk, hu⟩).2.2)
  let : IsProbabilityMeasure (cond μ {x | S.ρ x = k.val}) :=
    cond_isProbabilityMeasure (S.hfibers k.val k.property).2.1.ne'
  let : IsProbabilityMeasure (cond μ {x | S.ρ x = u.val}) :=
    cond_isProbabilityMeasure (S.hfibers u.val u.property).2.1.ne'
  have hmean : S.coveredCountableBoundaryCoefficient (Sum.inl k) (Sum.inl u) = b := by
    unfold coveredCountableBoundaryCoefficient FiniteArity.regionPairCharge
    dsimp only
    rw [S.coveredCountableBoundaryLabel_fiber_inl k,
      S.coveredCountableBoundaryLabel_fiber_inl u]
    have heq : ∀ᵐ p ∂(cond μ {x | S.ρ x = k.val}).prod (cond μ {x | S.ρ x = u.val}),
        chargeKernel W p.1 p.2 = b := by
      filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le hb,
        Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (S.hfibers k.val k.property).1),
        Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (S.hfibers u.val u.property).1)]
        with p hp hk hu
      exact hp hk hu
    rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul]
  exact hb.mono (fun _ hp hk hu => (hp hk hu).trans hmean.symm)
theorem ae_atomic_rootChargeRow (S : SelectedHighLowStructure W m) (k u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, S.rootChargeRow k x =
      S.coveredCountableBoundaryCoefficient (Sum.inl k) (Sum.inl u) :=
  S.ae_rootChargeRow_on_constant_block k u hW hd hgap _ (S.ae_atomic_charge_block k u hW)
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exterior_atomic_triangle_and_floor (S : SelectedHighLowStructure W m) (r a u v : S.I)
    (hru : r ≠ u) (hau : a ≠ u) (hrv : r ≠ v) (hav : a ≠ v) (huv : u ≠ v)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) +
        S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl v) +
        S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl v) ≤ 1 ∧
      m < S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl v) := by
  have hN := S.root_neutral_of_zero_body r hW hd hgap hzero
  have hG := S.ae_exterior_atoms_adjacent_of_zero_body r a u v hru hau hrv hav huv
    hW hd hgap hN hpair hzero
  have hU := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
    (S.ae_atomic_rootChargeRow r u hW hd hgap)
  have hV := (ae_restrict_iff' (S.hfibers v.val v.property).1).mp
    (S.ae_atomic_rootChargeRow r v hW hd hgap)
  have hs := hW.strict_gap_structure hd hgap
  have hall : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 = v.val →
      S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) +
          S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl v) +
          S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl v) ≤ 1 ∧
        m < S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl v) := by
    filter_upwards [hG, S.ae_atomic_charge_block u v hW,
      Measure.quasiMeasurePreserving_fst.ae hU, Measure.quasiMeasurePreserving_snd.ae hV,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support,
      S.ae_universal_root_triangle r hW hd hgap hN, hs.strict_support]
      with p hg hy hu hv hphys hyphys htri hstrict hx hyv
    have hG1 := hg hx hyv
    have hY := hy hx hyv
    have hA : PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
      change W.moment CappedColor.adjacency p = 1 at hG1
      rw [hG1] at hphys
      cases he : PhysicalRepresentative.adjacency W m p.1 p.2
      · simp only [he, Bool.false_eq_true, ite_false] at hphys
        norm_num at hphys
      · rfl
    have hrootx : S.ρ p.1 ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans hx))
    have hrooty : S.ρ p.2 ≠ r.val := fun he => hrv (Subtype.ext (he.symm.trans hyv))
    have ht := htri hrootx hrooty hA
    rw [hu hx, hv hyv, hyphys, hY] at ht
    have hM : 0 < shiftedMoment W m p := by
      by_contra hn
      rw [ite_eq_right hn] at hstrict
      change W.moment CappedColor.adjacency p = 0 at hstrict
      change W.moment CappedColor.adjacency p = 1 at hG1
      linarith
    rw [shiftedMoment_eq] at hM
    change 0 < chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2 at hM
    rw [hY, hG1] at hM
    exact ⟨ht, by linarith⟩
  let : IsProbabilityMeasure (cond μ {x | S.ρ x = u.val}) :=
    cond_isProbabilityMeasure (S.hfibers u.val u.property).2.1.ne'
  let : IsProbabilityMeasure (cond μ {x | S.ρ x = v.val}) :=
    cond_isProbabilityMeasure (S.hfibers v.val v.property).2.1.ne'
  let ν := (cond μ {x | S.ρ x = u.val}).prod (cond μ {x | S.ρ x = v.val})
  have hac : ν ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
  have hlabels : ∀ᵐ p ∂ν, S.ρ p.1 = u.val ∧ S.ρ p.2 = v.val :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (S.hfibers u.val u.property).1)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (S.hfibers v.val v.property).1))
  obtain ⟨p, hl, hp⟩ := (hlabels.and (hac.ae_le hall)).exists
  exact hp hl.1 hl.2
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedRepeatDiffuseContext
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem exists_root_diffuse_completion_witness
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (Good : ∀ n, (Fin n → Ω) → Prop)
    (hGood : ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v) :
    let A := PhysicalRepresentative.adjacency W m
    let Y := PhysicalRepresentative.charge W m
    let D := {x | S.ρ x = u.val}
    ∃ n, 2 ≤ n ∧ ∃ v : Fin n → Ω,
      FiniteArity.TupleClique (FiniteArity.completeAdjacency A D) v ∧ Good n v ∧
      ∃ T : Finset (Fin n), T ⊆ Finset.univ.filter (fun i => v i ∈ D) ∧ T.card = 2 ∧
        1 < FiniteArity.pairCharge (T ∪ Finset.univ.filter (fun i => v i ∉ D))
          (fun i j => if i = j then 0 else FiniteArity.completeCharge A Y D (-m) (v i) (v j)) ∧
        -m < ∑ i ∈ Finset.univ.filter (fun i => v i ∉ D), S.rootChargeRow u (v i) ∧
        (∃ b ∈ Finset.univ.filter (fun i => v i ∉ D), S.ρ (v b) = r.val) ∧
        ((Finset.univ.filter (fun i => v i ∉ D)).filter
          (fun i => S.ρ (v i) ≠ r.val)).card ≤ 1 ∧
        ∀ i ∈ Finset.univ.filter (fun i => v i ∉ D),
          S.ρ (v i) = r.val ∨ v i ∈ S.D := by
  let : Countable S.I := S.hI.to_subtype
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let V : Ω → Prop := fun x => ∀ k : S.I, r ≠ k → S.ρ x = k.val →
    -m < S.rootChargeRow r x
  have hV : ∀ᵐ x ∂μ, V x := by
    apply ae_all_iff.mpr
    intro k
    by_cases hrk : r = k
    · exact Eventually.of_forall (fun _ h => False.elim (h hrk))
    · exact ((ae_restrict_iff' (S.hfibers k.val k.property).1).mp
        (S.ae_rootChargeRow_gt_of_zero_body r k hrk hW hd hgap hzero)).mono
          (fun _ h _ => h)
  let P : Ω × Ω → Prop := fun p =>
    (S.ρ p.1 = r.val → S.ρ p.2 = r.val → A p.1 p.2 = false) ∧
    (S.ρ p.1 = u.val → Y p.1 p.2 = S.rootChargeRow u p.2) ∧
    (S.ρ p.1 = r.val → Y p.1 p.2 = S.rootChargeRow r p.2) ∧
    (S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → A p.1 p.2 = true →
      S.rootChargeRow r p.1 + S.rootChargeRow r p.2 + Y p.1 p.2 ≤ 1)
  have hP : ∀ᵐ p ∂μ.prod μ, P p :=
    (S.ae_root_fiber_physical_independent r hW hd hgap).and
      ((S.ae_root_charge u hW hd hgap).and ((S.ae_root_charge r hW hd hgap).and
        (S.ae_universal_root_triangle r hW hd hgap
          (S.root_neutral_of_zero_body r hW hd hgap hzero))))
  let Q : ∀ n, (Fin n → Ω) → Prop := fun n v =>
    (∀ i j : Fin n, i ≠ j → P (v i, v j)) ∧ (∀ i, V (v i)) ∧ Good n v
  have hQ (n : ℕ) : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Q n v := by
    have hvertices : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ i, V (v i) := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hV
    exact (FiniteArity.ae_all_pairs μ n P hP).and (hvertices.and (hGood n))
  obtain ⟨n, hn, v, hclique, hgood, T, hTC, hcard, hbad, hincidence, hrootExists, hsmall⟩ :=
    S.exists_small_exterior_completion_witness r u hru hW hd hgap hell hzero hratio Q hQ
  let E := Finset.univ.filter (fun i : Fin n => v i ∉ {x | S.ρ x = u.val})
  have hE (i : Fin n) (hi : i ∈ E) : S.ρ (v i) ≠ u.val := (Finset.mem_filter.mp hi).2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have haU : S.ρ (v a) = u.val := (Finset.mem_filter.mp (hTC ha)).2
  have haR : S.ρ (v a) ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans haU))
  have hne (i : Fin n) (hi : i ∈ E) : a ≠ i := fun he => hE i hi (he ▸ haU)
  obtain ⟨b, hb, hbR⟩ := hrootExists
  have hrootUnique {i : Fin n} (hi : i ∈ E) (hiR : S.ρ (v i) = r.val) : i = b := by
    by_contra hib
    have hz := (hgood.1 i b hib).1 hiR hbR
    change PhysicalRepresentative.adjacency W m (v i) (v b) = false at hz
    have hDD : ¬(v i ∈ {x | S.ρ x = u.val} ∧ v b ∈ {x | S.ρ x = u.val}) :=
      fun h => hE i hi h.1
    have hc := hclique i b hib
    simp only [FiniteArity.completeAdjacency, ite_eq_right hDD, hz] at hc
    contradiction
  have hclasses : ∀ j ∈ E, S.ρ (v j) = r.val ∨ v j ∈ S.D := by
    intro j hj
    by_cases hjR : S.ρ (v j) = r.val
    · exact Or.inl hjR
    · right
      have hjb : j ≠ b := fun he => hjR (he ▸ hbR)
      have hnotI : S.ρ (v j) ∉ S.I := by
        intro hjI
        let k : S.I := ⟨S.ρ (v j), hjI⟩
        have hrk : r ≠ k := fun he => hjR (congrArg Subtype.val he).symm
        have hstar := hgood.2.1 j k hrk rfl
        have hEeq : E = {b, j} := by
          ext i
          constructor
          · intro hi
            by_cases hiR : S.ρ (v i) = r.val
            · simp [hrootUnique hi hiR]
            · have hiF : i ∈ E.filter (fun i => S.ρ (v i) ≠ r.val) :=
                Finset.mem_filter.mpr ⟨hi, hiR⟩
              have hjF : j ∈ E.filter (fun i => S.ρ (v i) ≠ r.val) :=
                Finset.mem_filter.mpr ⟨hj, hjR⟩
              have hij := Finset.card_le_one.mp hsmall i hiF j hjF
              simp [hij]
          · intro hi
            rcases Finset.mem_insert.mp hi with he | he
            · exact he ▸ hb
            · exact (Finset.mem_singleton.mp he) ▸ hj
        have hsum : (∑ i ∈ E, S.rootChargeRow u (v i)) =
            S.rootChargeRow u (v b) + S.rootChargeRow u (v j) := by
          rw [hEeq]
          simp [Ne.symm hjb]
        have hhead : S.rootChargeRow u (v b) = S.rootChargeRow r (v a) := by
          calc
            _ = Y (v a) (v b) := ((hgood.1 a b (hne b hb)).2.1 haU).symm
            _ = Y (v b) (v a) := PhysicalRepresentative.charge_symm W m (v a) (v b)
            _ = _ := (hgood.1 b a (Ne.symm (hne b hb))).2.2.1 hbR
        have hDD : ¬(v a ∈ {x | S.ρ x = u.val} ∧ v j ∈ {x | S.ρ x = u.val}) :=
          fun h => hE j hj h.2
        have hA : A (v a) (v j) = true := by
          simpa only [FiniteArity.completeAdjacency, ite_eq_right hDD] using hclique a j (hne j hj)
        have htriangle := (hgood.1 a j (hne j hj)).2.2.2 haR hjR hA
        rw [(hgood.1 a j (hne j hj)).2.1 haU] at htriangle
        rw [hsum, hhead] at hincidence
        linarith
      rw [S.hDeq]
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
      rintro ⟨k, hk, he⟩
      exact hnotI (he ▸ hk)
  exact ⟨n, hn, v, hclique, hgood.2.2, T, hTC, hcard, hbad, hincidence,
    ⟨b, hb, hbR⟩, hsmall, hclasses⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredNullDiffuse
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem covered_null_diffuse_bare_repeat (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hDnull : μ S.D = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    -m < 2 * S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) - 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let P : Ω × Ω → Prop := fun p =>
    (S.ρ p.1 = r.val → S.ρ p.2 = r.val → A p.1 p.2 = false) ∧
    (S.ρ p.1 = u.val → S.ρ p.2 = u.val → A p.1 p.2 = false) ∧
    (S.ρ p.1 = u.val → Y p.1 p.2 = S.rootChargeRow u p.2)
  have hP : ∀ᵐ p ∂μ.prod μ, P p :=
    (S.ae_root_fiber_physical_independent r hW hd hgap).and
      ((S.ae_root_fiber_physical_independent u hW hd hgap).and (S.ae_root_charge u hW hd hgap))
  let Vx := fun x : Ω => x ∉ S.D ∧ (S.ρ x = r.val → S.rootChargeRow u x =
    S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl r))
  have hVx : ∀ᵐ x ∂μ, Vx x := (measure_eq_zero_iff_ae_notMem.mp hDnull).and
    ((ae_restrict_iff' (S.hfibers r.val r.property).1).mp
      (S.ae_atomic_rootChargeRow u r hW hd hgap))
  let Good : ∀ n, (Fin n → Ω) → Prop := fun _ cfg =>
    (∀ i j, i ≠ j → P (cfg i, cfg j)) ∧ ∀ i, Vx (cfg i)
  have hGood (n : ℕ) : ∀ᵐ cfg ∂Measure.pi (fun _ : Fin n => μ), Good n cfg := by
    have hv : ∀ᵐ cfg ∂Measure.pi (fun _ : Fin n => μ), ∀ i, Vx (cfg i) := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hVx
    exact (FiniteArity.ae_all_pairs μ n P hP).and hv
  obtain ⟨n, _, cfg, hclique, hgood, T, hTC, hcard, hbad, _, ⟨b, hb, hbR⟩, _, hclasses⟩ :=
    S.exists_root_diffuse_completion_witness r u hru hW hd hgap hell hzero hratio Good hGood
  let E := Finset.univ.filter (fun i : Fin n => cfg i ∉ {x | S.ρ x = u.val})
  let Z := fun i j : Fin n => if i = j then 0 else
    FiniteArity.completeCharge A Y {x | S.ρ x = u.val} (-m) (cfg i) (cfg j)
  let t := S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl r)
  have hE (i : Fin n) (hi : i ∈ E) : S.ρ (cfg i) ≠ u.val := (Finset.mem_filter.mp hi).2
  have hT (i : Fin n) (hi : i ∈ T) : S.ρ (cfg i) = u.val := (Finset.mem_filter.mp (hTC hi)).2
  have hroot (i : Fin n) (hi : i ∈ E) : S.ρ (cfg i) = r.val :=
    (hclasses i hi).resolve_right (hgood.2 i).1
  have hEeq : E = {b} := by
    ext i
    constructor
    · intro hi
      apply Finset.mem_singleton.mpr
      by_contra hib
      have hz := (hgood.1 i b hib).1 (hroot i hi) hbR
      have hDD : ¬(cfg i ∈ {x | S.ρ x = u.val} ∧ cfg b ∈ {x | S.ρ x = u.val}) :=
        fun h => hE i hi h.1
      have hc : A (cfg i) (cfg b) = true := by
        simpa only [FiniteArity.completeAdjacency, ite_eq_right hDD] using hclique i b hib
      rw [hc] at hz
      contradiction
    · intro hi
      exact (Finset.mem_singleton.mp hi) ▸ hb
  have hdiag (i : Fin n) : Z i i = 0 := by simp [Z]
  have hsym (i j : Fin n) : Z i j = Z j i := by
    by_cases hij : i = j
    · simp [Z, hij]
    · simp only [Z, hij, Ne.symm hij, ite_false, FiniteArity.completeCharge,
        PhysicalRepresentative.adjacency_symm W m (cfg i) (cfg j),
        PhysicalRepresentative.charge_symm W m (cfg i) (cfg j), A, Y]
      congr 1
      exact propext (by tauto)
  have hdisj : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    exact fun i hi he => hE i he (hT i hi)
  have hcell (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ T) (hij : i ≠ j) :
      Z i j = -(-m) := by
    have hz := (hgood.1 i j hij).2.1 (hT i hi) (hT j hj)
    simp [Z, hij, FiniteArity.completeCharge, hT i hi, hT j hj, hz]
  have hrow (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ E) : Z i j = t := by
    have hij : i ≠ j := fun he => hE j hj (he ▸ hT i hi)
    simp only [Z, hij, ite_false, FiniteArity.completeCharge, Set.mem_ofPred_eq,
      hE j hj, and_false, false_and, ite_false]
    exact ((hgood.1 i j hij).2.2 (hT i hi)).trans ((hgood.2 j).2 (hroot j hj))
  have hformula := FiniteArity.pairCharge_homogeneous_cell T E hdisj Z hdiag hsym (-m)
    (fun _ => t) hcell hrow
  change 1 < FiniteArity.pairCharge (T ∪ E) Z at hbad
  rw [hformula, hcard, hEeq] at hbad
  have hsingle : FiniteArity.pairCharge {b} Z = 0 := by
    simp [FiniteArity.pairCharge, FiniteArity.crossSum, hdiag]
  rw [hsingle] at hbad
  simp only [Finset.sum_singleton, Nat.cast_ofNat] at hbad
  have ht : -m < 2 * t - 1 := by linarith
  simpa only [t, S.coveredCountableBoundaryCoefficient_symm (Sum.inl u) (Sum.inl r)] using ht
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem covered_null_diffuse_exterior_unique (S : SelectedHighLowStructure W m) (r a u v : S.I)
    (hru : r ≠ u) (hau : a ≠ u) (hrv : r ≠ v) (hav : a ≠ v)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a) (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hDnull : μ S.D = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) : u = v := by
  by_contra huv
  have hu := S.covered_null_diffuse_bare_repeat r u hru hW hd hgap hell hzero hDnull hratio
  have hv := S.covered_null_diffuse_bare_repeat r v hrv hW hd hgap hell hzero hDnull hratio
  obtain ⟨htri, hfloor⟩ := S.exterior_atomic_triangle_and_floor r a u v hru hau hrv hav huv
    hW hd hgap hpair hzero
  linarith
theorem exists_covered_null_diffuse_three_label_cover (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a) (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hDnull : μ S.D = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    ∃ z : S.I, r ≠ z ∧ ∀ u : S.I, u = r ∨ u = a ∨ u = z := by
  by_cases hex : ∃ z : S.I, z ≠ r ∧ z ≠ a
  · obtain ⟨z, hzr, hza⟩ := hex
    refine ⟨z, Ne.symm hzr, ?_⟩
    intro u
    by_cases hur : u = r
    · exact Or.inl hur
    by_cases hua : u = a
    · exact Or.inr (Or.inl hua)
    exact Or.inr (Or.inr (S.covered_null_diffuse_exterior_unique r a u z
      (Ne.symm hur) (Ne.symm hua) (Ne.symm hzr) (Ne.symm hza) hW hd hgap hpair
      hell hzero hDnull hratio))
  · refine ⟨a, hpair.1, ?_⟩
    intro u
    by_cases hur : u = r
    · exact Or.inl hur
    have hua : u = a := by by_contra hn; exact hex ⟨u, hur, hn⟩
    exact Or.inr (Or.inl hua)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
