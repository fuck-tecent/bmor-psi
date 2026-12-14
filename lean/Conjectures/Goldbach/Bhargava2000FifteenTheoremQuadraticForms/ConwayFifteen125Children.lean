import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Core02
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table00
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table01
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table02
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table10
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table11
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table12

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

def childMatrix (rb rc k : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(1 : ℤ), 0, 0, 0;
     0, 2, 0, (rb : ℤ);
     0, 0, 5, (rc : ℤ);
     0, (rb : ℤ), (rc : ℤ), (k : ℤ)]

theorem evalQ_childMatrix (rb rc k : ℕ) (v : Fin 4 → ℤ) :
    evalQ (childMatrix rb rc k) v =
      childPoly rb rc k (v 0) (v 1) (v 2) (v 3) := by
  simp [childMatrix, childPoly, evalQ, Fin.sum_univ_four]
  ring

theorem isUniversal_childMatrix_of_rep {rb rc k : ℕ}
    (h : ∀ n : ℕ, 0 < n → ChildRep rb rc k n) :
    IsUniversal (childMatrix rb rc k) := by
  intro n hn
  obtain ⟨x, y, z, w, hxyzw⟩ := h n hn
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_childMatrix]
  simpa using hxyzw

theorem represents_childMatrix_of_rep_except15 {rb rc k : ℕ}
    (h : ∀ n : ℕ, 0 < n → n ≠ 15 → ChildRep rb rc k n) :
    ∀ n : ℕ, 0 < n → n ≠ 15 → Represents (childMatrix rb rc k) (n : ℤ) := by
  intro n hn hn15
  obtain ⟨x, y, z, w, hxyzw⟩ := h n hn hn15
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_childMatrix]
  simpa using hxyzw

theorem universal_of_embeds_almost15 {d : ℕ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} {Q : Matrix (Fin d) (Fin d) ℤ}
    (hemb : EmbedsGram P Q)
    (halmost : ∀ n : ℕ, 0 < n → n ≠ 15 → Represents P (n : ℤ))
    (h15 : Represents Q 15) :
    IsUniversal Q := by
  intro n hn
  by_cases hn15 : n = 15
  · subst n
    exact h15
  · exact hemb.represents (halmost n hn hn15)

private theorem ternary_not_ten :
    ¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 10 := by
  simpa using (Ankeny125.not_represents_125_form 0 0).1

private theorem int_small_cases (w : ℤ) (h : w ^ 2 < 4) :
    w = -1 ∨ w = 0 ∨ w = 1 := by
  have hlo : -2 < w := by
    by_contra hn
    have hw : w ≤ -2 := by omega
    nlinarith
  have hhi : w < 2 := by
    by_contra hn
    have hw : 2 ≤ w := by omega
    nlinarith
  omega

theorem phantom_10_7 : ¬ Represents (childMatrix 1 0 7) (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_childMatrix] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  unfold childPoly at hv
  norm_num at hv
  have hb : 13 * w ^ 2 ≤ 20 := by
    nlinarith [sq_nonneg x, sq_nonneg (2 * y + w), sq_nonneg z]
  have hw : w ^ 2 < 4 := by omega
  rcases int_small_cases w hw with hwneg | hwzero | hwpos
  · rw [hwneg] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + -(2 * b) + 7 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc
  · rw [hwzero] at hv
    exact ternary_not_ten ⟨x, y, z, by nlinarith⟩
  · rw [hwpos] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 2 * b + 7 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc

theorem phantom_10_8 : ¬ Represents (childMatrix 1 0 8) (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_childMatrix] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  unfold childPoly at hv
  norm_num at hv
  have hb : 15 * w ^ 2 ≤ 20 := by
    nlinarith [sq_nonneg x, sq_nonneg (2 * y + w), sq_nonneg z]
  have hw : w ^ 2 < 4 := by omega
  rcases int_small_cases w hw with hwneg | hwzero | hwpos
  · rw [hwneg] at hv
    apply ternary_not_ten
    refine ⟨2 * x, 2 * y - 1, 2 * z, ?_⟩
    nlinarith
  · rw [hwzero] at hv
    exact ternary_not_ten ⟨x, y, z, by nlinarith⟩
  · rw [hwpos] at hv
    apply ternary_not_ten
    refine ⟨2 * x, 2 * y + 1, 2 * z, ?_⟩
    nlinarith

theorem phantom_11_4 : ¬ Represents (childMatrix 1 1 4) (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_childMatrix] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  unfold childPoly at hv
  norm_num at hv
  have hb : 33 * w ^ 2 ≤ 100 := by
    nlinarith [sq_nonneg x, sq_nonneg (2 * y + w), sq_nonneg (5 * z + w)]
  have hw : w ^ 2 < 4 := by omega
  rcases int_small_cases w hw with hwneg | hwzero | hwpos
  · rw [hwneg] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + -(2 * b) + -(2 * c) + 4 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc
  · rw [hwzero] at hv
    exact ternary_not_ten ⟨x, y, z, by nlinarith⟩
  · rw [hwpos] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 2 * b + 2 * c + 4 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc

theorem phantom_11_8 : ¬ Represents (childMatrix 1 1 8) (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_childMatrix] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  unfold childPoly at hv
  norm_num at hv
  have hb : 73 * w ^ 2 ≤ 100 := by
    nlinarith [sq_nonneg x, sq_nonneg (2 * y + w), sq_nonneg (5 * z + w)]
  have hw : w ^ 2 < 4 := by omega
  rcases int_small_cases w hw with hwneg | hwzero | hwpos
  · rw [hwneg] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + -(2 * b) + -(2 * c) + 8 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc
  · rw [hwzero] at hv
    exact ternary_not_ten ⟨x, y, z, by nlinarith⟩
  · rw [hwpos] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 2 * b + 2 * c + 8 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc

theorem phantom_12_7 : ¬ Represents (childMatrix 1 2 7) (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_childMatrix] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  unfold childPoly at hv
  norm_num at hv
  have hb : 57 * w ^ 2 ≤ 100 := by
    nlinarith [sq_nonneg x, sq_nonneg (2 * y + w), sq_nonneg (5 * z + 2 * w)]
  have hw : w ^ 2 < 4 := by omega
  rcases int_small_cases w hw with hwneg | hwzero | hwpos
  · rw [hwneg] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + -(2 * b) + -(4 * c) + 7 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc
  · rw [hwzero] at hv
    exact ternary_not_ten ⟨x, y, z, by nlinarith⟩
  · rw [hwpos] at hv
    have hdec : ∀ a b c : ZMod 4,
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 2 * b + 4 * c + 7 ≠ 2 := by decide
    have hc := congrArg (fun t : ℤ => (t : ZMod 4)) hv
    push_cast at hc
    norm_num at hc
    have h10 : (10 : ZMod 4) = 2 := by decide
    rw [h10] at hc
    exact hdec _ _ _ hc

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
