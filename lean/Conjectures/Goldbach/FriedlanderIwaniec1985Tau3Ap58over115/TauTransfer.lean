import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauBoxes
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauExponents

/-!
The passage from product boxes to the sharp hyperbolic cutoff is
independent of the three analytic estimates. For box saving σ
we use mesh X^{-σ/8} and pay the divisor loss only on the fringe.
-/

noncomputable section
open Finset

namespace Dwork.Tau
open Dwork.Tau.Partition

private theorem pay_fringe {X q : ℕ} {D η : ℝ}
    (hX : 1 ≤ X) (hq : 0 < q) (hqX : (q : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ))
    (hη : 0 < η) (hη' : η ≤ 1 / 4) (hD : 1 ≤ D)
    (hd : ∀ n : ℕ, 1 ≤ n → (tau3 n : ℝ) ≤ D * (n : ℝ) ^ (η / 2)) (a : ℕ) :
    (∑ n ∈ fringe X q a (1 + (X : ℝ) ^ (-η)), (tau3 n : ℝ)) ≤
      8 * D * ((X : ℝ) / q) * (X : ℝ) ^ (-(η / 2)) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have hs : (X : ℝ) ^ (-η) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hx (neg_nonpos.mpr hη.le)
  have ha : 1 ≤ 1 + (X : ℝ) ^ (-η) := le_add_of_nonneg_right (by positivity)
  have hb : 1 + (X : ℝ) ^ (-η) ≤ 2 := by linarith
  have hw : 1 ≤ (X : ℝ) ^ (-η) * X / q := by
    rw [le_div_iff₀ hq0, one_mul]
    calc
      _ ≤ (X : ℝ) ^ (-η + 1) := hqX.trans
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]
  let S := fringe X q a (1 + (X : ℝ) ^ (-η))
  have hc : (S.card : ℝ) ≤ 8 * ((X : ℝ) ^ (-η) * X / q) := by
    have h := card_fringe ha hb X q a hq
    rw [add_sub_cancel_left] at h
    refine h.trans ?_
    exact (add_le_add le_rfl hw).trans (le_of_eq (by ring))
  calc
    _ ≤ ∑ _ ∈ S, D * (X : ℝ) ^ (η / 2) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1, hnX⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
      refine (hd n hn1).trans ?_
      gcongr
    _ ≤ 8 * ((X : ℝ) ^ (-η) * X / q) * (D * (X : ℝ) ^ (η / 2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [show -(η / 2) = -η + η / 2 by ring, Real.rpow_add hx0]
      ring

private theorem pay_cells {X q L : ℕ} {C σ η : ℝ}
    (hX : 1 ≤ X) (hC : 0 < C) (hη : 0 < η) (hs : 8 * η = σ)
    (hL : (L : ℝ) ≤ (2 / η + 2) * (X : ℝ) ^ (2 * η)) :
    (L : ℝ) ^ 3 * (C * ((X : ℝ) / q) * (X : ℝ) ^ (-σ)) ≤
      (2 / η + 2) ^ 3 * C * ((X : ℝ) / q) * (X : ℝ) ^ (-(η / 2)) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by positivity
  calc
    _ ≤ ((2 / η + 2) * (X : ℝ) ^ (2 * η)) ^ 3 *
        (C * ((X : ℝ) / q) * (X : ℝ) ^ (-σ)) := by gcongr
    _ = (2 / η + 2) ^ 3 * C * ((X : ℝ) / q) * (X : ℝ) ^ (2 * η * (3 : ℕ) + -σ) := by
      rw [Real.rpow_add hx0, Real.rpow_mul_natCast hx0.le]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith

/-- A power saving on every box implies a power saving against the exact
arithmetic-progression average, with a fixed fraction of the exponent. -/
theorem ap_of_box {θ σ : ℝ} (hθ : θ ≤ 3 / 4) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 8)
    (h : BoxSaving θ σ) : APSaving θ (σ / 16) := by
  obtain ⟨C,hC,hbox⟩ := h
  let η := σ / 8
  have he : 8 * η = σ := by unfold η; ring
  have he0 : 0 < η := by unfold η; positivity
  have he1 : η ≤ 1 / 4 := by linarith
  obtain ⟨D,hD,hd⟩ := tau3_le_rpow (η / 2) (by positivity)
  refine ⟨(2 / η + 2) ^ 3 * C + 16 * D, by positivity, ?_⟩
  intro X q a hX hq ha hqX
  apply error_of_classes hq
  intro b hb
  by_cases hq' : 2 ≤ q
  case neg =>
    rw [show q = 1 by omega]
    simp only [APCount, Nat.mod_one, sub_self, abs_zero]
    positivity
  have hx : 1 ≤ X := by omega
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hq'' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx' hθ)
  have hR : 1 ≤ 1 + (X : ℝ) ^ (-η) := le_add_of_nonneg_right (by positivity)
  obtain ⟨L,hL,hcost⟩ := cover hx he0
  have hgrid := comparison hR hL (q := q) (a := a) (b := b)
    (B := C * ((X : ℝ) / q) * (X : ℝ) ^ (-σ)) (by positivity)
    (fun u U v V w W hP => hbox X q u U v V w W hX hq' hqX hP a b ha hb)
  refine hgrid.trans ?_
  have hp := pay_fringe hx hq hq'' he0 he1 hD hd
  refine (add_le_add (add_le_add (pay_cells hx hC he0 he hcost) (hp a)) (hp b)).trans ?_
  rw [show σ / 16 = η / 2 by unfold η; ring]
  exact le_of_eq (by ring)

theorem box_saving (hp : Principal) (hl : Large) : BoxSaving (101 / 200) (1 / 500) := by
  obtain ⟨C, hC, H⟩ := uniform_box hp hl
  refine ⟨C, hC, ?_⟩
  intro X q u U v V w W hX hq hqX hprod a b ha hb
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine (H X q u U v V w W hX (by omega) hqX hprod a b ha hb).trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hq']
  calc
    _ ≤ (X : ℝ) ^ (493 / 1000 : ℝ) * (X : ℝ) ^ (101 / 200 : ℝ) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx, show (493 / 1000 : ℝ) + 101 / 200 = 1 + -(1 / 500) by norm_num,
        Real.rpow_add hx, Real.rpow_one]

theorem ap_saving (hp : Principal) (hl : Large) : APSaving (101 / 200) (1 / 8000) := by
  simpa only [show (1 / 500 : ℝ) / 16 = 1 / 8000 by norm_num] using
    ap_of_box (by norm_num : (101 / 200 : ℝ) ≤ 3 / 4)
      (by norm_num : (0 : ℝ) < 1 / 500) (by norm_num) (box_saving hp hl)

/-- Final form of the sharp-cutoff estimate conditional on the two other box estimates. -/
theorem tau3_of_boxes (hp : Principal) (hl : Large) :
    ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ X q a : ℕ, 2 ≤ X → 1 ≤ q → a.Coprime q →
        (q : ℝ) ≤ (X : ℝ) ^ ((58 : ℝ) / 115 - ε) →
        |(∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n % q = a % q), (tau3 n : ℝ)) -
          (1 / (q.totient : ℝ)) *
            (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n.Coprime q), (tau3 n : ℝ))| ≤
          C * ((X : ℝ) / q) * (X : ℝ) ^ (-δ) := by
  intro ε hε
  obtain ⟨C, hC, H⟩ := ap_saving hp hl
  refine ⟨1 / 8000, C, by norm_num, hC, ?_⟩
  intro X q a hX hq ha hqX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  exact H X q a hX hq ha (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith)))

end Dwork.Tau
