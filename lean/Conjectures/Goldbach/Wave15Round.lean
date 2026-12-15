import Mathlib
import Conjectures.Goldbach.Wave15Exact
import Conjectures.Goldbach.Wave15Energy

-- Combine the platform's exact inversion and energy identities before
-- taking absolute values, so only the two mixed terms need Cauchy-Schwarz.
private theorem dftPerturb {m : ℕ} {w : ℂ} {F G : ℕ → ℂ} {e c : ℝ}
    (hm : 0 < m) (hw : ‖w‖ = 1) (he : 0 ≤ e)
    (hF : (∑ k ∈ Finset.range m, ‖F k‖^2) = m*c)
    (hG : (∑ k ∈ Finset.range m, ‖G k-F k‖^2) ≤ m*e^2) :
    ‖(∑ k ∈ Finset.range m, w^k * G k^2)/(m : ℂ) -
      (∑ k ∈ Finset.range m, w^k * F k^2)/(m : ℂ)‖ ≤ 2*Real.sqrt c*e + e^2 := by
  have mh : (0 : ℝ) < m := by exact_mod_cast hm
  have cross := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range m)
    (fun k => ‖F k‖) (fun k => ‖G k - F k‖)
  rw [hF] at cross
  have mixed := cross.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul mh.le,Real.sqrt_mul mh.le,Real.sqrt_sq he,
      mul_mul_mul_comm,Real.mul_self_sqrt mh.le] at mixed
  rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ mh]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range m, (2*(‖F k‖*‖G k - F k‖) + ‖G k - F k‖^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub,norm_mul,norm_pow,hw,one_pow,one_mul,
        show G k^2 - F k^2 = 2*F k*(G k - F k) + (G k - F k)^2 by ring]
      apply (norm_add_le _ _).trans
      rw [norm_pow,norm_mul,norm_mul,Complex.norm_ofNat,mul_assoc]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [mixed,hG]

set_option maxHeartbeats 550000 in

theorem Conjectures.Goldbach.Wave15Round : (by
  classical
  exact
    ∀ (m : ℕ) (w : ℂ), 3 ≤ m → IsPrimitiveRoot w m →
    let I := Finset.range m
    let P := fun j : ℕ => Nat.Prime (2*j+1)
    let F := fun k : ℕ => ∑ j ∈ I, if P j then w^(j*k) else 0
    let R := (I.filter (fun j => P j ∧ P (m-1-j))).card
    let A := fun G : ℕ → ℂ => (∑ k ∈ I, w^k * (G k)^2)/(m : ℂ)
    ∀ G : ℕ → ℂ, (∑ k ∈ I, ‖G k-F k‖^2) ≤ 1/64 →
     ⌊(A G).re + 1/2⌋₊ = R) := by
  classical
  intro m w hm hw I P F R A G hG
  let e := 1 / (8 * Real.sqrt m)
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have mh : (0 : ℝ) < m := by linarith
  have ms := Real.sqrt_pos_of_pos mh
  have ep : 0 ≤ e := by unfold e; positivity
  have ee : e^2 = 1/(64*(m : ℝ)) := by
    unfold e
    rw [div_pow,mul_pow,Real.sq_sqrt mh.le]
    norm_num
  have hq : (1 : ℝ)/64 = (m : ℝ)*e^2 := by rw [ee]; field_simp
  have exactCount : A F = (R : ℂ) := Conjectures.Goldbach.Wave15Exact m w hm hw
  have near : ‖A G - (R : ℂ)‖ ≤ 2*Real.sqrt ((I.filter P).card : ℝ)*e+e^2 := by
    rw [← exactCount]
    exact dftPerturb (show 0 < m by omega) (hw.norm'_eq_one (by omega)) ep
      (Conjectures.Goldbach.Wave15Energy m w hm hw) (hG.trans_eq hq)
  have ub : ((I.filter P).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_filter_le I P).trans (Finset.card_range m).le
  have small : ‖A G - (R : ℂ)‖ < 1/2 := by
    have p : 2 * Real.sqrt m * e = 1/4 := by unfold e; field_simp; norm_num
    have t : e^2 ≤ 1/64 := by rw [ee]; apply one_div_le_one_div_of_le (by norm_num); linarith
    nlinarith only [near,p,t,mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ub) ep]
  have a := (Complex.abs_re_le_norm _).trans_lt small
  rw [Complex.sub_re,Complex.natCast_re,abs_lt] at a
  apply (Nat.floor_eq_iff (by linarith [show (0 : ℝ) ≤ R by positivity])).mpr
  constructor <;> linarith
