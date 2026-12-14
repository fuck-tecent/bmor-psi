import Conjectures.Goldbach.Ogp05Divisor.AdAInner
import Conjectures.Goldbach.Anon05Sign.AsPDist

open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical ComplexConjugate
noncomputable section
namespace Dv05Aux
namespace Repel

lemma lift_twist {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m) {k : ℕ} (hk : 0 < k) :
    Twist q (fun z => χ z ^ k) (k*m) := by
  refine ⟨h.nz, fun a b hab => by rw [h.periodic _ _ hab],fun a b => by rw [h.mul,mul_pow],
    fun a ha => by simp [h.vanishes a ha, hk.ne'], fun u hu => ?_⟩
  rw [mul_comm (k:ℤ), zpow_mul, zpow_natCast, ← mul_pow,h.units u hu,one_pow]

lemma lift_wave (χ : Fn) (m : ℤ) (t : ℝ) (z : G) {k : ℕ} (hk : 0 < k) :
    wave (fun a => χ a ^ k) (k*m) (k*t) z = wave χ m t z ^ k := by
  by_cases hz : z = 0
  · simp [hz,hk.ne']
  simp only [wave,ite_eq_right hz,rot_eq,mul_pow,← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma near (u : ℝ) : ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 10^12 ∧
    ‖phase u ^ k - 1‖ ≤ 1 / 10^11 := by
  obtain ⟨k,hk,hb,hd⟩ := Real.exists_nat_abs_mul_sub_round_le (u / (2*π))
    (show 0 < (10:ℕ)^12 by norm_num)
  refine ⟨k,hk,by exact_mod_cast hb,?_⟩
  let n := round (↑k * (u / (2*π)))
  let a := (k : ℝ) * (u / (2*π)) - n
  have ha : |a| ≤ 1 / ((10:ℝ)^12 + 1) := by exact_mod_cast hd
  have ha' : a*(2*π) = (k:ℝ)*u - n*(2*π) := by
    dsimp only [a]
    field_simp
  have he : phase u ^ k = Complex.exp (Complex.I * (↑(a*(2*π)) : ℂ)) := by
    rw [phase, ←Complex.exp_nat_mul, ha']
    have hsub : Complex.I * (↑((k:ℝ)*u - n*(2*π)) : ℂ) =
        (k:ℂ)*(Complex.I * (u:ℂ)) - n*(2*(π:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [hsub, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I,div_one]
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  refine (mul_le_mul ha (by linarith [Real.pi_le_four] : 2*π ≤ 8) (by positivity)
    (by positivity)).trans (by norm_num)

lemma pow_diff {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖w^k - z^k‖ ≤ k * ‖w-z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul,
      show w^k*w-z^k*z = (w^k-z^k)*w + z^k*(w-z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ih) le_rfl

lemma loss_nn {w : ℂ} (u : ℝ) (hw : ‖w‖ ≤ 1) : 0 ≤ 1 - (phase u * star w).re := by
  refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
  rwa [norm_mul,phase_abs,norm_star,one_mul]

lemma loss_lift {u : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    {k : ℕ} (hk : (k:ℝ) ≤ 10^12) (hz : ‖phase u ^ k - 1‖ ≤ 1/10^11) :
    1 - (w^k).re ≤ 2/10^11 + 10^38 * (1 - (phase u * star w).re) := by
  have hd : ‖w - phase u‖ ^ 2 ≤ 2 * (1 - (phase u * star w).re) := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h1 := congrArg (fun a : ℝ => a ^ 2) (phase_abs u)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h' h1 ⊢
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im]
    linarith
  have he : 1 - (w^k).re ≤ 10^12 * ‖w-phase u‖ + 1 / 10^11 := by
    rw [← Complex.one_re,← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (phase u ^ k) _).trans (add_le_add ?_ hz)
    exact (pow_diff (phase_abs u) hw k).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  linarith only [hd,he,sq_nonneg (10^12 * ‖w-phase u‖ - 1 / 10^11),sq_nonneg ‖w-phase u‖]

lemma lift_cost {X : ℝ} (hx : 0 ≤ X)
    (hs : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) ≤ 2 * log (log X))
    {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m)
    {t u : ℝ} {k : ℕ} (hk : 0 < k) (hk' : (k:ℝ) ≤ 10^12)
    (hz : ‖phase u ^ k - 1‖ ≤ 1/10^11)
    (hcost : B2.twistLoss X (F u) 0 χ m t ≤ (1 / 10^50) * log (log X))
    (hl : 0 ≤ log (log X)) :
    (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1 - (wave (fun z => χ z ^ k) (k*m) (k*t) p).re)/N p) ≤
      (0.001/100:ℝ)^2 * log (log X) := by
  have hsub : gPrimaryPrimes ⌊X⌋₊ ⊆ gPrimeBall ⌊X⌋₊ := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimeBall.mpr ⟨hp.2,he⟩
  calc
    _ ≤ 2/10^11 * (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) + 10^38 *
        (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re)/N p) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      refine sum_le_sum ?_
      intro p _
      rw [lift_wave χ m t p hk, ←mul_div_assoc,←mul_div_assoc,mul_one,←add_div]
      exact div_le_div_of_nonneg_right (loss_lift (wave_bound h t p) hk' hz) (N_nn p)
    _ ≤ 2/10^11 * (2 * log (log X)) + 10^38 *
        (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re)/N p) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub ?_) (by positivity))
      intro p _ _
      exact div_nonneg (loss_nn u (wave_bound h t p)) (N_nn p)
    _ ≤ _ := by
      rw [phase_loss u χ m t X hx] at hcost
      linarith only [hcost,hl]

end Repel
end Dv05Aux
