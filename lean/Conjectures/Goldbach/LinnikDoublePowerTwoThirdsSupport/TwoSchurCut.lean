import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurPrime
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.HyperbolicCutoffFourier

/- TwoSchurCut -/
section

/-! One Fourier cutoff with a numerator depending on the long variable.
Adapted from kronos-00, LinnikK3GrhOutsideL2Mass.HyperbolicCutoffFourier.
In particular taking the minimum of the product and least-prime cutoffs
only requires a single harmonic envelope. -/
namespace Lin2
open MeasureTheory Finset LinnikK3Outside.SteppedVariance
open LinnikK3Outside.HyperbolicCutoffFourier
open scoped ComplexConjugate
noncomputable section
namespace SchurPrime
variable {M Z : ℕ} {R : Finset ℕ}

def mode (M Z : ℕ) (R : Finset ℕ) (L : ℕ → ℕ) (a : ℕ → ℂ)
    (r : ZMod (period Z)) (x : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ p ∈ R,
    leftMode Z (L m) r a m * basis Z r p * phase (((m*p:ℕ):ℝ)*x)

theorem mode_cont (M Z : ℕ) (R : Finset ℕ) (L : ℕ → ℕ) (a : ℕ → ℂ)
    (r : ZMod (period Z)) : Continuous (mode M Z R L a r) := by
  unfold mode phase
  fun_prop

theorem cut_expand (hR : R ⊆ Ico Z (2*Z)) (M : ℕ) (L : ℕ → ℕ) (a : ℕ → ℂ)
    (x : ℝ) :
    (∑ m ∈ Icc 1 M, ∑ p ∈ R, if m*p ≤ L m then a m * phase (((m*p:ℕ):ℝ)*x) else 0) =
      ∑ r : ZMod (period Z), (envelope Z r : ℂ) * mode M Z R L a r x := by
  simp only [mode, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun p hp => ?_
  calc
    _ = a m * phase (((m*p:ℕ):ℝ)*x) *
        ∑ r : ZMod (period Z), rawWeight Z (L m) r m * basis Z r p := by
      rw [fourier_indicator (mem_Icc.mp hm).1 (hR hp)]
      split <;> simp
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have hn := Complex.ofReal_ne_zero.mpr (envelope_pos Z r).ne'
      unfold leftMode
      field_simp

theorem mode_budget {F : ℝ} {a : ℕ → ℂ} (h : ∀ m ∈ Icc 1 M, ‖a m‖ ≤ F)
    (Z : ℕ) (L : ℕ → ℕ) (r : ZMod (period Z)) :
    (∑ m ∈ Icc 1 M, ‖leftMode Z (L m) r a m‖^2) ≤ (M:ℝ)*F^2 := by
  refine (sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_leftMode_le Z (L m) r a m).trans (h m hm)) 2).trans_eq ?_
  simp [Nat.card_Icc, nsmul_eq_mul]

end SchurPrime
open SchurPrime

theorem prime_cut_bound {N M Z : ℕ} (hM : 0 < M) (hZ : 0 < Z)
    {R : Finset ℕ} (hR : R ⊆ Ico Z (2*Z)) (hpR : ∀ p ∈ R, p.Prime)
    (s : ℝ) (L : ℕ → ℕ) {a : ℕ → ℂ} {F : ℝ} (hb : ∀ m ∈ Icc 1 M, ‖a m‖ ≤ F)
    {A : Set ℝ} (hA : MeasurableSet A) (ha : A ⊆ line) (P : Detector N A)
    {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ}
    (h0 : (∫ x in A, ‖f x‖ ^ 2) ≤ K)
    (h1 : ∀ r : ℕ, 0 < r → r*Z ≤ N →
      (∫ x in A, ‖f x‖ ^ 2 * ‖B Z ((r:ℝ)*(x+s))‖) ≤ K) :
    ‖∫ x in A, conj (f x) * (∑ m ∈ Icc 1 M, ∑ p ∈ R,
        if m*p ≤ L m then a m * phase (((m*p:ℕ):ℝ)*(x+s)) else 0)‖ ^ 2 ≤
      (1 + 2 * Real.log (2 * (Z:ℝ)))^2 * (2 * ((M:ℝ)*F^2) * K * P.primeCost Z) := by
  let V (r : ZMod (period Z)) := ∫ x in A, conj (f x) * mode M Z R L a r (x+s)
  have he : (∫ x in A, conj (f x) * (∑ m ∈ Icc 1 M, ∑ p ∈ R,
        if m*p ≤ L m then a m * phase (((m*p:ℕ):ℝ)*(x+s)) else 0)) =
      ∑ r : ZMod (period Z), (envelope Z r:ℂ) * V r := by
    have hi (r : ZMod (period Z)) : IntegrableOn
        (fun x => (envelope Z r:ℂ) * (conj (f x) * mode M Z R L a r (x+s))) A :=
      Schur.int_on ha (continuous_const.mul ((Complex.continuous_conj.comp hf).mul
        ((mode_cont M Z R L a r).comp (continuous_id'.add continuous_const))))
    simp only [V, ← integral_const_mul]
    rw [← integral_finsetSum univ (fun r _ => hi r)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [cut_expand hR M L a, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hK : 0 ≤ K := (integral_nonneg fun x => sq_nonneg ‖f x‖).trans h0
  have hP := P.primeCost_nonneg Z
  let J := 2 * ((M:ℝ)*F^2) * K * P.primeCost Z
  have hJ : 0 ≤ J := by unfold J; positivity
  have hv (r : ZMod (period Z)) : ‖V r‖ ^ 2 ≤ J := by
    refine (schur_prime hM hR hpR s (a := fun m => leftMode Z (L m) r a m)
      (b := basis Z r) (fun p _ => (norm_basis _ _ _).le) hA ha P hf h0 h1).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mode_budget hb Z L r) (by norm_num)) hK) hP
  rw [he]
  have hw : 0 ≤ ∑ r : ZMod (period Z), envelope Z r :=
    sum_nonneg fun r _ => (envelope_pos Z r).le
  refine (weighted_sum_norm_sq_le univ (envelope Z) (fun r _ => (envelope_pos Z r).le) V).trans ?_
  have hs := sum_le_sum (s := (univ : Finset (ZMod (period Z)))) fun r _ =>
    mul_le_mul_of_nonneg_left (hv r) (envelope_pos Z r).le
  rw [← sum_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs hw).trans ?_
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw (sum_envelope_le Z hZ) 2) hJ

end
end Lin2

end
