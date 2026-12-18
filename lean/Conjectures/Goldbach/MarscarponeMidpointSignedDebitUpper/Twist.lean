import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Clean
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

namespace SignedDebit
open Filter Finset MidpointWindow GoldbachFourthMoment
open scoped Topology Classical
noncomputable section

def signq (q p : ℕ) [Fact q.Prime] : ℝ := quadraticChar (ZMod q) (p:ZMod q)

theorem sign_bound (q p : ℕ) [Fact q.Prime] : |signq q p| ≤ 1 := by
  unfold signq
  by_cases h : (p:ZMod q) = 0
  · simp [h]
  rcases quadraticChar_dichotomy h with h|h <;> simp [h]

theorem sign_theta :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [Fact q.Prime], 7 ≤ q →
      ∀ n A B : ℕ, q ≤ n → B ≤ n →
      |∑ p ∈ Ioc A B, primeWeight p * signq q p| ≤ C*Real.sqrt n * (Real.log n)^2 := by
  obtain ⟨C,hC,h⟩ := GoldbachGRHPrimeError.twisted_prime_interval LFunction_eq_zero_re
  refine ⟨C,hC,?_⟩
  intro q inst hq n A B hqn hbn
  let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one'
      (show ringChar (ZMod q) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)
    intro he
    have ht := congrArg (fun f : DirichletCharacter ℂ q => f a) he
    have hb : (-1:ℂ) = 1 := by
      simpa [χ,MulChar.ringHomComp_apply,ha,MulChar.one_apply a.isUnit] using ht
    norm_num at hb
  have ht := h q χ n (Order.succ A) B (by omega) hqn hbn
  rw [ite_eq_right hχ,sub_zero,Icc_succ_left_eq_Ioc] at ht
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  simpa only [Complex.ofReal_mul,signq,Complex.ofReal_intCast,χ,MulChar.ringHomComp_apply,
    Int.coe_castRingHom] using ht

theorem weighted_abs {A B : ℕ} (h : A ≤ B) (f w : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ i ≥ A, 0 ≤ w i) (hm : ∀ i ≥ A, w (i+1) ≤ w i)
    (hp : ∀ i ≥ A, i ≤ B → |∑ j ∈ Ioc A i, f j| ≤ K) :
    |∑ j ∈ Ioc A B, f j*w j| ≤ K*w A := by
  have lo := BandTail.weighted_prefix_lower A B f w K h hK hw hm
    (fun i hi hi' => (abs_le.mp (hp i hi hi')).1)
  have hi := BandTail.weighted_prefix_lower A B (fun j => -f j) w K h hK hw hm
    (fun i hi hi' => by rw [sum_neg_distrib,neg_le_neg_iff]; exact (abs_le.mp (hp i hi hi')).2)
  simp only [neg_mul,sum_neg_distrib,neg_le_neg_iff] at hi
  exact abs_le.mpr ⟨lo,hi⟩

theorem sign_reciprocal :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [Fact q.Prime], 7 ≤ q →
      ∀ n A B : ℕ, q ≤ n → 4 ≤ A → A ≤ B → B ≤ n →
      |∑ p ∈ (Ioc A B).filter Nat.Prime, signq q p / p| ≤ C*Real.sqrt n*(Real.log n)^2/A := by
  obtain ⟨C,hC,h⟩ := sign_theta
  refine ⟨C,hC,?_⟩
  intro q inst hq n A B hqn hA hab hbn
  let w (p : ℕ) := 1/((p:ℝ)*Real.log p)
  have hl (i : ℕ) (hi : A ≤ i) : 1 ≤ Real.log i := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<4)
      (show (4:ℝ) ≤ i by exact_mod_cast hA.trans hi)
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hh
    push_cast at hh
    linarith [Real.log_two_gt_d9]
  have hw (i : ℕ) (hi : A ≤ i) : 0 ≤ w i := by
    have := hl i hi
    unfold w
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hm (i : ℕ) (hi : A ≤ i) : w (i+1) ≤ w i := by
    have hi₀ : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hl₀ : 0 < Real.log i := by linarith [hl i hi]
    exact one_div_le_one_div_of_le (mul_pos hi₀ hl₀)
      (mul_le_mul (by norm_cast; omega) (Real.log_le_log hi₀ (by norm_cast; omega)) hl₀.le
        (Nat.cast_nonneg _))
  have hu := weighted_abs hab (fun p => primeWeight p*signq q p) w
    (show 0 ≤ C*Real.sqrt n*(Real.log n)^2 by positivity) hw hm
    (fun i _ hi => h q hq n A i hqn (hi.trans hbn))
  rw [sum_filter]
  have he (p : ℕ) : (if p.Prime then signq q p / p else 0) = primeWeight p * signq q p * w p := by
    by_cases hp : p.Prime
    · have hl' := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
      simp only [hp,ite_true,primeWeight,w]
      field_simp
    · simp [hp,primeWeight]
  simp_rw [he]
  refine hu.trans ?_
  unfold w
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast (show 0 < A by omega)) (le_mul_of_one_le_right (by positivity) (hl A le_rfl))

end
end SignedDebit
