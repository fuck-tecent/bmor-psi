import Conjectures.Goldbach.GrhGoldbachExceptionDensity
open Real Finset
namespace SharpRamanujan
lemma finite_tail (ε:ℝ) (he:0<ε) (he':ε<1/4) : ∃ C:ℝ,0<C ∧ ∀ Q T:ℕ,0<Q →
    (∑ q ∈ Ioc Q T,if Squarefree q then (1:ℝ)/(q.totient:ℝ)^3 else 0) ≤ C*(Q:ℝ)^(-2+2*ε) := by
  obtain ⟨A,hA,ht⟩ := GoldbachDensity.totient_ratio_bound (show 0<ε/3 by linarith)
  let u := fun q:ℕ=>(q:ℝ)^(-1-ε)
  have hu : Summable u := summable_nat_rpow.mpr (by linarith)
  have hu0 (q:ℕ) : 0≤u q := rpow_nonneg (Nat.cast_nonneg _) _
  let K := ∑' q,u q
  have hK : 0≤K := tsum_nonneg hu0
  refine ⟨A^3*(K+1),by positivity,?_⟩
  intro Q T hQ
  let R := (Q:ℝ)^(-2+2*ε)
  have hQp : (0:ℝ)<Q := by exact_mod_cast hQ
  have hR : 0≤R := rpow_nonneg hQp.le _
  calc
    _ ≤ ∑ q ∈ Ioc Q T,(A^3*R)*u q := by
      apply sum_le_sum
      intro q hq
      have hqt := (mem_Ioc.mp hq).1
      have hqp : (0:ℝ)<q := by exact_mod_cast hQ.trans hqt
      have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (hQ.trans hqt)
      split_ifs with hs
      · have hdiv := pow_le_pow_left₀ (div_nonneg hqp.le hφ.le) (ht q (hQ.trans hqt)) 3
        have hr : (q:ℝ)^(-2+2*ε) ≤ R := rpow_le_rpow_of_nonpos hQp (by exact_mod_cast hqt.le) (by linarith)
        calc
          _ = ((q:ℝ)/q.totient)^3/(q:ℝ)^3 := by field_simp
          _ ≤ (A*(q:ℝ)^(ε/3))^3/(q:ℝ)^3 := div_le_div_of_nonneg_right hdiv (by positivity)
          _ = A^3*((q:ℝ)^(-2+2*ε)*u q) := by
            rw [mul_pow,←rpow_mul_natCast hqp.le]
            dsimp only [u]
            rw [←rpow_add hqp]
            have hfac : (q:ℝ)^((ε/3)*(3:ℕ))/(q:ℝ)^3=(q:ℝ)^((-2+2*ε)+(-1-ε)) := by
              rw [←rpow_natCast (q:ℝ) 3,←rpow_sub hqp];congr 1 <;> ring
            linear_combination (A^3)*hfac
          _ ≤ _ := by rw [mul_assoc];gcongr
      · exact mul_nonneg (mul_nonneg (by positivity) hR) (hu0 _)
    _ ≤ (A^3*R)*K := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (hu.sum_le_tsum _ (fun q _=>hu0 q)) (by positivity)
    _ ≤ _ := by dsimp only [R];nlinarith only [mul_nonneg (pow_nonneg hA.le 3) hR]
end SharpRamanujan