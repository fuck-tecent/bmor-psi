import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JEuler
import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JSieve
open Real Finset RootPrime JHarmonic
open scoped Classical
noncomputable section
namespace JT
variable {y x : ℝ} {s : Finset ℕ}

def scale (x : ℝ) := log x/256

lemma scale_pos (hx : 16≤x) : 0<scale x := div_pos (log_pos (by linarith)) (by norm_num)
lemma scale_cut (hx : 16≤x) : exp (scale x) ≤ x/4 := by
  have hx0 : 0<x := by linarith
  have ho := log_pos (show 1<x by linarith)
  apply le_trans (exp_le_exp.mpr (show scale x ≤ log x/2 by unfold scale; linarith))
  rw [exp_half,exp_log hx0]
  nlinarith [sq_sqrt hx0.le,sqrt_nonneg x]

lemma scale_err (hx : 16≤x) (m : ℕ) (hm : 1 ≤ m) (hm' : m≤3) :
    exp (48*scale x) ≤ 384*√x/(log x)^m := by
  have hx0 : 0<x := by linarith
  have hl := log_pos (show 1<x by linarith)
  have he : (log x)^m ≤ 384*exp (log x/4) := by
    have h := Real.pow_div_factorial_le_exp (log x/4) (show 0≤log x/4 by positivity) m
    interval_cases m <;> norm_num [Nat.factorial] at * <;>
      linarith only [h,exp_pos (log x/4)]
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [mul_left_comm,←exp_add,←exp_log hx0] -- avoid rewriting every x
  simp only [log_exp]
  rw [←exp_half]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold scale; rw [log_exp]; linarith)) (by norm_num)

lemma removed (hy : 0<y) (hs : V s) :
    (∏ p ∈ pool y \ s,base p) ≤ 32/y * (D s :ℝ)/(D s).totient := by
  have h0 := dpos hs
  have h1 : (0:ℝ)<(D s).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr h0)
  have hb (t : Finset ℕ) (ht : V t) : 0 ≤ ∏ p ∈ t, base p :=
    prod_nonneg fun p hp => (by norm_num : (0:ℝ)≤1/2).trans (lower (ht p hp).1)
  have hp : (∏ p ∈ s,base p) ≤ ∏ p ∈ pool y ∩ s,base p := by
    apply prod_le_prod_of_subset_of_le_one₀ inter_subset_right
    · intro p hp
      exact (by norm_num : (0:ℝ)≤1/2).trans (lower (hs p hp).1)
    intro p _ _
    unfold base
    exact sub_le_self _ (by positivity)
  have he : ((D s).totient:ℝ) = (D s :ℝ) * ∏ p ∈ s,base p := by
    rw [phi hs,D,Nat.cast_prod,←prod_mul_distrib]
    refine prod_congr rfl fun p h => ?_
    have hq : (0:ℝ)<p := Nat.cast_pos.mpr (hs p h).1.pos
    unfold base
    field_simp
  rw [le_div_iff₀ h1,he,mul_left_comm,mul_comm (32/y)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left hp (hb _ ((valid _).mono sdiff_subset)))
  change (∏ p ∈ pool y \ s,base p) * (∏ p ∈ pool y ∩ s,base p) ≤ 32 / y
  rw [show pool y \ s = pool y \ (pool y ∩ s) by ext p; simp,prod_sdiff inter_subset_left]
  exact base_pool hy

end JT
