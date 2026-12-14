import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTClasses
open Finset Filter Real ChenCore
open scoped Classical
noncomputable section
namespace Boundary
variable {N d p l r q c k : ℕ} {S U : Finset ℕ}

lemma M_bound (hl : 2 ≤ l) (hr : l ≤ r) : 0 ≤ M l r ∧ M l r ≤ (r:ℝ)/log l := by
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hr' : (l:ℝ) ≤ r := by exact_mod_cast hr
  have hlog := log_pos (show (1:ℝ)<l by linarith)
  have ih : IntervalIntegrable (fun v : ℝ => (log v)⁻¹) MeasureTheory.volume (l:ℝ) r := (PrimeBV.continuousOn_inv_log (by linarith : (1:ℝ)<l) (b:=(r:ℝ))).intervalIntegrable_of_Icc hr'
  have il : IntervalIntegrable (fun v : ℝ => (log v)⁻¹) MeasureTheory.volume 2 (l:ℝ) := (PrimeBV.continuousOn_inv_log (by norm_num : (1:ℝ)<2) (b:=(l:ℝ))).intervalIntegrable_of_Icc hl'
  have he : M l r = ∫ v in (l:ℝ)..(r:ℝ), (log v)⁻¹ := by
    rw [M,PrimeBV.li2_eq_integral (hl'.trans hr'),PrimeBV.li2_eq_integral hl',
      ← intervalIntegral.integral_add_adjacent_intervals il ih,add_sub_cancel_left]
  rw [he]
  constructor
  · exact intervalIntegral.integral_nonneg hr' fun v hv =>
      inv_nonneg.mpr (log_nonneg (by linarith [hv.1]))
  apply le_trans (intervalIntegral.integral_mono_on hr' ih (intervalIntegrable_const
    (c:=(log l)⁻¹)) fun v hv => inv_anti₀ hlog (log_le_log (by positivity) hv.1))
  rw [intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (inv_nonneg.mpr hlog.le)

def invoice (r : ℕ) := ∑ i ∈ Icc 1 ⌊(r:ℝ)^(1/4:ℝ)⌋₊, maxPrimeAPError r i

lemma fee_sum (hS : ∀ p ∈ S, Nat.Prime p)
    (hlevel : ∀ U ⊆ S, U.card ≤ k → (modulus U:ℝ) ≤ (r:ℝ)^(1/4:ℝ)) :
    taxed (fee r) ∅ S k ≤ 2 * invoice r := by
  simp only [taxed,empty_union,← sum_filter,fee,←mul_sum,invoice]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let T := S.powerset.filter fun U => U.card ≤ k
  have hs (U : Finset ℕ) (hu : U ∈ T) : U ⊆ S := mem_powerset.mp (mem_filter.mp hu).1
  have hp (U : Finset ℕ) (hu : U ∈ T) : ∀ p ∈ U, Nat.Prime p := fun p h => hS p (hs _ hu h)
  have hj : Set.InjOn modulus T := by
    intro A hA B hB he
    exact (Nat.primeFactors_prod (hp A hA)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hp B hB)))
  have hm : T.image modulus ⊆ Icc 1 ⌊(r:ℝ)^(1/4:ℝ)⌋₊ := by
    intro q hq
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨mod_pos (hp U hu),Nat.le_floor (hlevel U (hs U hu) (mem_filter.mp hu).2)⟩
  have hi := sum_le_sum_of_subset_of_nonneg hm (fun i _ _ => PrimeBV.maxPrimeAPError_nonneg r i)
  rw [sum_image hj] at hi
  exact hi

lemma g_ok (hp : p.Prime) : 0 ≤ g p ∧ g p ≤ 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) (by linarith)
    |>.trans (show (1:ℝ)/1 ≤ 1 by norm_num)⟩

lemma finite_error (hl : 2 ≤ l) (hlr : l ≤ r) (hr : d*r < N) (hS : ∀ p ∈ S, Nat.Prime p)
    (hd : ∀ p ∈ S, ¬ p ∣ d) (hn : ∀ p ∈ S, ¬ p ∣ N)
    (hlevel : ∀ U ⊆ S, U.card ≤ k → (modulus U:ℝ) ≤ (r:ℝ)^(1/4:ℝ)) :
    |((layer (primes l r) (hit N d) ∅ S).card:ℝ) - M l r * survive g S| ≤
      2 * invoice r + M l r / (2:ℝ)^k * tilt g S := by
  have hh := brun (Ω:=primes l r) (P:=hit N d) (T:=∅) (E:=fee r) k (M_bound hl hlr).1
    (fun p hp => g_ok (hS p hp)) (by simp [dep]) (by simp) (by
      intro U hu _
      rw [empty_union]
      exact class_error hlr hr (fun p hp => hS p (hu hp)) (fun p hp => hd p (hu hp))
        (fun p hp => hn p (hu hp)))
  rw [show dep g ∅ = 1 by simp [dep],mul_one] at hh
  exact hh.trans (add_le_add_left (fee_sum hS hlevel) _)

end Boundary
end
