import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRawData
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowModelBV

open Set Finset MeasureTheory
open scoped BigOperators Interval
noncomputable section
namespace StepWindowActualBV

open StepWindowModelBV StepWindowPhysicalSlice StepWindowRawData

set_option maxHeartbeats 2500000 in
theorem locally_smooth_weighted_model {k : ℕ} (Z X : ℕ) (l u : Fin k → ℝ)
    (w f : ℝ → ℝ) (hX : 64 ≤ X) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X)
    (hLip : ∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfc : ContinuousOn f (Icc ((X : ℝ)/8) ((X : ℝ)+1)))
    (hfb : ∀ x ∈ Icc ((X : ℝ)/8) ((X : ℝ)+1), |f x| ≤ B)
    (hfs : ∀ x, ((X : ℝ)/8) ≤ x → x+1 ≤ (X : ℝ)+1 → |f (x+1)-f x| ≤ D/(X : ℝ))
    (hmodel : ∀ a b : ℝ, 0 < a → a ≤ b →
      originalCDF (Z : ℝ) l u b-originalCDF (Z : ℝ) l u a = ∫ x in Ioc a b, f x) :
    let κ := normalizer k X
    let ρ := weightedReal k X (by omega) w hsup (mass Z l u)
    (∀ n : ℤ, |ρ n| ≤ κ*B) ∧
      (∑' n : ℤ, |ρ (n+1)-ρ n|) ≤ κ*(2*D+2000*B) := by
  intro κ ρ
  let T := Finset.Icc (((X/4 : ℕ) : ℤ)-1) (X : ℤ)
  have hxR : (64 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : 0 < (X : ℝ) := by linarith
  have hk0 : 0 ≤ κ := div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  have hdIV : 4*(X/4)+(Nat.mod X 4)=X := Nat.div_add_mod X 4
  have hmIV : (Nat.mod X 4) < 4 := Nat.mod_lt X (by decide)
  have hcIV : 4*((X/4 : ℕ) : ℝ)+((Nat.mod X 4) : ℕ) = X := by exact_mod_cast hdIV
  have hmIV' : (((Nat.mod X 4) : ℕ) : ℝ) < 4 := by exact_mod_cast hmIV
  have tw (n : ℤ) (hn : w n ≠ 0 ∨ w (((n+1 : ℤ) : ℝ)) ≠ 0) : n ∈ T := by
    change n ∈ Finset.Icc (((X/4 : ℕ) : ℤ)-1) (X : ℤ)
    apply Finset.mem_Icc.mpr
    rcases hn with h|h
    · have hm := hsup h
      have hdiv : ((X/4 : ℕ) : ℤ) ≤ n := by
        have hN : ((X/4 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith [hm.1,(Nat.cast_nonneg ((Nat.mod X 4)) : (0 : ℝ)≤_)]
        apply (Int.cast_le (R := ℝ)).mp
        simpa only [Int.cast_natCast] using hN
      exact ⟨by omega,by exact_mod_cast hm.2⟩
    · have hm := hsup h
      have hdiv : ((X/4 : ℕ) : ℤ) ≤ n+1 := by
        have hN : ((X/4 : ℕ) : ℝ) ≤ ((n+1 : ℤ) : ℝ) := by
          linarith [hm.1,(Nat.cast_nonneg ((Nat.mod X 4)) : (0 : ℝ)≤_)]
        apply (Int.cast_le (R := ℝ)).mp
        simpa only [Int.cast_natCast] using hN
      have he : n+1 ≤ (X : ℤ) := by exact_mod_cast hm.2
      exact ⟨by omega,by omega⟩
  have limits (n : ℤ) (hn : n ∈ T) : ((X : ℝ)/8) ≤ (n : ℝ)-1 ∧ (n : ℝ) ≤ (X : ℝ) := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
    have ha' : ((X/4 : ℕ) : ℝ)-1 ≤ (n : ℝ) := by exact_mod_cast ha
    have hb' : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hb
    exact ⟨by linarith,hb'⟩
  have m_eq (n : ℤ) (hn : n ∈ T) : mass Z l u n = cellMass f n := by
    obtain ⟨hh,_⟩ := limits n hn
    unfold mass cellMass
    rw [hmodel _ _ (by linarith) (by linarith),intervalIntegral.integral_of_le (by linarith)]
  have mb (n : ℤ) (hn : n ∈ T) : |mass Z l u n| ≤ B := by
    rw [m_eq n hn]
    apply cellMass_bound
    intro x hx
    obtain ⟨lo,hi⟩ := limits n hn
    exact hfb x ⟨lo.trans hx.1.le, hx.2.trans (by linarith)⟩
  have ms (n : ℤ) (hn : n ∈ T) : |mass Z l u (n+1)-mass Z l u n| ≤ D/(X : ℝ) := by
    obtain ⟨lo,hi⟩ := limits n hn
    have he : mass Z l u (n+1) = cellMass f (n+1) := by
      unfold mass cellMass
      rw [hmodel _ _ (by push_cast; linarith) (by linarith),intervalIntegral.integral_of_le (by linarith)]
    rw [he,m_eq n hn]
    refine cellMass_step f n _ ?_ ?_ ?_
    · exact (hfc.mono (Set.Icc_subset_Icc lo (by linarith))).intervalIntegrable_of_Icc (by linarith)
    · exact (hfc.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)
    · intro x hx
      exact hfs x (lo.trans hx.1.le) (by linarith [hx.2])
  have htBound : ((T.card : ℕ) : ℝ) ≤ 2*(X : ℝ) := by
    have hT : T.card ≤ 2*X := by
      change (Finset.Icc (((X/4 : ℕ) : ℤ)-1) (X : ℤ)).card ≤ _
      rw [Int.card_Icc]
      omega
    exact_mod_cast hT
  have hρ (n : ℤ) : ρ n = (κ*w n)*mass Z l u n := rfl
  have hzero (n : ℤ) (hn : n ∉ T) : ρ (n+1)=ρ n := by
    have hw0 : w n=0 := not_not.mp fun hh => hn (tw n (Or.inl hh))
    have hw1 : w (((n+1 : ℤ) : ℝ))=0 := not_not.mp fun hh => hn (tw n (Or.inr hh))
    simp only [hρ,hw0,hw1,mul_zero,zero_mul]
  have hwm (n : ℤ) : |κ*w n| ≤ κ := by
    rw [abs_mul,abs_of_nonneg hk0,abs_of_nonneg (hw _).1]
    exact mul_le_of_le_one_right hk0 (hw _).2
  refine ⟨?_,?_⟩
  · intro n
    by_cases hh : w n=0
    · rw [hρ,hh,mul_zero,zero_mul,abs_zero]
      positivity
    · rw [hρ,abs_mul]
      exact mul_le_mul (hwm n) (mb n (tw n (Or.inl hh))) (abs_nonneg _) hk0
  · have hvar : ∀ n ∈ T, |κ*w (((n+1 : ℤ) : ℝ))-κ*w n| ≤ κ*(1000/(X : ℝ)) := by
      intro n hn
      rw [← mul_sub,abs_mul,abs_of_nonneg hk0]
      refine mul_le_mul_of_nonneg_left ((hLip _ _).trans_eq ?_) hk0
      simp only [Int.cast_add,Int.cast_one,add_sub_cancel_left,abs_one,mul_one]
    have hv := weighted_tv ρ (fun n : ℤ => κ*w n) (mass Z l u) T ∅ κ
      (κ*(1000/(X : ℝ))) B (D/(X : ℝ)) 0 hk0 (by positivity) hB (by positivity) le_rfl
        hρ hzero (fun n _ => hwm (n+1)) hvar mb (fun n hn _ => ms n hn) (by simp)
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at hv
    refine hv.trans ((mul_le_mul_of_nonneg_right htBound (by positivity)).trans_eq ?_)
    field_simp [hX0.ne']
    <;> ring

end StepWindowActualBV
end
