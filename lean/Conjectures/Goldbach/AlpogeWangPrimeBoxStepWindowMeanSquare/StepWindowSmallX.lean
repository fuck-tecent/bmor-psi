import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowResidualData
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowNumericalBudget

open Set Finset MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace StepWindowSmallX

open StepWindowRawData StepWindowResidualData StepWindowPhysicalSlice StepWindowDyadicAssembly
  StepWindowSparseMasks StepWindowWindowTiling StepWindowNumericalBudget
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem residual_outside (k X Z d : ℕ) (hX : 2≤X) (l u : Fin k → ℝ) (w : ℝ → ℝ)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X)
    (n : ℤ) (hn : n ∉ intSupport X) :
    residual k X Z d hX l u w hsup n = 0 := by
  have hw0 : w n = 0 := not_not.mp fun h => hn (intSupport_covers X hX w hsup n h)
  have hv : rawV k X Z hX l u w hsup n = 0 := by
    rw [rawV,weightedReal_apply,hw0,mul_zero,zero_mul]
  have hρ : modelR k X Z hX l u w hsup n = 0 := by
    rw [modelR,weightedReal_apply,hw0,mul_zero,zero_mul]
  simp [StepWindowResidualData.residual,weightedResidual,Finsupp.filter_apply,castComplex_apply,hv,hρ]

set_option maxHeartbeats 2400000 in
theorem card_support (X : ℕ) : (intSupport X).card = X := by
  rw [intSupport,Int.card_Icc]
  simp

set_option maxHeartbeats 2400000 in
private theorem product_le_prefix {k : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 1 ≤ p i)
    (i : Fin k) : p i ≤ ∏ j, p j := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hh : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, p j := by
    rw [show (1 : ℝ) = ∏ _j ∈ (Finset.univ : Finset (Fin k)).erase i, (1 : ℝ) by simp]
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => hp j)
  exact le_mul_of_one_le_left (zero_le_one.trans (hp i)) hh

set_option maxHeartbeats 2400000 in
private theorem CDF_bound {k : ℕ} (Z : ℕ) (l u : Fin k → ℝ) (y : ℝ)
    (hz : 2≤Z) (hy : y≤64) :
    |originalCDF (Z:ℝ) l u y| ≤ (64/Real.log (2 : ℝ))^k := by
  let K : Set (Fin k → ℝ) := Icc (fun _ => (2:ℝ)) (fun _ => (64:ℝ))
  let S := rawBox (Z : ℝ) l u y
  have hZ : (2:ℝ)≤Z := by exact_mod_cast hz
  have hsub : S ⊆ K := by
    intro p hp
    have hpi (i : Fin k) : (2:ℝ)≤p i := hZ.trans (hp.1 i).1
    exact ⟨hpi, fun i => (product_le_prefix p (fun j => (by norm_num : (1:ℝ) ≤2).trans (hpi j)) i).trans
      (hp.2.trans hy)⟩
  have hV : volume K=ENNReal.ofReal ((62:ℝ)^k) := by
    dsimp only [K]
    rw [Real.volume_Icc_pi]
    norm_num
    all_goals rw [prod_const,card_univ,Fintype.card_fin,ENNReal.ofReal_pow (by norm_num)]
  have hfin : volume K < ⊤ := by rw [hV]; exact ENNReal.ofReal_lt_top
  have hSm : volume S ≤ volume K := measure_mono hsub
  have hS : volume S < ⊤ := hSm.trans_lt hfin
  have hVol : volume.real S ≤ (62:ℝ)^k := by
    have h := ENNReal.toReal_mono hfin.ne hSm
    rw [hV, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  let c := (Real.log (2 : ℝ))⁻¹
  have hc0 : 0 ≤ c := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hb (p : Fin k → ℝ) (hp : p ∈ S) : ‖∏ i, (Real.log (p i))⁻¹‖ ≤ c^k := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin k, c := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have h := Real.log_le_log (by norm_num : (0:ℝ)<2) ((hsub hp).1 i)
        have hp0 : 0 ≤ Real.log (p i) := (Real.log_nonneg (by norm_num : (1:ℝ)≤2)).trans h
        rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp0)]
        exact inv_anti₀ (Real.log_pos one_lt_two) h
      _ = _ := by simp
  change ‖∫ p in S, ∏ i, (Real.log (p i))⁻¹‖ ≤ _
  have h := norm_setIntegral_le_of_norm_le_const hS hb
  refine h.trans ((mul_le_mul_of_nonneg_left hVol (pow_nonneg hc0 _)).trans ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  dsimp only [c]
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by norm_num) (Real.log_pos one_lt_two).le

set_option maxHeartbeats 2400000 in
theorem small_case (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X Z d H : ℕ) (hX : 2≤X) (hXs : X≤64) (hZ : 2≤Z) (hd : 0<d) (hDH : d*H≤X)
      (l u : Fin k → ℝ) (w : ℝ → ℝ) (hw : ∀ x, 0≤w x ∧ w x≤1)
      (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X),
      energy (residual k X Z d hX l u w hsup) d H ≤ C*(H : ℝ) := by
  let M := Real.log 64
  let B := 2*M*(64/Real.log (2 : ℝ))^k
  let K := M+64*B
  have hM : 0 ≤ M := Real.log_nonneg (by norm_num)
  have hL := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨4096*K^2+1,by positivity,?_⟩
  intro X Z d H hX hXs hZ hd hDH l u w hw hsup
  have hH64 : H≤64 := le_trans (Nat.le_mul_of_pos_left _ hd) (hDH.trans hXs)
  by_cases hH : H=0
  · rw [hH,energy_zero,Nat.cast_zero,mul_zero]
  have hH0 : 0 < H := Nat.pos_of_ne_zero hH
  have hd64 : (d:ℝ)≤64 := by exact_mod_cast (Nat.le_mul_of_pos_right d hH0).trans (hDH.trans hXs)
  have hXn : (2:ℝ)≤X := by exact_mod_cast hX
  have hX64 : (X:ℝ)≤64 := by exact_mod_cast hXs
  have hlog : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by linarith)
  have hlog' : Real.log (X:ℝ)≤M := Real.log_le_log (by linarith) hX64
  have hnrm : normalizer k X ≤ M :=
    (div_le_self hlog (by exact_mod_cast Nat.factorial_pos k)).trans hlog'
  let v := castComplex (rawV k X Z hX l u w hsup)
  let ρ := castComplex (modelR k X Z hX l u w hsup)
  have hV (n : ℤ) : ‖v n‖ ≤ M := by
    obtain ⟨hcn,hcb⟩ := count_bound Z X l u n
    have hnormal : 0 ≤ normalizer k X := div_nonneg hlog (Nat.cast_nonneg _)
    simp only [v,castComplex_apply,rawV,weightedReal_apply,Complex.norm_real]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hnormal (hw n).1) hcn)]
    calc
      _ ≤ normalizer k X*1*(k.factorial : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hw n).2 hnormal) hcb hcn (by positivity)
      _ = Real.log (X:ℝ) := by rw [mul_one,normalizer]; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      _ ≤ _ := hlog'
  have hρ (n : ℤ) : ‖ρ n‖ ≤ B := by
    simp only [ρ,castComplex_apply,modelR,weightedReal_apply,Complex.norm_real]
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ normalizer k X*w n from
      mul_nonneg (div_nonneg hlog (Nat.cast_nonneg _)) (hw n).1),Real.norm_eq_abs]
    by_cases hw0 : w n=0
    · simp [hw0,hB]
    · have hn := hsup hw0
      have hb₁ := CDF_bound Z l u (n:ℝ) hZ (hn.2.trans hX64)
      have hb₂ := CDF_bound Z l u ((n:ℝ)-1) hZ (by linarith [hn.2])
      have hlp (x y : ℝ) : |x-y| ≤ |x|+|y| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
      have hmass : |mass Z l u n| ≤ 2*(64/Real.log (2 : ℝ))^k := by
        unfold mass
        refine (hlp _ _).trans ?_
        linarith only [hb₁,hb₂]
      have hwb : normalizer k X*w n ≤ M := (mul_le_of_le_one_right
        (div_nonneg hlog (Nat.cast_nonneg _)) (hw n).2).trans hnrm
      refine (mul_le_mul hwb hmass (abs_nonneg _) hM).trans_eq ?_
      dsimp [B]
      ring
  have hφ : (1 : ℝ)≤d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hratio : (d : ℝ)/(d.totient : ℝ)≤64 :=
    (div_le_self (Nat.cast_nonneg _) hφ).trans hd64
  have hF (n : ℤ) : ‖residual k X Z d hX l u w hsup n‖ ≤ K := by
    refine (residual_point d v ρ n M B hM hB (hV n) (hρ n)).trans ?_
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hratio hB)
  have he := sparse_energy (residual k X Z d hX l u w hsup) (intSupport X) d H K hd hK
    (residual_outside k X Z d hX l u w hsup) (fun n _ => hF n)
  rw [card_support] at he
  refine he.trans ?_
  have hcastH : (H : ℝ)≤64 := by exact_mod_cast hH64
  have hh : (H : ℝ)^2*(X : ℝ) ≤ (4096 : ℝ)*(H : ℝ) := by
    have h1 : (H : ℝ)*(X : ℝ) ≤ 64*64 :=
      mul_le_mul hcastH hX64 (Nat.cast_nonneg _) (by norm_num)
    calc
      _ = (H : ℝ)*((H : ℝ)*X) := by ring
      _ ≤ (H : ℝ)*(64*64) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg K)).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) H])

end StepWindowSmallX
end
