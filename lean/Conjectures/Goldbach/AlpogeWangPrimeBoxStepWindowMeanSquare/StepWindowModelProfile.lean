import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPhysicalSlice

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowModelProfile

open StepWindowPhysicalSlice

set_option maxHeartbeats 2500000 in
def cutoff (X : ℕ) (t : ℝ) : ℕ := ⌈(2*(X : ℝ))^t⌉₊

set_option maxHeartbeats 2500000 in
theorem cutoff_lower (X : ℕ) (t : ℝ) (hX : 2 ≤ X) (ht : 0 < t) :
    2 ≤ cutoff X t ∧ (X : ℝ)^t ≤ (cutoff X t : ℝ) := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hh : 1 < (2*(X : ℝ))^t := Real.one_lt_rpow (by linarith) ht
  have h2 : 1 < cutoff X t := Nat.lt_ceil.mpr (by simpa only [Nat.cast_one] using hh)
  exact ⟨h2,(Real.rpow_le_rpow (by positivity) (by linarith) ht.le).trans (Nat.le_ceil _)⟩

set_option maxHeartbeats 2500000 in
theorem cutoff_upper (X : ℕ) (t : ℝ) (hX : 64 ≤ X) (ht : t ≤ 1/6) :
    (cutoff X t : ℝ) ≤ (X : ℝ)/8 := by
  let x : ℝ := X
  have hx : 64 ≤ x := by dsimp only [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hp : (2*x)^(1/6 : ℝ) ≤ x/16 := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by positivity) _) (by positivity) (by norm_num : (0:ℝ)<6)).mp
    rw [← Real.rpow_mul (by positivity),show (1/6 : ℝ)*6 = 1 by norm_num,Real.rpow_one]
    change 2*x ≤ (x/16)^(6 : ℝ)
    norm_cast
    have h4 : 4 ≤ x/16 := by linarith
    have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) h4 5
    calc
      _ ≤ (4 : ℝ)^5*(x/16) := by norm_num; linarith
      _ ≤ (x/16)^5*(x/16) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (show (0:ℝ)≤2*x by positivity) t)
  have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2*x by linarith) ht
  change ((⌈(2*x)^t⌉₊ : ℕ) : ℝ) ≤ x/8
  linarith

set_option maxHeartbeats 2500000 in
private theorem log_step {x X : ℝ} (hX : 0 < X) (hx : X/8 ≤ x) :
    |Real.log (x+1)-Real.log x| ≤ 8/X := by
  have hx0 : 0 < x := (by positivity : 0<X/8).trans_le hx
  have hp : 0 < x+1 := by positivity
  have hn : 0 ≤ Real.log (x+1)-Real.log x := sub_nonneg.mpr (Real.log_le_log hx0 (by linarith))
  rw [abs_of_nonneg hn, ← Real.log_div hp.ne' hx0.ne']
  calc
    _ ≤ (x+1)/x-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 1/x := by field_simp <;> ring
    _ ≤ _ := (div_le_div_iff₀ hx0 hX).mpr (by linarith)

set_option maxHeartbeats 2500000 in
private theorem inv_log_step {x X : ℝ} (hX : 64 ≤ X) (hx : X/8 ≤ x) :
    |(Real.log (x+1))⁻¹-(Real.log x)⁻¹| ≤ (8/(Real.log 2)^2)/X := by
  have h2 : 2 ≤ x := by linarith
  have h20 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
  have hl' := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤x+1)
  have hP : (Real.log 2)^2 ≤ Real.log (x+1)*Real.log x := by
    rw [pow_two]
    exact mul_le_mul hl' hl h20.le (h20.le.trans hl')
  have hD := log_step (by linarith : 0<X) hx
  have h0 : (0:ℝ) ≤ Real.log (x+1)-Real.log x := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  rw [abs_of_nonneg h0] at hD
  have he : (Real.log (x+1))⁻¹-(Real.log x)⁻¹ =
      -(Real.log (x+1)-Real.log x)/(Real.log (x+1)*Real.log x) := by
    field_simp [(h20.trans_le hl).ne',(h20.trans_le hl').ne']
    <;> ring
  rw [he,abs_div,abs_neg,abs_of_nonneg h0,abs_of_pos (mul_pos (h20.trans_le hl') (h20.trans_le hl))]
  calc
    _ ≤ (8/X)/(Real.log (x+1)*Real.log x) := div_le_div_of_nonneg_right hD (mul_nonneg (h20.le.trans hl') (h20.le.trans hl))
    _ ≤ (8/X)/(Real.log 2)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hP
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
def logSize (X : ℕ) : ℝ := max 1 ((2*Real.log (X : ℝ)+1-Real.log 2)/Real.log 2)

set_option maxHeartbeats 2500000 in
def valBudget (k X : ℕ) : ℝ := (Real.log (2 : ℝ))⁻¹*(logSize X)^k

set_option maxHeartbeats 2500000 in
def stepBudget (k X : ℕ) : ℝ := (16/(Real.log (2 : ℝ))^2)*(logSize X)^k

set_option maxHeartbeats 2500000 in
theorem density_profile (k X Z : ℕ) (l u : Fin (k+1) → ℝ)
    (hX : 64 ≤ X) (hZ : 2 ≤ Z) (hZX : (Z : ℝ) ≤ (X : ℝ)/8)
    (hbox : ∀ i, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 2)
    (h1 : k = 0 → ∀ i, l i = 0 ∧ u i = 2) :
    let lp := fun i => Real.exp (l i*Real.log (X : ℝ))
    let up := fun i => Real.exp (u i*Real.log (X : ℝ))
    ∃ (f : ℝ → ℝ), ContinuousOn f (Icc ((X : ℝ)/8) ((X : ℝ)+1)) ∧
      (∀ x ∈ Icc ((X : ℝ)/8) ((X : ℝ)+1), |f x| ≤ valBudget k X) ∧
      (∀ x, ((X : ℝ)/8) ≤ x → x+1 ≤ (X : ℝ)+1 → |f (x+1)-f x| ≤ stepBudget k X/(X : ℝ)) ∧
      (∀ a b, 0 < a → a ≤ b → originalCDF (Z : ℝ) lp up b-originalCDF (Z : ℝ) lp up a =
        ∫ x in Set.Ioc a b, f x) := by
  intro lp up
  let lo := Real.log (2 : ℝ)
  let hi := 2*Real.log (X : ℝ)+1
  let u' (i : Fin (k+1)) := max lo (u i*Real.log (X : ℝ))
  let l' (i : Fin (k+1)) := min (u' i) (max (Real.log (Z : ℝ)) (l i*Real.log (X : ℝ)))
  let I (i : Fin (k+1)) := Set.Ico (l' i) (u' i)
  let G := profile k I
  let f (x : ℝ) := G (Real.log x)
  have hx : (64 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : 0 < (X : ℝ) := by linarith
  have hℓ : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hlo : 0 < lo := Real.log_pos one_lt_two
  have hxlo : lo ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hhi : lo < hi := by dsimp [hi]; linarith
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hzlo : lo ≤ Real.log (Z : ℝ) := Real.log_le_log (by norm_num) hZr
  have hparam (i : Fin (k+1)) : lo ≤ l' i ∧ l' i ≤ u' i ∧ u' i ≤ hi := by
    refine ⟨le_min (le_max_left _ _) (hzlo.trans (le_max_left _ _)),min_le_left _ _,?_⟩
    apply max_le hhi.le
    have hp := mul_le_mul_of_nonneg_right (hbox i).2.2 hℓ
    dsimp [hi]; linarith
  have hI (i : Fin (k+1)) : MeasurableSet (I i) ∧ I i ⊆ Icc lo hi :=
    ⟨measurableSet_Ico,fun _ hp => ⟨(hparam i).1.trans hp.1, hp.2.le.trans (hparam i).2.2⟩⟩
  have he (i) (p : ℝ) : (Z : ℝ) ≤ p ∧ p ∈ Set.Ico (lp i) (up i) ↔ 0 < p ∧ Real.log p ∈ I i := by
    apply normalized_interval hZr (Real.exp_pos _) (Real.exp_pos _)
    · simp only [u',lo,up,Real.log_exp]
    · simp only [l',lp,Real.log_exp]
  have hmodel := volume_profile k (Z : ℝ) lp up I hi hZr hhi hI he
  have hQ : 1 ≤ logSize X := le_max_left _ _
  cases k with
  | zero =>
    have hsingle (x : ℝ) (hx1 : (X : ℝ)/8 ≤ x) (hx2 : x ≤ (X : ℝ)+1) :
        f x = (Real.log x)⁻¹ := by
      let i : Fin (0+1) := 0
      have hIeq : I = (fun _ => I i) := by
        funext j
        have he : j=i := Fin.eq_zero j
        rw [he]
      have hbx := h1 rfl i
      have hLp : lp i=1 := by simp [lp,hbx.1]
      have hUp : up i=(X : ℝ)^2 := by
        simp only [up,hbx.2]
        rw [show (2:ℝ)*Real.log (X:ℝ)=Real.log (X:ℝ)+Real.log (X:ℝ) by ring,
          Real.exp_add,Real.exp_log hX0,pow_two]
      have hX2 : (X : ℝ)+1 < (X : ℝ)^2 := by nlinarith
      have hIns : Real.log x ∈ I i := ((he i x).mp ⟨hZX.trans hx1,
        ⟨by rw [hLp]; linarith,by rw [hUp]; exact hx2.trans_lt hX2⟩⟩).2
      change profile 0 I (Real.log x) = _
      rw [hIeq,single_profile,ite_eq_left hIns]
    refine ⟨f,?_,?_,?_,hmodel⟩
    · have hf1 : ContinuousOn Real.log (Icc ((X : ℝ)/8) ((X : ℝ)+1)) :=
        Real.continuousOn_log.mono (fun x hx' => (by linarith [hx'.1,hx] : 0<x).ne')
      have hf2 := hf1.inv₀ (fun x hx' => (Real.log_pos (by linarith [hx'.1,hx])).ne')
      exact hf2.congr (fun x hx' => hsingle x hx'.1 hx'.2)
    · intro x hx'
      rw [hsingle x hx'.1 hx'.2]
      have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith [hx'.1] : (2:ℝ)≤x)
      rw [abs_of_nonneg (inv_nonneg.mpr (hlo.le.trans h))]
      simpa [valBudget,lo] using inv_anti₀ hlo h
    · intro x hx' hx''
      rw [hsingle x hx' (by linarith),hsingle (x+1) (by linarith) hx'']
      refine (inv_log_step hx hx').trans ?_
      simp only [stepBudget,pow_zero,mul_one]
      have h := Real.log_pos (show (1:ℝ)<2 by norm_num)
      gcongr <;> norm_num
  | succ k =>
    have hp := smooth_profile k lo hi l' u' hlo hhi hparam
    have hC : 0 ≤ (2/lo^2)*((hi-lo)/lo)^k := by positivity
    have hLip : LipschitzWith ⟨(2/lo^2)*((hi-lo)/lo)^k,hC⟩ G := by
      apply (lipschitzWith_iff_dist_le_mul (K := ⟨_,hC⟩) (f := G)).mpr
      intro s t
      rw [Real.dist_eq,Real.dist_eq]
      exact hp.2 s t
    refine ⟨f,?_,?_,?_,hmodel⟩
    · exact hLip.continuous.comp_continuousOn
        (Real.continuousOn_log.mono (fun x hx' => (by linarith [hx'.1,hx] : 0<x).ne'))
    · intro x _
      have hbound := hp.1 (Real.log x)
      rw [show f x = G (Real.log x) from rfl,abs_of_nonneg hbound.1]
      refine hbound.2.trans ?_
      change lo⁻¹*((hi-lo)/lo)^(k+1) ≤ lo⁻¹*(logSize X)^(k+1)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (inv_nonneg.mpr hlo.le)
    · intro x hx' _
      refine (hp.2 _ _).trans ?_
      have hh : ((hi-lo)/lo)^k ≤ (logSize X)^(k+1) := by
        calc
          _ ≤ (logSize X)^k := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
          _ ≤ _ := pow_le_pow_right₀ hQ (by omega)
      calc
        _ ≤ ((2/lo^2)*((hi-lo)/lo)^k)*(8/(X : ℝ)) := mul_le_mul_of_nonneg_left (log_step hX0 hx') hC
        _ ≤ ((2/lo^2)*(logSize X)^(k+1))*(8/(X : ℝ)) := by gcongr
        _ = _ := by dsimp [stepBudget,lo]; ring

end StepWindowModelProfile
end
