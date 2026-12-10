import Mathlib

open Finset MeasureTheory AddCircle Set
open scoped BigOperators

private noncomputable def ep (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

private theorem ep_add (x y : ℝ) : ep (x+y) = ep x * ep y := by
  unfold ep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem ep_int (n : ℤ) : ep (n : ℝ) = 1 := by
  unfold ep
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

private theorem ep_re (x : ℝ) : (ep x).re = Real.cos (2*Real.pi*x) := by
  exact Complex.exp_ofReal_mul_I_re _

private theorem window_lower {d H : ℕ} {w α : ℝ} {a : ℤ}
    (hw : 0 < w) (hH : (H : ℝ) ≤ 1/(8*w)+1)
    (ha : |(d : ℝ)*α-(a : ℝ)| ≤ w) :
    (H : ℝ)/2 ≤ ‖∑ j ∈ range H, ep (-((d : ℝ)*(j : ℝ)*α))‖ := by
  have hpoint (j : ℕ) (hj : j ∈ range H) :
      1/2 ≤ (ep (-((d : ℝ)*(j : ℝ)*α))).re := by
    have hj' : (j : ℝ)+1 ≤ H := by exact_mod_cast (show j+1 ≤ H from mem_range.mp hj)
    have hjw : (j : ℝ)*w ≤ 1/8 := by
      have hh : (j : ℝ) ≤ 1/(8*w) := by linarith
      have := (le_div_iff₀ (by positivity : 0 < 8*w)).mp hh
      linarith
    let x := -(j : ℝ)*((d : ℝ)*α-(a : ℝ))
    have hx : |x| ≤ 1/8 := by
      dsimp [x]
      rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg j)]
      exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg j)).trans hjw
    have hh : -((d : ℝ)*(j : ℝ)*α) = x + (((-(j : ℤ)*a : ℤ)) : ℝ) := by
      dsimp [x]; push_cast; ring
    rw [hh,ep_add,ep_int,mul_one,ep_re,← Real.cos_abs,← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left hx (le_of_lt Real.pi_pos),Real.pi_pos]
  calc
    (H : ℝ)/2 = ∑ _j ∈ range H, (1/2 : ℝ) := by simp; ring
    _ ≤ ∑ j ∈ range H, (ep (-((d : ℝ)*(j : ℝ)*α))).re := sum_le_sum hpoint
    _ = (∑ j ∈ range H, ep (-((d : ℝ)*(j : ℝ)*α))).re := by rw [Complex.re_sum]
    _ ≤ _ := Complex.re_le_norm _

private noncomputable def winPoly (a : ℤ →₀ ℂ) (d H : ℕ) : C(UnitAddCircle, ℂ) :=
  ∑ j ∈ range H, ∑ n ∈ a.support, a n • fourier (n-(d : ℤ)*(j : ℤ))

private theorem winCoeff (a : ℤ →₀ ℂ) (d H : ℕ) (s : ℤ) :
    fourierCoeff (winPoly a d H) s = ∑ j ∈ range H, a (s+(d : ℤ)*(j : ℤ)) := by
  classical
  have hsum {ι : Type} (S : Finset ι) (f : ι → C(UnitAddCircle,ℂ)) :
      fourierCoeff (∑ i ∈ S, f i : C(UnitAddCircle,ℂ)) s =
      ∑ i ∈ S, fourierCoeff (f i) s := by
    have hh := congrFun (fourierCoeff.sum (T := 1) S (fun i => ⇑(f i))
      (fun i _ => (f i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) s
    simpa only [ContinuousMap.coe_sum, Finset.sum_apply] using hh
  rw [winPoly, hsum]
  apply sum_congr rfl
  intro j _
  rw [hsum]
  let k := s+(d : ℤ)*(j : ℤ)
  have term (n : ℤ) : fourierCoeff (T := 1) (a n • fourier (n-(d : ℤ)*(j : ℤ)) : C(UnitAddCircle,ℂ)) s =
      if n = k then a n else 0 := by
    change fourierCoeff (T := 1) (fun x => a n * fourier (n-(d : ℤ)*(j : ℤ)) x) s = _
    rw [fourierCoeff.const_mul]
    rw [fourierCoeff_fourier]
    by_cases h : n = k
    · have he : n-(d : ℤ)*j = s := by dsimp [k] at h; omega
      rw [he,ite_eq_left h,Pi.single_eq_same,mul_one]
    · have he : s ≠ n-(d : ℤ)*j := by dsimp [k] at h; omega
      simp [Pi.single_eq_of_ne he,h]
  simp_rw [term]
  change (∑ n ∈ a.support, if n = k then a n else 0) = a k
  by_cases hk : k ∈ a.support
  · simp [hk]
  · have hzero : a k = 0 := by simpa using hk
    simp [hk,hzero]

private theorem winParseval (a : ℤ →₀ ℂ) (d H : ℕ) :
    (∫ x in Ico (0 : ℝ) 1, ‖winPoly a d H (x : UnitAddCircle)‖^2) =
      ∑' s : ℤ, ‖∑ j ∈ range H, a (s+(d : ℤ)*(j : ℤ))‖^2 := by
  let f := winPoly a d H
  let v := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f
  have hh := tsum_sq_fourierCoeff v
  have hcoeff (s : ℤ) : fourierCoeff v s = ∑ j ∈ range H, a (s+(d : ℤ)*(j : ℤ)) := by
    rw [show fourierCoeff v s = fourierCoeff f s from fourierCoeff_toLp f s,winCoeff]
  simp_rw [hcoeff] at hh
  rw [hh,integral_Ico_eq_integral_Ioc]
  calc
    _ = (∫ x : UnitAddCircle, ‖f x‖^2) := by
      simpa using UnitAddCircle.integral_preimage 0 (fun x => ‖f x‖^2)
    _ = (∫ x : UnitAddCircle, ‖f x‖^2 ∂haarAddCircle) := by simp [integral_haarAddCircle]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle f] with x hx
      rw [show v x = f x from hx]

private theorem winEval (a : ℤ →₀ ℂ) (d H : ℕ) (x : ℝ) :
    winPoly a d H (x : UnitAddCircle) =
      (∑ n ∈ a.support, a n*ep ((n : ℝ)*x)) *
        ∑ j ∈ range H, ep (-((d : ℝ)*(j : ℝ)*x)) := by
  classical
  rw [mul_comm,Finset.sum_mul_sum]
  simp only [winPoly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n _
  rw [mul_left_comm,← ep_add,fourier_coe_apply]
  congr 1
  unfold ep
  congr 1
  push_cast
  ring

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxFrequencyTubeEnergy :
by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Fhat := fun (a : ℤ →₀ ℂ) (α : ℝ) => ∑ n ∈ a.support, a n*e ((n : ℝ)*α)
    let tube := fun (d : ℕ) (w : ℝ) =>
      {α ∈ Set.Ico (0 : ℝ) 1 | ∃ j : ℤ, |(d : ℝ)*α-(j : ℝ)| ≤ w}
    ∀ (X d Z : ℕ) (M w : ℝ) (a : ℤ →₀ ℂ),
      2 ≤ X → 0 < d → 0 < Z → 0 ≤ M → 0 < w →
      (d : ℝ)/(X : ℝ) ≤ w → w ≤ 1/2 →
      (∀ H : ℕ, 0 < H → d*H ≤ X →
        (∑' s : ℤ, ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2) ≤
          M*((H : ℝ)+(H : ℝ)^2/(Z : ℝ))) →
      (∫ α in tube d w, ‖Fhat a α‖^2) ≤ 64*M*(w+1/(Z : ℝ)) := by
  classical
  dsimp only
  intro X d Z M w a hX hd hZ hM hw hdx hw' hbound
  let H := ⌊1/(8*w)⌋₊+1
  have hHpos : 0 < H := Nat.succ_pos _
  have hH : (H : ℝ) ≤ 1/(8*w)+1 := by
    dsimp [H]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 1/(8*w) by positivity)]
  have hH' : 1/(8*w) ≤ (H : ℝ) := by
    dsimp [H]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hXr : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hHw : (H : ℝ)*w ≤ 1 := by
    calc
      _ ≤ (1/(8*w)+1)*w := mul_le_mul_of_nonneg_right hH hw.le
      _ = 1/8+w := by field_simp
      _ ≤ _ := by linarith
  have hHX : d*H ≤ X := by
    have h := (div_le_iff₀ hXr).mp hdx
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg H)
    have h'' := mul_le_mul_of_nonneg_right hHw hXr.le
    exact_mod_cast (show (d : ℝ)*H ≤ X by nlinarith)
  let F := fun x : ℝ => ∑ n ∈ a.support, a n*ep ((n : ℝ)*x)
  let G := fun x : ℝ => winPoly a d H (x : UnitAddCircle)
  let S := {x ∈ Set.Ico (0 : ℝ) 1 | ∃ z : ℤ, |(d : ℝ)*x-(z : ℝ)| ≤ w}
  change (∫ x in S, ‖F x‖^2) ≤ _
  have hs : S ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx => hx.1
  have hms : MeasurableSet S := by
    change MeasurableSet (Set.Ico (0 : ℝ) 1 ∩ {x | ∃ z : ℤ, _})
    refine measurableSet_Ico.inter ?_
    simp_rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z => measurableSet_le (by fun_prop) measurable_const
  have hcF : Continuous F := by dsimp [F,ep]; fun_prop
  have hcG : Continuous G := (winPoly a d H).continuous.comp (by fun_prop)
  let u := (H : ℝ)/2
  have hiF : IntegrableOn (fun x => u^2 * ‖F x‖^2) S :=
    ((continuous_const.mul (hcF.norm.pow 2)).integrableOn_Icc).mono_set
      (hs.trans Set.Ico_subset_Icc_self)
  have hiG : IntegrableOn (fun x => ‖G x‖^2) (Set.Ico 0 1) :=
    ((hcG.norm.pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hint : u^2 * (∫ x in S, ‖F x‖^2) ≤ M*((H : ℝ)+(H : ℝ)^2/(Z : ℝ)) := by
    calc
      _ = ∫ x in S, u^2*‖F x‖^2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x in S, ‖G x‖^2 := by
        apply setIntegral_mono_on hiF (hiG.mono_set hs) hms
        intro x hx
        obtain ⟨z,hz⟩ := hx.2
        have h := window_lower (H:=H) hw hH hz
        dsimp only [G]
        rw [winEval,norm_mul,mul_pow]
        dsimp only [F,u]
        rw [mul_comm]
        gcongr
      _ ≤ ∫ x in Set.Ico 0 1, ‖G x‖^2 :=
        setIntegral_mono_set hiG (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx => hs hx)
      _ = _ := winParseval a d H
      _ ≤ _ := hbound H hHpos hHX
  have hu : 0 < u := by dsimp [u]; positivity
  have hrr : 1 ≤ (8*w)*(H : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < 8*w)).mp hH'
    linarith
  apply le_of_mul_le_mul_left (a := u^2) _ (sq_pos_of_pos hu)
  apply hint.trans
  have hA := mul_le_mul_of_nonneg_right hrr (Nat.cast_nonneg H)
  have hB : 0 ≤ (H : ℝ)^2/(Z : ℝ) := by positivity
  have hrw : u^2 * (64*M*(w+1/(Z : ℝ))) =
      M*(16*((H : ℝ)^2*w)+16*((H : ℝ)^2/(Z : ℝ))) := by dsimp [u]; ring
  rw [hrw]
  apply mul_le_mul_of_nonneg_left _ hM
  nlinarith [mul_nonneg (sq_nonneg (H : ℝ)) hw.le]
