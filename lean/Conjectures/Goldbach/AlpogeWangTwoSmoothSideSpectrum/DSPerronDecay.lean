import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5PerronAuxKernel
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LFunction

private alias wangPackAddLeAdd := add_le_add
private alias wangPackNormDiv := norm_div
private alias wangPackNormMul := norm_mul

/- DSPerronDecay -/
section SourceDSPerronDecay

/- Interpolate the two elementary bounds on the Mellin transform of the
   width-one averaged Perron cutoff. On the left edge this trades x^κ for
   integrability of the complete contour, including the subpower L-bound. -/

namespace WangDS.DS5Perron

open Complex DirichletCharacter MeasureTheory GoldbachSmoothing
open scoped Classical
noncomputable section

theorem kernel_interpolate {x κ : ℝ} (hx : 0 < x)
    (hk : 0 < κ) (hk' : κ ≤ 1/4) {z : ℂ} (hz : 1/2 ≤ z.re) :
    ‖kernel x 1 z‖ ≤ 18 * (x+1)^(z.re+κ) * (1 + |z.im|)^(-(1+κ)) := by
  let D := 1 + |z.im|
  let U := x + 1
  have hD : 0 < D := by unfold D; positivity
  have hU : 0 < U := by unfold U; positivity
  have hz' : 0 < z.re := by linarith
  have h₁ : D/3 ≤ ‖z‖ := by
    unfold D
    linarith [Complex.re_le_norm z,Complex.abs_im_le_norm z]
  have h₂ : D/3 ≤ ‖z+1‖ := by
    have him := Complex.abs_im_le_norm (z+1)
    have hre := Complex.re_le_norm (z+1)
    simp only [add_re,one_re,add_im,one_im,add_zero] at him hre
    unfold D
    linarith
  have hb : ‖kernel x 1 z‖ ≤ 18 * U^z.re / D := by
    calc
      _ ≤ U^z.re / ‖z‖ := norm_kernel_le hx zero_lt_one hz'
      _ ≤ U^z.re / (D/3) := div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
      _ = 3 * U^z.re / D := by ring
      _ ≤ _ := by gcongr; norm_num
  have ht : ‖kernel x 1 z‖ ≤ (18 * U^z.re / D) * (U / D) := by
    have hh : x^(z.re+1) ≤ U^(z.re+1) :=
      Real.rpow_le_rpow hx.le (by unfold U; linarith) (by linarith)
    calc
      _ ≤ (U^(z.re+1)+x^(z.re+1)) / (1 * ‖z‖ * ‖z+1‖) := norm_kernel_le_tail hx zero_lt_one
      _ ≤ (U^(z.re+1)+U^(z.re+1)) / (1 * (D/3) * (D/3)) := by gcongr
      _ = _ := by rw [Real.rpow_add hU,Real.rpow_one]; ring
  have hl : ‖kernel x 1 z‖ ≤ (18 * U^z.re / D) * (U/D)^κ := by
    rcases le_total (U/D) 1 with hh | hh
    · exact ht.trans (mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (by positivity) hh (by linarith)) (by positivity))
    · exact hb.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hh hk.le))
  refine hl.trans_eq ?_
  change (18 * U^z.re / D) * (U/D)^κ = 18 * U^(z.re+κ) * D^(-(1+κ))
  rw [Real.div_rpow hU.le hD.le,Real.rpow_add hU,Real.rpow_neg hD.le,
    Real.rpow_add hD,Real.rpow_one]
  ring

def decay (κ v : ℝ) : ℝ := (1+|v|)^(-(1+κ/2))

theorem decay_nonneg (κ v : ℝ) : 0 ≤ decay κ v := by
  unfold decay
  positivity

theorem decay_integrable {κ : ℝ} (hk : 0 < κ) : Integrable (decay κ) := by
  unfold decay
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 1+κ/2)
      (by simp; linarith))

theorem height_le {q : ℕ} {M t v : ℝ} (hM : 1 ≤ M) (hq : (q:ℝ) ≤ M) (ht : |t| ≤ M) :
    (q : ℝ) * (|v-t|+2) ≤ 4 * M^2 * (1+|v|) := by
  have h1 : |v-t| + 2 ≤ 4*M*(1+|v|) := by
    nlinarith [abs_sub v t,abs_nonneg v,mul_le_mul_of_nonneg_right hM (abs_nonneg v)]
  exact (mul_le_mul hq h1 (by positivity) (by linarith)).trans_eq (by ring)

def localSubpower (κ C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    1/2+κ ≤ z.re → z.re ≤ 2 → (χ ≠ 1 ∨ 1/10 ≤ ‖z-1‖) →
    ‖LFunction χ z‖ ≤ C * ((q:ℝ) * (|z.im|+2))^(κ/2)

theorem localSubpower_exists (H : DirichletLZerosOnLine) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ localSubpower κ C :=
  ds5_lfunction_subpower H κ (κ/2) hk hk' (by positivity)

theorem localSubpower.bound {κ C : ℝ} (hB : localSubpower κ C) (hC : 0 < C)
    (hk : 0 < κ) (hk' : κ ≤ 1/4) {M x t : ℝ} (hM : 1 ≤ M) (hx : 0 < x)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ M) (ht : |t| ≤ M)
    {z : ℂ} (hl : 1/2+κ ≤ z.re) (hr : z.re ≤ 2)
    (hp : 1/10 ≤ ‖z - (t:ℂ)*I - 1‖) :
    ‖shifted χ t x z‖ ≤
      (C * 18 * (4:ℝ)^(κ/2) * M^κ * (x+1)^(z.re+κ)) * decay κ z.im := by
  have hM0 : 0 < M := by linarith
  have hL := hB q χ (z-(t:ℂ)*I) (by simpa using hl) (by simpa using hr) (.inr hp)
  simp only [sub_im,mul_I_im,ofReal_re] at hL
  have hL' := hL.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (height_le hM hq ht) (by positivity)) hC.le)
  rw [shifted,wangPackNormMul]
  refine (mul_le_mul hL' (kernel_interpolate hx hk hk' (by linarith : 1/2 ≤ z.re))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  have hpw : (M^2)^(κ/2) = M^κ := by
    rw [← Real.rpow_natCast_mul hM0.le]
    norm_num
    congr 1
    ring
  have he : (1+|z.im|)^(κ/2) * (1+|z.im|)^(-(1+κ)) = decay κ z.im := by
    rw [← Real.rpow_add (by positivity), decay]
    congr 1
    ring
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    hpw,← he]
  ring

end

end WangDS.DS5Perron

end SourceDSPerronDecay

/- DSPerronShift -/
section SourceDSPerronShift

namespace WangDS.DS5Perron

open Complex DirichletCharacter MeasureTheory Set Filter GoldbachSmoothing
open scoped Classical Topology
noncomputable section

def edgeCost (κ C M x σ : ℝ) : ℝ :=
  C * 18 * (4:ℝ)^(κ/2) * M^κ * (x+1)^(σ+κ)

theorem localSubpower.left {κ C : ℝ} (hB : localSubpower κ C) (hC : 0 < C)
    (hk : 0 < κ) (hk' : κ ≤ 1/4) {M x t : ℝ} (hM : 1 ≤ M) (hx : 0 < x)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ M) (ht : |t| ≤ M)
    {V : ℝ} (hV : 0 ≤ V) :
    ‖∫ v in (-V)..V, vertical χ t x (1/2+κ) v‖ ≤
      edgeCost κ C M x (1/2+κ) * ∫ v, decay κ v := by
  let A := edgeCost κ C M x (1/2+κ)
  have hA : 0 ≤ A := by unfold A edgeCost; positivity
  have hI : Integrable (fun v => A * decay κ v) := (decay_integrable hk).const_mul A
  have hpt (v : ℝ) : ‖vertical χ t x (1/2+κ) v‖ ≤ A * decay κ v := by
    let z := ((1/2+κ:ℝ):ℂ)+(v:ℂ)*I
    have hr : z.re = 1/2+κ := by simp [z]
    have hi : z.im = v := by simp [z]
    have hp : 1/10 ≤ ‖z - (t:ℂ)*I - 1‖ := by
      have h := Complex.abs_re_le_norm (z - (t:ℂ)*I - 1)
      simp only [sub_re,mul_I_re,ofReal_im,neg_zero,sub_zero,one_re,hr] at h
      linarith [neg_le_abs (1/2+κ-1)]
    have h := hB.bound hC hk hk' hM hx χ hq ht (z:=z)
      (by rw [hr]) (by rw [hr]; linarith) hp
    rw [hr,hi] at h
    exact h
  calc
    _ ≤ ∫ v in (-V)..V, A * decay κ v :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall (fun v _ => hpt v)) hI.intervalIntegrable
    _ ≤ ∫ v, A * decay κ v := by
      rw [intervalIntegral.integral_of_le (by linarith : -V ≤ V)]
      exact setIntegral_le_integral hI (Eventually.of_forall fun v => mul_nonneg hA (decay_nonneg _ _))
    _ = _ := integral_const_mul _ _

theorem localSubpower.horizontal_bound {κ C : ℝ} (hB : localSubpower κ C) (hC : 0 < C)
    (hk : 0 < κ) (hk' : κ ≤ 1/4) {M x t : ℝ} (hM : 1 ≤ M) (hx : 0 < x)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ M) (ht : |t| ≤ M)
    {v : ℝ} (hv : M+1 ≤ |v|) :
    ‖horizontal χ t x (1/2+κ) v‖ ≤
      edgeCost κ C M x 2 * decay κ v * |2-(1/2+κ)| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [Set.uIoc_of_le (by linarith : 1/2+κ ≤ 2)] at hu
  let z := (u:ℂ)+(v:ℂ)*I
  have hr : z.re = u := by simp [z]
  have hi : z.im = v := by simp [z]
  have hp : 1/10 ≤ ‖z - (t:ℂ)*I - 1‖ := by
    have h := Complex.abs_im_le_norm (z - (t:ℂ)*I - 1)
    simp only [sub_im,mul_I_im,ofReal_re,one_im,sub_zero,hi] at h
    have hab : |v| ≤ |v-t|+|t| := by simpa using abs_add_le (v-t) t
    linarith
  have h := hB.bound hC hk hk' hM hx χ hq ht (z:=z)
    (by rw [hr]; exact hu.1.le) (by rw [hr]; exact hu.2) hp
  rw [hr,hi] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x+1) (add_le_add_left hu.2 κ))
      (by positivity)) (decay_nonneg _ _))

theorem localSubpower.horizontal_tends {κ C : ℝ} (hB : localSubpower κ C) (hC : 0 < C)
    (hk : 0 < κ) (hk' : κ ≤ 1/4) {M x t : ℝ} (hM : 1 ≤ M) (hx : 0 < x)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ M) (ht : |t| ≤ M)
    {v : ℝ → ℝ} (hv : Tendsto (fun i => |v i|) atTop atTop) :
    Tendsto (fun i => horizontal χ t x (1/2+κ) (v i)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => 1 + |v i|) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_left zero_le_one) hv
  have hd : Tendsto (fun i => decay κ (v i)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1+κ/2)).comp hh
  have hL : Tendsto (fun i => edgeCost κ C M x 2 * decay κ (v i) * |2-(1/2+κ)|)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((hd.const_mul (edgeCost κ C M x 2)).mul_const |2-(1/2+κ)|)
  refine squeeze_zero_norm' ?_ hL
  filter_upwards [hv.eventually_ge_atTop (M+1)] with i hi
  exact hB.horizontal_bound hC hk hk' hM hx χ hq ht hi

set_option maxHeartbeats 800000 in
theorem localSubpower.initialSum {κ C : ℝ} (hB : localSubpower κ C) (hC : 0 < C)
    (hk : 0 < κ) (hk' : κ ≤ 1/4) {M u t : ℝ} (hM : 1 ≤ M) (hu : 4 ≤ u)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ M) (ht : |t| ≤ M) :
    ‖prefixSum χ t u - centerCoeff χ * densityPrimitive t u‖ ≤
      (1/(2*Real.pi)) * (edgeCost κ C M ⌊u⌋₊ (1/2+κ) * ∫ v, decay κ v) + 1 := by
  let x : ℝ := ⌊u⌋₊
  let a := 1/2 + κ
  let K := kernel x 1 (1+(t:ℂ)*I)
  have hx : 0 < x := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have hvp : Tendsto (fun i : ℝ => |i|) atTop atTop :=
    tendsto_atTop_mono (fun i => le_abs_self i) tendsto_id
  have hvn : Tendsto (fun i : ℝ => |-i|) atTop atTop := by simp only [abs_neg]; exact hvp
  have hupp := hB.horizontal_tends hC hk hk' hM hx χ hq ht (v:=fun i => i) hvp
  have hlow := hB.horizontal_tends hC hk hk' hM hx χ hq ht (v:=fun i => -i) hvn
  have hH : Tendsto (fun i : ℝ => I * (horizontal χ t x a (-i) - horizontal χ t x a i))
      atTop (𝓝 0) := by simpa only [sub_zero,mul_zero] using (hlow.sub hupp).const_mul I
  let Z := centerCoeff χ * (densityPrimitive t u - K)
  have hZ : ‖Z‖ ≤ 1 := by
    have hxu : u ∈ Set.Icc x (x+1) :=
      ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one u).le⟩
    unfold Z
    rw [wangPackNormMul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_centerCoeff_le_one χ)).trans
      (pole_value_error t hx hxu)
  have h := Goldbach.vertical_contour_error_le (right_vertical_integrable χ t hx)
    (lower:=fun i : ℝ => -i) (upper:=fun i => i) tendsto_neg_atTop_atBot tendsto_id
    (L:=fun i => ∫ v in (-i)..i, vertical χ t x a v) (Z:=fun _ => Z)
    (main:=centerCoeff χ * densityPrimitive t u) hH
    (by
      filter_upwards [eventually_gt_atTop |t|] with i hi
      rw [rectangle_identity χ hx ha ha' hi, Complex.real_smul]
      change _ = _ + (((2*Real.pi:ℝ):ℂ)) * (centerCoeff χ * densityPrimitive t u - Z) + _
      rw [show centerCoeff χ * densityPrimitive t u - Z = centerCoeff χ * K by unfold Z; ring]
      push_cast
      rfl)
    (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with i hi
      exact hB.left hC hk hk' hM hx χ hq ht hi)
    (Eventually.of_forall (fun _ => hZ))
  rw [prefix_vertical χ t u hu]
  rw [Complex.real_smul] at h
  push_cast at h
  exact h

end

end WangDS.DS5Perron

end SourceDSPerronShift

/- DoubleSieve5PerronAuxBounds -/
section SourceDoubleSieve5PerronAuxBounds

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5PerronAuxBounds to compiler version 4.36.0 in namespace WangDS. -/

open Complex DirichletCharacter Finset MeasureTheory Set
open scoped Classical

namespace WangDS.DS5Perron

/- Choose κ small enough that κ from the translated conductor and 2κ from
   the left vertical line fit into the caller's subpower allowance. -/
private theorem prefix_bound_large (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (t u : ℝ),
      (q : ℝ) ≤ M → |t| ≤ M → 4 ≤ u → u ≤ M →
      ‖prefixSum χ t u - centerCoeff χ * densityPrimitive t u‖ ≤
        C * Real.sqrt u * M ^ ε := by
  let κ := min (1/4) (ε/4)
  have hk : 0 < κ := lt_min (by norm_num) (by positivity)
  have hk' : κ ≤ 1/4 := min_le_left _ _
  have he : κ + (κ + κ) ≤ ε := by
    have hd : κ ≤ ε/4 := min_le_right _ _
    linarith
  obtain ⟨C,hC,hB⟩ := localSubpower_exists H hk hk'
  let D := C * 18 * (4:ℝ)^(κ/2) * (2:ℝ)^(1/2+κ+κ)
  let J := ∫ v, decay κ v
  have hD : 0 < D := by unfold D; positivity
  have hJ : 0 ≤ J := integral_nonneg (decay_nonneg κ)
  refine ⟨1/(2*Real.pi)*D*J + 1, by positivity, fun M hM q _ χ t u hq ht hu huM => ?_⟩
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < u := by linarith
  have hfloor : (⌊u⌋₊:ℝ)+1 ≤ 2*u := by linarith [Nat.floor_le hu0.le]
  have hr : ((⌊u⌋₊:ℝ)+1)^(1/2+κ+κ) ≤
      (2:ℝ)^(1/2+κ+κ) * (Real.sqrt u * M^(κ+κ)) := by
    calc
      _ ≤ (2*u)^(1/2+κ+κ) :=
        Real.rpow_le_rpow (by positivity) hfloor (by positivity)
      _ = (2:ℝ)^(1/2+κ+κ) * (Real.sqrt u * u^(κ+κ)) := by
        rw [Real.mul_rpow (by norm_num) hu0.le, Real.sqrt_eq_rpow,
          ← Real.rpow_add hu0,add_assoc (1/2:ℝ) κ κ]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le huM (by positivity))
          (Real.sqrt_nonneg _)) (by positivity)
  have hcost : edgeCost κ C M ⌊u⌋₊ (1/2+κ) ≤ D * Real.sqrt u * M^ε := by
    calc
      _ ≤ C * 18 * (4:ℝ)^(κ/2) * M^κ *
          ((2:ℝ)^(1/2+κ+κ) * (Real.sqrt u * M^(κ+κ))) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = D * Real.sqrt u * M^(κ+(κ+κ)) := by
        rw [Real.rpow_add hM0 κ (κ+κ)]
        unfold D
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM he)
        (by positivity)
  have hone : 1 ≤ Real.sqrt u * M^ε :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (Real.one_le_rpow hM hε.le)
  refine (hB.initialSum hC hk hk' hM hu χ hq ht).trans ?_
  calc
    _ ≤ 1/(2*Real.pi) * ((D * Real.sqrt u * M^ε) * J) + Real.sqrt u * M^ε :=
      wangPackAddLeAdd (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost hJ)
        (by positivity)) hone
    _ = _ := by ring

theorem norm_densityPrimitive_le {t u : ℝ} (hu : 0 < u) : ‖densityPrimitive t u‖ ≤ u := by
  have hre : (1 + (t : ℂ) * I).re = 1 := by simp
  have hden : 1 ≤ ‖1 + (t : ℂ) * I‖ := by simpa only [hre, abs_one] using abs_re_le_norm (1 + (t : ℂ) * I)
  rw [densityPrimitive, wangPackNormDiv, norm_cpow_eq_rpow_re_of_pos hu, hre, Real.rpow_one]
  exact div_le_self hu.le hden

/-- Uniform unweighted initial sum discrepancy with a common size bound for the
modulus, endpoint and Mellin height. -/
theorem prefix_bound (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (t u : ℝ),
      (q : ℝ) ≤ M → |t| ≤ M → 1 / 2 ≤ u → u ≤ M →
      ‖prefixSum χ t u - centerCoeff χ * densityPrimitive t u‖ ≤
        C * Real.sqrt u * M ^ ε := by
  obtain ⟨C, hC, hLarge⟩ := prefix_bound_large H hε
  refine ⟨C + 16, by positivity, fun M hM q _ χ t u hq ht hu huM => ?_⟩
  have hu0 : 0 < u := by linarith
  by_cases h : 4 ≤ u
  · exact (hLarge M hM q χ t u hq ht h huM).trans (by gcongr; linarith)
  · have hpre : ‖prefixSum χ t u‖ ≤ u := calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [wangPackNormMul, norm_powerTwist (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1), mul_one]
        exact χ.norm_le_one _
      _ = (⌊u⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ _ := Nat.floor_le hu0.le
    have hmain : ‖centerCoeff χ * densityPrimitive t u‖ ≤ u := by
      rw [wangPackNormMul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_centerCoeff_le_one χ) |>.trans
        (norm_densityPrimitive_le hu0)
    have hS : 1 / 2 ≤ Real.sqrt u := by
      apply Real.le_sqrt (by norm_num) hu0.le |>.mpr
      linarith
    have hM' : 1 ≤ M ^ ε := Real.one_le_rpow hM hε.le
    calc
      _ ≤ u + u := (norm_sub_le _ _).trans (add_le_add hpre hmain)
      _ ≤ 16 * Real.sqrt u := by linarith
      _ ≤ 16 * Real.sqrt u * M ^ ε := le_mul_of_one_le_right (by positivity) hM'
      _ ≤ _ := by gcongr; linarith

end WangDS.DS5Perron

end SourceDoubleSieve5PerronAuxBounds
