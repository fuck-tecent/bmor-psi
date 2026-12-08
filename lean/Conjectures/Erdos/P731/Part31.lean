import Mathlib
import Conjectures.Erdos.P731.Part29

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteEndpointLimits ===
section
/-!
# Endpoint limits for the concrete moving strip

These limits are the direct moving-`X` counterparts of the existing model-path
limits in `StripParameters.lean`.
-/

namespace Erdos731

open Filter Topology

/-
The lower-edge depth tends to infinity.
-/
theorem lowerStripD_tendsto_atTop (z : ℝ) :
    Tendsto (fun X : ℕ => lowerStripD X z) atTop atTop := by
  refine' Filter.tendsto_atTop_mono ( fun X => Nat.le_succ _ ) _;
  refine' tendsto_nat_floor_atTop.comp _;
  convert Erdos731.saddle_L_div_u_tendsto_atTop z |> Filter.Tendsto.comp <| Erdos731.sval_tendsto_atTop using 1;
  ext; simp [Ldef, lowerStripU, saddleU];
  unfold u0 sval Ldef cval; ring_nf;
  by_cases h : Real.log ( ↑‹ℕ› * 2 ) = 0 <;> simp_all +decide [ mul_comm];
  · norm_cast at * ; aesop;
  · rw [ Real.sq_sqrt ( mul_nonneg ( Real.log_nonneg ( by norm_num ) ) ( Real.log_nonneg ( by norm_cast; linarith [ Nat.pos_of_ne_zero h.1 ] ) ) ) ] ; ring_nf;
    norm_num [ mul_assoc, mul_comm, mul_left_comm ]

/-
The upper-edge depth tends to infinity.
-/
theorem upperStripD_tendsto_atTop (z : ℝ) :
    Tendsto (fun X : ℕ => upperStripD X z) atTop atTop := by
  convert lowerStripD_tendsto_atTop ( -z ) using 1;
  unfold upperStripD lowerStripD upperStripU lowerStripU; norm_num;

/-
The moving lower package obeys the same saddle ratio as the model path.
-/
theorem lowerStrip_L_div_d_sq_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => Ldef X / (lowerStripD X z : ℝ) ^ 2)
      atTop (𝓝 (Real.log 2)) := by
  -- We'll use the fact that $Ldef X = \log(2X)$ and $lowerStripD X z = \lfloor \frac{Ldef X}{lowerStripU X z} \rfloor + 1$.
  suffices h_suff : Filter.Tendsto (fun X : ℕ => (Real.log (2 * X)) / ((⌊(Real.log (2 * X)) / (lowerStripU X z)⌋₊ + 1 : ℝ) ^ 2)) Filter.atTop (nhds (Real.log 2)) by
    convert h_suff using 2 ; norm_num [ Ldef, lowerStripD ];
  -- We'll use the fact that $lowerStripU X z \sim \sqrt{\log 2 \cdot \log(2X)}$ as $X \to \infty$.
  have h_lowerStripU : Filter.Tendsto (fun X : ℕ => lowerStripU X z / Real.sqrt (Real.log (2 * X))) Filter.atTop (nhds (Real.sqrt (Real.log 2))) := by
    have h_comp : Filter.Tendsto (fun s : ℝ => (s + (1 / 2) * Real.log (2 * s) - z) / s) Filter.atTop (nhds 1) := by
      have hl : Tendsto (fun s : ℝ => Real.log (2 * s) / (2 * s)) atTop (nhds 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have hz : Tendsto (fun s : ℝ => z / s) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hh := (tendsto_const_nhds (x := (1 : ℝ))).add (hl.sub hz)
      rw [sub_zero, add_zero] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
      field_simp [hs]
      ring
    have hh := (h_comp.comp sval_tendsto_atTop).const_mul (Real.sqrt (Real.log 2))
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have hL : 0 < Real.log (2 * (X : ℝ)) := Real.log_pos (by linarith)
    have hc := Real.sqrt_pos.2 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hLs := Real.sqrt_pos.2 hL
    change Real.sqrt (Real.log 2) * (lowerStripU X z / sval X) =
      lowerStripU X z / Real.sqrt (Real.log (2 * (X : ℝ)))
    rw [show sval X = Real.sqrt (Real.log 2) * Real.sqrt (Real.log (2 * (X : ℝ))) by
      exact Real.sqrt_mul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) _]
    field_simp [hc.ne', hLs.ne']
  -- We'll use the fact that $⌊x⌋₊ \sim x$ as $x \to \infty$.
  have h_floor : Filter.Tendsto (fun X : ℕ => (⌊(Real.log (2 * X)) / (lowerStripU X z)⌋₊ : ℝ) / ((Real.log (2 * X)) / (lowerStripU X z))) Filter.atTop (nhds 1) := by
    have h_floor : Filter.Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) := by
      rw [ Metric.tendsto_nhds ];
      intro ε hε; filter_upwards [ Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ( ε⁻¹ ) ] with x hx₁ hx₂ using abs_lt.mpr ⟨ by nlinarith [ Nat.floor_le hx₁.le, Nat.lt_floor_add_one x, mul_inv_cancel₀ hε.ne', mul_div_cancel₀ ( Nat.floor x : ℝ ) hx₁.ne' ], by nlinarith [ Nat.floor_le hx₁.le, Nat.lt_floor_add_one x, mul_inv_cancel₀ hε.ne', mul_div_cancel₀ ( Nat.floor x : ℝ ) hx₁.ne' ] ⟩ ;
    refine h_floor.comp ?_;
    have h_log_div_lowerStripU : Filter.Tendsto (fun X : ℕ => Real.sqrt (Real.log (2 * X)) / lowerStripU X z) Filter.atTop (nhds (1 / Real.sqrt (Real.log 2))) := by
      simpa using h_lowerStripU.inv₀ ( by positivity );
    have h_log_div_lowerStripU : Filter.Tendsto (fun X : ℕ => Real.sqrt (Real.log (2 * X)) * (Real.sqrt (Real.log (2 * X)) / lowerStripU X z)) Filter.atTop Filter.atTop := by
      apply Filter.Tendsto.atTop_mul_pos;
      exact one_div_pos.mpr ( Real.sqrt_pos.mpr ( Real.log_pos one_lt_two ) );
      · exact Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Nat.ceil ( Real.exp ( x ^ 2 ) ), fun n hn => Real.le_sqrt_of_sq_le <| by nlinarith [ Nat.ceil_le.mp hn, Real.log_exp ( x ^ 2 ), Real.log_le_log ( by positivity ) ( show ( 2 * n : ℝ ) ≥ Real.exp ( x ^ 2 ) by nlinarith [ Nat.ceil_le.mp hn ] ) ] ⟩;
      · convert h_log_div_lowerStripU using 1;
    refine h_log_div_lowerStripU.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with X hX using by rw [ mul_div, Real.mul_self_sqrt ( Real.log_nonneg ( by norm_cast; linarith ) ) ] );
  -- We'll use the fact that $lowerStripU X z \sim \sqrt{\log 2 \cdot \log(2X)}$ as $X \to \infty$ to simplify the expression.
  have h_simplify : Filter.Tendsto (fun X : ℕ => ((Real.log (2 * X)) / (lowerStripU X z)) ^ 2 / ((⌊(Real.log (2 * X)) / (lowerStripU X z)⌋₊ + 1 : ℝ) ^ 2)) Filter.atTop (nhds 1) := by
    have h_simplify : Filter.Tendsto (fun X : ℕ => ((⌊(Real.log (2 * X)) / (lowerStripU X z)⌋₊ + 1 : ℝ) / ((Real.log (2 * X)) / (lowerStripU X z)))) Filter.atTop (nhds 1) := by
      simp_all +decide [ add_div ];
      convert h_floor.add ( show Filter.Tendsto ( fun X : ℕ => lowerStripU ( X : ℝ ) z / Real.log ( 2 * X ) ) Filter.atTop ( nhds 0 ) from ?_ ) using 2 ; ring;
      have := h_lowerStripU.div_atTop ( show Filter.Tendsto ( fun X : ℕ => Real.sqrt ( Real.log ( 2 * X ) ) ) Filter.atTop ( Filter.atTop ) from ?_ );
      · refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ div_div, Real.mul_self_sqrt ( Real.log_nonneg ( by norm_cast; linarith ) ) ] );
      · exact Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Nat.ceil ( Real.exp ( x ^ 2 ) ), fun n hn => Real.le_sqrt_of_sq_le <| by nlinarith [ Nat.ceil_le.mp hn, Real.log_exp ( x ^ 2 ), Real.log_le_log ( by positivity ) ( show ( 2 * n : ℝ ) ≥ Real.exp ( x ^ 2 ) by nlinarith [ Nat.ceil_le.mp hn, Real.exp_pos ( x ^ 2 ) ] ) ] ⟩;
    convert h_simplify.inv₀ ( by norm_num ) |> Filter.Tendsto.pow <| 2 using 2 <;> norm_num;
    rw [ div_pow ];
    rw [ div_pow, div_pow ];
  convert h_simplify.mul ( h_lowerStripU.pow 2 ) |> Filter.Tendsto.congr' _ using 2 <;> norm_num;
  · rw [ Real.sq_sqrt ( Real.log_nonneg one_le_two ) ];
  · filter_upwards [ h_lowerStripU.eventually_ne ( show Real.sqrt ( Real.log 2 ) ≠ 0 by positivity ) ] with X hX ; by_cases h : lowerStripU X z = 0 <;> simp_all +decide [ division_def, mul_assoc, mul_comm];
    grind

/-
The moving upper package obeys the same saddle ratio as the model path.
-/
theorem upperStrip_L_div_d_sq_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => Ldef X / (upperStripD X z : ℝ) ^ 2)
      atTop (𝓝 (Real.log 2)) := by
  convert lowerStrip_L_div_d_sq_tendsto ( -z ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop using 2 ; norm_num [ upperStripU, lowerStripU ];
  unfold upperStripD lowerStripD upperStripU lowerStripU; norm_num;

/-
The endpoint exponent diverges for every fixed positive denominator shift.
-/
theorem lowerStrip_endpoint_exponent_tendsto (z α : ℝ) (hα : 0 < α) :
    Tendsto (fun X : ℕ => Ldef X / ((lowerStripD X z : ℝ) + α))
      atTop atTop := by
  -- First, split the expression into two parts: $L/(lowerStripD z)^2$ and $ (lowerStripD z)^2/(lowerStripD z+α)$.
  have h_split : Filter.Tendsto (fun X : ℕ => ((Ldef X) / (lowerStripD X z : ℝ) ^ 2) * ((lowerStripD X z : ℝ) ^ 2 / ((lowerStripD X z : ℝ) + α))) Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.pos_mul_atTop;
    exact Real.log_pos one_lt_two;
    · convert lowerStrip_L_div_d_sq_tendsto z using 1;
    · refine' Filter.tendsto_atTop_atTop.mpr fun x => _;
      obtain ⟨ i, hi ⟩ := Filter.eventually_atTop.mp ( lowerStripD_tendsto_atTop z |> Filter.Tendsto.eventually_ge_atTop <| ⌈x⌉₊ + ⌈α⌉₊ + 1 );
      exact ⟨ i, fun n hin => by rw [ le_div_iff₀ <| by positivity ] ; nlinarith [ Nat.le_ceil x, Nat.le_ceil α, show ( lowerStripD n z : ℝ ) ≥ ⌈x⌉₊ + ⌈α⌉₊ + 1 by exact_mod_cast hi n hin ] ⟩;
  refine h_split.congr' ( by filter_upwards [ ( lowerStripD_tendsto_atTop z ).eventually_gt_atTop 0 ] with X hX using by rw [ div_mul_div_cancel₀ ( by positivity ) ] )

/-
Both concrete lower endpoints diverge.
-/
theorem lowerStrip_endpoints_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => lowerStripPp X z) atTop atTop ∧
      Tendsto (fun X : ℕ => lowerStripPm X z) atTop atTop := by
  have h_exp : Filter.Tendsto (fun X : ℕ => Ldef X / (lowerStripD X z + (1 / 4 : ℝ))) Filter.atTop Filter.atTop ∧ Filter.Tendsto (fun X : ℕ => Ldef X / (lowerStripD X z + (1 / 2 : ℝ))) Filter.atTop Filter.atTop := by
    exact ⟨ lowerStrip_endpoint_exponent_tendsto z ( 1 / 4 ) ( by norm_num ), lowerStrip_endpoint_exponent_tendsto z ( 1 / 2 ) ( by norm_num ) ⟩;
  exact ⟨ Real.tendsto_exp_atTop.comp h_exp.1, Real.tendsto_exp_atTop.comp h_exp.2 ⟩

/-
Both concrete upper endpoints diverge.
-/
theorem upperStrip_endpoints_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => upperStripPp X z) atTop atTop ∧
      Tendsto (fun X : ℕ => upperStripPm X z) atTop atTop := by
  convert lowerStrip_endpoints_tendsto ( -z ) using 2;
  · funext X; simp [upperStripU, lowerStripU, upperStripD, lowerStripD, upperStripPp, lowerStripPp];
  · unfold upperStripPm lowerStripPm;
    unfold lowerStripD upperStripD; norm_num [ u0 ] ; ring_nf;
    unfold lowerStripU upperStripU; norm_num

/-
Lower endpoint ratio.
-/
theorem lowerStrip_endpoint_ratio_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => lowerStripPm X z / lowerStripPp X z)
      atTop (𝓝 ((2 : ℝ) ^ (-(1 / 4 : ℝ)))) := by
  -- Write ratio as exp(B-A), B=log pm, A=log pp.
  have h_ratio_exp : Filter.Tendsto (fun X : ℕ => Real.exp (Ldef X / (lowerStripD X z + 1 / 2) - Ldef X / (lowerStripD X z + 1 / 4))) Filter.atTop (nhds (2 ^ (-(1 / 4 : ℝ)))) := by
    -- Simplify the expression inside the exponential.
    suffices h_simp : Filter.Tendsto (fun X : ℕ => (Ldef X) / (lowerStripD X z + 1 / 2) - (Ldef X) / (lowerStripD X z + 1 / 4)) Filter.atTop (nhds (-Real.log 2 / 4)) by
      convert h_simp.exp using 1 ; norm_num [ Real.rpow_def_of_pos ] ; ring_nf;
      · norm_num [ Real.exp_eq_exp_ℝ ];
      · rw [ Real.rpow_def_of_pos ] <;> norm_num ; ring_nf;
        rw [ Real.exp_eq_exp_ℝ ];
    -- Factor out $Ldef X / (lowerStripD X z)^2$:
    suffices h_factor : Filter.Tendsto (fun X : ℕ => (Ldef X / (lowerStripD X z)^2) * (-1 / 4 * (1 / ((1 + 1 / (2 * lowerStripD X z)) * (1 + 1 / (4 * lowerStripD X z))))) ) Filter.atTop (nhds (-Real.log 2 / 4)) by
      refine h_factor.congr' ?_;
      filter_upwards [ Filter.eventually_gt_atTop 0, lowerStripD_tendsto_atTop z |> Filter.Tendsto.eventually_gt_atTop <| 0 ] with X hX₁ hX₂;
      field_simp;
      ring;
    convert Filter.Tendsto.mul ( lowerStrip_L_div_d_sq_tendsto z ) ( tendsto_const_nhds.mul ( Filter.Tendsto.div ( tendsto_const_nhds ) ( Filter.Tendsto.mul ( tendsto_const_nhds.add ( tendsto_const_nhds.div_atTop _ ) ) ( tendsto_const_nhds.add ( tendsto_const_nhds.div_atTop _ ) ) ) _ ) ) using 2 <;> norm_num;
    · ring;
    · exact Filter.Tendsto.const_mul_atTop ( by norm_num ) ( tendsto_natCast_atTop_atTop.comp ( lowerStripD_tendsto_atTop z ) );
    · exact Filter.Tendsto.const_mul_atTop ( by norm_num ) ( tendsto_natCast_atTop_atTop.comp ( lowerStripD_tendsto_atTop z ) );
  convert h_ratio_exp using 2 ; norm_num [ lowerStripPm, lowerStripPp, Real.exp_sub ]

/-
Upper endpoint ratio.
-/
theorem upperStrip_endpoint_ratio_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => upperStripPm X z / upperStripPp X z)
      atTop (𝓝 ((2 : ℝ) ^ (-(1 / 4 : ℝ)))) := by
  convert lowerStrip_endpoint_ratio_tendsto ( -z ) using 2 ; norm_num [ div_eq_mul_inv, Real.rpow_neg, Real.rpow_mul ];
  unfold upperStripPm upperStripPp lowerStripPm lowerStripPp; ring_nf;
  unfold upperStripD lowerStripD; norm_num [ ← Real.exp_add, ← Real.exp_neg ] ; ring_nf;
  unfold lowerStripU upperStripU; norm_num [ Real.exp_add, Real.exp_neg ] ;

/-
Lower logarithmic endpoint ratio.
-/
theorem lowerStrip_log_endpoint_ratio_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => Real.log (lowerStripPm X z) /
      Real.log (lowerStripPp X z)) atTop (𝓝 1) := by
  -- By definition of `lowerStripPm` and `lowerStripPp`, we can rewrite the ratio using the saddle equation.
  have h_ratio : Filter.Tendsto (fun X : ℕ => (Ldef X / (lowerStripD X z + 1 / 2)) / (Ldef X / (lowerStripD X z + 1 / 4))) Filter.atTop (nhds 1) := by
    have h_log_ratio : Filter.Tendsto (fun d : ℕ => ((d : ℝ) + 1 / 4) / ((d : ℝ) + 1 / 2)) Filter.atTop (nhds 1) := by
      rw [ Metric.tendsto_nhds ];
      exact fun ε hε => Filter.eventually_atTop.mpr ⟨ Nat.ceil ( ε⁻¹ * 4 ), fun n hn => abs_lt.mpr ⟨ by nlinarith [ Nat.ceil_le.mp hn, inv_mul_cancel₀ hε.ne', mul_div_cancel₀ ( ( n : ℝ ) + 1 / 4 ) ( by positivity : ( n : ℝ ) + 1 / 2 ≠ 0 ) ], by nlinarith [ Nat.ceil_le.mp hn, inv_mul_cancel₀ hε.ne', mul_div_cancel₀ ( ( n : ℝ ) + 1 / 4 ) ( by positivity : ( n : ℝ ) + 1 / 2 ≠ 0 ) ] ⟩ ⟩;
    refine' Filter.Tendsto.congr' _ ( h_log_ratio.comp ( lowerStripD_tendsto_atTop z ) );
    filter_upwards [ Filter.eventually_gt_atTop 1 ] with X hX;
    field_simp;
    rw [ Function.comp_apply, mul_div, div_mul_eq_mul_div, div_eq_div_iff ] <;> ring_nf <;> norm_num [ Ldef ];
    · positivity;
    · exact ⟨ by linarith, by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ], by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ⟩;
  convert h_ratio using 1;
  ext X; unfold lowerStripPm lowerStripPp; norm_num [ Real.log_exp ] ;

/-
Upper logarithmic endpoint ratio.
-/
theorem upperStrip_log_endpoint_ratio_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ => Real.log (upperStripPm X z) /
      Real.log (upperStripPp X z)) atTop (𝓝 1) := by
  convert lowerStrip_log_endpoint_ratio_tendsto ( -z ) using 1;
  unfold upperStripPm upperStripPp lowerStripPm lowerStripPp;
  unfold upperStripD lowerStripD; norm_num [ upperStripU, lowerStripU ] ;

/-
PNT prime-count asymptotic for the moving lower strip.
-/
theorem lowerStrip_primeCounting_tendsto (z : ℝ) :
    Tendsto
      (fun X : ℕ =>
        ((lowerStripPrimes X z).card : ℝ) * Real.log (lowerStripPp X z) /
          lowerStripPp X z)
      atTop (𝓝 (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) := by
  let f : ℝ → ℝ := fun x => lowerStripPp (⌊x⌋₊ : ℕ) z
  let g : ℝ → ℝ := fun x => lowerStripPm (⌊x⌋₊ : ℕ) z
  have hf : Tendsto f atTop atTop := (lowerStrip_endpoints_tendsto z).1.comp tendsto_nat_floor_atTop
  have hg : Tendsto g atTop atTop := (lowerStrip_endpoints_tendsto z).2.comp tendsto_nat_floor_atTop
  have hr : Tendsto (fun x => g x / f x) atTop (nhds ((2 : ℝ) ^ (-(1 / 4 : ℝ)))) :=
    (lowerStrip_endpoint_ratio_tendsto z).comp tendsto_nat_floor_atTop
  have hl : Tendsto (fun x => Real.log (g x) / Real.log (f x)) atTop (nhds 1) :=
    (lowerStrip_log_endpoint_ratio_tendsto z).comp tendsto_nat_floor_atTop
  have hlim := (primeCounting_interval_tendsto hf hg hr hl).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hr1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(1 / 4 : ℝ) < 0)
    simpa only [Real.rpow_zero] using hh
  refine hlim.congr' ?_
  filter_upwards [(lowerStrip_endpoint_ratio_tendsto z).eventually (gt_mem_nhds hr1),
    (lowerStrip_endpoints_tendsto z).1.eventually_gt_atTop 0] with X hrX hpX
  have hfloors : ⌊lowerStripPm (X : ℝ) z⌋₊ ≤ ⌊lowerStripPp (X : ℝ) z⌋₊ :=
    Nat.floor_mono ((div_lt_one hpX).mp hrX).le
  have hcard : (lowerStripPrimes X z).card =
      Nat.primeCounting ⌊lowerStripPp (X : ℝ) z⌋₊ - Nat.primeCounting ⌊lowerStripPm (X : ℝ) z⌋₊ :=
    primesIoc_card _ _ hfloors
  simp only [Function.comp_apply, f, g, Nat.floor_natCast, hcard,
    Nat.cast_sub (Nat.monotone_primeCounting hfloors)]

/-- PNT prime-count asymptotic for the moving upper strip. -/
theorem upperStrip_primeCounting_tendsto (z : ℝ) :
    Tendsto
      (fun X : ℕ =>
        ((upperStripPrimes X z).card : ℝ) * Real.log (upperStripPp X z) /
          upperStripPp X z)
      atTop (𝓝 (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) := by
  convert lowerStrip_primeCounting_tendsto (-z) using 1
  funext X
  unfold upperStripPrimes lowerStripPrimes upperStripPm lowerStripPm
    upperStripPp lowerStripPp upperStripD lowerStripD upperStripU lowerStripU
  norm_num

/-- The upper moving package eventually satisfies the two concrete per-prime
mean budgets at `η=1/100`. -/
theorem upperStrip_mean_budgets (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ upperStripPrimes X z,
      1 / (p : ℝ) ≤ StripMinorant.epsj (1 / 100) (upperStripD X z) ∧
      6 * (StripMinorant.bump0Lip * 5000 *
        ((upperStripD X z : ℝ) + 1) ^ 5 / (1 / 100 : ℝ) ^ 2) ≤ p := by
  -- Get the tendsto result for upperStripPm
  have h_tendsto := upperStrip_endpoints_tendsto z
  -- upperStripPm tends to infinity
  have h_pm_tendsto : Filter.Tendsto (fun X : ℕ => upperStripPm (X : ℝ) z) Filter.atTop Filter.atTop := h_tendsto.2
  -- upperStripD tends to infinity
  have h_d_tendsto : Filter.Tendsto (fun X : ℕ => upperStripD (X : ℝ) z) Filter.atTop Filter.atTop := upperStripD_tendsto_atTop z
  -- Define the two bounds as functions of upperStripD
  set bound1 := fun D : ℕ => (10000 : ℝ) * ((D : ℝ) + 1) ^ 2 with hbound1
  set bound2 := fun D : ℕ => 6 * (StripMinorant.bump0Lip * 5000 * ((D : ℝ) + 1) ^ 5 / (1 / 100 : ℝ) ^ 2) with hbound2
  -- The bounds tend to infinity as polynomials in upperStripD
  have h_bound1_tendsto : Filter.Tendsto bound1 Filter.atTop Filter.atTop := by
    rw [ Filter.tendsto_atTop_atTop ]
    intro b
    use Nat.ceil (b / 10000 - 1)
    intro D hD
    have hD' : (D : ℝ) ≥ b / 10000 - 1 := Nat.le_ceil _ |>.trans (by exact_mod_cast hD : _ ≤ (D : ℝ))
    nlinarith
  have h_bump_pos : 0 < StripMinorant.bump0Lip := by
    by_contra h
    push_neg at h
    have h_eq : ∀ x y : ℝ, StripMinorant.bump0 x = StripMinorant.bump0 y := by
      intro x y
      have hbound := StripMinorant.bump0Lip_bound x y
      have h1 : |StripMinorant.bump0 x - StripMinorant.bump0 y| ≤ 0 := by nlinarith [abs_nonneg (StripMinorant.bump0 x - StripMinorant.bump0 y), abs_nonneg (x - y)]
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
    have h_const : ∃ c : ℝ, ∀ x, StripMinorant.bump0 x = c := by
      use StripMinorant.bump0 0
      intro x
      exact h_eq x 0
    obtain ⟨c, hc⟩ := h_const
    have hc_ne : c ≠ 0 := by
      intro hc0
      have : ∫ x, StripMinorant.bump0 x = 0 := by simp [funext hc, hc0]
      linarith [StripMinorant.bump0_spec.2.2.2]
    have h_support : tsupport (fun _ => c) ⊆ Set.Ioo (-1:ℝ) 1 := by
      have := StripMinorant.bump0_spec.2.2.1
      rw [show StripMinorant.bump0 = fun _ => c from funext hc] at this
      exact this
    have h_univ : tsupport (fun _ : ℝ => c) = Set.univ := by
      have hsupp : Function.support (fun _ : ℝ => c) = Set.univ := Function.support_const hc_ne
      rw [tsupport]
      simp [hsupp]
    rw [h_univ] at h_support
    have : (2 : ℝ) ∈ Set.univ := Set.mem_univ 2
    have h2 : (2 : ℝ) ∈ Set.Ioo (-1) 1 := h_support this
    norm_num at h2
  have h_bound2_tendsto : Filter.Tendsto bound2 Filter.atTop Filter.atTop := by
    unfold bound2
    have h_coeff_pos : 0 < 6 * (StripMinorant.bump0Lip * 5000 / (1 / 100 : ℝ) ^ 2) := by positivity
    have h_poly : Filter.Tendsto (fun D : ℕ => ((D : ℝ) + 1) ^ 5) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun x => ?_
      use Nat.ceil (max x 1)
      intro D hD
      have hD' : (D : ℝ) ≥ max x 1 := Nat.le_ceil _ |>.trans (by exact_mod_cast hD)
      have h1 : (D : ℝ) + 1 ≥ 1 := by linarith
      have h2 : (D : ℝ) + 1 ≥ x := by linarith [max_le_iff.mp hD']
      have h3 : ((D : ℝ) + 1) ^ 5 ≥ ((D : ℝ) + 1) := by
        exact le_self_pow₀ h1 (by norm_num)
      linarith
    have h_eq : ∀ D : ℕ, 6 * (StripMinorant.bump0Lip * 5000 * ((D : ℝ) + 1) ^ 5 / (1 / 100 : ℝ) ^ 2) =
      (6 * (StripMinorant.bump0Lip * 5000 / (1 / 100 : ℝ) ^ 2)) * ((D : ℝ) + 1) ^ 5 := by
      intro D; ring
    simp_rw [h_eq]
    exact Filter.Tendsto.const_mul_atTop h_coeff_pos h_poly
  -- Define the combined bound as the max of both bounds
  set combinedBound := fun D : ℕ => max (bound1 D) (bound2 D) with hcombinedBound
  have h_combined_tendsto : Filter.Tendsto (fun X : ℕ => combinedBound (upperStripD X z)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun X : ℕ => bound1 (upperStripD X z)) Filter.atTop Filter.atTop :=
      h_bound1_tendsto.comp h_d_tendsto
    exact Filter.tendsto_atTop_mono (fun n => le_max_left _ _) h1
  -- Eventually upperStripPm exceeds the combined bound
  have h_eventually : ∀ᶠ X : ℕ in Filter.atTop, upperStripPm (X : ℝ) z > combinedBound (upperStripD X z) := by
    -- Use that exp(x)/x^n → ∞, so eventually exp(y) > any polynomial in y
    have h_exp_dom : Filter.Tendsto (fun y : ℝ => y ^ 5 * Real.exp (-y)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5
    -- For any C > 0, eventually exp(y) > C * y^5
    have h_exp_gt : ∀ C > 0, ∀ᶠ y : ℝ in Filter.atTop, Real.exp y > C * y ^ 5 := by
      intro C hC
      have h_eventually_small : ∀ᶠ y : ℝ in Filter.atTop, y ^ 5 * Real.exp (-y) < 1 / C := by
        exact h_exp_dom.eventually (gt_mem_nhds <| by positivity)
      filter_upwards [h_eventually_small, Filter.eventually_ge_atTop 1] with y hy hy1
      have hy_pos : 0 < y := by linarith
      rw [Real.exp_neg, mul_comm] at hy
      have hexp_pos : 0 < Real.exp y := Real.exp_pos y
      have h1 : y ^ 5 < Real.exp y / C := by
        have hy' : y ^ 5 * (Real.exp y)⁻¹ < C⁻¹ := by rw [mul_comm] at hy; simpa using hy
        have := mul_lt_mul_of_pos_right hy' hexp_pos
        simp [div_eq_mul_inv] at this ⊢
        linarith
      have h2 : C * y ^ 5 < Real.exp y := by
        rw [lt_div_iff₀ hC] at h1
        linarith
      linarith
    -- We need to show that the exponent Ldef X / (upperStripD X z + 1/2) tends to infinity
    -- First, show that Ldef X / (upperStripD X z)^2 is eventually > (log 2)/2
    have h_L_div_d_sq_eventually : ∀ᶠ X : ℕ in Filter.atTop,
        Ldef X / (upperStripD X z : ℝ) ^ 2 > Real.log 2 / 2 := by
      have h_pos : Real.log 2 / 2 < Real.log 2 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith
      exact ((upperStrip_L_div_d_sq_tendsto z).eventually (lt_mem_nhds h_pos))
    -- Eventually, Ldef X > (log 2)/2 * (upperStripD X z)^2
    have h_L_ge : ∀ᶠ X : ℕ in Filter.atTop,
        Ldef X > (Real.log 2 / 2) * (upperStripD X z : ℝ) ^ 2 := by
      filter_upwards [h_L_div_d_sq_eventually, (upperStripD_tendsto_atTop z).eventually_gt_atTop 0]
        with X h1 h2
      have hpos : (0 : ℝ) < (upperStripD X z : ℝ) ^ 2 := by positivity
      rwa [gt_iff_lt, lt_div_iff₀ hpos] at h1
    -- Next, show that Ldef X / (upperStripD X z + 1/2) > c * upperStripD X z eventually
    -- For D ≥ 1: D^2 / (D + 1/2) ≥ D/2, so (log 2)/2 * D^2 / (D + 1/2) ≥ (log 2)/4 * D
    have h_exp_arg_eventually : ∀ᶠ X : ℕ in Filter.atTop,
        Ldef X / (upperStripD X z + 1/2) > (Real.log 2 / 4) * (upperStripD X z : ℝ) := by
      filter_upwards [h_L_ge, (upperStripD_tendsto_atTop z).eventually_ge_atTop 1] with X h1 h2
      have hD_nat : (1 : ℕ) ≤ upperStripD X z := h2
      have hD_pos : (0 : ℝ) < upperStripD X z := by positivity
      have hD_ge1 : (1 : ℝ) ≤ upperStripD X z := by norm_cast
      -- Ldef X / (D + 1/2) > (log 2)/2 * D^2 / (D + 1/2) ≥ (log 2)/2 * D/2 = (log 2)/4 * D
      have h_bound : (upperStripD X z : ℝ) ^ 2 / (upperStripD X z + 1/2) ≥ (upperStripD X z : ℝ) / 2 := by
        rw [ge_iff_le, div_le_div_iff₀] <;> nlinarith
      have h_exp_arg_ge : Ldef X / (upperStripD X z + 1/2) >
          (Real.log 2 / 2) * ((upperStripD X z : ℝ) ^ 2 / (upperStripD X z + 1/2)) := by
        rw [← mul_div_assoc]
        gcongr
      linarith [mul_le_mul_of_nonneg_left h_bound (by positivity : (0 : ℝ) ≤ Real.log 2 / 2)]
    -- The constant in bound2
    set C := 6 * (StripMinorant.bump0Lip * 5000 / (1 / 100 : ℝ) ^ 2) with hC_def
    have hC_pos : 0 < C := by positivity
    -- bound2 D = C * (D + 1)^5
    have h_bound2_eq : ∀ D : ℕ, bound2 D = C * ((D : ℝ) + 1) ^ 5 := by
      intro D
      simp only [hbound2]
      ring
    -- For y ≥ 1, (y + 1)^5 ≤ 32 * y^5
    have h_poly_bound : ∀ y : ℝ, 1 ≤ y → (y + 1) ^ 5 ≤ 32 * y ^ 5 := by
      intro y hy
      have hy_pos : 0 < y := by linarith
      have h1 : y + 1 ≤ 2 * y := by linarith
      have h2 : (y + 1) ^ 5 ≤ (2 * y) ^ 5 := by gcongr
      simp only [mul_pow] at h2
      linarith
    -- For c > 0, eventually exp(c * D) > C * (D + 1)^5 for D ≥ 1
    have h_exp_scaled : ∀ c : ℝ, 0 < c → ∀ᶠ D : ℝ in Filter.atTop, Real.exp (c * D) > C * (D + 1) ^ 5 := by
      intro c hc
      -- For D ≥ 1: D + 1 ≤ (1 + 1/c) * c * D when c * D ≥ 1
      -- Let K = (1 + 1/c)^5 = ((c + 1)/c)^5
      -- For y = c * D ≥ 1: (D + 1)^5 ≤ K * y^5
      -- So if exp(y) > C * K * y^5, then exp(c * D) > C * (D + 1)^5
      set K := ((c + 1) / c) ^ 5 with hK_def
      have hK_pos : 0 < K := by positivity
      have h := h_exp_gt (C * K) (by positivity)
      -- We need exp(c * D) > C * K * (c * D)^5 eventually
      -- h says: eventually exp(y) > C * K * y^5 for large y
      -- So for large D, with y = c * D, we get exp(c * D) > C * K * (c * D)^5
      -- And (c * D + 1)^5 ≤ K * (c * D)^5 when c * D ≥ 1
      filter_upwards [Filter.Tendsto.eventually (tendsto_id.const_mul_atTop hc) h, Filter.eventually_ge_atTop (1 / c)]
        with D hy hy1
      have hD_pos : 0 < D := by
        have : 0 < 1 / c := one_div_pos.mpr hc
        linarith
      have hcD_pos : 0 < c * D := by nlinarith
      have hcD_ge1 : 1 ≤ c * D := by nlinarith [one_div_pos.mpr hc, mul_div_cancel₀ 1 hc.ne']
      -- For c * D ≥ 1: (D + 1)^5 ≤ K * (c * D)^5
      have h_bound : (D + 1) ^ 5 ≤ K * (c * D) ^ 5 := by
        have h1 : D + 1 ≤ (c + 1) / c * (c * D) := by
          field_simp
          nlinarith
        have hD_nonneg : 0 ≤ D := by linarith
        calc (D + 1) ^ 5 ≤ ((c + 1) / c * (c * D)) ^ 5 := by gcongr
          _ = ((c + 1) / c) ^ 5 * (c * D) ^ 5 := by ring
          _ = K * (c * D) ^ 5 := by rfl
      have h1 : Real.exp (c * D) > C * K * (c * D) ^ 5 := hy
      calc Real.exp (c * D) > C * K * (c * D) ^ 5 := h1
        _ = C * (K * (c * D) ^ 5) := by ring
        _ ≥ C * (D + 1) ^ 5 := by gcongr
    -- Use h_exp_gt with constant 32 * C
    have h_exp_bound2 : Filter.Eventually (fun y : ℝ => Real.exp y > C * (y + 1) ^ 5) Filter.atTop := by
      have h := h_exp_gt (32 * C) (by positivity)
      filter_upwards [h, Filter.eventually_ge_atTop 1] with y hy hy1
      have hy_pos : 0 < y := by linarith
      have h_poly := h_poly_bound y hy1
      have h1 : Real.exp y > 32 * C * y ^ 5 := hy
      have h2 : (32 : ℝ) * C * y ^ 5 = C * (32 * y ^ 5) := by ring
      have h3 : C * (32 * y ^ 5) ≥ C * (y + 1) ^ 5 := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
        exact h_poly
      linarith
    -- bound2 grows faster than bound1: eventually bound2 D ≥ bound1 D
    -- bound1 D = 10000 * (D + 1)^2, bound2 D = C * (D + 1)^5
    -- So we need C * (D + 1)^5 ≥ 10000 * (D + 1)^2
    -- i.e., C * (D + 1)^3 ≥ 10000
    have h_bound2_ge_bound1 : ∀ᶠ D : ℕ in Filter.atTop, bound2 D ≥ bound1 D := by
      -- For D ≥ 1: (D + 1)^3 ≥ D^3 ≥ 1
      -- We need C * (D + 1)^3 ≥ 10000
      -- Since C > 0, this holds for large enough D
      have h_poly_growth : ∀ᶠ D : ℕ in Filter.atTop, C * ((D : ℝ) + 1) ^ 3 ≥ 10000 := by
        have : Filter.Tendsto (fun D : ℕ => C * ((D : ℝ) + 1) ^ 3) Filter.atTop Filter.atTop := by
          apply Filter.Tendsto.const_mul_atTop hC_pos
          refine Filter.tendsto_atTop_atTop.mpr fun x => ?_
          use Nat.ceil (max x 1)
          intro D hD
          have hD' : (D : ℝ) ≥ max x 1 := Nat.le_ceil _ |>.trans (by exact_mod_cast hD)
          have h1 : (D : ℝ) + 1 ≥ 1 := by linarith
          have h2 : ((D : ℝ) + 1) ^ 3 ≥ ((D : ℝ) + 1) := by
            exact le_self_pow₀ h1 (by norm_num)
          linarith [max_le_iff.mp hD']
        exact this.eventually_ge_atTop 10000
      filter_upwards [h_poly_growth, Filter.eventually_ge_atTop 1] with D h1 h2
      simp only [hbound1, hbound2]
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast h2
      have hD1p : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith
      have hC_eq : C = 6 * (StripMinorant.bump0Lip * 5000 / (1 / 100 : ℝ) ^ 2) := rfl
      calc 6 * (StripMinorant.bump0Lip * 5000 * ((D : ℝ) + 1) ^ 5 / (1 / 100 : ℝ) ^ 2)
          = C * ((D : ℝ) + 1) ^ 5 := by ring
        _ = C * ((D : ℝ) + 1) ^ 3 * ((D : ℝ) + 1) ^ 2 := by ring
        _ ≥ 10000 * ((D : ℝ) + 1) ^ 2 := by nlinarith
    -- h_bound2_ge_bound1 is over ℕ → ℕ, compose with upperStripD_tendsto
    have h_bound2_ge_bound1_comp : ∀ᶠ X : ℕ in Filter.atTop,
        bound2 (upperStripD X z) ≥ bound1 (upperStripD X z) := by
      have h1 : Filter.Tendsto (fun X : ℕ => upperStripD X z) Filter.atTop Filter.atTop := h_d_tendsto
      exact Filter.Tendsto.eventually h1 h_bound2_ge_bound1
    -- Now combine: eventually upperStripPm > bound2 ≥ combinedBound
    have h_upperStripPm_eq : ∀ X : ℕ, upperStripPm (X : ℝ) z = Real.exp (Ldef X / (upperStripD X z + 1/2)) := by
      intro X
      unfold upperStripPm
      rfl
    -- Compose h_exp_bound2 with upperStripD_tendsto_atTop
    -- First show that coercion ℕ → ℝ tends to infinity
    have h_nat_to_real : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    -- h_exp_bound2 is over ℝ, but upperStripD returns ℕ
    -- We need to compose: ℕ → upperStripD → ℕ → ℝ → property
    have h_exp_bound2_nat : Filter.Eventually (fun X : ℕ =>
        Real.exp (upperStripD X z) > C * (upperStripD X z + 1) ^ 5) Filter.atTop := by
      have h1 : Filter.Tendsto (fun X : ℕ => (upperStripD X z : ℝ)) Filter.atTop Filter.atTop :=
        h_nat_to_real.comp h_d_tendsto
      exact Filter.Tendsto.eventually h1 h_exp_bound2
    -- Use h_exp_scaled with c = Real.log 2 / 4
    have h_exp_scaled' := h_exp_scaled (Real.log 2 / 4) (by positivity)
    -- Convert h_exp_scaled' to work with naturals
    have h_exp_scaled_nat : Filter.Eventually (fun X : ℕ =>
        Real.exp (Real.log 2 / 4 * (upperStripD X z : ℝ)) > C * ((upperStripD X z : ℝ) + 1) ^ 5) Filter.atTop := by
      have h1 : Filter.Tendsto (fun X : ℕ => (upperStripD X z : ℝ)) Filter.atTop Filter.atTop :=
        h_nat_to_real.comp h_d_tendsto
      exact Filter.Tendsto.eventually h1 h_exp_scaled'
    filter_upwards [h_exp_arg_eventually, h_exp_bound2_nat, h_exp_scaled_nat,
        (upperStripD_tendsto_atTop z).eventually_ge_atTop 1, h_bound2_ge_bound1_comp]
      with X h1 h2 h3 h4 h5
    have hD_pos : (0 : ℝ) < upperStripD X z := by positivity
    have hD_ge1 : (1 : ℝ) ≤ upperStripD X z := by exact_mod_cast h4
    have h_exp_gt_X : Real.exp (Ldef X / (upperStripD X z + 1/2)) >
        C * ((upperStripD X z : ℝ) + 1) ^ 5 := by
      have h_exp1 : Real.exp (Ldef X / (upperStripD X z + 1/2)) > Real.exp ((Real.log 2 / 4) * upperStripD X z) :=
        Real.exp_lt_exp.mpr h1
      have h_exp2 : Real.exp ((Real.log 2 / 4) * upperStripD X z) >
          C * ((upperStripD X z : ℝ) + 1) ^ 5 := h3
      linarith
    have h_step1 : upperStripPm (X : ℝ) z > C * ((upperStripD X z : ℝ) + 1) ^ 5 := by
      rw [h_upperStripPm_eq X]
      exact h_exp_gt_X
    have h_step2 : C * ((upperStripD X z : ℝ) + 1) ^ 5 = bound2 (upperStripD X z) := by
      rw [h_bound2_eq]
    -- Now: upperStripPm > bound2 and bound2 ≥ bound1, so combinedBound = bound2
    have h_step3 : combinedBound (upperStripD X z) = bound2 (upperStripD X z) := by
      rw [hcombinedBound]
      exact max_eq_right h5
    linarith
  filter_upwards [h_eventually] with X hX p hp
  -- Extract the ledger info: p is prime, upperStripPm X z < p, p ≤ upperStripPp X z
  have h_ledger := upperStripPrimes_ledger hp
  -- First condition: 1/p ≤ epsj
  constructor
  · -- We need 1/p ≤ epsj(1/100, upperStripD X z) = 1/(10000*(D+1)^2)
    -- Since p > bound1(D) = 10000*(D+1)^2, we have 1/p < 1/bound1(D) = epsj
    have hp_gt_bound1 : p > bound1 (upperStripD X z) := by
      calc (p : ℝ) > upperStripPm (X : ℝ) z := h_ledger.2.1
        _ > combinedBound (upperStripD X z) := hX
        _ ≥ bound1 (upperStripD X z) := le_max_left _ _
    -- epsj(1/100, D) = (1/100) / (100 * (D+1)^2) = 1 / (10000 * (D+1)^2) = 1 / bound1(D)
    have h_epsj : StripMinorant.epsj (1 / 100) (upperStripD X z) = 1 / bound1 (upperStripD X z) := by
      unfold StripMinorant.epsj bound1
      field_simp
      ring
    rw [h_epsj]
    exact one_div_le_one_div_of_le (by positivity : 0 < bound1 (upperStripD X z)) hp_gt_bound1.le
  · -- Second condition: bound2 ≤ p
    have hp_gt_bound2 : p > bound2 (upperStripD X z) := by
      calc (p : ℝ) > upperStripPm (X : ℝ) z := h_ledger.2.1
        _ > combinedBound (upperStripD X z) := hX
        _ ≥ bound2 (upperStripD X z) := le_max_right _ _
    simp only [hbound2] at hp_gt_bound2
    linarith

/-- The lower moving package satisfies the same budgets, by applying the upper
package result at shift `-z`. -/
theorem lowerStrip_mean_budgets (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ lowerStripPrimes X z,
      1 / (p : ℝ) ≤ StripMinorant.epsj (1 / 100) (lowerStripD X z) ∧
      6 * (StripMinorant.bump0Lip * 5000 *
        ((lowerStripD X z : ℝ) + 1) ^ 5 / (1 / 100 : ℝ) ^ 2) ≤ p := by
  simpa [upperStripPrimes, lowerStripPrimes, upperStripPm, lowerStripPm,
    upperStripPp, lowerStripPp, upperStripD, lowerStripD,
    upperStripU, lowerStripU, sub_eq_add_neg] using upperStrip_mean_budgets (-z)

end Erdos731
end
