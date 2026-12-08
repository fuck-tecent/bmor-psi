import Mathlib
import Conjectures.Erdos.P731.Part19
import Conjectures.Erdos.P731.Part22
import Conjectures.Erdos.P731.Part28

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteParametersX ===
section
/-!
# Concrete `(X,z)` strip parameter package

This file fixes the paper parameters `α=1/4`, `β=1/2`, `κ=1/10`, `R=50`,
`η=1/100` and introduces the two concrete edge packages.  It does not add a
generic parameter abstraction.
-/

namespace Erdos731

noncomputable def lowerStripU (X z : ℝ) : ℝ := u0 X - z
noncomputable def upperStripU (X z : ℝ) : ℝ := u0 X + z

noncomputable def lowerStripD (X z : ℝ) : ℕ := ⌊Ldef X / lowerStripU X z⌋₊ + 1
noncomputable def upperStripD (X z : ℝ) : ℕ := ⌊Ldef X / upperStripU X z⌋₊ + 1

noncomputable def lowerStripPm (X z : ℝ) : ℝ :=
  Real.exp (Ldef X / (lowerStripD X z + (1 / 2 : ℝ)))
noncomputable def lowerStripPp (X z : ℝ) : ℝ :=
  Real.exp (Ldef X / (lowerStripD X z + (1 / 4 : ℝ)))
noncomputable def upperStripPm (X z : ℝ) : ℝ :=
  Real.exp (Ldef X / (upperStripD X z + (1 / 2 : ℝ)))
noncomputable def upperStripPp (X z : ℝ) : ℝ :=
  Real.exp (Ldef X / (upperStripD X z + (1 / 4 : ℝ)))

noncomputable def lowerStripK (X z : ℝ) : ℕ := ⌊(lowerStripPp X z) ^ (1 / 10 : ℝ)⌋₊
noncomputable def upperStripK (X z : ℝ) : ℕ := ⌊(upperStripPp X z) ^ (1 / 10 : ℝ)⌋₊

noncomputable def lowerStripPrimes (X z : ℝ) : Finset ℕ :=
  primesIoc ⌊lowerStripPm X z⌋₊ ⌊lowerStripPp X z⌋₊
noncomputable def upperStripPrimes (X z : ℝ) : Finset ℕ :=
  primesIoc ⌊upperStripPm X z⌋₊ ⌊upperStripPp X z⌋₊

/-- The fixed numerical parameters have the ranges required by the existing
minorant and packet estimates. -/
lemma concrete_strip_parameter_ranges :
    (0 : ℝ) < 1 / 100 ∧ (1 / 100 : ℝ) ≤ 1 / 100 ∧
    (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 ∧
    (1 / 4 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 10 := by
  norm_num

/-
Exact membership ledger for the concrete lower-edge prime interval.
-/
lemma mem_lowerStripPrimes {X z : ℝ} {p : ℕ} :
    p ∈ lowerStripPrimes X z ↔
      ⌊lowerStripPm X z⌋₊ < p ∧ p ≤ ⌊lowerStripPp X z⌋₊ ∧ p.Prime := by
  -- By definition of `primesIoc`, we have `p ∈ primesIoc a b ↔ a < p ∧ p ≤ b ∧ p.Prime`.
  simp [lowerStripPrimes, primesIoc];
  grind

/-
Exact membership ledger for the concrete upper-edge prime interval.
-/
lemma mem_upperStripPrimes {X z : ℝ} {p : ℕ} :
    p ∈ upperStripPrimes X z ↔
      ⌊upperStripPm X z⌋₊ < p ∧ p ≤ ⌊upperStripPp X z⌋₊ ∧ p.Prime := by
  exact mem_primesIoc

/-
Lower-edge members are prime and lie in the intended real interval.
-/
lemma lowerStripPrimes_ledger {X z : ℝ} {p : ℕ}
    (hp : p ∈ lowerStripPrimes X z) :
    p.Prime ∧ lowerStripPm X z < p ∧ (p : ℝ) ≤ lowerStripPp X z := by
  rw [ mem_lowerStripPrimes ] at hp;
  exact ⟨ hp.2.2, Nat.lt_of_floor_lt hp.1, Nat.floor_le ( show 0 ≤ lowerStripPp X z from Real.exp_nonneg _ ) |> le_trans ( Nat.cast_le.mpr hp.2.1 ) ⟩

/-
Upper-edge members are prime and lie in the intended real interval.
-/
lemma upperStripPrimes_ledger {X z : ℝ} {p : ℕ}
    (hp : p ∈ upperStripPrimes X z) :
    p.Prime ∧ upperStripPm X z < p ∧ (p : ℝ) ≤ upperStripPp X z := by
  obtain ⟨hp_prime, hp_interval⟩ := mem_upperStripPrimes.mp hp;
  exact ⟨ hp_interval.2, Nat.lt_of_floor_lt hp_prime, Nat.floor_le ( show 0 ≤ upperStripPp X z from Real.exp_nonneg _ ) |> le_trans ( Nat.cast_le.mpr hp_interval.1 ) ⟩

/-
The lower concrete endpoint is below the target edge whenever the saddle
coordinate is positive.
-/
lemma lowerStripPp_lt_edge {X z : ℝ}
    (hu : 0 < lowerStripU X z) :
    lowerStripPp X z < calF X * Real.exp (-z) := by
  rw [lowerStripPp, calF, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  change Ldef X / ((lowerStripD X z : ℝ) + 1 / 4) < lowerStripU X z
  apply (div_lt_iff₀ (by positivity)).2
  have hf := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (Ldef X / lowerStripU X z))
  simp only [lowerStripD, Nat.cast_add, Nat.cast_one]
  nlinarith

/-
The upper concrete endpoint is below the target edge whenever the saddle
coordinate is positive.
-/
lemma upperStripPp_lt_edge {X z : ℝ}
    (hu : 0 < upperStripU X z) :
    upperStripPp X z < calF X * Real.exp z := by
  simpa only [lowerStripU, upperStripU, lowerStripD, upperStripD,
    lowerStripPp, upperStripPp, sub_neg_eq_add, neg_neg] using
      (lowerStripPp_lt_edge (X := X) (z := -z) (by
        simpa only [lowerStripU, upperStripU, sub_neg_eq_add] using hu))

/-
Concrete lower strip primes satisfy the edge bound.
-/
lemma lowerStripPrimes_le_edge {X z : ℝ} {p : ℕ}
    (hu : 0 < lowerStripU X z)
    (hp : p ∈ lowerStripPrimes X z) :
    (p : ℝ) ≤ calF X * Real.exp (-z) := by
  convert le_trans _ ( le_of_lt ( lowerStripPp_lt_edge hu ) );
  exact lowerStripPrimes_ledger hp |>.2.2

/-
Concrete upper strip primes satisfy the edge bound.
-/
lemma upperStripPrimes_le_edge {X z : ℝ} {p : ℕ}
    (hu : 0 < upperStripU X z)
    (hp : p ∈ upperStripPrimes X z) :
    (p : ℝ) ≤ calF X * Real.exp z := by
  exact le_trans ( upperStripPrimes_ledger hp |>.2.2 ) ( le_of_lt ( upperStripPp_lt_edge hu ) )

/-
For each fixed shift, the lower saddle coordinate is eventually positive.
-/
lemma lowerStripU_eventually_pos (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop, 0 < lowerStripU X z := by
  convert Filter.Tendsto.eventually ( Filter.Tendsto.comp ( Erdos731.saddleU_tendsto_atTop z ) ( Erdos731.sval_tendsto_atTop ) ) ( Filter.eventually_gt_atTop 0 ) using 1;
  ext; simp [lowerStripU, saddleU, u0];
  constructor <;> intro h <;> linarith

/-
For each fixed shift, the upper saddle coordinate is eventually positive.
-/
lemma upperStripU_eventually_pos (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop, 0 < upperStripU X z := by
  convert Filter.Tendsto.eventually ( saddleU_tendsto_atTop ( -z ) |> Filter.Tendsto.comp <| sval_tendsto_atTop ) ( Filter.eventually_gt_atTop 0 ) using 1;
  unfold upperStripU saddleU; norm_num;
  ext; unfold u0; ring_nf;

/-
The requested lower-edge bridge from the moving `(X,z)` package to the
existing model-path estimates.
-/
theorem lowerStrip_saddle_bridge (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      |Ldef X - Real.log 2 * (lowerStripD X z : ℝ) ^ 2| ≤
        C * (z + Real.log (Ldef X)) *
          ((lowerStripD X z : ℝ) + 1 / 4) := by
  -- We analyze the expression $L - \log 2 \cdot d^2$ in terms of $q = L/u$ and $s = \sqrt{\log 2 \cdot L}$.
  have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |Ldef (X : ℝ) - Real.log 2 * (Ldef (X : ℝ) / lowerStripU (X : ℝ) z) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (lowerStripD (X : ℝ) z + 1 / 4) := by
    -- We'll use that $u \sim s$ and $q \sim s / \log 2$ for large $X$.
    have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |lowerStripU (X : ℝ) z - sval (X : ℝ)| ≤ 10 * (z + Real.log (Ldef (X : ℝ))) := by
      have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |(1 / 2) * Real.log (2 * sval (X : ℝ)) - z| ≤ 10 * (z + Real.log (Ldef (X : ℝ))) := by
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, Real.log (2 * sval (X : ℝ)) ≤ 2 * Real.log (Ldef (X : ℝ)) := by
          have h_approx : ∀ᶠ X : ℕ in Filter.atTop, 2 * sval (X : ℝ) ≤ (Ldef (X : ℝ)) ^ 2 := by
            have h_approx : ∀ᶠ X : ℕ in Filter.atTop, 2 * Real.sqrt (Real.log 2 * Ldef (X : ℝ)) ≤ (Ldef (X : ℝ)) ^ 2 := by
              have h_approx : ∀ᶠ X : ℕ in Filter.atTop, Ldef (X : ℝ) ≥ 4 := by
                have h_approx : Filter.Tendsto (fun X : ℕ => Ldef (X : ℝ)) Filter.atTop Filter.atTop := by
                  exact Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ ⌈x⌉₊ + 1, fun n hn => by linarith [ Nat.le_ceil x, show ( n : ℝ ) ≥ ⌈x⌉₊ + 1 by exact_mod_cast hn ] ⟩;
                exact h_approx.eventually_ge_atTop 4
              filter_upwards [ h_approx ] with X hX using by nlinarith [ sq_nonneg ( Ldef X - 2 ), Real.mul_self_sqrt ( show 0 ≤ Real.log 2 * Ldef X by exact mul_nonneg ( Real.log_nonneg one_le_two ) ( by linarith ) ), Real.log_le_sub_one_of_pos zero_lt_two, Real.log_pos one_lt_two ] ;
            exact h_approx;
          filter_upwards [ h_approx, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂;
          erw [ ← Real.log_pow ] ; gcongr;
          exact mul_pos zero_lt_two ( Real.sqrt_pos.mpr ( mul_pos ( Real.log_pos one_lt_two ) ( Real.log_pos ( by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast, show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ] ) ) ) );
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, Real.log (2 * sval (X : ℝ)) ≥ 0 := by
          have h_approx : Filter.Tendsto (fun X : ℕ => sval (X : ℝ)) Filter.atTop Filter.atTop := by
            exact sval_tendsto_atTop;
          exact h_approx.eventually_gt_atTop 1 |> fun h => h.mono fun X hX => Real.log_nonneg <| by linarith;
        filter_upwards [ ‹∀ᶠ X : ℕ in Filter.atTop, Real.log ( 2 * sval X ) ≤ 2 * Real.log ( Ldef X ) ›, ‹∀ᶠ X : ℕ in Filter.atTop, Real.log ( 2 * sval X ) ≥ 0› ] with X hX₁ hX₂ using abs_le.mpr ⟨ by linarith, by linarith ⟩;
      convert h_approx using 2 ; unfold lowerStripU ; ring_nf;
      unfold u0; ring_nf;
    -- Using the approximation $|u - s| \leq 10(z + \log L)$, we can bound $|L - \log 2 \cdot q^2|$.
    have h_bound : ∀ᶠ X : ℕ in Filter.atTop, |Ldef (X : ℝ) - Real.log 2 * (Ldef (X : ℝ) / lowerStripU (X : ℝ) z) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (Ldef (X : ℝ) / lowerStripU (X : ℝ) z) := by
      have h_approx : ∀ᶠ X : ℕ in Filter.atTop, lowerStripU (X : ℝ) z ≥ sval (X : ℝ) / 2 ∧ lowerStripU (X : ℝ) z ≤ 2 * sval (X : ℝ) := by
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, 10 * (z + Real.log (Ldef (X : ℝ))) ≤ sval (X : ℝ) / 2 := by
          have h_approx : Filter.Tendsto (fun X : ℕ => (z + Real.log (Ldef (X : ℝ))) / sval (X : ℝ)) Filter.atTop (nhds 0) := by
            have h_approx : Filter.Tendsto (fun X : ℕ => Real.log (Ldef (X : ℝ)) / sval (X : ℝ)) Filter.atTop (nhds 0) := by
              have h_approx : Filter.Tendsto (fun X : ℕ => Real.log (Ldef (X : ℝ)) / Real.sqrt (Ldef (X : ℝ))) Filter.atTop (nhds 0) := by
                have h_approx : Filter.Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
                  -- Let $y = \sqrt{x}$, so we can rewrite the limit as $\lim_{y \to \infty} \frac{\log(y^2)}{y}$.
                  suffices h_log_sqrt_y : Filter.Tendsto (fun y : ℝ => Real.log (y^2) / y) Filter.atTop (nhds 0) by
                    have := h_log_sqrt_y.comp ( show Filter.Tendsto ( fun x : ℝ => Real.sqrt x ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr fun x => ⟨ x ^ 2, fun y hy => Real.le_sqrt_of_sq_le <| by nlinarith ⟩ );
                    exact this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.sq_sqrt hx.le ] );
                  -- Let $z = \frac{1}{y}$, so we can rewrite the limit as $\lim_{z \to 0^+} 2z \log(1/z)$.
                  suffices h_log_recip : Filter.Tendsto (fun z : ℝ => 2 * z * Real.log (1 / z)) (Filter.map (fun y => 1 / y) Filter.atTop) (nhds 0) by
                    exact h_log_recip.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm] );
                  norm_num +zetaDelta at *;
                  exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
                exact h_approx.comp <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ ⌈Real.exp x⌉₊ + 1, fun n hn => by linarith [ Nat.le_ceil ( Real.exp x ), Real.log_exp x, Real.log_le_log ( by positivity ) ( show ( 2 * n : ℝ ) ≥ Real.exp x by linarith [ Nat.le_ceil ( Real.exp x ), show ( n : ℝ ) ≥ ⌈Real.exp x⌉₊ + 1 by exact_mod_cast hn ] ), show Ldef ( n : ℝ ) ≥ Real.log ( 2 * n ) by exact le_rfl ] ⟩;
              convert h_approx.div_const ( Real.sqrt ( Real.log 2 ) ) using 2 <;> norm_num [ sval ] ; ring_nf;
              unfold cval; norm_num [ mul_assoc, mul_comm, mul_left_comm ] ;
              exact Or.inl ( by rw [ Real.sqrt_mul' _ ( by positivity ), mul_inv ] );
            convert h_approx.add ( show Filter.Tendsto ( fun X : ℕ => z / sval X ) Filter.atTop ( nhds 0 ) from ?_ ) using 2 <;> ring_nf;
            exact tendsto_const_nhds.div_atTop ( sval_tendsto_atTop );
          filter_upwards [ h_approx.eventually ( gt_mem_nhds <| show 0 < 1 / 20 by norm_num ), sval_tendsto_atTop.eventually_gt_atTop 0 ] with X hX₁ hX₂ using by rw [ div_lt_iff₀ hX₂ ] at hX₁; linarith;
        filter_upwards [ h_approx, ‹∀ᶠ X : ℕ in Filter.atTop, |lowerStripU ( X : ℝ ) z - sval X| ≤ 10 * ( z + Real.log ( Ldef X ) ) › ] with X hX₁ hX₂ using ⟨ by linarith [ abs_le.mp hX₂ ], by linarith [ abs_le.mp hX₂ ] ⟩;
      have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |Ldef (X : ℝ) - Real.log 2 * (Ldef (X : ℝ) / lowerStripU (X : ℝ) z) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (Ldef (X : ℝ) / lowerStripU (X : ℝ) z) := by
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |sval (X : ℝ) ^ 2 / Real.log 2 - Real.log 2 * (sval (X : ℝ) ^ 2 / (Real.log 2 * lowerStripU (X : ℝ) z)) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (sval (X : ℝ) ^ 2 / (Real.log 2 * lowerStripU (X : ℝ) z)) := by
          filter_upwards [ ‹∀ᶠ X : ℕ in Filter.atTop, |lowerStripU ( X : ℝ ) z - sval ( X : ℝ )| ≤ 10 * ( z + Real.log ( Ldef ( X : ℝ ) ) ) ›, h_approx, sval_tendsto_atTop.eventually_gt_atTop 100 ] with X hX₁ hX₂ hX₃;
          rw [ abs_le ] at *;
          field_simp;
          constructor <;> nlinarith [ mul_div_cancel₀ ( 100 * ( z + Real.log ( Ldef X ) ) ) ( by linarith : lowerStripU X z ≠ 0 ), mul_div_cancel₀ ( sval X ^ 2 ) ( by nlinarith : lowerStripU X z ^ 2 ≠ 0 ), mul_pos ( by linarith : 0 < lowerStripU X z ) ( by linarith : 0 < lowerStripU X z ) ]
        filter_upwards [ h_approx, Filter.eventually_gt_atTop 0 ] with X hX₁ hX₂;
        convert hX₁ using 2 <;> norm_num [ sval_sq_div_log_two X hX₂ ] ; ring_nf;
        · rw [ show Ldef X = sval X ^ 2 / Real.log 2 by rw [ sval_sq_div_log_two X hX₂ ] ] ; ring;
        · rw [ ← div_div, sval_sq_div_log_two X hX₂ ];
      convert h_approx using 1;
    filter_upwards [ h_bound, lowerStripU_eventually_pos z, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂ hX₃;
    refine le_trans hX₁ ?_;
    gcongr;
    · exact mul_nonneg ( by norm_num ) ( add_nonneg ( by positivity ) ( Real.log_nonneg ( by exact le_trans ( by norm_num ) ( show 1 ≤ Ldef X from by exact Real.le_log_iff_exp_le ( by positivity ) |>.2 <| by exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ) ) ) );
    · unfold lowerStripD; norm_num; linarith [ Nat.lt_floor_add_one ( Ldef X / lowerStripU X z ) ] ;
  -- We analyze the expression $d^2 - q^2$ in terms of $q = L/u$ and $s = \sqrt{\log 2 \cdot L}$.
  have h_approx2 : ∀ᶠ X : ℕ in Filter.atTop, |(lowerStripD (X : ℝ) z : ℝ) ^ 2 - (Ldef (X : ℝ) / lowerStripU (X : ℝ) z) ^ 2| ≤ 4 * (lowerStripD (X : ℝ) z + 1 / 4) := by
    have h_approx2 : ∀ᶠ X : ℕ in Filter.atTop, lowerStripU (X : ℝ) z > 0 := by
      convert lowerStripU_eventually_pos z using 1;
    filter_upwards [ h_approx2, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂;
    rw [ abs_le ] ; constructor <;> norm_num [ lowerStripD ];
    · exact le_add_of_le_of_nonneg ( pow_le_pow_left₀ ( div_nonneg ( show 0 ≤ Ldef X from Real.log_nonneg ( by linarith [ show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ] ) ) hX₁.le ) ( Nat.lt_floor_add_one _ |> le_of_lt ) _ ) ( by positivity );
    · nlinarith only [ Nat.floor_le ( show 0 ≤ Ldef X / lowerStripU X z by exact div_nonneg ( show 0 ≤ Ldef X by exact Real.log_nonneg ( by linarith [ show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ] ) ) hX₁.le ), Nat.lt_floor_add_one ( Ldef X / lowerStripU X z ) ];
  refine' ⟨ 100 + 4, by norm_num, _ ⟩;
  filter_upwards [ h_approx, h_approx2, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂ hX₃;
  rw [ abs_le ] at *;
  constructor <;> nlinarith [ Real.log_le_sub_one_of_pos zero_lt_two, Real.log_pos one_lt_two, show ( 0 : ℝ ) ≤ Real.log ( Ldef X ) by exact Real.log_nonneg <| show 1 ≤ Ldef X from by exact Real.le_log_iff_exp_le ( by positivity ) |>.2 <| by exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ]

/-- The requested upper-edge bridge from the moving `(X,z)` package to the
existing model-path estimates. -/
theorem upperStrip_saddle_bridge (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      |Ldef X - Real.log 2 * (upperStripD X z : ℝ) ^ 2| ≤
        C * (z + Real.log (Ldef X)) *
          ((upperStripD X z : ℝ) + 1 / 4) := by
  -- We analyze the expression $L - \log 2 \cdot d^2$ in terms of $q = L/u$ and $s = \sqrt{\log 2 \cdot L}$.
  have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |Ldef (X : ℝ) - Real.log 2 * (Ldef (X : ℝ) / upperStripU (X : ℝ) z) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (upperStripD (X : ℝ) z + 1 / 4) := by
    -- We'll use that $u \sim s$ and $q \sim s / \log 2$ for large $X$.
    have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |upperStripU (X : ℝ) z - sval (X : ℝ)| ≤ 10 * (z + Real.log (Ldef (X : ℝ))) := by
      have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |(1 / 2) * Real.log (2 * sval (X : ℝ)) + z| ≤ 10 * (z + Real.log (Ldef (X : ℝ))) := by
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, Real.log (2 * sval (X : ℝ)) ≤ 2 * Real.log (Ldef (X : ℝ)) := by
          have h_approx : ∀ᶠ X : ℕ in Filter.atTop, 2 * sval (X : ℝ) ≤ (Ldef (X : ℝ)) ^ 2 := by
            have h_approx : ∀ᶠ X : ℕ in Filter.atTop, 2 * Real.sqrt (Real.log 2 * Ldef (X : ℝ)) ≤ (Ldef (X : ℝ)) ^ 2 := by
              have h_approx : ∀ᶠ X : ℕ in Filter.atTop, Ldef (X : ℝ) ≥ 4 := by
                have h_approx : Filter.Tendsto (fun X : ℕ => Ldef (X : ℝ)) Filter.atTop Filter.atTop := by
                  exact Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ ⌈x⌉₊ + 1, fun n hn => by linarith [ Nat.le_ceil x, show ( n : ℝ ) ≥ ⌈x⌉₊ + 1 by exact_mod_cast hn ] ⟩;
                exact h_approx.eventually_ge_atTop 4
              filter_upwards [ h_approx ] with X hX using by nlinarith [ sq_nonneg ( Ldef X - 2 ), Real.mul_self_sqrt ( show 0 ≤ Real.log 2 * Ldef X by exact mul_nonneg ( Real.log_nonneg one_le_two ) ( by linarith ) ), Real.log_le_sub_one_of_pos zero_lt_two, Real.log_pos one_lt_two ] ;
            exact h_approx;
          filter_upwards [ h_approx, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂;
          erw [ ← Real.log_pow ] ; gcongr;
          exact mul_pos zero_lt_two ( Real.sqrt_pos.mpr ( mul_pos ( Real.log_pos one_lt_two ) ( Real.log_pos ( by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast, show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ] ) ) ) );
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, Real.log (2 * sval (X : ℝ)) ≥ 0 := by
          have h_approx : Filter.Tendsto (fun X : ℕ => sval (X : ℝ)) Filter.atTop Filter.atTop := by
            exact sval_tendsto_atTop;
          exact h_approx.eventually_gt_atTop 1 |> fun h => h.mono fun X hX => Real.log_nonneg <| by linarith;
        filter_upwards [ ‹∀ᶠ X : ℕ in Filter.atTop, Real.log ( 2 * sval X ) ≤ 2 * Real.log ( Ldef X ) ›, ‹∀ᶠ X : ℕ in Filter.atTop, Real.log ( 2 * sval X ) ≥ 0› ] with X hX₁ hX₂ using abs_le.mpr ⟨ by linarith, by linarith ⟩;
      convert h_approx using 2 ; unfold upperStripU ; ring_nf;
      unfold u0; ring_nf;
    -- Using the approximation $|u - s| \leq 10(z + \log L)$, we can bound $|L - \log 2 \cdot q^2|$.
    have h_bound : ∀ᶠ X : ℕ in Filter.atTop, |Ldef (X : ℝ) - Real.log 2 * (Ldef (X : ℝ) / upperStripU (X : ℝ) z) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (Ldef (X : ℝ) / upperStripU (X : ℝ) z) := by
      have h_approx : ∀ᶠ X : ℕ in Filter.atTop, upperStripU (X : ℝ) z ≥ sval (X : ℝ) / 2 ∧ upperStripU (X : ℝ) z ≤ 2 * sval (X : ℝ) := by
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, 10 * (z + Real.log (Ldef (X : ℝ))) ≤ sval (X : ℝ) / 2 := by
          have h_approx : Filter.Tendsto (fun X : ℕ => (z + Real.log (Ldef (X : ℝ))) / sval (X : ℝ)) Filter.atTop (nhds 0) := by
            have h_approx : Filter.Tendsto (fun X : ℕ => Real.log (Ldef (X : ℝ)) / sval (X : ℝ)) Filter.atTop (nhds 0) := by
              have h_approx : Filter.Tendsto (fun X : ℕ => Real.log (Ldef (X : ℝ)) / Real.sqrt (Ldef (X : ℝ))) Filter.atTop (nhds 0) := by
                have h_approx : Filter.Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
                  -- Let $y = \sqrt{x}$, so we can rewrite the limit as $\lim_{y \to \infty} \frac{\log(y^2)}{y}$.
                  suffices h_log_sqrt_y : Filter.Tendsto (fun y : ℝ => Real.log (y^2) / y) Filter.atTop (nhds 0) by
                    have := h_log_sqrt_y.comp ( show Filter.Tendsto ( fun x : ℝ => Real.sqrt x ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr fun x => ⟨ x ^ 2, fun y hy => Real.le_sqrt_of_sq_le <| by nlinarith ⟩ );
                    exact this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.sq_sqrt hx.le ] );
                  -- Let $z = \frac{1}{y}$, so we can rewrite the limit as $\lim_{z \to 0^+} 2z \log(1/z)$.
                  suffices h_log_recip : Filter.Tendsto (fun z : ℝ => 2 * z * Real.log (1 / z)) (Filter.map (fun y => 1 / y) Filter.atTop) (nhds 0) by
                    exact h_log_recip.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm] );
                  norm_num +zetaDelta at *;
                  exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := Real.continuous_mul_log.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
                exact h_approx.comp <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ ⌈Real.exp x⌉₊ + 1, fun n hn => by linarith [ Nat.le_ceil ( Real.exp x ), Real.log_exp x, Real.log_le_log ( by positivity ) ( show ( 2 * n : ℝ ) ≥ Real.exp x by linarith [ Nat.le_ceil ( Real.exp x ), show ( n : ℝ ) ≥ ⌈Real.exp x⌉₊ + 1 by exact_mod_cast hn ] ), show Ldef ( n : ℝ ) ≥ Real.log ( 2 * n ) by exact le_rfl ] ⟩;
              convert h_approx.div_const ( Real.sqrt ( Real.log 2 ) ) using 2 <;> norm_num [ sval ] ; ring_nf;
              unfold cval; norm_num [ mul_assoc, mul_comm, mul_left_comm ] ;
              exact Or.inl ( by rw [ Real.sqrt_mul' _ ( by positivity ), mul_inv ] );
            convert h_approx.add ( show Filter.Tendsto ( fun X : ℕ => z / sval X ) Filter.atTop ( nhds 0 ) from ?_ ) using 2 <;> ring_nf;
            exact tendsto_const_nhds.div_atTop ( sval_tendsto_atTop );
          filter_upwards [ h_approx.eventually ( gt_mem_nhds <| show 0 < 1 / 20 by norm_num ), sval_tendsto_atTop.eventually_gt_atTop 0 ] with X hX₁ hX₂ using by rw [ div_lt_iff₀ hX₂ ] at hX₁; linarith;
        filter_upwards [ h_approx, ‹∀ᶠ X : ℕ in Filter.atTop, |upperStripU ( X : ℝ ) z - sval X| ≤ 10 * ( z + Real.log ( Ldef X ) ) › ] with X hX₁ hX₂ using ⟨ by linarith [ abs_le.mp hX₂ ], by linarith [ abs_le.mp hX₂ ] ⟩;
      have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |Ldef (X : ℝ) - Real.log 2 * (Ldef (X : ℝ) / upperStripU (X : ℝ) z) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (Ldef (X : ℝ) / upperStripU (X : ℝ) z) := by
        have h_approx : ∀ᶠ X : ℕ in Filter.atTop, |sval (X : ℝ) ^ 2 / Real.log 2 - Real.log 2 * (sval (X : ℝ) ^ 2 / (Real.log 2 * upperStripU (X : ℝ) z)) ^ 2| ≤ 100 * (z + Real.log (Ldef (X : ℝ))) * (sval (X : ℝ) ^ 2 / (Real.log 2 * upperStripU (X : ℝ) z)) := by
          filter_upwards [ ‹∀ᶠ X : ℕ in Filter.atTop, |upperStripU ( X : ℝ ) z - sval ( X : ℝ )| ≤ 10 * ( z + Real.log ( Ldef ( X : ℝ ) ) ) ›, ‹∀ᶠ X : ℕ in Filter.atTop, upperStripU ( X : ℝ ) z ≥ sval ( X : ℝ ) / 2 ∧ upperStripU ( X : ℝ ) z ≤ 2 * sval ( X : ℝ ) ›, sval_tendsto_atTop.eventually_gt_atTop 100 ] with X hX₁ hX₂ hX₃;
          rw [ abs_le ] at *;
          field_simp;
          constructor <;> nlinarith [ mul_div_cancel₀ ( 100 * ( z + Real.log ( Ldef X ) ) ) ( by linarith : upperStripU X z ≠ 0 ), mul_div_cancel₀ ( sval X ^ 2 ) ( by nlinarith : upperStripU X z ^ 2 ≠ 0 ), mul_pos ( by linarith : 0 < upperStripU X z ) ( by linarith : 0 < upperStripU X z ) ]
        filter_upwards [ h_approx, Filter.eventually_gt_atTop 0 ] with X hX₁ hX₂;
        convert hX₁ using 2 <;> norm_num [ sval_sq_div_log_two X hX₂ ] ; ring_nf;
        · rw [ show Ldef X = sval X ^ 2 / Real.log 2 by rw [ sval_sq_div_log_two X hX₂ ] ] ; ring;
        · rw [ ← div_div, sval_sq_div_log_two X hX₂ ];
      convert h_approx using 1;
    filter_upwards [ h_bound, upperStripU_eventually_pos z, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂ hX₃;
    refine le_trans hX₁ ?_;
    gcongr;
    · exact mul_nonneg ( by norm_num ) ( add_nonneg ( by positivity ) ( Real.log_nonneg ( by exact le_trans ( by norm_num ) ( show 1 ≤ Ldef X from by exact Real.le_log_iff_exp_le ( by positivity ) |>.2 <| by exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ) ) ) );
    · unfold upperStripD; norm_num; linarith [ Nat.lt_floor_add_one ( Ldef X / upperStripU X z ) ] ;
  -- We analyze the expression $d^2 - q^2$ in terms of $q = L/u$ and $s = \sqrt{\log 2 \cdot L}$.
  have h_approx2 : ∀ᶠ X : ℕ in Filter.atTop, |(upperStripD (X : ℝ) z : ℝ) ^ 2 - (Ldef (X : ℝ) / upperStripU (X : ℝ) z) ^ 2| ≤ 4 * (upperStripD (X : ℝ) z + 1 / 4) := by
    have h_approx2 : ∀ᶠ X : ℕ in Filter.atTop, upperStripU (X : ℝ) z > 0 := by
      convert upperStripU_eventually_pos z using 1;
    filter_upwards [ h_approx2, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂;
    rw [ abs_le ] ; constructor <;> norm_num [ upperStripD ];
    · exact le_add_of_le_of_nonneg ( pow_le_pow_left₀ ( div_nonneg ( show 0 ≤ Ldef X from Real.log_nonneg ( by linarith [ show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ] ) ) hX₁.le ) ( Nat.lt_floor_add_one _ |> le_of_lt ) _ ) ( by positivity );
    · nlinarith only [ Nat.floor_le ( show 0 ≤ Ldef X / upperStripU X z by exact div_nonneg ( show 0 ≤ Ldef X by exact Real.log_nonneg ( by linarith [ show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ] ) ) hX₁.le ), Nat.lt_floor_add_one ( Ldef X / upperStripU X z ) ];
  refine' ⟨ 100 + 4, by norm_num, _ ⟩;
  filter_upwards [ h_approx, h_approx2, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂ hX₃;
  rw [ abs_le ] at *;
  constructor <;> nlinarith [ Real.log_le_sub_one_of_pos zero_lt_two, Real.log_pos one_lt_two, show ( 0 : ℝ ) ≤ Real.log ( Ldef X ) by exact Real.log_nonneg <| show 1 ≤ Ldef X from by exact Real.le_log_iff_exp_le ( by positivity ) |>.2 <| by exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ]

/-
Eventually every lower-edge strip prime has no relevant digit above level `d`.
-/
theorem lowerStripPrimes_pow_bound (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes X z,
      4 * X ≤ p ^ (lowerStripD X z + 1) := by
  -- By definition of $lowerStripU$, we know that $lowerStripU X z$ tends to infinity as $X$ tends to infinity.
  have h_lowerStripU_inf : Filter.Tendsto (fun X : ℕ => lowerStripU (X : ℝ) z) Filter.atTop Filter.atTop := by
    have h_lowerStripU_tendsto_atTop : Filter.Tendsto (fun X : ℕ => u0 X) Filter.atTop Filter.atTop := by
      have h_tendsto : Filter.Tendsto (fun s : ℝ => s + (1 / 2) * Real.log (2 * s)) Filter.atTop Filter.atTop := by
        exact Filter.Tendsto.atTop_add_atTop ( Filter.tendsto_id ) ( Filter.Tendsto.const_mul_atTop ( by norm_num ) ( Real.tendsto_log_atTop.comp ( Filter.tendsto_id.const_mul_atTop zero_lt_two ) ) );
      exact h_tendsto.comp ( sval_tendsto_atTop );
    exact Filter.tendsto_atTop_add_const_right _ _ h_lowerStripU_tendsto_atTop;
  -- For sufficiently large X, the denominator (lowerStripD X z + 1/2) grows like sqrt(Ldef X), making the fraction tend to zero.
  have h_denom_growth : Filter.Tendsto (fun X : ℕ => (lowerStripD (X : ℝ) z + 1 / 2 : ℝ) / Ldef (X : ℝ)) Filter.atTop (nhds 0) := by
    have h_denom_growth : Filter.Tendsto (fun X : ℕ => (Ldef (X : ℝ) / lowerStripU (X : ℝ) z + 1 + 1 / 2) / Ldef (X : ℝ)) Filter.atTop (nhds 0) := by
      -- We'll use the fact that $Ldef X$ grows faster than $lowerStripU X z$.
      have h_Ldef_growth : Filter.Tendsto (fun X : ℕ => Ldef (X : ℝ)) Filter.atTop Filter.atTop := by
        exact Real.tendsto_log_atTop.comp <| Filter.Tendsto.const_mul_atTop zero_lt_two <| tendsto_natCast_atTop_atTop;
      ring_nf;
      exact le_trans ( Filter.Tendsto.add ( Filter.Tendsto.congr' ( by filter_upwards [ h_Ldef_growth.eventually_ne_atTop 0 ] with X hX using by rw [ mul_right_comm, mul_inv_cancel₀ hX, one_mul ] ) (by
        have hh := h_lowerStripU_inf.inv_tendsto_atTop
        change Filter.Tendsto (fun X : ℕ => (lowerStripU X z)⁻¹) Filter.atTop (nhds 0) at hh
        exact hh) ) ( Filter.Tendsto.mul ( h_Ldef_growth.inv_tendsto_atTop ) tendsto_const_nhds ) ) ( by norm_num );
    refine' squeeze_zero_norm' _ h_denom_growth;
    filter_upwards [ h_lowerStripU_inf.eventually_gt_atTop 0, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂ ; rw [ Real.norm_of_nonneg <| div_nonneg ( by positivity ) <| by exact Real.log_nonneg <| by linarith [ show ( X :ℝ ) ≥ 2 by norm_cast ] ] ; gcongr;
    · exact Real.log_nonneg ( by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] );
    · unfold lowerStripD; norm_num; linarith [ Nat.floor_le ( show 0 ≤ Ldef X / lowerStripU X z by exact div_nonneg ( Real.log_nonneg ( by linarith [ show ( X :ℝ ) ≥ 2 by norm_cast ] ) ) hX₁.le ) ] ;
  have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes (X : ℝ) z, Ldef (X : ℝ) / (lowerStripD (X : ℝ) z + 1 / 2 : ℝ) < Real.log p := by
    have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes (X : ℝ) z, lowerStripPm (X : ℝ) z < p := by
      filter_upwards [ h_lowerStripU_inf.eventually_gt_atTop 0 ] with X hX using fun p hp => lowerStripPrimes_ledger hp |>.2.1;
    filter_upwards [ h_log_bound, h_lowerStripU_inf.eventually_gt_atTop 0 ] with X hX₁ hX₂ p hp using by rw [ ← Real.log_exp ( Ldef X / ( lowerStripD X z + 1 / 2 ) ) ] ; exact Real.log_lt_log ( by positivity ) ( by simpa [ lowerStripPm ] using hX₁ p hp ) ;
  have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, Real.log 2 ≤ (1 - 1 / 2) * Ldef (X : ℝ) / (lowerStripD (X : ℝ) z + 1 / 2 : ℝ) := by
    have h_log_bound : Filter.Tendsto (fun X : ℕ => (1 - 1 / 2) * Ldef (X : ℝ) / (lowerStripD (X : ℝ) z + 1 / 2 : ℝ)) Filter.atTop Filter.atTop := by
      have h_log_bound : Filter.Tendsto (fun X : ℕ => (Ldef (X : ℝ) / (lowerStripD (X : ℝ) z + 1 / 2 : ℝ))) Filter.atTop Filter.atTop := by
        have h_log_bound : Filter.Tendsto (fun X : ℕ => (lowerStripD (X : ℝ) z + 1 / 2 : ℝ) / Ldef (X : ℝ)) Filter.atTop (nhds 0) := h_denom_growth
        have h_log_bound : Filter.Tendsto (fun X : ℕ => ((lowerStripD (X : ℝ) z + 1 / 2 : ℝ) / Ldef (X : ℝ))⁻¹) Filter.atTop Filter.atTop := by
          refine' Filter.Tendsto.inv_tendsto_nhdsGT_zero _;
          rw [ tendsto_nhdsWithin_iff ];
          exact ⟨ h_log_bound, Filter.eventually_atTop.mpr ⟨ 2, fun n hn => div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2)) ( Real.log_pos <| by linarith [ show ( n : ℝ ) ≥ 2 by norm_cast ] ) ⟩ ⟩;
        aesop;
      simpa only [ mul_div_assoc ] using h_log_bound.const_mul_atTop ( by norm_num );
    exact h_log_bound.eventually_ge_atTop _;
  have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes (X : ℝ) z, Ldef (X : ℝ) + Real.log 2 ≤ (lowerStripD (X : ℝ) z + 1) * Real.log p := by
    filter_upwards [ h_log_bound, ‹∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes ( X : ℝ ) z, Ldef ( X : ℝ ) / ( lowerStripD ( X : ℝ ) z + 1 / 2 : ℝ ) < Real.log p› ] with X hX₁ hX₂ p hp;
    have := hX₂ p hp;
    rw [ div_lt_iff₀ ] at this <;> nlinarith [ show ( 0 : ℝ ) ≤ lowerStripD X z by positivity, Real.log_pos one_lt_two, mul_div_cancel₀ ( ( 1 - 1 / 2 ) * Ldef X ) ( show ( lowerStripD X z + 1 / 2 : ℝ ) ≠ 0 by positivity ) ];
  filter_upwards [ h_log_bound, Filter.eventually_gt_atTop 0 ] with X hX hX' p hp;
  have h_exp_bound : Real.exp (Ldef (X : ℝ) + Real.log 2) ≤ p ^ (lowerStripD (X : ℝ) z + 1) := by
    rw [ ← Real.log_le_log_iff ( by positivity ) ( by exact pow_pos ( Nat.cast_pos.mpr <| Nat.Prime.pos <| by exact lowerStripPrimes_ledger hp |>.1 ) _ ), Real.log_pow ] ; aesop;
  rw [ Real.exp_add, Real.exp_log ] at h_exp_bound <;> norm_cast at *;
  rw [ show Ldef ( X : ℝ ) = Real.log ( 2 * X ) by rfl, Real.exp_log ( by positivity ) ] at h_exp_bound ; norm_cast at * ; linarith

/-- Eventually every upper-edge strip prime has no relevant digit above level `d`. -/
theorem upperStripPrimes_pow_bound (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ upperStripPrimes X z,
      4 * X ≤ p ^ (upperStripD X z + 1) := by
  -- By definition of $upperStripU$, we know that $upperStripU X z$ tends to infinity as $X$ tends to infinity.
  have h_upperStripU_inf : Filter.Tendsto (fun X : ℕ => upperStripU (X : ℝ) z) Filter.atTop Filter.atTop := by
    have h_upperStripU_tendsto_atTop : Filter.Tendsto (fun X : ℕ => u0 X) Filter.atTop Filter.atTop := by
      have h_tendsto : Filter.Tendsto (fun s : ℝ => s + (1 / 2) * Real.log (2 * s)) Filter.atTop Filter.atTop := by
        exact Filter.Tendsto.atTop_add_atTop ( Filter.tendsto_id ) ( Filter.Tendsto.const_mul_atTop ( by norm_num ) ( Real.tendsto_log_atTop.comp ( Filter.tendsto_id.const_mul_atTop zero_lt_two ) ) );
      exact h_tendsto.comp ( sval_tendsto_atTop );
    exact Filter.tendsto_atTop_add_const_right _ _ h_upperStripU_tendsto_atTop;
  -- For sufficiently large X, the denominator (upperStripD X z + 1/2) grows like sqrt(Ldef X), making the fraction tend to zero.
  have h_denom_growth : Filter.Tendsto (fun X : ℕ => (upperStripD (X : ℝ) z + 1 / 2 : ℝ) / Ldef (X : ℝ)) Filter.atTop (nhds 0) := by
    have h_denom_growth : Filter.Tendsto (fun X : ℕ => (Ldef (X : ℝ) / upperStripU (X : ℝ) z + 1 + 1 / 2) / Ldef (X : ℝ)) Filter.atTop (nhds 0) := by
      -- We'll use the fact that $Ldef X$ grows faster than $upperStripU X z$.
      have h_Ldef_growth : Filter.Tendsto (fun X : ℕ => Ldef (X : ℝ)) Filter.atTop Filter.atTop := by
        exact Real.tendsto_log_atTop.comp <| Filter.Tendsto.const_mul_atTop zero_lt_two <| tendsto_natCast_atTop_atTop;
      ring_nf;
      exact le_trans ( Filter.Tendsto.add ( Filter.Tendsto.congr' ( by filter_upwards [ h_Ldef_growth.eventually_ne_atTop 0 ] with X hX using by rw [ mul_right_comm, mul_inv_cancel₀ hX, one_mul ] ) (by
        have hh := h_upperStripU_inf.inv_tendsto_atTop
        change Filter.Tendsto (fun X : ℕ => (upperStripU X z)⁻¹) Filter.atTop (nhds 0) at hh
        exact hh) ) ( Filter.Tendsto.mul ( h_Ldef_growth.inv_tendsto_atTop ) tendsto_const_nhds ) ) ( by norm_num );
    refine' squeeze_zero_norm' _ h_denom_growth;
    filter_upwards [ h_upperStripU_inf.eventually_gt_atTop 0, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂ ; rw [ Real.norm_of_nonneg <| div_nonneg ( by positivity ) <| by exact Real.log_nonneg <| by linarith [ show ( X :ℝ ) ≥ 2 by norm_cast ] ] ; gcongr;
    · exact Real.log_nonneg ( by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] );
    · unfold upperStripD; norm_num; linarith [ Nat.floor_le ( show 0 ≤ Ldef X / upperStripU X z by exact div_nonneg ( Real.log_nonneg ( by linarith [ show ( X :ℝ ) ≥ 2 by norm_cast ] ) ) hX₁.le ) ] ;
  have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ upperStripPrimes (X : ℝ) z, Ldef (X : ℝ) / (upperStripD (X : ℝ) z + 1 / 2 : ℝ) < Real.log p := by
    have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ upperStripPrimes (X : ℝ) z, upperStripPm (X : ℝ) z < p := by
      filter_upwards [ h_upperStripU_inf.eventually_gt_atTop 0 ] with X hX using fun p hp => upperStripPrimes_ledger hp |>.2.1;
    filter_upwards [ h_log_bound, h_upperStripU_inf.eventually_gt_atTop 0 ] with X hX₁ hX₂ p hp using by rw [ ← Real.log_exp ( Ldef X / ( upperStripD X z + 1 / 2 ) ) ] ; exact Real.log_lt_log ( by positivity ) ( by simpa [ upperStripPm ] using hX₁ p hp ) ;
  have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, Real.log 2 ≤ (1 - 1 / 2) * Ldef (X : ℝ) / (upperStripD (X : ℝ) z + 1 / 2 : ℝ) := by
    have h_log_bound : Filter.Tendsto (fun X : ℕ => (1 - 1 / 2) * Ldef (X : ℝ) / (upperStripD (X : ℝ) z + 1 / 2 : ℝ)) Filter.atTop Filter.atTop := by
      have h_log_bound : Filter.Tendsto (fun X : ℕ => (Ldef (X : ℝ) / (upperStripD (X : ℝ) z + 1 / 2 : ℝ))) Filter.atTop Filter.atTop := by
        have h_log_bound : Filter.Tendsto (fun X : ℕ => (upperStripD (X : ℝ) z + 1 / 2 : ℝ) / Ldef (X : ℝ)) Filter.atTop (nhds 0) := h_denom_growth
        have h_log_bound : Filter.Tendsto (fun X : ℕ => ((upperStripD (X : ℝ) z + 1 / 2 : ℝ) / Ldef (X : ℝ))⁻¹) Filter.atTop Filter.atTop := by
          refine' Filter.Tendsto.inv_tendsto_nhdsGT_zero _;
          rw [ tendsto_nhdsWithin_iff ];
          exact ⟨ h_log_bound, Filter.eventually_atTop.mpr ⟨ 2, fun n hn => div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2)) ( Real.log_pos <| by linarith [ show ( n : ℝ ) ≥ 2 by norm_cast ] ) ⟩ ⟩;
        aesop;
      simpa only [ mul_div_assoc ] using h_log_bound.const_mul_atTop ( by norm_num );
    exact h_log_bound.eventually_ge_atTop _;
  have h_log_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ upperStripPrimes (X : ℝ) z, Ldef (X : ℝ) + Real.log 2 ≤ (upperStripD (X : ℝ) z + 1) * Real.log p := by
    filter_upwards [ h_log_bound, ‹∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ upperStripPrimes ( X : ℝ ) z, Ldef ( X : ℝ ) / ( upperStripD ( X : ℝ ) z + 1 / 2 : ℝ ) < Real.log p› ] with X hX₁ hX₂ p hp;
    have := hX₂ p hp;
    rw [ div_lt_iff₀ ] at this <;> nlinarith [ show ( 0 : ℝ ) ≤ upperStripD X z by positivity, Real.log_pos one_lt_two, mul_div_cancel₀ ( ( 1 - 1 / 2 ) * Ldef X ) ( show ( upperStripD X z + 1 / 2 : ℝ ) ≠ 0 by positivity ) ];
  filter_upwards [ h_log_bound, Filter.eventually_gt_atTop 0 ] with X hX hX' p hp;
  have h_exp_bound : Real.exp (Ldef (X : ℝ) + Real.log 2) ≤ p ^ (upperStripD (X : ℝ) z + 1) := by
    rw [ ← Real.log_le_log_iff ( by positivity ) ( by exact pow_pos ( Nat.cast_pos.mpr <| Nat.Prime.pos <| by exact upperStripPrimes_ledger hp |>.1 ) _ ), Real.log_pow ] ; aesop;
  rw [ Real.exp_add, Real.exp_log ] at h_exp_bound <;> norm_cast at *;
  rw [ show Ldef ( X : ℝ ) = Real.log ( 2 * X ) by rfl, Real.exp_log ( by positivity ) ] at h_exp_bound ; norm_cast at * ; norm_num at * ; linarith

/-
The lower-edge period-to-block ratio has the required fixed margin.
-/
theorem lowerStripPrimes_period_ratio (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes X z,
      ((p ^ lowerStripD X z : ℕ) : ℝ) / X ≤ 1 / 8 := by
  -- For $p \leq Pp = \exp(L/(d+1/4))$, we have $p^d / X \leq \exp(dL/(d+1/4) - \log X)$.
  have h_exp_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes X z, (p ^ lowerStripD X z : ℝ) / X ≤ Real.exp ((lowerStripD X z : ℝ) * (Ldef X) / (lowerStripD X z + 1 / 4) - Real.log X) := by
    have h_exp_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ lowerStripPrimes X z, (p : ℝ) ≤ Real.exp ((Ldef X) / (lowerStripD X z + 1 / 4)) := by
      filter_upwards [ lowerStripU_eventually_pos z ] with X hX using fun p hp => lowerStripPrimes_ledger hp |>.2.2.trans ( le_of_eq <| by unfold lowerStripPp; norm_num );
    filter_upwards [ h_exp_bound, Filter.eventually_gt_atTop 0 ] with X hX hX' ; intro p hp ; convert div_le_div_of_nonneg_right ( pow_le_pow_left₀ ( Nat.cast_nonneg _ ) ( hX p hp ) _ ) ( Nat.cast_nonneg _ ) using 1 ; ring_nf;
    rw [ ← Real.exp_nat_mul ] ; rw [ Real.exp_sub, Real.exp_log ( by positivity ) ] ; ring_nf;
  -- We need to show that the exponent tends to $-\infty$.
  have h_exp_neg_inf : Filter.Tendsto (fun X : ℕ => (lowerStripD X z : ℝ) * (Ldef X) / (lowerStripD X z + 1 / 4) - Real.log X) Filter.atTop Filter.atBot := by
    -- We'll use that $lowerStripD X z \approx Ldef X / lowerStripU X z$ and $lowerStripU X z \to \infty$ as $X \to \infty$.
    have h_lowerStripD_approx : Filter.Tendsto (fun X : ℕ => (lowerStripD X z : ℝ) / Ldef X) Filter.atTop (nhds 0) := by
      have h_lowerStripD_approx : Filter.Tendsto (fun X : ℕ => (Ldef X / lowerStripU X z + 1 : ℝ) / Ldef X) Filter.atTop (nhds 0) := by
        have h_lowerStripU_inf : Filter.Tendsto (fun X : ℕ => lowerStripU X z) Filter.atTop Filter.atTop := by
          have h_lowerStripU_inf : Filter.Tendsto (fun X : ℕ => u0 X) Filter.atTop Filter.atTop := by
            have h_u0_inf : Filter.Tendsto (fun X : ℕ => sval X) Filter.atTop Filter.atTop := by
              exact sval_tendsto_atTop;
            exact Filter.Tendsto.atTop_add_atTop h_u0_inf ( Filter.Tendsto.const_mul_atTop ( by norm_num ) ( Real.tendsto_log_atTop.comp <| Filter.Tendsto.const_mul_atTop zero_lt_two h_u0_inf ) );
          exact Filter.tendsto_atTop_add_const_right _ _ h_lowerStripU_inf;
        have h_lowerStripD_div_Ldef : Filter.Tendsto (fun X : ℕ => (Ldef X / lowerStripU X z) / Ldef X) Filter.atTop (nhds 0) := by
          have h_lowerStripD_div_Ldef : Filter.Tendsto (fun X : ℕ => 1 / lowerStripU X z) Filter.atTop (nhds 0) := by
            exact tendsto_const_nhds.div_atTop h_lowerStripU_inf;
          refine h_lowerStripD_div_Ldef.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with X hX using by rw [ div_right_comm, div_self <| ne_of_gt <| show 0 < Ldef X from Real.log_pos <| by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ] );
        convert h_lowerStripD_div_Ldef.add ( show Filter.Tendsto ( fun X : ℕ => ( 1 : ℝ ) / Ldef X ) Filter.atTop ( nhds 0 ) from tendsto_const_nhds.div_atTop <| Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_atTop.mpr <| fun x => ⟨ ⌈x⌉₊ + 1, fun n hn => by linarith [ Nat.le_ceil x, show ( n : ℝ ) ≥ ⌈x⌉₊ + 1 by exact_mod_cast hn ] ⟩ ) using 2 <;> ring;
      refine' squeeze_zero_norm' _ h_lowerStripD_approx;
      filter_upwards [ Filter.eventually_gt_atTop 0, lowerStripU_eventually_pos z ] with X hX₁ hX₂ ; norm_num [ lowerStripD ];
      rw [ abs_of_nonneg ( by positivity ), abs_of_nonneg ( by exact Real.log_nonneg ( by linarith [ show ( 2 * X : ℝ ) ≥ 1 by norm_cast; linarith ] ) ) ] ; gcongr;
      · exact Real.log_nonneg ( by linarith [ show ( 2 * X : ℝ ) ≥ 1 by norm_cast; linarith ] );
      · exact Nat.floor_le ( div_nonneg ( Real.log_nonneg ( by linarith [ show ( 2 * X : ℝ ) ≥ 1 by norm_cast; linarith ] ) ) hX₂.le );
    have h_exp_neg_inf : Filter.Tendsto (fun X : ℕ => (lowerStripD X z : ℝ) * (Ldef X) / (lowerStripD X z + 1 / 4) - Ldef X) Filter.atTop Filter.atBot := by
      have h_exp_neg_inf : Filter.Tendsto (fun X : ℕ => -1 / 4 / ((lowerStripD X z : ℝ) / Ldef X + 1 / (4 * Ldef X))) Filter.atTop Filter.atBot := by
        have h_exp_neg_inf : Filter.Tendsto (fun X : ℕ => (lowerStripD X z : ℝ) / Ldef X + 1 / (4 * Ldef X)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [ tendsto_nhdsWithin_iff ];
          exact ⟨ by simpa using h_lowerStripD_approx.add ( tendsto_inv_atTop_zero.comp ( show Filter.Tendsto ( fun X : ℕ => 4 * Ldef X ) Filter.atTop ( Filter.atTop ) from Filter.Tendsto.const_mul_atTop ( by norm_num ) <| Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_atTop.mpr <| fun x => ⟨ ⌈Real.exp x⌉₊ + 1, fun n hn => by linarith [ Nat.le_ceil ( Real.exp x ), Real.add_one_le_exp x, show ( n : ℝ ) ≥ ⌈Real.exp x⌉₊ + 1 by exact_mod_cast hn ] ⟩ ) ), Filter.eventually_atTop.mpr ⟨ 2, fun n hn => add_pos_of_nonneg_of_pos ( div_nonneg ( Nat.cast_nonneg _ ) <| Real.log_nonneg <| by linarith [ show ( n : ℝ ) ≥ 2 by norm_cast ] ) <| one_div_pos.mpr <| mul_pos zero_lt_four <| Real.log_pos <| by linarith [ show ( n : ℝ ) ≥ 2 by norm_cast ] ⟩ ⟩;
        have hh := h_exp_neg_inf.inv_tendsto_nhdsGT_zero
        have hm := hh.const_mul_atTop_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)
        change Filter.Tendsto (fun X : ℕ => (-1 / 4 : ℝ) *
          ((lowerStripD X z : ℝ) / Ldef X + 1 / (4 * Ldef X))⁻¹) Filter.atTop Filter.atBot at hm
        simpa only [div_eq_mul_inv] using hm
      grind;
    have h_log_X : Filter.Tendsto (fun X : ℕ => Ldef X - Real.log X) Filter.atTop (nhds (Real.log 2)) := by
      unfold Ldef;
      exact tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with X hX using by rw [ Real.log_mul ( by positivity ) ( by positivity ), add_sub_cancel_right ] );
    convert h_exp_neg_inf.atBot_add h_log_X using 2 ; ring;
  -- Since the exponent tends to $-\infty$, the exponential of the exponent tends to $0$.
  have h_exp_zero : Filter.Tendsto (fun X : ℕ => Real.exp ((lowerStripD X z : ℝ) * (Ldef X) / (lowerStripD X z + 1 / 4) - Real.log X)) Filter.atTop (nhds 0) := by
    aesop;
  filter_upwards [ h_exp_bound, h_exp_zero.eventually ( gt_mem_nhds <| show 0 < 1 / 8 by norm_num ) ] with X hX₁ hX₂ using fun p hp => le_trans ( mod_cast hX₁ p hp ) hX₂.le

/-
The concrete lower Fourier cutoff is eventually smaller than half the lower
prime endpoint.
-/
theorem lowerStrip_cutoff_lt_Pm (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 * lowerStripK X z < lowerStripPm X z := by
  -- Since $lowerStripPp X z$ tends to infinity as $X$ tends to infinity, we have $lowerStripPp X z ^ (1 / 10 : ℝ)$ also tends to infinity.
  have h_lowerStripPp_inf : Filter.Tendsto (fun X : ℕ => lowerStripPp X z ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop := by
    refine' tendsto_rpow_atTop ( by norm_num ) |> Filter.Tendsto.comp <| Real.tendsto_exp_atTop.comp _;
    -- Since $lowerStripD X z$ is eventually positive and grows slower than $Ldef X$, we have $Ldef X / (lowerStripD X z + 1/4)$ tends to infinity.
    have h_lowerStripD_growth : Filter.Tendsto (fun X : ℕ => (lowerStripD X z : ℝ) / Ldef X) Filter.atTop (nhds 0) := by
      -- By definition of `lowerStripD`, we know that `lowerStripD X z` is approximately `Ldef X / lowerStripU X z`.
      have h_lowerStripD_approx : Filter.Tendsto (fun X : ℕ => (Ldef X / lowerStripU X z : ℝ) / Ldef X) Filter.atTop (nhds 0) := by
        have h_lowerStripU_growth : Filter.Tendsto (fun X : ℕ => lowerStripU X z) Filter.atTop Filter.atTop := by
          -- Since $sval X$ tends to infinity, $u0 X$ also tends to infinity.
          have h_u0_inf : Filter.Tendsto (fun X : ℕ => sval (X : ℝ)) Filter.atTop Filter.atTop := by
            exact sval_tendsto_atTop;
          have h_u0_inf : Filter.Tendsto (fun X : ℕ => u0 (X : ℝ)) Filter.atTop Filter.atTop := by
            exact Filter.Tendsto.atTop_add_atTop h_u0_inf ( Filter.Tendsto.const_mul_atTop ( by norm_num ) ( Real.tendsto_log_atTop.comp <| Filter.Tendsto.const_mul_atTop zero_lt_two h_u0_inf ) );
          exact Filter.tendsto_atTop_add_const_right _ _ h_u0_inf;
        have h_lowerStripU_growth : Filter.Tendsto (fun X : ℕ => 1 / lowerStripU X z) Filter.atTop (nhds 0) := by
          exact tendsto_const_nhds.div_atTop h_lowerStripU_growth;
        refine h_lowerStripU_growth.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with X hX using by rw [ div_right_comm, div_self <| ne_of_gt <| show 0 < Ldef X from Real.log_pos <| by linarith [ show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ] ] );
      have h_lowerStripD_approx : ∀ᶠ X : ℕ in Filter.atTop, (lowerStripD X z : ℝ) ≤ (Ldef X / lowerStripU X z : ℝ) + 1 := by
        simp +zetaDelta at *;
        obtain ⟨ X₀, hX₀ ⟩ := Filter.eventually_atTop.mp ( lowerStripU_eventually_pos z );
        use X₀ + 1;
        intro b hb; unfold lowerStripD; norm_num;
        exact Nat.floor_le ( div_nonneg ( show 0 ≤ Ldef b by exact Real.log_nonneg ( by linarith [ show ( 2 * b : ℝ ) ≥ 1 by norm_cast; linarith ] ) ) ( le_of_lt ( hX₀ b ( by linarith ) ) ) );
      have h_lowerStripD_approx : Filter.Tendsto (fun X : ℕ => ((Ldef X / lowerStripU X z : ℝ) + 1) / Ldef X) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun X : ℕ => (1 : ℝ) / Ldef X) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Ldef_tendsto_atTop
        have h0 := ‹Filter.Tendsto (fun X : ℕ => Ldef X / lowerStripU X z / Ldef X)
          Filter.atTop (nhds 0)›
        simpa only [add_div, add_zero] using h0.add h1
      refine' squeeze_zero_norm' _ h_lowerStripD_approx;
      filter_upwards [ ‹∀ᶠ X : ℕ in Filter.atTop, ( lowerStripD X z : ℝ ) ≤ Ldef X / lowerStripU X z + 1›, Filter.eventually_gt_atTop 0 ] with X hX₁ hX₂ using by rw [ Real.norm_of_nonneg ( div_nonneg ( Nat.cast_nonneg _ ) ( show 0 ≤ Ldef X from Real.log_nonneg <| by linarith [ show ( 2 * X : ℝ ) ≥ 1 by norm_cast; linarith ] ) ) ] ; exact div_le_div_of_nonneg_right hX₁ <| Real.log_nonneg <| by linarith [ show ( 2 * X : ℝ ) ≥ 1 by norm_cast; linarith ] ;
    have h_lowerStripD_growth : Filter.Tendsto (fun X : ℕ => (lowerStripD X z + 1 / 4 : ℝ) / Ldef X) Filter.atTop (nhds 0) := by
      convert h_lowerStripD_growth.add ( show Filter.Tendsto ( fun X : ℕ => ( 1 / 4 : ℝ ) / Ldef X ) Filter.atTop ( nhds 0 ) from ?_ ) using 2 <;> ring_nf;
      exact le_trans ( Filter.Tendsto.mul ( Filter.Tendsto.inv_tendsto_atTop <| Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ ⌈x⌉₊ + 1, fun n hn => by linarith [ Nat.le_ceil x, show ( n : ℝ ) ≥ ⌈x⌉₊ + 1 by exact_mod_cast hn ] ⟩ ) tendsto_const_nhds ) ( by norm_num );
    have h_lowerStripD_growth : Filter.Tendsto (fun X : ℕ => (Ldef X : ℝ) / (lowerStripD X z + 1 / 4)) Filter.atTop Filter.atTop := by
      have h_pos : ∀ᶠ X : ℕ in Filter.atTop, 0 < Ldef X := by
        exact Filter.eventually_atTop.mpr ⟨ 2, fun X hX => Real.log_pos <| by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ⟩
      have h_pos : Filter.Tendsto (fun X : ℕ => (Ldef X : ℝ) / (lowerStripD X z + 1 / 4)) Filter.atTop Filter.atTop := by
        have h_inv : Filter.Tendsto (fun X : ℕ => ((lowerStripD X z + 1 / 4 : ℝ) / Ldef X)⁻¹) Filter.atTop Filter.atTop := by
          refine' Filter.Tendsto.inv_tendsto_nhdsGT_zero _;
          rw [ tendsto_nhdsWithin_iff ];
          exact ⟨ h_lowerStripD_growth, h_pos.mono fun X hX => div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) < 1 / 4)) hX ⟩
        exact h_inv.congr' ( by filter_upwards [ h_pos ] with X hX using by rw [ inv_div ] );
      convert h_pos using 1;
    convert h_lowerStripD_growth using 1;
  have h_lowerStripPp_inf : ∀ᶠ X : ℕ in Filter.atTop, lowerStripPp X z ^ (1 / 10 : ℝ) < lowerStripPm X z / 2 := by
    have h_lowerStripPp_inf : ∀ᶠ X : ℕ in Filter.atTop, lowerStripPp X z ^ (1 / 10 : ℝ) < Real.exp ((Ldef X / (lowerStripD X z + 1 / 2)) / 2) := by
      have h_lowerStripPp_inf : ∀ᶠ X : ℕ in Filter.atTop, (Ldef X / (lowerStripD X z + 1 / 4)) / 10 < (Ldef X / (lowerStripD X z + 1 / 2)) / 2 := by
        have h_lowerStripPp_inf : ∀ᶠ X : ℕ in Filter.atTop, lowerStripD X z ≥ 1 := by
          exact Filter.Eventually.of_forall fun X => Nat.succ_pos _;
        filter_upwards [ h_lowerStripPp_inf, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂;
        rw [ div_div, div_div, div_lt_div_iff₀ ] <;> try positivity;
        exact mul_lt_mul_of_pos_left ( by linarith [ show ( lowerStripD X z : ℝ ) ≥ 1 by exact_mod_cast hX₁ ] ) ( show 0 < Ldef X from Real.log_pos <| by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast, show ( Ldef X : ℝ ) = Real.log ( 2 * X ) from rfl, Real.log_two_gt_d9, Real.log_le_log ( by positivity ) ( show ( 2 * X : ℝ ) ≥ 2 by norm_cast; linarith ) ] );
      filter_upwards [ h_lowerStripPp_inf ] with X hX using by rw [ lowerStripPp ] ; rw [ ← Real.exp_mul ] ; exact Real.exp_lt_exp.mpr ( by linarith ) ;
    have h_lowerStripPp_inf : ∀ᶠ X : ℕ in Filter.atTop, Real.exp ((Ldef X / (lowerStripD X z + 1 / 2)) / 2) < Real.exp (Ldef X / (lowerStripD X z + 1 / 2)) / 2 := by
      have h_lowerStripPp_inf : ∀ᶠ X : ℕ in Filter.atTop, Real.exp (Ldef X / (lowerStripD X z + 1 / 2) / 2) > 2 := by
        filter_upwards [ h_lowerStripPp_inf, ‹Filter.Tendsto ( fun X : ℕ => lowerStripPp ( X : ℝ ) z ^ ( 1 / 10 : ℝ ) ) Filter.atTop Filter.atTop›.eventually_gt_atTop 2 ] with X hX₁ hX₂ using by linarith;
      filter_upwards [ h_lowerStripPp_inf ] with X hX using by rw [ show Real.exp ( Ldef X / ( lowerStripD X z + 1 / 2 ) ) = ( Real.exp ( Ldef X / ( lowerStripD X z + 1 / 2 ) / 2 ) ) ^ 2 by rw [ ← Real.exp_nat_mul ] ; ring_nf ] ; nlinarith;
    filter_upwards [ ‹∀ᶠ X : ℕ in Filter.atTop, lowerStripPp ( X : ℝ ) z ^ ( 1 / 10 : ℝ ) < Real.exp ( Ldef ( X : ℝ ) / ( lowerStripD ( X : ℝ ) z + 1 / 2 ) / 2 ) ›, h_lowerStripPp_inf ] with X hX₁ hX₂ using lt_trans hX₁ hX₂;
  filter_upwards [ h_lowerStripPp_inf ] with X hX using by linarith [ show ( lowerStripK X z : ℝ ) ≤ lowerStripPp X z ^ ( 1 / 10 : ℝ ) by exact_mod_cast Nat.floor_le ( by exact Real.rpow_nonneg ( by exact le_of_lt ( show 0 < lowerStripPp X z from Real.exp_pos _ ) ) _ ) ] ;

/-
The concrete upper Fourier cutoff is eventually smaller than half the lower
prime endpoint.
-/
theorem upperStrip_cutoff_lt_Pm (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 * upperStripK X z < upperStripPm X z := by
  -- By definition of $upperStripK$, we know that $upperStripK X z$ is eventually small relative to $upperStripPm X z$.
  have h_upperStripK_small : ∀ᶠ X : ℕ in Filter.atTop, (upperStripK X z : ℝ) < upperStripPm X z / 2 := by
    have h_upperStripPm_large : Filter.Tendsto (fun X : ℕ => upperStripPm (X : ℝ) z) Filter.atTop Filter.atTop := by
      refine' Real.tendsto_exp_atTop.comp _;
      -- We'll use that $Ldef X / (upperStripD X z + 1/2)$ tends to infinity as $X$ tends to infinity.
      have h_div : Filter.Tendsto (fun X : ℕ => Ldef X / (Ldef X / (upperStripU X z) + 1 + 1 / 2)) Filter.atTop Filter.atTop := by
        -- We'll use that $upperStripU X z \to \infty$ as $X \to \infty$.
        have h_upperStripU_inf : Filter.Tendsto (fun X : ℕ => upperStripU X z) Filter.atTop Filter.atTop := by
          have h_upperStripU_tendsto : Filter.Tendsto (fun X : ℕ => u0 (X : ℝ)) Filter.atTop Filter.atTop := by
            have h_sval_tendsto : Filter.Tendsto (fun X : ℕ => sval (X : ℝ)) Filter.atTop Filter.atTop := by
              convert sval_tendsto_atTop using 1;
            exact Filter.Tendsto.atTop_add_atTop h_sval_tendsto ( Filter.Tendsto.const_mul_atTop ( by positivity ) ( Real.tendsto_log_atTop.comp ( Filter.Tendsto.const_mul_atTop ( by positivity ) h_sval_tendsto ) ) );
          exact Filter.tendsto_atTop_add_const_right _ _ h_upperStripU_tendsto;
        -- We'll use that $Ldef X \to \infty$ as $X \to \infty$.
        have h_Ldef_inf : Filter.Tendsto (fun X : ℕ => Ldef X) Filter.atTop Filter.atTop := by
          exact Real.tendsto_log_atTop.comp <| tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two;
        have h_div : Filter.Tendsto (fun X : ℕ => (Ldef X / upperStripU X z + 1 + 1 / 2) / Ldef X) Filter.atTop (nhds 0) := by
          have h_div : Filter.Tendsto (fun X : ℕ => (Ldef X / upperStripU X z) / Ldef X) Filter.atTop (nhds 0) := by
            have h_div : Filter.Tendsto (fun X : ℕ => 1 / upperStripU X z) Filter.atTop (nhds 0) := by
              exact tendsto_const_nhds.div_atTop h_upperStripU_inf;
            refine' h_div.congr' ( by filter_upwards [ h_Ldef_inf.eventually_ne_atTop 0 ] with X hX using by rw [ div_right_comm, div_self hX ] );
          simpa [ add_div ] using Filter.Tendsto.add ( Filter.Tendsto.add h_div ( tendsto_inv_atTop_zero.comp h_Ldef_inf ) ) ( tendsto_const_nhds.div_atTop h_Ldef_inf );
        have h_div : Filter.Tendsto (fun X : ℕ => (Ldef X / upperStripU X z + 1 + 1 / 2) / Ldef X) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [ tendsto_nhdsWithin_iff ];
          exact ⟨ h_div, by filter_upwards [ h_upperStripU_inf.eventually_gt_atTop 0, h_Ldef_inf.eventually_gt_atTop 0 ] with X hX₁ hX₂ using div_pos (add_pos (add_pos (div_pos hX₂ hX₁) zero_lt_one) (by norm_num : (0 : ℝ) < 1 / 2)) hX₂ ⟩;
        convert h_div.inv_tendsto_nhdsGT_zero using 1;
        exact funext fun x => by rw [ Pi.inv_apply, inv_div ] ;
      refine' Filter.tendsto_atTop_mono' _ _ h_div;
      filter_upwards [ Filter.eventually_gt_atTop 0, upperStripU_eventually_pos z ] with X hX₁ hX₂;
      rw [ div_le_div_iff₀ ] <;> norm_num [ upperStripD ];
      · exact mul_le_mul_of_nonneg_left ( by linarith [ Nat.floor_le ( show 0 ≤ Ldef X / upperStripU X z by exact div_nonneg ( show 0 ≤ Ldef X by exact Real.log_nonneg ( by linarith [ show ( X : ℝ ) ≥ 1 by norm_cast, Real.log_nonneg one_le_two, show ( 2 : ℝ ) * X ≥ 1 by norm_cast; linarith ] ) ) hX₂.le ) ] ) ( show 0 ≤ Ldef X by exact Real.log_nonneg ( by linarith [ show ( X : ℝ ) ≥ 1 by norm_cast, Real.log_nonneg one_le_two, show ( 2 : ℝ ) * X ≥ 1 by norm_cast; linarith ] ) );
      · exact add_pos_of_nonneg_of_pos ( add_nonneg ( div_nonneg ( Real.log_nonneg ( by linarith [ show ( X : ℝ ) ≥ 1 by norm_cast, show ( 2 * X : ℝ ) ≥ 1 by norm_cast; linarith ] ) ) hX₂.le ) zero_le_one ) ( by norm_num );
      · grind
    -- Since $upperStripPp X z$ grows faster than $upperStripK X z$, we have $upperStripK X z \leq upperStripPp X z^{1/10}$.
    have h_upperStripK_le : ∀ᶠ X : ℕ in Filter.atTop, (upperStripK X z : ℝ) ≤ (upperStripPp (X : ℝ) z) ^ (1 / 10 : ℝ) := by
      exact Filter.Eventually.of_forall fun X => Nat.floor_le ( Real.rpow_nonneg ( by exact Real.exp_nonneg _ ) _ );
    have h_upperStripPp_le : ∀ᶠ X : ℕ in Filter.atTop, (upperStripPp (X : ℝ) z) ≤ (upperStripPm (X : ℝ) z) ^ 2 := by
      have h_upperStripPp_le : ∀ᶠ X : ℕ in Filter.atTop, Ldef X / (upperStripD X z + 1 / 4) ≤ 2 * (Ldef X / (upperStripD X z + 1 / 2)) := by
        field_simp;
        filter_upwards [ Filter.eventually_gt_atTop 1 ] with X hX using by nlinarith [ show 0 ≤ Ldef X from Real.log_nonneg ( by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ) ] ;
      filter_upwards [ h_upperStripPp_le ] with X hX using by rw [ upperStripPp, upperStripPm ] ; rw [ ← Real.exp_nat_mul ] ; norm_num ; linarith;
    filter_upwards [ h_upperStripK_le, h_upperStripPp_le, h_upperStripPm_large.eventually_gt_atTop 8 ] with X hX₁ hX₂ hX₃;
    refine lt_of_le_of_lt hX₁ ?_;
    refine' lt_of_le_of_lt ( Real.rpow_le_rpow ( _ ) hX₂ ( by norm_num ) ) _;
    · exact Real.exp_nonneg _;
    · rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( by positivity ) ] ; norm_num;
      exact lt_of_lt_of_le ( Real.rpow_lt_rpow ( by positivity ) ( show upperStripPm ( X : ℝ ) z < ( upperStripPm ( X : ℝ ) z / 2 ) ^ 5 by nlinarith [ pow_pos ( by linarith : 0 < upperStripPm ( X : ℝ ) z / 2 ) 2, pow_pos ( by linarith : 0 < upperStripPm ( X : ℝ ) z / 2 ) 3, pow_pos ( by linarith : 0 < upperStripPm ( X : ℝ ) z / 2 ) 4 ] ) ( by positivity ) ) ( by rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( by positivity ) ] ; norm_num );
  filter_upwards [ h_upperStripK_small ] with X hX using by linarith;

/-
Concrete form of the paper's nonterminal separation exponent at the lower
edge: the `o(1)` is represented by an arbitrary positive exponent loss.
-/
theorem lowerStrip_separation_exponent (z : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      (lowerStripK X z : ℝ) / lowerStripPm X z *
          (lowerStripPp X z / lowerStripPm X z) ^ (lowerStripD X z : ℕ) ≤
        (lowerStripPp X z) ^ ((-13 / 20 : ℝ) + ε) := by
  intro ε hε_pos
  have h_coeff : ∀ᶠ X : ℕ in Filter.atTop, (1 / 10 : ℝ) * Real.log (lowerStripPp X z) - Real.log (lowerStripPm X z) + (lowerStripD X z : ℝ) * (Real.log (lowerStripPp X z) - Real.log (lowerStripPm X z)) ≤ (-13 / 20 + ε) * Real.log (lowerStripPp X z) := by
    -- Let $d = lowerStripD X z$. Then we have $d \to \infty$ as $X \to \infty$.
    have h_d_inf : Filter.Tendsto (fun X : ℕ => lowerStripD X z : ℕ → ℝ) Filter.atTop Filter.atTop := by
      have hD_inf : Filter.Tendsto (fun X : ℕ => Ldef (X : ℝ) / (lowerStripU X z)) Filter.atTop Filter.atTop := by
        have := saddle_L_div_u_tendsto_atTop z;
        convert this.comp ( show Filter.Tendsto ( fun X : ℕ => sval X ) Filter.atTop Filter.atTop from sval_tendsto_atTop ) using 2 ; norm_num [ Ldef, lowerStripU ];
        unfold sval u0 saddleU; ring_nf;
        unfold sval cval Ldef; ring_nf;
        by_cases h : Real.log ( ( ‹_› : ℕ ) * 2 ) = 0 <;> simp_all +decide [ mul_comm];
        · norm_cast at * ; aesop;
        · rw [ Real.sq_sqrt ( mul_nonneg ( Real.log_nonneg ( by norm_num ) ) ( Real.log_nonneg ( by norm_cast; linarith [ Nat.pos_of_ne_zero h.1 ] ) ) ) ] ; ring_nf;
          norm_num [ mul_assoc, mul_comm, mul_left_comm ];
      exact tendsto_natCast_atTop_atTop.comp ( Filter.tendsto_atTop_atTop.mpr fun x => by rcases Filter.eventually_atTop.mp ( hD_inf.eventually_ge_atTop x ) with ⟨ y, hy ⟩ ; exact ⟨ y, fun n hn => Nat.le_succ_of_le <| Nat.le_floor <| hy n hn ⟩ );
    -- Substitute $d = lowerStripD X z$ into the inequality.
    suffices h_subst : ∀ᶠ X : ℕ in Filter.atTop, (1 / 10 : ℝ) * (Ldef X / (lowerStripD X z + 1 / 4)) - (Ldef X / (lowerStripD X z + 1 / 2)) + (lowerStripD X z : ℝ) * ((Ldef X / (lowerStripD X z + 1 / 4)) - (Ldef X / (lowerStripD X z + 1 / 2))) ≤ (-13 / 20 + ε) * (Ldef X / (lowerStripD X z + 1 / 4)) by
      simp_all +decide [ lowerStripPp, lowerStripPm ];
    -- Divide both sides by $Ldef X$ (which is positive for large $X$).
    suffices h_div : ∀ᶠ X : ℕ in Filter.atTop, (1 / 10 : ℝ) / (lowerStripD X z + 1 / 4) - 1 / (lowerStripD X z + 1 / 2) + (lowerStripD X z : ℝ) * (1 / (lowerStripD X z + 1 / 4) - 1 / (lowerStripD X z + 1 / 2)) ≤ (-13 / 20 + ε) / (lowerStripD X z + 1 / 4) by
      filter_upwards [ h_div, Filter.eventually_gt_atTop 1 ] with X hX₁ hX₂;
      convert mul_le_mul_of_nonneg_left hX₁ ( show 0 ≤ Ldef X from Real.log_nonneg <| by linarith [ show ( 2 * X : ℝ ) ≥ 1 by norm_cast; linarith ] ) using 1 <;> ring;
    field_simp;
    filter_upwards [ h_d_inf.eventually_gt_atTop ( 20 / ε ) ] with X hX using by nlinarith [ mul_div_cancel₀ 20 hε_pos.ne' ] ;
  have h_exp : ∀ᶠ X : ℕ in Filter.atTop, lowerStripK X z ≤ Real.exp ((1 / 10 : ℝ) * Real.log (lowerStripPp X z)) := by
    refine' Filter.eventually_atTop.mpr ⟨ 2, fun X hX => _ ⟩ ; norm_num [ lowerStripK ];
    rw [ mul_comm, Real.exp_mul, Real.exp_log ];
    · exact Nat.floor_le ( Real.rpow_nonneg ( by exact Real.exp_nonneg _ ) _ );
    · exact Real.exp_pos _;
  filter_upwards [ h_coeff, h_exp, lowerStripU_eventually_pos z, lowerStrip_cutoff_lt_Pm z ] with X hX₁ hX₂ hX₃ hX₄;
  convert Real.exp_le_exp.mpr hX₁ |> le_trans ( ?_ ) using 1;
  · rw [ Real.rpow_def_of_pos ( by exact Real.exp_pos _ ), mul_comm ];
  · rw [ Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_sub, Real.exp_log ( show 0 < lowerStripPm X z from by linarith ), Real.exp_log ( show 0 < lowerStripPp X z from by
                                                                                                                                                  exact Real.exp_pos _ ) ];
    gcongr;
    · exact pow_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( Real.exp_nonneg _ ) ) _;
    · linarith

/-
Concrete form of the paper's nonterminal separation exponent at the upper
edge.
-/
theorem upperStrip_separation_exponent (z : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      (upperStripK X z : ℝ) / upperStripPm X z *
          (upperStripPp X z / upperStripPm X z) ^ (upperStripD X z : ℕ) ≤
        (upperStripPp X z) ^ ((-13 / 20 : ℝ) + ε) := by
  intro ε hε
  simpa only [lowerStripK, upperStripK, lowerStripPp, upperStripPp,
    lowerStripPm, upperStripPm, lowerStripD, upperStripD, lowerStripU, upperStripU,
    sub_neg_eq_add] using lowerStrip_separation_exponent (-z) ε hε

end Erdos731
end
