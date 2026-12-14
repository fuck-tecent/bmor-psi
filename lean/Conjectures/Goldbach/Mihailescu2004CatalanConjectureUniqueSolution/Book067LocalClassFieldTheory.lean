import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book062AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book063LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book064LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book065LocalField

-- ValuedFieldTheory.LocalField.Analytic.LogExpComposition
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology

noncomputable section

noncomputable local instance instanceLogExpComposition1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

theorem hasSum_powerSeries_pow_coeff_mul_pow
    [UniformSpace K] [IsUniformAddGroup K] [T3Space K]
    [NonarchimedeanRing K]
    (g : PowerSeries K) (x y : K)
    (hgy : HasSum (fun d : ℕ => PowerSeries.coeff d g * x ^ d) y)
    (q : ℕ) :
    HasSum (fun d : ℕ => PowerSeries.coeff d (g ^ q) * x ^ d) (y ^ q) := by
  induction q with
  | zero =>
      have hsingle :
          HasSum (fun d : ℕ => if d = 0 then (1 : K) else 0) 1 := by
        apply hasSum_single 0
        intro d hd
        simp [hd]
      have hsingle' :
          HasSum (fun d : ℕ => PowerSeries.coeff d (1 : PowerSeries K) * x ^ d) 1 :=
        hsingle.congr_fun fun d => by
          by_cases hd : d = 0
          · subst d
            simp
          · simp [PowerSeries.coeff_one, hd]
      simpa only [pow_zero] using hsingle'
  | succ q ih =>
      have hprod := ih.mul_of_nonarchimedean hgy
      have hsigma :
          HasSum
            (fun nd : Sigma fun d : ℕ => ↑(Finset.HasAntidiagonal.antidiagonal d) =>
              (PowerSeries.coeff nd.2.1.1 (g ^ q) * x ^ nd.2.1.1) *
                (PowerSeries.coeff nd.2.1.2 g * x ^ nd.2.1.2))
            (y ^ q * y) := by
        simpa [Function.comp_def] using
          (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).2 hprod
      have hsumCauchy :
          HasSum
            (fun d : ℕ =>
              ∑ ij : ↑(Finset.HasAntidiagonal.antidiagonal d),
                (PowerSeries.coeff ij.1.1 (g ^ q) * x ^ ij.1.1) *
                  (PowerSeries.coeff ij.1.2 g * x ^ ij.1.2))
            (y ^ q * y) :=
        hsigma.sigma fun d => hasSum_fintype _
      rw [show g ^ (q + 1) = g ^ q * g by rw [pow_succ],
        show y ^ (q + 1) = y ^ q * y by rw [pow_succ]]
      refine hsumCauchy.congr_fun ?_
      intro d
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
      rw [← Finset.sum_attach, Finset.attach_eq_univ]
      apply Finset.sum_congr rfl
      intro ij _
      have hijsum : ij.1.1 + ij.1.2 = d :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp ij.2
      have hpow : x ^ d = x ^ ij.1.1 * x ^ ij.1.2 := by
        calc
          x ^ d = x ^ (ij.1.1 + ij.1.2) :=
            congrArg (fun n : ℕ => x ^ n) hijsum.symm
          _ = x ^ ij.1.1 * x ^ ij.1.2 := pow_add _ _ _
      rw [hpow]
      ring

theorem valuation_powerSeries_pow_coeff_mul_pow_le
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (g : PowerSeries K) (x : K) (r : WithZero (Multiplicative ℤ))
    (hcoeff : ∀ d : ℕ, v (PowerSeries.coeff d g * x ^ d) ≤ r)
    (q d : ℕ) :
    v (PowerSeries.coeff d (g ^ q) * x ^ d) ≤ r ^ q := by
  induction q generalizing d with
  | zero =>
      by_cases hd : d = 0
      · subst d
        simp
      · simp [PowerSeries.coeff_one, hd]
  | succ q ih =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
      apply v.map_sum_le
      intro ij hij
      have hijsum : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have heq :
          (PowerSeries.coeff ij.1 (g ^ q) * PowerSeries.coeff ij.2 g) * x ^ d =
            (PowerSeries.coeff ij.1 (g ^ q) * x ^ ij.1) *
              (PowerSeries.coeff ij.2 g * x ^ ij.2) := by
        rw [← hijsum, pow_add]
        ring
      rw [heq, v.map_mul, pow_succ]
      exact mul_le_mul (ih ij.1) (hcoeff ij.2) (by simp) (by simp)

theorem valuation_powerSeries_subst_sigmaTerm_le_outerTerm
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (f g : PowerSeries K) (x : K)
    (hcoeff : ∀ d : ℕ,
      v (PowerSeries.coeff d g * x ^ d) ≤ v x)
    (q d : ℕ) :
    v (PowerSeries.coeff q f * PowerSeries.coeff d (g ^ q) * x ^ d) ≤
      v (PowerSeries.coeff q f * x ^ q) := by
  have hpow :=
    valuation_powerSeries_pow_coeff_mul_pow_le
      v g x (v x) hcoeff q d
  calc
    v (PowerSeries.coeff q f * PowerSeries.coeff d (g ^ q) * x ^ d) =
        v (PowerSeries.coeff q f) *
          v (PowerSeries.coeff d (g ^ q) * x ^ d) := by
      rw [mul_assoc, v.map_mul]
    _ ≤ v (PowerSeries.coeff q f) * (v x) ^ q :=
      by gcongr
    _ = v (PowerSeries.coeff q f * x ^ q) := by
      rw [v.map_mul, v.map_pow]

theorem summable_powerSeries_subst_sigma_of_outer_summable
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    [NonarchimedeanRing K]
    (f g : PowerSeries K) (x y : K)
    (hgy : HasSum (fun d : ℕ => PowerSeries.coeff d g * x ^ d) y)
    (houter : Summable (fun q : ℕ => PowerSeries.coeff q f * x ^ q))
    (hcoeff : ∀ d : ℕ,
      Valued.v (PowerSeries.coeff d g * x ^ d) ≤ Valued.v x) :
    Summable
      (fun qd : Sigma fun _ : ℕ => ℕ =>
        PowerSeries.coeff qd.1 f *
          PowerSeries.coeff qd.2 (g ^ qd.1) * x ^ qd.2) := by
  let term : (Sigma fun _ : ℕ => ℕ) → K := fun qd =>
    PowerSeries.coeff qd.1 f *
      PowerSeries.coeff qd.2 (g ^ qd.1) * x ^ qd.2
  let outerTerm : ℕ → K := fun q => PowerSeries.coeff q f * x ^ q
  change Summable term
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  rw [tendsto_def]
  intro s hs
  have hrepr := Valued.mem_nhds_zero.mp hs
  let γ := Classical.choose hrepr
  have hγ := Classical.choose_spec hrepr
  have hball :
      {z : K |
        Valued.v z < MonoidWithZeroHom.ValueGroup₀.embedding γ.1} ∈ nhds (0 : K) := by
    apply Valued.mem_nhds_zero.mpr
    exact ⟨γ, by
      intro z hz
      change Valued.v.restrict z < γ.1 at hz
      rw [Valuation.restrict_lt_iff_lt_embedding] at hz
      exact hz⟩
  have houterZero : Tendsto outerTerm cofinite (nhds (0 : K)) := by
    simpa [outerTerm] using houter.tendsto_cofinite_zero
  have houterEventually :
      ∀ᶠ q : ℕ in cofinite,
        Valued.v (outerTerm q) <
          MonoidWithZeroHom.ValueGroup₀.embedding γ.1 :=
    houterZero.eventually hball
  let goodOuter : Set ℕ :=
    {q | Valued.v (outerTerm q) <
      MonoidWithZeroHom.ValueGroup₀.embedding γ.1}
  have hgoodOuter : goodOuter ∈ cofinite := by
    change {q : ℕ |
      Valued.v (outerTerm q) <
        MonoidWithZeroHom.ValueGroup₀.embedding γ.1} ∈ cofinite
    exact houterEventually
  have hbadOuterFinite : goodOuterᶜ.Finite :=
    Filter.mem_cofinite.mp hgoodOuter
  let Q : Finset ℕ := hbadOuterFinite.toFinset
  have hpower : ∀ q : ℕ,
      HasSum
        (fun d : ℕ => PowerSeries.coeff d (g ^ q) * x ^ d)
        (y ^ q) :=
    fun q => hasSum_powerSeries_pow_coeff_mul_pow g x y hgy q
  have hfiber : ∀ q : ℕ,
      HasSum (fun d : ℕ => term ⟨q, d⟩)
        (PowerSeries.coeff q f * y ^ q) := by
    intro q
    simpa [term, mul_assoc] using
      (hpower q).mul_left (PowerSeries.coeff q f)
  let badFiber : ℕ → Set ℕ := fun q => {d | term ⟨q, d⟩ ∉ s}
  have hbadFiberFinite : ∀ q : ℕ, (badFiber q).Finite := by
    intro q
    have hevent := (hfiber q).summable.tendsto_cofinite_zero.eventually hs
    apply (Filter.mem_cofinite.mp hevent).subset
    intro d hd
    exact hd
  let D : ℕ → Finset ℕ := fun q => (hbadFiberFinite q).toFinset
  let E : Finset (Sigma fun _ : ℕ => ℕ) := Q.sigma D
  apply Filter.mem_cofinite.mpr
  apply E.finite_toSet.subset
  intro qd hbad
  by_contra hnotE
  have hgood : term qd ∈ s := by
    by_cases hq : qd.1 ∈ Q
    · have hdnot : qd.2 ∉ D qd.1 := by
        intro hd
        apply hnotE
        exact Finset.mem_sigma.mpr ⟨hq, hd⟩
      by_contra hterm
      apply hdnot
      simp [D, badFiber, hterm]
    · have houterGood :
          Valued.v (outerTerm qd.1) <
            MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
        have hgoodMem : qd.1 ∈ goodOuter := by
          by_contra hnotGood
          apply hq
          simpa [Q] using hnotGood
        exact hgoodMem
      apply hγ
      change Valued.v.restrict (term qd) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hbound :=
        valuation_powerSeries_subst_sigmaTerm_le_outerTerm
          Valued.v f g x hcoeff qd.1 qd.2
      exact lt_of_le_of_lt (by simpa [term, outerTerm] using hbound) houterGood
  exact hbad hgood

theorem hasSum_powerSeries_subst_sigma
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    [NonarchimedeanRing K]
    (f g : PowerSeries K) (x y z : K)
    (hgy : HasSum (fun d : ℕ => PowerSeries.coeff d g * x ^ d) y)
    (houterX : Summable
      (fun q : ℕ => PowerSeries.coeff q f * x ^ q))
    (houterY : HasSum
      (fun q : ℕ => PowerSeries.coeff q f * y ^ q) z)
    (hcoeff : ∀ d : ℕ,
      Valued.v (PowerSeries.coeff d g * x ^ d) ≤ Valued.v x) :
    HasSum
      (fun qd : Sigma fun _ : ℕ => ℕ =>
        PowerSeries.coeff qd.1 f *
          PowerSeries.coeff qd.2 (g ^ qd.1) * x ^ qd.2)
      z := by
  have hsigma :=
    summable_powerSeries_subst_sigma_of_outer_summable
      f g x y hgy houterX hcoeff
  have hinner : ∀ q : ℕ,
      HasSum
        (fun d : ℕ =>
          PowerSeries.coeff q f * PowerSeries.coeff d (g ^ q) * x ^ d)
        (PowerSeries.coeff q f * y ^ q) := by
    intro q
    simpa [mul_assoc] using
      (hasSum_powerSeries_pow_coeff_mul_pow g x y hgy q).mul_left
        (PowerSeries.coeff q f)
  exact HasSum.sigma_of_hasSum houterY hinner hsigma

theorem hasSum_powerSeries_subst_coeff_mul_pow_of_sigma
    [Valued K (WithZero (Multiplicative ℤ))]
    (f g : PowerSeries K) (x z : K)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hsigma :
      HasSum
        (fun qd : Sigma fun _ : ℕ => ℕ =>
          PowerSeries.coeff qd.1 f *
            PowerSeries.coeff qd.2 (g ^ qd.1) * x ^ qd.2)
        z) :
    HasSum
      (fun d : ℕ =>
        PowerSeries.coeff d (PowerSeries.subst g f) * x ^ d)
      z := by
  have hg : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  let sigmaTerm : (Sigma fun _ : ℕ => ℕ) → K := fun qd =>
    PowerSeries.coeff qd.1 f *
      PowerSeries.coeff qd.2 (g ^ qd.1) * x ^ qd.2
  have hsigma' : HasSum sigmaTerm z := by
    simpa [sigmaTerm] using hsigma
  let swap :
      (Sigma fun _ : ℕ => ℕ) ≃ (Sigma fun _ : ℕ => ℕ) :=
    { toFun := fun dq => ⟨dq.2, dq.1⟩
      invFun := fun qd => ⟨qd.2, qd.1⟩
      left_inv := by intro dq; cases dq; rfl
      right_inv := by intro qd; cases qd; rfl }
  have hswapped : HasSum (sigmaTerm ∘ swap) z :=
    (swap.hasSum_iff).2 hsigma'
  have hfiber : ∀ d : ℕ,
      HasSum
        (fun q : ℕ => (sigmaTerm ∘ swap) ⟨d, q⟩)
        (PowerSeries.coeff d (PowerSeries.subst g f) * x ^ d) := by
    intro d
    let base : ℕ → K := fun q =>
      PowerSeries.coeff q f • PowerSeries.coeff d (g ^ q)
    let fiberTerm : ℕ → K := fun q => base q * x ^ d
    have hsupport : base.support.Finite := by
      rw [← Function.HasFiniteSupport]
      simpa only [base] using PowerSeries.coeff_subst_finite' hg f d
    let S : Finset ℕ := hsupport.toFinset
    have hfinite :
        HasSum fiberTerm (∑ q ∈ S, fiberTerm q) := by
      apply hasSum_sum_of_ne_finset_zero
      intro q hq
      have hbase : base q = 0 := by
        by_contra hne
        apply hq
        simp [S, hne]
      simp [fiberTerm, hbase]
    have hsum :
        (∑ q ∈ S, fiberTerm q) =
          PowerSeries.coeff d (PowerSeries.subst g f) * x ^ d := by
      rw [PowerSeries.coeff_subst' hg f d]
      rw [finsum_eq_sum _ hsupport]
      rw [Finset.sum_mul]
    rw [hsum] at hfinite
    simpa [fiberTerm, base, sigmaTerm, swap, Function.comp_def,
      smul_eq_mul, mul_assoc] using hfinite
  exact hswapped.sigma hfiber

theorem hasSum_powerSeries_subst_coeff_mul_pow
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    [NonarchimedeanRing K]
    (f g : PowerSeries K) (x y z : K)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hgy : HasSum (fun d : ℕ => PowerSeries.coeff d g * x ^ d) y)
    (houterX : Summable
      (fun q : ℕ => PowerSeries.coeff q f * x ^ q))
    (houterY : HasSum
      (fun q : ℕ => PowerSeries.coeff q f * y ^ q) z)
    (hcoeff : ∀ d : ℕ,
      Valued.v (PowerSeries.coeff d g * x ^ d) ≤ Valued.v x) :
    HasSum
      (fun d : ℕ =>
        PowerSeries.coeff d (PowerSeries.subst g f) * x ^ d)
      z := by
  apply hasSum_powerSeries_subst_coeff_mul_pow_of_sigma f g x z hg0
  exact hasSum_powerSeries_subst_sigma
    f g x y z hgy houterX houterY hcoeff

theorem hasSum_formalExpPowerSeries_eval_expSeriesField_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        PowerSeries.coeff n (PowerSeries.exp K) * x ^ n)
      (expSeriesFieldOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hthreshold hcomplete
  exact hsum.congr_fun fun n =>
    formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
      (K := K) x hnK n

theorem hasSum_powerSeries_sub_one_coeff_mul_pow
    [Valued K (WithZero (Multiplicative ℤ))]
    (f : PowerSeries K) (x z : K)
    (hf : HasSum (fun d : ℕ => PowerSeries.coeff d f * x ^ d) z) :
    HasSum
      (fun d : ℕ => PowerSeries.coeff d (f - 1) * x ^ d)
      (z - 1) := by
  have hsingle :
      HasSum (fun d : ℕ => if d = 0 then (1 : K) else 0) 1 := by
    apply hasSum_single 0
    intro d hd
    simp [hd]
  have hone :
      HasSum
        (fun d : ℕ => PowerSeries.coeff d (1 : PowerSeries K) * x ^ d)
        1 :=
    hsingle.congr_fun fun d => by
      by_cases hd : d = 0
      · subst d
        simp
      · simp [PowerSeries.coeff_one, hd]
  refine (hf.sub hone).congr_fun ?_
  intro d
  rw [map_sub]
  ring

theorem valuation_lt_one_ofWithZeroValuation_scaled_threshold_real
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) {x : K}
    (hthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ)) :
    v x < (1 : WithZero (Multiplicative ℤ)) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hp_two : (2 : ℕ) ≤ p := (Fact.out : Nat.Prime p).two_le
    have hp_two_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_two
    have hp_sub_pos : 0 < ((p : ℝ) - 1) := by linarith
    have hnonneg : 0 ≤ (e : ℝ) / ((p : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg e) hp_sub_pos.le
    have hxval_pos_real :
        (0 : ℝ) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ) :=
      lt_of_le_of_lt hnonneg (hthreshold hx)
    have hxval_pos :
        0 < (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      exact_mod_cast hxval_pos_real
    exact valuation_lt_one_of_ofWithZeroValuation_val_pos
      v (Units.mk0 x hx) hxval_pos

theorem valuation_powerSeries_log_coeff_mul_pow_le_self_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) {x : K}
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (d : ℕ) :
    v (PowerSeries.coeff d (PowerSeries.log K) * x ^ d) ≤
      v x := by
  by_cases hx : x = 0
  · subst x
    by_cases hd : d = 0
    · subst d
      simp [PowerSeries.coeff_log]
    · simp [hd]
  · have hthresholdRat :
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) := by
      exact_mod_cast hthreshold hx
    cases d with
    | zero => simp [PowerSeries.coeff_log]
    | succ n =>
        cases n with
        | zero =>
            rw [powerSeries_log_coeff_mul_pow_eq_signedLogSeriesTermField
              (K := K) x hnK 0]
            simp
        | succ n =>
            rw [powerSeries_log_coeff_mul_pow_eq_signedLogSeriesTermField
              (K := K) x hnK (n + 1)]
            exact le_of_lt
              (valuation_signedLogSeriesTermField_lt_self_of_scaled_inv_sub_one_lt
                (v := v) (p := p) e (x := x) hx hnK hnval hthresholdRat
                (by omega : n + 1 ≠ 0))

theorem valuation_formalExp_sub_one_coeff_mul_pow_le_self_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) {x : K}
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (d : ℕ) :
    v (PowerSeries.coeff d ((PowerSeries.exp K) - 1) * x ^ d) ≤ v x := by
  by_cases hx : x = 0
  · subst x
    by_cases hd : d = 0
    · subst d
      simp
    · simp [hd]
  · have hthresholdRat :
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) := by
      exact_mod_cast hthreshold hx
    cases d with
    | zero => simp
    | succ n =>
        cases n with
        | zero => simp [PowerSeries.coeff_exp]
        | succ n =>
            have hcoeff :
                PowerSeries.coeff (n + 2) ((PowerSeries.exp K) - 1) * x ^ (n + 2) =
                  expSeriesTermField x hnK (n + 2) := by
              rw [map_sub]
              have hone :
                  PowerSeries.coeff (n + 2) (1 : PowerSeries K) = 0 := by
                simp [PowerSeries.coeff_one]
              rw [hone, sub_zero]
              exact
                formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
                  (K := K) x hnK (n + 2)
            rw [hcoeff]
            exact le_of_lt
              (valuation_expSeriesTermField_lt_self_of_scaled_inv_sub_one_lt
                (v := v) (p := p) e (x := x) hx hnK hnval hthresholdRat
                (by omega : 2 ≤ n + 2))

theorem hasSum_powerSeries_X_coeff_mul_pow
    [Valued K (WithZero (Multiplicative ℤ))] (x : K) :
    HasSum
      (fun d : ℕ => PowerSeries.coeff d (PowerSeries.X : PowerSeries K) * x ^ d)
      x := by
  have hsingle :
      HasSum (fun d : ℕ => if d = 1 then x else 0) x := by
    apply hasSum_single 1
    intro d hd
    simp [hd]
  exact hsingle.congr_fun fun d => by
    by_cases hd : d = 1
    · subst d
      simp [PowerSeries.coeff_X]
    · simp [PowerSeries.coeff_X, hd]

theorem hasSum_powerSeries_one_add_X_coeff_mul_pow
    [Valued K (WithZero (Multiplicative ℤ))] (x : K) :
    HasSum
      (fun d : ℕ =>
        PowerSeries.coeff d (1 + PowerSeries.X : PowerSeries K) * x ^ d)
      (1 + x) := by
  have hsingle :
      HasSum (fun d : ℕ => if d = 0 then (1 : K) else 0) 1 := by
    apply hasSum_single 0
    intro d hd
    simp [hd]
  have hone :
      HasSum
        (fun d : ℕ => PowerSeries.coeff d (1 : PowerSeries K) * x ^ d)
        1 :=
    hsingle.congr_fun fun d => by
      by_cases hd : d = 0
      · subst d
        simp
      · simp [PowerSeries.coeff_one, hd]
  have hx := hasSum_powerSeries_X_coeff_mul_pow (K := K) x
  refine (hone.add hx).congr_fun ?_
  intro d
  rw [map_add]
  ring

theorem expSeries_logOnePlusSeries_eq_one_add_ofWithZeroValuation_scaled_of_threshold
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    expSeriesFieldOfWithZeroValuation v
        (logOnePlusSeriesFieldOfWithZeroValuation v x hnKlog) hnKexp =
      1 + x := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  let : HasUniqueDiv K := HasUniqueDiv.of_module_rat K
  by_cases hx : x = 0
  · subst x
    simp
  · let y : K := logOnePlusSeriesFieldOfWithZeroValuation v x hnKlog
    have hvx_lt_one : v x < (1 : WithZero (Multiplicative ℤ)) :=
      valuation_lt_one_ofWithZeroValuation_scaled_threshold_real
        (v := v) (p := p) e hthreshold
    have hthresholdRat :
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) := by
      exact_mod_cast hthreshold hx
    have hvy_eq : v y = v x := by
      simpa [y] using
        valuation_logOnePlusSeriesField_eq_self_of_scaled_inv_sub_one_lt
          (v := v) (p := p) e (x := x) hx hnKlog hnvalLog hvx_lt_one
          hthresholdRat hcomplete
    have hy : y ≠ 0 := by
      intro hy0
      have hzero : v y = 0 := by simp [hy0]
      have hxzero : v x = 0 := by simpa [hvy_eq] using hzero
      exact ((Valuation.ne_zero_iff v).2 hx) hxzero
    have hyval_eq :
        (ofWithZeroValuation v).val (Units.mk0 y hy) =
          (ofWithZeroValuation v).val (Units.mk0 x hx) :=
      ofWithZeroValuation_val_eq_of_valuation_eq v hvy_eq
    have hythreshold : ∀ hy' : y ≠ 0,
        (e : ℝ) / ((p : ℝ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 y hy') : ℝ) := by
      intro hy'
      have hyproof : Units.mk0 y hy' = Units.mk0 y hy := by
        ext
        rfl
      rw [hyproof, hyval_eq]
      exact hthreshold hx
    have hinner :
        HasSum
          (fun d : ℕ =>
            PowerSeries.coeff d (PowerSeries.log K) * x ^ d)
          y := by
      simpa [y] using
        hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
          (v := v) (p := p) e x hnKlog hnvalLog hvx_lt_one hcomplete
    have houterX :
        HasSum
          (fun q : ℕ => PowerSeries.coeff q (PowerSeries.exp K) * x ^ q)
          (expSeriesFieldOfWithZeroValuation v x hnKexp) :=
      hasSum_formalExpPowerSeries_eval_expSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e x hnKexp hnvalExp hthreshold hcomplete
    have houterY :
        HasSum
          (fun q : ℕ => PowerSeries.coeff q (PowerSeries.exp K) * y ^ q)
          (expSeriesFieldOfWithZeroValuation v y hnKexp) :=
      hasSum_formalExpPowerSeries_eval_expSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e y hnKexp hnvalExp hythreshold hcomplete
    have hcoeff : ∀ d : ℕ,
        v (PowerSeries.coeff d (PowerSeries.log K) * x ^ d) ≤ v x :=
      valuation_powerSeries_log_coeff_mul_pow_le_self_scaled
        (v := v) (p := p) e hnKlog hnvalLog hthreshold
    have hcomp :
        HasSum
          (fun d : ℕ =>
            PowerSeries.coeff d
                (PowerSeries.subst (PowerSeries.log K)
                  (PowerSeries.exp K)) * x ^ d)
          (expSeriesFieldOfWithZeroValuation v y hnKexp) :=
      hasSum_powerSeries_subst_coeff_mul_pow
        (PowerSeries.exp K) (PowerSeries.log K) x y
          (expSeriesFieldOfWithZeroValuation v y hnKexp)
          PowerSeries.constantCoeff_log hinner
          houterX.summable houterY hcoeff
    rw [PowerSeries.exp_subst_log_eq_one_add_X K] at hcomp
    exact hcomp.unique (hasSum_powerSeries_one_add_X_coeff_mul_pow (K := K) x)

theorem logOnePlusSeries_expSeries_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    logOnePlusSeriesFieldOfWithZeroValuation v
        (expSeriesFieldOfWithZeroValuation v x hnKexp - 1) hnKlog =
      x := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  let : HasUniqueDiv K := HasUniqueDiv.of_module_rat K
  by_cases hx : x = 0
  · subst x
    simp
  · let y : K := expSeriesFieldOfWithZeroValuation v x hnKexp - 1
    have hvx_lt_one : v x < (1 : WithZero (Multiplicative ℤ)) :=
      valuation_lt_one_ofWithZeroValuation_scaled_threshold_real
        (v := v) (p := p) e hthreshold
    have hthresholdRat :
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) := by
      exact_mod_cast hthreshold hx
    have hvy_eq : v y = v x := by
      simpa [y] using
        valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
          (v := v) (p := p) e (x := x) hx hnKexp hnvalExp
          hthresholdRat hcomplete
    have hvy_lt_one : v y < (1 : WithZero (Multiplicative ℤ)) := by
      simpa [hvy_eq] using hvx_lt_one
    have hexp :
        HasSum
          (fun d : ℕ => PowerSeries.coeff d (PowerSeries.exp K) * x ^ d)
          (expSeriesFieldOfWithZeroValuation v x hnKexp) :=
      hasSum_formalExpPowerSeries_eval_expSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e x hnKexp hnvalExp hthreshold hcomplete
    have hinner :
        HasSum
          (fun d : ℕ =>
            PowerSeries.coeff d ((PowerSeries.exp K) - 1) * x ^ d)
          y := by
      simpa [y] using
        hasSum_powerSeries_sub_one_coeff_mul_pow
          (PowerSeries.exp K) x
            (expSeriesFieldOfWithZeroValuation v x hnKexp) hexp
    have houterX :
        HasSum
          (fun q : ℕ =>
            PowerSeries.coeff q (PowerSeries.log K) * x ^ q)
          (logOnePlusSeriesFieldOfWithZeroValuation v x hnKlog) :=
      hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e x hnKlog hnvalLog hvx_lt_one hcomplete
    have houterY :
        HasSum
          (fun q : ℕ =>
            PowerSeries.coeff q (PowerSeries.log K) * y ^ q)
          (logOnePlusSeriesFieldOfWithZeroValuation v y hnKlog) :=
      hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e y hnKlog hnvalLog hvy_lt_one hcomplete
    have hcoeff : ∀ d : ℕ,
        v (PowerSeries.coeff d ((PowerSeries.exp K) - 1) * x ^ d) ≤ v x :=
      valuation_formalExp_sub_one_coeff_mul_pow_le_self_scaled
        (v := v) (p := p) e hnKexp hnvalExp hthreshold
    have hg0 :
        PowerSeries.constantCoeff ((PowerSeries.exp K) - 1) = 0 := by
      simp
    have hcomp :
        HasSum
          (fun d : ℕ =>
            PowerSeries.coeff d
                (PowerSeries.subst ((PowerSeries.exp K) - 1)
                  (PowerSeries.log K)) * x ^ d)
          (logOnePlusSeriesFieldOfWithZeroValuation v y hnKlog) :=
      hasSum_powerSeries_subst_coeff_mul_pow
        (PowerSeries.log K) ((PowerSeries.exp K) - 1) x y
          (logOnePlusSeriesFieldOfWithZeroValuation v y hnKlog)
          hg0 hinner houterX.summable houterY hcoeff
    rw [PowerSeries.log_subst_exp_sub_one_eq_X K] at hcomp
    exact hcomp.unique (hasSum_powerSeries_X_coeff_mul_pow (K := K) x)

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.BaseComparison.EmbeddedExtensionQuotient
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

theorem
    intrinsicExtensionSubgroup_iff_ambientEmbeddedField
    (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup),
      let jF : E →ₐ[F] SeparableClosure K :=
        { j with commutes' := fun x => rfl }
      let jI : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp jF
      let EI :=
        finiteGaloisAbstractExtensionOfEmbedding F E jI
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      tau ∈ extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below ↔
        intrinsicBaseEquivAmbientEmbeddedField K F i e tau ∈
          extensionSubgroup H₀ J₀ hJH := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e tau
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    apply (AlgHom.fieldRange i).fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  change
    tau.1 ∈ (AlgHom.fieldRange jI).fixingSubgroup ↔
      (intrinsicBaseEquivAmbientEmbeddedField
        K F i e tau).1 ∈
          (AlgHom.fieldRange j).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro htau x hx
    obtain ⟨y, rfl⟩ := hx
    change
      (intrinsicBaseEquivAmbientEmbeddedField
        K F i e tau).1.1 (j y) = j y
    rw [
      intrinsicBaseEquivAmbientEmbeddedField_apply_val
        K F i e tau]
    change e (tau.1 (jI y)) = j y
    rw [htau (jI y) ⟨y, rfl⟩]
    exact e.apply_symm_apply (j y)
  · intro hpsi x hx
    obtain ⟨y, rfl⟩ := hx
    apply e.injective
    change
      e (tau.1 (e.symm (j y))) =
        e (e.symm (j y))
    rw [e.apply_symm_apply]
    rw [← intrinsicBaseEquivAmbientEmbeddedField_apply_val
      K F i e tau]
    exact hpsi (j y) ⟨y, rfl⟩

theorem
    map_intrinsicExtensionSubgroup_eq_ambientEmbeddedField
    (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let jF : E →ₐ[F] SeparableClosure K :=
        { j with commutes' := fun x => rfl }
      let jI : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp jF
      let EI :=
        finiteGaloisAbstractExtensionOfEmbedding F E jI
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      let psi :=
        intrinsicBaseEquivAmbientEmbeddedField K F i e
      (extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below).map
          psi.toMonoidHom =
        extensionSubgroup H₀ J₀ hJH := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  have hRange :
      AlgHom.fieldRange i ≤ AlgHom.fieldRange j := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    exact (AlgHom.fieldRange i).fixingSubgroup_le hRange
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  ext sigma
  constructor
  · rintro ⟨tau, htau, rfl⟩
    exact
      (intrinsicExtensionSubgroup_iff_ambientEmbeddedField
        K F E j e tau).1 htau
  · intro hsigma
    let tau :
        (intrinsicAbstractBase F).toSubgroup :=
      psi.symm sigma
    refine ⟨tau, ?_, psi.apply_symm_apply sigma⟩
    apply
      (intrinsicExtensionSubgroup_iff_ambientEmbeddedField
        K F E j e tau).2
    have htauImage : psi tau = sigma :=
      psi.apply_symm_apply sigma
    rw [htauImage]
    exact hsigma

theorem ambientEmbeddedExtensionSubgroup_normal
    (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let _e := e
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      (extensionSubgroup H₀ J₀ hJH).Normal := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  have hRange :
      AlgHom.fieldRange i ≤ AlgHom.fieldRange j := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    exact (AlgHom.fieldRange i).fixingSubgroup_le hRange
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  let hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  have hmap :
      (extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below).map
          psi.toMonoidHom =
        extensionSubgroup H₀ J₀ hJH := by
    simpa only [i, jF, jI, EI, H₀, J₀, hJH, psi] using
      map_intrinsicExtensionSubgroup_eq_ambientEmbeddedField
        K F E j e
  rw [← hmap]
  exact
    Subgroup.Normal.map hSourceNormal
      psi.toMonoidHom psi.surjective

theorem ambientEmbeddedExtensionQuotient_finite
    (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      letI _hTargetNormal :
          (extensionSubgroup H₀ J₀ hJH).Normal :=
        ambientEmbeddedExtensionSubgroup_normal K F E j e
      Finite
        (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  have hRange :
      AlgHom.fieldRange i ≤ AlgHom.fieldRange j := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    exact (AlgHom.fieldRange i).fixingSubgroup_le hRange
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  let hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  let hSourceFinite : Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below) :=
    EI.finite
  have hmap :
      (extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below).map
          psi.toMonoidHom =
        extensionSubgroup H₀ J₀ hJH := by
    simpa only [i, jF, jI, EI, H₀, J₀, hJH, psi] using
      map_intrinsicExtensionSubgroup_eq_ambientEmbeddedField
        K F E j e
  exact
    Finite.of_equiv
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below)
      (QuotientGroup.congr
        (extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below)
        (extensionSubgroup H₀ J₀ hJH)
        psi hmap).toEquiv

noncomputable def
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
    (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      letI hTargetNormal :
          (extensionSubgroup H₀ J₀ hJH).Normal :=
        ambientEmbeddedExtensionSubgroup_normal K F E j e
      (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) ≃*
        Gal(E / F) := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  letI : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  have hRange :
      AlgHom.fieldRange i ≤ AlgHom.fieldRange j := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    exact (AlgHom.fieldRange i).fixingSubgroup_le hRange
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  letI hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  letI hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  have hmap :
      (extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below).map
          psi.toMonoidHom =
        extensionSubgroup H₀ J₀ hJH := by
    simpa only [i, jF, jI, EI, H₀, J₀, hJH, psi] using
      map_intrinsicExtensionSubgroup_eq_ambientEmbeddedField
        K F E j e
  exact
    (QuotientGroup.congr
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below)
      (extensionSubgroup H₀ J₀ hJH)
      psi hmap).symm.trans
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        F E jI)

theorem
    ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk
    (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup),
      let jF : E →ₐ[F] SeparableClosure K :=
        { j with commutes' := fun x => rfl }
      let jI : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp jF
      let EI :=
        finiteGaloisAbstractExtensionOfEmbedding F E jI
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      letI _hSourceNormal :
          (extensionSubgroup
            (intrinsicAbstractBase F) EI.field EI.below).Normal :=
        EI.normal
      letI _hTargetNormal :
          (extensionSubgroup H₀ J₀ hJH).Normal :=
        ambientEmbeddedExtensionSubgroup_normal K F E j e
      ambientEmbeddedExtensionQuotientEquivGaloisGroup
          K F E j e
          (QuotientGroup.mk
            (intrinsicBaseEquivAmbientEmbeddedField
              K F i e tau)) =
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          F E jI (QuotientGroup.mk tau) := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e tau
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    apply (AlgHom.fieldRange i).fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  have hmap :
      (extensionSubgroup
          (intrinsicAbstractBase F) EI.field EI.below).map
          psi.toMonoidHom =
        extensionSubgroup H₀ J₀ hJH := by
    simpa only [i, jF, jI, EI, H₀, J₀, hJH, psi] using
      map_intrinsicExtensionSubgroup_eq_ambientEmbeddedField
        K F E j e
  change
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        F E jI
        ((QuotientGroup.congr
          (extensionSubgroup
            (intrinsicAbstractBase F) EI.field EI.below)
          (extensionSubgroup H₀ J₀ hJH)
          psi hmap).symm
          (QuotientGroup.mk
            (psi tau))) =
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        F E jI (QuotientGroup.mk tau)
  congr 1
  change
    QuotientGroup.mk
        (psi.symm (psi tau)) =
      QuotientGroup.mk tau
  rw [psi.symm_apply_apply]

theorem
    ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
    (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (rho :
        (closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)).toSubgroup)
      (x : E),
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro y hy
        rcases hy with ⟨z, rfl⟩
        exact ⟨algebraMap F E z, rfl⟩
      letI _hTargetNormal :
          (extensionSubgroup H₀ J₀ hJH).Normal :=
        ambientEmbeddedExtensionSubgroup_normal K F E j e
      j
          (ambientEmbeddedExtensionQuotientEquivGaloisGroup
            K F E j e (QuotientGroup.mk rho) x) =
        rho.1.1 (j x) := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e rho x
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun y => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  have hRange :
      AlgHom.fieldRange i ≤ AlgHom.fieldRange j := by
    intro y hy
    rcases hy with ⟨z, rfl⟩
    exact ⟨algebraMap F E z, rfl⟩
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    exact (AlgHom.fieldRange i).fixingSubgroup_le hRange
  let hSourceNormal :
      (extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    EI.normal
  let hTargetNormal :
      (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal K F E j e
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  let tau :
      (intrinsicAbstractBase F).toSubgroup :=
    psi.symm rho
  have hpsi : psi tau = rho :=
    psi.apply_symm_apply rho
  have hquotient :
      ambientEmbeddedExtensionQuotientEquivGaloisGroup
          K F E j e (QuotientGroup.mk rho) =
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          F E jI (QuotientGroup.mk tau) := by
    rw [← hpsi]
    exact
      ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk
        K F E j e tau
  rw [hquotient]
  have haction :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
      F E jI tau x
  calc
    j
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          F E jI (QuotientGroup.mk tau) x) =
        e (tau.1 (jI x)) := by
      rw [show
        j
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
              F E jI (QuotientGroup.mk tau) x) =
          e
            (jI
              (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
                F E jI (QuotientGroup.mk tau) x)) by
        change
          j
              (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
                F E jI (QuotientGroup.mk tau) x) =
            e
              (e.symm
                (j
                  (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
                    F E jI (QuotientGroup.mk tau) x)))
        rw [e.apply_symm_apply]]
      exact congrArg e haction
    _ = (psi tau).1.1 (j x) := by
      rw [intrinsicBaseEquivAmbientEmbeddedField_apply_val]
      rfl
    _ = rho.1.1 (j x) := by
      rw [hpsi]

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.Norm
section
noncomputable section

universe u

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

theorem normIntegerUnits_surjective_unramified_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Function.Surjective (normIntegerUnits K L) := by
  intro y
  obtain ⟨q, hq⟩ :=
    integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_surjective_of_unramifiedValuation
      K L (QuotientGroup.mk y : IntegerUnitsModPrincipalUnits K)
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  have hclass :
      (QuotientGroup.mk (normIntegerUnits K L u) : IntegerUnitsModPrincipalUnits K) =
        QuotientGroup.mk y := by
    change integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure K L
        (integerUnitsModPrincipalUnitsMk L u) =
      integerUnitsModPrincipalUnitsMk K y at hq
    rw [integerUnitsModPrincipalUnitsNormOfGaloisOfIsIntegralClosure_mk] at hq
    exact hq
  have hresInv : normIntegerUnits K L u / y ∈ principalUnits K 1 :=
    (IntegerUnitsModPrincipalUnits_mk_eq_mk_iff K (normIntegerUnits K L u) y).1 hclass
  have hres : y / normIntegerUnits K L u ∈ principalUnits K 1 := by
    have hinv : (normIntegerUnits K L u / y)⁻¹ ∈ principalUnits K 1 :=
      (principalUnits K 1).inv_mem hresInv
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hinv
  let r : principalUnits K 1 := ⟨y / normIntegerUnits K L u, hres⟩
  obtain ⟨z, hz⟩ :=
    principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_surjective
      K L 1 (Nat.le_refl 1) r
  refine ⟨u * (z : 𝒪[L]ˣ), ?_⟩
  have hzUnits : normIntegerUnits K L (z : 𝒪[L]ˣ) = y / normIntegerUnits K L u := by
    have hzUnitsSub := congrArg (fun w : principalUnits K 1 => (w : 𝒪[K]ˣ)) hz
    simpa [principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_apply, r]
      using hzUnitsSub
  calc
    normIntegerUnits K L (u * (z : 𝒪[L]ˣ))
        = normIntegerUnits K L u * normIntegerUnits K L (z : 𝒪[L]ˣ) := by
          rw [(normIntegerUnits K L).map_mul]
    _ = normIntegerUnits K L u * (y / normIntegerUnits K L u) := by
          rw [hzUnits]
    _ = y := by
          simp [div_eq_mul_inv, mul_left_comm]

theorem v_normUnits_integerUnitsToFieldUnits
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [Algebra K L] [LocalFieldTheory.ValuativeExtension K L]
    (u : 𝒪[L]ˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.v K
      (Additive.ofMul (LocalFieldTheory.normUnits K L
        (integerUnitsToFieldUnits L u))) = 0 := by
  have hval :
      LocalFieldTheory.IsNonarchimedeanLocalField.v K
        (Additive.ofMul (integerUnitsToFieldUnits K (normIntegerUnits K L u))) = 0 :=
    LocalFieldTheory.IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits K (normIntegerUnits K L u)
  simpa [LocalFieldTheory.normUnits,
    normIntegerUnits_to_fieldUnits K L u] using hval

theorem v_normUnits_mapBase_inverseIntegerRingUniformizerFieldUnit_zpow
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [Algebra K L] (m : Int) :
    LocalFieldTheory.IsNonarchimedeanLocalField.v K
      (Additive.ofMul
        (LocalFieldTheory.normUnits K L
          ((mapBaseUnitsToExtensionUnits K L
            (inverseIntegerRingUniformizerFieldUnit K)) ^ m))) =
      (Module.finrank K L : Int) * m := by
  have hbase :
      LocalFieldTheory.normUnits K L
          ((mapBaseUnitsToExtensionUnits K L
            (inverseIntegerRingUniformizerFieldUnit K)) ^ m) =
        ((inverseIntegerRingUniformizerFieldUnit K) ^ m) ^
          Module.finrank K L := by
    rw [← (mapBaseUnitsToExtensionUnits K L).map_zpow]
    have hnorm := LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
      (K := K) (L := L) ((inverseIntegerRingUniformizerFieldUnit K) ^ m)
    simpa [LocalFieldTheory.normUnits] using hnorm
  rw [hbase]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.v_pow, LocalFieldTheory.IsNonarchimedeanLocalField.v_zpow,
    v_inverseIntegerRingUniformizerFieldUnit]
  rw [mul_one]

theorem v_normUnits_integerUnit_mul_mapBase_inverseIntegerRingUniformizer_zpow
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [Algebra K L] [LocalFieldTheory.ValuativeExtension K L]
    (u : 𝒪[L]ˣ) (m : Int) :
    LocalFieldTheory.IsNonarchimedeanLocalField.v K
      (Additive.ofMul
        (LocalFieldTheory.normUnits K L
          (integerUnitsToFieldUnits L u *
            (mapBaseUnitsToExtensionUnits K L
              (inverseIntegerRingUniformizerFieldUnit K)) ^ m))) =
      (Module.finrank K L : Int) * m := by
  rw [map_mul]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.v_mul]
  rw [v_normUnits_integerUnitsToFieldUnits,
    v_normUnits_mapBase_inverseIntegerRingUniformizerFieldUnit_zpow]
  rw [zero_add]

theorem v_normUnits_unramifiedValuation
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [LocalFieldTheory.ValuativeExtension K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : Lˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.v K
      (Additive.ofMul (LocalFieldTheory.normUnits K L x)) =
      (Module.finrank K L : Int) *
        LocalFieldTheory.IsNonarchimedeanLocalField.v L (Additive.ofMul x) := by
  let ϖL : Lˣ :=
    mapBaseUnitsToExtensionUnits K L (inverseIntegerRingUniformizerFieldUnit K)
  have hGenerator : valuationMap L (Additive.ofMul ϖL) = 1 := by
    simpa [valuationMap_apply, ϖL] using
      v_mapBaseUnitsToExtensionUnits_inverseIntegerRingUniformizerFieldUnit_of_unramifiedValuation
        K L
  rcases exists_integerUnit_mul_uniformizer_zpow L ϖL hGenerator x with ⟨u, hdecomp⟩
  have hnorm :
      LocalFieldTheory.IsNonarchimedeanLocalField.v K
        (Additive.ofMul (LocalFieldTheory.normUnits K L x)) =
        LocalFieldTheory.IsNonarchimedeanLocalField.v K
          (Additive.ofMul
            (LocalFieldTheory.normUnits K L
              (integerUnitsToFieldUnits L u *
                ϖL ^ valuationMap L (Additive.ofMul x)))) := by
    exact congrArg
      (fun y : Lˣ =>
        LocalFieldTheory.IsNonarchimedeanLocalField.v K
          (Additive.ofMul (LocalFieldTheory.normUnits K L y)))
      hdecomp.symm
  rw [hnorm]
  simpa [ϖL, valuationMap_apply] using
    v_normUnits_integerUnit_mul_mapBase_inverseIntegerRingUniformizer_zpow
      K L u (valuationMap L (Additive.ofMul x))

theorem finrank_dvd_valuation_of_mem_normSubgroup_unramified
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [LocalFieldTheory.ValuativeExtension K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    {x : Kˣ} (hx : x ∈ localNormSubgroup K L) :
    (Module.finrank K L : Int) ∣ valuationMap K (Additive.ofMul x) := by
  rcases MonoidHom.mem_range.mp hx with ⟨y, hy⟩
  refine ⟨IsNonarchimedeanLocalField.v L (Additive.ofMul y), ?_⟩
  rw [← hy, valuationMap_apply]
  exact v_normUnits_unramifiedValuation K L y

theorem mem_normSubgroup_of_finrank_dvd_valuation_unramified_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    {x : Kˣ}
    (hdiv : (Module.finrank K L : Int) ∣ valuationMap K (Additive.ofMul x)) :
    x ∈ localNormSubgroup K L := by
  rcases valuationMap_uniformiser K with ⟨ϖ, hϖ⟩
  rcases exists_integerUnit_mul_uniformizer_zpow K ϖ hϖ x with ⟨u, hdecomp⟩
  rcases hdiv with ⟨m, hm⟩
  obtain ⟨uL, huL⟩ :=
    normIntegerUnits_surjective_unramified_of_isIntegralClosure K L u
  refine MonoidHom.mem_range.mpr ?_
  refine ⟨integerUnitsToFieldUnits L uL * mapBaseUnitsToExtensionUnits K L (ϖ ^ m), ?_⟩
  have hunitNorm :
      LocalFieldTheory.normUnits K L (integerUnitsToFieldUnits L uL) =
        integerUnitsToFieldUnits K u := by
    have hfield :
        LocalFieldTheory.normUnits K L (integerUnitsToFieldUnits L uL) =
          integerUnitsToFieldUnits K u := by
      rw [← normIntegerUnits_to_fieldUnits K L uL, huL]
    simpa [LocalFieldTheory.normUnits] using hfield
  have hbaseNorm :
      LocalFieldTheory.normUnits K L
          (mapBaseUnitsToExtensionUnits K L (ϖ ^ m)) =
        ϖ ^ valuationMap K (Additive.ofMul x) := by
    have hbase0 :
        LocalFieldTheory.normUnits K L
            (mapBaseUnitsToExtensionUnits K L (ϖ ^ m)) =
          (ϖ ^ m) ^ Module.finrank K L := by
      have hnorm := LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
        (K := K) (L := L) (ϖ ^ m)
      simpa [LocalFieldTheory.normUnits] using hnorm
    calc
      LocalFieldTheory.normUnits K L
          (mapBaseUnitsToExtensionUnits K L (ϖ ^ m))
          = (ϖ ^ m) ^ Module.finrank K L := hbase0
      _ = (ϖ ^ m) ^ (Module.finrank K L : Int) := by rw [zpow_natCast]
      _ = ϖ ^ (m * (Module.finrank K L : Int)) := by rw [← zpow_mul]
      _ = ϖ ^ valuationMap K (Additive.ofMul x) := by
            rw [hm]
            rw [mul_comm m (Module.finrank K L : Int)]
  calc
    LocalFieldTheory.normUnits K L
        (integerUnitsToFieldUnits L uL * mapBaseUnitsToExtensionUnits K L (ϖ ^ m))
        = LocalFieldTheory.normUnits K L (integerUnitsToFieldUnits L uL) *
            LocalFieldTheory.normUnits K L
              (mapBaseUnitsToExtensionUnits K L (ϖ ^ m)) := by
          rw [map_mul]
    _ = integerUnitsToFieldUnits K u * ϖ ^ valuationMap K (Additive.ofMul x) := by
          rw [hunitNorm, hbaseNorm]
    _ = x := hdecomp

theorem mem_normSubgroup_unramifiedValuation_iff_finrank_dvd_valuation_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : Kˣ) :
    x ∈ localNormSubgroup K L ↔
      (Module.finrank K L : Int) ∣ valuationMap K (Additive.ofMul x) := by
  constructor
  · exact finrank_dvd_valuation_of_mem_normSubgroup_unramified K L
  · exact mem_normSubgroup_of_finrank_dvd_valuation_unramified_of_isIntegralClosure K L

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.FiniteGeneration
section
noncomputable section

namespace KummerTheory

open scoped IsMulCommutative

section FiniteKummerGeneration

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def finiteKummerRootSet (n : ℕ+) : Set L :=
  {beta | beta ≠ 0 ∧
    ∃ a : Kˣ, beta ^ (n : ℕ) = algebraMap K L (a : K)}

theorem nthRootsOfUnityInBase_of_primitiveRoots
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    NthRootsOfUnityInBase (K := K) (L := L) n := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  intro u hu
  let eta : rootsOfUnity (n : ℕ) L := ⟨u, hu⟩
  let e : rootsOfUnity (n : ℕ) K ≃* rootsOfUnity (n : ℕ) L :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap K L).injective hmu
  refine ⟨(e.symm eta : rootsOfUnity (n : ℕ) K).1, ?_⟩
  apply Units.ext
  exact rootsOfUnityEquivOfPrimitiveRoots_symm_apply
    (algebraMap K L).injective hmu eta

theorem finiteKummerRootSet_adjoin_eq_top
    [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(L/K), sigma ^ (n : ℕ) = 1) :
    IntermediateField.adjoin K (finiteKummerRootSet (K := K) (L := L) n) = ⊤ := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hbase : NthRootsOfUnityInBase (K := K) (L := L) n :=
    nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := L) n hmu
  let hfixed : ∀ sigma : Gal(L/K), ∀ u : Lˣ,
      u ^ (n : ℕ) = 1 → sigma • u = u :=
    nthRootsOfUnity_fixed (K := K) (L := L) n hbase
  let E : IntermediateField K L :=
    IntermediateField.adjoin K (finiteKummerRootSet (K := K) (L := L) n)
  apply IsGalois.intermediateFieldEquivSubgroup.injective
  rw [map_top, eq_top_iff]
  intro sigma hsigma
  have hsigma_eq_one : sigma = 1 := by
    by_contra hsigma_ne
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    obtain ⟨zeta, hzeta⟩ := hmu
    have hzeta_primitive : IsPrimitiveRoot zeta (n : ℕ) :=
      (mem_primitiveRoots n.pos).1 hzeta
    let : HasEnoughRootsOfUnity K (n : ℕ) :=
      { prim := ⟨zeta, hzeta_primitive⟩
        cyc := rootsOfUnity.isCyclic K (n : ℕ) }
    have hexponent_dvd : Monoid.exponent Gal(L/K) ∣ (n : ℕ) :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun tau => by
        simpa only using hexponent tau)
    let : HasEnoughRootsOfUnity K (Monoid.exponent Gal(L/K)) :=
      HasEnoughRootsOfUnity.of_dvd K hexponent_dvd
    obtain ⟨phi, hphi⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(L/K) K hsigma_ne
    let chi : Gal(L/K) →* nthRootsSubgroup L (n : ℕ) :=
      { toFun := fun tau =>
          ⟨Units.map (algebraMap K L).toMonoidHom (phi tau), by
            calc
              (Units.map (algebraMap K L).toMonoidHom (phi tau)) ^ (n : ℕ) =
                  Units.map (algebraMap K L).toMonoidHom ((phi tau) ^ (n : ℕ)) :=
                (map_pow (Units.map (algebraMap K L).toMonoidHom)
                  (phi tau) (n : ℕ)).symm
              _ = Units.map (algebraMap K L).toMonoidHom (phi (tau ^ (n : ℕ))) := by
                exact congrArg (Units.map (algebraMap K L).toMonoidHom)
                  (map_pow phi tau (n : ℕ)).symm
              _ = 1 := by rw [hexponent tau, map_one, map_one]⟩
        map_one' := by
          apply Subtype.ext
          simp
        map_mul' := by
          intro sigma tau
          apply Subtype.ext
          simp }
    have hchi_sigma : chi sigma ≠ 1 := by
      intro hchi
      have hmap : Units.map (algebraMap K L).toMonoidHom (phi sigma) = 1 := by
        simpa [chi] using congrArg Subtype.val hchi
      apply hphi
      apply (Units.map_injective (f := (algebraMap K L).toMonoidHom)
        (algebraMap K L).injective)
      simpa using hmap
    obtain ⟨q, hq⟩ :=
      finiteKummerQuotientCharacter_surjective (K := K) (L := L) n hbase chi
    obtain ⟨delta, rfl⟩ := D.radicalQuotientMk_surjective q
    have hroot_mem : (D.root delta : L) ∈
        finiteKummerRootSet (K := K) (L := L) n := by
      refine ⟨(D.root delta).ne_zero, delta.1, ?_⟩
      exact congrArg Units.val (D.root_pow_eq_map delta)
    have hroot_fixed_val : sigma (D.root delta : L) = D.root delta :=
      hsigma ⟨D.root delta,
        IntermediateField.subset_adjoin K
          (finiteKummerRootSet (K := K) (L := L) n) hroot_mem⟩
    have hroot_fixed : sigma • D.root delta = D.root delta := by
      apply Units.ext
      exact hroot_fixed_val
    have hkummer_sigma : D.kummerCharacterWithoutSection hfixed delta sigma = 1 := by
      apply Subtype.ext
      change D.rootCharacter delta hfixed sigma = 1
      rw [D.rootCharacter_apply]
      change rootQuotient (K := K) (L := L) (D.root delta) sigma = 1
      exact (rootQuotient_eq_one_iff (K := K) (L := L) (D.root delta) sigma).2
        hroot_fixed
    have hchi_eq : D.kummerCharacterWithoutSection hfixed delta = chi := by
      rw [← D.quotientKummerCharacterWithoutSection_mk delta hfixed]
      exact hq
    apply hchi_sigma
    rw [← hchi_eq]
    exact hkummer_sigma
  rw [hsigma_eq_one]
  exact one_mem _

end FiniteKummerGeneration

end KummerTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldNormResidueNaturality
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]

def abstractFixedFieldUnitsInclusion
    (K K' : ClosedSubgroup (Gal(Ω / k)))
    (hK'K : K'.toSubgroup ≤ K.toSubgroup) :
    Additive (abstractFixedField k Ω K)ˣ →+
      Additive (abstractFixedField k Ω K')ˣ :=
  MonoidHom.toAdditive
    (Units.map
      (IntermediateField.inclusion
        (abstractFixedField_le k Ω hK'K)).toRingHom)

omit [IsGalois k Ω] in

theorem abstractFixedFieldUnitsEquiv_inclusion
    (K K' : ClosedSubgroup (Gal(Ω / k)))
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (x : Additive (abstractFixedField k Ω K)ˣ) :
    abstractFixedFieldUnitsEquivGaloisFixed k Ω K'
        (abstractFixedFieldUnitsInclusion k Ω K K' hK'K x) =
      fixedFieldInclusion (galoisAmbientUnitsRep k Ω)
        K K' hK'K
        (abstractFixedFieldUnitsEquivGaloisFixed k Ω K x) := by
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  rfl

noncomputable def abstractFixedFieldNormResidueSymbol
    (D : DegreeData (Gal(Ω / k)))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep k Ω))
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    Additive (abstractFixedField k Ω K)ˣ →+
      Additive (Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK /
          abstractFixedField k Ω K)) := by
  let KF : FiniteAbstractField (Gal(Ω / k)) :=
    ⟨K, hKabsolute⟩
  let E : FiniteGaloisSubextension KF.field :=
    ⟨L, hLK, hnormal, hfinite⟩
  exact
    (MulEquiv.toAdditive
      (abstractExtensionQuotientEquivGaloisGroup
        k Ω K L hLK hnormal).abelianizationCongr).toAddMonoidHom.comp
      ((D.normResidueSymbol (galoisAmbientUnitsRep k Ω)
        v hcf KF E).toAddMonoidHom.comp
        ((finiteNormClassHom (galoisAmbientUnitsRep k Ω)
          K L hLK).comp
          (abstractFixedFieldUnitsEquivGaloisFixed
            k Ω K).toAddMonoidHom))

def abstractFixedFieldNormUnits
    (K K' : ClosedSubgroup (Gal(Ω / k)))
    (hK'K : K'.toSubgroup ≤ K.toSubgroup) :
    Additive (abstractRelativeFixedField k Ω hK'K)ˣ →+
      Additive (abstractFixedField k Ω K)ˣ :=
  MonoidHom.toAdditive
    (normUnits (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hK'K))

noncomputable def abstractFixedFieldAbelianizedRestriction
    (K K' L L' : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal] :
    Additive (Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hL'K' /
          abstractFixedField k Ω K')) →+
      Additive (Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK /
          abstractFixedField k Ω K)) :=
  MonoidHom.toAdditive
    ((abstractExtensionQuotientEquivGaloisGroup
      k Ω K L hLK hLnormal).abelianizationCongr.toMonoidHom.comp
      ((normResidueNaturalityAbelianizedRestriction K K' L L'
        hLK hL'K' hK'K hL'L).comp
        (abstractExtensionQuotientEquivGaloisGroup
          k Ω K' L' hL'K'
          hL'normal).abelianizationCongr.symm.toMonoidHom))

theorem abstractFixedFieldAbelianizedRestriction_on_representative
    (K K' L L' : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal]
    (σ : K'.toSubgroup) :
    let q := abstractExtensionQuotientEquivGaloisGroup
      k Ω K L hLK hLnormal
    let q' := abstractExtensionQuotientEquivGaloisGroup
      k Ω K' L' hL'K' hL'normal
    abstractFixedFieldAbelianizedRestriction
        k Ω K K' L L' hLK hL'K' hK'K hL'L
        (Additive.ofMul
          (q'.abelianizationCongr
            (Group.Abelianization.of (QuotientGroup.mk σ)))) =
      Additive.ofMul
        (q.abelianizationCongr
          (Group.Abelianization.of
            (QuotientGroup.mk (Subgroup.inclusion hK'K σ)))) := by
  dsimp only
  let q := abstractExtensionQuotientEquivGaloisGroup
    k Ω K L hLK hLnormal
  let q' := abstractExtensionQuotientEquivGaloisGroup
    k Ω K' L' hL'K' hL'normal
  change Additive.ofMul
      (q.abelianizationCongr
        (normResidueNaturalityAbelianizedRestriction K K' L L'
          hLK hL'K' hK'K hL'L
          (q'.abelianizationCongr.symm
            (q'.abelianizationCongr
              (Group.Abelianization.of (QuotientGroup.mk σ)))))) = _
  rw [q'.abelianizationCongr.symm_apply_apply]
  rw [normResidueNaturalityAbelianizedRestriction_of_mk]

theorem abstractFixedFieldNormResidueSymbol_norm_restriction
    [IsSepClosed Ω]
    (D : DegreeData (Gal(Ω / k)))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep k Ω))
    (K K' L L' : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal]
    [hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hL'K'finite : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    [hK'Kfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K K' hK'K)]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    letI : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K'
          (le_baseField K')) :=
      relativeTowerQuotientFinite (baseField (Gal(Ω / k))) K K' hK'K
        (le_baseField K)
    (abstractFixedFieldAbelianizedRestriction
        k Ω K K' L L' hLK hL'K' hK'K hL'L).comp
      (abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K' L' hL'K') =
      (abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K L hLK).comp
        (abstractFixedFieldNormUnits k Ω K K' hK'K) := by
  let : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) K'
        (le_baseField K')) :=
    relativeTowerQuotientFinite (baseField (Gal(Ω / k))) K K' hK'K
      (le_baseField K)
  let KF : FiniteAbstractField (Gal(Ω / k)) :=
    ⟨K, hKabsolute⟩
  let K'F : FiniteAbstractField (Gal(Ω / k)) :=
    ⟨K', inferInstance⟩
  let T : FiniteAbstractFieldExtension (Gal(Ω / k)) :=
    { field := K'F
      base := KF
      below := hK'K
      finiteQuotient := hK'Kfinite }
  apply AddMonoidHom.ext
  intro x
  have h := DFunLike.congr_fun
    (D.normResidueNaturality_norm_restriction
      (galoisAmbientUnitsRep k Ω) v hcf
      T L L' hLK hL'K' hL'L)
    (finiteNormClass (galoisAmbientUnitsRep k Ω) K' L' hL'K'
      (abstractFixedFieldUnitsEquivGaloisFixed k Ω K' x))
  dsimp only [T, KF, K'F] at h
  let q := abstractExtensionQuotientEquivGaloisGroup
    k Ω K L hLK hLnormal
  let q' := abstractExtensionQuotientEquivGaloisGroup
    k Ω K' L' hL'K' hL'normal
  let E : FiniteGaloisSubextension KF.field :=
    ⟨L, hLK, hLnormal, hLKfinite⟩
  let E' : FiniteGaloisSubextension K'F.field :=
    ⟨L', hL'K', hL'normal, hL'K'finite⟩
  change Additive.ofMul
      (q.abelianizationCongr
        (normResidueNaturalityAbelianizedRestriction K K' L L'
          hLK hL'K' hK'K hL'L
          (q'.abelianizationCongr.symm
            (q'.abelianizationCongr
              (Additive.toMul
                (D.normResidueSymbol
                  (galoisAmbientUnitsRep k Ω) v hcf K'F E'
                  (finiteNormClass (galoisAmbientUnitsRep k Ω) K' L' hL'K'
                    (abstractFixedFieldUnitsEquivGaloisFixed
                      k Ω K' x)))))))) =
    Additive.ofMul
      (q.abelianizationCongr
        (Additive.toMul
          (D.normResidueSymbol
            (galoisAmbientUnitsRep k Ω) v hcf KF E
            (finiteNormClass (galoisAmbientUnitsRep k Ω) K L hLK
              (abstractFixedFieldUnitsEquivGaloisFixed k Ω K
                (abstractFixedFieldNormUnits
                  k Ω K K' hK'K x))))))
  apply Additive.toMul.injective
  change q.abelianizationCongr _ = q.abelianizationCongr _
  rw [q.abelianizationCongr.apply_eq_iff_eq]
  rw [q'.abelianizationCongr.symm_apply_apply]
  change _ =
    D.normResidueSymbol
      (galoisAmbientUnitsRep k Ω) v hcf KF E
        (finiteReciprocityNaturalityNormMap
          (galoisAmbientUnitsRep k Ω) K K' L L'
          hLK hL'K' hK'K hL'L
          (finiteNormClass (galoisAmbientUnitsRep k Ω) K' L' hL'K'
            (abstractFixedFieldUnitsEquivGaloisFixed k Ω K' x))) at h
  rw [finiteReciprocityNaturalityNormMap_finiteNormClass] at h
  have hxFixed :
      abstractFixedFieldUnitsEquivGaloisFixed k Ω K' x =
        abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K K' hK'K
            (Additive.ofMul (Additive.toMul x)) := by
    rfl
  rw [hxFixed] at h
  rw [relativeNorm_abstractFixedFieldUnit_eq_normUnits
    k Ω K K' hK'K (Additive.toMul x)] at h
  exact congrArg Additive.toMul h

noncomputable def abstractFixedFieldAbelianizedTransfer
    (K K' L : ClosedSubgroup (Gal(Ω / k)))
    (hLK' : L.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal :
      (extensionSubgroup K L (hLK'.trans hK'K)).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸
        extensionSubgroup K L (hLK'.trans hK'K))] :
    letI : (extensionSubgroup K' L hLK').Normal :=
      transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
    letI : Finite
        (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
      FiniteGaloisSubextension.finite_extension_over_intermediate
        (hLK'.trans hK'K) hK'K hLK'
    Additive (Group.Abelianization
        Gal(abstractRelativeFixedField k Ω (hLK'.trans hK'K) /
          abstractFixedField k Ω K)) →+
      Additive (Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK' /
          abstractFixedField k Ω K')) := by
  letI : (extensionSubgroup K' L hLK').Normal :=
    transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
  letI : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
    FiniteGaloisSubextension.finite_extension_over_intermediate
      (hLK'.trans hK'K) hK'K hLK'
  exact MonoidHom.toAdditive
    ((abstractExtensionQuotientEquivGaloisGroup
      k Ω K' L hLK' inferInstance).abelianizationCongr.toMonoidHom.comp
      ((transferNormNaturalityTransfer K K' L hLK' hK'K).comp
        (abstractExtensionQuotientEquivGaloisGroup
          k Ω K L (hLK'.trans hK'K)
          hLnormal).abelianizationCongr.symm.toMonoidHom))

theorem abstractFixedFieldNormResidueSymbol_transfer_inclusion
    (D : DegreeData (Gal(Ω / k)))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep k Ω))
    (K K' L : ClosedSubgroup (Gal(Ω / k)))
    (hLK' : L.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal :
      (extensionSubgroup K L (hLK'.trans hK'K)).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸
        extensionSubgroup K L (hLK'.trans hK'K))]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    letI : (extensionSubgroup K' L hLK').Normal :=
      transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
    letI : Finite
        (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
      FiniteGaloisSubextension.finite_extension_over_intermediate
        (hLK'.trans hK'K) hK'K hLK'
    letI : Finite
        (K.toSubgroup ⧸ extensionSubgroup K K' hK'K) :=
      FiniteGaloisSubextension.finite_intermediate_extension
        (hLK'.trans hK'K) hLK' hK'K
    letI : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K'
          (le_baseField K')) :=
      relativeTowerQuotientFinite (baseField (Gal(Ω / k))) K K' hK'K
        (le_baseField K)
    (abstractFixedFieldAbelianizedTransfer
        k Ω K K' L hLK' hK'K).comp
      (abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K L (hLK'.trans hK'K)) =
      (abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K' L hLK').comp
        (abstractFixedFieldUnitsInclusion k Ω K K' hK'K) := by
  let : (extensionSubgroup K' L hLK').Normal :=
    transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
  let : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
    FiniteGaloisSubextension.finite_extension_over_intermediate
      (hLK'.trans hK'K) hK'K hLK'
  let : Finite
      (K.toSubgroup ⧸ extensionSubgroup K K' hK'K) :=
    FiniteGaloisSubextension.finite_intermediate_extension
      (hLK'.trans hK'K) hLK' hK'K
  let : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) K'
        (le_baseField K')) :=
    relativeTowerQuotientFinite (baseField (Gal(Ω / k))) K K' hK'K
      (le_baseField K)
  let KF : FiniteAbstractField (Gal(Ω / k)) :=
    ⟨K, hKabsolute⟩
  let K'F : FiniteAbstractField (Gal(Ω / k)) :=
    ⟨K', inferInstance⟩
  let T : FiniteAbstractFieldExtension (Gal(Ω / k)) :=
    { field := K'F
      base := KF
      below := hK'K
      finiteQuotient := inferInstance }
  apply AddMonoidHom.ext
  intro x
  have h := DFunLike.congr_fun
    (D.normResidueNaturality_transfer_inclusion
      (galoisAmbientUnitsRep k Ω) v hcf
      T L hLK')
    (finiteNormClass (galoisAmbientUnitsRep k Ω)
      K L (hLK'.trans hK'K)
      (abstractFixedFieldUnitsEquivGaloisFixed k Ω K x))
  dsimp only [T, KF, K'F] at h
  let q := abstractExtensionQuotientEquivGaloisGroup
    k Ω K L (hLK'.trans hK'K) hLnormal
  let q' := abstractExtensionQuotientEquivGaloisGroup
    k Ω K' L hLK' (inferInstance :
      (extensionSubgroup K' L hLK').Normal)
  let E : FiniteGaloisSubextension KF.field :=
    ⟨L, hLK'.trans hK'K, hLnormal, hLfinite⟩
  let E' : FiniteGaloisSubextension K'F.field :=
    ⟨L, hLK', inferInstance, inferInstance⟩
  change Additive.ofMul
      (q'.abelianizationCongr
        (transferNormNaturalityTransfer K K' L hLK' hK'K
          (q.abelianizationCongr.symm
            (q.abelianizationCongr
              (Additive.toMul
                (D.normResidueSymbol
                  (galoisAmbientUnitsRep k Ω) v hcf KF E
                  (finiteNormClass (galoisAmbientUnitsRep k Ω)
                    K L (hLK'.trans hK'K)
                    (abstractFixedFieldUnitsEquivGaloisFixed
                      k Ω K x)))))))) =
    Additive.ofMul
      (q'.abelianizationCongr
        (Additive.toMul
          (D.normResidueSymbol
            (galoisAmbientUnitsRep k Ω) v hcf K'F E'
            (finiteNormClass (galoisAmbientUnitsRep k Ω) K' L hLK'
              (abstractFixedFieldUnitsEquivGaloisFixed k Ω K'
                (abstractFixedFieldUnitsInclusion
                  k Ω K K' hK'K x))))))
  apply Additive.toMul.injective
  change q'.abelianizationCongr _ = q'.abelianizationCongr _
  rw [q'.abelianizationCongr.apply_eq_iff_eq]
  rw [q.abelianizationCongr.symm_apply_apply]
  change _ =
    D.normResidueSymbol
      (galoisAmbientUnitsRep k Ω) v hcf K'F E'
        (transferNormNaturalityNormQuotientInclusion
          (galoisAmbientUnitsRep k Ω) K K' L hLK' hK'K
          (finiteNormClass (galoisAmbientUnitsRep k Ω)
            K L (hLK'.trans hK'K)
            (abstractFixedFieldUnitsEquivGaloisFixed k Ω K x))) at h
  rw [transferNormNaturality_normQuotientInclusion_finiteNormClass] at h
  rw [← abstractFixedFieldUnitsEquiv_inclusion k Ω K K' hK'K x] at h
  exact congrArg Additive.toMul h

open scoped ValuativeRel

structure LocalFixedFieldNormRestrictionSquare
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] where

  lowerBase : ClosedSubgroup (Gal(SeparableClosure k / k))

  upperBase : ClosedSubgroup (Gal(SeparableClosure k / k))

  lowerTop : ClosedSubgroup (Gal(SeparableClosure k / k))

  upperTop : ClosedSubgroup (Gal(SeparableClosure k / k))

  lowerTop_le_lowerBase : lowerTop.toSubgroup ≤ lowerBase.toSubgroup

  upperTop_le_upperBase : upperTop.toSubgroup ≤ upperBase.toSubgroup

  upperBase_le_lowerBase : upperBase.toSubgroup ≤ lowerBase.toSubgroup

  upperTop_le_lowerTop : upperTop.toSubgroup ≤ lowerTop.toSubgroup

  lowerNormal :
    (extensionSubgroup lowerBase lowerTop lowerTop_le_lowerBase).Normal

  upperNormal :
    (extensionSubgroup upperBase upperTop upperTop_le_upperBase).Normal

  lowerFinite :
    Finite (lowerBase.toSubgroup ⧸
      extensionSubgroup lowerBase lowerTop lowerTop_le_lowerBase)

  upperFinite :
    Finite (upperBase.toSubgroup ⧸
      extensionSubgroup upperBase upperTop upperTop_le_upperBase)

  baseFinite :
    Finite (lowerBase.toSubgroup ⧸
      extensionSubgroup lowerBase upperBase upperBase_le_lowerBase)

  lowerAbsoluteFinite :
    Finite
      ((baseField (Gal(SeparableClosure k / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(SeparableClosure k / k)))
          lowerBase (le_baseField lowerBase))

namespace LocalFixedFieldNormRestrictionSquare

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

theorem upperAbsoluteFinite
    (T : LocalFixedFieldNormRestrictionSquare k) :
    Finite
      ((baseField (Gal(SeparableClosure k / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(SeparableClosure k / k)))
          T.upperBase (le_baseField T.upperBase)) := by
  let := T.lowerAbsoluteFinite
  let := T.baseFinite
  exact
    relativeTowerQuotientFinite
      (baseField (Gal(SeparableClosure k / k)))
      T.lowerBase T.upperBase T.upperBase_le_lowerBase
      (le_baseField T.lowerBase)

noncomputable def lowerNormResidueSymbol
    (T : LocalFixedFieldNormRestrictionSquare k) :
    Additive (abstractFixedField k (SeparableClosure k) T.lowerBase)ˣ →+
      Additive (Group.Abelianization
        ((abstractRelativeFixedField k (SeparableClosure k) T.lowerTop_le_lowerBase) ≃ₐ[
          abstractFixedField k (SeparableClosure k) T.lowerBase]
            (abstractRelativeFixedField k (SeparableClosure k) T.lowerTop_le_lowerBase))) := by
  letI : (extensionSubgroup T.lowerBase T.lowerTop T.lowerTop_le_lowerBase).Normal :=
    T.lowerNormal
  letI : Finite (T.lowerBase.toSubgroup ⧸
      extensionSubgroup T.lowerBase T.lowerTop T.lowerTop_le_lowerBase) := T.lowerFinite
  letI : Finite ((baseField (Gal(SeparableClosure k / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(SeparableClosure k / k)))
        T.lowerBase (le_baseField T.lowerBase)) := T.lowerAbsoluteFinite
  exact
    abstractFixedFieldNormResidueSymbol k (SeparableClosure k)
      (localResidueDatum k) (localHenselianValuation k)
      (separableClosureUnits_isClassFormation k)
      T.lowerBase T.lowerTop T.lowerTop_le_lowerBase

noncomputable def upperNormResidueSymbol
    (T : LocalFixedFieldNormRestrictionSquare k) :
    Additive (abstractFixedField k (SeparableClosure k) T.upperBase)ˣ →+
      Additive (Group.Abelianization
        ((abstractRelativeFixedField k (SeparableClosure k) T.upperTop_le_upperBase) ≃ₐ[
          abstractFixedField k (SeparableClosure k) T.upperBase]
            (abstractRelativeFixedField k (SeparableClosure k) T.upperTop_le_upperBase))) := by
  letI : (extensionSubgroup T.upperBase T.upperTop T.upperTop_le_upperBase).Normal :=
    T.upperNormal
  letI : Finite (T.upperBase.toSubgroup ⧸
      extensionSubgroup T.upperBase T.upperTop T.upperTop_le_upperBase) := T.upperFinite
  letI : Finite ((baseField (Gal(SeparableClosure k / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(SeparableClosure k / k)))
        T.upperBase (le_baseField T.upperBase)) := upperAbsoluteFinite T
  exact
    abstractFixedFieldNormResidueSymbol k (SeparableClosure k)
      (localResidueDatum k) (localHenselianValuation k)
      (separableClosureUnits_isClassFormation k)
      T.upperBase T.upperTop T.upperTop_le_upperBase

noncomputable def normUnits
    (T : LocalFixedFieldNormRestrictionSquare k) :=
  abstractFixedFieldNormUnits k (SeparableClosure k)
    T.lowerBase T.upperBase T.upperBase_le_lowerBase

noncomputable def abelianizedRestriction
    (T : LocalFixedFieldNormRestrictionSquare k) :
    Additive (Group.Abelianization
      ((abstractRelativeFixedField k (SeparableClosure k) T.upperTop_le_upperBase) ≃ₐ[
        abstractFixedField k (SeparableClosure k) T.upperBase]
          (abstractRelativeFixedField k (SeparableClosure k) T.upperTop_le_upperBase))) →+
      Additive (Group.Abelianization
        ((abstractRelativeFixedField k (SeparableClosure k) T.lowerTop_le_lowerBase) ≃ₐ[
          abstractFixedField k (SeparableClosure k) T.lowerBase]
            (abstractRelativeFixedField k (SeparableClosure k) T.lowerTop_le_lowerBase))) := by
  letI : (extensionSubgroup T.lowerBase T.lowerTop T.lowerTop_le_lowerBase).Normal :=
    T.lowerNormal
  letI : (extensionSubgroup T.upperBase T.upperTop T.upperTop_le_upperBase).Normal :=
    T.upperNormal
  exact
    abstractFixedFieldAbelianizedRestriction k (SeparableClosure k)
      T.lowerBase T.upperBase T.lowerTop T.upperTop
      T.lowerTop_le_lowerBase T.upperTop_le_upperBase
      T.upperBase_le_lowerBase T.upperTop_le_lowerTop

theorem norm_restriction_commutes
    (T : LocalFixedFieldNormRestrictionSquare k) :
    (abelianizedRestriction T).comp (upperNormResidueSymbol T) =
      (lowerNormResidueSymbol T).comp (normUnits T) := by
  let := T.lowerNormal
  let := T.upperNormal
  let := T.lowerFinite
  let := T.upperFinite
  let := T.baseFinite
  let := T.lowerAbsoluteFinite
  let := upperAbsoluteFinite T
  simpa [abelianizedRestriction, upperNormResidueSymbol,
    lowerNormResidueSymbol, normUnits] using
    (abstractFixedFieldNormResidueSymbol_norm_restriction
      k (SeparableClosure k)
      (localResidueDatum k) (localHenselianValuation k)
      (separableClosureUnits_isClassFormation k)
      T.lowerBase T.upperBase T.lowerTop T.upperTop
      T.lowerTop_le_lowerBase T.upperTop_le_upperBase
      T.upperBase_le_lowerBase T.upperTop_le_lowerTop)

end LocalFixedFieldNormRestrictionSquare

structure LocalFixedFieldTransferTower
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] where

  base : ClosedSubgroup (Gal(SeparableClosure k / k))

  intermediate : ClosedSubgroup (Gal(SeparableClosure k / k))

  top : ClosedSubgroup (Gal(SeparableClosure k / k))

  top_le_intermediate : top.toSubgroup ≤ intermediate.toSubgroup

  intermediate_le_base : intermediate.toSubgroup ≤ base.toSubgroup

  totalNormal :
    (extensionSubgroup base top
      (top_le_intermediate.trans intermediate_le_base)).Normal

  totalFinite :
    Finite (base.toSubgroup ⧸
      extensionSubgroup base top
        (top_le_intermediate.trans intermediate_le_base))

  baseAbsoluteFinite :
    Finite
      ((baseField (Gal(SeparableClosure k / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(SeparableClosure k / k)))
          base (le_baseField base))

namespace LocalFixedFieldTransferTower

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

theorem intermediateNormal (T : LocalFixedFieldTransferTower k) :
    (extensionSubgroup T.intermediate T.top
      T.top_le_intermediate).Normal := by
  let := T.totalNormal
  exact
    transferNormNaturality_intermediateExtension_normal
      T.base T.intermediate T.top
      T.top_le_intermediate T.intermediate_le_base

theorem intermediateFinite (T : LocalFixedFieldTransferTower k) :
    Finite (T.intermediate.toSubgroup ⧸
      extensionSubgroup T.intermediate T.top
        T.top_le_intermediate) := by
  let := T.totalNormal
  let := T.totalFinite
  exact
    FiniteGaloisSubextension.finite_extension_over_intermediate
      (T.top_le_intermediate.trans T.intermediate_le_base)
      T.intermediate_le_base T.top_le_intermediate

theorem baseIntermediateFinite
    (T : LocalFixedFieldTransferTower k) :
    Finite (T.base.toSubgroup ⧸
      extensionSubgroup T.base T.intermediate
        T.intermediate_le_base) := by
  let := T.totalNormal
  let := T.totalFinite
  exact
    FiniteGaloisSubextension.finite_intermediate_extension
      (T.top_le_intermediate.trans T.intermediate_le_base)
      T.top_le_intermediate T.intermediate_le_base

theorem intermediateAbsoluteFinite
    (T : LocalFixedFieldTransferTower k) :
    Finite
      ((baseField (Gal(SeparableClosure k / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(SeparableClosure k / k)))
          T.intermediate (le_baseField T.intermediate)) := by
  let := T.baseAbsoluteFinite
  let := baseIntermediateFinite T
  exact
    relativeTowerQuotientFinite
      (baseField (Gal(SeparableClosure k / k)))
      T.base T.intermediate T.intermediate_le_base
      (le_baseField T.base)

noncomputable def baseNormResidueSymbol
    (T : LocalFixedFieldTransferTower k) :
    Additive (abstractFixedField k (SeparableClosure k) T.base)ˣ →+
      Additive (Group.Abelianization
        ((abstractRelativeFixedField k (SeparableClosure k)
            (T.top_le_intermediate.trans T.intermediate_le_base)) ≃ₐ[
          abstractFixedField k (SeparableClosure k) T.base]
            (abstractRelativeFixedField k (SeparableClosure k)
              (T.top_le_intermediate.trans T.intermediate_le_base)))) := by
  letI := T.totalNormal
  letI := T.totalFinite
  letI := T.baseAbsoluteFinite
  exact
    abstractFixedFieldNormResidueSymbol k (SeparableClosure k)
      (localResidueDatum k) (localHenselianValuation k)
      (separableClosureUnits_isClassFormation k)
      T.base T.top
      (T.top_le_intermediate.trans T.intermediate_le_base)

noncomputable def intermediateNormResidueSymbol
    (T : LocalFixedFieldTransferTower k) :
    Additive (abstractFixedField k (SeparableClosure k) T.intermediate)ˣ →+
      Additive (Group.Abelianization
        ((abstractRelativeFixedField k (SeparableClosure k) T.top_le_intermediate) ≃ₐ[
          abstractFixedField k (SeparableClosure k) T.intermediate]
            (abstractRelativeFixedField k (SeparableClosure k) T.top_le_intermediate))) := by
  letI := intermediateNormal T
  letI := intermediateFinite T
  letI := intermediateAbsoluteFinite T
  exact
    abstractFixedFieldNormResidueSymbol k (SeparableClosure k)
      (localResidueDatum k) (localHenselianValuation k)
      (separableClosureUnits_isClassFormation k)
      T.intermediate T.top T.top_le_intermediate

noncomputable def unitsInclusion
    (T : LocalFixedFieldTransferTower k) :=
  abstractFixedFieldUnitsInclusion k (SeparableClosure k)
    T.base T.intermediate T.intermediate_le_base

noncomputable def abelianizedTransfer
    (T : LocalFixedFieldTransferTower k) :
    Additive (Group.Abelianization
      ((abstractRelativeFixedField k (SeparableClosure k)
          (T.top_le_intermediate.trans T.intermediate_le_base)) ≃ₐ[
        abstractFixedField k (SeparableClosure k) T.base]
          (abstractRelativeFixedField k (SeparableClosure k)
            (T.top_le_intermediate.trans T.intermediate_le_base)))) →+
      Additive (Group.Abelianization
        ((abstractRelativeFixedField k (SeparableClosure k) T.top_le_intermediate) ≃ₐ[
          abstractFixedField k (SeparableClosure k) T.intermediate]
            (abstractRelativeFixedField k (SeparableClosure k) T.top_le_intermediate))) := by
  letI := T.totalNormal
  letI := T.totalFinite
  exact
    abstractFixedFieldAbelianizedTransfer k (SeparableClosure k)
      T.base T.intermediate T.top
      T.top_le_intermediate T.intermediate_le_base

theorem transfer_inclusion_commutes
    (T : LocalFixedFieldTransferTower k) :
    (abelianizedTransfer T).comp (baseNormResidueSymbol T) =
      (intermediateNormResidueSymbol T).comp (unitsInclusion T) := by
  let := T.totalNormal
  let := T.totalFinite
  let := T.baseAbsoluteFinite
  let := intermediateNormal T
  let := intermediateFinite T
  let := baseIntermediateFinite T
  let := intermediateAbsoluteFinite T
  simpa [abelianizedTransfer, baseNormResidueSymbol,
    intermediateNormResidueSymbol, unitsInclusion] using
    (abstractFixedFieldNormResidueSymbol_transfer_inclusion
      k (SeparableClosure k)
      (localResidueDatum k) (localHenselianValuation k)
      (separableClosureUnits_isClassFormation k)
      T.base T.intermediate T.top
      T.top_le_intermediate T.intermediate_le_base)

end LocalFixedFieldTransferTower

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.Cohomology
section
noncomputable section

universe u

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open CyclicCohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand

abbrev galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (n : Nat) :
    MulDistribMulAction Gal(L / K) (principalUnits L n) where
  smul sigma a := galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n sigma a
  one_smul := by
    intro a
    change galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n 1 a = a
    exact congrArg (fun e : principalUnits L n ≃* principalUnits L n => e a)
      (map_one (galoisGroupPrincipalUnitsMapEquivHomOfIsIntegralClosure K L n))
  mul_smul := by
    intro sigma tau a
    change galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n (sigma * tau) a =
      galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n sigma
        (galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n tau a)
    exact congrArg (fun e : principalUnits L n ≃* principalUnits L n => e a)
      (map_mul (galoisGroupPrincipalUnitsMapEquivHomOfIsIntegralClosure K L n) sigma tau)
  smul_mul := by
    intro sigma a b
    exact map_mul (galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n sigma) a b
  smul_one := by
    intro sigma
    exact map_one (galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n sigma)

@[simp]
theorem galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure_smul
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (n : Nat)
    (sigma : Gal(L / K)) (a : principalUnits L n) :
    letI := galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
    sigma • a = galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n sigma a :=
  rfl

private def principalUnitsIntegerUnitsInclusion
    (L : Type u) [Field L] [ValuativeRel L] (n : Nat) :
    principalUnits L n →* 𝒪[L]ˣ :=
  (principalUnits L n).subtype

private def integerUnitsPrincipalUnitsQuotientMap
    (L : Type u) [Field L] [ValuativeRel L] (n : Nat) :
    𝒪[L]ˣ →* IntegerUnitsModPrincipalUnitsAtLevel L n :=
  integerUnitsModPrincipalUnitsAtLevelMk L n

private theorem principalUnitsIntegerUnits_shortExact
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (n : Nat) :
    letI := galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupIntegerUnitsModPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
    (∀ (sigma : Gal(L / K)) (a : principalUnits L n),
        principalUnitsIntegerUnitsInclusion L n (sigma • a) =
          sigma • principalUnitsIntegerUnitsInclusion L n a) ∧
      (∀ (sigma : Gal(L / K)) (a : 𝒪[L]ˣ),
        integerUnitsPrincipalUnitsQuotientMap L n (sigma • a) =
          sigma • integerUnitsPrincipalUnitsQuotientMap L n a) ∧
      (∀ a : 𝒪[L]ˣ, integerUnitsPrincipalUnitsQuotientMap L n a = 1 ↔
        ∃ v : principalUnits L n,
          principalUnitsIntegerUnitsInclusion L n v = a) ∧
      Function.Injective (principalUnitsIntegerUnitsInclusion L n) ∧
      Function.Surjective (integerUnitsPrincipalUnitsQuotientMap L n) := by
  let := galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupIntegerUnitsModPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
  refine ⟨?_, ?_, ?_, (principalUnits L n).subtype_injective,
    integerUnitsModPrincipalUnitsAtLevelMk_surjective L n⟩
  · intro sigma a
    rfl
  · intro sigma a
    rw [integerUnitsPrincipalUnitsQuotientMap,
      galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure_smul,
      galoisGroupIntegerUnitsModPrincipalUnitsMulDistribMulActionOfIsIntegralClosure_smul,
      galoisGroupIntegerUnitsModPrincipalUnitsMapEquivOfIsIntegralClosure_mk]
  · intro a
    constructor
    · intro ha
      have ha' : a ∈ principalUnits L n := by
        exact (integerUnitsModPrincipalUnitsAtLevelMk_eq_one_iff L n a).1 ha
      exact ⟨⟨a, ha'⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact (integerUnitsModPrincipalUnitsAtLevelMk_eq_one_iff L n
        (v : 𝒪[L]ˣ)).2 v.2

private theorem exists_integerUnit_map_eq_of_galoisGroup_fixed
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (a : 𝒪[L]ˣ)
    (ha : letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      ∀ sigma : Gal(L / K), sigma • a = a) :
    ∃ b : 𝒪[K]ˣ, integerUnitsMapOfValuationExtension K L b = a := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  have hfixed : ∀ sigma : Gal(L / K),
      sigma ((((a : 𝒪[L]ˣ) : 𝒪[L]) : L)) = (((a : 𝒪[L]ˣ) : 𝒪[L]) : L) := by
    intro sigma
    have h := congrArg (fun z : 𝒪[L]ˣ => (((z : 𝒪[L]ˣ) : 𝒪[L]) : L)) (ha sigma)
    simpa [galoisGroupIntegerRingEquivOfIsIntegralClosure_apply] using h
  have hmem : ((((a : 𝒪[L]ˣ) : 𝒪[L]) : L)) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed
      (F := K) (E := L) ((((a : 𝒪[L]ˣ) : 𝒪[L]) : L))).2 hfixed
  rcases hmem with ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro hzero
    have : (((a : 𝒪[L]ˣ) : 𝒪[L]) : L) = 0 := by
      rw [← hy, hzero, map_zero]
    exact a.ne_zero (Subtype.ext this)
  have hy_mem : ValuativeRel.valuation K y ≤ 1 := by
    apply (Valuation.HasExtension.val_map_le_one_iff
      (vR := ValuativeRel.valuation K) (vA := ValuativeRel.valuation L) y).1
    rw [hy]
    exact (a : 𝒪[L]ˣ).val.property
  have hy_inv_mem : ValuativeRel.valuation K y⁻¹ ≤ 1 := by
    apply (Valuation.HasExtension.val_map_le_one_iff
      (vR := ValuativeRel.valuation K) (vA := ValuativeRel.valuation L) y⁻¹).1
    rw [map_inv₀, hy]
    have hinv : ValuativeRel.valuation L (((a.inv : 𝒪[L])) : L) ≤ 1 :=
      a.inv.property
    have hmul : (((a.val : 𝒪[L])) : L) * (((a.inv : 𝒪[L])) : L) = 1 := by
      exact congrArg (fun z : 𝒪[L] => (z : L)) a.val_inv
    have hinvEq : (((a.inv : 𝒪[L])) : L) = (((a.val : 𝒪[L])) : L)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rw [hinvEq] at hinv
    exact hinv
  let b : 𝒪[K]ˣ :=
    { val := ⟨y, hy_mem⟩
      inv := ⟨y⁻¹, hy_inv_mem⟩
      val_inv := by ext; simp [hy0]
      inv_val := by ext; simp [hy0] }
  refine ⟨b, ?_⟩
  apply Units.ext
  apply Subtype.ext
  exact hy

private theorem integerUnits_herbrandQuotient_eq_one
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    (g : Gal(L / K)) (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ∃ hU : HerbrandQuotientDefined Gal(L / K) 𝒪[L]ˣ g,
      @herbrandQuotient Gal(L / K) 𝒪[L]ˣ _ _ _
        (galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L)
        g hU.1 hU.2 = 1 := by
  rcases exists_chosenNormalBasisPrincipalUnitSubgroup (K := K) (L := L) with
    ⟨cV, hcV⟩
  rcases exists_chosenNormalBasisPrincipalUnit_herbrand_subsingleton
      (K := K) (L := L) g hg with ⟨cH, hcH⟩
  rcases exists_integerUnits_herbrandQuotient_eq_one_of_large_chosenNormalBasisLevel
      (K := K) (L := L) with ⟨cU, hcU⟩
  let n : Nat := max cV (max cH cU)
  have hcVn : cV ≤ n := le_max_left cV (max cH cU)
  have hrest : max cH cU ≤ n := le_max_right cV (max cH cU)
  have hcHn : cH ≤ n := le_trans (le_max_left cH cU) hrest
  have hcUn : cU ≤ n := le_trans (le_max_right cH cU) hrest
  rcases hcV n hcVn with ⟨V, hV, _⟩
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction K L n V hV
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := chosenNormalBasisIntegerUnitsQuotMulDistribMulAction K L n V hV
  have hcoh := hcH n hcHn V hV
  exact hcU n hcUn V hV g hg hcoh.1 hcoh.2

private theorem herbrandHMinusOne_subsingleton_of_h0_subsingleton_of_quotient_eq_one
    (G A : Type u) [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A] (g : G)
    [Finite (HerbrandH0 G A)] [Finite (HerbrandHMinusOne G A g)]
    [Subsingleton (HerbrandH0 G A)]
    (hquot : herbrandQuotient (G := G) (A := A) g = 1) :
    Subsingleton (HerbrandHMinusOne G A g) := by
  have hzero : Nat.card (HerbrandH0 G A) = 1 := by
    exact Nat.card_unique
  have hden : ((Nat.card (HerbrandHMinusOne G A g) : ℚ) ≠ 0) :=
    Nat.cast_ne_zero.mpr
      (Finite.card_pos (α := HerbrandHMinusOne G A g)).ne'
  have hcardQ : (1 : ℚ) = Nat.card (HerbrandHMinusOne G A g) := by
    unfold herbrandQuotient at hquot
    rw [hzero] at hquot
    exact (div_eq_one_iff_eq hden).1 hquot
  have hcard : Nat.card (HerbrandHMinusOne G A g) = 1 := by
    exact_mod_cast hcardQ.symm
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

private theorem unramified_integerUnits_herbrand_subsingleton
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L]
    (g : Gal(L / K)) (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    Subsingleton (HerbrandH0 Gal(L / K) 𝒪[L]ˣ) ∧
      Subsingleton (HerbrandHMinusOne Gal(L / K) 𝒪[L]ˣ g) := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  rcases integerUnits_herbrandQuotient_eq_one K L g hg with
    ⟨hU, hUone⟩
  let : Finite (HerbrandH0 Gal(L / K) 𝒪[L]ˣ) := hU.1
  let : Finite (HerbrandHMinusOne Gal(L / K) 𝒪[L]ˣ g) := hU.2
  have hfixed : fixedSubgroup Gal(L / K) 𝒪[L]ˣ ≤
      tateNormSubgroup Gal(L / K) 𝒪[L]ˣ := by
    intro a ha
    rcases exists_integerUnit_map_eq_of_galoisGroup_fixed K L a ha with
      ⟨b, hb⟩
    rcases normIntegerUnits_surjective_unramified_of_isIntegralClosure K L b with
      ⟨z, hz⟩
    refine ⟨z, ?_⟩
    calc
      tateNorm Gal(L / K) 𝒪[L]ˣ z =
          Finset.univ.prod (fun sigma : Gal(L / K) =>
            Units.mapEquiv
              (galoisGroupIntegerRingEquivOfIsIntegralClosure K L sigma).toMulEquiv z) := rfl
      _ = integerUnitsMapOfValuationExtension K L (normIntegerUnits K L z) :=
        (integerUnitsMap_normIntegerUnits_eq_galoisGroup_prod_of_isIntegralClosure K L z).symm
      _ = integerUnitsMapOfValuationExtension K L b := by rw [hz]
      _ = a := hb
  let : Subsingleton (HerbrandH0 Gal(L / K) 𝒪[L]ˣ) :=
    herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup hfixed
  exact ⟨inferInstance,
    herbrandHMinusOne_subsingleton_of_h0_subsingleton_of_quotient_eq_one
      Gal(L / K) 𝒪[L]ˣ g hUone⟩

private theorem unramified_principalUnits_herbrand_subsingleton
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L]
    (n : Nat) (hn : 1 ≤ n) (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
    Subsingleton (HerbrandH0 Gal(L / K) (principalUnits L n)) ∧
      Subsingleton
        (HerbrandHMinusOne Gal(L / K) (principalUnits L n) g) := by
  let := galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupIntegerUnitsModPrincipalUnitsMulDistribMulActionOfIsIntegralClosure
    K L n
  rcases integerUnits_herbrandQuotient_eq_one K L g hg with
    ⟨hU, hUone⟩
  let : Finite (IntegerUnitsModPrincipalUnitsAtLevel L n) :=
    integerUnitsModPrincipalUnitsAtLevel_finite_of_isNonarchimedeanLocalField L n
  let hQ : HerbrandQuotientDefined Gal(L / K)
      (IntegerUnitsModPrincipalUnitsAtLevel L n) g :=
    ⟨inferInstance, inferInstance⟩
  have hQone : herbrandQuotient (G := Gal(L / K))
      (A := IntegerUnitsModPrincipalUnitsAtLevel L n) g = 1 :=
    integerUnitsModPrincipalUnitsAtLevel_herbrandQuotient_eq_one_of_isNonarchimedeanLocalField
      K L n g hg
  let hseq := principalUnitsIntegerUnits_shortExact K L n
  let hP : HerbrandQuotientDefined Gal(L / K) (principalUnits L n) g :=
    herbrandQuotientDefined_left_of_middle_right
      (G := Gal(L / K)) (A := principalUnits L n) (B := 𝒪[L]ˣ)
      (C := IntegerUnitsModPrincipalUnitsAtLevel L n)
      (principalUnitsIntegerUnitsInclusion L n)
      (integerUnitsPrincipalUnitsQuotientMap L n)
      hseq.1 hseq.2.1 hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2
      g hg hU hQ
  let : Finite (HerbrandH0 Gal(L / K) 𝒪[L]ˣ) := hU.1
  let : Finite (HerbrandHMinusOne Gal(L / K) 𝒪[L]ˣ g) := hU.2
  let : Finite (HerbrandH0 Gal(L / K)
      (IntegerUnitsModPrincipalUnitsAtLevel L n)) := hQ.1
  let : Finite (HerbrandHMinusOne Gal(L / K)
      (IntegerUnitsModPrincipalUnitsAtLevel L n) g) := hQ.2
  let : Finite (HerbrandH0 Gal(L / K) (principalUnits L n)) := hP.1
  let : Finite (HerbrandHMinusOne Gal(L / K)
      (principalUnits L n) g) := hP.2
  have hPone : herbrandQuotient (G := Gal(L / K))
      (A := principalUnits L n) g = 1 := by
    have hmul := herbrandQuotient_multiplicative_of_shortExact
      (G := Gal(L / K)) (A := principalUnits L n) (B := 𝒪[L]ˣ)
      (C := IntegerUnitsModPrincipalUnitsAtLevel L n)
      (principalUnitsIntegerUnitsInclusion L n)
      (integerUnitsPrincipalUnitsQuotientMap L n)
      hseq.1 hseq.2.1 hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2 g hg
    rw [hUone, hQone, mul_one] at hmul
    exact hmul.symm
  have hfixed : fixedSubgroup Gal(L / K) (principalUnits L n) ≤
      tateNormSubgroup Gal(L / K) (principalUnits L n) := by
    intro a ha
    have haUnits : ∀ sigma : Gal(L / K),
        letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
        sigma • ((a : principalUnits L n) : 𝒪[L]ˣ) =
          ((a : principalUnits L n) : 𝒪[L]ˣ) := by
      intro sigma
      exact congrArg (fun z : principalUnits L n => (z : 𝒪[L]ˣ)) (ha sigma)
    rcases exists_integerUnit_map_eq_of_galoisGroup_fixed K L (a : 𝒪[L]ˣ) haUnits with
      ⟨b, hb⟩
    have hbmem : b ∈ principalUnits K n :=
      principalUnits_of_integerUnitsMap_mem_principalUnits_of_unramifiedValuation
        K L n (by rw [hb]; exact a.2)
    let bP : principalUnits K n := ⟨b, hbmem⟩
    rcases principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_surjective
        K L n hn bP with ⟨z, hz⟩
    have hmap : principalUnitsMapOfUnramifiedValuation K L n bP = a := by
      apply Subtype.ext
      exact hb
    refine ⟨z, ?_⟩
    calc
      tateNorm Gal(L / K) (principalUnits L n) z =
          Finset.univ.prod (fun sigma : Gal(L / K) =>
            galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n sigma z) := rfl
      _ = principalUnitsNormExtensionSideOfIsIntegralClosure K L n z :=
        (principalUnitsNormExtensionSideOfIsIntegralClosure_eq_galoisGroup_prod
          K L n z).symm
      _ = principalUnitsMapOfUnramifiedValuation K L n
          (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n z) :=
        (principalUnitsMap_normOfUnramifiedValuationOfIsIntegralClosure_eq_normExtensionSide
          K L n z).symm
      _ = principalUnitsMapOfUnramifiedValuation K L n bP := by rw [hz]
      _ = a := hmap
  let : Subsingleton
      (HerbrandH0 Gal(L / K) (principalUnits L n)) :=
    herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup hfixed
  exact ⟨inferInstance,
    herbrandHMinusOne_subsingleton_of_h0_subsingleton_of_quotient_eq_one
      Gal(L / K) (principalUnits L n) g hPone⟩

theorem unramified_units_tateCohomology_and_norm_surjective_for_generator
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L]
    (g : Gal(L / K)) (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    (Subsingleton (HerbrandH0 Gal(L / K) 𝒪[L]ˣ) ∧
      Subsingleton (HerbrandHMinusOne Gal(L / K) 𝒪[L]ˣ g)) ∧
      (∀ n : Nat, 1 ≤ n →
        letI := galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
        Subsingleton (HerbrandH0 Gal(L / K) (principalUnits L n)) ∧
          Subsingleton
            (HerbrandHMinusOne Gal(L / K) (principalUnits L n) g)) ∧
      MonoidHom.range (normIntegerUnits K L) = ⊤ ∧
      ∀ n : Nat, 1 ≤ n → MonoidHom.range
        (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n) = ⊤ := by
  refine ⟨unramified_integerUnits_herbrand_subsingleton K L g hg, ?_,
    MonoidHom.range_eq_top_of_surjective (normIntegerUnits K L)
      (normIntegerUnits_surjective_unramified_of_isIntegralClosure K L), ?_⟩
  · intro n hn
    exact unramified_principalUnits_herbrand_subsingleton K L n hn g hg
  · intro n hn
    exact MonoidHom.range_eq_top_of_surjective
      (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n)
      (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_surjective
        K L n hn)

theorem unramified_units_tateCohomology_and_norm_surjective
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    let phi := arithmeticFrobeniusOfUnramifiedValuation K L
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    (Subsingleton (HerbrandH0 Gal(L / K) 𝒪[L]ˣ) ∧
      Subsingleton (HerbrandHMinusOne Gal(L / K) 𝒪[L]ˣ phi)) ∧
      (∀ n : Nat, 1 ≤ n →
        letI := galoisGroupPrincipalUnitsMulDistribMulActionOfIsIntegralClosure K L n
        Subsingleton (HerbrandH0 Gal(L / K) (principalUnits L n)) ∧
          Subsingleton
            (HerbrandHMinusOne Gal(L / K) (principalUnits L n) phi)) ∧
      MonoidHom.range (normIntegerUnits K L) = ⊤ ∧
      ∀ n : Nat, 1 ≤ n → MonoidHom.range
        (principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure K L n) = ⊤ := by
  exact unramified_units_tateCohomology_and_norm_surjective_for_generator K L
    (arithmeticFrobeniusOfUnramifiedValuation K L)
    (arithmeticFrobeniusOfUnramifiedValuation_generates K L)

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.LevelAbelian
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable def standardLubinTateUnitParameterToGalHom
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameter F n →*
      Gal((standardLubinTateLevelField hπ n) / K) where
  toFun := standardLubinTateUnitParameterToGal F hπ n
  map_one' := standardLubinTateUnitParameterToGal_one F hπ n
  map_mul' := standardLubinTateUnitParameterToGal_mul F hπ n

@[simp]
theorem standardLubinTateUnitParameterToGalHom_apply
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterToGalHom F hπ n a =
      standardLubinTateUnitParameterToGal F hπ n a :=
  rfl

noncomputable def standardLubinTateUnitParameterEquivGal
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameter F n ≃*
      Gal((standardLubinTateLevelField hπ n) / K) :=
  MulEquiv.ofBijective
    (standardLubinTateUnitParameterToGalHom F hπ n)
    (by
      change Function.Bijective
        (standardLubinTateUnitParameterToGal F hπ n)
      exact standardLubinTateUnitParameterToGal_bijective F hπ n)

@[simp]
theorem standardLubinTateUnitParameterEquivGal_apply
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterEquivGal F hπ n a =
      standardLubinTateUnitParameterToGal F hπ n a :=
  rfl

@[simp]
theorem standardLubinTateUnitParameterEquivGal_inv_class_apply_gen
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (u : F.valuationSubringˣ) :
    (standardLubinTateUnitParameterEquivGal F hπ n
        (standardLubinTateUnitParameterClass F n u))⁻¹
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTatePrimitiveLevelAction hπ n u⁻¹ := by
  have hgal :
      (standardLubinTateUnitParameterEquivGal F hπ n
          (standardLubinTateUnitParameterClass F n u))⁻¹ =
        standardLubinTateUnitParameterEquivGal F hπ n
          (standardLubinTateUnitParameterClass F n u)⁻¹ :=
    ((standardLubinTateUnitParameterEquivGal F hπ n).map_inv _).symm
  rw [hgal]
  have hclass :
      (standardLubinTateUnitParameterClass F n u)⁻¹ =
        standardLubinTateUnitParameterClass F n u⁻¹ :=
    ((standardLubinTateUnitParameterClass F n).map_inv u).symm
  rw [hclass, standardLubinTateUnitParameterEquivGal_apply]
  change
    standardLubinTateUnitParameterAlgEquiv F hπ n
        (standardLubinTateUnitParameterClass F n u⁻¹)
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTatePrimitiveLevelAction hπ n u⁻¹
  rw [standardLubinTateUnitParameterAlgEquiv_apply_gen]
  apply Subtype.ext
  rw [standardLubinTateUnitParameterLevelRoot_coe,
    standardLubinTatePrimitiveLevelAction_coe,
    standardLubinTateUnitParameterRoot_class]

theorem standardLubinTateLevelField_gal_comm
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ τ : Gal((standardLubinTateLevelField hπ n) / K)) :
    σ * τ = τ * σ := by
  let e := standardLubinTateUnitParameterEquivGal F hπ n
  apply e.symm.injective
  calc
    e.symm (σ * τ) = e.symm σ * e.symm τ := e.symm.map_mul σ τ
    _ = e.symm τ * e.symm σ := mul_comm _ _
    _ = e.symm (τ * σ) := (e.symm.map_mul τ σ).symm

instance standardLubinTateLevelField_isMulCommutative
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    IsMulCommutative
      (Gal((standardLubinTateLevelField hπ n) / K)) :=
  ⟨⟨standardLubinTateLevelField_gal_comm F hπ n⟩⟩

instance standardLubinTateLevelField_isAbelianGalois
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    IsAbelianGalois K (standardLubinTateLevelField hπ n) where
  toIsGalois :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  toIsMulCommutative :=
    standardLubinTateLevelField_isMulCommutative F hπ n

end LubinTate

end
end


-- Catalan.Density.PowerFixedField
section
noncomputable section
namespace Catalan.FieldTower

lemma exists_intermediateField_of_galois_power_quotient
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (A : Type*) [CommGroup A] (e : (L ≃ₐ[K] L) ≃* A) (q : ℕ) :
    ∃ S : IntermediateField K L,
      IsAbelianGalois K S ∧
      (∀ σ : S ≃ₐ[K] S, σ ^ q = 1) ∧
      Nonempty ((S ≃ₐ[K] S) ≃* (A ⧸ Catalan.UnitQuotient.qPowers A q)) := by
  let N : Subgroup (L ≃ₐ[K] L) := (Catalan.UnitQuotient.qPowers A q).comap e.toMonoidHom
  let instNormalN : N.Normal := inferInstance
  let S : IntermediateField K L := IntermediateField.fixedField N
  let instGaloisS : IsGalois K S := inferInstance
  let E : (S ≃ₐ[K] S) ≃* (A ⧸ Catalan.UnitQuotient.qPowers A q) :=
    (IsGalois.normalAutEquivQuotient N).symm.trans
      (QuotientGroup.congr N (Catalan.UnitQuotient.qPowers A q) e
        (Subgroup.map_comap_eq_self_of_surjective e.surjective _))
  have hexponent (x : A ⧸ Catalan.UnitQuotient.qPowers A q) : x ^ q = 1 := by
    induction x using QuotientGroup.induction_on with
    | _ a =>
      change QuotientGroup.mk (a ^ q) = 1
      exact (QuotientGroup.eq_one_iff (a ^ q)).mpr ⟨a, rfl⟩
  refine ⟨S, ?_, ?_, ⟨E⟩⟩
  · exact
      { is_comm.comm := fun σ τ => E.injective (by rw [map_mul, map_mul, mul_comm]) }
  · intro σ
    apply E.injective
    rw [map_pow, map_one]
    exact hexponent (E σ)

end Catalan.FieldTower
end
end

