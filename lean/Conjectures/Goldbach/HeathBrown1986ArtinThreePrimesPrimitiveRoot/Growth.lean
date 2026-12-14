import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Coefficients
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

section
namespace HBFixed

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Thesis Idele NumberField MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The local standard test for the trivial character is a nonnegative real number. -/
theorem standard_local_real (v : Place K) (x : v.Completion) :
    ((‖(1 : CFT.Hecke K).standard v x‖ : ℝ) : ℂ) = (1 : CFT.Hecke K).standard v x := by
  cases v with
  | fin w =>
    rw [Hecke.standard, ite_eq_left Hecke.unramified_one, Place.basic]
    by_cases h : ‖x‖ ≤ 1 <;> simp [Set.indicator, h]
  | inf w =>
    rcases w.isReal_or_isComplex with hw | hw
    · rw [Hecke.standard_real _ hw, Hecke.parityBit_one, Place.Infinity.wave,
        Wave.G, Wave.H_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · rw [Hecke.standard_complex _ hw, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]

theorem standard_tensor_real (x : Adele K) :
    ((‖tensor (1 : Hecke K).standard x‖ : ℝ) : ℂ) = tensor (1 : Hecke K).standard x := by
  let g : ℂ →* ℂ :=
    { toFun := fun z => ((‖z‖ : ℝ) : ℂ)
      map_one' := by simp
      map_mul' := by intros; simp }
  change g (tensor (1 : Hecke K).standard x) = _
  unfold tensor
  rw [map_finprod g ((1 : Hecke K).test_standard.finite x)]
  exact finprod_congr (fun v => standard_local_real v (x v))

theorem thetaStar_ofReal_tsum (x : Idele K) :
    ((∑' a : Kˣ, ‖tensor (1 : Hecke K).standard (toAdele (x * diag a))‖ : ℝ) : ℂ) =
      thetaStar (1 : Hecke K).standard x := by
  rw [Complex.ofReal_tsum, thetaStar, periodize]
  exact tsum_congr fun a => standard_tensor_real _

theorem thetaStar_norm_tsum (x : Idele K) :
    ‖thetaStar (1 : CFT.Hecke K).standard x‖ =
      ∑' a : Kˣ, ‖tensor (1 : CFT.Hecke K).standard (toAdele (x * diag a))‖ := by
  rw [← thetaStar_ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg]
  exact tsum_nonneg fun _ => norm_nonneg _

theorem standard_twist_real (r : ℝ) (x : Idele K) :
    ((‖Tate.twist (thetaStar (1 : Hecke K).standard) 1 (r:ℂ) x‖ : ℝ) : ℂ) =
      Tate.twist (thetaStar (1 : Hecke K).standard) 1 (r:ℂ) x := by
  rw [Tate.twist, norm_mul, Hecke.norm_zetaTwist, Complex.ofReal_re, Complex.ofReal_mul,
    thetaStar_norm_tsum, thetaStar_ofReal_tsum, Complex.ofReal_cpow (moduleCharacter_pos x).le,
    Hecke.zetaTwist_apply]
  simp

theorem standard_integral_eq (K : Type) [Field K] [NumberField K] (r : ℝ) :
    (∫ x, ‖Tate.twist (thetaStar (1 : CFT.Hecke K).standard) 1 (r:ℂ) x‖ ∂Idele.classSlice K) =
      ‖Tate.zeta (thetaStar (1 : CFT.Hecke K).standard) 1 (r:ℂ)‖ := by
  have he : ((∫ x, ‖Tate.twist (thetaStar (1 : Hecke K).standard) 1 (r:ℂ) x‖
      ∂classSlice K : ℝ) : ℂ) = Tate.zeta (thetaStar (1 : Hecke K).standard) 1 (r:ℂ) := by
    rw [← integral_complex_ofReal, Tate.zeta]
    exact integral_congr_ae (Filter.Eventually.of_forall (standard_twist_real r))
  rw [← he, Complex.norm_real, Real.norm_of_nonneg]
  exact integral_nonneg fun _ => norm_nonneg _

end HBFixed
end

section
namespace HBFixed

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Thesis Idele NumberField MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic

/-- We group finite places by the rational prime below them. -/
private theorem mellin_local_factor (v : FinPlace K) (r : ℝ) (hr : 1 < r) :
    ‖(d v (r:ℂ))⁻¹‖ ≤ Real.exp (2 * (v.resPrime.val : ℝ) ^ (-r)) := by
  have hpr : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  have hn : (v.resPrime.val : ℝ) ≤ normReal v := by
    rw [norm_eq]
    exact le_self_pow₀ hpr.le v.f_pos.ne'
  have ht : ‖x v (r:ℂ)‖ ≤ (v.resPrime.val : ℝ) ^ (-r) :=
    (x_bound v (s := (r:ℂ)) (r := r) le_rfl).trans
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hpr) hn (by linarith))
  have hd := d_bound v (s := (r:ℂ)) hr.le
  have hdx : 1 ≤ ‖d v (r:ℂ)‖ + ‖x v (r:ℂ)‖ := by
    have h := norm_add_le (d v (r:ℂ)) (x v (r:ℂ))
    rw [show d v (r:ℂ) + x v (r:ℂ) = 1 by simp [d], norm_one] at h
    exact h
  rw [norm_inv]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (show 0 < ‖d v (r:ℂ)‖ by linarith only [hd])]
  have hmul := mul_le_mul_of_nonneg_right hd ((norm_nonneg _).trans ht)
  nlinarith only [hdx, hmul, ht]

private theorem mellin_fiber_bound (K : Type) [Field K] [NumberField K]
    (p : Nat.Primes) (r : ℝ) (hr : 1 < r) :
    ‖∏ v ∈ pPlaces K p.val, (d v (r:ℂ))⁻¹‖ ≤
      Real.exp ((Module.finrank ℚ K : ℝ) * (2 * (p.val : ℝ) ^ (-r))) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _v ∈ pPlaces K p.val, Real.exp (2 * (p.val : ℝ) ^ (-r)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro v hv
      have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
      simpa only [he] using mellin_local_factor v r hr
    _ ≤ _ := by
      rw [Finset.prod_const, ← Real.exp_nat_mul, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (card_bound K p) (by positivity)

private theorem mellin_euler (K : Type) [Field K] [NumberField K]
    (r : ℝ) (hr : 1 < r) :
    HasProd (fun v : FinPlace K => (d v (r:ℂ))⁻¹) (dedekindZeta K (r:ℂ)) := by
  simp_rw [d_eq]
  simpa [Hecke.eulerDen, Artin.Dedekind.weight] using
    Artin.Dedekind.euler K (s := (r:ℂ)) hr

/-- The exponential base is independent of the field. -/
theorem mellin_dedekind_bound (K : Type) [Field K] [NumberField K] (r : ℝ) (hr : 1 < r) :
    ‖dedekindZeta K (r:ℂ)‖ ≤
      Real.exp (∑' p : Nat.Primes, 2 * (p.val : ℝ) ^ (-r)) ^ Module.finrank ℚ K := by
  have hp : HasProd (fun p : Nat.Primes =>
      ∏ v ∈ pPlaces K p.val, (d v (r:ℂ))⁻¹) (dedekindZeta K (r:ℂ)) := by
    refine ((fiberEquiv K).hasProd_iff.mpr (mellin_euler K r hr)).sigma fun p => ?_
    rw [← Finset.prod_attach]
    exact hasProd_fintype _
  have hsum : Summable (fun p : Nat.Primes => 2 * (p.val : ℝ) ^ (-r)) :=
    ((Real.summable_nat_rpow.mpr (show -r < -1 by linarith)).subtype _).mul_left 2
  apply le_of_tendsto hp.norm
  refine Filter.Eventually.of_forall fun T => ?_
  calc
    _ ≤ ∏ p ∈ T, Real.exp ((Module.finrank ℚ K : ℝ) * (2 * (p.val : ℝ) ^ (-r))) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => mellin_fiber_bound K p r hr
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_nat_mul, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum T (fun _ _ => by positivity)) (Nat.cast_nonneg _)

end HBFixed
end

section
namespace HBFixed

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Thesis Idele NumberField MeasureTheory
open scoped Classical


theorem mellin_count_infinitePlace (K : Type) [Field K] [NumberField K] :
    Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    ← InfinitePlace.card_add_two_mul_card_eq_rank]
  omega

theorem standard_zeta_decompose (K : Type) [Field K] [NumberField K] (r : ℝ) (hr : 1 < r) :
    Tate.zeta (thetaStar (1 : Hecke K).standard) 1 (r:ℂ) =
      (∏ w, (1 : Hecke K).gammaFactor w (r:ℂ)) * dedekindZeta K (r:ℂ) := by
  have hpos : 0 < (r:ℂ).re := zero_lt_one.trans hr
  let ψ : Hecke K := 1
  have hfin : HasProd (fun v : FinPlace K =>
      ψ.localZeta (.fin v) (ψ.standard (.fin v)) (r:ℂ)) (dedekindZeta K (r:ℂ)) := by
    simp_rw [Hecke.localZeta_standard_fin _ _ hpos]
    simpa [ψ, Hecke.eulerDen, Artin.Dedekind.weight] using
      Artin.Dedekind.euler K (s := (r:ℂ)) hr
  have hall := (ψ.test_standard.unfolded ψ (s := (r:ℂ)) hr).2
  rw [hall.unique (Thesis.hasProd_places _ hfin)]
  simp_rw [Hecke.localZeta_standard_inf _ _ hpos]
  rfl

/-- The two types of infinite places contribute at most one bounded factor each. -/
private theorem mellin_arch_bound (K : Type) [Field K] [NumberField K] (r A : ℝ)
    (ha : 1 ≤ A) (hr : ‖Complex.Gammaℝ (r:ℂ)‖ ≤ A)
    (hc : ‖(Real.pi : ℂ) * Complex.Gammaℂ (r:ℂ)‖ ≤ A) :
    ‖∏ w, (1 : Hecke K).gammaFactor w (r:ℂ)‖ ≤ A ^ Module.finrank ℚ K := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _w : InfinitePlace K, A := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro w _
      rw [Hecke.gammaFactor, Hecke.parityBit_one, Nat.cast_zero, add_zero]
      split
      · exact hr
      · exact hc
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ]
      exact pow_le_pow_right₀ ha (mellin_count_infinitePlace K)

/-- A single exponential base works for all number fields at a fixed real parameter. -/
theorem standard_bound (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K],
      (∫ x, ‖Tate.twist (thetaStar (1 : CFT.Hecke K).standard) 1 (r:ℂ) x‖
        ∂Idele.classSlice K) ≤ C ^ Module.finrank ℚ K := by
  let A := max 1 (max ‖Complex.Gammaℝ (r:ℂ)‖ ‖(Real.pi : ℂ) * Complex.Gammaℂ (r:ℂ)‖)
  let E := Real.exp (∑' p : Nat.Primes, 2 * (p.val : ℝ) ^ (-r))
  have ha : 1 ≤ A := le_max_left _ _
  have he : 1 ≤ E := Real.one_le_exp (tsum_nonneg fun _ => by positivity)
  refine ⟨A * E, one_le_mul_of_one_le_of_one_le ha he, ?_⟩
  intro K _ _
  rw [standard_integral_eq, standard_zeta_decompose K r hr, norm_mul, mul_pow]
  have ha' := mellin_arch_bound K r A ha
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  exact mul_le_mul ha' (mellin_dedekind_bound K r hr) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans ha) _)

/-- The contribution of the unit ideal gives the lower bound on the real axis. -/
theorem zeta_ge_one (K : Type) [Field K] [NumberField K] (r : ℝ) (hr : 1 < r) :
    1 ≤ ‖NumberField.dedekindZeta K (r:ℂ)‖ := by
  have hs := Complex.hasSum_re (Artin.Dedekind.weight_sum K (s := (r:ℂ)) hr)
  have hnon (I : Ideal (𝓞 K)) : 0 ≤ (Artin.Dedekind.weight K (r:ℂ) I).re := by
    rw [Artin.Dedekind.weight, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_re]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := hs.summable.sum_le_tsum ({1} : Finset (Ideal (𝓞 K))) (fun I _ => hnon I)
  rw [hs.tsum_eq] at h
  exact le_trans (by simpa [Artin.Dedekind.weight] using h) (Complex.re_le_norm _)

end HBFixed
end

section
noncomputable section
namespace HBFixed

open NumberField MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.Transcendence.Arith.Idele
open scoped Classical Topology FourierTransform ComplexConjugate

variable {K : Type} [Field K] [NumberField K]


/-- The dual lattice is carried into the local unit ball by the same integer at every
finite place. -/
theorem dual_scale_norm {D : ℕ} (hD : 2 ≤ D) (hclear : Clears K D)
    (w : FinPlace K) (x : (Place.fin w).Completion) (hx : x ∈ (Place.fin w).dualBall) :
    ‖algebraMap K (Place.fin w).Completion (D : K) * x‖ ≤ 1 := by
  have hp := w.abv.pos (Nat.cast_ne_zero.mpr (show D ≠ 0 by omega) : (D : K) ≠ 0)
  rw [norm_mul, Place.norm_algebraMap, Place.abv_fin, ← le_div_iff₀' hp]
  refine (Place.norm_le_of_mem_dualBall w x hx).trans (max_le ?_ (ciSup_le fun i => ?_))
  · rw [le_div_iff₀' hp, mul_one]
    exact w.abv_nat_le_one' D
  · rw [le_div_iff₀' hp, ← map_mul]
    exact w.abv_le_one ⟨_, hclear i⟩

theorem finite_vol_le_one (w : FinPlace K) :
    (Place.fin w).dx.real (Metric.closedBall 0 1) ≤ 1 := by
  have h := measureReal_mono (μ := (Place.fin w).dx) (Place.closedBall_subset_dualBall w)
    (Place.isCompact_dualBall w).measure_lt_top.ne
  have ha : 0 ≤ (Place.fin w).dx.real (Metric.closedBall 0 1) := measureReal_nonneg
  have hs := mul_le_mul_of_nonneg_left h ha
  rw [Place.dx_dualBall] at hs
  nlinarith

/-- The Fourier transform of the finite standard test is dominated by its dilation. -/
theorem dual_bound_fin {D : ℕ} (hD : 2 ≤ D) (hclear : Clears K D)
    (w : FinPlace K) (x : (Place.fin w).Completion) :
    ‖hat (1 : Hecke K).standard (.fin w) x‖ ≤
      ‖(1 : Hecke K).standard (.fin w) (algebraMap K (Place.fin w).Completion (D : K) * x)‖ := by
  rw [hat, Hecke.standard, ite_eq_left Hecke.unramified_one, Place.fourier_basic_fin]
  by_cases hx : x ∈ (Place.fin w).dualBall
  · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      Place.basic_eq_one _ (dual_scale_norm hD hclear w x hx), norm_one]
    exact finite_vol_le_one w
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact norm_nonneg _

/-- With the complex trace pairing the Gaussian is self-dual. -/
theorem complex_gaussian_self_dual (y : ℂ) :
    2 * 𝓕 (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) (conj (2 * y)) =
      (Real.exp (-(2 * Real.pi) * ‖y‖ ^ 2) : ℂ) := by
  have hb : 0 < (2 * (Real.pi : ℂ)).re := by simp [Real.pi_pos]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [fourier_gaussian_innerProductSpace hb, Complex.finrank_real_complex, Nat.cast_ofNat,
    div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, ← mul_assoc,
    show (2 : ℂ) * (Real.pi / (2 * (Real.pi : ℂ))) = 1 by field_simp,
    one_mul, Complex.norm_conj, norm_mul, Complex.norm_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  field_simp

/-- At all Archimedean places the trivial-character standard test is self-dual. -/
theorem dual_eq_inf (w : InfinitePlace K) :
    hat (1 : Hecke K).standard (.inf w) = (1 : Hecke K).standard (.inf w) := by
  rw [hat]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [Hecke.standard_real _ hw, Hecke.parityBit_one,
      Place.Infinity.fourier_wave_small hw (k := 0) (Or.inl rfl)]
    simp
  · rw [Hecke.standard_complex _ hw, Place.Infinity.fourier_complex hw
      (fun y : ℂ => (Real.exp (-(2 * Real.pi) * ‖y‖ ^ 2) : ℂ))]
    funext x
    rw [map_mul, map_ofNat]
    exact complex_gaussian_self_dual _

end HBFixed
end
end

section
noncomputable section
namespace HBFixed

open NumberField MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.Transcendence.Arith.Idele
open scoped Classical Topology FourierTransform ComplexConjugate

variable {K : Type} [Field K] [NumberField K]


/-- Keep the finite components and replace all infinite components by one. -/
def finitePart (a : Idele K) : Idele K :=
  ⟨fun v => match v with
    | .inf _ => 1
    | .fin w => a (.fin w),
    Place.eventually_iff_fin.mpr (Place.eventually_iff_fin.mp (Idele.eventually_mem a))⟩

theorem finitePart_inf (a : Idele K) (w : InfinitePlace K) :
    finitePart a (.inf w) = 1 := rfl

theorem finitePart_fin (a : Idele K) (w : FinPlace K) :
    finitePart a (.fin w) = a (.fin w) := rfl

/-- The multiplier at every finite place is D, and at every infinite place is 1. -/
def dualScale (K : Type) [Field K] [NumberField K] (D : ℕ) (hD : 2 ≤ D) : Idele K :=
  finitePart (diag (Units.mk0 (D : K) (Nat.cast_ne_zero.mpr (by omega))))

theorem finitePart_character (a : Idele K) :
    (∏ w : InfinitePlace K, (Place.inf w).moduleCharacter (a (.inf w))) *
      Idele.moduleCharacter (finitePart a) = Idele.moduleCharacter a := by
  rw [Idele.moduleCharacter_def, Idele.moduleCharacter_def,
    Place.finprod_split (finite_moduleCharacter (finitePart a)),
    Place.finprod_split (finite_moduleCharacter a)]
  simp only [finitePart_inf, finitePart_fin, Units.val_one, map_one, Finset.prod_const_one,
    one_mul]

theorem dualScale_character (K : Type) [Field K] [NumberField K] (D : ℕ) (hD : 2 ≤ D) :
    (D : ℝ) ^ Module.finrank ℚ K * Idele.moduleCharacter (dualScale K D hD) = 1 := by
  let d := Units.mk0 (D : K) (Nat.cast_ne_zero.mpr (show D ≠ 0 by omega))
  have hinf (w : InfinitePlace K) :
      (Place.inf w).moduleCharacter (diag d (.inf w)) = (D : ℝ) ^ w.mult := by
    rw [Place.moduleCharacter_def, diag_apply_val, Place.norm_algebraMap, Place.deg_inf]
    change w (D : K) ^ w.mult = _
    rw [w.map_natCast D]
  have h := finitePart_character (diag d)
  simp only [hinf, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Idele.moduleCharacter_diag] at h
  exact h

theorem dualScale_rpow (K : Type) [Field K] [NumberField K] (D : ℕ) (hD : 2 ≤ D) (r : ℝ) :
    ((D : ℝ) ^ r) ^ Module.finrank ℚ K *
      (Idele.moduleCharacter (dualScale K D hD)) ^ r = 1 := by
  have h : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  rw [← Real.rpow_mul_natCast h, mul_comm r, Real.rpow_natCast_mul h,
    ← Real.mul_rpow (pow_nonneg h _) (moduleCharacter_pos _).le,
    dualScale_character, Real.one_rpow]

end HBFixed
end
end

section
noncomputable section
namespace HBFixed

open NumberField MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.Transcendence.Arith.Idele
open scoped Classical Topology FourierTransform ComplexConjugate

variable {K : Type} [Field K] [NumberField K]


theorem norm_tensor_finite {f : Tests K} (hf : Test f) (x : Adele K) :
    Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
  have h : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
  exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from h.mono fun _ h' => by rw [h', norm_one]

theorem norm_tensor_eq_finprod {f : Tests K} (hf : Test f) (x : Adele K) :
    ‖tensor f x‖ = ∏ᶠ v, ‖f v (x v)‖ :=
  map_finprod normHom (hf.finite x)

/-- The pointwise inequality survives the product over all places. -/
theorem dual_bound_tensor {D : ℕ} (hD : 2 ≤ D) (hclear : Clears K D) (x : Adele K) :
    ‖tensor (hat (1 : Hecke K).standard) x‖ ≤
      ‖tensor (1 : Hecke K).standard (toAdele (dualScale K D hD) * x)‖ := by
  have hf := (1 : Hecke K).test_standard
  rw [norm_tensor_eq_finprod hf.hat, norm_tensor_eq_finprod hf]
  refine finprod_le_finprod₀ (norm_tensor_finite hf.hat _) (fun _ => norm_nonneg _)
    (norm_tensor_finite hf _) (fun v => ?_)
  change ‖hat (1 : Hecke K).standard v (x v)‖ ≤
    ‖(1 : Hecke K).standard v ((dualScale K D hD v).val * x v)‖
  cases v with
  | inf w =>
    rw [dual_eq_inf, dualScale, finitePart_inf, Units.val_one, one_mul]
  | fin w =>
    exact dual_bound_fin hD hclear w _

theorem summable_norm_tensor {f : Tests K} (hf : Test f) (t : Idele K) :
    Summable fun a : Kˣ => ‖tensor f (toAdele (t * diag a))‖ := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  simp only [map_mul, toAdele_diag]
  exact (hs.comp_injective Units.val_injective).norm

/-- Summing over nonzero principal ideles introduces no extra loss, because the
undilated standard test is nonnegative. -/
theorem dual_bound_theta {D : ℕ} (hD : 2 ≤ D) (hclear : Clears K D) (t : Idele K) :
    ‖thetaStar (hat (1 : Hecke K).standard) t‖ ≤
      ‖thetaStar (1 : Hecke K).standard (dualScale K D hD * t)‖ := by
  have hf := (1 : Hecke K).test_standard
  have hs := summable_norm_tensor hf.hat t
  rw [thetaStar_norm_tsum]
  refine (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun a => ?_) (summable_norm_tensor hf _))
  rw [mul_assoc, map_mul toAdele (dualScale K D hD)]
  exact dual_bound_tensor hD hclear _

theorem dual_bound_twist {D : ℕ} (hD : 2 ≤ D) (hclear : Clears K D) (r : ℝ) (t : Idele K) :
    ‖Tate.twist (thetaStar (hat (1 : Hecke K).standard)) 1 (r : ℂ) t‖ ≤
      ((D : ℝ) ^ r) ^ Module.finrank ℚ K *
        ‖Tate.twist (thetaStar (1 : Hecke K).standard) 1 (r : ℂ) (dualScale K D hD * t)‖ := by
  simp only [Tate.twist, norm_mul, Hecke.norm_zetaTwist, Complex.ofReal_re]
  rw [map_mul Idele.moduleCharacter, Real.mul_rpow (moduleCharacter_pos _).le
    (moduleCharacter_pos _).le]
  refine (mul_le_mul_of_nonneg_right (dual_bound_theta hD hclear t)
    (Real.rpow_nonneg (moduleCharacter_pos t).le r)).trans_eq ?_
  rw [mul_left_comm _ ‖_‖,
    ← mul_assoc _ ((Idele.moduleCharacter (dualScale K D hD)) ^ r), dualScale_rpow, one_mul]

/-- The Mellin integral for the dual test is controlled by the standard one uniformly
over all fields sharing the prescribed trace denominator and degree. -/
theorem dual_bound (K : Type) [Field K] [NumberField K] (D : ℕ) (hD : 2 ≤ D)
    (hclear : Clears K D) (r : ℝ) (hr : 1 < r) :
    (∫ x, ‖Tate.twist (thetaStar (Thesis.hat (1 : CFT.Hecke K).standard)) 1 (r:ℂ) x‖
      ∂Idele.classSlice K) ≤ ((D:ℝ)^r)^Module.finrank ℚ K *
      (∫ x, ‖Tate.twist (thetaStar (1 : CFT.Hecke K).standard) 1 (r:ℂ) x‖
        ∂Idele.classSlice K) := by
  have hf := (1 : Hecke K).test_standard
  have hr' : 1 < (r : ℂ).re := hr
  have hp := hf.regular.periodic_twist 1 (r : ℂ)
  have hshift := Thesis.shift (Idele.domain K)
    (fun x => ‖Tate.twist (thetaStar (1 : Hecke K).standard) 1 (r : ℂ) x‖)
    (fun h x => congrArg norm (hp.smul h x)) (dualScale K D hD)
  have hi : Integrable (fun x => ‖Tate.twist (thetaStar (1 : Hecke K).standard) 1 (r : ℂ)
        (dualScale K D hD * x)‖) (Idele.classSlice K) :=
    hshift.1.mpr (hf.regular.int 1 hr').norm
  refine (integral_mono (hf.hat.regular.int 1 hr').norm
    (hi.const_mul (((D : ℝ) ^ r) ^ Module.finrank ℚ K)) (dual_bound_twist hD hclear r)).trans_eq ?_
  rw [integral_const_mul]
  exact congrArg (_ * ·) hshift.2

end HBFixed
end
end

section
/-!
The absolute Mellin integral of a centered Tate pair on a vertical strip.
This uses the centering and inversion identities of ArithThesis2. The
estimates keep the costs of both translations explicit, independently
of the number field.
-/

namespace HBFixed

open MeasureTheory NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.Transcendence.Arith.Idele
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def centerMass (f : Idele K → ℂ) (r : ℝ) : ℝ :=
  ∫ x, ‖Tate.twist f 1 (r : ℂ) x‖ ∂classSlice K

private theorem centerMass_nonneg (f : Idele K → ℂ) (r : ℝ) :
    0 ≤ centerMass f r :=
  integral_nonneg (fun _ => norm_nonneg _)

/-- The cost of the two translated differences defining Tate centering. -/
private def centerCost (r t : ℝ) : ℝ :=
  (1 + t * (t⁻¹) ^ r) * (1 + (t⁻¹) ^ r)

/-- Translation preserves the absolute integral of a principal-invariant
function. Use this after moving the twist through a single difference. -/
private theorem center_diff_le {r : ℝ} (hr : 1 < r) {f : Idele K → ℂ}
    (hf : Tate.Regular f) (a : Idele K) (k : ℂ) :
    centerMass (Tate.diff f a k) r ≤
      (1 + ‖k‖ * ((moduleCharacter a)⁻¹) ^ r) * centerMass f r := by
  let F := Tate.twist f 1 (r : ℂ)
  let c := k * (1 : Hecke K).zetaTwist (r : ℂ) a⁻¹
  have hr' : 1 < (r : ℂ).re := by simpa
  have hi : Integrable F (classSlice K) := hf.int 1 hr'
  have hp : Idele.Periodic F := hf.periodic_twist 1 (r : ℂ)
  have hs := (hp.shift a).1.mpr hi
  have he : (∫ x, ‖F (a*x)‖ ∂classSlice K) = ∫ x, ‖F x‖ ∂classSlice K :=
    (Thesis.shift (Idele.domain K) (fun x => ‖F x‖)
      (fun h x => congrArg Norm.norm (hp.smul h x)) a).2
  have hc : ‖c‖ = ‖k‖ * ((moduleCharacter a)⁻¹) ^ r := by
    rw [show c = k * (1 : Hecke K).zetaTwist (r : ℂ) a⁻¹ from rfl,
      norm_mul, Hecke.norm_zetaTwist, map_inv, Complex.ofReal_re]
  have hd := (hf.diff a k).int 1 hr'
  rw [Tate.twist_diff] at hd
  unfold centerMass
  rw [Tate.twist_diff]
  refine (integral_mono hd.norm (hi.norm.add (hs.norm.const_mul ‖c‖)) ?_).trans_eq ?_
  · intro x
    change ‖F x - c * F (a*x)‖ ≤ ‖F x‖ + ‖c‖ * ‖F (a*x)‖
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
  · refine (integral_add hi.norm (hs.norm.const_mul ‖c‖)).trans ?_
    rw [integral_const_mul, he, hc, add_mul, one_mul]

private theorem center_two_diff_le {r : ℝ} (hr : 1 < r) {f : Idele K → ℂ}
    (hf : Tate.Regular f) (a : Idele K) :
    centerMass (Tate.centered f a) r ≤ centerCost r (moduleCharacter a) * centerMass f r := by
  have ht := moduleCharacter_pos a
  have h₁ := center_diff_le hr hf a 1
  have h₂ := center_diff_le hr (hf.diff a 1) a (moduleCharacter a)
  rw [norm_one, one_mul] at h₁
  rw [Complex.norm_of_nonneg ht.le] at h₂
  unfold centerCost
  rw [mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

/-- Bound a centered pair throughout a vertical strip using positive
Mellin parameters on both sides of the functional equation. -/
private theorem center_strip_le {r : ℝ} (hr : 1 < r) {f g : Idele K → ℂ}
    (hf : Tate.Regular f) (hg : Tate.Regular g) (hp : Tate.Pair f g 0 0)
    {s : ℂ} (hs : |s.re| ≤ r) :
    ‖Tate.zeta f 1 s‖ ≤ centerMass f r + centerMass g (1+r) := by
  have hsides := abs_le.mp hs
  have hi : Integrable (Tate.twist f 1 (r : ℂ)) (classSlice K) :=
    hf.int _ (by simpa)
  let G := Tate.twist g 1 ((1+r : ℝ) : ℂ)
  have hgper : Idele.Periodic G := hg.periodic_twist 1 _
  have hgin : Integrable G (classSlice K) := hg.int _ (by simp; linarith)
  have he : Tate.twist f 1 (-(r : ℂ)) = fun x => G x⁻¹ := by
    simpa only [G, inv_one, sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_one] using
      hp.center_twist 1 (-(r : ℂ))
  have hj : Integrable (Tate.twist f 1 (-(r : ℂ))) (classSlice K) := by
    rw [he]
    exact hgper.invert.1.mpr hgin
  have hinv : (∫ x, ‖Tate.twist f 1 (-(r : ℂ)) x‖ ∂classSlice K) = centerMass g (1+r) := by
    rw [he]
    exact (Thesis.invert (Idele.domain K) (fun x => ‖G x‖)
      (fun h x => congrArg Norm.norm (hgper.smul h x))).2
  unfold Tate.zeta
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hp.center_integrable 1 hf hg s).norm (hi.norm.add hj.norm) ?_).trans_eq ?_
  · intro x
    simp only [Tate.twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
      Complex.ofReal_re, ← mul_add]
    have hx := moduleCharacter_pos x
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total 1 (moduleCharacter x) with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hsides.2) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge hx h hsides.1)
  · exact (integral_add hi.norm hj.norm).trans (congrArg (fun y => centerMass f r + y) hinv)

/-- The constant depends only on the strip width and the modulus of the
centering idèle. All dependence on the field is in the two positive moments. -/
theorem center_bound (r t : ℝ) (hr : 1 < r) (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f g : Idele K → ℂ),
      Tate.ZetaPair f g → ∀ a : Idele K, Idele.moduleCharacter a = t →
      ∀ s : ℂ, |s.re| ≤ r → ‖Tate.zeta (Tate.centered f a) 1 s‖ ≤ C *
        ((∫ x, ‖Tate.twist f 1 (r:ℂ) x‖ ∂Idele.classSlice K) +
         (∫ x, ‖Tate.twist g 1 ((1+r:ℝ):ℂ) x‖ ∂Idele.classSlice K)) := by
  let C := max (centerCost r t) (centerCost (1+r) t⁻¹)
  have hc : 1 ≤ C := by
    refine le_trans ?_ (le_max_left _ _)
    unfold centerCost
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hc, ?_⟩
  intro K _ _ f g h a ha s hs
  obtain ⟨_, _, hp⟩ := h.pair
  have hb := center_strip_le hr (h.left.centered a) (h.right.centered a⁻¹) (hp.centered a) hs
  have hL := center_two_diff_le hr h.left a
  have hR := center_two_diff_le (show 1 < 1+r by linarith) h.right a⁻¹
  rw [ha] at hL
  rw [map_inv, ha] at hR
  rw [mul_add]
  refine hb.trans (add_le_add (hL.trans ?_) (hR.trans ?_))
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (centerMass_nonneg f r)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (centerMass_nonneg g (1+r))

end

end HBFixed
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1 as ported
in the B05 extended Riemann hypothesis modules.
-/

noncomputable section
namespace HBFixed

open Filter MeasureTheory Set NumberField
open OAI.NumberTheory.Transcendence.Arith
open CFT Thesis Idele
open scoped Classical Topology


/-!
# Uniform auxiliary bounds on an outer circle

For the entire pole-removed Dedekind zeta function, use the circle of
radius B − 1/4 about B. The real part of its points is at least 1/4.
We choose an idèle of module exp(1/B). Its two centering factors are
nonzero on that circle, with a quotient bound independent of the field.
-/

namespace Growth

/-- A centering factor depending only on the radius parameter. -/
def cut (B : ℝ) (s : ℂ) : ℂ := 1 - Complex.exp (((-B⁻¹ : ℝ) : ℂ) * s)

private lemma cut_ne {B : ℝ} (hB : 0 < B) {z : ℂ} (hz : z ≠ 0)
    (hi : |z.im| ≤ B) : cut B z ≠ 0 := by
  have hv : |(((-B⁻¹ : ℝ) : ℂ) * z).im| ≤ 1 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      abs_mul, abs_neg, abs_inv, abs_of_pos hB]
    exact (inv_mul_le_iff₀ hB).2 (by simpa using hi)
  have hp := Real.pi_gt_three
  have hh := abs_le.mp hv
  intro he
  have he' := (sub_eq_zero.mp he).symm
  have he'' : (((-B⁻¹ : ℝ) : ℂ) * z) = 0 :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hh.1]) (by linarith [hh.2])
      (by simp; linarith) (by simp; linarith) (by simpa using he')
  exact mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr (inv_ne_zero hB.ne')) hz he''

lemma circle_re {B : ℝ} (hB : 1 < B) {s : ℂ}
    (hs : s ∈ Metric.sphere (B : ℂ) (B - 1/4)) : |s.re| ≤ 2*B := by
  rw [Metric.mem_sphere, dist_eq_norm] at hs
  have h' := norm_add_le (s - B) (B : ℂ)
  rw [sub_add_cancel, hs, Complex.norm_of_nonneg (by linarith : 0 ≤ B)] at h'
  exact (Complex.abs_re_le_norm s).trans (by linarith)

private lemma denom_ne {B : ℝ} (hB : 1 < B) {s : ℂ}
    (hs : s ∈ Metric.sphere (B : ℂ) (B - 1/4)) :
    cut B s * cut B (s-1) ≠ 0 := by
  have hB' : 0 < B := by linarith
  rw [Metric.mem_sphere, dist_comm, dist_eq_norm] at hs
  have hi : |s.im| ≤ B := by
    have h := Complex.abs_im_le_norm ((B : ℂ) - s)
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, hs] at h
    linarith
  refine mul_ne_zero (cut_ne hB' ?_ hi) (cut_ne hB' ?_ (by simpa using hi))
  · rintro rfl
    rw [sub_zero, Complex.norm_of_nonneg hB'.le] at hs
    linarith
  · intro h
    rw [sub_eq_zero.mp h, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (by linarith : 0 ≤ B - 1)] at hs
    linarith

/-- The pole-removing quotient is uniformly bounded on the outer circle. -/
theorem quotient_bound (B : ℝ) (hB : 1 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Metric.sphere (B : ℂ) (B - 1/4),
      ‖(s-1) / (cut B s * cut B (s-1))‖ ≤ C := by
  have hN : Continuous (fun s : ℂ => s - 1) := by fun_prop
  have hD : Continuous (fun s : ℂ => cut B s * cut B (s-1)) := by unfold cut; fun_prop
  have hc : ContinuousOn (fun s : ℂ => (s-1) / (cut B s * cut B (s-1)))
      (Metric.sphere (B : ℂ) (B - 1/4)) :=
    hN.continuousOn.div hD.continuousOn fun _ hs => denom_ne hB hs
  obtain ⟨C,hC⟩ := (isCompact_sphere ..).exists_bound_of_continuousOn hc
  exact ⟨max 1 C, le_max_left .., fun s hs => (hC s hs).trans (le_max_right ..)⟩

private lemma count_places (K : Type) [Field K] [NumberField K] :
    Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    ← InfinitePlace.card_add_two_mul_card_eq_rank]
  omega

/-- Each of the two possible archimedean factors has an entire inverse. -/
theorem invArch_bound (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K],
      ∀ s ∈ Metric.sphere (B : ℂ) (B - 1/4),
      ‖(1 : Hecke K).invArch s‖ ≤ C ^ Module.finrank ℚ K := by
  have h₁ := Complex.differentiable_Gammaℝ_inv.continuous
  have h₂ : Continuous (fun s : ℂ => ((Real.pi : ℂ) * Complex.Gammaℂ s)⁻¹) := by
    simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact continuous_const.mul (h₁.mul (h₁.comp (continuous_id.add_const _)))
  have hc := isCompact_sphere (B : ℂ) (B - 1/4)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn h₂.continuousOn
  let C := max 1 (max A D)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C,hC,?_⟩
  intro K _ _ s hs
  have h (w : InfinitePlace K) : ‖((1 : Hecke K).gammaFactor w s)⁻¹‖ ≤ C := by
    unfold Hecke.gammaFactor
    split
    · rw [Hecke.parityBit_one, Nat.cast_zero, add_zero]
      exact (hA s hs).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (hD s hs).trans ((le_max_right ..).trans (le_max_right ..))
  rw [Hecke.invArch, norm_prod]
  calc
    _ ≤ ∏ _w : InfinitePlace K, C :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => h w)
    _ = C ^ Fintype.card (InfinitePlace K) := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ _ := pow_le_pow_right₀ hC (count_places K)

private lemma delta_eq {K : Type} [Field K] [NumberField K] {B : ℝ}
    {a : Idele K} (ha : moduleCharacter a = Real.exp B⁻¹) (s : ℂ) :
    Tate.delta 1 a s = cut B s := by
  simp only [Tate.delta, Hecke.zetaTwist_apply, Hecke.one_apply,
    Complex.cpow_def_of_ne_zero (Tate.mc_ne _), ← Complex.ofReal_log (moduleCharacter_pos _).le]
  change 1 - (1 : ℂ) * _ = _
  rw [one_mul, map_inv, ha, Real.log_inv, Real.log_exp]
  rfl

/-- Center the Mellin transform before extending the identity analytically.
This avoids division by the artificial zeros of the centering factor. -/
private lemma centered_identity {K : Type} [Field K] [NumberField K] (a : Idele K)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s-1) * dedekindZeta K s) :
    (fun s => Tate.denom 1 a s * g s) =
      (fun s => (s-1) * (1 : Hecke K).invArch s *
        Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 s) := by
  let ψ : Hecke K := 1
  have hp := ψ.test_standard.zetaPair
  have hi (s : ℂ) : AnalyticAt ℂ (fun z => z - 1) s := by fun_prop
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (2 : ℂ))
    (fun s _ => (Tate.denom_analytic ..).mul (hg.analyticAt s))
    (fun s _ => ((hi s).mul (ψ.analyticAt_invArch s)).mul (hp.center_analytic 1 a s)) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hid : ψ.invArch s * Tate.zeta (thetaStar ψ.standard) ψ s = dedekindZeta K s := by
    rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K hs]
    exact ψ.standard_product (zero_lt_one.trans hs) (ψ.L_empty_hasProd hs)
      (ψ.test_standard.unfolded ψ hs).2
  change Tate.denom ψ a s * g s =
    (s - 1) * ψ.invArch s * Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ s
  rw [he s hs, ← hid, hp.left.zeta_centered ψ a hs]
  ring

/-- Exact formula on the outer circle, where the denominator is nonzero. -/
theorem on_circle {K : Type} [Field K] [NumberField K] {B : ℝ} (hB : 1 < B)
    {a : Idele K} (ha : moduleCharacter a = Real.exp B⁻¹)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s-1) * dedekindZeta K s)
    {s : ℂ} (hs : s ∈ Metric.sphere (B : ℂ) (B - 1/4)) :
    g s = (s-1) / (cut B s * cut B (s-1)) * (1 : Hecke K).invArch s *
      Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 s := by
  have h := congrFun (centered_identity a hg he) s
  rw [Tate.denom, delta_eq ha, delta_eq ha] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (denom_ne hB hs), mul_comm]
  exact h

end Growth
end HBFixed
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
-/

/-!
# Uniform growth of the pole-removed Dedekind zeta function

Throughout a fixed disc, the only field dependence in the logarithmic
upper bound comes from the degree and a common denominator for the
trace-dual lattice. The proof uses a fixed contour and a centered Mellin
transform, so no estimates at increasing imaginary parts are needed.
-/

noncomputable section
namespace HBFixed

open Filter MeasureTheory Set NumberField
open OAI.NumberTheory.Transcendence.Arith
open CFT Thesis Idele
open scoped Classical Topology

namespace Growth

/-- Absorb the constants and the factors raised to the degree into exp(W n log d).
The two positive integrals are bounded by U^n and (d^r V)^n. -/
private lemma pack {A G C U V : ℝ} (hA : 1 ≤ A) (hG : 1 ≤ G)
    (hC : 1 ≤ C) (hU : 1 ≤ U) (hV : 1 ≤ V) {r : ℝ} (hr : 0 < r) :
    ∃ W : ℝ, 0 < W ∧ ∀ (d : ℝ), 2 ≤ d → ∀ n : ℕ, 0 < n →
      A * G^n * (C * (U^n + (d^r)^n * V^n)) ≤
      Real.exp (W * (n : ℝ) * Real.log d) := by
  let H := A * G * (C * (U+V))
  have hH : 1 ≤ H := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hG) ?_
    exact one_le_mul_of_one_le_of_one_le hC (by linarith)
  have h₁ := Real.log_nonneg hH
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ := div_nonneg h₁ h₂.le
  refine ⟨Real.log H / Real.log 2 + r, add_pos_of_nonneg_of_pos h₃ hr, ?_⟩
  intro d hd n hn
  have hd₀ : 0 < d := by linarith
  have hdn : 1 ≤ (d^r)^n := one_le_pow₀ (Real.one_le_rpow (by linarith) hr.le)
  have hU₀ : 0 ≤ U := by linarith
  have hV₀ : 0 ≤ V := by linarith
  have hA' : A ≤ A^n := by simpa using pow_le_pow_right₀ hA hn
  have hC' : C ≤ C^n := by simpa using pow_le_pow_right₀ hC hn
  have hsum : U^n + (d^r)^n * V^n ≤ (d^r)^n * (U+V)^n := by
    calc
      _ ≤ (d^r)^n * U^n + (d^r)^n * V^n := by
        exact add_le_add_left (le_mul_of_one_le_left (pow_nonneg hU₀ n) hdn) _
      _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (pow_add_pow_le hU₀ hV₀ hn.ne') (by positivity)
  have hlog : Real.log H ≤ Real.log H / Real.log 2 * Real.log d := by
    calc
      _ = Real.log H / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ h₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hd) h₃
  calc
    _ ≤ A^n * G^n * (C^n * ((d^r)^n * (U+V)^n)) := by gcongr
    _ = H^n * (d^r)^n := by unfold H; simp only [mul_pow]; ring
    _ ≤ _ := by
      have hH₀ : 0 < H := zero_lt_one.trans_le hH
      rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_rpow hd₀]
      calc
        _ ≤ (n:ℝ) * (Real.log H / Real.log 2 * Real.log d) +
            (n:ℝ) * (r * Real.log d) := by gcongr
        _ = _ := by ring

/-- Return from the auxiliary circle to the smaller requested disc. -/
private lemma maximum {B R M : ℝ} (hR : R < B - 1/2)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hc : ∀ z ∈ Metric.sphere (B : ℂ) (B-1/4), ‖g z‖ ≤ M) :
    ∀ s ∈ Metric.closedBall (B:ℂ) R, ‖g s‖ ≤ M := by
  intro s hs
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.closedBall (B:ℂ) (B-1/4)) Metric.isBounded_closedBall hg.diffContOnCl
  · rwa [frontier_closedBall']
  · exact subset_closure (Metric.closedBall_subset_closedBall (by linarith : R ≤ B-1/4) hs)

end Growth

open Growth

/-- On a fixed compact disc we obtain a logarithmic bound of order n log D,
where n is the degree and D clears the trace-dual lattice. -/
theorem compact_growth : CompactGrowth := by
  intro B R hB _ hR
  let r := 2*B
  have hr : 1 < r := by unfold r; linarith
  have hr' : 1 < 1+r := by linarith
  obtain ⟨A,hA,hquot⟩ := quotient_bound B hB
  obtain ⟨G,hG,harch⟩ := invArch_bound B
  obtain ⟨C,hC,hcenter⟩ := center_bound r (Real.exp B⁻¹) hr (Real.exp_pos _)
  obtain ⟨U,hU,hstd⟩ := standard_bound r hr
  obtain ⟨V,hV,hdual⟩ := standard_bound (1+r) hr'
  obtain ⟨W,hW,hpack⟩ := pack hA hG hC hU hV (zero_lt_one.trans hr')
  refine ⟨W,hW,?_⟩
  intro K _ _ D hD hclear g hg he
  obtain ⟨a,ha,-⟩ := Tate.exists_exp (1 : Hecke K) B⁻¹
  refine maximum hR hg ?_
  intro s hs
  have hcent := hcenter K _ _ (1 : Hecke K).test_standard.zetaPair a ha s (circle_re hB hs)
  have hdual' := (dual_bound K D hD hclear _ hr').trans
    (mul_le_mul_of_nonneg_left (hdual K) (by positivity))
  have hb := hcent.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hstd K) hdual') (zero_le_one.trans hC))
  rw [on_circle hB ha hg he hs, norm_mul, norm_mul]
  refine le_trans ?_ (hpack D (by exact_mod_cast hD) _ Module.finrank_pos)
  exact mul_le_mul (mul_le_mul (hquot s hs) (harch K s hs)
    (norm_nonneg _) (zero_le_one.trans hA)) hb (norm_nonneg _)
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hG) _))

end HBFixed
end
end
