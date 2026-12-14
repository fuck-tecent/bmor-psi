import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorArcs
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticRanges

noncomputable section
namespace KawadaWooley.QuarticPrimeMinor
open MeasureTheory Finset Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open KawadaQuarticMajorArcs QuarticRanges

/-- The six factors of G₁ have multiplicities (1,1,1,1,2). -/
def j6 : Fin 6 → Fin 5 := ![0,1,2,3,4,4]

def G (P α : ℝ) : ℂ := ∏ i : Fin 6, primeBlock (size P (j6 i)) α

def F (P α : ℝ) : ℂ := ∏ i : Fin 6, fj P (j6 i) α

private theorem expand {r : ℕ} (A : Fin r → Finset ℕ) (α : ℝ) :
    (∏ i, genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) (A i) α) =
    genExpSum (fun _ => 1) (fun v : Fin r → ℕ => ∑ i, (v i:ℤ)^4)
      (Fintype.piFinset A) α := by
  simp only [genExpSum,one_mul,prod_univ_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← e_sum,← Finset.mul_sum]
  simp

/-- Removing the prime restriction can only increase the squared mean of a product
of unweighted quartic sums, even with repeated ranges. -/
theorem product_mean_mono {r : ℕ} (A B : Fin r → Finset ℕ) (h : ∀ i, A i ⊆ B i) :
    (∫ α in (0:ℝ)..1, ‖∏ i, genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) (A i) α‖^2) ≤
     ∫ α in (0:ℝ)..1, ‖∏ i, genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) (B i) α‖^2 := by
  simp_rw [expand]
  apply evenMoment_mono (s := 1)
  intro u hu
  exact Fintype.mem_piFinset.mpr fun i => h i (Fintype.mem_piFinset.mp hu i)

/-- Prime-to-integer comparison preceding (5.8) and the five comparisons after (5.10). -/
theorem prime_mean_comparisons (P : ℝ) :
    (∫ α in (0:ℝ)..1, ‖G P α‖^2) ≤ (∫ α in (0:ℝ)..1, ‖F P α‖^2) ∧
    ∀ j : Fin 5, (∫ α in (0:ℝ)..1, ‖primeBlock (size P j) α * G P α‖^2) ≤
      ∫ α in (0:ℝ)..1, ‖fj P j α * F P α‖^2 := by
  have hm {r : ℕ} (Q : Fin r → ℝ) := product_mean_mono
    (fun i => primeDyadic (Q i)) (fun i => dyadic (Q i)) (fun i => filter_subset _ _)
  constructor
  · exact hm (fun i : Fin 6 => size P (j6 i))
  · intro j
    have h := hm (Fin.cons (size P j) (fun i : Fin 6 => size P (j6 i)))
    simp only [Fin.prod_univ_succ (n := 6),Fin.cons_zero,Fin.cons_succ] at h
    exact h

theorem norm_integrand (P α : ℝ) (n : ℕ) :
    ‖primeIntegrand P n α‖ = ‖primeBlock P α‖^2 * ‖G P α‖^2 := by
  simp only [primeIntegrand,norm_mul,norm_e,mul_one]
  have he : (∏ i, primeBlock (fourteenScales P i) α) = (primeBlock P α)^2 * (G P α)^2 := by
    norm_num [fourteenScales,KawadaQuarticIntegral.scales,KawadaQuarticIntegral.exponent,
      G,j6,size,rangeExponent,Fin.prod_univ_succ]
    ring
  rw [he,norm_mul,norm_pow,norm_pow]

private theorem G_cont (P : ℝ) : Continuous (G P) := by
  have h (i : Fin 6) : Continuous (primeBlock (size P (j6 i))) := continuous_genExpSum _ _ _
  unfold G
  fun_prop

private theorem G_period (P : ℝ) : Function.Periodic (G P) 1 := by
  intro x
  apply prod_congr rfl
  intro i _
  exact periodic_genExpSum _ _ _ x

private theorem full_mean (P a : ℝ) :
    (∫ α in Set.Icc a (a+1), ‖G P α‖^2) = ∫ α in (0:ℝ)..1, ‖G P α‖^2 := by
  have h : Function.Periodic (fun α => ‖G P α‖^2) 1 := fun x => congrArg (fun z : ℂ => ‖z‖^2) (G_period P x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
  simpa only [zero_add] using h.intervalIntegral_add_eq a 0

/-- Larger, denominator-dependent arcs, allowing every integral translate so that the
narrower and wider arcs may use the same fundamental interval. -/
def intermediate (P : ℝ) : Set ℝ :=
  ⋃ q ∈ majorArcDenoms (P^(1/4:ℝ)), ⋃ a : ℤ, ⋃ _ : a.natAbs.Coprime q,
    majorArcScaled q a (P^(1/4:ℝ)) (P^4)

private theorem measurable_intermediate (P : ℝ) : MeasurableSet (intermediate P) := by
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => measurableSet_majorArc q a _

/-- A rational approximant outside M obeys the denominator-or-offset bound needed for (5.4). -/
theorem outer_denominator {P α : ℝ} (hP : 0 < P) (hα : α ∉ intermediate P)
    {q : ℕ} (hq : 0 < q) (a : ℤ) (hcop : a.natAbs.Coprime q) :
    P^(1/4:ℝ) ≤ (q:ℝ) + P^4 * |(q:ℝ)*α-a| := by
  let T := P^(1/4:ℝ)
  have ht : 0 < T := Real.rpow_pos_of_pos hP _
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  by_cases hQ : T < q
  · exact hQ.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (abs_nonneg _)))
  · have hden : q ∈ majorArcDenoms T := mem_Icc.mpr ⟨hq,Nat.le_floor (le_of_not_gt hQ)⟩
    have hn : α ∉ majorArcScaled q a T (P^4) := by
      intro ha
      exact hα (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hden,Set.mem_iUnion.mpr
        ⟨a,Set.mem_iUnion.mpr ⟨hcop,ha⟩⟩⟩⟩)
    rw [majorArcScaled,mem_majorArc_iff] at hn
    have hh := (div_lt_iff₀ (by positivity : 0 < (q:ℝ)*(P^4/T))).mp (lt_of_not_ge hn)
    have he : |(q:ℝ)*α-a| = (q:ℝ)*|α-(a:ℝ)/q| := by
      rw [show (q:ℝ)*α-a = (q:ℝ)*(α-a/q) by field_simp, abs_mul, abs_of_pos hqr]
    rw [he]
    have hh' : T < |α-(a:ℝ)/q| *((q:ℝ)*P^4) := by
      rw [show (q:ℝ)*(P^4/T) = ((q:ℝ)*P^4)/T by ring,
        ← mul_div_assoc,lt_div_iff₀ ht,one_mul] at hh
      exact hh
    change T ≤ _
    nlinarith only [hh',hqr]

/-- The dissection (5.5) on the project's shifted unit interval.
Outside M the first prime sum has bound A. Inside M it has bound A+B Ψ^{1/4}.
The second term is an integral only over the intermediate arcs. -/
theorem minor_dissection (P L H : ℝ) (n : ℕ) (Ψ : ℝ → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hψ : ∀ α ∈ minorArcsFixed L H ∩ intermediate P, 0 ≤ Ψ α)
    (hs : ∀ α ∈ minorArcsFixed L H \ intermediate P, ‖primeBlock P α‖ ≤ A)
    (hm : ∀ α ∈ minorArcsFixed L H ∩ intermediate P,
      ‖primeBlock P α‖ ≤ A+B*(Ψ α)^(1/4:ℝ))
    (hi : IntegrableOn (fun α => (Ψ α)^(1/2:ℝ) * ‖G P α‖^2)
      (minorArcsFixed L H ∩ intermediate P)) :
    ‖minorArcIntegralFixed (primeIntegrand P n) L H‖ ≤
      2*A^2*(∫ α in (0:ℝ)..1, ‖G P α‖^2) +
      2*B^2*∫ α in minorArcsFixed L H ∩ intermediate P,
        (Ψ α)^(1/2:ℝ)*‖G P α‖^2 := by
  classical
  let U := minorArcsFixed L H
  let M := intermediate P
  let T := fun α => ‖G P α‖^2
  let W := fun α => (Ψ α)^(1/2:ℝ)*T α
  let a := -(1/H)
  have hu : MeasurableSet U := measurableSet_minorArcsFixed _ _
  have hmset : MeasurableSet M := measurable_intermediate P
  have hI : U ⊆ Set.Icc a (a+1) := by
    simpa only [a,sub_eq_neg_add] using minorArcsFixed_subset_Icc L H
  have hTi : IntegrableOn T (Set.Icc a (a+1)) := ((G_cont P).norm.pow 2).integrableOn_Icc
  have hWi : IntegrableOn (M.indicator W) U := by
    change Integrable (M.indicator W) (volume.restrict U)
    rw [integrable_indicator_iff hmset,IntegrableOn,Measure.restrict_restrict hmset,Set.inter_comm]
    exact hi
  have hn : IntegrableOn (fun α => ‖primeBlock P α‖^2 * T α) U :=
    (((continuous_genExpSum _ _ _ : Continuous (primeBlock P)).norm.pow 2).mul
      ((G_cont P).norm.pow 2)).integrableOn_Icc.mono_set hI
  have hp (α : ℝ) (ha : α ∈ U) :
      ‖primeBlock P α‖^2*T α ≤ (2*A^2)*T α+(2*B^2)*M.indicator W α := by
    have ht : 0 ≤ T α := sq_nonneg _
    by_cases hα : α ∈ M
    · rw [Set.indicator_of_mem hα]
      have hx := hψ α ⟨ha,hα⟩
      have hj := hm α ⟨ha,hα⟩
      have hy : ((Ψ α)^(1/4:ℝ))^2 = (Ψ α)^(1/2:ℝ) := by
        rw [← Real.rpow_two,← Real.rpow_mul hx]; norm_num
      have hz := sq_le_sq' (by linarith only [hA,norm_nonneg (primeBlock P α),mul_nonneg hB (Real.rpow_nonneg hx (1/4:ℝ))]) hj
      have hh : ‖primeBlock P α‖^2 ≤ 2*A^2+2*B^2*(Ψ α)^(1/2:ℝ) := by
        rw [← hy]
        nlinarith only [hz,sq_nonneg (A-B*(Ψ α)^(1/4:ℝ))]
      exact (mul_le_mul_of_nonneg_right hh ht).trans_eq (by dsimp [W]; ring)
    · rw [Set.indicator_of_notMem hα, mul_zero,add_zero]
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hs α ⟨ha,hα⟩) 2
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg A]) ht
  have hfull := setIntegral_mono_set hTi (Eventually.of_forall (fun x => sq_nonneg _)) (Eventually.of_forall hI)
  have hn1 := norm_integral_le_integral_norm (μ := volume.restrict U) (primeIntegrand P n)
  simp_rw [norm_integrand] at hn1
  apply hn1.trans
  calc
    _ ≤ ∫ α in U, (2*A^2)*T α+(2*B^2)*M.indicator W α :=
      setIntegral_mono_on hn (by
        simpa only [IntegrableOn,Pi.add_def] using
          ((hTi.mono_set hI).const_mul (2*A^2)).add (hWi.const_mul (2*B^2))) hu hp
    _ = (2*A^2)*(∫ α in U, T α)+(2*B^2)*∫ α in U ∩ M, W α := by
      rw [integral_add ((hTi.mono_set hI).const_mul _) (hWi.const_mul _),
        integral_const_mul,integral_const_mul, integral_indicator hmset,
        Measure.restrict_restrict hmset,Set.inter_comm]
    _ ≤ _ := by
      rw [← full_mean P a]
      exact add_le_add (mul_le_mul_of_nonneg_left hfull (by positivity : 0 ≤ 2*A^2)) le_rfl

/-- Two-sided prime counts on the exact real dyadic interval used by the sums. -/
theorem dyadic_prime_mass :
    ∀ᶠ R : ℝ in atTop, R/4 ≤ ((primeDyadic R).card:ℝ)*Real.log R ∧
      ((primeDyadic R).card:ℝ)*Real.log R ≤ 4*R := by
  have hh := Chebyshev.tendsto_theta_div_atTop
  have hd : Tendsto (fun R : ℝ => Chebyshev.theta (2*R)/(2*R)) atTop (nhds 1) :=
    hh.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_ge_atTop (2:ℝ),hd.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ)<1)),
    hd.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    hh.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<5/4))] with R hR h2 h3 h1
  have hr : 0 < R := by linarith
  have h := Nat.primesLE_mono (Nat.floor_mono (show R ≤ 2*R by linarith))
  have hset : Nat.primesLE ⌊2*R⌋₊ \ Nat.primesLE ⌊R⌋₊ = primeDyadic R := by
    ext q
    by_cases hp : q.Prime <;> simp [primeDyadic, Nat.mem_primesLE, hp]
    omega
  have he : Chebyshev.theta (2*R)-Chebyshev.theta R = ∑ q ∈ primeDyadic R, Real.log q := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,← sum_sdiff_eq_sub h,hset]
  have hs (q : ℕ) (hq : q ∈ primeDyadic R) : R < (q:ℝ) ∧ (q:ℝ) ≤ 2*R := by
    have hm := mem_Ioc.mp (mem_filter.mp hq).1
    exact ⟨Nat.lt_of_floor_lt hm.1,(Nat.le_floor_iff (by positivity)).mp hm.2⟩
  have hlow : (primeDyadic R).card * Real.log R ≤ Chebyshev.theta (2*R)-Chebyshev.theta R := by
    rw [he]
    simpa using sum_le_sum (s := primeDyadic R) (fun q hq => Real.log_le_log hr (hs q hq).1.le)
  have hup : Chebyshev.theta (2*R)-Chebyshev.theta R ≤ (primeDyadic R).card * (2*Real.log R) := by
    rw [he]
    have hlog : Real.log (2*R) ≤ 2*Real.log R := by
      rw [Real.log_mul (by norm_num) hr.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hR]
    simpa using sum_le_sum (s := primeDyadic R) (fun q hq =>
      (Real.log_le_log (hr.trans (hs q hq).1) (hs q hq).2).trans hlog)
  change 7/8 < Chebyshev.theta (2*R)/(2*R) at h2
  change Chebyshev.theta (2*R)/(2*R) < 2 at h3
  change Chebyshev.theta R/R < 5/4 at h1
  constructor
  · linarith [(lt_div_iff₀ (by positivity : 0<2*R)).mp h2,(div_lt_iff₀ hr).mp h1]
  · linarith [(div_lt_iff₀ (by positivity : 0<2*R)).mp h3,Chebyshev.theta_nonneg R]

private theorem exponent_bounds (j : Fin 5) : 1/4 ≤ rangeExponent j ∧ rangeExponent j ≤ 1 := by
  fin_cases j <;> norm_num [rangeExponent]

private theorem mass_prod (P : ℝ) :
    (∏ i : Fin 6, cardinality (size P (j6 i))) = mass P := by
  simp [j6,mass,Fin.prod_univ_succ]
  ring

theorem norm_G_zero (P : ℝ) : ‖G P 0‖ = ∏ i : Fin 6, ((primeDyadic (size P (j6 i))).card:ℝ) := by
  simp [G,primeBlock,genExpSum,primeDyadic,norm_prod]

/-- Equation (5.8), uniformly for sufficiently large P, with explicit constants. -/
theorem G_zero_comparison :
    ∀ᶠ P : ℝ in atTop, mass P ≤ 8^6 * (‖G P 0‖*(Real.log P)^6) ∧
      ‖G P 0‖*(Real.log P)^6 ≤ 32^6 * mass P := by
  have he (j : Fin 5) : Tendsto (fun P : ℝ => size P j) atTop atTop :=
    tendsto_rpow_atTop (by linarith [(exponent_bounds j).1])
  have hu := Filter.eventually_all.mpr (fun j : Fin 5 => (he j).eventually dyadic_prime_mass)
  filter_upwards [eventually_ge_atTop (2:ℝ),hu] with P hP h
  have hp : 0 < P := by linarith
  have hl : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  let u (i : Fin 6) := cardinality (size P (j6 i))
  let v (i : Fin 6) := ((primeDyadic (size P (j6 i))).card:ℝ) * Real.log P
  have hscale (i : Fin 6) : u i ≤ 8*v i ∧ v i ≤ 32*u i := by
    let j := j6 i
    have hR := dyadic_card_bounds (size_ge_one (by linarith : 1 ≤ P) j)
    have hlR : Real.log (size P j) = rangeExponent j * Real.log P := Real.log_rpow hp _
    have hcmp := h j
    change _ ∧ ((primeDyadic (size P j)).card:ℝ)*Real.log (size P j) ≤ 4*size P j at hcmp
    have hlogs : Real.log (size P j) ≤ Real.log P ∧ Real.log P ≤ 4*Real.log (size P j) := by
      rw [hlR]
      constructor
      · exact (mul_le_mul_of_nonneg_right (exponent_bounds j).2 hl).trans_eq (one_mul _)
      · linarith only [mul_le_mul_of_nonneg_right (exponent_bounds j).1 hl]
    have hc : 0 ≤ ((primeDyadic (size P j)).card:ℝ) := by positivity
    change cardinality (size P j) ≤ 8*(_*_) ∧ _*_ ≤ 32*cardinality (size P j)
    constructor
    · linarith only [hR.2,hcmp.1,mul_le_mul_of_nonneg_left hlogs.1 hc]
    · linarith only [hR.1,hcmp.2,mul_le_mul_of_nonneg_left hlogs.2 hc]
  have hnonU (i : Fin 6) : 0 ≤ u i := Nat.cast_nonneg _
  have hnonV (i : Fin 6) : 0 ≤ v i := mul_nonneg (Nat.cast_nonneg _) hl
  have ha := prod_le_prod₀ (s := univ) (fun i _ => hnonU i) (fun i _ => (hscale i).1)
  have hb := prod_le_prod₀ (s := univ) (fun i _ => hnonV i) (fun i _ => (hscale i).2)
  simpa only [u,v,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mass_prod,← norm_G_zero] using And.intro ha hb

/-- The numerical power saving (5.9), including the twelve powers of log from
the two occurrences of G₁(0). The slack is 271/1776000. -/
theorem first_error_power_saving {η : ℝ} (hη : η < 271/1776000) :
    ∀ᶠ P : ℝ in atTop, P^(31/16+η:ℝ)*mass P ≤
      (64*8^12)*‖G P 0‖^2 * P^(-(501/250):ℝ) := by
  let δ := 271/1776000-η
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hd := (isLittleO_log_rpow_rpow_atTop (12:ℝ) hδ).bound zero_lt_one
  filter_upwards [G_zero_comparison,hd,eventually_ge_atTop (2:ℝ)] with P hG hL hP
  have hp : 0 < P := by linarith
  have hl : 0 < Real.log P := Real.log_pos (by linarith)
  change ‖(Real.log P)^(12:ℝ)‖ ≤ 1 * ‖P^δ‖ at hL
  norm_num only [Real.rpow_ofNat,Real.norm_of_nonneg (pow_nonneg hl.le 12),one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hL
  let a := (31/16:ℝ)+η
  let b := (501/250:ℝ)
  have hexp : a+b+δ = 56003/14208 := by dsimp [a,b,δ]; ring
  have hM := (mass_bounds (by linarith : 1 ≤ P)).1
  have hL' : P^(a+b)*(Real.log P)^12 ≤ 64*mass P := by
    apply (mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hp.le (a+b))).trans
    rw [← Real.rpow_add hp,hexp]
    exact hM
  have hm : 0 ≤ mass P := by unfold mass cardinality; positivity
  have hG2 := pow_le_pow_left₀ hm hG.1 2
  have hclear : (P^a*mass P*P^b)*(Real.log P)^12 ≤
      (64*8^12)*‖G P 0‖^2*(Real.log P)^12 := by
    calc
      _ = (P^(a+b)*(Real.log P)^12)*mass P := by rw [Real.rpow_add hp a b]; ring
      _ ≤ (64*mass P)*mass P := mul_le_mul_of_nonneg_right hL' hm
      _ ≤ _ := by nlinarith only [hG2]
  have hs := (mul_le_mul_iff_left₀ (pow_pos hl 12)).mp hclear
  change P^a * mass P ≤ 64*8^12*‖G P 0‖^2 * P^(-b)
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp b)]
  exact hs

/-- The K₁ mean-value estimate from Lemma 4.3 implies the precise error in (5.9). -/
theorem first_error_from_mean {κ ε C : ℝ} (hC : 0 ≤ C) (hκε : κ+ε < 271/1776000)
    (hmean : ∀ᶠ P : ℝ in atTop, (∫ α in (0:ℝ)..1, ‖F P α‖^2) ≤ C * P^ε * mass P) :
    ∀ᶠ P : ℝ in atTop, P^(31/16+κ:ℝ)*(∫ α in (0:ℝ)..1, ‖G P α‖^2) ≤
      C*(64*8^12)*‖G P 0‖^2*P^(-(501/250):ℝ) := by
  filter_upwards [hmean,first_error_power_saving hκε,eventually_gt_atTop (0:ℝ)] with P hm hp hP
  calc
    _ ≤ P^(31/16+κ:ℝ)*(C*P^ε*mass P) :=
      mul_le_mul_of_nonneg_left ((prime_mean_comparisons P).1.trans hm) (Real.rpow_nonneg hP.le _)
    _ = C * (P^(31/16+(κ+ε):ℝ)*mass P) := by
      rw [← add_assoc,Real.rpow_add hP (31/16+κ) ε]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)

private theorem dist_mul {α : ℝ} {q : ℕ} (hq : 0 < q) (a : ℤ) :
    |(q:ℝ)*α-a| = (q:ℝ)*|α-(a:ℝ)/q| := by
  have hr : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [show (q:ℝ)*α-a = (q:ℝ)*(α-a/q) by field_simp,abs_mul,abs_of_pos hr]

/-- Even on the overlapping intermediate arcs, every rational centre is separated
from the fixed major arcs by its denominator or its distance, including translates. -/
theorem fixed_denominator {P L α : ℝ} (hP : 0 < P) (hL : 1 ≤ L)
    (hsep : 2*L^2 < P^4/L) (hα : α ∈ minorArcsFixed L (P^4/L))
    {q : ℕ} (hq : 0 < q) (a : ℤ) (hc : a.natAbs.Coprime q) :
    L ≤ (q:ℝ) + P^4 * |(q:ℝ)*α-a| := by
  let H := P^4/L
  have hl : 0 < L := by linarith
  have hh : 0 < H := div_pos (pow_pos hP _) hl
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  by_cases h : L ≤ (q:ℝ)
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (abs_nonneg _)))
  have hdist : 1/H ≤ |α-(a:ℝ)/q| := by
    by_contra! hnear
    have ha := abs_lt.mp hnear
    have hb : -(1/H) ≤ α ∧ α ≤ 1-1/H := hα.1
    have h0 : 0 ≤ a := by
      by_contra! hneg
      have ha1 : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      have ha2 : (a:ℝ)/q ≤ -1/(q:ℝ) := div_le_div_of_nonneg_right ha1 hqr.le
      have hq2 : 2*(q:ℝ) ≤ H := by change _ ≤ P^4/L; nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hL)]
      have hw : 2/H ≤ 1/(q:ℝ) := (div_le_div_iff₀ hh hqr).mpr (by linarith)
      rw [neg_div] at ha2
      rw [show 2/H = 1/H+1/H by ring] at hw
      linarith only [ha2,hw,hb.1,ha.2]
    have h1 : a < (q:ℤ) := by
      by_contra! hn
      have haq : (q:ℝ) ≤ a := by exact_mod_cast hn
      have h1 := (one_le_div hqr).mpr haq
      linarith only [h1,hb.2,ha.1]
    have hin : a.toNat ∈ coprimeResidues q := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      have hnat : a.toNat = a.natAbs := Int.ofNat.inj
        ((Int.toNat_of_nonneg h0).trans (Int.natAbs_of_nonneg h0).symm)
      rwa [hnat]
    apply hα.2
    simp only [majorArcsFixed,Set.mem_iUnion,exists_prop]
    refine ⟨q, mem_Icc.mpr ⟨hq,Nat.le_floor (le_of_not_ge h)⟩,a.toNat,hin,?_⟩
    rw [mem_majorArcFixed_iff]
    simpa only [Int.toNat_of_nonneg h0] using hnear.le
  rw [dist_mul hq a]
  have hw : 1/H = L/P^4 := by dsimp [H]; field_simp
  rw [hw] at hdist
  have hb := (div_le_iff₀ (by positivity : 0<P^4)).mp hdist
  have hAbs := mul_le_mul_of_nonneg_right hq1 (abs_nonneg (α-(a:ℝ)/q))
  nlinarith only [hb,mul_le_mul_of_nonneg_left hAbs (pow_nonneg hP.le 4),hqr]

/-- The analytic core of (5.3): from the complete-sum bound w(q) ≤ C q^{-1/4}
and q D ≥ L one extracts the extra factor L^{-1/20} from the pruning weight. -/
theorem pruning_gain {q D w C L : ℝ} (hq : 1 ≤ q) (hD : 1 ≤ D) (hw : 0 ≤ w)
    (hC : 0 ≤ C) (hle : w ≤ C*q^(-(1/4):ℝ)) (hL : 0 < L) (hqD : L ≤ q*D) :
    let ψ := q^(1/100:ℝ)*w/D
    ψ^(1/2:ℝ) ≤ C^(1/4:ℝ)*L^(-(1/20):ℝ)*ψ^(1/4:ℝ) := by
  dsimp only
  let ψ := q^(1/100:ℝ)*w/D
  have hq0 := zero_lt_one.trans_le hq
  have hd0 := zero_lt_one.trans_le hD
  have hψ : 0 ≤ ψ := div_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le _) hw) hd0.le
  have hb : ψ ≤ C * L^(-(1/5):ℝ) := by
    calc
      _ ≤ q^(1/100:ℝ)*(C*q^(-(1/4):ℝ))/D := by
        dsimp [ψ]
        gcongr
      _ = C*(q^(1/100-1/4:ℝ)*D^(-(1:ℝ))) := by
        rw [Real.rpow_sub hq0,Real.rpow_neg hq0.le,Real.rpow_neg hd0.le,Real.rpow_one]; ring
      _ ≤ C*(q^(-(1/5):ℝ)*D^(-(1/5):ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq (by norm_num))
          (Real.rpow_le_rpow_of_exponent_le hD (by norm_num)) (Real.rpow_nonneg hd0.le _)
          (Real.rpow_nonneg hq0.le _)
      _ ≤ _ := by
        rw [← Real.mul_rpow hq0.le hd0.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL hqD (by norm_num)) hC
  have hc := Real.rpow_le_rpow hψ hb (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow hC (Real.rpow_nonneg hL.le _),← Real.rpow_mul hL.le] at hc
  norm_num only [show (-(1/5):ℝ)*(1/4) = -(1/20) by norm_num] at hc
  change ψ^(1/2:ℝ) ≤ _*ψ^(1/4:ℝ)
  rw [show (1/2:ℝ) = 1/4+1/4 by norm_num,Real.rpow_add_of_nonneg hψ (by norm_num) (by norm_num)]
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hψ _)

end KawadaWooley.QuarticPrimeMinor
