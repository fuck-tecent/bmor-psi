import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLocal
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSource
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumExchange

open Filter MeasureTheory

namespace BilateralAnchor

noncomputable def specPairTest (q : ℕ) [NeZero q] (f : ZMod q → ZMod q → ℝ)
    (p : specPair) : ℝ :=
  f (specMod q p.1) (specMod q p.2)

theorem specPairTest_continuous (q : ℕ) [NeZero q] (f : ZMod q → ZMod q → ℝ) :
    Continuous (specPairTest q f) :=
  (show Continuous (fun p : ZMod q × ZMod q => f p.1 p.2) from
    continuous_of_discreteTopology).comp
      (((specMod_continuous q).comp continuous_fst).prodMk
        ((specMod_continuous q).comp continuous_snd))

noncomputable def specFactorTest (a b : specForbidden) (c : ℕ → Bool)
    (q : ℕ) [NeZero q] (f : ZMod q → ZMod q → ℝ) : ℝ :=
  (∑ r : ZMod q, ∑ s : ZMod q, specLocalPair (specJointWeight a b c) q r s * f r s) / (q:ℝ)^2

theorem specSampleMeasure_real_integral {Q : ℕ} [NeZero Q] (u v : ZMod Q → ℝ) (P : ℕ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) (B : specPair → ℝ) :
    (∫ p, B p ∂specSampleMeasure u v P) =
      (∑ r : ZMod Q, ∑ s : ZMod Q, u (r-6*s) * u (r+6*s) * v r * specRough P s *
        B (specInteger r.val, specInteger s.val)) / (Q:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [specSample, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_natCast] using
    specSampleMeasure_integral u v P hu hv (fun r s => (B (r,s) : ℂ))

theorem specPairTest_integer {q Q : ℕ} [NeZero q] [NeZero Q] (h : q ∣ Q)
    (f : ZMod q → ZMod q → ℝ) (r s : ZMod Q) :
    specPairTest q f (specInteger r.val, specInteger s.val) =
      f (ZMod.castHom h (ZMod q) r) (ZMod.castHom h (ZMod q) s) := by
  simp only [specPairTest, specMod_integer, Int.cast_natCast]
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.natCast_val, ZMod.natCast_val]

theorem specJoint_test {a b : specForbidden} {ρ ξ : Measure specResidueGroup}
    (hρ : specProfile a ρ) (hξ : specProfile b ξ) (P q : ℕ) [NeZero q]
    (f : ZMod q → ZMod q → ℝ) :
    ∀ᶠ n : ℕ in atTop, (∫ p, specPairTest q f p ∂specJoint ρ ξ P n) *
        specFactorMass a b (specSift P) q =
      specFactorTest a b (specSift P) q f * (specJoint ρ ξ P n).real Set.univ := by
  filter_upwards [specJoint_mass hρ hξ P, eventually_ge_atTop (specPeriod P),
    eventually_ge_atTop q] with n hm hn hq
  have hd := Nat.dvd_factorial (NeZero.pos q) hq
  have hp := Nat.dvd_factorial (specPeriod_pos P) hn
  rw [hm, specJoint, specSampleMeasure_real_integral _ _ _
    (spec_marginal_nonneg _ _) (spec_marginal_nonneg _ _)]
  simp_rw [specJoint_factor hρ hξ P hp, specPairTest_integer hd f]
  exact spec_average_condition (specJointWeight a b (specSift P)) hd f

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

structure specJointLaw (a b : specForbidden) (c : ℕ → Bool) (τ : Measure specPair) : Prop where
  lower : specCeil⁻¹ ≤ τ.real Set.univ
  upper : τ.real Set.univ ≤ specCeil
  test : ∀ (q : ℕ) [NeZero q] (f : ZMod q → ZMod q → ℝ),
    (∫ p, specPairTest q f p ∂τ) * specFactorMass a b c q =
      specFactorTest a b c q f * τ.real Set.univ

variable {a b : specForbidden} {τ : Measure specPair}
    {μ : ℕ → Measure specPair}

theorem specWeak_real
    (h : ∀ u : specPair → ℂ, Continuous u →
      Tendsto (fun n => ∫ p, u p ∂μ n) atTop (𝓝 (∫ p, u p ∂τ)))
    (u : specPair → ℝ) (hu : Continuous u) :
    Tendsto (fun n => ∫ p, u p ∂μ n) atTop (𝓝 (∫ p, u p ∂τ)) := by
  have ht := (Complex.continuous_re.tendsto _).comp
    (h _ (Complex.continuous_ofReal.comp hu))
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using ht

theorem specJointLaw.of_weak {c : ℕ → Bool}
    (h : ∀ u : specPair → ℂ, Continuous u →
      Tendsto (fun n => ∫ p, u p ∂μ n) atTop (𝓝 (∫ p, u p ∂τ)))
    (hb : ∀ᶠ n in atTop, specCeil⁻¹ ≤ (μ n).real Set.univ ∧ (μ n).real Set.univ ≤ specCeil)
    (ht : ∀ (q : ℕ) [NeZero q] (f : ZMod q → ZMod q → ℝ),
      ∀ᶠ n in atTop, (∫ p, specPairTest q f p ∂μ n) * specFactorMass a b c q =
        specFactorTest a b c q f * (μ n).real Set.univ) :
    specJointLaw a b c τ := by
  have hm : Tendsto (fun n => (μ n).real Set.univ) atTop (𝓝 (τ.real Set.univ)) := by
    simpa only [integral_const,smul_eq_mul,mul_one] using
      specWeak_real h (fun _ => 1) continuous_const
  refine ⟨ge_of_tendsto hm (hb.mono fun _ hn => hn.1),
    le_of_tendsto hm (hb.mono fun _ hn => hn.2),?_⟩
  intro q _ f
  exact tendsto_nhds_unique (((specWeak_real h _ (specPairTest_continuous q f)).mul_const
    (specFactorMass a b c q)).congr' (ht q f)) (hm.const_mul _)

theorem specCluster.law {ρ ξ : Measure specResidueGroup} {P : ℕ}
    (ha : a 2 = b 2) (hρ : specProfile a ρ) (hξ : specProfile b ξ)
    (h : specCluster ρ ξ P τ) : specJointLaw a b (specSift P) τ := by
  obtain ⟨σ,hσ,hw⟩ := h
  refine specJointLaw.of_weak (μ := fun n => specJoint ρ ξ P (σ n)) hw ?_ ?_
  · filter_upwards [hσ.tendsto_atTop.eventually (specJoint_mass hρ hξ P)] with n hn
    rw [hn]
    exact specFactorMass_bounds ha _ _
  · exact fun q _ f => hσ.tendsto_atTop.eventually (specJoint_test hρ hξ P q f)

theorem specJointLaw.full [∀ n, IsFiniteMeasure (μ n)]
    (h : ∀ P, specJointLaw a b (specSift P) (μ P)) :
    ∃ (σ : ℕ → ℕ) (ν : Measure specPair), StrictMono σ ∧ (∀ n, 3 ≤ σ n) ∧
      IsFiniteMeasure ν ∧ specJointLaw a b (fun _ => true) ν ∧
      ∀ u : specPair → ℂ, Continuous u →
        Tendsto (fun n => ∫ p, u p ∂μ (σ n)) atTop (𝓝 (∫ p, u p ∂ν)) := by
  obtain ⟨σ,ν,hσ,hν,ht⟩ := spec_measure_seq (fun n => μ (n+3)) specCeil
    (Eventually.of_forall fun n => (h _).upper)
  refine ⟨fun n => σ n + 3,ν,fun _ _ hh => Nat.add_lt_add_right (hσ hh) 3,fun _ => Nat.le_add_left ..,
    hν,?_,ht⟩
  refine specJointLaw.of_weak (μ := fun n => μ (σ n + 3)) ht
    (Eventually.of_forall fun _ => ⟨(h _).lower,(h _).upper⟩) ?_
  intro q _ f
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop q)] with n hn
  have he (p : ℕ) (hp : p ∈ q.primeFactors) : specSift (σ n+3) p = true :=
    decide_eq_true ((Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_primeFactors hp)).trans
      (hn.trans (Nat.le_add_right ..)))
  have hm : specFactorMass a b (specSift (σ n+3)) q = specFactorMass a b (fun _ => true) q := by
    refine prod_congr rfl fun p hp => ?_
    let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    rw [specPrimePairAvg_eq,specPrimePairAvg_eq]
    simp only [specJointWeight,he p hp]
  have hf : specFactorTest a b (specSift (σ n+3)) q f =
      specFactorTest a b (fun _ => true) q f := by
    have hg (r s : ZMod q) :
        specLocalPair (specJointWeight a b (specSift (σ n+3))) q r s =
        specLocalPair (specJointWeight a b (fun _ => true)) q r s := by
      refine prod_congr rfl fun p _ => ?_
      simp only [specJointWeight, he _ p.property]
    unfold specFactorTest
    simp_rw [hg]
  rw [← hm,← hf]
  exact (h _).test q f

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specLocalProd_natCast (F : ∀ p : ℕ, ZMod p → ℝ) (Q : ℕ) [NeZero Q] (x : ℕ) :
    specLocalProd F Q (x : ZMod Q) = ∏ p ∈ Q.primeFactors, F p (x : ZMod p) := by
  rw [specLocalProd, ← prod_attach Q.primeFactors (fun p => F p (x : ZMod p))]
  simp only [map_natCast]

theorem specSlope_cast {p Q : ℕ} (h : p ∣ Q) (i : Fin 3) :
    ZMod.castHom h (ZMod p) (specSlope i) = specSlope i := by
  fin_cases i
  · change ZMod.castHom h (ZMod p) (-6) = -6
    rw [map_neg, map_ofNat]
  · change ZMod.castHom h (ZMod p) 6 = 6
    rw [map_ofNat]
  · exact map_zero (ZMod.castHom h (ZMod p))

noncomputable def specAllLine (a b : specForbidden) (c : ℕ → Bool) (i : Fin 3)
    (p : ℕ) (x : ZMod p) : ℝ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    specLine (a p) (b p) (c p) i x
  else 0

theorem specAllLine_eq (a b : specForbidden) (c : ℕ → Bool) (i : Fin 3)
    (p : ℕ) [NeZero p] (x : ZMod p) :
    specAllLine a b c i p x = specLine (a p) (b p) (c p) i x := by
  rw [specAllLine, dite_eq_left (NeZero.pos p)]

theorem spec_line_prod (a b : specForbidden) (c : ℕ → Bool) (i : Fin 3)
    (Q : ℕ) [NeZero Q] (x : ZMod Q) :
    (∑ s : ZMod Q, specLocalPair (specJointWeight a b c) Q (x - specSlope i * s) s) /
      (Q : ℝ) = specLocalProd (specAllLine a b c i) Q x := by
  let F (p : ℕ) (v : ZMod p) :=
    specLocalTriple (a p) (b p) (c p) ((x.val : ZMod p) - specSlope i * v) v
  rw [← ZMod.natCast_zmod_val x, specLocalProd_natCast]
  refine Eq.trans ?_ ((spec_average_prod F Q).trans ?_)
  · refine congrArg (fun t : ℝ => t / (Q : ℝ)) (sum_congr rfl fun s _ => ?_)
    unfold specLocalPair specLocalProd
    refine prod_congr rfl fun p _ => ?_
    rw [map_sub, map_natCast, map_mul, specSlope_cast]
    rfl
  · refine prod_congr rfl fun p hp => ?_
    let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    rw [specPrimeAvg_eq, specAllLine_eq]
    rfl

end BilateralAnchor

open Finset

namespace BilateralAnchor

def specRouteMod {q : ℕ} (i : Fin 3) (r s : ZMod q) : ZMod q :=
  r + specSlope i * s

theorem specRouteMod_eq (q : ℕ) [NeZero q] (i : Fin 3) (p : specPair) :
    specMod q (specRoute i p) = specRouteMod i (specMod q p.1) (specMod q p.2) := by
  fin_cases i <;> simp [specRoute, specRouteMod, specSlope, nsmul_eq_mul, sub_eq_add_neg]

theorem spec_line_test (a b : specForbidden) (c : ℕ → Bool) (i : Fin 3)
    (q : ℕ) [NeZero q] (x : ZMod q) :
    specFactorTest a b c q (fun r s => if specRouteMod i r s = x then 1 else 0) =
      specLocalProd (specAllLine a b c i) q x / q := by
  rw [specFactorTest, sum_comm, ← spec_line_prod, div_div, sq]
  simp only [specRouteMod, ← eq_sub_iff_add_eq, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_eq_left]

theorem spec_line_nonneg (a b : specForbidden) (c : ℕ → Bool) (i : Fin 3)
    (q : ℕ) [NeZero q] (x : ZMod q) :
    0 ≤ specLocalProd (specAllLine a b c i) q x := by
  unfold specLocalProd
  refine prod_nonneg fun p _ => ?_
  let : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  rw [specAllLine_eq]
  exact specLine_nonneg _ _ _ _ _

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specCeil_one : 1 ≤ specCeil := by
  simpa only [prod_empty] using spec_prod_bound ∅ (fun _ => 1) (by simp)

theorem spec_line_compare (a b : specForbidden) (i : Fin 3) (P : ℕ) (hP : 3 ≤ P)
    (Q : ℕ) [NeZero Q] (x : ZMod Q) :
    specLocalProd (specAllLine a b (specSift P) i) Q x ≤
      specCeil * specLocalProd (specAllLine a b (fun _ => true) i) Q x := by
  rw [← ZMod.natCast_zmod_val x, specLocalProd_natCast, specLocalProd_natCast]
  have hn (c : ℕ → Bool) (p : ℕ) (hp : p ∈ Q.primeFactors) :
      0 ≤ specAllLine a b c i p (x.val : ZMod p) := by
    let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    rw [specAllLine_eq]
    exact specLine_nonneg _ _ _ _ _
  have hc : (∏ p ∈ Q.primeFactors, (1 + 6/(p:ℝ)^2)) ≤ specCeil := by
    refine spec_prod_bound _ _ fun p _ => ⟨by positivity, ?_⟩
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (prod_nonneg (hn _)))
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (hn _) fun p hp => ?_
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [specAllLine_eq, specAllLine_eq]
  by_cases h : p ≤ P
  · rw [show specSift P p = true from decide_eq_true h]
    exact le_mul_of_one_le_left (specLine_nonneg _ _ _ _ _)
      (le_add_of_nonneg_right (by positivity))
  · rw [show specSift P p = false from decide_eq_false h]
    exact specLine_ratio (lt_of_le_of_lt hP (lt_of_not_ge h)) _ _ _ _

end BilateralAnchor

open Finset

namespace BilateralAnchor

private noncomputable def specAllSquare (a b : specForbidden) (i : Fin 3)
    (p : ℕ) (x : ZMod p) : ℝ :=
  specAllLine a b (fun _ => true) i p x ^ 2 * ((p-1:ℝ)/p)

private theorem specAllSquare_eq (a b : specForbidden) (i : Fin 3)
    (p : ℕ) [NeZero p] (x : ZMod p) :
    specAllSquare a b i p x = specSquare (a p) (b p) i x := by
  rw [specAllSquare, specAllLine_eq, specSquare]

private theorem spec_square_factor {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (i : Fin 3) (x : ZMod p) :
    specLine a b true i x ^ 2 = specSquare a b i x *
      specUnit (if i = 2 then b else a) x := by
  rw [specSquare, specUnit]
  by_cases hx : x = (if i = 2 then b else a)
  · rw [ite_eq_left hx, hx, specLine_card, specLocalSteps_empty, card_empty, Nat.cast_zero]
    simp
  · rw [ite_eq_right hx]
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr hp
    have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
    field_simp

theorem spec_square_set (a b : specForbidden) (i : Fin 3) (Q : ℕ) [NeZero Q]
    (A : Finset (ZMod Q)) :
    ((∑ x ∈ A, specLocalProd (specAllLine a b (fun _ => true) i) Q x) / (Q:ℝ))^2 ≤
      specCeil * ((∑ x ∈ A, specLocalProd (specSingle (if i = 2 then b else a)) Q x) /
        (Q:ℝ)) := by
  let L := specLocalProd (specAllLine a b (fun _ => true) i) Q
  let F := specLocalProd (specAllSquare a b i) Q
  let G := specLocalProd (specSingle (if i = 2 then b else a)) Q
  have hf (x : ZMod Q) : 0 ≤ F x := by
    unfold F specLocalProd
    refine prod_nonneg fun p _ => ?_
    let : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
    rw [specAllSquare_eq]
    exact specSquare_nonneg _ _ _ _
  have hg (x : ZMod Q) : 0 ≤ G x :=
    prod_nonneg fun _ _ => specUnit_nonneg _ _
  have he (x : ZMod Q) : L x ^ 2 = F x * G x := by
    unfold L F G specLocalProd
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    rw [specAllLine_eq, specAllSquare_eq, specSingle, ite_apply]
    exact spec_square_factor _ _ _ _
  have hsum : (∑ x ∈ A, F x) / (Q:ℝ) ≤ specCeil := by
    refine (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun x _ _ => hf x)) (Nat.cast_nonneg Q)).trans ?_
    unfold F
    rw [spec_average_prod]
    refine spec_prod_bound _ _ fun p hp => ?_
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [specPrimeAvg_eq]
    simp_rw [specAllSquare_eq]
    exact ⟨div_nonneg (sum_nonneg fun _ _ => specSquare_nonneg _ _ _ _) (Nat.cast_nonneg _),
      specSquare_average _ _ _⟩
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := L) A
    (fun x _ => hf x) (fun x _ => hg x) (fun x _ => (he x).le)
  rw [div_pow]
  refine (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans ?_
  rw [sq (Q : ℝ), ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right hsum
    (div_nonneg (sum_nonneg fun x _ => hg x) (Nat.cast_nonneg _))

end BilateralAnchor

open Finset MeasureTheory Filter Topology
namespace BilateralAnchor

variable {τ ν : Measure specPair} {a b : specForbidden} {c : ℕ → Bool}

theorem specJointLaw.marginal [IsFiniteMeasure τ] (h : specJointLaw a b c τ)
    (i : Fin 3) (q : ℕ) [NeZero q] (x : ZMod q) :
    specMarginal (τ.map (specRoute i)) q x * specFactorMass a b c q =
      specLocalProd (specAllLine a b c i) q x * τ.real Set.univ := by
  have hc := h.test q (fun r s => if specRouteMod i r s = x then 1 else 0)
  rw [spec_line_test] at hc
  have he : (∫ p, specPairTest q (fun r s => if specRouteMod i r s = x then 1 else 0) p ∂τ) =
      (τ.map (specRoute i)).real {r | specMod q r = x} := by
    have hm := (isClosed_eq (specMod_continuous q) (continuous_const (y := x))).measurableSet
    rw [← integral_indicator_one hm, integral_map (specRoute_continuous i).measurable.aemeasurable
      (measurable_one.indicator hm).aestronglyMeasurable]
    simp only [specPairTest,Set.indicator_apply,Set.mem_ofPred_eq,specRouteMod_eq,Pi.one_apply]
  rw [he] at hc
  rw [specMarginal,mul_assoc,hc]
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

private theorem spec_bound_scaled {x y m t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : specCeil⁻¹ ≤ m) (ht : t ≤ specCeil) (he : x * m = y * t) :
    x ≤ specCeil ^ 2 * y := by
  have hi : x / specCeil ≤ y * specCeil := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hm hx).trans (he.trans_le (mul_le_mul_of_nonneg_left ht hy))
  exact ((div_le_iff₀ specCeil_pos).mp hi).trans_eq (by ring)

variable [IsFiniteMeasure τ]

theorem specJointLaw.marginal_le (h : specJointLaw a b c τ) (ha : a 2 = b 2)
    (i : Fin 3) (q : ℕ) [NeZero q] (x : ZMod q) :
    specMarginal (τ.map (specRoute i)) q x ≤
      specCeil^2 * specLocalProd (specAllLine a b c i) q x :=
  spec_bound_scaled (spec_marginal_nonneg _ _ _) (spec_line_nonneg _ _ _ _ _ _)
    (specFactorMass_bounds ha _ _).1 h.upper (h.marginal i q x)

theorem specJointLaw.le_marginal (h : specJointLaw a b c τ) (ha : a 2 = b 2)
    (i : Fin 3) (q : ℕ) [NeZero q] (x : ZMod q) :
    specLocalProd (specAllLine a b c i) q x ≤
      specCeil^2 * specMarginal (τ.map (specRoute i)) q x :=
  spec_bound_scaled (spec_line_nonneg _ _ _ _ _ _) (spec_marginal_nonneg _ _ _)
    h.lower (specFactorMass_bounds ha _ _).2 (h.marginal i q x).symm

theorem specJointLaw.ac (h : specJointLaw a b (fun _ => true) τ) (ha : a 2 = b 2)
    (i : Fin 3) {ρ : Measure specResidueGroup} [IsFiniteMeasure ρ]
    (hρ : specProfile (if i = 2 then b else a) ρ) : τ.map (specRoute i) ≪ ρ := by
  apply spec_cylinder_ac _ _ (specCeil^5)
  intro Q _ A
  rw [specMarginal_set,specMarginal_set]
  simp_rw [hρ Q]
  have hb := sum_le_sum (s := A) (fun x _ => h.marginal_le ha i Q x)
  rw [← Finset.mul_sum] at hb
  have hc := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) Q)
  rw [mul_div_assoc] at hc
  refine (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => spec_marginal_nonneg _ _ _)
    (Nat.cast_nonneg _)) hc 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (spec_square_set a b i Q A) (sq_nonneg _)).trans_eq (by ring)

end BilateralAnchor

open Finset MeasureTheory Filter Topology
namespace BilateralAnchor

noncomputable def specEnvelope (τ : Measure specPair) (i : Fin 3) : Measure specResidueGroup :=
  ENNReal.ofReal (specCeil^5) • τ.map (specRoute i)

instance specEnvelope_finite (τ : Measure specPair) [IsFiniteMeasure τ] (i : Fin 3) :
    IsFiniteMeasure (specEnvelope τ i) :=
  (τ.map (specRoute i)).smul_finite ENNReal.ofReal_ne_top

theorem specJointLaw.le_envelope {τ ν : Measure specPair} [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    {a b : specForbidden} (ha : a 2 = b 2) {P : ℕ} (hP : 3 ≤ P)
    (h : specJointLaw a b (specSift P) τ) (hv : specJointLaw a b (fun _ => true) ν)
    (i : Fin 3) : τ.map (specRoute i) ≤ specEnvelope ν i := by
  have hC := specCeil_pos
  apply (spec_le_iff_cylinder _ _).mpr
  intro Q _ x
  have hu : specMarginal (τ.map (specRoute i)) Q x ≤
      specCeil^5 * specMarginal (ν.map (specRoute i)) Q x := by
    apply (h.marginal_le ha i Q x).trans
    refine (mul_le_mul_of_nonneg_left (spec_line_compare a b i P hP Q x) (sq_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hv.le_marginal ha i Q x) hC.le) (sq_nonneg _)).trans_eq (by ring)
  unfold specMarginal at hu
  rw [mul_left_comm (specCeil^5)] at hu
  simp only [specEnvelope,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hC.le 5)]
  exact le_of_mul_le_mul_left hu (Nat.cast_pos.mpr (NeZero.pos Q))

theorem specEnvelope_dominates (ν : Measure specPair) (i : Fin 3) :
    ν.map (specRoute i) ≤ specEnvelope ν i := by
  refine Measure.le_iff.mpr fun s _ => ?_
  have h : (1:ℝ) ≤ specCeil^5 := one_le_pow₀ specCeil_one
  rw [specEnvelope,smul_apply,smul_eq_mul]
  exact le_mul_of_one_le_left bot_le (by simpa using ENNReal.ofReal_le_ofReal h)

variable {ρ : Bool → Measure specResidueGroup} [∀ j, IsFiniteMeasure (ρ j)]
    {a : Bool → specForbidden}

theorem specProfile.joint (hρ : ∀ j, specProfile (a j) (ρ j))
    (ha : a false 2 = a true 2) (j : Bool) :
    ∃ (τ : ℕ → Measure specPair) (ν : Measure specPair),
      (∀ P, IsFiniteMeasure (τ P)) ∧ IsFiniteMeasure ν ∧
      (∀ P, specCluster (ρ j) (ρ (!j)) P (τ P)) ∧ specJointLimit ρ j τ ν ∧
      specJointLaw (a j) (a (!j)) (fun _ => true) ν := by
  have h₂ : a j 2 = a (!j) 2 := by cases j; exact ha; exact ha.symm
  choose τ hτ ht using specCluster.exists_of_profile h₂ (hρ j) (hρ (!j))
  have hl (P) := specCluster.law h₂ (hρ j) (hρ (!j)) (ht P)
  obtain ⟨σ,ν,hσ,hP,hν,hv,hw⟩ := specJointLaw.full hl
  refine ⟨τ,ν,hτ,hν,ht,⟨σ,specEnvelope ν,hσ,fun i => specEnvelope_finite ν i,
    fun n i => (hl _).le_envelope h₂ (hP n) hv i,specEnvelope_dominates ν,?_,hw⟩,hv⟩
  intro i
  have hf : specProfile (if i = 2 then a (!j) else a j) (ρ (specSide j i)) := by
    unfold specSide
    split <;> exact hρ _
  exact (hv.ac h₂ i hf).smul_left _

end BilateralAnchor
