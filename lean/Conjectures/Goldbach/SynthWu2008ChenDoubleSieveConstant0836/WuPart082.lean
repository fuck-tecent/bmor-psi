import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart080
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart081

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleShiftedBoundary

namespace Wu2008DoubleSieve.LowerTripleGroupedBoundary

open Finset Real LiLiuPrereqBuchstab LowerTripleGroupedFinite LowerTripleGroupedUnit

open scoped Classical

noncomputable def badTriples (N : ℕ) (δ : ℝ) (P : SecondFunctionalParameters)
    (j : Fin 6) (d : ℕ) : Finset PrimeTriple :=
  (legalPrimeTriples N δ P j d).filter fun t =>
    (t.2.2 : ℝ) < (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.1

noncomputable def mainWeight (N d : ℕ) (t : PrimeTriple) : ℝ :=
  buchstab (log ((N : ℝ)/tupleProduct d t) / log t.2.1) *
    ((N : ℝ)/tupleProduct d t) / log t.2.1

noncomputable def unshiftedFiniteBuchstabMain {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (P : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ (legalPrimeTriples N δ P j d).filter (fun t =>
      (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.1 ≤ (t.2.2 : ℝ)), mainWeight N d t

noncomputable def boundaryMass {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (P : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ badTriples N δ P j d, mainWeight N d t

theorem main_split {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) :
    finiteBuchstabMain N δ Δ V P j =
      unshiftedFiniteBuchstabMain N δ Δ V P j + boundaryMass N δ Δ V P j := by
  unfold finiteBuchstabMain unshiftedFiniteBuchstabMain boundaryMass badTriples mainWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← mul_add, sum_filter, sum_filter, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases h : (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.1 ≤ (t.2.2 : ℝ)
  · simp only [h, not_lt_of_ge h, ite_true, ite_false, add_zero]
  · simp only [h, lt_of_not_ge h, ite_true, ite_false, zero_add]

theorem nat_open_unit_unique {a : ℝ} {r s : ℕ}
    (hr : a-1 < (r:ℝ)) (hr' : (r:ℝ) < a)
    (hs : a-1 < (s:ℝ)) (hs' : (s:ℝ) < a) : r = s := by
  have h1 : (r:ℝ) < s+1 := by linarith
  have h2 : (s:ℝ) < r+1 := by linarith
  have h1' : r < s+1 := by exact_mod_cast h1
  have h2' : s < r+1 := by exact_mod_cast h2
  omega

def pairProjection (t : PrimeTriple) : Pair := (t.1,t.2.1)

theorem bad_projection_injective {N d : ℕ} {δ : ℝ} {P : SecondFunctionalParameters}
    {j : Fin 6} : Set.InjOn pairProjection (badTriples N δ P j d : Set PrimeTriple) := by
  intro t ht u hu h
  obtain ⟨ht,htr⟩ := mem_filter.mp ht
  obtain ⟨hu,hur⟩ := mem_filter.mp hu
  obtain ⟨_,_,_,_,_,_,htl,_⟩ := mem_primeTriples.mp (mem_filter.mp ht).1
  obtain ⟨_,_,_,_,_,_,hul,_⟩ := mem_primeTriples.mp (mem_filter.mp hu).1
  have hr := nat_open_unit_unique ((le_max_right _ _).trans_lt htl) htr
    ((le_max_right _ _).trans_lt hul) hur
  have hpair : t.1 = u.1 ∧ t.2.1 = u.2.1 := Prod.mk.inj h
  exact Prod.ext hpair.1 (Prod.ext hpair.2 hr)

theorem bad_projection_subset (N d : ℕ) (δ : ℝ) (P : SecondFunctionalParameters)
    (j : Fin 6) : (badTriples N δ P j d).image pairProjection ⊆ actualPairs N δ P j d := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hq,_,hpq,hpre,_,_,_⟩ :=
    mem_primeTriples.mp (mem_filter.mp (mem_filter.mp ht).1).1
  exact mem_pairs.mpr ⟨hp,hq,hpq,hpre⟩

theorem bad_pair_reciprocal_le {N d : ℕ} {δ : ℝ} {P : SecondFunctionalParameters}
    {j : Fin 6} :
    (∑ t ∈ badTriples N δ P j d, 1/((t.1:ℝ)*t.2.1)) ≤
      ∑ x ∈ actualPairs N δ P j d, 1/((x.1:ℝ)*x.2) := by
  have he : (∑ x ∈ (badTriples N δ P j d).image pairProjection,
      1/((x.1:ℝ)*x.2)) = ∑ t ∈ badTriples N δ P j d, 1/((t.1:ℝ)*t.2.1) :=
    sum_image bad_projection_injective
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (bad_projection_subset N d δ P j)
    (fun _ _ _ => by positivity)

theorem legal_weight_le {N d : ℕ} {δ : ℝ} {P : SecondFunctionalParameters}
    {j : Fin 6} {t : PrimeTriple} (hd : 0 < d)
    (ht : t ∈ legalPrimeTriples N δ P j d) :
    mainWeight N d t ≤ ((N:ℝ)/tupleProduct d t)/log t.2.1 := by
  obtain ⟨ht,hgate⟩ := mem_filter.mp ht
  have hD : (0:ℝ) < tupleProduct d t := by exact_mod_cast tupleProduct_pos hd ht
  have hq := (mem_primeWindow.mp (mem_primeTriples.mp ht).2.1).1
  have hq1 : (1:ℝ) < t.2.1 := by exact_mod_cast hq.one_lt
  have hlog : 0 < log (t.2.1:ℝ) := log_pos hq1
  have hqX : (t.2.1:ℝ) ≤ (N:ℝ)/tupleProduct d t := by
    apply (le_div_iff₀ hD).mpr
    rw [mul_comm]
    exact_mod_cast hgate
  have hu : 1 ≤ log ((N:ℝ)/tupleProduct d t)/log t.2.1 := by
    apply (le_div_iff₀ hlog).mpr
    simpa only [one_mul] using log_le_log (by positivity : (0:ℝ) < t.2.1) hqX
  unfold mainWeight
  calc
    _ ≤ 1 * ((N:ℝ)/tupleProduct d t)/log t.2.1 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (buchstab_le_one hu)
        (by positivity)) hlog.le
    _ = _ := by rw [one_mul]

theorem bad_weight_le {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hp : P.MotherAdmissible)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    {j : Fin 6} {t : PrimeTriple} (ht : t ∈ badTriples N δ P j d) :
    mainWeight N d t ≤
      (((N:ℝ)/d)/((wuLocalExponent k δ/10)*log N)) *
        (N:ℝ)^(-(wuLocalExponent k δ/10)) * (1/((t.1:ℝ)*t.2.1)) := by
  let η := wuLocalExponent k δ/10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNpos : (0:ℝ) < N := by positivity
  have hlegal := (mem_filter.mp ht).1
  have hactual := (mem_filter.mp hlegal).1
  have hdp := boxConvolutionSupport_pos
    (fun _ _ h => (mem_convolutionWuWindows.mp h).1.pos) hd
  have hq := (HighNonunit.mother_window_lower (by omega) hδ hδhi hb P hp hd
    (mem_primeTriples.mp hactual).2.1).2
  have hlog := log_le_log (rpow_pos_of_pos hNpos η) hq
  rw [log_rpow hNpos] at hlog
  have hrq : (t.2.1:ℝ) < t.2.2 :=
    (le_max_left _ _).trans_lt (mem_primeTriples.mp hactual).2.2.2.2.2.2.1
  have hr : 1/(t.2.2:ℝ) ≤ (N:ℝ)^(-η) := by
    rw [rpow_neg hNpos.le, ← one_div]
    exact one_div_le_one_div_of_le (rpow_pos_of_pos hNpos η) (hq.trans hrq.le)
  calc
    _ ≤ ((N:ℝ)/tupleProduct d t)/log t.2.1 := legal_weight_le hdp hlegal
    _ ≤ ((N:ℝ)/tupleProduct d t)/(η*log N) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hη hlogN) hlog
    _ = ((((N:ℝ)/d)/(η*log N)) * (1/((t.1:ℝ)*t.2.1))) * (1/(t.2.2:ℝ)) := by
      simp only [tupleProduct, Nat.cast_mul]
      ring
    _ ≤ ((((N:ℝ)/d)/(η*log N)) * (1/((t.1:ℝ)*t.2.1))) * (N:ℝ)^(-η) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

theorem boundaryMass_le {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hp : P.MotherAdmissible) (hs : 2 ≤ P.s) (j : Fin 6)
    (hmass : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (∑ q ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d), 1/(q:ℝ)) ≤ 5) :
    boundaryMass N δ Δ V P j ≤
      (5^2/(wuLocalExponent k δ/10)) * (N:ℝ)^(-(wuLocalExponent k δ/10)) *
        ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ/10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hinner (d : ℕ) (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
      (∑ t ∈ badTriples N δ P j d, mainWeight N d t) ≤
        (((N:ℝ)/d)/(η*log N)) * (N:ℝ)^(-η) * 5^2 := by
    have hrec := bad_pair_reciprocal_le (N := N) (d := d) (δ := δ) (P := P) (j := j)
    have hpair := pair_reciprocal_le (actualPairs N δ P j d)
      (actualPairs_subset_slab (by omega) hδ hδhi hb P hp hs hd j) (hmass d hd)
    calc
      _ ≤ ∑ t ∈ badTriples N δ P j d,
          ((((N:ℝ)/d)/(η*log N)) * (N:ℝ)^(-η)) * (1/((t.1:ℝ)*t.2.1)) :=
        sum_le_sum (fun t ht => bad_weight_le hN hδ hδhi hb P hp hd ht)
      _ = ((((N:ℝ)/d)/(η*log N)) * (N:ℝ)^(-η)) *
          (∑ t ∈ badTriples N δ P j d, 1/((t.1:ℝ)*t.2.1)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrec.trans hpair) (by positivity)
  unfold boundaryMass boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        ((((N:ℝ)/d)/(η*log N)) * (N:ℝ)^(-η) * 5^2) :=
      mul_le_mul_of_nonneg_left (hinner d hd) (Nat.cast_nonneg _)
    _ = _ := by dsimp only [η]; ring

theorem boundaryMass_six_bound (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ P : SecondFunctionalParameters, P.MotherAdmissible → 2 ≤ P.s →
      (∀ j : Fin 6, boundaryMass N δ Δ V P j ≤
        (5^2/(wuLocalExponent k δ/10)) * (N:ℝ)^(-(wuLocalExponent k δ/10)) *
          ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 6, boundaryMass N δ Δ V P j) ≤
        ((6*5^2)/(wuLocalExponent k δ/10)) * (N:ℝ)^(-(wuLocalExponent k δ/10)) *
          ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hm⟩ := HighNonunit.source_cube_mass k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb P hp hs
  have hj := fun j => boundaryMass_le (hT.trans hN) hδ hδhi hb P hp hs j (hm N hN i Δ V hb)
  refine ⟨hj,?_⟩
  have hh := sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hj j)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_div_assoc, mul_assoc] using hh

theorem finiteMain_six_boundary_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ P : SecondFunctionalParameters, P.MotherAdmissible → 2 ≤ P.s →
      (∀ j : Fin 6, finiteBuchstabMain N δ Δ V P j ≤
        unshiftedFiniteBuchstabMain N δ Δ V P j +
          ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 6, finiteBuchstabMain N δ Δ V P j) ≤
        (∑ j : Fin 6, unshiftedFiniteBuchstabMain N δ Δ V P j) +
          ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ/10
  let C : ℝ := (6*5^2)/η
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hlim : Filter.Tendsto (fun N : ℕ => C*(N:ℝ)^(-η)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨T0,hT0⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨T1,hT1,h1⟩ := boundaryMass_six_bound k hδ hδhi
  refine ⟨max T0 T1,hT1.trans (le_max_right _ _),?_⟩
  intro N hN i Δ V hb P hp hs
  have hN1 := (le_max_right T0 T1).trans hN
  have hbnd := h1 N hN1 i Δ V hb P hp hs
  have hc : C*(N:ℝ)^(-η) ≤ ε := (hT0 N ((le_max_left T0 T1).trans hN)).le
  let X := ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)
  have hX : 0 ≤ X := by
    dsimp only [X, boxConvolutionReciprocalMass]
    have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by have := hT1.trans hN1; omega))
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hlog.le) (sum_nonneg (fun _ _ => by positivity))
  have hsingle (j : Fin 6) : boundaryMass N δ Δ V P j ≤ ε*X := by
    apply (hbnd.1 j).trans
    change (5^2/η)*(N:ℝ)^(-η)*((N:ℝ)/log N)*_ ≤ _
    rw [mul_assoc ((5:ℝ)^2/η*(N:ℝ)^(-η))]
    apply mul_le_mul_of_nonneg_right _ hX
    apply le_trans _ hc
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hη.le) (rpow_nonneg (Nat.cast_nonneg _) _)
  constructor
  · intro j
    rw [main_split]
    exact add_le_add le_rfl (by simpa only [X,mul_assoc] using hsingle j)
  · simp_rw [main_split]
    rw [sum_add_distrib]
    apply add_le_add le_rfl
    apply hbnd.2.trans
    change C*(N:ℝ)^(-η)*((N:ℝ)/log N)*_ ≤ _
    simpa only [X,mul_assoc] using mul_le_mul_of_nonneg_right hc hX

end Wu2008DoubleSieve.LowerTripleGroupedBoundary

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleShiftedBoundaryDensity

namespace Wu2008DoubleSieve.LowerTripleGroupedBoundary

open Finset Real LowerTripleGroupedFinite

open scoped Classical

theorem finiteMain_six_boundary_density_paid (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ P : SecondFunctionalParameters, P.MotherAdmissible → 2 ≤ P.s →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 6, finiteBuchstabMain N δ Δ V P j * A ≤
        unshiftedFiniteBuchstabMain N δ Δ V P j * A + ε*Θ) ∧
      (∑ j : Fin 6, finiteBuchstabMain N δ Δ V P j) * A ≤
        (∑ j : Fin 6, unshiftedFiniteBuchstabMain N δ Δ V P j) * A + ε*Θ := by
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 < A := mul_pos (mul_pos (by linarith)
    (by positivity)) (div_pos (by norm_num) (by linarith))
  obtain ⟨T,hT,hraw⟩ := finiteMain_six_boundary_paid k hδ hδhi
    (div_pos (show 0 < 2*ε by positivity) hA)
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb P hp hs
  have hN4 := hT.trans hN
  have hC : 0 ≤ wuSingularSeries N / log N := div_nonneg
    (wuSingularSeries_pos N (by omega)).le
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have hh := hraw N hN i Δ V hb P hp hs
  have hpay := mul_le_mul_of_nonneg_left
    (HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb)
    (show 0 ≤ 2*ε by positivity)
  have hcancel : (2*ε/A) * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) *
      (A * (wuSingularSeries N/log N)) =
      (2*ε) * (wuSingularSeries N/log N * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by field_simp
  have join (x y : ℝ) (hxy : x ≤ y + (2*ε/A)*((N:ℝ)/log N)*
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :
      x * (A*wuSingularSeries N/log N) ≤ y * (A*wuSingularSeries N/log N) +
        ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    have h := mul_le_mul_of_nonneg_right hxy (mul_nonneg hA.le hC)
    rw [add_mul, hcancel] at h
    rw [mul_div_assoc]
    linarith
  exact ⟨fun j => join _ _ (hh.1 j), join _ _ hh.2⟩

end Wu2008DoubleSieve.LowerTripleGroupedBoundary

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeSourceKMasses

namespace Wu2008DoubleSieve.FourPrimeNonunit

open FourPrimeContinuous

noncomputable def legalK (b c e f phi : ℝ) : Fin 4 → ℝ :=
  vec (K16 c e phi) (K17 c e f phi) (K18 c e f phi) (K19 b c e f phi)

noncomputable def closedK (R b c e f phi : ℝ) : Fin 4 → ℝ :=
  vec (closedPrimeK16 R c e phi) (closedPrimeK17 R c e f phi)
    (closedPrimeK18 R c e f phi) (closedPrimeK19 R b c e f phi)

noncomputable def sourceClosedK (N d : ℕ) (δ : ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  closedK ((N:ℝ)^(1/2-δ)/d) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3)
    (1/p.s) (omega3XPhi N d δ) j

noncomputable def sourceLegalK (N d : ℕ) (δ : ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  legalK (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) (omega3XPhi N d δ) j

noncomputable def sourceClosedKMass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  HighSourcePayload.mass N δ Δ V (fun d => sourceClosedK N d δ p j)

noncomputable def sourceLegalKMass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  HighSourcePayload.mass N δ Δ V (fun d => sourceLegalK N d δ p j)

noncomputable def sourceKTheta (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  HighSourcePayload.theta N δ Δ V (fun d => sourceLegalK N d δ p j)

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeSourceKQuadrature

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real Filter FourPrimeContinuous

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem sourceK_compact {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    CompactParameters (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) := by
  have h2 : 0 < p.kappa2 := by linarith [hp.s_le_kappa3, hp.kappa3_lt_kappa2]
  have h1 : 0 < p.kappa1 := lt_trans h2 hp.kappa2_lt_kappa1
  obtain ⟨_, h23, h3s, hs2⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  exact ⟨one_div_le_one_div_of_le h1 (hp.kappa1_le_S.trans hp.S_le_ten),
    one_div_le_one_div_of_le h2 hp.kappa2_lt_kappa1.le, h23, h3s, hs2⟩

theorem sourceClosedK_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), ∀ j : Fin 4,
        |sourceClosedK N d δ p j - sourceLegalK N d δ p j| < epsilon := by
  let Phi := max 2 (1 / wuLocalExponent k δ)
  obtain ⟨R0, _, hR0⟩ := closedPrimeK_four_uniform Phi (le_max_left _ _) epsilon he
  have heta := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop R0))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb p hp hs d hd
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hg := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
  have hphi : 2 ≤ omega3XPhi N d δ := by
    have hgap : 0 < 2 * δ / (1/2-δ) := by positivity
    linarith [hg.2.2.1]
  have hlarge := (hT N ((le_max_right _ _).trans hN)).trans hg.1
  have h := hR0 _ hlarge _ ⟨hphi, hg.2.2.2.trans (le_max_right _ _)⟩
    _ _ _ _ (sourceK_compact hp hs)
  simpa only [sourceClosedK, sourceLegalK, closedK, legalK, vec,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.cases_zero,
    Fin.cases_succ] using h

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeKThetaNormalization

namespace Wu2008DoubleSieve.FourPrimeNonunit

open FourPrimeContinuous Finset Real

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open scoped Classical

theorem legalK_mother_compact (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    CompactParameters (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) := by
  have hs0 : 0 < p.s := by linarith
  have h30 : 0 < p.kappa3 := hs0.trans_le hp.s_le_kappa3
  have h20 : 0 < p.kappa2 := h30.trans hp.kappa3_lt_kappa2
  have h10 : 0 < p.kappa1 := h20.trans hp.kappa2_lt_kappa1
  exact ⟨one_div_le_one_div_of_le h10 (hp.kappa1_le_S.trans hp.S_le_ten),
    one_div_le_one_div_of_le h20 hp.kappa2_lt_kappa1.le,
    one_div_le_one_div_of_le h30 hp.kappa3_lt_kappa2.le,
    one_div_le_one_div_of_le hs0 hp.s_le_kappa3,
    one_div_le_one_div_of_le (by norm_num) hs⟩

theorem legalK_bounds {b c e f : ℝ} (hp : CompactParameters b c e f)
    (phi : ℝ) (j : Fin 4) :
    0 ≤ legalK b c e f phi j ∧ legalK b c e f phi j ≤ 10*(4:ℝ)^4 := by
  have h16 := K16_bounds hp phi
  have h17 := K17_bounds hp phi
  have h18 := K18_bounds hp phi
  have h19 := K19_bounds hp phi
  have hall : ∀ j : Fin 4,
      0 ≤ legalK b c e f phi j ∧ legalK b c e f phi j ≤ 10*(4:ℝ)^4 := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h16, h17, h18, h19⟩
  exact hall j

theorem sourceLegalK_bounds (N d : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 4) :
    0 ≤ sourceLegalK N d δ p j ∧ sourceLegalK N d δ p j ≤ 10*(4:ℝ)^4 :=
  legalK_bounds (legalK_mother_compact p hp hs) (omega3XPhi N d δ) j

theorem sourceLegalK_sum_bounds (N d : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    0 ≤ ∑ j, sourceLegalK N d δ p j ∧
      (∑ j, sourceLegalK N d δ p j) ≤ 4*10*(4:ℝ)^4 := by
  constructor
  · exact sum_nonneg fun j _ => (sourceLegalK_bounds N d δ p hp hs j).1
  · calc
      _ ≤ ∑ _j : Fin 4, 10*(4:ℝ)^4 :=
        sum_le_sum fun j _ => (sourceLegalK_bounds N d δ p hp hs j).2
      _ = _ := by norm_num

theorem sourceLegalKMass_sum (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) :
    HighSourcePayload.mass N δ Δ V (fun d => ∑ j, sourceLegalK N d δ p j) =
      ∑ j, sourceLegalKMass N δ Δ V p j := by
  unfold HighSourcePayload.mass sourceLegalKMass
  simp only [HighSourcePayload.mass, mul_sum]
  exact sum_comm

theorem sourceKTheta_sum (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) :
    HighSourcePayload.theta N δ Δ V (fun d => ∑ j, sourceLegalK N d δ p j) =
      ∑ j, sourceKTheta N δ Δ V p j := by
  unfold HighSourcePayload.theta sourceKTheta
  simp only [HighSourcePayload.theta, mul_sum]
  exact sum_comm

theorem sourceLegalKMass_theta_density_slack (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 4,
        ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
          (wuSingularSeries N/log N) * sourceLegalKMass N δ Δ V p j ≤
        (2/(1-2*δ))*sourceKTheta N δ Δ V p j +
          epsilon*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
      (((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
          (wuSingularSeries N/log N) * (∑ j, sourceLegalKMass N δ Δ V p j) ≤
        (2/(1-2*δ))*(∑ j, sourceKTheta N δ Δ V p j) +
          epsilon*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) := by
  obtain ⟨ρ, hr, T, hT4, hT⟩ :=
    HighSourcePayload.mass_theta_density_slack k hδ hδhi
      (show 0 ≤ 4*10*(4:ℝ)^4 by positivity) he
  refine ⟨ρ, hr, T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  constructor
  · intro j
    apply hT N hN i Δ V hb (fun d => sourceLegalK N d δ p j)
    intro d _
    have h := sourceLegalK_bounds N d δ p hp hs j
    exact ⟨h.1, h.2.trans (by norm_num)⟩
  · have h := hT N hN i Δ V hb (fun d => ∑ j, sourceLegalK N d δ p j)
      (fun d _ => sourceLegalK_sum_bounds N d δ p hp hs)
    rwa [sourceLegalKMass_sum, sourceKTheta_sum] at h

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeTupleGeometry

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real HighNonunitLegal LiLiuPrereqBuchstab

open scoped Classical

theorem tupleCubeEmbedding_coordinate {R : ℝ} (S : Finset PrimeTuple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R)
    (t : S) (j : Fin 4) :
    gridCoordinates R (tupleCubeEmbedding S hmem t) j =
      log (tupleCoordinates t.val j : ℝ) / log R := rfl

theorem tupleCubeEmbedding_log_sum {R : ℝ} (hR : 1 < R)
    (S : Finset PrimeTuple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) (t : S) :
    (∑ j, gridCoordinates R (tupleCubeEmbedding S hmem t) j) =
      log ((tupleList t.val).prod : ℝ) / log R := by
  simp only [tupleCubeEmbedding_coordinate, ← sum_div]
  congr 1
  rw [← tupleCoordinates_product t.val, log_prod]
  intro j _
  have hh := hmem t.val t.property (tupleCoordinates t.val j) (by
    have hj : j.val < (tupleList t.val).length := by rw [tupleList_length]; exact j.isLt
    simp only [tupleCoordinates, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)
  have hp := ((mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mp hh).1
  exact_mod_cast hp.ne_zero

theorem tuple_log_sub {N d : ℕ} {t : PrimeTuple} (hN : 0 < N) (hd : 0 < d)
    (ht : 0 < (tupleList t).prod) :
    log ((N : ℝ) / d) - log ((tupleList t).prod : ℝ) =
      log ((N : ℝ) / tupleProduct d t) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have ht' : ((tupleList t).prod : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  simp only [tupleProduct_literal, Nat.cast_mul, log_div hn hd',
    log_div hn (mul_ne_zero hd' ht'), log_mul hd' ht']
  ring

theorem tupleCubeEmbedding_legal_kernel {N d : ℕ} {δ : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hR : 1 < (N : ℝ)^(1/2-δ)/d)
    (S : Finset PrimeTuple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d))
    (t : S) (hprod : 0 < (tupleList t.val).prod) (hp : 1 < t.val.1)
    (hgate : tupleProduct d t.val * t.val.1 ≤ N) :
    let R := (N : ℝ)^(1/2-δ)/d
    let x := gridCoordinates R (tupleCubeEmbedding S hmem t)
    let j : Fin 4 := 2
    x ∈ legal j (omega3XPhi N d δ) ∧
    (omega3XPhi N d δ - ∑ i, x i) / x j =
      log ((N : ℝ)/tupleProduct d t.val) / log t.val.1 ∧
    buchstab (log ((N : ℝ)/tupleProduct d t.val) / log t.val.1) *
      ((N : ℝ)/tupleProduct d t.val) / log t.val.1 =
      ((N : ℝ)/d/log R) * primeSlabWeight R (tupleCubeEmbedding S hmem t) *
        G j (omega3XPhi N d δ) x := by
  dsimp only
  let R := (N : ℝ)^(1/2-δ)/d
  let x := gridCoordinates R (tupleCubeEmbedding S hmem t)
  let j : Fin 4 := 2
  have hlogR : 0 < log R := log_pos hR
  have hlogp : 0 < log (t.val.1 : ℝ) := log_pos (by exact_mod_cast hp)
  have hx : x j = log (t.val.1 : ℝ) / log R := by
    rfl
  have hsum := tupleCubeEmbedding_log_sum hR S hmem t
  have hsub := tuple_log_sub hN hd hprod
  have harg : (omega3XPhi N d δ - ∑ i, x i) / x j =
      log ((N : ℝ)/tupleProduct d t.val) / log t.val.1 := by
    rw [hx, hsum]
    unfold omega3XPhi
    rw [← sub_div, hsub, div_div_div_cancel_right₀ hlogR.ne']
  have hD : 0 < tupleProduct d t.val := by
    rw [tupleProduct_literal]
    exact Nat.mul_pos hd hprod
  have hl := log_le_log (by exact_mod_cast (lt_trans Nat.zero_lt_one hp) :
    (0 : ℝ) < t.val.1) ((legal_gate_iff N d t.val hD).mp hgate)
  have hlegal : x ∈ legal j (omega3XPhi N d δ) := by
    change (∑ i, x i) + x j ≤ _
    rw [hx, hsum]
    unfold omega3XPhi
    change log ((tupleList t.val).prod : ℝ) / log R + log (t.val.1 : ℝ) / log R ≤ _
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right hlogR).mpr
    rw [← hsub] at hl
    linarith
  refine ⟨hlegal, harg, ?_⟩
  rw [G_of_legal hlegal, harg, hx, tupleCubeEmbedding_weight]
  simp only [tupleProduct_literal, Nat.cast_mul]
  change _ = ((N : ℝ)/d/log R) * (1/((tupleList t.val).prod : ℝ)) *
    (buchstab (log ((N : ℝ)/(d * ((tupleList t.val).prod : ℝ))) / log t.val.1) /
      (log (t.val.1 : ℝ)/log R))
  field_simp

def closedDomain (b c e f : ℝ) : Fin 4 → Set (Fin 4 → ℝ) :=
  Fin.cases (FourPrimeContinuous.D16 c e)
    (Fin.cases (FourPrimeContinuous.D17 c e f)
      (Fin.cases (FourPrimeContinuous.D18 c e f)
        (Fin.cases (FourPrimeContinuous.D19 b c e f) Fin.elim0)))

theorem colour_one {b c e : ℝ} {q : ℕ}
    (h : secondFunctionalMotherColour b c e q = 1) : b ≤ (q : ℝ) ∧ (q : ℝ) < c := by
  unfold secondFunctionalMotherColour at h
  split_ifs at h <;> first | omega | constructor <;> linarith

theorem tuple_embedding_domain {N d : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hR : 1 < (N : ℝ)^(1/2-δ)/d)
    (S : Finset PrimeTuple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d))
    (t : S) (j : Fin 4) (ht : t.val ∈ actualPrimeTuples N δ p j d) :
    gridCoordinates _ (tupleCubeEmbedding S hmem t) ∈
      closedDomain (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) j := by
  let R := (N : ℝ)^(1/2-δ)/d
  let L := fun q : ℕ => log (q : ℝ)/log R
  obtain ⟨h3,h2,h1,_,hpre,hq⟩ := mem_primeTuples.mp ht
  have hpos1 := (mem_primeWindow.mp h1).1.pos
  have hpos2 := (mem_primeWindow.mp h2).1.pos
  have hpos3 := (mem_primeWindow.mp h3).1.pos
  have mono (q r : ℕ) (hq : 0 < q) (hqr : q ≤ r) : L q ≤ L r := by
    apply div_le_div_of_nonneg_right _ (log_pos hR).le
    exact log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqr)
  have h01 := mono _ _ hpos1 hpre.1.le
  have h12 := mono _ _ hpos2 hpre.2.1.le
  have h23 := mono _ _ hpos3 hq.2.1.le
  have two (q : ℕ) (hq0 : 0 < q)
      (hc : secondFunctionalMotherColour (wuLocalCutoff N δ d p.kappa1)
        (wuLocalCutoff N δ d p.kappa2) (wuLocalCutoff N δ d p.kappa3) q = 2) :
      1/p.kappa2 ≤ L q ∧ L q ≤ 1/p.kappa3 :=
    ⟨HighNonunit.log_coordinate_lower hR (HighUnitSource.colour_two hc).1,
      HighNonunit.log_coordinate_upper hR hq0 (HighUnitSource.colour_two hc).2.le⟩
  have three (q : ℕ)
      (hc : secondFunctionalMotherColour (wuLocalCutoff N δ d p.kappa1)
        (wuLocalCutoff N δ d p.kappa2) (wuLocalCutoff N δ d p.kappa3) q = 3) :
      1/p.kappa3 ≤ L q :=
    HighNonunit.log_coordinate_lower hR (HighUnitSource.colour_three hc)
  have hc := hpre.2.2
  have hlo := hq.2.2.1
  have hhi := hq.2.2.2
  revert hc hlo hhi
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) j
  · intro hc hlo hhi
    change _ = [2,2,2] at hc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    have hu : (t.val.2.2.2 : ℝ) ≤ wuLocalCutoff N δ d p.kappa3 := by
      simpa [lastUpper, FourPrimeUnit.word] using hhi
    exact ⟨(two _ hpos1 hc.1).1,h01,h12,h23,
      HighNonunit.log_coordinate_upper hR hq.1.pos hu⟩
  · intro hc hlo hhi
    change _ = [2,2,2] at hc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    have hl : wuLocalCutoff N δ d p.kappa3 ≤ (t.val.2.2.2 : ℝ) := by
      simpa [lastLower, FourPrimeUnit.word] using hlo
    have hu : (t.val.2.2.2 : ℝ) ≤ wuLocalCutoff N δ d p.s := by
      simpa [lastUpper, FourPrimeUnit.word] using hhi
    exact ⟨(two _ hpos1 hc.1).1,h01,h12,(two _ hpos3 hc.2.2).2,
      HighNonunit.log_coordinate_lower hR hl,HighNonunit.log_coordinate_upper hR hq.1.pos hu⟩
  · intro hc hlo hhi
    change _ = [2,2,3] at hc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    have hu : (t.val.2.2.2 : ℝ) ≤ wuLocalCutoff N δ d p.s := by
      simpa [lastUpper, FourPrimeUnit.word] using hhi
    exact ⟨(two _ hpos1 hc.1).1,h01,(two _ hpos2 hc.2.1).2,
      three _ hc.2.2,h23,HighNonunit.log_coordinate_upper hR hq.1.pos hu⟩
  · intro hc hlo hhi
    change _ = [1,3,3] at hc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    have hcol := colour_one hc.1
    have hu : (t.val.2.2.2 : ℝ) ≤ wuLocalCutoff N δ d p.s := by
      simpa [lastUpper, FourPrimeUnit.word] using hhi
    have he : 0 < p.kappa3 := lt_of_lt_of_le zero_lt_one (hp.one_le_s.trans hp.s_le_kappa3)
    exact ⟨HighNonunit.log_coordinate_lower hR hcol.1,
      HighNonunit.log_coordinate_upper hR hpos1 hcol.2.le,
      one_div_le_one_div_of_le he hp.kappa3_lt_kappa2.le,
      three _ hc.2.1,h12,h23,HighNonunit.log_coordinate_upper hR hq.1.pos hu⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeFiniteToClosedK

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real HighNonunitLegal LiLiuPrereqBuchstab

open scoped Classical

theorem closedK_domain (R b c e f phi : ℝ) (j : Fin 4) :
    closedK R b c e f phi j =
      FourPrimeContinuous.closedPrimeK (closedDomain b c e f j) R phi := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) j <;> rfl

theorem finiteTransport_closed (R phi : ℝ) (D : Set (Fin 4 → ℝ)) :
    FourPrimeContinuous.closedPrimeK D R phi =
      ∑ f : Fin 4 → primeSlabPrimes R, if gridCoordinates R f ∈ D then
        primeSlabWeight R f * G 2 phi (gridCoordinates R f) else 0 := by
  unfold FourPrimeContinuous.closedPrimeK
  apply HighNonunit.finiteTransport_sum_fintype_congr
  intro f
  by_cases hf : gridCoordinates R f ∈ D
  · simp only [Set.indicator_of_mem hf, ite_eq_left hf, FourPrimeContinuous.G]
  · simp only [Set.indicator_of_notMem hf, ite_eq_right hf, mul_zero]

theorem tuple_sum_le_closed_mask {m : ℕ} {R C phi : ℝ} (hR : 1 < R) (hC : 0 ≤ C)
    (S : Finset PrimeTuple) (E : S ↪ (Fin m → primeSlabPrimes R))
    (j : Fin m) (D : Set (Fin m → ℝ)) (F : PrimeTuple → ℝ)
    (hD : ∀ t : S, gridCoordinates R (E t) ∈ D)
    (hF : ∀ t : S, F t.val = C * primeSlabWeight R (E t) * G j phi (gridCoordinates R (E t))) :
    (∑ t ∈ S, F t) ≤ C * ∑ f : Fin m → primeSlabPrimes R,
      if gridCoordinates R f ∈ D then primeSlabWeight R f * G j phi (gridCoordinates R f) else 0 := by
  let w := fun f : Fin m → primeSlabPrimes R =>
    C * (if gridCoordinates R f ∈ D then primeSlabWeight R f * G j phi (gridCoordinates R f) else 0)
  have hw (f : Fin m → primeSlabPrimes R) : 0 ≤ w f := by
    dsimp only [w]
    split_ifs
    · exact mul_nonneg hC (mul_nonneg (by unfold primeSlabWeight; positivity)
        (G_bounds j phi (gridCoordinates_mem hR f)).1)
    · exact mul_nonneg hC le_rfl
  have he : (∑ f ∈ univ.image E, w f) = ∑ t ∈ S, F t := by
    rw [sum_image (fun a _ b _ h => E.injective h)]
    calc
      _ = ∑ t : S, F t.val := by
        apply sum_congr rfl
        intro t _
        dsimp only [w]
        rw [ite_eq_left (hD t), hF t]
        ring
      _ = _ := sum_coe_sort S F
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image E))
    (fun f _ _ => hw f)
  rw [he] at hle
  simpa only [w, mul_sum] using hle

theorem finite_inner_le_sourceClosedK {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 4)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    (∑ t ∈ legalPrimeTuples N δ p j d,
      buchstab (log ((N : ℝ)/tupleProduct d t) / log t.1) *
        ((N : ℝ)/tupleProduct d t) / log t.1) ≤
      ((N : ℝ)/d/log ((N : ℝ)^(1/2-δ)/d)) * sourceClosedK N d δ p j := by
  have hd0 : 0 < d := boxConvolutionSupport_pos
    (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
  have hR := (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
  let S := legalPrimeTuples N δ p j d
  have hmem : ∀ t ∈ S, ∀ r ∈ tupleList t,
      r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d) :=
    fun t ht => actual_tuple_cube (by omega) hδ hδhi hb p hp hs hd (mem_filter.mp ht).1
  have hprod (t : S) : 0 < (tupleList t.val).prod := by
    have hh := tupleProduct_pos hd0 (mem_filter.mp t.property).1
    rw [tupleProduct_literal] at hh
    by_contra hn
    have he := Nat.eq_zero_of_not_pos hn
    simp only [he, mul_zero, lt_self_iff_false] at hh
  have hprime (t : S) : 1 < t.val.1 :=
    (mem_primeWindow.mp (mem_primeTuples.mp (mem_filter.mp t.property).1).1).1.one_lt
  have hgate (t : S) : tupleProduct d t.val * t.val.1 ≤ N := (mem_filter.mp t.property).2
  have hscale : 0 ≤ (N : ℝ)/d/log ((N : ℝ)^(1/2-δ)/d) :=
    div_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg d)) (log_pos hR).le
  have hk (t : S) := tupleCubeEmbedding_legal_kernel (by omega) hd0 hR
    S hmem t (hprod t) (hprime t) (hgate t)
  unfold sourceClosedK
  rw [closedK_domain, finiteTransport_closed]
  apply tuple_sum_le_closed_mask hR hscale S (tupleCubeEmbedding S hmem) 2
  · intro t
    exact tuple_embedding_domain hp hR S hmem t j (mem_filter.mp t.property).1
  · intro t
    exact (hk t).2.2

theorem finiteBuchstabMain_le_sourceClosedKMass {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 4) :
    finiteBuchstabMain N δ Δ V p j ≤ sourceClosedKMass N δ Δ V p j := by
  unfold finiteBuchstabMain sourceClosedKMass HighSourcePayload.mass
  apply sum_le_sum
  intro d hd
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (finite_inner_le_sourceClosedK hN hδ hδhi hb p hp hs j hd)
    (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d))

theorem finiteBuchstabMain_all4_le_sourceClosedKMass {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    (∑ j : Fin 4, finiteBuchstabMain N δ Δ V p j) ≤
      ∑ j : Fin 4, sourceClosedKMass N δ Δ V p j :=
  sum_le_sum (fun j _ => finiteBuchstabMain_le_sourceClosedKMass hN hδ hδhi hb p hp hs j)

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeSourceKPayment

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real Filter

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem sourceClosedKMass_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s → ∀ j : Fin 4,
        |sourceClosedKMass N δ Δ V p j - sourceLegalKMass N δ Δ V p j| ≤
        epsilon * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  have heta := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT4, hT⟩ := sourceClosedK_uniform k hδ hδhi (mul_pos he heta)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs j
  have hN2 : 2 ≤ N := by omega
  let W := convolutionWuWindows N Δ V
  let w := fun d : ℕ => (convolutionCoeff W d : ℝ) *
    ((N:ℝ)/d/log ((N:ℝ)^(1/2-δ)/d))
  let E := fun d => sourceClosedK N d δ p j - sourceLegalK N d δ p j
  have hid : sourceClosedKMass N δ Δ V p j - sourceLegalKMass N δ Δ V p j =
      ∑ d ∈ boxConvolutionSupport W, w d * E d := by
    unfold sourceClosedKMass sourceLegalKMass HighSourcePayload.mass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    dsimp only [w, E, W]
    ring
  rw [hid]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, |w d * E d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ boxConvolutionSupport W,
        epsilon * ((N:ℝ)/log N) * ((convolutionCoeff W d : ℝ)/d) := by
      apply sum_le_sum
      intro d hd
      have hg := omega3XPhi_source_bounds hN2 hδ hδhi hb hd
      have hlog := log_pos hg.2.1
      have hw : 0 ≤ w d := by dsimp only [w]; positivity
      have hE : |E d| ≤ epsilon * wuLocalExponent k δ :=
        (hT N hN i Δ V hb p hp hs d hd j).le
      have hscale := omega3X_log_scale_error_le hN2 hδ hδhi hb hd he.le
      calc
        _ = w d * |E d| := by rw [abs_mul, abs_of_nonneg hw]
        _ ≤ w d * (epsilon * wuLocalExponent k δ) :=
          mul_le_mul_of_nonneg_left hE hw
        _ = (convolutionCoeff W d : ℝ) *
            ((N:ℝ) / ((d:ℝ) * log ((N:ℝ)^(1/2-δ)/d)) *
              (epsilon * wuLocalExponent k δ)) := by dsimp only [w]; ring
        _ ≤ (convolutionCoeff W d : ℝ) * (epsilon * ((N:ℝ)/log N) / d) :=
          mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [← mul_sum]; rfl

theorem sourceClosedKMass_four_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        (∀ j : Fin 4,
          |sourceClosedKMass N δ Δ V p j - sourceLegalKMass N δ Δ V p j| ≤
          epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
        (∑ j : Fin 4, |sourceClosedKMass N δ Δ V p j - sourceLegalKMass N δ Δ V p j|) ≤
          epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ∧
        |(∑ j : Fin 4, sourceClosedKMass N δ Δ V p j) -
          (∑ j : Fin 4, sourceLegalKMass N δ Δ V p j)| ≤
          epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT4, hT⟩ := sourceClosedKMass_uniform k hδ hδhi
    (show 0 < epsilon/4 by positivity)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  have h := hT N hN i Δ V hb p hp hs
  have hsum : (∑ j : Fin 4,
      |sourceClosedKMass N δ Δ V p j - sourceLegalKMass N δ Δ V p j|) ≤
      epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
    calc
      _ ≤ ∑ _j : Fin 4, (epsilon/4) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) :=
        sum_le_sum fun j _ => h j
      _ = _ := by simp; ring
  refine ⟨fun j => (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ j)).trans hsum,
    hsum, ?_⟩
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans hsum

theorem source_error_theta_payment {k N i : ℕ} {δ Δ epsilon A E : ℝ}
    {V : Fin i → ℝ} (hN4 : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (hA : 0 ≤ A) (he : 0 < epsilon)
    (hE : E ≤ (epsilon/(A+1)) * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :
    A * (wuSingularSeries N / log N) * E ≤
      epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hAp : 0 < A+1 := by positivity
  have he' : 0 < epsilon/(A+1) := div_pos he hAp
  let W := convolutionWuWindows N Δ V
  let Theta := boxTheta N ((N:ℝ)^(1/2-δ)) W
  let X := wuSingularSeries N / log N * ((N:ℝ)/log N) *
    boxConvolutionReciprocalMass W
  have hlog : 0 < log (N:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hmass : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hpay : X ≤ Theta/2 := HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb
  have hTheta : 0 ≤ Theta := by linarith
  have hbudget : A * (epsilon/(A+1)) ≤ epsilon := by
    rw [← mul_div_assoc, div_le_iff₀ hAp]
    nlinarith
  calc
    _ ≤ A * (wuSingularSeries N / log N) *
        ((epsilon/(A+1)) * ((N:ℝ)/log N) * boxConvolutionReciprocalMass W) :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg hA (div_nonneg hC hlog.le))
    _ = (A * (epsilon/(A+1))) * X := by dsimp only [X]; ring
    _ ≤ (A * (epsilon/(A+1))) * (Theta/2) :=
      mul_le_mul_of_nonneg_left hpay (mul_nonneg hA he'.le)
    _ ≤ epsilon * (Theta/2) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ ≤ epsilon * Theta := mul_le_mul_of_nonneg_left (by linarith) he.le

theorem sourceClosedKMass_four_theta (k : ℕ) {δ epsilon A : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hA : 0 ≤ A) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        (∀ j : Fin 4, A * (wuSingularSeries N / log N) *
          |sourceClosedKMass N δ Δ V p j - sourceLegalKMass N δ Δ V p j| ≤
          epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
        A * (wuSingularSeries N / log N) *
          (∑ j : Fin 4, |sourceClosedKMass N δ Δ V p j - sourceLegalKMass N δ Δ V p j|) ≤
          epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
        A * (wuSingularSeries N / log N) *
          |(∑ j : Fin 4, sourceClosedKMass N δ Δ V p j) -
            (∑ j : Fin 4, sourceLegalKMass N δ Δ V p j)| ≤
          epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT4, hT⟩ := sourceClosedKMass_four_uniform k hδ hδhi
    (show 0 < epsilon/(A+1) by positivity)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  obtain ⟨hj, hsum, hall⟩ := hT N hN i Δ V hb p hp hs
  exact ⟨fun j => source_error_theta_payment (hT4.trans hN) hδ hδhi hb hA he (hj j),
    source_error_theta_payment (hT4.trans hN) hδ hδhi hb hA he hsum,
    source_error_theta_payment (hT4.trans hN) hδ hδhi hb hA he hall⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeKThetaJoinedSource

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real

open scoped Classical

theorem source_four_kTheta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass ≤
        (2/(1-2*δ))*sourceKTheta N δ Δ V p j + ε*Θ) ∧
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass) ≤
        (2/(1-2*δ))*(∑ j : Fin 4, sourceKTheta N δ Δ V p j) + ε*Θ := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨ρ,hρ,T0,hT0,hnorm⟩ := sourceLegalKMass_theta_density_slack k hδ hδhi he
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hD : 0 < 1-2*δ := by linarith
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨T1,_,hfinite⟩ := source_four_finite_density k hδ hδhi hρ he
  obtain ⟨T2,_,hquad⟩ := sourceClosedKMass_four_theta k hδ hδhi hA he
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hN0 := (le_max_left T0 _).trans hN
  have hN12 := (le_max_right T0 _).trans hN
  have hN4 := hT0.trans hN0
  let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
  let C := A * (wuSingularSeries N/log N)
  have hC : 0 ≤ C := mul_nonneg hA (div_nonneg
    (wuSingularSeries_pos N (by omega)).le
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le)
  have hf := hfinite N ((le_max_left T1 T2).trans hN12) hn i Δ V hb p hp hs
  have hq := hquad N ((le_max_right T1 T2).trans hN12) i Δ V hb p hp hs
  have hu := hnorm N hN0 i Δ V hb p hp hs
  have join (x F K L U : ℝ)
      (hx : x ≤ F * (A * wuSingularSeries N/log N) + (ε/3)*Θ)
      (hFK : F ≤ K) (hKL : C*|K-L| ≤ (ε/3)*Θ)
      (hU : C*L ≤ (2/(1-2*δ))*U + (ε/3)*Θ) :
      x ≤ (2/(1-2*δ))*U + ε*Θ := by
    have hstep := mul_le_mul_of_nonneg_right hFK hC
    have hdiff := mul_le_mul_of_nonneg_left (le_abs_self (K-L)) hC
    rw [mul_div_assoc] at hx
    change x ≤ F*C + (ε/3)*Θ at hx
    nlinarith only [hx,hstep,hdiff,hKL,hU]
  constructor
  · intro j
    exact join _ _ _ _ _ (hf.1 j)
      (finiteBuchstabMain_le_sourceClosedKMass hN4 hδ hδhi hb p hp hs j)
      (hq.1 j) (hu.1 j)
  · exact join _ _ _ _ _ hf.2
      (finiteBuchstabMain_all4_le_sourceClosedKMass hN4 hδ hδhi hb p hp hs)
      hq.2.2 hu.2

end Wu2008DoubleSieve.FourPrimeNonunit

namespace Wu2008DoubleSieve.SecondFunctionalZeroWidth

open Finset Real FourthRowPhiOmega2

open scoped Classical

end Wu2008DoubleSieve.SecondFunctionalZeroWidth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFullKThetaMother

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighSourcePayload

open scoped Classical

noncomputable def secondFunctionalCombinedKernel (N d : ℕ) (δ : ℝ)
    (p : SecondFunctionalParameters) : ℝ :=
  paired N d δ p + ∑ j : Fin 4, FourPrimeNonunit.sourceLegalK N d δ p j

noncomputable def secondFunctionalCombinedTheta (N : ℕ) (δ Δ : ℝ) {i : ℕ}
    (V : Fin i → ℝ) (p : SecondFunctionalParameters) : ℝ :=
  theta N δ Δ V (fun d => secondFunctionalCombinedKernel N d δ p)

theorem secondFunctionalCombinedTheta_eq (N : ℕ) (δ Δ : ℝ) {i : ℕ}
    (V : Fin i → ℝ) (p : SecondFunctionalParameters) :
    secondFunctionalCombinedTheta N δ Δ V p = pairedTheta N δ Δ V p +
      ∑ j : Fin 4, FourPrimeNonunit.sourceKTheta N δ Δ V p j := by
  rw [← FourPrimeNonunit.sourceKTheta_sum]
  simp only [secondFunctionalCombinedTheta, secondFunctionalCombinedKernel,
    pairedTheta, theta, mul_add, sum_add_distrib]

theorem secondFunctional_full_kTheta_mother
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S + ε) *
              boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) +
          (∑ j ∈ Icc 5 15, secondFunctionalMotherGammaSum p N δ
            (convolutionWuWindows N Δ V) j) +
          (2/(1-2*δ))*secondFunctionalCombinedTheta N δ Δ V p := by
  obtain ⟨T0,hT0,hbase⟩ := secondFunctional_fourprime_physical_joined_source
    p hp hs hs3 hS hS5 k hk hδ hδhi (half_pos hε)
  obtain ⟨T1,_,hK⟩ := FourPrimeNonunit.source_four_kTheta k hδ (by linarith) (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb
  have h0 := hbase N ((le_max_left _ _).trans hN) he i Δ V hb
  have h1 := (hK N ((le_max_right _ _).trans hN) he i Δ V hb p hp hs.le).2
  rw [secondFunctionalCombinedTheta_eq]
  nlinarith only [h0,h1]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalGamma9IntegralMother

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighSourcePayload

open scoped Classical

theorem secondFunctional_gamma9_integral_mother
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S +
            (2/(1-2*δ))*omega3XIntegralEnvelope p.kappa3 p.kappa1 + ε) *
              boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) +
          (∑ j ∈ (Icc 5 15).erase 9, secondFunctionalMotherGammaSum p N δ
            (convolutionWuWindows N Δ V) j) +
          (2/(1-2*δ))*secondFunctionalCombinedTheta N δ Δ V p := by
  obtain ⟨T0,hT0,h0⟩ := secondFunctional_full_kTheta_mother p hp hs hs3 hS hS5
    k hk hδ hδhi (half_pos hε)
  obtain ⟨T9,hT9,h9⟩ := secondFunctionalMother_gamma9_integral_upper k hδ
    (by linarith) (half_pos hε)
  refine ⟨max T0 T9, hT0.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb
  have h := h0 N ((le_max_left _ _).trans hN) he i Δ V hb
  rw [← sum_erase_add _ _ (show (9 : ℕ) ∈ Icc 5 15 by norm_num)] at h
  have hg := h9 N ((le_max_right _ _).trans hN) he i Δ V hb p hp hs.le
  nlinarith only [h, hg]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleGroupedMother

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighSourcePayload

open scoped Classical

theorem lowerTriple_remaining_ledger (F : ℕ → ℝ) :
    (∑ j ∈ (Icc 5 15).erase 9, F j) =
      (∑ j ∈ Icc 5 8, F j) + (F 10+F 11+F 12+F 13+F 14+F 15) := by
  have hs : (Icc 5 15 : Finset ℕ).erase 9 = Icc 5 8 ∪ Icc 10 15 := by
    ext j
    simp only [mem_erase, mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc 5 8 : Finset ℕ) (Icc 10 15) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    simp only [mem_Icc] at hj hk
    omega
  rw [hs, sum_union hd]
  congr 1
  norm_num [Finset.sum_Icc_succ_top]

theorem secondFunctional_lower_triple_grouped_mother
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S +
            (2/(1-2*δ))*omega3XIntegralEnvelope p.kappa3 p.kappa1 + ε) *
              boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) +
          (∑ j ∈ Icc 5 8, secondFunctionalMotherGammaSum p N δ
            (convolutionWuWindows N Δ V) j) +
          (∑ j : Fin 6, (LowerTripleGrouped.sourceFamily N δ Δ V p j).primeMass) +
          (2/(1-2*δ))*secondFunctionalCombinedTheta N δ Δ V p := by
  obtain ⟨T,hT,hbase⟩ := secondFunctional_gamma9_integral_mother p hp hs hs3 hS hS5
    k hk hδ hδhi hε
  refine ⟨T,hT,?_⟩
  intro N hN he i Δ V hb
  have h := hbase N hN he i Δ V hb
  have hN4 : 4 ≤ N := hT.trans hN
  have hd : δ < 1/2 := by linarith
  have h10 := LowerTripleGrouped.gamma10_source_upper hN4 he hδ hd hb p hp
  have h11 := LowerTripleGrouped.gamma11_source_upper hN4 he hδ hd hb p hp
  have h12 := LowerTripleGrouped.gamma12_source_upper hN4 he hδ hd hb p hp
  have h13 := LowerTripleGrouped.gamma13_source_upper hN4 he hδ hd hb p hp
  have h14 := LowerTripleGrouped.gamma14_source_upper hN4 he hδ hd hb p hp
  have h15 := LowerTripleGrouped.gamma15_source_upper hN4 he hδ hd hb p hp
  rw [lowerTriple_remaining_ledger] at h
  have hf (F : Fin 6 → ℝ) : (∑ j, F j) =
      F 0 + (F 1 + (F 2 + (F 3 + (F 4 + F 5)))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hf]
  linarith only [h, h10, h11, h12, h13, h14, h15]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleUnitNegligible

namespace Wu2008DoubleSieve.LowerTripleGroupedFinite

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

theorem sourceR_square_le {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    ((N:ℝ)^(1/2-δ)/d)^2 ≤ (N:ℝ)/d := by
  have hd0 : 0 < d := boxConvolutionSupport_pos
    (fun _ _ h => (mem_convolutionWuWindows.mp h).1.pos) hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hdR : (0:ℝ) < d := by positivity
  have hg := omega3XPhi_source_bounds hN hδ hδhi hb hd
  have hX : (0:ℝ) < (N:ℝ)/d := div_pos (by positivity) hdR
  have hphi : 2 ≤ omega3XPhi N d δ := le_trans
    (le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith))) hg.2.2.1
  rw [omega3XPhi, le_div_iff₀ (log_pos hg.2.1)] at hphi
  apply (log_le_log_iff (sq_pos_of_pos (lt_trans zero_lt_one hg.2.1)) hX).mp
  simpa only [log_pow, Nat.cast_ofNat] using hphi

theorem actual_tuple_product_le {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    {j : Fin 6} {t : PrimeTriple} (ht : t ∈ actualPrimeTriples N δ p j d) :
    ((tupleList t).prod : ℝ) ≤ (((N:ℝ)^(1/2-δ)/d)^(3/2:ℝ)) := by
  let R := (N:ℝ)^(1/2-δ)/d
  have hR : 0 < R := lt_trans zero_lt_one
    (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.1
  have hc := actual_tuple_cube hN hδ hδhi hb p hp hs hd ht
  have hcoord (j : Fin 3) : (tupleCoordinates t j : ℝ) ≤ R^(1/2:ℝ) := by
    have hj : j.val < (tupleList t).length := by rw [tupleList_length]; exact j.isLt
    have hm : tupleCoordinates t j ∈ tupleList t := by
      simp only [tupleCoordinates, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    exact ((mem_primesIcc (rpow_nonneg hR.le _)).mp (hc _ hm)).2.2
  have hh := Finset.prod_le_prod₀ (s := (univ : Finset (Fin 3)))
    (fun j _ => Nat.cast_nonneg (tupleCoordinates t j)) (fun j _ => hcoord j)
  rw [tupleCoordinates_product, prod_const, card_univ, Fintype.card_fin] at hh
  have he : (R^(1/2:ℝ))^3 = R^(3/2:ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hR.le]
    norm_num
  exact hh.trans_eq he

theorem unitMass_power_le {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 6)
    (hmass : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (∑ q ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d), 1/(q:ℝ)) ≤ 5) :
    unitMass N δ Δ V p j ≤ 5^3 * (N:ℝ) * (N:ℝ)^(-wuLocalExponent k δ/2) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  have inner (d : ℕ) (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
      (∑ t ∈ actualPrimeTriples N δ p j d, if tupleProduct d t ≤ N then (1:ℝ) else 0) ≤
        5^3 * ((N:ℝ)/d) * (N:ℝ)^(-wuLocalExponent k δ/2) := by
    let R := (N:ℝ)^(1/2-δ)/d
    have hg := omega3XPhi_source_bounds hN hδ hδhi hb hd
    have hR : 0 < R := lt_trans zero_lt_one hg.2.1
    have hrec := tuple_reciprocal_le (actualPrimeTriples N δ p j d)
      (fun t ht => actual_tuple_cube hN hδ hδhi hb p hp hs hd ht) (hmass d hd)
    have hpw : R^(3/2:ℝ) ≤ ((N:ℝ)/d) * (N:ℝ)^(-wuLocalExponent k δ/2) := by
      have he : R^(3/2:ℝ) = R^2 * R^(-(1/2):ℝ) := by
        rw [← rpow_two, ← rpow_add hR]
        norm_num
      have hn := rpow_le_rpow_of_nonpos
        (rpow_pos_of_pos (by positivity : (0:ℝ) < N) _) hg.1 (by norm_num : (-(1/2):ℝ) ≤ 0)
      rw [← rpow_mul (by positivity : (0:ℝ) ≤ N)] at hn
      have hexp : wuLocalExponent k δ * (-(1/2)) = -wuLocalExponent k δ/2 := by ring
      rw [hexp] at hn
      rw [he]
      exact mul_le_mul (sourceR_square_le hN hδ hδhi hb hd) hn
        (rpow_nonneg hR.le _) (by positivity)
    calc
      _ ≤ ∑ t ∈ actualPrimeTriples N δ p j d,
          R^(3/2:ℝ) * (1/((tupleList t).prod : ℝ)) := by
        apply sum_le_sum
        intro t ht
        have ht0 : 0 < (tupleList t).prod := by
          have hh := tupleProduct_pos (show 0 < 1 by omega) ht
          simpa only [tupleProduct_literal, one_mul] using hh
        have htR : (0:ℝ) < (tupleList t).prod := by exact_mod_cast ht0
        have hc : (1:ℝ) ≤ R^(3/2:ℝ) / ((tupleList t).prod : ℝ) :=
          (le_div_iff₀ htR).mpr (by
            simpa only [one_mul] using actual_tuple_product_le hN hδ hδhi hb p hp hs hd ht)
        calc
          _ ≤ (1:ℝ) := by split_ifs <;> norm_num
          _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul] using hc
      _ = R^(3/2:ℝ) * (∑ t ∈ actualPrimeTriples N δ p j d,
          1/((tupleList t).prod : ℝ)) := by rw [mul_sum]
      _ ≤ R^(3/2:ℝ) * 5^3 := mul_le_mul_of_nonneg_left hrec (rpow_nonneg hR.le _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hpw (by norm_num : (0:ℝ) ≤ 5^3)]
  unfold unitMass boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        (5^3 * ((N:ℝ)/d) * (N:ℝ)^(-wuLocalExponent k δ/2)) :=
      mul_le_mul_of_nonneg_left (inner d hd) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem unit_power_log_decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => log (N:ℝ) * (N:ℝ)^(-a)) atTop (nhds 0) := by
  have hh := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have he : Tendsto (fun R : ℝ => log R * R^(-a)) atTop (nhds 0) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    rw [rpow_neg hR.le, div_eq_mul_inv]
  exact he.comp tendsto_natCast_atTop_atTop

theorem unitMass_six_negligible (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 6, unitMass N δ Δ V p j ≤ ε * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 6, unitMass N δ Δ V p j) ≤ ε * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := HighNonunit.source_cube_mass k hδ hδhi
  have ha : 0 < wuLocalExponent k δ/2 := half_pos (wuLocalExponent_pos k hδ hδhi)
  obtain ⟨T1,h1⟩ := eventually_atTop.mp
    ((unit_power_log_decay ha).eventually (gt_mem_nhds (show (0:ℝ) < ε/(6*5^3) by positivity)))
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp hs
  have hN0 := (le_max_left T0 T1).trans hN
  have hN4 := hT0.trans hN0
  have hl : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsmall := (h1 N ((le_max_right T0 T1).trans hN)).le
  have hn : (N:ℝ)^(-wuLocalExponent k δ/2) ≤ ε/(6*5^3)/log N := by
    apply (le_div_iff₀ hl).mpr
    simpa only [neg_div, mul_comm] using hsmall
  let W := boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)
  have hW : 0 ≤ W := sum_nonneg (fun _ _ => by positivity)
  have hj (j : Fin 6) : unitMass N δ Δ V p j ≤
      (ε/6) * ((N:ℝ)/log N) * W := by
    apply (unitMass_power_le (by omega) hδ hδhi hb p hp hs j (h0 N hN0 i Δ V hb)).trans
    calc
      _ ≤ 5^3 * (N:ℝ) * (ε/(6*5^3)/log N) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) hW
      _ = _ := by ring
  constructor
  · intro j
    exact (hj j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : ε/6 ≤ ε) (div_nonneg (by positivity) hl.le)) hW)
  · have hh := sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hj j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh
    calc
      _ ≤ 6 * ((ε/6) * ((N:ℝ)/log N) * W) := hh
      _ = _ := by dsimp only [W]; ring

end Wu2008DoubleSieve.LowerTripleGroupedFinite

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleBuchstabDensity

namespace Wu2008DoubleSieve.LowerTripleGrouped

open LowerTripleGroupedFinite

open Finset Real

open scoped Classical

theorem source_six_buchstab_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass ≤
        finiteBuchstabMain N δ Δ V p j * A + ε*Θ) ∧
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 6, finiteBuchstabMain N δ Δ V p j) * A + ε*Θ := by
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 < A := mul_pos (mul_pos (by linarith)
    (by positivity)) (div_pos (by norm_num) (by linarith))
  obtain ⟨T0,hT0,h0⟩ := source_six_finite_density k hδ hδhi hρ (half_pos hε)
  obtain ⟨T1,_,h1⟩ := unitMass_six_negligible k hδ hδhi (div_pos hε hA)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hN4 := hT0.trans ((le_max_left T0 T1).trans hN)
  have hC : 0 ≤ wuSingularSeries N / log N := div_nonneg
    (wuSingularSeries_pos N (by omega)).le
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have ha := h0 N ((le_max_left _ _).trans hN) hn i Δ V hb p hp hs
  have hu := h1 N ((le_max_right _ _).trans hN) i Δ V hb p hp hs
  have hc := mul_le_mul_of_nonneg_left
    (HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb) hε.le
  have hcancel : (ε/A) * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) *
      (A * (wuSingularSeries N/log N)) =
      ε * (wuSingularSeries N/log N * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by
    field_simp
  have join (x u b : ℝ)
      (hx : x ≤ (u+b) * (A * wuSingularSeries N/log N) +
        (ε/2)*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V))
      (hu : u ≤ (ε/A)*((N:ℝ)/log N)*
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :
      x ≤ b * (A * wuSingularSeries N/log N) +
        ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    have hh := mul_le_mul_of_nonneg_right hu (mul_nonneg hA.le hC)
    rw [hcancel] at hh
    rw [mul_div_assoc] at hx ⊢
    rw [add_mul] at hx
    linarith
  exact ⟨fun j => join _ _ _ (ha.1 j) (hu.1 j), join _ _ _ ha.2 hu.2⟩

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleTupleGeometry

namespace Wu2008DoubleSieve.LowerTripleGroupedFinite

open Finset Real HighNonunitLegal LiLiuPrereqBuchstab

open scoped Classical

theorem tupleCubeEmbedding_coordinate {R : ℝ} (S : Finset PrimeTriple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R)
    (t : S) (j : Fin 3) :
    gridCoordinates R (tupleCubeEmbedding S hmem t) j =
      log (tupleCoordinates t.val j : ℝ) / log R := rfl

theorem tupleCubeEmbedding_log_sum {R : ℝ} (hR : 1 < R)
    (S : Finset PrimeTriple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) (t : S) :
    (∑ j, gridCoordinates R (tupleCubeEmbedding S hmem t) j) =
      log ((tupleList t.val).prod : ℝ) / log R := by
  simp only [tupleCubeEmbedding_coordinate, ← sum_div]
  congr 1
  rw [← tupleCoordinates_product t.val, log_prod]
  intro j _
  have hh := hmem t.val t.property (tupleCoordinates t.val j) (by
    have hj : j.val < (tupleList t.val).length := by rw [tupleList_length]; exact j.isLt
    simp only [tupleCoordinates, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)
  have hp := ((mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mp hh).1
  exact_mod_cast hp.ne_zero

theorem tuple_log_sub {N d : ℕ} {t : PrimeTriple} (hN : 0 < N) (hd : 0 < d)
    (ht : 0 < (tupleList t).prod) :
    log ((N : ℝ) / d) - log ((tupleList t).prod : ℝ) =
      log ((N : ℝ) / tupleProduct d t) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have ht' : ((tupleList t).prod : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  simp only [tupleProduct_literal, Nat.cast_mul, log_div hn hd',
    log_div hn (mul_ne_zero hd' ht'), log_mul hd' ht']
  ring

theorem tupleCubeEmbedding_kernel {N d : ℕ} {δ : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hR : 1 < (N : ℝ)^(1/2-δ)/d)
    (hphi : 2 ≤ omega3XPhi N d δ)
    (S : Finset PrimeTriple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d))
    (t : S) (hprod : 0 < (tupleList t.val).prod) (hq : 1 < t.val.2.1) :
    buchstab (log ((N : ℝ)/tupleProduct d t.val) / log t.val.2.1) *
      ((N : ℝ)/tupleProduct d t.val) / log t.val.2.1 =
      ((N : ℝ)/(d*log ((N : ℝ)^(1/2-δ)/d))) *
        primeSlabWeight _ (tupleCubeEmbedding S hmem t) *
          LowerTripleContinuous.G (omega3XPhi N d δ)
            (gridCoordinates _ (tupleCubeEmbedding S hmem t)) := by
  let R := (N : ℝ)^(1/2-δ)/d
  let x := gridCoordinates R (tupleCubeEmbedding S hmem t)
  have hlogR : 0 < log R := log_pos hR
  have hlogq : 0 < log (t.val.2.1 : ℝ) := log_pos (by exact_mod_cast hq)
  have hx : x 1 = log (t.val.2.1 : ℝ) / log R := rfl
  have hsum := tupleCubeEmbedding_log_sum hR S hmem t
  have hsub := tuple_log_sub hN hd hprod
  have harg : (omega3XPhi N d δ - ∑ i, x i) / x 1 =
      log ((N : ℝ)/tupleProduct d t.val) / log t.val.2.1 := by
    rw [hx, hsum]
    unfold omega3XPhi
    rw [← sub_div, hsub, div_div_div_cancel_right₀ hlogR.ne']
  have hl : x ∈ legal 1 (omega3XPhi N d δ) := LowerTripleContinuous.cube_legal hphi (gridCoordinates_mem hR
    (tupleCubeEmbedding S hmem t))
  change _ = ((N : ℝ)/(d*log R)) * _ * G 1 (omega3XPhi N d δ) x
  rw [G_of_legal hl, harg, hx, tupleCubeEmbedding_weight]
  simp only [tupleProduct_literal, Nat.cast_mul]
  field_simp

theorem tuple_embedding_closed_domain {N d : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    (hR : 1 < (N : ℝ)^(1/2-δ)/d)
    (S : Finset PrimeTriple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d))
    (t : S) (j : Fin 6) (ht : t.val ∈ actualPrimeTriples N δ p j d)
    (hrlo : (LowerTripleGrouped.actualBands N δ p j d).2.2.2.2.1 ≤ (t.val.2.2 : ℝ)) :
    gridCoordinates _ (tupleCubeEmbedding S hmem t) ∈
      LowerTripleContinuous.D (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) j := by
  let R := (N : ℝ)^(1/2-δ)/d
  let L := fun q : ℕ => log (q : ℝ)/log R
  obtain ⟨hp,hq,_,hpq,hpre,hr,hl,hu⟩ := mem_primeTriples.mp ht
  have hp0 := (mem_primeWindow.mp hp).1.pos
  have hq0 := (mem_primeWindow.mp hq).1.pos
  have h01 : L t.val.1 ≤ L t.val.2.1 :=
    div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hp0)
      (by exact_mod_cast hpq.le)) (log_pos hR).le
  have h12 : L t.val.2.1 ≤ L t.val.2.2 :=
    div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hq0)
      ((le_max_left _ _).trans hl.le)) (log_pos hR).le
  have lower (q : ℕ) (a : ℝ) (h : wuLocalCutoff N δ d a ≤ (q : ℝ)) : 1/a ≤ L q :=
    HighNonunit.log_coordinate_lower hR h
  have upper (q : ℕ) (a : ℝ) (hq' : 0 < q)
      (h : (q : ℝ) ≤ wuLocalCutoff N δ d a) : L q ≤ 1/a :=
    HighNonunit.log_coordinate_upper hR hq' h
  change LowerTripleGrouped.actualPre N δ p j d t.val.1 t.val.2.1 at hpre
  revert hu
  revert hrlo
  revert hpre
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (fun i => Fin.elim0 i)))))) j
  all_goals
    intro hpre hrlo hu
    simp only [LowerTripleGrouped.actualPre, LowerTripleGrouped.actualBands,
      LowerTripleGrouped.bands, Matrix.cons_val_zero, Matrix.cons_val_succ] at hpre hrlo hu
    rcases hpre with ⟨hpl,hpu,hql,hqu⟩
    change _ ≤ L t.val.1 ∧ L t.val.1 ≤ _ ∧ _ ≤ L t.val.2.1 ∧ L t.val.2.1 ≤ _ ∧
      _ ≤ L t.val.2.2 ∧ L t.val.2.2 ≤ _ ∧ L t.val.1 ≤ L t.val.2.1 ∧ L t.val.2.1 ≤ L t.val.2.2
    exact ⟨lower _ _ hpl, upper _ _ hp0 hpu.le, lower _ _ hql,
      upper _ _ hq0 hqu.le, lower _ _ hrlo, upper _ _ hr.pos hu, h01, h12⟩

end Wu2008DoubleSieve.LowerTripleGroupedFinite

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleFiniteToClosedK

namespace Wu2008DoubleSieve.LowerTripleGroupedFinite

open Finset Real HighNonunitLegal LiLiuPrereqBuchstab

open scoped Classical

theorem closedPrimeK_sum (R phi : ℝ) (D : Set (Fin 3 → ℝ)) :
    LowerTripleContinuous.closedPrimeK D R phi =
      ∑ f : Fin 3 → primeSlabPrimes R, if gridCoordinates R f ∈ D then
        primeSlabWeight R f * G 1 phi (gridCoordinates R f) else 0 := by
  unfold LowerTripleContinuous.closedPrimeK
  apply sum_congr rfl
  intro f _
  by_cases hf : gridCoordinates R f ∈ D
  · simp only [Set.indicator_of_mem hf, ite_eq_left hf, LowerTripleContinuous.G]
  · simp only [Set.indicator_of_notMem hf, ite_eq_right hf, mul_zero]

theorem tuple_sum_le_closed_mask {m : ℕ} {R C phi : ℝ} (hR : 1 < R) (hC : 0 ≤ C)
    (S : Finset PrimeTriple) (E : S ↪ (Fin m → primeSlabPrimes R))
    (j : Fin m) (D : Set (Fin m → ℝ)) (F : PrimeTriple → ℝ)
    (hD : ∀ t : S, gridCoordinates R (E t) ∈ D)
    (hF : ∀ t : S, F t.val = C * primeSlabWeight R (E t) * G j phi (gridCoordinates R (E t))) :
    (∑ t ∈ S, F t) ≤ C * ∑ f : Fin m → primeSlabPrimes R,
      if gridCoordinates R f ∈ D then primeSlabWeight R f * G j phi (gridCoordinates R f) else 0 := by
  let w := fun f : Fin m → primeSlabPrimes R =>
    C * (if gridCoordinates R f ∈ D then primeSlabWeight R f * G j phi (gridCoordinates R f) else 0)
  have hw (f : Fin m → primeSlabPrimes R) : 0 ≤ w f := by
    dsimp only [w]
    split_ifs
    · exact mul_nonneg hC (mul_nonneg (by unfold primeSlabWeight; positivity)
        (G_bounds j phi (gridCoordinates_mem hR f)).1)
    · exact mul_nonneg hC le_rfl
  have he : (∑ f ∈ univ.image E, w f) = ∑ t ∈ S, F t := by
    rw [sum_image (fun a _ b _ h => E.injective h)]
    calc
      _ = ∑ t : S, F t.val := by
        apply sum_congr rfl
        intro t _
        dsimp only [w]
        rw [ite_eq_left (hD t), hF t]
        ring
      _ = _ := sum_coe_sort S F
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image E))
    (fun f _ _ => hw f)
  rw [he] at hle
  simpa only [w, mul_sum] using hle

theorem filtered_inner_le_closedPrimeKj {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 6)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    (∑ t ∈ (legalPrimeTriples N δ p j d).filter
      (fun t => (LowerTripleGrouped.actualBands N δ p j d).2.2.2.2.1 ≤ (t.2.2 : ℝ)),
      buchstab (log ((N : ℝ)/tupleProduct d t) / log t.2.1) *
        ((N : ℝ)/tupleProduct d t) / log t.2.1) ≤
    ((N : ℝ)/(d*log ((N : ℝ)^(1/2-δ)/d))) *
      LowerTripleContinuous.closedPrimeKj ((N : ℝ)^(1/2-δ)/d)
        (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) j (omega3XPhi N d δ) := by
  have hd0 : 0 < d := boxConvolutionSupport_pos
    (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
  have hbds := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
  have hR := hbds.2.1
  have hphi : 2 ≤ omega3XPhi N d δ := by
    have hpos : 0 ≤ 2*δ/(1/2-δ) := div_nonneg (by positivity) (by linarith)
    linarith [hbds.2.2.1]
  let S := (legalPrimeTriples N δ p j d).filter
    (fun t => (LowerTripleGrouped.actualBands N δ p j d).2.2.2.2.1 ≤ (t.2.2 : ℝ))
  have hactual (t : S) : t.val ∈ actualPrimeTriples N δ p j d :=
    (mem_filter.mp (mem_filter.mp t.property).1).1
  have hmem : ∀ t ∈ S, ∀ r ∈ tupleList t,
      r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d) :=
    fun t ht => actual_tuple_cube (by omega) hδ hδhi hb p hp hs hd (hactual ⟨t,ht⟩)
  have hprod (t : S) : 0 < (tupleList t.val).prod := by
    have hh := tupleProduct_pos hd0 (hactual t)
    rw [tupleProduct_literal] at hh
    by_contra hn
    have he := Nat.eq_zero_of_not_pos hn
    simp only [he, mul_zero, lt_self_iff_false] at hh
  have hprime (t : S) : 1 < t.val.2.1 :=
    (mem_primeWindow.mp (mem_primeTriples.mp (hactual t)).2.1).1.one_lt
  have hscale : 0 ≤ (N : ℝ)/(d*log ((N : ℝ)^(1/2-δ)/d)) :=
    div_nonneg (Nat.cast_nonneg N) (mul_nonneg (Nat.cast_nonneg d) (log_pos hR).le)
  unfold LowerTripleContinuous.closedPrimeKj
  rw [closedPrimeK_sum]
  apply tuple_sum_le_closed_mask hR hscale S (tupleCubeEmbedding S hmem) 1
  · intro t
    exact tuple_embedding_closed_domain hR S hmem t j (hactual t) (mem_filter.mp t.property).2
  · intro t
    exact tupleCubeEmbedding_kernel (by omega) hd0 hR hphi S hmem t (hprod t) (hprime t)

theorem filtered_finiteBuchstabMain_le_closedPrimeKj {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 6) :
    (∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) * (∑ t ∈ (legalPrimeTriples N δ p j d).filter
      (fun t => (LowerTripleGrouped.actualBands N δ p j d).2.2.2.2.1 ≤ (t.2.2 : ℝ)),
      buchstab (log ((N : ℝ)/tupleProduct d t) / log t.2.1) *
        ((N : ℝ)/tupleProduct d t) / log t.2.1)) ≤
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) * ((N : ℝ)/(d*log ((N : ℝ)^(1/2-δ)/d))) *
      LowerTripleContinuous.closedPrimeKj ((N : ℝ)^(1/2-δ)/d)
        (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) j (omega3XPhi N d δ) := by
  apply sum_le_sum
  intro d hd
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (filtered_inner_le_closedPrimeKj hN hδ hδhi hb p hp hs j hd)
    (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d))

end Wu2008DoubleSieve.LowerTripleGroupedFinite

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleIntegralDensity

namespace Wu2008DoubleSieve.LowerTripleSourceK

open Finset Real LowerTripleGroupedFinite LowerTripleGroupedBoundary

open scoped Classical

theorem unshifted_le_closedKMass {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 6) :
    unshiftedFiniteBuchstabMain N δ Δ V p j ≤ closedKMass N δ Δ V p j := by
  simpa only [unshiftedFiniteBuchstabMain, mainWeight, closedKMass, sourceClosedK] using
    filtered_finiteBuchstabMain_le_closedPrimeKj hN hδ hδhi hb p hp hs j

theorem unshifted_six_le_closedKMass {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    (∑ j : Fin 6, unshiftedFiniteBuchstabMain N δ Δ V p j) ≤
      ∑ j : Fin 6, closedKMass N δ Δ V p j :=
  sum_le_sum (fun j _ => unshifted_le_closedKMass hN hδ hδhi hb p hp hs j)

theorem source_six_integral_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 6, (LowerTripleGrouped.sourceFamily N δ Δ V p j).primeMass ≤
        integralKMass N δ Δ V p j * A + ε*Θ) ∧
      (∑ j : Fin 6, (LowerTripleGrouped.sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 6, integralKMass N δ Δ V p j) * A + ε*Θ := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨T0,hT0,h0⟩ := LowerTripleGrouped.source_six_buchstab_density k hδ hδhi hρ he
  obtain ⟨T1,_,h1⟩ := finiteMain_six_boundary_density_paid k hδ hδhi hρ he
  obtain ⟨T2,_,h2⟩ := closedKMass_six_density k hδ hδhi hρ he
  refine ⟨max T0 (max T1 T2), hT0.trans (le_max_left _ _), ?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hN0 := (le_max_left T0 (max T1 T2)).trans hN
  have hN1 := (le_max_left T1 T2).trans ((le_max_right T0 (max T1 T2)).trans hN)
  have hN2 := (le_max_right T1 T2).trans ((le_max_right T0 (max T1 T2)).trans hN)
  have hN4 := hT0.trans hN0
  have hc := h0 N hN0 hn i Δ V hb p hp hs
  have hbnd := h1 N hN1 i Δ V hb p hp hs
  have hquad := h2 N hN2 i Δ V hb p hp hs
  have hA : 0 ≤ (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*
      wuSingularSeries N/log N := by
    have hden : 0 < 1-2*δ := by linarith
    have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    have hC := wuSingularSeries_pos N (by omega)
    positivity
  constructor
  · intro j
    have hg := mul_le_mul_of_nonneg_right (unshifted_le_closedKMass hN4 hδ hδhi hb p hp hs j) hA
    linarith only [hc.1 j, hbnd.1 j, hg, hquad.1 j]
  · have hg := mul_le_mul_of_nonneg_right (unshifted_six_le_closedKMass hN4 hδ hδhi hb p hp hs) hA
    linarith only [hc.2, hbnd.2, hg, hquad.2]

end Wu2008DoubleSieve.LowerTripleSourceK

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleKThetaDensity

namespace Wu2008DoubleSieve.LowerTripleSourceK

open Finset Real

open scoped Classical

theorem source_six_kTheta_density (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 6, (LowerTripleGrouped.sourceFamily N δ Δ V p j).primeMass ≤
        (2/(1-2*δ))*sourceKTheta N δ Δ V p j +
          ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 6, (LowerTripleGrouped.sourceFamily N δ Δ V p j).primeMass) ≤
        (2/(1-2*δ))*(∑ j : Fin 6, sourceKTheta N δ Δ V p j) +
          ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have he : 0 < ε/2 := by positivity
  obtain ⟨ρ, hρ, T0, hT0, h0⟩ := integralKMass_theta_density_slack k hδ hδhi he
  obtain ⟨T1, _, h1⟩ := source_six_integral_density k hδ hδhi hρ he
  refine ⟨max T0 T1, hT0.trans (le_max_left _ _), ?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hnorm := h0 N ((le_max_left _ _).trans hN) i Δ V hb p hp hs
  have hsource := h1 N ((le_max_right _ _).trans hN) hn i Δ V hb p hp hs
  dsimp only at hsource
  have hscalar : ∀ x : ℝ,
      x * ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*
        wuSingularSeries N/log N) =
      ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
        (wuSingularSeries N/log N) * x := by intro x; ring
  simp only [hscalar] at hsource
  constructor
  · intro j
    linarith only [hsource.1 j, hnorm.1 j]
  · linarith only [hsource.2, hnorm.2]

end Wu2008DoubleSieve.LowerTripleSourceK

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleKThetaMother

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighSourcePayload

open scoped Classical

theorem secondFunctional_lower_triple_kTheta_mother
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S +
            (2/(1-2*δ))*omega3XIntegralEnvelope p.kappa3 p.kappa1 + ε) *
              boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) +
          (∑ j ∈ Icc 5 8, secondFunctionalMotherGammaSum p N δ
            (convolutionWuWindows N Δ V) j) +
          (2/(1-2*δ))*((∑ j : Fin 6, LowerTripleSourceK.sourceKTheta N δ Δ V p j) +
            secondFunctionalCombinedTheta N δ Δ V p) := by
  obtain ⟨T0,hT0,hm⟩ := secondFunctional_lower_triple_grouped_mother p hp hs hs3 hS hS5
    k hk hδ hδhi (half_pos hε)
  have hδhalf : δ < 1/2 := by linarith
  obtain ⟨T1,_,hd⟩ := LowerTripleSourceK.source_six_kTheta_density
    k hδ hδhalf (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb
  have hm' := hm N ((le_max_left _ _).trans hN) he i Δ V hb
  have hd' := (hd N ((le_max_right _ _).trans hN) he i Δ V hb p hp hs.le).2
  nlinarith only [hm',hd']

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPairGainKThetaMother

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighSourcePayload

open scoped Classical

theorem secondFunctional_pair_gain_kTheta_mother
    (p : SecondFunctionalParameters) (hp : MotherPair.AnalyticParameters p)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S +
            (2/(1-2*δ))*omega3XIntegralEnvelope p.kappa3 p.kappa1 +
            MotherPair.fourIntegralUpper p δ + ε) *
              boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) +
          (2/(1-2*δ))*((∑ j : Fin 6, LowerTripleSourceK.sourceKTheta N δ Δ V p j) +
            secondFunctionalCombinedTheta N δ Δ V p) := by
  obtain ⟨T0,hT0,hm⟩ := secondFunctional_lower_triple_kTheta_mother
    p hp.mother hp.two_lt_s hp.s_le_three hp.three_le_S hp.S_le_five
    k hk hδ hδhi (half_pos hε)
  obtain ⟨T1,_,hg⟩ := MotherPair.original_four_gain_upper p hp k hk hδ hδhi (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb
  have hm' := hm N ((le_max_left _ _).trans hN) he i Δ V hb
  have hg' := hg N ((le_max_right _ _).trans hN) he i Δ V hb
  norm_num [Finset.sum_Icc_succ_top] at hm'
  linarith only [hm',hg']

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalCoupledKernel

namespace Wu2008DoubleSieve.SecondFunctionalCoupled

open Finset Real HighSourcePayload

open scoped Classical

noncomputable def kernel (p : SecondFunctionalParameters) (phi : ℝ) : ℝ :=
  (∑ j : Fin 6, LowerTripleContinuous.K (1/p.S) (1/p.kappa1) (1/p.kappa2)
    (1/p.kappa3) (1/p.s) j phi) +
  ((HighUnit.J20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi +
    HighUnit.J21 (1/p.kappa3) (1/p.s) phi) +
    (HighNonunitLegal.K20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi +
      HighNonunitLegal.K21 (1/p.kappa3) (1/p.s) phi) +
    ∑ j : Fin 4, FourPrimeNonunit.legalK (1/p.kappa1) (1/p.kappa2)
      (1/p.kappa3) (1/p.s) phi j)

theorem kernel_actual (N d : ℕ) (δ : ℝ) (p : SecondFunctionalParameters) :
    kernel p (omega3XPhi N d δ) =
      (∑ j : Fin 6, LowerTripleSourceK.sourceIntegralK N d δ p j) +
        secondFunctionalCombinedKernel N d δ p := by
  simp only [kernel, LowerTripleSourceK.sourceIntegralK, secondFunctionalCombinedKernel,
    paired, unitPair, HighNonunit.sourceLegalK, FourPrimeNonunit.sourceLegalK,
    Bool.false_eq_true, ↓reduceIte]

def existenceCap : ℝ := 6*10*4^3 + 2000 + 10*4^5 + 10*4^6 + 4*10*4^4

theorem kernel_bounds (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (phi : ℝ) : 0 ≤ kernel p phi ∧ kernel p phi ≤ existenceCap := by
  have hl (j : Fin 6) := LowerTripleContinuous.K_bounds
    (LowerTripleContinuous.mother_compact_parameters p hp hs) j phi
  have hf (j : Fin 4) := FourPrimeNonunit.legalK_bounds
    (FourPrimeNonunit.legalK_mother_compact p hp hs) phi j
  obtain ⟨ha, haa, hab, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have hj0 := add_nonneg (HighUnit.J20_nonneg ha haa hab hb phi)
    (HighUnit.J21_nonneg (ha.trans haa) hb phi)
  have hj1 := (add_le_add (HighUnit.J20_log_cap ha haa hab hb phi)
    (HighUnit.J21_log_cap (ha.trans haa) hab hb phi)).trans
      (HighUnitSource.unitLogCap_pair_compact ha haa hab hb).2
  have h20 := HighNonunitLegal.K20_bounds (a3 := 1/p.kappa3) ha hb phi
  have h21 := HighNonunitLegal.K21_bounds (ha.trans haa) hb phi
  have hl0 := sum_nonneg (fun j (_ : j ∈ (univ : Finset (Fin 6))) => (hl j).1)
  have hf0 := sum_nonneg (fun j (_ : j ∈ (univ : Finset (Fin 4))) => (hf j).1)
  have hl1 := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 6))) => (hl j).2)
  have hf1 := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 4))) => (hf j).2)
  norm_num only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl1 hf1
  unfold kernel existenceCap
  constructor <;> linarith only [hl0, hf0, hj0, hj1, h20.1, h20.2, h21.1, h21.2, hl1, hf1]

noncomputable def values (p : SecondFunctionalParameters) : Set ℝ := kernel p '' Set.Ici 2

noncomputable def jointSup (p : SecondFunctionalParameters) : ℝ := sSup (values p)

theorem values_nonempty (p : SecondFunctionalParameters) : (values p).Nonempty :=
  ⟨kernel p 2, 2, (by simp), rfl⟩

theorem values_bddAbove (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : BddAbove (values p) := by
  refine ⟨existenceCap, ?_⟩
  rintro _ ⟨phi, _, rfl⟩
  exact (kernel_bounds p hp hs phi).2

theorem kernel_le_jointSup (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) {phi : ℝ} (hphi : 2 ≤ phi) : kernel p phi ≤ jointSup p :=
  le_csSup (values_bddAbove p hp hs) ⟨phi, hphi, rfl⟩

theorem jointSup_bounds (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : 0 ≤ jointSup p ∧ jointSup p ≤ existenceCap := by
  refine ⟨(kernel_bounds p hp hs 2).1.trans (kernel_le_jointSup p hp hs le_rfl), ?_⟩
  apply csSup_le (values_nonempty p)
  rintro _ ⟨phi, _, rfl⟩
  exact (kernel_bounds p hp hs phi).2

theorem actual_phi_ge_two {i k N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    2 ≤ omega3XPhi N d δ := by
  have hg := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
  have hgap : 0 ≤ 2*δ/(1/2-δ) := div_nonneg (by positivity) (by linarith)
  linarith [hg.2.2.1]

theorem theta_exact (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) :
    theta N δ Δ V (fun d => kernel p (omega3XPhi N d δ)) =
      (∑ j : Fin 6, LowerTripleSourceK.sourceKTheta N δ Δ V p j) +
        secondFunctionalCombinedTheta N δ Δ V p := by
  simp_rw [kernel_actual]
  rw [← LowerTripleSourceK.sourceKTheta_sum]
  simp only [theta, secondFunctionalCombinedTheta, mul_add, sum_add_distrib]

theorem theta_scalarization {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    0 ≤ (∑ j : Fin 6, LowerTripleSourceK.sourceKTheta N δ Δ V p j) +
        secondFunctionalCombinedTheta N δ Δ V p ∧
    (∑ j : Fin 6, LowerTripleSourceK.sourceKTheta N δ Δ V p j) +
        secondFunctionalCombinedTheta N δ Δ V p ≤
      jointSup p * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  rw [← theta_exact]
  apply theta_bounds hN hδ hδhi hb
  intro d hd
  exact ⟨(kernel_bounds p hp hs _).1,
    kernel_le_jointSup p hp hs (actual_phi_ge_two hN hδ hδhi hb hd)⟩

end Wu2008DoubleSieve.SecondFunctionalCoupled

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalJointTailGeometry

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set MeasureTheory

open scoped BigOperators

theorem cube_sum_le {n : ℕ} {t : Fin n → ℝ} (ht : t ∈ continuousCube n) :
    (∑ i, t i) ≤ (n : ℝ) / 2 := by
  calc
    _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) :=
      Finset.sum_le_sum (fun i _ => (ht i (mem_univ i)).2)
    _ = _ := by simp [div_eq_mul_inv]

theorem cube_argument_ge {n : ℕ} (j : Fin n) {m phi : ℝ}
    (hm : 0 ≤ m) (hphi : ((n : ℝ) + m) / 2 ≤ phi)
    {t : Fin n → ℝ} (ht : t ∈ continuousCube n) :
    m ≤ (phi - ∑ i, t i) / t j := by
  have hj := ht j (mem_univ j)
  have hs := cube_sum_le ht
  have hmul := mul_le_mul_of_nonneg_left hj.2 hm
  apply (le_div_iff₀ (by linarith [hj.1] : 0 < t j)).2
  linarith

theorem cube_legal {n : ℕ} (j : Fin n) {phi : ℝ}
    (hphi : ((n : ℝ) + 1) / 2 ≤ phi) :
    continuousCube n ⊆ HighNonunitLegal.legal j phi := by
  intro t ht
  have hs := cube_sum_le ht
  have hj := (ht j (mem_univ j)).2
  change (∑ i, t i) + t j ≤ phi
  linarith

theorem argument_ge_six {n : ℕ} (hn : n ≤ 6) (j : Fin n) {m phi : ℝ}
    (hm : 0 ≤ m) (hphi : (6 + m) / 2 ≤ phi)
    {t : Fin n → ℝ} (ht : t ∈ continuousCube n) :
    m ≤ (phi - ∑ i, t i) / t j := by
  apply cube_argument_ge j hm _ ht
  have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  linarith

theorem sum_four (t : Fin 4 → ℝ) : (∑ i, t i) = t 0 + t 1 + t 2 + t 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change t 0 + (t 1 + (t 2 + t 3)) = _
  ring

theorem sum_five (t : Fin 5 → ℝ) : (∑ i, t i) = t 0 + t 1 + t 2 + t 3 + t 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change t 0 + (t 1 + (t 2 + (t 3 + t 4))) = _
  ring

theorem unit21_support {a3 b phi : ℝ} {t : Fin 5 → ℝ}
    (ht : HighUnit.D21 a3 b (HighUnit.append phi t)) :
    6 * a3 ≤ phi ∧ phi ≤ 6 * b := by
  rcases (HighUnit.D21_append a3 b phi t).mp ht with
    ⟨h0, h1, h2, h3, h4, h5, h6⟩
  simp only [sum_five] at h5 h6
  constructor <;> linarith

theorem J20_zero_of_ge {a2 a3 b phi : ℝ} (ha : 1 / 10 ≤ a2) (hb : b ≤ 1 / 2)
    (hphi : a3 + 4 * b ≤ phi) : HighUnit.J20 a2 a3 b phi = 0 := by
  unfold HighUnit.J20
  calc
    _ = ∫ _t : Fin 4 → ℝ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [HighUnit.cap_ae (0 : Fin 4) phi b] with t ht
      unfold HighUnit.section20
      split_ifs with hd
      · have hc := HighUnit.D20_cube ha hb hd
        have hn := ht hc
        rcases (HighUnit.D20_append a2 a3 b phi t).mp hd with
          ⟨h0, h1, h2, h3, h4, h5, h6⟩
        exfalso
        apply hn
        simp only [sum_four] at h5 h6 ⊢
        linarith
      · rfl
    _ = 0 := integral_zero _ _

theorem J21_zero_of_ge {a3 b phi : ℝ} (ha : 1 / 10 ≤ a3) (hb : b ≤ 1 / 2)
    (hphi : 6 * b ≤ phi) : HighUnit.J21 a3 b phi = 0 := by
  unfold HighUnit.J21
  calc
    _ = ∫ _t : Fin 5 → ℝ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [HighUnit.cap_ae (0 : Fin 5) phi b] with t ht
      unfold HighUnit.section21
      split_ifs with hd
      · have hc := HighUnit.D21_cube ha hb hd
        have hn := ht hc
        rcases (HighUnit.D21_append a3 b phi t).mp hd with
          ⟨h0, h1, h2, h3, h4, h5, h6⟩
        exfalso
        apply hn
        simp only [sum_five] at h5 h6 ⊢
        linarith
      · rfl
    _ = 0 := integral_zero _ _

theorem D20_eq_of_tail {a2 a3 b phi : ℝ} (hphi : a3 + 5 * b ≤ phi) :
    HighNonunitLegal.D20 a2 a3 b phi =
      {t : Fin 5 → ℝ | a2 ≤ t 0 ∧ t 0 ≤ a3 ∧ a3 ≤ t 1 ∧
        Monotone t ∧ t 4 ≤ b} := by
  ext t
  constructor
  · exact fun ht => ht.1
  · intro ht
    refine ⟨ht, ?_⟩
    have h1 : t 1 ≤ t 4 := ht.2.2.2.1 (Fin.le_last (1 : Fin 5))
    have h2 : t 2 ≤ t 4 := ht.2.2.2.1 (Fin.le_last (2 : Fin 5))
    have h3 : t 3 ≤ t 4 := ht.2.2.2.1 (Fin.le_last (3 : Fin 5))
    change (∑ i, t i) + t 3 ≤ phi
    rw [sum_five]
    linarith [ht.2.1, ht.2.2.2.2]

theorem D21_eq_of_tail {a3 b phi : ℝ} (hphi : 7 * b ≤ phi) :
    HighNonunitLegal.D21 a3 b phi =
      {t : Fin 6 → ℝ | a3 ≤ t 0 ∧ Monotone t ∧ t 5 ≤ b} := by
  ext t
  constructor
  · exact fun ht => ht.1
  · intro ht
    refine ⟨ht, ?_⟩
    have hs : (∑ i, t i) ≤ 6 * b := by
      calc
        _ ≤ ∑ _i : Fin 6, b := Finset.sum_le_sum (fun i _ =>
          (ht.2.1 (Fin.le_last i)).trans ht.2.2)
        _ = _ := by simp
    have hj := (ht.2.1 (Fin.le_last (4 : Fin 6))).trans ht.2.2
    change (∑ i, t i) + t 4 ≤ phi
    linarith

theorem mother_unit_pair_zero (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) {phi : ℝ} (hphi : 3 ≤ phi) :
    HighUnit.J20 (1 / p.kappa2) (1 / p.kappa3) (1 / p.s) phi = 0 ∧
      HighUnit.J21 (1 / p.kappa3) (1 / p.s) phi = 0 := by
  obtain ⟨ha, haa, hab, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  constructor
  · apply J20_zero_of_ge ha hb
    linarith
  · apply J21_zero_of_ge (ha.trans haa) hb
    linarith

theorem mother_kernel_tail (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) {phi : ℝ} (hphi : 3 ≤ phi) :
    SecondFunctionalCoupled.kernel p phi =
      (∑ j : Fin 6, LowerTripleContinuous.K (1 / p.S) (1 / p.kappa1)
        (1 / p.kappa2) (1 / p.kappa3) (1 / p.s) j phi) +
      ((HighNonunitLegal.K20 (1 / p.kappa2) (1 / p.kappa3) (1 / p.s) phi +
        HighNonunitLegal.K21 (1 / p.kappa3) (1 / p.s) phi) +
        ∑ j : Fin 4, FourPrimeNonunit.legalK (1 / p.kappa1) (1 / p.kappa2)
          (1 / p.kappa3) (1 / p.s) phi j) := by
  obtain ⟨h20, h21⟩ := mother_unit_pair_zero p hp hs hphi
  simp only [SecondFunctionalCoupled.kernel, h20, h21, add_zero, zero_add]

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalCoupledMother

namespace Wu2008DoubleSieve.SecondFunctionalCoupled

open Finset Real FourthRowPhiOmega2

open scoped Classical

noncomputable def coefficient (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
    4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
    J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S +
    (2/(1-2*δ))*omega3XIntegralEnvelope p.kappa3 p.kappa1 +
    MotherPair.fourIntegralUpper p δ + (2/(1-2*δ))*jointSup p

theorem mother (p : SecondFunctionalParameters) (hp : MotherPair.AnalyticParameters p)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (coefficient p δ + ε) *
            boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT, hm⟩ := secondFunctional_pair_gain_kTheta_mother p hp k hk hδ hδhi hε
  refine ⟨T, hT, ?_⟩
  intro N hN he i Δ V hb
  have hbase := hm N hN he i Δ V hb
  have hscalar := (theta_scalarization (hT.trans hN) hδ (by linarith) hb
    p hp.mother hp.two_lt_s.le).2
  have hD : 0 ≤ 2/(1-2*δ) := div_nonneg (by norm_num) (by linarith)
  have hpay := mul_le_mul_of_nonneg_left hscalar hD
  unfold coefficient
  nlinarith only [hbase, hpay]

noncomputable def feedback (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  wuUpperCoefficient p.s - coefficient p δ / 5

theorem feedback_sub_mem (p : SecondFunctionalParameters) (hp : MotherPair.AnalyticParameters p)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    feedback p δ - ε ∈ wuEventualImprovements true k δ p.s := by
  obtain ⟨T, _, hm⟩ := mother p hp k hk hδ hδhi (show 0 < 5*ε by positivity)
  refine ⟨T, ?_⟩
  intro N hN _ he i Δ V hb
  have h := hm N hN he i Δ V hb
  change wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
    (wuUpperCoefficient p.s - (feedback p δ - ε)) *
      boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
  unfold feedback
  linarith only [h]

theorem feedback_le_fixed_depth (p : SecondFunctionalParameters)
    (hp : MotherPair.AnalyticParameters p) (k : ℕ) (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    feedback p δ ≤ wuImprovementAtInfinity true k δ p.s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := le_csSup (wuEventualImprovements_bddAbove true k hδ (by linarith)
    hp.mother.one_le_s (hp.s_le_three.trans (by norm_num)))
    (feedback_sub_mem p hp k hk hδ hδhi hε)
  change feedback p δ - ε ≤ wuImprovementAtInfinity true k δ p.s at h
  linarith only [h]

theorem feedback_le_limit (p : SecondFunctionalParameters)
    (hp : MotherPair.AnalyticParameters p) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    feedback p δ ≤ wuImprovementLimit true δ p.s := by
  exact le_ciInf (fun k => feedback_le_fixed_depth p hp (k+1) (by omega) hδ hδhi)

theorem actual_limit (p : SecondFunctionalParameters)
    (hp : MotherPair.AnalyticParameters p) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    wuUpperCoefficient p.s -
      (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
        4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
        J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S +
        (2/(1-2*δ))*omega3XIntegralEnvelope p.kappa3 p.kappa1 +
        MotherPair.fourIntegralUpper p δ + (2/(1-2*δ))*jointSup p)/5 ≤
      wuImprovementLimit true δ p.s :=
  feedback_le_limit p hp hδ hδhi

end Wu2008DoubleSieve.SecondFunctionalCoupled

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalCoupledRows

namespace Wu2008DoubleSieve.SecondFunctionalCoupled

open SecondFunctionalParameters FourthRowPhiOmega2

theorem row1_analytic : MotherPair.AnalyticParameters row1 := by
  refine ⟨row1_motherAdmissible, ?_, ?_, ?_, ?_⟩ <;> norm_num [row1]

theorem row2_analytic : MotherPair.AnalyticParameters row2 := by
  refine ⟨row2_motherAdmissible, ?_, ?_, ?_, ?_⟩ <;> norm_num [row2]

theorem row3_analytic : MotherPair.AnalyticParameters row3 := by
  refine ⟨row3_motherAdmissible, ?_, ?_, ?_, ?_⟩ <;> norm_num [row3]

theorem row4_analytic : MotherPair.AnalyticParameters row4 := by
  refine ⟨row4_motherAdmissible, ?_, ?_, ?_, ?_⟩ <;> norm_num [row4]

end Wu2008DoubleSieve.SecondFunctionalCoupled

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalCoupledFeedback

namespace Wu2008DoubleSieve.SecondFunctionalCoupledFeedback

open Real MeasureTheory MotherPair FourthRowPhiOmega2

open scoped Classical Interval

noncomputable def density (p : SecondFunctionalParameters) (v : ℝ) : ℝ :=
  feedbackLogKernel p .gammaFive v + feedbackLogKernel p .gammaSix v +
  feedbackLogKernel p .gammaSeven v + feedbackLogKernel p .gammaEight v

noncomputable def classical (p : SecondFunctionalParameters) : ℝ :=
  classicalIntegral p .gammaFive + classicalIntegral p .gammaSix +
  classicalIntegral p .gammaSeven + classicalIntegral p .gammaEight

theorem density_nonnegative (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    (v : ℝ) : 0 ≤ density p v := by
  unfold density
  exact add_nonneg (add_nonneg (add_nonneg (feedback_log_nonnegative hp _ v)
    (feedback_log_nonnegative hp _ v)) (feedback_log_nonnegative hp _ v))
    (feedback_log_nonnegative hp _ v)

theorem four_gain_identity (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    fourIntegralUpper p δ = classical p -
      ∫ v in (1:ℝ)..3, wuImprovementLimit true δ v * density p v := by
  have h5 := feedback_log_actual_integrable hp Term.gammaFive hδ hδhi
  have h6 := feedback_log_actual_integrable hp Term.gammaSix hδ hδhi
  have h7 := feedback_log_actual_integrable hp Term.gammaSeven hδ hδhi
  have h8 := feedback_log_actual_integrable hp Term.gammaEight hδ hδhi
  unfold fourIntegralUpper classical density
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add ((h5.add h6).add h7) h8,
    intervalIntegral.integral_add (h5.add h6) h7,
    intervalIntegral.integral_add h5 h6]
  rw [gainIntegral_feedbackLog hp .gammaFive hδ hδhi,
    gainIntegral_feedbackLog hp .gammaSix hδ hδhi,
    gainIntegral_feedbackLog hp .gammaSeven hδ hδhi,
    gainIntegral_feedbackLog hp .gammaEight hδ hδhi]
  ring

noncomputable def cost (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 + classical p +
    (2/(1-2*δ)) *
      (omega3XIntegralEnvelope p.kappa3 p.kappa1 + SecondFunctionalCoupled.jointSup p)

noncomputable def gain (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  4 * wuImprovementLimit true δ p.S + wuImprovementLimit true δ p.kappa1 +
    J δ p.s p.S + J δ p.kappa2 p.S + J δ p.kappa3 p.S +
    ∫ v in (1:ℝ)..3, wuImprovementLimit true δ v * density p v

theorem coefficient_identity (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    SecondFunctionalCoupled.coefficient p δ = cost p δ - gain p δ := by
  unfold SecondFunctionalCoupled.coefficient cost gain
  rw [four_gain_identity p hp hδ hδhi]
  ring

theorem actual_limit (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    wuUpperCoefficient p.s + (gain p δ - cost p δ)/5 ≤
      wuImprovementLimit true δ p.s := by
  have h := SecondFunctionalCoupled.feedback_le_limit p hp hδ hδhi
  unfold SecondFunctionalCoupled.feedback at h
  rw [coefficient_identity p hp hδ (by linarith)] at h
  linarith only [h]

end Wu2008DoubleSieve.SecondFunctionalCoupledFeedback

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalKernelContinuityFamilies

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set MeasureTheory

open scoped BigOperators

theorem integral_inter_legal {n : ℕ} (j : Fin n) (phi : ℝ) (D : Set (Fin n → ℝ)) :
    (∫ t in D ∩ HighNonunitLegal.legal j phi,
      HighNonunitLegal.G j phi t * continuousDensity t) =
    ∫ t in D, HighNonunitLegal.G j phi t * continuousDensity t := by
  rw [← setIntegral_indicator (HighNonunitLegal.legal_measurable j phi)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases ht : t ∈ HighNonunitLegal.legal j phi
  · exact indicator_of_mem ht _
  · simp only [indicator_of_notMem ht, HighNonunitLegal.G_of_illegal ht, zero_mul]

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalKernelCompact

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set SecondFunctionalCoupled

noncomputable def compactValues (p : SecondFunctionalParameters) (P : ℝ) : Set ℝ :=
  kernel p '' Icc 2 P

noncomputable def compactSup (p : SecondFunctionalParameters) (P : ℝ) : ℝ :=
  sSup (compactValues p P)

theorem compactValues_nonempty (p : SecondFunctionalParameters) {P : ℝ} (hP : 2 ≤ P) :
    (compactValues p P).Nonempty := ⟨kernel p 2, 2, ⟨le_rfl, hP⟩, rfl⟩

theorem compactValues_subset_values (p : SecondFunctionalParameters) (P : ℝ) :
    compactValues p P ⊆ values p := by
  rintro _ ⟨phi, hphi, rfl⟩
  exact ⟨phi, hphi.1, rfl⟩

theorem compactValues_bddAbove (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (P : ℝ) : BddAbove (compactValues p P) :=
  (values_bddAbove p hp hs).mono (compactValues_subset_values p P)

theorem kernel_le_compactSup (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) {P phi : ℝ} (hphi : phi ∈ Icc 2 P) :
    kernel p phi ≤ compactSup p P :=
  le_csSup (compactValues_bddAbove p hp hs P) ⟨phi, hphi, rfl⟩

theorem compactSup_le_jointSup (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) {P : ℝ} (hP : 2 ≤ P) : compactSup p P ≤ jointSup p := by
  apply csSup_le (compactValues_nonempty p hP)
  rintro _ ⟨phi, hphi, rfl⟩
  exact kernel_le_jointSup p hp hs hphi.1

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: FeedbackAlgebra

namespace ActualNineFeedback

open Real Set MeasureTheory Wu2008DoubleSieve NodeExtension

open scoped Interval BigOperators

noncomputable def deltaLoss (δ : ℝ) : ℝ := 2 * δ / (1 - 2 * δ)

noncomputable def coupledCostMass (p : SecondFunctionalParameters) : ℝ :=
  omega3XIntegralEnvelope p.kappa3 p.kappa1 + SecondFunctionalCoupled.jointSup p

noncomputable def coupledLoss (p : SecondFunctionalParameters) : ℝ :=
  2 * coupledCostMass p / 5

theorem deltaLoss_nonneg {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) :
    0 ≤ deltaLoss δ := by
  unfold deltaLoss
  exact div_nonneg (by positivity) (by linarith)

theorem exact_cost_loss (p : SecondFunctionalParameters) {δ : ℝ}
    (hh : δ ≤ 1 / 10) :
    SecondFunctionalCoupledFeedback.cost p δ / 5 =
      (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 +
        SecondFunctionalCoupledFeedback.classical p + 2 * coupledCostMass p) / 5 +
      deltaLoss δ * coupledLoss p := by
  have hn : 1 - 2 * δ ≠ 0 := by linarith
  unfold SecondFunctionalCoupledFeedback.cost deltaLoss coupledLoss coupledCostMass
  field_simp
  ring

end ActualNineFeedback

end
