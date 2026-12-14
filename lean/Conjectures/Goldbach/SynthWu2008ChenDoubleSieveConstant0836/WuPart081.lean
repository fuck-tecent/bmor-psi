import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart078
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart079

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitTupleGeometry

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real HighNonunitLegal LiLiuPrereqBuchstab

open scoped Classical

theorem tupleList_pairwise {N : ℕ} {a b c e f : ℝ} {cs : List ℕ} {t : PrimeTuple}
    (ht : t ∈ primeTuples N a b c e f cs) : (tupleList t).Pairwise (· < ·) := by
  obtain ⟨_, _, _, hpre, hq⟩ := mem_primeTuples.mp ht
  have hh := List.pairwise_append.mp hpre.1
  rw [tupleList, show t.1 ++ [t.2.1, t.2.2] = (t.1 ++ [t.2.1]) ++ [t.2.2] by simp]
  apply List.pairwise_append.mpr
  refine ⟨hpre.1, by simp, ?_⟩
  intro r hr q hq'
  have he : q = t.2.2 := by simpa using hq'
  subst q
  rcases List.mem_append.mp hr with hr | hr
  · exact (hh.2.2 r hr _ (by simp)).trans hq.2.1
  · have he : r = t.2.1 := by simpa using hr
    simpa only [he] using hq.2.1

theorem tupleCubeEmbedding_monotone {m : ℕ} {R : ℝ} (hR : 1 < R)
    (S : Finset PrimeTuple) (hlen : ∀ t ∈ S, (tupleList t).length = m)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R)
    (t : S) (hord : (tupleList t.val).Pairwise (· < ·)) :
    Monotone (gridCoordinates R (tupleCubeEmbedding S hlen hmem t)) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · have hi : i.val < (tupleList t.val).length := by rw [hlen _ t.property]; exact i.isLt
    have hj : j.val < (tupleList t.val).length := by rw [hlen _ t.property]; exact j.isLt
    have ho := (List.pairwise_iff_getElem.mp hord) i.val j.val hi hj hij
    have hz : 0 < (tupleCoordinates m t.val i : ℝ) := by
      have hp := ((mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mp
        ((tupleCubeEmbedding S hlen hmem t i).property)).1
      exact_mod_cast hp.pos
    simp only [tupleCubeEmbedding_coordinate]
    apply div_le_div_of_nonneg_right _ (log_pos hR).le
    apply log_le_log hz
    exact_mod_cast (show tupleCoordinates m t.val i ≤ tupleCoordinates m t.val j from by
      simpa only [tupleCoordinates, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj] using ho.le)
  · exact le_rfl

theorem log_coordinate_lower {R a : ℝ} {q : ℕ} (hR : 1 < R)
    (hq : R^a ≤ (q : ℝ)) : a ≤ log (q : ℝ)/log R := by
  apply (le_div_iff₀ (log_pos hR)).mpr
  have h := log_le_log (rpow_pos_of_pos (lt_trans zero_lt_one hR) _) hq
  simpa only [log_rpow (lt_trans zero_lt_one hR)] using h

theorem log_coordinate_upper {R a : ℝ} {q : ℕ} (hR : 1 < R)
    (hq0 : 0 < q) (hq : (q : ℝ) ≤ R^a) : log (q : ℝ)/log R ≤ a := by
  apply (div_le_iff₀ (log_pos hR)).mpr
  have h := log_le_log (by exact_mod_cast hq0 : (0 : ℝ) < q) hq
  simpa only [log_rpow (lt_trans zero_lt_one hR)] using h

theorem tuple_last {m : ℕ} {t : PrimeTuple} (hlen : (tupleList t).length = m+2) :
    tupleCoordinates (m+2) t (Fin.last (m+1)) = t.2.2 := by
  have hpre : t.1.length = m := by
    simp only [tupleList, List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  simp [tupleCoordinates, tupleList, hpre]

theorem actual_tuple_colours20 {N d : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    {t : PrimeTuple} (ht : t ∈ actualPrimeTuples N δ p false d) :
    wuLocalCutoff N δ d p.kappa2 ≤ (tupleCoordinates 5 t 0 : ℝ) ∧
    (tupleCoordinates 5 t 0 : ℝ) < wuLocalCutoff N δ d p.kappa3 ∧
    wuLocalCutoff N δ d p.kappa3 ≤ (tupleCoordinates 5 t 1 : ℝ) := by
  have h := mem_primeTuples.mp ht
  have hlen := ((secondFunctionalMother_tuple_mem _ _ _).mp h.1).1
  change t.1.length = 3 at hlen
  obtain ⟨r,s,u,he⟩ := List.length_eq_three.mp hlen
  have hc := h.2.2.2.1.2
  have hc' : secondFunctionalMotherColour (wuLocalCutoff N δ d p.kappa1)
      (wuLocalCutoff N δ d p.kappa2) (wuLocalCutoff N δ d p.kappa3) r = 2 ∧
    secondFunctionalMotherColour (wuLocalCutoff N δ d p.kappa1)
      (wuLocalCutoff N δ d p.kappa2) (wuLocalCutoff N δ d p.kappa3) s = 3 := by
    simp only [he, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      word, HighUnitSource.word20] at hc
    simp at hc
    exact ⟨hc.1, hc.2.1⟩
  simpa [tupleCoordinates, tupleList, he] using
    And.intro (HighUnitSource.colour_two hc'.1).1
      ⟨(HighUnitSource.colour_two hc'.1).2, HighUnitSource.colour_three hc'.2⟩

theorem actual_tuple_colours21 {N d : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    {t : PrimeTuple} (ht : t ∈ actualPrimeTuples N δ p true d) :
    wuLocalCutoff N δ d p.kappa3 ≤ (tupleCoordinates 6 t 0 : ℝ) := by
  have h := mem_primeTuples.mp ht
  have hlen := ((secondFunctionalMother_tuple_mem _ _ _).mp h.1).1
  change t.1.length = 4 at hlen
  obtain ⟨r,s,u,v,he⟩ := List.length_eq_four.mp hlen
  have hc := h.2.2.2.1.2
  have hc' : secondFunctionalMotherColour (wuLocalCutoff N δ d p.kappa1)
      (wuLocalCutoff N δ d p.kappa2) (wuLocalCutoff N δ d p.kappa3) r = 3 := by
    simp [he, word, HighUnitSource.word21] at hc
    exact hc.1
  simpa [tupleCoordinates, tupleList, he] using HighUnitSource.colour_three hc'

theorem tuple_embedding_D20 {N d : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    (hR : 1 < (N : ℝ)^(1/2-δ)/d)
    (S : Finset PrimeTuple) (hlen : ∀ t ∈ S, (tupleList t).length = 5)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d))
    (t : S) (ht : t.val ∈ actualPrimeTuples N δ p false d)
    (hl : gridCoordinates _ (tupleCubeEmbedding S hlen hmem t) ∈ legal 3 (omega3XPhi N d δ)) :
    gridCoordinates _ (tupleCubeEmbedding S hlen hmem t) ∈
      D20 (1/p.kappa2) (1/p.kappa3) (1/p.s) (omega3XPhi N d δ) := by
  have hc := actual_tuple_colours20 ht
  have hq := (mem_primeTuples.mp ht).2.2.2.2
  refine ⟨⟨?_, ?_, ?_, tupleCubeEmbedding_monotone hR S hlen hmem t (tupleList_pairwise ht), ?_⟩, hl⟩
  · exact log_coordinate_lower hR hc.1
  · apply log_coordinate_upper hR _ hc.2.1.le
    have hpos := lt_of_lt_of_le (rpow_pos_of_pos (lt_trans zero_lt_one hR) _) hc.1
    exact_mod_cast hpos
  · exact log_coordinate_lower hR hc.2.2
  · have he : tupleCoordinates 5 t.val 4 = t.val.2.2 := tuple_last (m := 3) (hlen _ t.property)
    rw [tupleCubeEmbedding_coordinate, he]
    exact log_coordinate_upper hR hq.1.pos hq.2.2.2

theorem tuple_embedding_D21 {N d : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    (hR : 1 < (N : ℝ)^(1/2-δ)/d)
    (S : Finset PrimeTuple) (hlen : ∀ t ∈ S, (tupleList t).length = 6)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d))
    (t : S) (ht : t.val ∈ actualPrimeTuples N δ p true d)
    (hl : gridCoordinates _ (tupleCubeEmbedding S hlen hmem t) ∈ legal 4 (omega3XPhi N d δ)) :
    gridCoordinates _ (tupleCubeEmbedding S hlen hmem t) ∈
      D21 (1/p.kappa3) (1/p.s) (omega3XPhi N d δ) := by
  have hc := actual_tuple_colours21 ht
  have hq := (mem_primeTuples.mp ht).2.2.2.2
  refine ⟨⟨log_coordinate_lower hR hc,
    tupleCubeEmbedding_monotone hR S hlen hmem t (tupleList_pairwise ht), ?_⟩, hl⟩
  have he : tupleCoordinates 6 t.val 5 = t.val.2.2 := tuple_last (m := 4) (hlen _ t.property)
  rw [tupleCubeEmbedding_coordinate, he]
  exact log_coordinate_upper hR hq.1.pos hq.2.2.2

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitFiniteToClosedK

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real HighNonunitLegal LiLiuPrereqBuchstab

open scoped Classical

theorem finiteTransport_sum_fintype_congr {A : Type*} (I J : Fintype A)
    (f g : A → ℝ) (h : ∀ a, f a = g a) :
    @Finset.sum A ℝ _ (@Finset.univ A I) f = @Finset.sum A ℝ _ (@Finset.univ A J) g := by
  have he : I = J := Subsingleton.elim _ _
  subst J
  exact sum_congr rfl (fun a _ => h a)

theorem finiteTransport_closed20 (R a2 a3 b phi : ℝ) :
    closedPrimeK20 R a2 a3 b phi =
      ∑ f : Fin 5 → primeSlabPrimes R, if gridCoordinates R f ∈ D20 a2 a3 b phi then
        primeSlabWeight R f * G 3 phi (gridCoordinates R f) else 0 := by
  unfold closedPrimeK20
  apply finiteTransport_sum_fintype_congr
  intro f
  split_ifs <;> rfl

theorem finiteTransport_closed21 (R a3 b phi : ℝ) :
    closedPrimeK21 R a3 b phi =
      ∑ f : Fin 6 → primeSlabPrimes R, if gridCoordinates R f ∈ D21 a3 b phi then
        primeSlabWeight R f * G 4 phi (gridCoordinates R f) else 0 := by
  unfold closedPrimeK21
  apply finiteTransport_sum_fintype_congr
  intro f
  split_ifs <;> rfl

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
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (high : Bool)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    (∑ t ∈ legalPrimeTuples N δ p high d,
      buchstab (log ((N : ℝ)/tupleProduct d t) / log t.2.1) *
        ((N : ℝ)/tupleProduct d t) / log t.2.1) ≤
      ((N : ℝ)/d/log ((N : ℝ)^(1/2-δ)/d)) * sourceClosedK N d δ p high := by
  have hd0 : 0 < d := boxConvolutionSupport_pos
    (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
  have hR := (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
  let S := legalPrimeTuples N δ p high d
  have hlen : ∀ t ∈ S, (tupleList t).length = if high then 6 else 5 :=
    fun t ht => high_tuple_length high (mem_filter.mp ht).1
  have hmem : ∀ t ∈ S, ∀ r ∈ tupleList t,
      r ∈ primeSlabPrimes ((N : ℝ)^(1/2-δ)/d) :=
    fun t ht => actual_tuple_cube (by omega) hδ hδhi hb p hp hs hd (mem_filter.mp ht).1
  have hprod (t : S) : 0 < (tupleList t.val).prod := by
    have hh := tupleProduct_pos hd0 (mem_filter.mp t.property).1
    by_contra hz
    have he := Nat.eq_zero_of_not_pos hz
    simp only [tupleProduct, he, mul_zero, lt_self_iff_false] at hh
  have hprime (t : S) : 1 < t.val.2.1 :=
    (mem_primeWindow.mp (mem_primeTuples.mp (mem_filter.mp t.property).1).2.1).1.one_lt
  have hgate (t : S) : tupleProduct d t.val * t.val.2.1 ≤ N := (mem_filter.mp t.property).2
  have hscale : 0 ≤ (N : ℝ)/d/log ((N : ℝ)^(1/2-δ)/d) :=
    div_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg d)) (log_pos hR).le
  cases high with
  | false =>
    have hk (t : S) := tupleCubeEmbedding_legal_kernel (m := 3) (by omega) hd0 hR
      S hlen hmem t (hprod t) (hprime t) (hgate t)
    change _ ≤ _ * closedPrimeK20 _ _ _ _ _
    rw [finiteTransport_closed20]
    apply tuple_sum_le_closed_mask hR hscale S (tupleCubeEmbedding S hlen hmem) 3
    · intro t
      exact tuple_embedding_D20 hR S hlen hmem t (mem_filter.mp t.property).1 (hk t).1
    · intro t
      exact (hk t).2.2
  | true =>
    have hk (t : S) := tupleCubeEmbedding_legal_kernel (m := 4) (by omega) hd0 hR
      S hlen hmem t (hprod t) (hprime t) (hgate t)
    change _ ≤ _ * closedPrimeK21 _ _ _ _
    rw [finiteTransport_closed21]
    apply tuple_sum_le_closed_mask hR hscale S (tupleCubeEmbedding S hlen hmem) 4
    · intro t
      exact tuple_embedding_D21 hR S hlen hmem t (mem_filter.mp t.property).1 (hk t).1
    · intro t
      exact (hk t).2.2

theorem finiteBuchstabMain_le_sourceClosedKMass {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (high : Bool) :
    finiteBuchstabMain N δ Δ V p high ≤ sourceClosedKMass N δ Δ V p high := by
  unfold finiteBuchstabMain sourceClosedKMass
  apply sum_le_sum
  intro d hd
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (finite_inner_le_sourceClosedK hN hδ hδhi hb p hp hs high hd)
    (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d))

theorem finiteBuchstabMain_pair_le_sourceClosedKMass {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    finiteBuchstabMain N δ Δ V p false + finiteBuchstabMain N δ Δ V p true ≤
      sourceClosedKMass N δ Δ V p false + sourceClosedKMass N δ Δ V p true := by
  exact add_le_add (finiteBuchstabMain_le_sourceClosedKMass hN hδ hδhi hb p hp hs false)
    (finiteBuchstabMain_le_sourceClosedKMass hN hδ hδhi hb p hp hs true)

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitKThetaJoinedSource

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

theorem actual_source_pair_kTheta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        actualSource N δ p (convolutionWuWindows N Δ V) false +
          actualSource N δ p (convolutionWuWindows N Δ V) true ≤
        (2/(1-2*δ))*sourceKTheta N δ Δ V p +
          ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨ρ,hr,T0,hT0,h0⟩ := sourceLegalKMass_theta_density_slack k hδ hδhi he
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hD : 0 < 1-2*δ := by linarith
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨T1,_,h1⟩ := actual_source_pair_finite_density k hδ hδhi hr he
  obtain ⟨T2,_,h2⟩ := sourceClosedKMass_pair_theta k hδ hδhi hA he
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hN0 := (le_max_left T0 (max T1 T2)).trans hN
  have hN1 := (le_max_left T1 T2).trans ((le_max_right T0 (max T1 T2)).trans hN)
  have hN2 := (le_max_right T1 T2).trans ((le_max_right T0 (max T1 T2)).trans hN)
  have hN4 := hT0.trans hN0
  have hC : 0 ≤ wuSingularSeries N/log N := div_nonneg
    (wuSingularSeries_pos N (by omega)).le
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have hnorm := h0 N hN0 i Δ V hb p hp hs
  have hsource := h1 N hN1 hn i Δ V hb p hp hs
  have herror := h2 N hN2 i Δ V hb p hp hs
  have hfinite := mul_le_mul_of_nonneg_right
    (finiteBuchstabMain_pair_le_sourceClosedKMass hN4 hδ hδhi hb p hp hs)
    (mul_nonneg hA hC)
  have hdiff := mul_le_mul_of_nonneg_left
    (le_abs_self ((sourceClosedKMass N δ Δ V p false + sourceClosedKMass N δ Δ V p true) -
      (sourceLegalKMass N δ Δ V p false + sourceLegalKMass N δ Δ V p true)))
    (mul_nonneg hA hC)
  change _ ≤ _ * (A * wuSingularSeries N / log N) + _ at hsource
  rw [mul_div_assoc] at hsource
  change A * (wuSingularSeries N/log N) * _ ≤ _ at hnorm
  nlinarith only [hsource, hfinite, hdiff, herror, hnorm]

end Wu2008DoubleSieve.HighNonunit

namespace Wu2008DoubleSieve

open Finset Real FourthRowPhiOmega2 HighUnitSource

open scoped Classical

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighKernelPayloads

namespace Wu2008DoubleSieve.HighSourcePayload

open Finset Real

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def mass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ((N:ℝ)/d/log ((N:ℝ)^(1/2-δ)/d)) * f d

noncomputable def theta (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ) (f : ℕ → ℝ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) * wuSingularSeries (d*N) /
        ((Nat.totient d : ℝ) * log ((N:ℝ)^(1/2-δ)/d))) * f d

noncomputable def unitPair (N d : ℕ) (δ : ℝ) (p : SecondFunctionalParameters) : ℝ :=
  HighUnit.J20 (1/p.kappa2) (1/p.kappa3) (1/p.s) (omega3XPhi N d δ) +
    HighUnit.J21 (1/p.kappa3) (1/p.s) (omega3XPhi N d δ)

noncomputable def paired (N d : ℕ) (δ : ℝ) (p : SecondFunctionalParameters) : ℝ :=
  unitPair N d δ p +
    (HighNonunit.sourceLegalK N d δ p false + HighNonunit.sourceLegalK N d δ p true)

noncomputable def unitTheta (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) : ℝ := theta N δ Δ V (fun d => unitPair N d δ p)

noncomputable def pairedTheta (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) : ℝ := theta N δ Δ V (fun d => paired N d δ p)

theorem pairedTheta_eq (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) :
    pairedTheta N δ Δ V p = unitTheta N δ Δ V p + HighNonunit.sourceKTheta N δ Δ V p := by
  simp only [pairedTheta, unitTheta, theta, paired, HighNonunit.sourceKTheta,
    mul_add, sum_add_distrib]

theorem unit_mass_eq_boxed (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) :
    mass N δ Δ V (fun d => unitPair N d δ p) =
      HighUnit.boxedIntegral20 N δ (convolutionWuWindows N Δ V)
        (fun _ => 1/p.kappa2) (fun _ => 1/p.kappa3) (fun _ => 1/p.s) +
      HighUnit.boxedIntegral21 N δ (convolutionWuWindows N Δ V)
        (fun _ => 1/p.kappa3) (fun _ => 1/p.s) := by
  unfold mass HighUnit.boxedIntegral20 HighUnit.boxedIntegral21
  rw [← mul_add, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro d _
  unfold unitPair
  ring

end Wu2008DoubleSieve.HighSourcePayload

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighPayloadNormalization

namespace Wu2008DoubleSieve.HighSourcePayload

open Finset Real

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open scoped Classical

theorem mass_nonneg {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ} {f : ℕ → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hf : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), 0 ≤ f d) :
    0 ≤ mass N δ Δ V f := by
  unfold mass
  apply sum_nonneg
  intro d hd
  have hl := log_pos (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hl.le)) (hf d hd)

theorem originalTheta_nonneg {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) :
    0 ≤ boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  unfold boxTheta
  exact mul_nonneg (mul_nonneg (by norm_num) hli)
    (sum_nonneg fun d hd => HighNonunit.sourceKTheta_weight_nonneg hN hδ hδhi hb hd)

theorem theta_bounds {i k N : ℕ} {δ Δ B : ℝ} {V : Fin i → ℝ} {f : ℕ → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hf : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      0 ≤ f d ∧ f d ≤ B) :
    0 ≤ theta N δ Δ V f ∧ theta N δ Δ V f ≤
      B * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  constructor
  · unfold theta
    apply mul_nonneg (mul_nonneg (by norm_num) hli)
    exact sum_nonneg fun d hd => mul_nonneg
      (HighNonunit.sourceKTheta_weight_nonneg hN hδ hδhi hb hd) (hf d hd).1
  · unfold theta boxTheta
    rw [mul_left_comm B (4 * logarithmicIntegral N)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hli)
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hf d hd).2
      (HighNonunit.sourceKTheta_weight_nonneg hN hδ hδhi hb hd)

theorem mass_theta_term_comparison {i k N d : ℕ} {δ Δ : ℝ}
    {V : Fin i → ℝ} {f : ℕ → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) (hf : 0 ≤ f d) :
    wuSingularSeries N *
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) /
        ((d:ℝ)*log ((N:ℝ)^(1/2-δ)/d)) * f d) ≤
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        wuSingularSeries (d*N) /
        ((Nat.totient d : ℝ)*log ((N:ℝ)^(1/2-δ)/d))) * f d := by
  have hC0 := (wuSingularSeries_pos N (by omega)).le
  have hd0 := (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1
  have hd0' : (0:ℝ) < d := by exact_mod_cast hd0
  have ht0 : (0:ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
  have ht : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hl : 0 < log ((N:ℝ)^(1/2-δ)/d) :=
    log_pos (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
  have hC := wuSingularSeries_le_mul (N := N) (by omega) hd0
  have hCd0 := hC0.trans hC
  calc
    _ = ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ)*wuSingularSeries N /
        ((d:ℝ)*log ((N:ℝ)^(1/2-δ)/d))) * f d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) hf

theorem mass_theta_comparison {i k N : ℕ} {δ Δ τ : ℝ}
    {V : Fin i → ℝ} {f : ℕ → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hf : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), 0 ≤ f d)
    (hτ : 0 ≤ τ) (hli : (N:ℝ)/log N ≤ (1+τ)*logarithmicIntegral N) :
    wuSingularSeries N / log N * mass N δ Δ V f ≤ (1+τ)/4 * theta N δ Δ V f := by
  let W := convolutionWuWindows N Δ V
  let Q := (N:ℝ)^(1/2-δ)
  have hC0 := (wuSingularSeries_pos N (by omega)).le
  have hli0 : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  have hmass0 : 0 ≤ ∑ d ∈ boxConvolutionSupport W,
      (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * f d := by
    apply sum_nonneg
    intro d hd
    have hR := (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hR).le)) (hf d hd)
  have hsum : wuSingularSeries N *
      (∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * f d) ≤
      ∑ d ∈ boxConvolutionSupport W,
        ((convolutionCoeff W d : ℝ) * wuSingularSeries (d*N) /
          ((Nat.totient d : ℝ)*log (Q/d))) * f d := by
    rw [mul_sum]
    exact sum_le_sum fun d hd => mass_theta_term_comparison hN hδ hδhi hb hd (hf d hd)
  have heq : mass N δ Δ V f = (N:ℝ) * ∑ d ∈ boxConvolutionSupport W,
      (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * f d := by
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    dsimp only [Q, W]
    ring
  calc
    _ = ((N:ℝ)/log N) * (wuSingularSeries N *
        ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * f d) := by rw [heq]; ring
    _ ≤ ((1+τ)*logarithmicIntegral N) * (wuSingularSeries N *
        ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) / ((d:ℝ)*log (Q/d)) * f d) :=
      mul_le_mul_of_nonneg_right hli (mul_nonneg hC0 hmass0)
    _ ≤ ((1+τ)*logarithmicIntegral N) *
        (∑ d ∈ boxConvolutionSupport W,
          ((convolutionCoeff W d : ℝ)*wuSingularSeries (d*N) /
            ((Nat.totient d : ℝ)*log (Q/d))) * f d) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (by linarith) hli0)
    _ = _ := by unfold theta; dsimp only [W, Q]; ring

theorem theta_cap_payment {i k N : ℕ} {δ Δ B epsilon : ℝ}
    {V : Fin i → ℝ} {f : ℕ → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hB : 0 ≤ B) (he : 0 ≤ epsilon)
    (hb : wuSourceBox k δ N i Δ V)
    (hf : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      0 ≤ f d ∧ f d ≤ B) :
    epsilon/(B+1) * theta N δ Δ V f ≤
      epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hBp : 0 < B+1 := by positivity
  have hbox := originalTheta_nonneg hN hδ hδhi hb
  have hc := (theta_bounds hN hδ hδhi hb hf).2
  have hcplus : theta N δ Δ V f ≤
      (B+1) * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) :=
    hc.trans (mul_le_mul_of_nonneg_right (by linarith) hbox)
  calc
    _ ≤ epsilon/(B+1) * ((B+1) *
        boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) :=
      mul_le_mul_of_nonneg_left hcplus (div_nonneg he hBp.le)
    _ = _ := by field_simp

theorem mass_theta_near_one (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ f : ℕ → ℝ,
        (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), 0 ≤ f d) →
      wuSingularSeries N/log N * mass N δ Δ V f ≤ (1+τ)/4 * theta N δ Δ V f := by
  obtain ⟨T, hT4, hT⟩ := HighUnitSource.trueLi_near_one hτ
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb f hf
  exact mass_theta_comparison (hT4.trans hN) hδ hδhi hb hf hτ.le (hT N hN)

theorem mass_theta_density_slack (k : ℕ) {δ B epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hB : 0 ≤ B) (he : 0 < epsilon) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ f : ℕ → ℝ,
        (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
          0 ≤ f d ∧ f d ≤ B) →
      ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
        (wuSingularSeries N/log N) * mass N δ Δ V f ≤
      (2/(1-2*δ))*theta N δ Δ V f +
        epsilon*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hD : 0 < 1-2*δ := by linarith
  have hcap := HighNonunit.sourceKCap_pos
  have hBp : 0 < B+1 := by positivity
  obtain ⟨ρ, hr, hcoef⟩ := HighNonunit.sourceK_positive_slack hD
    (show 0 < epsilon*HighNonunit.sourceKCap/(B+1) by positivity)
    (exp_pos (-eulerMascheroniConstant)).le
  have hcancel : (epsilon*HighNonunit.sourceKCap/(B+1))/HighNonunit.sourceKCap =
      epsilon/(B+1) := by field_simp
  rw [hcancel] at hcoef
  obtain ⟨T, hT4, hT⟩ := mass_theta_near_one k hδ hδhi hr
  refine ⟨ρ, hr, T, hT4, ?_⟩
  intro N hN i Δ V hb f hf
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hc := theta_bounds (hT4.trans hN) hδ hδhi hb hf
  have hm := hT N hN i Δ V hb f (fun d hd => (hf d hd).1)
  have hpay := theta_cap_payment (hT4.trans hN) hδ hδhi hB he.le hb hf
  calc
    _ = A * (wuSingularSeries N/log N * mass N δ Δ V f) := by ring
    _ ≤ A * ((1+ρ)/4 * theta N δ Δ V f) := mul_le_mul_of_nonneg_left hm hA
    _ = (A*((1+ρ)/4))*theta N δ Δ V f := by ring
    _ ≤ (2/(1-2*δ)+epsilon/(B+1))*theta N δ Δ V f :=
      mul_le_mul_of_nonneg_right hcoef hc.1
    _ ≤ _ := by rw [add_mul]; exact add_le_add_right hpay _

end Wu2008DoubleSieve.HighSourcePayload

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitJDensity

namespace Wu2008DoubleSieve.HighSourcePayload

open HighUnit HighUnitSource Real

theorem unitPair_nonneg (N d : ℕ) (δ : ℝ) {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) : 0 ≤ unitPair N d δ p := by
  obtain ⟨ha, haa, hab, hb⟩ := parameter_log_cap_bounds hp hs
  exact add_nonneg (J20_nonneg ha haa hab hb _) (J21_nonneg (ha.trans haa) hb _)

theorem mother_boxed_pair_mass (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let W := convolutionWuWindows N Δ V
      |boxedSigma20 N δ W (fun _ => 1/p.kappa2) (fun _ => 1/p.kappa3) (fun _ => 1/p.s) +
        boxedSigma21 N δ W (fun _ => 1/p.kappa3) (fun _ => 1/p.s) -
        mass N δ Δ V (fun d => unitPair N d δ p)| ≤
      ε * ((N:ℝ) / log N) * boxConvolutionReciprocalMass W := by
  obtain ⟨T, hT4, hT⟩ := boxed_sigma_pair_combined k hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  rw [unit_mass_eq_boxed]
  exact (hT N hN i Δ V hb _ _ _ (fun _ _ => parameter_outer_bounds hp hs)).2.2

theorem unitPair_bounds (N d : ℕ) (δ : ℝ) {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    0 ≤ unitPair N d δ p ∧ unitPair N d δ p ≤ 2000 := by
  obtain ⟨ha, haa, hab, hb⟩ := parameter_log_cap_bounds hp hs
  refine ⟨unitPair_nonneg N d δ hp hs, ?_⟩
  have hcap := add_le_add (J20_log_cap ha haa hab hb (omega3XPhi N d δ))
    (J21_log_cap (ha.trans haa) hab hb (omega3XPhi N d δ))
  exact hcap.trans (unitLogCap_pair_compact ha haa hab hb).2

theorem mother_unit_pair_J_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let W := convolutionWuWindows N Δ V
      let a0 := fun d => wuLocalCutoff N δ d p.S
      let a1 := fun d => wuLocalCutoff N δ d p.kappa1
      let a2 := fun d => wuLocalCutoff N δ d p.kappa2
      let a3 := fun d => wuLocalCutoff N δ d p.kappa3
      let b := fun d => wuLocalCutoff N δ d p.s
      FourPrimeUnit.source N W a0 a1 a2 a3 b word20 +
        FourPrimeUnit.source N W a0 a1 a2 a3 b word21 ≤
      ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
        wuSingularSeries N / log N * mass N δ Δ V (fun d => unitPair N d δ p) +
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) W := by
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hden : 0 < 1-2*δ := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA1 : 0 < A+1 := by linarith
  have htol : 0 < ε/(A+1) := div_pos hε hA1
  obtain ⟨T1,hT14,hT1⟩ := HighUnitSieve.mother_unit_pair_density k hδ hδhi hρ (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := mother_boxed_pair_mass k hδ hδhi htol
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN heven i Δ V hb p hp hs
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hN4 := hT14.trans hN1
  let W := convolutionWuWindows N Δ V
  let X := boxedSigma20 N δ W (fun _ => 1/p.kappa2) (fun _ => 1/p.kappa3) (fun _ => 1/p.s) +
    boxedSigma21 N δ W (fun _ => 1/p.kappa3) (fun _ => 1/p.s)
  let M := mass N δ Δ V (fun d => unitPair N d δ p)
  let E := ((N:ℝ) / log N) * boxConvolutionReciprocalMass W
  let C := wuSingularSeries N / log N
  let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) W
  have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ C := div_nonneg (wuSingularSeries_pos N (by omega)).le hlog.le
  have hrec : 0 ≤ boxConvolutionReciprocalMass W :=
    Finset.sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hE : 0 ≤ E := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hlog.le) hrec
  have hpay : C * E ≤ Θ/2 := by
    simpa only [C, E, Θ, W, mul_assoc] using reciprocalMass_theta_payment hN4 hδ hδhi hb
  have hΘ : 0 ≤ Θ := by linarith [mul_nonneg hC hE]
  have hbudget : A*(ε/(A+1)) ≤ ε := by
    have hid := div_mul_cancel₀ ε (ne_of_gt hA1)
    nlinarith only [hid, htol.le]
  have hquad := (le_abs_self _).trans (hT2 N hN2 i Δ V hb p hp hs)
  change X - M ≤ ε/(A+1) * ((N:ℝ)/log N) * boxConvolutionReciprocalMass W at hquad
  have hquad' : X ≤ M + (ε/(A+1))*E := by dsimp [E]; linarith only [hquad]
  have hsource := hT1 N hN1 heven i Δ V hb p hp hs
  dsimp only at hsource ⊢
  simp only [mul_div_assoc] at hsource ⊢
  change _ ≤ X*(A*C) + (ε/2)*Θ at hsource
  change _ ≤ A*C*M + ε*Θ
  calc
    _ ≤ X*(A*C) + (ε/2)*Θ := hsource
    _ ≤ (M + (ε/(A+1))*E)*(A*C) + (ε/2)*Θ := by
      exact add_le_add (mul_le_mul_of_nonneg_right hquad' (mul_nonneg hA hC)) le_rfl
    _ = A*C*M + (A*(ε/(A+1)))*(C*E) + (ε/2)*Θ := by ring
    _ ≤ A*C*M + (A*(ε/(A+1)))*(Θ/2) + (ε/2)*Θ := by
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hpay (mul_nonneg hA htol.le))) le_rfl
    _ ≤ A*C*M + ε*(Θ/2) + (ε/2)*Θ := by
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hbudget
          (show (0:ℝ) ≤ Θ/2 from div_nonneg hΘ (by norm_num)))) le_rfl
    _ = _ := by ring

end Wu2008DoubleSieve.HighSourcePayload

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleSourceKQuadrature

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.LowerTripleSourceK

open Finset Real Filter LowerTripleContinuous

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def sourceClosedK (N d : ℕ) (δ : ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  closedPrimeKj ((N:ℝ)^(1/2-δ)/d) (1/p.S) (1/p.kappa1) (1/p.kappa2)
    (1/p.kappa3) (1/p.s) j (omega3XPhi N d δ)

noncomputable def sourceIntegralK (N d : ℕ) (δ : ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  K (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) j (omega3XPhi N d δ)

noncomputable def closedKMass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ((N:ℝ)/(d * log ((N:ℝ)^(1/2-δ)/d))) * sourceClosedK N d δ p j

noncomputable def integralKMass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ((N:ℝ)/(d * log ((N:ℝ)^(1/2-δ)/d))) * sourceIntegralK N d δ p j

theorem sourceClosedK_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), ∀ j : Fin 6,
        |sourceClosedK N d δ p j - sourceIntegralK N d δ p j| < epsilon := by
  let Phi := max 2 (1 / wuLocalExponent k δ)
  obtain ⟨R0, _, hR0⟩ := closedPrimeK_six_uniform Phi (le_max_left _ _) epsilon he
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
  exact hR0 _ hlarge _ ⟨hphi, hg.2.2.2.trans (le_max_right _ _)⟩
    _ _ _ _ _ (mother_compact_parameters p hp hs)

theorem closedKMass_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s → ∀ j : Fin 6,
        |closedKMass N δ Δ V p j - integralKMass N δ Δ V p j| ≤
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
  let E := fun d => sourceClosedK N d δ p j - sourceIntegralK N d δ p j
  have hid : closedKMass N δ Δ V p j - integralKMass N δ Δ V p j =
      ∑ d ∈ boxConvolutionSupport W, w d * E d := by
    unfold closedKMass integralKMass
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

theorem closedKMass_six_abs_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        (∀ j : Fin 6,
          |closedKMass N δ Δ V p j - integralKMass N δ Δ V p j| ≤
          epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
        (∑ j : Fin 6, |closedKMass N δ Δ V p j - integralKMass N δ Δ V p j|) ≤
          epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ∧
        |(∑ j : Fin 6, closedKMass N δ Δ V p j) -
          (∑ j : Fin 6, integralKMass N δ Δ V p j)| ≤
          epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT4, hT⟩ := closedKMass_uniform k hδ hδhi
    (show 0 < epsilon/6 by positivity)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  have h := hT N hN i Δ V hb p hp hs
  have hsum : (∑ j : Fin 6,
      |closedKMass N δ Δ V p j - integralKMass N δ Δ V p j|) ≤
      epsilon * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
    calc
      _ ≤ ∑ _j : Fin 6, (epsilon/6) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) :=
        sum_le_sum fun j _ => h j
      _ = _ := by simp; ring
  refine ⟨fun j => (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ j)).trans hsum,
    hsum, ?_⟩
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans hsum

end Wu2008DoubleSieve.LowerTripleSourceK

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleSourceKPayment

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.LowerTripleSourceK

open Finset Real

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem error_theta_payment {k N i : ℕ} {δ Δ epsilon A E : ℝ}
    {V : Fin i → ℝ} (hN4 : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (hA : 0 < A) (he : 0 < epsilon)
    (hE : E ≤ (2*epsilon/A) * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :
    A * (wuSingularSeries N / log N) * E ≤
      epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hlog : 0 < log (N:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ wuSingularSeries N / log N :=
    div_nonneg (wuSingularSeries_pos N (by omega)).le hlog.le
  have hpay := mul_le_mul_of_nonneg_left
    (HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb)
    (show 0 ≤ 2*epsilon by positivity)
  calc
    _ ≤ A * (wuSingularSeries N / log N) *
        ((2*epsilon/A) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg hA.le hC)
    _ = (2*epsilon) * (wuSingularSeries N / log N * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by
      field_simp
    _ ≤ _ := by nlinarith only [hpay]

theorem closedKMass_six_theta (k : ℕ) {δ epsilon A : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hA : 0 < A) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        (∀ j : Fin 6,
          A * (wuSingularSeries N / log N) * closedKMass N δ Δ V p j ≤
          A * (wuSingularSeries N / log N) * integralKMass N δ Δ V p j +
          epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
        A * (wuSingularSeries N / log N) * (∑ j : Fin 6, closedKMass N δ Δ V p j) ≤
          A * (wuSingularSeries N / log N) * (∑ j : Fin 6, integralKMass N δ Δ V p j) +
          epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT4,hT⟩ := closedKMass_six_abs_uniform k hδ hδhi
    (show 0 < 2*epsilon/A by positivity)
  refine ⟨T,hT4,?_⟩
  intro N hN i Δ V hb p hp hs
  obtain ⟨hj,_,ha⟩ := hT N hN i Δ V hb p hp hs
  have hN4 := hT4.trans hN
  have hC : 0 ≤ A * (wuSingularSeries N / log N) := mul_nonneg hA.le
    (div_nonneg (wuSingularSeries_pos N (by omega)).le
      (log_pos (by exact_mod_cast (show 1 < N by omega))).le)
  have join (x y : ℝ)
      (h : |x-y| ≤ (2*epsilon/A) * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :
      A * (wuSingularSeries N / log N) * x ≤
        A * (wuSingularSeries N / log N) * y +
        epsilon * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    have hpay := error_theta_payment hN4 hδ hδhi hb hA he h
    have hle := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) hC
    rw [mul_sub] at hle
    linarith only [hpay,hle]
  exact ⟨fun j => join _ _ (hj j), join _ _ ha⟩

theorem closedKMass_six_density (k : ℕ) {δ ρ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*
        wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 6, closedKMass N δ Δ V p j * A ≤
        integralKMass N δ Δ V p j * A + epsilon*Θ) ∧
      (∑ j : Fin 6, closedKMass N δ Δ V p j) * A ≤
        (∑ j : Fin 6, integralKMass N δ Δ V p j) * A + epsilon*Θ := by
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 < A := mul_pos (mul_pos (by linarith)
    (by positivity)) (div_pos (by norm_num) (by linarith))
  obtain ⟨T,hT4,hT⟩ := closedKMass_six_theta k hδ hδhi hA he
  refine ⟨T,hT4,?_⟩
  intro N hN i Δ V hb p hp hs
  simpa only [A, mul_div_assoc, mul_comm] using hT N hN i Δ V hb p hp hs

end Wu2008DoubleSieve.LowerTripleSourceK

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighPairedThetaJoinedSource

namespace Wu2008DoubleSieve.HighSourcePayload

open Real

theorem mother_unit_pair_JTheta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        secondFunctionalHighUnitPair p N δ (convolutionWuWindows N Δ V) ≤
          (2/(1-2*δ))*unitTheta N δ Δ V p +
            ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨ρ,hr,T0,hT0,h0⟩ := mass_theta_density_slack k hδ hδhi
    (show (0:ℝ) ≤ 2000 by norm_num) (half_pos hε)
  obtain ⟨T1,_,h1⟩ := mother_unit_pair_J_density k hδ hδhi hr (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hnorm := h0 N ((le_max_left _ _).trans hN) i Δ V hb
    (fun d => unitPair N d δ p) (fun d _ => unitPair_bounds N d δ hp hs)
  have hsource := h1 N ((le_max_right _ _).trans hN) hn i Δ V hb p hp hs
  dsimp only at hsource
  change secondFunctionalHighUnitPair p N δ (convolutionWuWindows N Δ V) ≤ _ at hsource
  simp only [mul_div_assoc] at hsource
  change _ ≤ (2/(1-2*δ))*unitTheta N δ Δ V p + _ at hnorm
  nlinarith only [hsource,hnorm]

theorem mother_high_pair_pairedTheta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
        secondFunctionalHighUnitPair p N δ (convolutionWuWindows N Δ V) +
          HighNonunit.actualSource N δ p (convolutionWuWindows N Δ V) false +
          HighNonunit.actualSource N δ p (convolutionWuWindows N Δ V) true ≤
        (2/(1-2*δ))*pairedTheta N δ Δ V p +
          ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := mother_unit_pair_JTheta k hδ hδhi (half_pos hε)
  obtain ⟨T1,_,h1⟩ := HighNonunit.actual_source_pair_kTheta k hδ hδhi (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hu := h0 N ((le_max_left _ _).trans hN) hn i Δ V hb p hp hs
  have hn' := h1 N ((le_max_right _ _).trans hN) hn i Δ V hb p hp hs
  rw [pairedTheta_eq]
  nlinarith only [hu,hn']

end Wu2008DoubleSieve.HighSourcePayload

namespace Wu2008DoubleSieve

open FourthRowPhiOmega2 HighSourcePayload

theorem secondFunctional_high_paired_theta_joined_source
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
          secondFunctionalLowerGammaLedger p N δ (convolutionWuWindows N Δ V) +
          (2/(1-2*δ))*pairedTheta N δ Δ V p := by
  obtain ⟨T0,hT0,h0⟩ := secondFunctional_fourprime_nonunit_joined_source p hp hs hs3 hS hS5
    k hk hδ hδhi (half_pos hε)
  obtain ⟨T1,_,h1⟩ := mother_high_pair_pairedTheta k hδ (by linarith) (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb
  have hbase := h0 N ((le_max_left _ _).trans hN) hn i Δ V hb
  have hhigh := h1 N ((le_max_right _ _).trans hN) hn i Δ V hb p hp hs.le
  rw [secondFunctional_high_unit_ledger_partition] at hbase
  unfold secondFunctionalHighNonunitGammaLedger at hbase
  simp only [HighNonunit.actualSource, HighNonunit.word, Bool.false_eq_true, ↓reduceIte] at hhigh
  unfold secondFunctionalLowerGammaLedger
  nlinarith only [hbase,hhigh]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimePhysicalJoinedSource

namespace Wu2008DoubleSieve

open Finset FourthRowPhiOmega2 HighSourcePayload

open scoped Classical

theorem fourprime_physical_lowerLedger_eq {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (p : SecondFunctionalParameters) :
    secondFunctionalLowerGammaLedger p N δ (convolutionWuWindows N Δ V) =
      (∑ j ∈ Icc 5 15, secondFunctionalMotherGammaSum p N δ
        (convolutionWuWindows N Δ V) j) +
      ∑ j : Fin 4, (FourPrimeNonunit.sourceFamily N δ Δ V p j).primeMass := by
  have hd (j : Fin 4) := (FourPrimeNonunit.sourceFamily_dictionary N δ Δ V p j).1
  simp only [secondFunctionalLowerGammaLedger, hd]

theorem secondFunctional_fourprime_physical_joined_source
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
          ((∑ j ∈ Icc 5 15, secondFunctionalMotherGammaSum p N δ
            (convolutionWuWindows N Δ V) j) +
            ∑ j : Fin 4, (FourPrimeNonunit.sourceFamily N δ Δ V p j).primeMass) +
          (2/(1-2*δ))*pairedTheta N δ Δ V p := by
  obtain ⟨T,hT4,hT⟩ := secondFunctional_high_paired_theta_joined_source
    p hp hs hs3 hS hS5 k hk hδ hδhi hε
  refine ⟨T,hT4,?_⟩
  intro N hN he i Δ V hb
  have h := hT N hN he i Δ V hb
  rw [fourprime_physical_lowerLedger_eq] at h
  exact h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleKThetaNormalization

namespace Wu2008DoubleSieve.LowerTripleSourceK

open Finset Real LowerTripleContinuous

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open scoped Classical

noncomputable def sourceKTheta (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  HighSourcePayload.theta N δ Δ V (fun d => sourceIntegralK N d δ p j)

theorem integralKMass_eq_mass (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) :
    integralKMass N δ Δ V p j =
      HighSourcePayload.mass N δ Δ V (fun d => sourceIntegralK N d δ p j) := by
  unfold integralKMass HighSourcePayload.mass
  simp only [div_mul_eq_div_div]

theorem sourceIntegralK_bounds (N d : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 6) :
    0 ≤ sourceIntegralK N d δ p j ∧ sourceIntegralK N d δ p j ≤ 10*(4:ℝ)^3 :=
  K_bounds (mother_compact_parameters p hp hs) j (omega3XPhi N d δ)

theorem sourceIntegralK_sum_bounds (N d : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    0 ≤ ∑ j, sourceIntegralK N d δ p j ∧
      (∑ j, sourceIntegralK N d δ p j) ≤ 6*10*(4:ℝ)^3 := by
  constructor
  · exact sum_nonneg fun j _ => (sourceIntegralK_bounds N d δ p hp hs j).1
  · calc
      _ ≤ ∑ _j : Fin 6, 10*(4:ℝ)^3 :=
        sum_le_sum fun j _ => (sourceIntegralK_bounds N d δ p hp hs j).2
      _ = _ := by norm_num

theorem integralKMass_sum (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) :
    HighSourcePayload.mass N δ Δ V (fun d => ∑ j, sourceIntegralK N d δ p j) =
      ∑ j, integralKMass N δ Δ V p j := by
  simp only [integralKMass_eq_mass, HighSourcePayload.mass, mul_sum]
  exact sum_comm

theorem sourceKTheta_sum (N : ℕ) (δ Δ : ℝ) {i : ℕ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) :
    HighSourcePayload.theta N δ Δ V (fun d => ∑ j, sourceIntegralK N d δ p j) =
      ∑ j, sourceKTheta N δ Δ V p j := by
  unfold HighSourcePayload.theta sourceKTheta
  simp only [HighSourcePayload.theta, mul_sum]
  exact sum_comm

theorem integralKMass_theta_density_slack (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (he : 0 < epsilon) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 6,
        ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
          (wuSingularSeries N/log N) * integralKMass N δ Δ V p j ≤
        (2/(1-2*δ))*sourceKTheta N δ Δ V p j +
          epsilon*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
      (((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))) *
          (wuSingularSeries N/log N) * (∑ j, integralKMass N δ Δ V p j) ≤
        (2/(1-2*δ))*(∑ j, sourceKTheta N δ Δ V p j) +
          epsilon*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) := by
  obtain ⟨ρ, hr, T, hT4, hT⟩ :=
    HighSourcePayload.mass_theta_density_slack k hδ hδhi
      (show 0 ≤ 6*10*(4:ℝ)^3 by positivity) he
  refine ⟨ρ, hr, T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  constructor
  · intro j
    rw [integralKMass_eq_mass]
    apply hT N hN i Δ V hb (fun d => sourceIntegralK N d δ p j)
    intro d _
    have h := sourceIntegralK_bounds N d δ p hp hs j
    exact ⟨h.1, h.2.trans (by norm_num)⟩
  · have h := hT N hN i Δ V hb (fun d => ∑ j, sourceIntegralK N d δ p j)
      (fun d _ => sourceIntegralK_sum_bounds N d δ p hp hs)
    rwa [integralKMass_sum, sourceKTheta_sum] at h

end Wu2008DoubleSieve.LowerTripleSourceK

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleRoughPurification

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset Real

open scoped Classical

def profileRough (x : Label) : Prop :=
  LiLiuPrereqBuchstab.Rough (x.2.2.1 : ℝ) x.2.2.2

noncomputable def roughFamily {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : LabelledPhysical.Family Label N :=
  (sourceFamily N δ Δ V p j).restrictLabels profileRough

theorem mem_roughFamily_labels {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (j : Fin 6) (x : Label) :
    x ∈ (roughFamily N δ Δ V p j).labels ↔
      x ∈ (sourceFamily N δ Δ V p j).labels ∧ profileRough x := mem_filter

def squareProfile (x : Label) : HighNonunit.Profile := ⟨x.1,[x.2.1],x.2.2.1,x.2.2.2⟩

theorem squareProfile_cofactor (x : Label) :
    HighNonunit.cofactor (squareProfile x) = cofactor x := by
  simp only [squareProfile, HighNonunit.cofactor, cofactor, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one, mul_comm, mul_left_comm]

theorem squareProfile_mask (N : ℕ) (x : Label) :
    (squareProfile x).1 * (squareProfile x).2.1.prod * N = x.1*x.2.1*N := by
  simp only [squareProfile, List.prod_cons, List.prod_nil, mul_one]

theorem masked_good_nonrough_square {N : ℕ} {Y : ℝ} {x : Label}
    (hs : Sifted (x.1*x.2.1*N) (cofactor x) x.2.2.1)
    (hc : (cofactor x).Coprime N) (hn : ¬ profileRough x)
    (hrel : ∀ r, r.Prime → r ∣ cofactor x → r.Coprime N → Y ≤ (r : ℝ)) :
    LabelledPhysical.Sq (cofactor x) Y := by
  have hsn : Sifted (x.1*x.2.1*N) x.2.2.2 x.2.2.1 := by
    exact (sifted_mul_iff _ _ _ _).mp hs |>.2
  have hs' : Sifted ((squareProfile x).1*(squareProfile x).2.1.prod*N)
      (squareProfile x).2.2.2 (squareProfile x).2.2.1 := by
    rw [squareProfile_mask]
    exact hsn
  have h := HighNonunit.masked_good_nonrough_square hs'
    (by simpa only [squareProfile_cofactor] using hc) hn
    (by simpa only [squareProfile_cofactor] using hrel)
  simpa only [squareProfile_cofactor] using h

theorem source_primeMass_rough_square_bad (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).primeMass +
        (sourceFamily N δ Δ V p j).squareRawMass ((N : ℝ)^(wuLocalExponent k δ/10)) +
        (sourceFamily N δ Δ V p j).noncoprimePart.primeMass := by
  obtain ⟨T,hT,hu⟩ := source_error_inputs k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  apply LabelledPhysical.Family.primeMass_le_restrict_add_square_add_bad
  intro x hx hc hn
  exact masked_good_nonrough_square (source_mask p j hx).2 hc hn
    (((hu N hN i Δ V hb p hp).1 j).1 x hx)

theorem source_prime_six_le_rough_square_bad (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 6, (roughFamily N δ Δ V p j).primeMass) +
        (∑ j : Fin 6, (sourceFamily N δ Δ V p j).squareRawMass
          ((N : ℝ)^(wuLocalExponent k δ/10))) +
        ∑ j : Fin 6, (sourceFamily N δ Δ V p j).noncoprimePart.primeMass := by
  obtain ⟨T,hT,hu⟩ := source_primeMass_rough_square_bad k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  simpa only [sum_add_distrib] using
    sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hu N hN i Δ V hb p hp j)

theorem sourceFamily_weightAt_prime {i N ell : ℕ} {δ Δ : ℝ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) (hell : ell.Prime) :
    (sourceFamily N δ Δ V p j).weightAt ell =
      ∑ x ∈ (sourceFamily N δ Δ V p j).labels,
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
          ((LowerTripleGroupedOutput.outputFibre N δ Δ V p j x).filter
            (fun r => N-cofactor x*r = ell)).card := by
  change (∑ x ∈ (sourceFamily N δ Δ V p j).labels,
    (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
      (((sourceFamily N δ Δ V p j).primes x).filter
        (fun r => N-cofactor x*r = ell)).card) = _
  apply sum_congr rfl
  intro x _
  apply congrArg (fun s : Finset ℕ =>
    (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) * (s.card : ℝ))
  ext r
  simp only [LowerTripleGroupedOutput.outputFibre, mem_filter]
  constructor
  · rintro ⟨hr,he⟩
    exact ⟨⟨hr,he ▸ hell⟩,he⟩
  · rintro ⟨⟨hr,_⟩,he⟩
    exact ⟨hr,he⟩

theorem source_prime_weightAt_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      ∀ ell : ℕ, ell.Prime → (sourceFamily N δ Δ V p j).weightAt ell ≤
        (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) := by
  obtain ⟨T,hT,hm⟩ := LowerTripleGroupedOutput.source_output_multiplicity k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j ell hell
  rw [sourceFamily_weightAt_prime V p j hell]
  exact hm N hN i Δ V hb p hp j ell

theorem source_bad_primeMass_log_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      (sourceFamily N δ Δ V p j).noncoprimePart.primeMass ≤
        (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) * log N / log 2 := by
  obtain ⟨T,hT,hm⟩ := source_prime_weightAt_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  apply LabelledPhysical.Family.noncoprimePart_primeMass_le_log
    (sourceFamily N δ Δ V p j) (by have := hT.trans hN; omega) (by positivity)
  intro ell hell
  exact hm N hN i Δ V hb p hp j ell (Nat.prime_of_mem_primeFactors hell)

theorem source_bad_primeMass_six_log_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).noncoprimePart.primeMass) ≤
        6 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) * log N / log 2 := by
  obtain ⟨T,hT,hm⟩ := source_bad_primeMass_log_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  calc
    _ ≤ ∑ _j : Fin 6, (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) *
        log N / log 2 := sum_le_sum (fun j _ => hm N hN i Δ V hb p hp j)
    _ = _ := by simp; ring

theorem source_squareRawMass_bound (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      ∀ Y : ℝ, 2 ≤ Y → (sourceFamily N δ Δ V p j).squareRawMass Y ≤
        (max 1 (1/(wuLocalExponent k δ / 10)))^(k+2) * N * (1+log N)/(Y-1) := by
  obtain ⟨T,hT,hm⟩ := source_error_inputs k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j Y hY
  exact (sourceFamily N δ Δ V p j).squareRawMass_le hY (by positivity)
    ((hm N hN i Δ V hb p hp).1 j).2

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleRoughMassFinite

namespace Wu2008DoubleSieve.LowerTripleGroupedFinite

open Finset LiLiuPrereqBuchstab

open scoped Classical

abbrev PrimeTriple := ℕ × ℕ × ℕ

def tupleProduct (d : ℕ) (t : PrimeTriple) : ℕ := d*t.1*t.2.1*t.2.2

noncomputable def primeTriples (N : ℕ) (a f lo hi : ℝ) (pre : ℕ → ℕ → Prop) :
    Finset PrimeTriple :=
  ((primeWindow N a f).product ((primeWindow N a f).product (range (N+1)))).filter
    fun t => t.1 < t.2.1 ∧ pre t.1 t.2.1 ∧ t.2.2.Prime ∧
      max (t.2.1 : ℝ) (lo-1) < t.2.2 ∧ (t.2.2 : ℝ) ≤ hi

theorem mem_primeTriples {N : ℕ} {a f lo hi : ℝ} {pre : ℕ → ℕ → Prop}
    {t : PrimeTriple} : t ∈ primeTriples N a f lo hi pre ↔
    t.1 ∈ primeWindow N a f ∧ t.2.1 ∈ primeWindow N a f ∧ t.2.2 < N+1 ∧
    t.1 < t.2.1 ∧ pre t.1 t.2.1 ∧ t.2.2.Prime ∧
    max (t.2.1 : ℝ) (lo-1) < t.2.2 ∧ (t.2.2 : ℝ) ≤ hi := by
  simp only [primeTriples, mem_filter, Finset.product_eq_sprod, mem_product, mem_range]
  tauto

theorem tupleProduct_pos {N d : ℕ} {a f lo hi : ℝ} {pre : ℕ → ℕ → Prop}
    {t : PrimeTriple} (hd : 0 < d) (ht : t ∈ primeTriples N a f lo hi pre) :
    0 < tupleProduct d t := by
  obtain ⟨hp,hq,_,_,_,hr,_,_⟩ := mem_primeTriples.mp ht
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd
    (mem_primeWindow.mp hp).1.pos) (mem_primeWindow.mp hq).1.pos) hr.pos

theorem cofactor_tuple (d n : ℕ) (t : PrimeTriple) :
    LowerTripleGrouped.cofactor (d,t.1,t.2.1,n)*t.2.2 = n*tupleProduct d t := by
  simp only [LowerTripleGrouped.cofactor, tupleProduct]
  ring

theorem residual_dictionary (N D q : ℕ) (hD : 0 < D) :
    ((range (N+1)).filter fun n => 0 < n ∧ Rough (q : ℝ) n ∧ n*D ≤ N) =
      roughNumbers ((N : ℝ)/D) q := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  ext n
  rw [mem_filter, mem_range, mem_roughNumbers, le_div_iff₀ hDR]
  have hc : (n : ℝ)*D ≤ N ↔ n*D ≤ N := by exact_mod_cast Iff.rfl
  rw [hc]
  constructor
  · rintro ⟨_,hn,hr,hcap⟩
    exact ⟨hn,hcap,hr⟩
  · rintro ⟨hn,hcap,hr⟩
    exact ⟨Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right n hD).trans hcap),hn,hr,hcap⟩

theorem rough_full_mask (N d p q n : ℕ) (hq : q.Prime) (hn : Rough (q : ℝ) n) :
    Sifted (d*p*N) (LowerTripleGrouped.cofactor (d,p,q,n)) q := by
  intro s hs hcop hsq hdiv
  change s ∣ d*p*q*n at hdiv
  rcases hs.dvd_mul.mp hdiv with hdiv | hdiv
  · rcases hs.dvd_mul.mp hdiv with hdiv | hdiv
    · have hM : s ∣ d*p*N := dvd_mul_of_dvd_left hdiv N
      exact hs.not_dvd_one ((hcop.gcd_eq_one) ▸ Nat.dvd_gcd (dvd_refl s) hM)
    · have he : s = q := (Nat.dvd_prime hq).mp hdiv |>.resolve_left hs.ne_one
      subst s
      exact (lt_irrefl (q : ℝ)) hsq
  · exact (not_le_of_gt hsq) (hn s hs hdiv)

noncomputable def actualPrimeTriples (N : ℕ) (δ : ℝ) (P : SecondFunctionalParameters)
    (j : Fin 6) (d : ℕ) : Finset PrimeTriple :=
  primeTriples N (wuLocalCutoff N δ d P.S) (wuLocalCutoff N δ d P.s)
    (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.1
    (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.2
    (LowerTripleGrouped.actualPre N δ P j d)

theorem actual_atom_iff {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) (d n : ℕ) (t : PrimeTriple) :
    ((d,t.1,t.2.1,n) ∈ (LowerTripleGrouped.roughFamily N δ Δ V P j).labels ∧
      t.2.2 ∈ (LowerTripleGrouped.roughFamily N δ Δ V P j).primes (d,t.1,t.2.1,n)) ↔
    d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V) ∧
      t ∈ actualPrimeTriples N δ P j d ∧
      n ∈ roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1 := by
  let L := LowerTripleGrouped.roughFamily N δ Δ V P j
  constructor
  · rintro ⟨hx,hr⟩
    obtain ⟨hlabel,hrough⟩ := (LowerTripleGrouped.mem_roughFamily_labels P j _).mp hx
    obtain ⟨hd,hp,hq,hnN,hpq,hpre,hn,_,_⟩ := (LowerTripleGrouped.mem_labels _).mp hlabel
    have hr' : t.2.2 < N+1 ∧ t.2.2.Prime ∧
        LowerTripleGrouped.lower (fun d => (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.1)
          (d,t.1,t.2.1,n) < t.2.2 ∧
        (t.2.2 : ℝ) ≤ LowerTripleGrouped.upper N
          (fun d => (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.2) (d,t.1,t.2.1,n) := by
      exact ⟨mem_range.mp (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
    have ht : t ∈ actualPrimeTriples N δ P j d := mem_primeTriples.mpr
      ⟨hp,hq,hr'.1,hpq,hpre,hr'.2.1,hr'.2.2.1,hr'.2.2.2.trans (min_le_left _ _)⟩
    have hdp : 0 < d := boxConvolutionSupport_pos
      (fun _ _ h => (mem_convolutionWuWindows.mp h).1.pos) hd
    refine ⟨hd,ht,?_⟩
    rw [← residual_dictionary N _ _ (tupleProduct_pos hdp ht), mem_filter, mem_range]
    exact ⟨hnN,hn,hrough,(cofactor_tuple d n t) ▸ L.output_le hx hr⟩
  · rintro ⟨hd,ht,hnr⟩
    have hdp : 0 < d := boxConvolutionSupport_pos
      (fun _ _ h => (mem_convolutionWuWindows.mp h).1.pos) hd
    have hD := tupleProduct_pos hdp ht
    rw [← residual_dictionary N _ _ hD, mem_filter, mem_range] at hnr
    obtain ⟨hnN,hn,hrough,hcap⟩ := hnr
    obtain ⟨hp,hq,hrN,hpq,hpre,hr,hl,hu⟩ := mem_primeTriples.mp ht
    have hE : 0 < LowerTripleGrouped.cofactor (d,t.1,t.2.1,n) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdp (mem_primeWindow.mp hp).1.pos)
        (mem_primeWindow.mp hq).1.pos) hn
    have hER : (0 : ℝ) < LowerTripleGrouped.cofactor (d,t.1,t.2.1,n) := by exact_mod_cast hE
    have hcap' : LowerTripleGrouped.cofactor (d,t.1,t.2.1,n)*t.2.2 ≤ N := by
      rwa [cofactor_tuple]
    have hub : (t.2.2 : ℝ) ≤ LowerTripleGrouped.upper N
        (fun d => (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.2) (d,t.1,t.2.1,n) :=
      le_min hu ((le_div_iff₀ hER).mpr (by rw [mul_comm]; exact_mod_cast hcap'))
    constructor
    · apply (LowerTripleGrouped.mem_roughFamily_labels P j _).mpr
      exact ⟨(LowerTripleGrouped.mem_labels _).mpr
        ⟨hd,hp,hq,hnN,hpq,hpre,hn,rough_full_mask N d t.1 t.2.1 n
          (mem_primeWindow.mp hq).1 hrough,hl.le.trans hub⟩,hrough⟩
    · change t.2.2 ∈ omega3ProfilePrimes N _ _
      exact mem_filter.mpr ⟨mem_range.mpr hrN,hr,hl,hub⟩

def regroup (x : Σ _ : LowerTripleGrouped.Label, ℕ) : Σ _ : ℕ, Σ _ : PrimeTriple, ℕ :=
  ⟨x.1.1,(x.1.2.1,x.1.2.2.1,x.2),x.1.2.2.2⟩

def ungroup (y : Σ _ : ℕ, Σ _ : PrimeTriple, ℕ) : Σ _ : LowerTripleGrouped.Label, ℕ :=
  ⟨(y.1,y.2.1.1,y.2.1.2.1,y.2.2),y.2.1.2.2⟩

theorem ungroup_regroup (x : Σ _ : LowerTripleGrouped.Label, ℕ) :
    ungroup (regroup x) = x := by
  rcases x with ⟨⟨d,p,q,n⟩,r⟩
  rfl

theorem regroup_ungroup (y : Σ _ : ℕ, Σ _ : PrimeTriple, ℕ) :
    regroup (ungroup y) = y := by
  rcases y with ⟨d,⟨⟨p,q,r⟩,n⟩⟩
  rfl

theorem rough_mass_triple_dictionary {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) :
    (LowerTripleGrouped.roughFamily N δ Δ V P j).mass =
      ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        ∑ t ∈ actualPrimeTriples N δ P j d,
          ((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).card : ℝ) := by
  let L := LowerTripleGrouped.roughFamily N δ Δ V P j
  let W := convolutionWuWindows N Δ V
  let A := L.labels.sigma L.primes
  let B := (boxConvolutionSupport W).sigma fun d =>
    (actualPrimeTriples N δ P j d).sigma fun t =>
      roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1
  have hm : ∀ x, x ∈ A ↔ regroup x ∈ B := by
    rintro ⟨⟨d,p,q,n⟩,r⟩
    simpa only [A,B,regroup,mem_sigma,L,W] using actual_atom_iff N δ Δ V P j d n (p,q,r)
  have hsum : (∑ x ∈ A, (convolutionCoeff W x.1.1 : ℝ)) =
      ∑ y ∈ B, (convolutionCoeff W y.1 : ℝ) := by
    apply sum_bij (fun x _ => regroup x)
    · intro x hx
      exact (hm x).mp hx
    · intro x _ y _ hxy
      exact (ungroup_regroup x).symm.trans ((congrArg ungroup hxy).trans (ungroup_regroup y))
    · intro y hy
      refine ⟨ungroup y, (hm _).mpr ?_,regroup_ungroup y⟩
      simpa only [regroup_ungroup] using hy
    · intro x _
      rfl
  simpa only [A,B,sum_sigma,sum_const,card_sigma,Nat.cast_sum,nsmul_eq_mul,mul_comm,mul_sum,L,W,
    LabelledPhysical.Family.mass, LowerTripleGrouped.roughFamily,
    LabelledPhysical.Family.restrictLabels, LowerTripleGrouped.sourceFamily,
    LowerTripleGrouped.family] using hsum

noncomputable def unitMass {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ actualPrimeTriples N δ P j d, if tupleProduct d t ≤ N then 1 else 0

end Wu2008DoubleSieve.LowerTripleGroupedFinite

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleRoughMassScalar

namespace Wu2008DoubleSieve.LowerTripleGroupedFinite

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

noncomputable def legalPrimeTriples (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (j : Fin 6) (d : ℕ) : Finset PrimeTriple :=
  (actualPrimeTriples N δ p j d).filter fun t => tupleProduct d t * t.2.1 ≤ N

noncomputable def finiteBuchstabMain {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ legalPrimeTriples N δ p j d,
      buchstab (log ((N : ℝ)/tupleProduct d t) / log t.2.1) *
        ((N : ℝ)/tupleProduct d t) / log t.2.1

noncomputable def finiteErrorMass {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ legalPrimeTriples N δ p j d,
      ((N : ℝ)/tupleProduct d t) / log t.2.1

theorem rough_mass_finite_buchstab (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
        (LowerTripleGrouped.roughFamily N δ Δ V p j).mass ≤
          unitMass N δ Δ V p j + finiteBuchstabMain N δ Δ V p j +
            τ * finiteErrorMass N δ Δ V p j := by
  have hη : 0 < wuLocalExponent k δ / 10 :=
    div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T,hT,hscalar⟩ := InclusiveRoughUniform.uniform_product_upper hη hτ
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  let W := convolutionWuWindows N Δ V
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun _ h => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) h
  have hterm : ∀ d ∈ boxConvolutionSupport W, ∀ t ∈ actualPrimeTriples N δ p j d,
      ((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).card : ℝ) ≤
      (if tupleProduct d t ≤ N then 1 else 0) +
      (if tupleProduct d t * t.2.1 ≤ N then
        (buchstab (log ((N : ℝ)/tupleProduct d t)/log t.2.1)+τ) *
          ((N : ℝ)/tupleProduct d t)/log t.2.1 else 0) := by
    intro d hd' t ht
    have hD := tupleProduct_pos (hd d hd') ht
    have hy := (HighNonunit.mother_window_lower (by omega : 2 ≤ N) hδ hδhi hb p hp hd'
      (mem_primeTriples.mp ht).2.1).2
    exact hscalar N hN _ _ hD hy
  rw [rough_mass_triple_dictionary]
  change (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ t ∈ actualPrimeTriples N δ p j d,
      ((roughNumbers ((N : ℝ)/tupleProduct d t) t.2.1).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ t ∈ actualPrimeTriples N δ p j d,
          ((if tupleProduct d t ≤ N then 1 else 0) +
           (if tupleProduct d t * t.2.1 ≤ N then
             (buchstab (log ((N : ℝ)/tupleProduct d t)/log t.2.1)+τ) *
               ((N : ℝ)/tupleProduct d t)/log t.2.1 else 0)) := by
      apply sum_le_sum
      intro d hd'
      exact mul_le_mul_of_nonneg_left (sum_le_sum (hterm d hd')) (Nat.cast_nonneg _)
    _ = _ := by
      unfold unitMass finiteBuchstabMain finiteErrorMass legalPrimeTriples
      simp only [sum_filter, mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro t _
      split_ifs <;> ring

theorem rough_mass_six_finite_buchstab (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
        (∑ j : Fin 6, (LowerTripleGrouped.roughFamily N δ Δ V p j).mass) ≤
          (∑ j : Fin 6, unitMass N δ Δ V p j) +
          (∑ j : Fin 6, finiteBuchstabMain N δ Δ V p j) +
          τ * ∑ j : Fin 6, finiteErrorMass N δ Δ V p j := by
  obtain ⟨T,hT,h⟩ := rough_mass_finite_buchstab k hδ hδhi hτ
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  simpa only [sum_add_distrib, ← mul_sum] using
    sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => h N hN i Δ V hb p hp j)

end Wu2008DoubleSieve.LowerTripleGroupedFinite

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleFiniteErrorPayment

namespace Wu2008DoubleSieve.LowerTripleGroupedFinite

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

def tupleList (t : PrimeTriple) : List ℕ := [t.1,t.2.1,t.2.2]

theorem tupleList_length (t : PrimeTriple) : (tupleList t).length = 3 := rfl

theorem tupleProduct_literal (d : ℕ) (t : PrimeTriple) :
    tupleProduct d t = d * (tupleList t).prod := by
  simp only [tupleProduct, tupleList, List.prod_cons, List.prod_nil]
  ring

def tupleCoordinates (t : PrimeTriple) : Fin 3 → ℕ :=
  fun j => (tupleList t).getD j 0

theorem tupleCoordinates_injective {t u : PrimeTriple}
    (h : tupleCoordinates t = tupleCoordinates u) : t = u := by
  have hl := HighNonunit.list_eq_of_getD (tupleList_length t) (tupleList_length u) h
  simpa only [tupleList, List.cons.injEq, and_true, true_and, Prod.ext_iff, and_assoc,
    and_left_comm, and_comm] using hl

theorem tupleCoordinates_ofFn (t : PrimeTriple) :
    List.ofFn (tupleCoordinates t) = tupleList t := by
  change List.ofFn (fun j : Fin (tupleList t).length => (tupleList t).getD j 0) = _
  simp only [List.getD_eq_getElem _ _ (Fin.isLt _)]
  exact List.ofFn_getElem

theorem tupleCoordinates_product (t : PrimeTriple) :
    (∏ j, (tupleCoordinates t j : ℝ)) = ((tupleList t).prod : ℝ) := by
  rw [← tupleCoordinates_ofFn t, Nat.cast_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

theorem actual_tuple_cube {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    {j : Fin 6} {t : PrimeTriple} (ht : t ∈ actualPrimeTriples N δ p j d) :
    ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d) := by
  let R := (N:ℝ)^(1/2-δ)/d
  have hR := (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.1
  have hS : 0 < p.S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (hp.one_le_s.trans (hp.s_le_kappa3.trans (hp.kappa3_lt_kappa2.le.trans
      (hp.kappa2_lt_kappa1.le.trans hp.kappa1_le_S))))
  have hlo : R^(1/10:ℝ) ≤ wuLocalCutoff N δ d p.S :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le hS hp.S_le_ten)
  have hhi : wuLocalCutoff N δ d p.s ≤ R^(1/2:ℝ) :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le (by norm_num) hs)
  obtain ⟨hp',hq',_,_,_,hr',hl,hu⟩ := mem_primeTriples.mp ht
  have hw (r : ℕ) (hr : r ∈ primeWindow N (wuLocalCutoff N δ d p.S)
      (wuLocalCutoff N δ d p.s)) : r ∈ primeSlabPrimes R := by
    have hh := mem_primeWindow.mp hr
    exact (mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mpr
      ⟨hh.1,hlo.trans hh.2.2.1,hh.2.2.2.le.trans hhi⟩
  have hk3 : wuLocalCutoff N δ d p.kappa3 ≤ R^(1/2:ℝ) :=
    rpow_le_rpow_of_exponent_le hR.le
      (one_div_le_one_div_of_le (by norm_num) (hs.trans hp.s_le_kappa3))
  have huppers : ∀ j' : Fin 6,
      (LowerTripleGrouped.actualBands N δ p j' d).2.2.2.2.2 ≤ R^(1/2:ℝ) := by
    unfold LowerTripleGrouped.actualBands LowerTripleGrouped.bands
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (fun i => Fin.elim0 i))))))
    · exact hhi
    · exact hk3
    · exact hhi
    · exact hhi
    · exact hhi
    · exact hhi
  have hupper := huppers j
  intro r hr
  simp only [tupleList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hw _ hp'
  · exact hw _ hq'
  · exact (mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mpr
      ⟨hr',hlo.trans ((mem_primeWindow.mp hq').2.2.1.trans
        ((le_max_left _ _).trans hl.le)),hu.trans hupper⟩

noncomputable def tupleCubeEmbedding {R : ℝ} (S : Finset PrimeTriple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) :
    S ↪ (Fin 3 → primeSlabPrimes R) where
  toFun t j := ⟨tupleCoordinates t.val j, hmem t.val t.property _ (by
    have hj : j.val < (tupleList t.val).length := by rw [tupleList_length]; exact j.isLt
    simp only [tupleCoordinates, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)⟩
  inj' := by
    intro t u h
    apply Subtype.ext
    apply tupleCoordinates_injective
    funext j
    exact congrArg Subtype.val (congr_fun h j)

theorem tupleCubeEmbedding_weight {R : ℝ} (S : Finset PrimeTriple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) (t : S) :
    primeSlabWeight R (tupleCubeEmbedding S hmem t) =
      1 / ((tupleList t.val).prod : ℝ) := by
  change (∏ j, 1 / (tupleCoordinates t.val j : ℝ)) = _
  rw [prod_div_distrib, prod_const_one, tupleCoordinates_product t.val]

theorem tuple_reciprocal_le {R : ℝ} (S : Finset PrimeTriple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R)
    (hmass : (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ)) ≤ 5) :
    (∑ t ∈ S, 1/((tupleList t).prod : ℝ)) ≤ 5^3 := by
  let E := tupleCubeEmbedding S hmem
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image E))
    (fun t _ _ => show 0 ≤ primeSlabWeight R t by unfold primeSlabWeight; positivity)
  have he : (∑ t ∈ univ.image E, primeSlabWeight R t) =
      ∑ t ∈ S, 1/((tupleList t).prod : ℝ) := by
    rw [sum_image (fun a _ b _ h => E.injective h)]
    dsimp only [E]
    simp_rw [tupleCubeEmbedding_weight S hmem]
    exact sum_coe_sort S (fun t : PrimeTriple => 1/((tupleList t).prod : ℝ))
  rw [he] at hsub
  exact hsub.trans (by
    rw [show (∑ t : Fin 3 → primeSlabPrimes R, primeSlabWeight R t) =
      (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ))^3 from by
        simpa only [primeSlabWeight, Fintype.card_fin] using primeSlab_product_mass (α := Fin 3) R]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hmass _)

theorem finiteErrorMass_le {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 6)
    (hmass : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (∑ q ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d), 1/(q:ℝ)) ≤ 5) :
    finiteErrorMass N δ Δ V p j ≤
      5^3 / (wuLocalExponent k δ / 10) *
        ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hinner (d : ℕ) (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
      (∑ t ∈ legalPrimeTriples N δ p j d, ((N:ℝ)/tupleProduct d t)/log t.2.1) ≤
      ((N:ℝ)/d)/(η*log N) * 5^3 := by
    have hrec := tuple_reciprocal_le (legalPrimeTriples N δ p j d)
      (fun t ht => actual_tuple_cube (by omega) hδ hδhi hb p hp hs hd (mem_filter.mp ht).1)
      (hmass d hd)
    calc
      _ ≤ ∑ t ∈ legalPrimeTriples N δ p j d,
          (((N:ℝ)/d)/(η*log N)) * (1/((tupleList t).prod : ℝ)) := by
        apply sum_le_sum
        intro t ht
        have hp' := HighNonunit.mother_window_lower (by omega) hδ hδhi hb p hp hd
          (mem_primeTriples.mp (mem_filter.mp ht).1).2.1
        have hy := log_le_log (rpow_pos_of_pos (by positivity : (0:ℝ) < N) η) hp'.2
        rw [log_rpow (by positivity : (0:ℝ) < N)] at hy
        have heq : ((N:ℝ)/tupleProduct d t)/log t.2.1 =
            ((N:ℝ)/d) * (1/((tupleList t).prod : ℝ)) / log t.2.1 := by
          simp only [tupleProduct_literal, Nat.cast_mul]
          ring
        rw [heq]
        calc
          _ ≤ ((N:ℝ)/d) * (1/((tupleList t).prod : ℝ)) / (η*log N) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hη hlogN) hy
          _ = _ := by ring
      _ = (((N:ℝ)/d)/(η*log N)) *
          (∑ t ∈ legalPrimeTriples N δ p j d, 1/((tupleList t).prod : ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
  unfold finiteErrorMass boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      (((N:ℝ)/d)/(η*log N) * 5^3) :=
      mul_le_mul_of_nonneg_left (hinner d hd) (Nat.cast_nonneg _)
    _ = _ := by dsimp only [η]; ring

theorem finiteErrorMass_six_payment (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 6, finiteErrorMass N δ Δ V p j ≤
        5^3/(wuLocalExponent k δ/10) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 6, finiteErrorMass N δ Δ V p j) ≤
        (6*5^3)/(wuLocalExponent k δ/10) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hm⟩ := HighNonunit.source_cube_mass k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp hs
  have hj := fun j => finiteErrorMass_le (hT.trans hN) hδ hδhi hb p hp hs j
    (hm N hN i Δ V hb)
  refine ⟨hj,?_⟩
  have hh := sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hj j)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_div_assoc, mul_assoc] using hh

theorem rough_mass_six_finite_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 6, (LowerTripleGrouped.roughFamily N δ Δ V p j).mass ≤
        unitMass N δ Δ V p j + finiteBuchstabMain N δ Δ V p j +
          ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 6, (LowerTripleGrouped.roughFamily N δ Δ V p j).mass) ≤
        (∑ j : Fin 6, unitMass N δ Δ V p j) +
        (∑ j : Fin 6, finiteBuchstabMain N δ Δ V p j) +
          ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let C : ℝ := (6*5^3)/(wuLocalExponent k δ/10)
  have hC : 0 < C := div_pos (by positivity)
    (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num))
  obtain ⟨T0,hT0,h0⟩ := rough_mass_finite_buchstab k hδ hδhi (div_pos hε hC)
  obtain ⟨T1,_,h1⟩ := rough_mass_six_finite_buchstab k hδ hδhi (div_pos hε hC)
  obtain ⟨T2,_,h2⟩ := finiteErrorMass_six_payment k hδ hδhi
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp hs
  have hN0 := (le_max_left T0 _).trans hN
  have hN12 := (le_max_right T0 _).trans hN
  have he := h2 N ((le_max_right T1 T2).trans hN12) i Δ V hb p hp hs
  let X := ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)
  have hX : 0 ≤ X := by
    dsimp only [X, boxConvolutionReciprocalMass]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (log_pos (by exact_mod_cast (show 1 < N by have := hT0.trans hN0; omega))).le)
      (sum_nonneg (fun _ _ => by positivity))
  have hsingle : ∀ j : Fin 6, finiteErrorMass N δ Δ V p j ≤ C * X := by
    intro j
    refine (he.1 j).trans ?_
    change (5^3/(wuLocalExponent k δ/10))*((N:ℝ)/log N)*_ ≤ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hX
    dsimp only [C]
    exact div_le_div_of_nonneg_right (by norm_num)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)).le
  have cancel : (ε/C) * (C*X) = ε*X := by field_simp
  have pay (E : ℝ) (hE : E ≤ C*X) : (ε/C)*E ≤ ε*X := by
    simpa only [cancel] using mul_le_mul_of_nonneg_left hE (div_pos hε hC).le
  constructor
  · intro j
    apply (h0 N hN0 i Δ V hb p hp j).trans
    apply add_le_add le_rfl
    simpa only [X, mul_assoc] using pay _ (hsingle j)
  · apply (h1 N ((le_max_left T1 T2).trans hN12) i Δ V hb p hp).trans
    apply add_le_add le_rfl
    simpa only [X, mul_assoc] using
      (pay _ (by simpa only [C, X, mul_assoc] using he.2))

end Wu2008DoubleSieve.LowerTripleGroupedFinite

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleExceptionPayment

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset Real Filter

open scoped Classical

theorem source_squareRawMass_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      (sourceFamily N δ Δ V p j).squareRawMass ((N : ℝ)^(wuLocalExponent k δ/10)) ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+2)
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  obtain ⟨T0,hT04,hT0⟩ := source_squareRawMass_bound k hδ hδhi
  obtain ⟨T1,_,hT1⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε
    (show 0 < 4*F by positivity) hη
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 0 (show (0 : ℝ) < 2 by norm_num) hη)
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3,hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let T := max T0 (max T1 (max T2 T3))
  refine ⟨T,hT04.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j
  have hN0 : T0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : T2 ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  let Y := (N : ℝ)^η
  have hY : 2 ≤ Y := by simpa only [pow_zero, mul_one] using hT2 N hN2
  have hY0 : 0 < Y := by linarith
  have hYm : 0 < Y-1 := by linarith
  have hlog1 := hT3 N hN3
  have h0 := hT0 N hN0 i Δ V hb p hp j Y hY
  have hd : 1/(Y-1) ≤ 2/Y := by
    apply (div_le_div_iff₀ hYm hY0).mpr
    linarith
  change (sourceFamily N δ Δ V p j).squareRawMass Y ≤ _
  calc
    _ ≤ F*N*(1+log N)/(Y-1) := h0
    _ = (F*N*(1+log N))*(1/(Y-1)) := by ring
    _ ≤ (F*N*(1+log N))*(2/Y) := by
      apply mul_le_mul_of_nonneg_left hd
      have : 0 ≤ log (N : ℝ) := by linarith
      positivity
    _ ≤ (F*N*(2*log N))*(2/Y) := by
      gcongr
      linarith
    _ = (4*F)*N*log N^1/(N : ℝ)^η := by dsimp only [Y]; ring
    _ ≤ _ := hT1 N hN1 i Δ V hb

theorem source_squareRawMass_six_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).squareRawMass
        ((N : ℝ)^(wuLocalExponent k δ/10))) ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hm⟩ := source_squareRawMass_payment k hδ hδhi
    (show 0 < ε/6 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  calc
    _ ≤ ∑ _j : Fin 6, ε/6 * boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ V) := sum_le_sum (fun j _ => hm N hN i Δ V hb p hp j)
    _ = _ := by simp; ring

theorem source_bad_primeMass_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      (sourceFamily N δ Δ V p j).noncoprimePart.primeMass ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let C := (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) / log 2
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T1,hT1,hm⟩ := source_bad_primeMass_log_uniform k hδ hδhi
  obtain ⟨T2,_,ha⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε hC
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNpos : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by have := hT1.trans hN1; omega)
  apply (hm N hN1 i Δ V hb p hp j).trans
  have hpay := ha N hN2 i Δ V hb
  have hid : C * N * log N ^ 1 / (N : ℝ) ^ (1 : ℝ) =
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) * log N / log 2 := by
    rw [rpow_one, pow_one]
    dsimp [C]
    field_simp
  rw [hid] at hpay
  exact hpay

theorem source_bad_primeMass_six_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).noncoprimePart.primeMass) ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let C := 6 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) / log 2
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T1,hT1,hm⟩ := source_bad_primeMass_six_log_uniform k hδ hδhi
  obtain ⟨T2,_,ha⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε hC
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNpos : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by have := hT1.trans hN1; omega)
  apply (hm N hN1 i Δ V hb p hp).trans
  have hpay := ha N hN2 i Δ V hb
  have hid : C * N * log N ^ 1 / (N : ℝ) ^ (1 : ℝ) =
      6 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) * log N / log 2 := by
    rw [rpow_one, pow_one]
    dsimp [C]
    field_simp
  rw [hid] at hpay
  exact hpay

theorem source_primeMass_le_rough_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).primeMass +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := source_primeMass_rough_square_bad k hδ hδhi
  obtain ⟨T1,_,h1⟩ := source_squareRawMass_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  obtain ⟨T2,_,h2⟩ := source_bad_primeMass_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j
  have hN0 := (le_max_left T0 (max T1 T2)).trans hN
  have hN12 := (le_max_right T0 (max T1 T2)).trans hN
  have ha := h0 N hN0 i Δ V hb p hp j
  have hs := h1 N ((le_max_left T1 T2).trans hN12) i Δ V hb p hp j
  have hb' := h2 N ((le_max_right T1 T2).trans hN12) i Δ V hb p hp j
  linarith

theorem source_primeMass_six_le_rough_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 6, (roughFamily N δ Δ V p j).primeMass) +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := source_prime_six_le_rough_square_bad k hδ hδhi
  obtain ⟨T1,_,h1⟩ := source_squareRawMass_six_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  obtain ⟨T2,_,h2⟩ := source_bad_primeMass_six_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have hN0 := (le_max_left T0 (max T1 T2)).trans hN
  have hN12 := (le_max_right T0 (max T1 T2)).trans hN
  have ha := h0 N hN0 i Δ V hb p hp
  have hs := h1 N ((le_max_left T1 T2).trans hN12) i Δ V hb p hp
  have hb' := h2 N ((le_max_right T1 T2).trans hN12) i Δ V hb p hp
  linarith

theorem source_prime_purification (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∀ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).primeMass +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 6, (roughFamily N δ Δ V p j).primeMass) +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1,hT1,h1⟩ := source_primeMass_le_rough_payment k hδ hδhi hε
  obtain ⟨T2,_,h2⟩ := source_primeMass_six_le_rough_payment k hδ hδhi hε
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  exact ⟨h1 N ((le_max_left _ _).trans hN) i Δ V hb p hp,
    h2 N ((le_max_right _ _).trans hN) i Δ V hb p hp⟩

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleUnitPrimeFinite

namespace Wu2008DoubleSieve.LowerTripleGroupedUnit

open Finset LiLiuPrereqBuchstab LowerTripleGroupedFinite

open scoped Classical

abbrev Pair := ℕ × ℕ

noncomputable def pairs (N : ℕ) (a f : ℝ) (pre : ℕ → ℕ → Prop) : Finset Pair :=
  ((primeWindow N a f).product (primeWindow N a f)).filter fun x => x.1 < x.2 ∧ pre x.1 x.2

theorem mem_pairs {N : ℕ} {a f : ℝ} {pre : ℕ → ℕ → Prop} {x : Pair} :
    x ∈ pairs N a f pre ↔ x.1 ∈ primeWindow N a f ∧
      x.2 ∈ primeWindow N a f ∧ x.1 < x.2 ∧ pre x.1 x.2 := by
  simp only [pairs, mem_filter, Finset.product_eq_sprod, mem_product]
  tauto

def denominator (d : ℕ) (x : Pair) : ℕ := d*x.1*x.2

noncomputable def upper (N d : ℕ) (hi : ℝ) (x : Pair) : ℝ :=
  min hi ((N : ℝ)/denominator d x)

theorem denominator_pos {N d : ℕ} {a f : ℝ} {pre : ℕ → ℕ → Prop} {x : Pair}
    (hd : 0 < d) (hx : x ∈ pairs N a f pre) : 0 < denominator d x := by
  obtain ⟨hp,hq,_,_⟩ := mem_pairs.mp hx
  exact Nat.mul_pos (Nat.mul_pos hd (mem_primeWindow.mp hp).1.pos) (mem_primeWindow.mp hq).1.pos

noncomputable def actualPairs (N : ℕ) (δ : ℝ) (P : SecondFunctionalParameters)
    (j : Fin 6) (d : ℕ) : Finset Pair :=
  pairs N (wuLocalCutoff N δ d P.S) (wuLocalCutoff N δ d P.s)
    (LowerTripleGrouped.actualPre N δ P j d)

noncomputable def actualUpper (N : ℕ) (δ : ℝ) (P : SecondFunctionalParameters)
    (j : Fin 6) (d : ℕ) (x : Pair) : ℝ :=
  upper N d (LowerTripleGrouped.actualBands N δ P j d).2.2.2.2.2 x

end Wu2008DoubleSieve.LowerTripleGroupedUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleUnitPrimePayment

namespace Wu2008DoubleSieve.LowerTripleGroupedUnit

open Finset Real LiLiuPrereqBuchstab LowerTripleGroupedFinite

open scoped Classical

theorem actualPairs_subset_slab {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) (j : Fin 6) :
    actualPairs N δ p j d ⊆
      (primeSlabPrimes ((N:ℝ)^(1/2-δ)/d)).product
        (primeSlabPrimes ((N:ℝ)^(1/2-δ)/d)) := by
  let R := (N:ℝ)^(1/2-δ)/d
  have hR := (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.1
  have hS : 0 < p.S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (hp.one_le_s.trans (hp.s_le_kappa3.trans (hp.kappa3_lt_kappa2.le.trans
      (hp.kappa2_lt_kappa1.le.trans hp.kappa1_le_S))))
  have hlo : R^(1/10:ℝ) ≤ wuLocalCutoff N δ d p.S :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le hS hp.S_le_ten)
  have hhi : wuLocalCutoff N δ d p.s ≤ R^(1/2:ℝ) :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le (by norm_num) hs)
  have hw (r : ℕ) (hr : r ∈ primeWindow N (wuLocalCutoff N δ d p.S)
      (wuLocalCutoff N δ d p.s)) : r ∈ primeSlabPrimes R := by
    have hh := mem_primeWindow.mp hr
    exact (mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mpr
      ⟨hh.1,hlo.trans hh.2.2.1,hh.2.2.2.le.trans hhi⟩
  intro x hx
  obtain ⟨hx1,hx2,_,_⟩ := mem_pairs.mp hx
  exact mem_product.mpr ⟨hw _ hx1,hw _ hx2⟩

theorem pair_reciprocal_le {R : ℝ} (S : Finset Pair)
    (hsub : S ⊆ (primeSlabPrimes R).product (primeSlabPrimes R))
    (hmass : (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ)) ≤ 5) :
    (∑ x ∈ S, 1/((x.1:ℝ)*x.2)) ≤ 5^2 := by
  calc
    _ ≤ ∑ x ∈ (primeSlabPrimes R).product (primeSlabPrimes R),
        1/((x.1:ℝ)*x.2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ))^2 := by
      rw [Finset.product_eq_sprod, sum_product, pow_two, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      simp only [one_div_mul_one_div]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hmass _

end Wu2008DoubleSieve.LowerTripleGroupedUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleRoughDensity

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset Real

open scoped Classical

theorem source_rough_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).mass * A + ε*Θ) ∧
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 6, (roughFamily N δ Δ V p j).mass) * A + ε*Θ := by
  obtain ⟨T0,hT0,hpuri⟩ := source_prime_purification k hδ hδhi (half_pos hε)
  obtain ⟨T1,_,hsingle⟩ := source_restricted_prime_density k hδ hδhi hρ (half_pos hε)
  obtain ⟨T2,_,hsix⟩ := source_restricted_prime_six_density k hδ hδhi hρ (half_pos hε)
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp
  have hN0 := (le_max_left T0 _).trans hN
  have hN12 := (le_max_right T0 _).trans hN
  have hu := hpuri N hN0 i Δ V hb p hp
  constructor
  · intro j
    have hd := hsingle N ((le_max_left T1 T2).trans hN12) hn i Δ V hb p hp j profileRough
    have hj := hu.1 j
    change (roughFamily N δ Δ V p j).primeMass ≤ _ at hd
    simp only [roughFamily] at hj hd ⊢
    linarith
  · have hd := hsix N ((le_max_right T1 T2).trans hN12) hn i Δ V hb p hp (fun _ => profileRough)
    have hj := hu.2
    change (∑ j : Fin 6, (roughFamily N δ Δ V p j).primeMass) ≤ _ at hd
    simp only [roughFamily] at hj hd ⊢
    linarith

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleFiniteDensity

namespace Wu2008DoubleSieve.LowerTripleGrouped

open LowerTripleGroupedFinite

open Finset Real

open scoped Classical

theorem source_six_finite_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass ≤
        (unitMass N δ Δ V p j + finiteBuchstabMain N δ Δ V p j) * A + ε*Θ) ∧
      (∑ j : Fin 6, (sourceFamily N δ Δ V p j).primeMass) ≤
        ((∑ j : Fin 6, unitMass N δ Δ V p j) +
          (∑ j : Fin 6, finiteBuchstabMain N δ Δ V p j)) * A + ε*Θ := by
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 < A := mul_pos (mul_pos (by linarith)
    (by positivity)) (div_pos (by norm_num) (by linarith))
  obtain ⟨T0,hT0,h0⟩ := source_rough_density k hδ hδhi hρ (half_pos hε)
  obtain ⟨T1,_,h1⟩ := rough_mass_six_finite_paid k hδ hδhi (div_pos hε hA)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hN4 := hT0.trans ((le_max_left T0 T1).trans hN)
  have hC : 0 ≤ wuSingularSeries N / log N := div_nonneg
    (wuSingularSeries_pos N (by omega)).le
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have ha := h0 N ((le_max_left _ _).trans hN) hn i Δ V hb p hp
  have hraw := h1 N ((le_max_right _ _).trans hN) i Δ V hb p hp hs
  have hc := mul_le_mul_of_nonneg_left
    (HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb) hε.le
  have hcancel : (ε/A) * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) *
      (A * (wuSingularSeries N/log N)) =
      ε * (wuSingularSeries N/log N * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by
    field_simp
  have join (x r b : ℝ)
      (hx : x ≤ r * (A * wuSingularSeries N/log N) +
        (ε/2)*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V))
      (hr : r ≤ b + (ε/A)*((N:ℝ)/log N)*
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :
      x ≤ b * (A * wuSingularSeries N/log N) +
        ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    have hh := mul_le_mul_of_nonneg_right hr (mul_nonneg hA.le hC)
    simp only [add_mul] at hh
    rw [hcancel] at hh
    rw [mul_div_assoc] at hx ⊢
    linarith
  exact ⟨fun j => join _ _ _ (ha.1 j) (hraw.1 j), join _ _ _ ha.2 hraw.2⟩

end Wu2008DoubleSieve.LowerTripleGrouped

end
