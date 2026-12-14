import Conjectures.Erdos.ProgressionsPort.G0120
import Conjectures.Erdos.ProgressionsPort.G0134
import Conjectures.Erdos.ProgressionsPort.G0135

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.PreparedModularGeneralDetectorNativeBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def generalDetectorCoefficientCost (m dim : ℕ) : ℕ :=
  ∑ j : Fin m, Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1))

noncomputable def preparedModularGeneralDetectorResources {α : Type*} [Semiring α]
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) (P L : α) :
    PreparedModularCanonicalDetectorResources α :=
  let Q : α := (P + K.Cperiod) ^ K.Cperiod
  let v : α := P + 8
  let w : α := P + 1
  let Dg : α := 2 * P + K.m * P + (layerTailDegree K.m + 1 : ℕ) + K.m + comparisonProfileBound + 8
  let Pproj : α := 4 * (L + 8) ^ 2
  let coverLog : α := (Pproj + (dim + 2 : ℕ) + K.Acover) ^ K.Acover
  let Pmass : α := (Pproj + K.Asample) ^ K.Asample
  let Vlog : α := L ^ 2 * ((layerTailDegree K.m + 1 : ℕ) * L + 1)
  let Nlog : α := (K.m * 2 ^ dim : ℕ) * (P + 8) * (1 + 4 * P)
  let Pbox : α := 2 * P ^ 2 + 8
  let Banalytic : α := Dg + 4 * P + 32
  let baseAmbient : α := Pproj + coverLog + Vlog + Nlog + Q + (layerTailDegree K.m + 1 : ℕ) * L + 3 * P + comparisonProfileBound + (2 ^ dim : ℕ) + 32
  let tq : α := dim + Q + (P + 1) + 1
  let pq : α := K.Cgrid + (dim + 1 : ℕ) * Q + (P + 1) + 4
  let gridlog : α := slicedGridGeometryLog Dg v w tq + pq
  let Fpref : α := (P + K.Cpref) ^ K.Cpref
  let sumlog : α := Pbox + P + Vlog + Nlog + Q + P
  let idealQ : α := dim + P * sumlog + (P + comparisonProfileBound + (P + 1) * sumlog) + sumlog + 1
  let ambient : α := affineAmbientPrimitiveBudget baseAmbient idealQ
  let Psample : α := Pmass + ambient + Pproj + 2 * P +
    generalDetectorCoefficientCost K.m dim + (P + (K.m + dim + 2 : ℕ)) ^ (K.m + dim + 2) + 8
  let Pside : α := Psample + Pproj + Pmass + 2 * L
  let Pnative : α := Dg + gridlog + v + Fpref + 6 * P + Banalytic
  let nativeBudget : α := ((Pnative + K.Cnative) ^ K.Cnative + K.Anorm) ^ K.Anorm
  let E : α := 3 * P + nativeBudget + 30
  let full : α := 4 * (L + 8) ^ 2
  let required : α := (Psample + K.Apert) ^ K.Apert + (Pmass + K.AmassWindow) ^ K.AmassWindow + (Pproj + K.Aproj) ^ K.Aproj + (Pside + K.Aside) ^ K.Aside + (full + E + K.Amarginal) ^ K.Amarginal
  { Q, v, w, Dg, Pproj, coverLog, Pmass, Vlog, Nlog, Pbox, Banalytic, baseAmbient, tq, pq, gridlog, Fpref, sumlog, idealQ, ambient, Psample, Pside, Pnative, nativeBudget, E, full, required }

private theorem generalResources_map {α β : Type*} [Semiring α] [Semiring β]
    (f : α →+* β) (K : PreparedModularCanonicalDetectorResourceConstants)
    (dim : ℕ) (P L : α) :
    (preparedModularGeneralDetectorResources K dim P L).map f =
      preparedModularGeneralDetectorResources K dim (f P) (f L) := by
  simp [preparedModularGeneralDetectorResources,
    PreparedModularCanonicalDetectorResources.map, slicedGridGeometryLog,
    affineAmbientPrimitiveBudget, affineAmbientMassLog, map_ofNat]

private theorem generalResources_total_map {α β : Type*} [Semiring α] [Semiring β]
    (f : α →+* β) (r : PreparedModularCanonicalDetectorResources α) :
    (r.map f).total = f r.total := by
  simp [PreparedModularCanonicalDetectorResources.total,
    PreparedModularCanonicalDetectorResources.toList,
    PreparedModularCanonicalDetectorResources.map]

private theorem generalResources_bounds_of_list
    {r : PreparedModularCanonicalDetectorResources ℝ} {budget : ℝ}
    (h : ∀ x ∈ r.toList, x ∈ Set.Icc 0 budget) : r.Bounds budget := by
  constructor <;> apply h <;>
    simp only [PreparedModularCanonicalDetectorResources.toList, List.mem_cons] <;> tauto

private theorem natMv_eval_nonneg {ι : Type*} (p : MvPolynomial ι ℕ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
  induction p using MvPolynomial.induction_on with
  | C n => simp only [MvPolynomial.eval₂_C]; exact Nat.cast_nonneg _
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using add_nonneg hp hq
  | mul_X p i hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using mul_nonneg hp (hx i)

private theorem natMv_eval_mono {ι : Type*} (p : MvPolynomial ι ℕ)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    p.eval₂ (Nat.castRingHom ℝ) x ≤ p.eval₂ (Nat.castRingHom ℝ) y := by
  have hy (i) : 0 ≤ y i := (hx i).trans (hxy i)
  induction p using MvPolynomial.induction_on with
  | C n => simp only [MvPolynomial.eval₂_C, le_refl]
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using add_le_add hp hq
  | mul_X p i hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
      mul_le_mul hp (hxy i) (hx i) (natMv_eval_nonneg p hy)

theorem exists_preparedModularGeneralDetector_resource_budget
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P L : ℝ}, 0 ≤ P → P ≤ L →
      let resources := preparedModularGeneralDetectorResources K dim P L
      resources.Bounds ((P + L + C) ^ C) ∧ resources.total ≤ (P + L + C) ^ C := by
  let diagonal := preparedModularGeneralDetectorResources K dim
    (Polynomial.X : Polynomial ℕ) Polynomial.X
  let bivariate := preparedModularGeneralDetectorResources K dim
    (MvPolynomial.X false : MvPolynomial Bool ℕ) (MvPolynomial.X true)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget diagonal.total
  refine ⟨C, hC, ?_⟩
  intro P L hP hPL resources
  have hL : 0 ≤ L := hP.trans hPL
  let values : Bool → ℝ := fun b => if b then L else P
  let ev : MvPolynomial Bool ℕ →+* ℝ := MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) values
  let evSum : MvPolynomial Bool ℕ →+* ℝ := MvPolynomial.eval₂Hom (Nat.castRingHom ℝ) (fun _ => P + L)
  let evDiag : Polynomial ℕ →+* ℝ := Polynomial.eval₂RingHom (Nat.castRingHom ℝ) (P + L)
  have hmap : bivariate.map ev = resources := by
    simpa [bivariate, resources, ev, values] using
      generalResources_map ev K dim (MvPolynomial.X false) (MvPolynomial.X true)
  have hmapSum : bivariate.map evSum = preparedModularGeneralDetectorResources K dim (P + L) (P + L) := by
    simpa [bivariate, evSum] using
      generalResources_map evSum K dim (MvPolynomial.X false) (MvPolynomial.X true)
  have hmapDiag : diagonal.map evDiag = preparedModularGeneralDetectorResources K dim (P + L) (P + L) := by
    simpa [diagonal, evDiag] using generalResources_map evDiag K dim Polynomial.X Polynomial.X
  have hvalues (i) : 0 ≤ values i := by cases i <;> assumption
  have hdom (i) : values i ≤ P + L := by cases i <;> dsimp [values] <;> linarith
  have hmono : resources.total ≤ (preparedModularGeneralDetectorResources K dim (P + L) (P + L)).total := by
    rw [← hmap, ← hmapSum, generalResources_total_map, generalResources_total_map]
    exact natMv_eval_mono bivariate.total hvalues hdom
  have htotal : resources.total ≤ (P + L + C) ^ C := by
    apply hmono.trans
    rw [← hmapDiag, generalResources_total_map]
    exact hbound (P + L) (add_nonneg hP hL)
  have hnonneg : ∀ x ∈ resources.toList, 0 ≤ x := by
    rw [← hmap]
    change ∀ x ∈ bivariate.toList.map ev, 0 ≤ x
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact natMv_eval_nonneg q hvalues
  refine ⟨generalResources_bounds_of_list ?_, htotal⟩
  intro x hx
  exact ⟨hnonneg x hx, (List.single_le_sum hnonneg x hx).trans htotal⟩

theorem preparedModularGeneralDetectorResources_nativeBudget_eq
    {α : Type*} [Semiring α] (K : PreparedModularCanonicalDetectorResourceConstants)
    (dim : ℕ) (P L L' : α) :
    (preparedModularGeneralDetectorResources K dim P L).nativeBudget =
      (preparedModularGeneralDetectorResources K dim P L').nativeBudget := rfl

theorem preparedModularGeneralDetectorResources_early_fields_eq
    {α : Type*} [Semiring α] (K : PreparedModularCanonicalDetectorResourceConstants)
    (dim : ℕ) (P L L' : α) :
    let r := preparedModularGeneralDetectorResources K dim P L
    let r' := preparedModularGeneralDetectorResources K dim P L'
    r.Nlog = r'.Nlog ∧ r.gridlog = r'.gridlog ∧ r.Pnative = r'.Pnative ∧ r.E = r'.E :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem generalDetectorCoefficientCost_single (m dim : ℕ) (j : Fin m) :
    Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) ≤
      generalDetectorCoefficientCost m dim := by
  exact Finset.single_le_sum (f := fun j : Fin m =>
    Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem preparedModularGeneralDetectorResources_primitive_domination
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ)
    {P L : ℝ} (hP : 0 ≤ P) (hPL : P ≤ L) :
    let r := preparedModularGeneralDetectorResources K dim P L
    P ≤ r.v ∧ P ≤ r.Dg ∧ P ≤ r.Pnative ∧
    (generalDetectorCoefficientCost K.m dim : ℝ) ≤ r.Psample ∧
    r.Pmass ≤ r.Psample ∧ r.ambient ≤ r.Psample ∧ r.Pproj ≤ r.Psample ∧
    r.Psample ≤ r.Pside ∧ L ≤ r.Pside ∧
    ∀ j : Fin K.m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ) ≤
      Real.exp r.Psample := by
  intro r
  have hL := hP.trans hPL
  have h := ((Classical.choose_spec
    (exists_preparedModularGeneralDetector_resource_budget K dim)).2 hP hPL).1
  have hv : P ≤ r.v := by change P ≤ P + 8; linarith
  have hD : P ≤ r.Dg := by
    have hrest : 0 ≤ (K.m : ℝ) * P + (layerTailDegree K.m + 1 : ℕ) +
        K.m + comparisonProfileBound + 8 := by positivity
    change P ≤ 2 * P + K.m * P + (layerTailDegree K.m + 1 : ℕ) + K.m + comparisonProfileBound + 8
    linarith only [hP, hrest]
  have hN : P ≤ r.Pnative := by
    change P ≤ r.Dg + r.gridlog + r.v + r.Fpref + 6 * P + r.Banalytic
    linarith only [hv, h.Dg.1, h.gridlog.1, h.Fpref.1, h.Banalytic.1, hP]
  have hpow : 0 ≤ (P + (K.m + dim + 2 : ℕ)) ^ (K.m + dim + 2) := by positivity
  have hcost0 : (0 : ℝ) ≤ generalDetectorCoefficientCost K.m dim := Nat.cast_nonneg _
  have hsample : r.Psample = r.Pmass + r.ambient + r.Pproj + 2 * P +
      generalDetectorCoefficientCost K.m dim + (P + (K.m + dim + 2 : ℕ)) ^ (K.m + dim + 2) + 8 := rfl
  have hcost : (generalDetectorCoefficientCost K.m dim : ℝ) ≤ r.Psample := by
    linarith only [hsample, h.Pmass.1, h.ambient.1, h.Pproj.1, hP, hpow]
  have hside : r.Pside = r.Psample + r.Pproj + r.Pmass + 2 * L := rfl
  refine ⟨hv, hD, hN, hcost, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hsample, h.ambient.1, h.Pproj.1, hP, hcost0, hpow]
  · linarith only [hsample, h.Pmass.1, h.Pproj.1, hP, hcost0, hpow]
  · linarith only [hsample, h.Pmass.1, h.ambient.1, hP, hcost0, hpow]
  · linarith only [hside, h.Pproj.1, h.Pmass.1, hL]
  · linarith only [hside, h.Psample.1, h.Pproj.1, h.Pmass.1, hL]
  · intro j
    exact (Nat.cast_le.mpr (generalDetectorCoefficientCost_single K.m dim j)).trans
      (hcost.trans (by linarith only [Real.add_one_le_exp r.Psample]))

theorem exists_preparedModularGeneralDetector_early_native_budget
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P : ℝ}, 0 ≤ P → ∀ L : ℝ,
      let r := preparedModularGeneralDetectorResources K dim P L
      r.Pnative ∈ Set.Icc 0 ((2 * P + C) ^ C) ∧
      r.nativeBudget ∈ Set.Icc 0 ((2 * P + C) ^ C) ∧
      r.E ∈ Set.Icc 0 ((2 * P + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedModularGeneralDetector_resource_budget K dim
  refine ⟨C, hC, ?_⟩
  intro P hP L r
  have h := (hbound (P := P) (L := P) hP le_rfl).1
  change (preparedModularGeneralDetectorResources K dim P P).Pnative ∈ _ ∧
    (preparedModularGeneralDetectorResources K dim P P).nativeBudget ∈ _ ∧
    (preparedModularGeneralDetectorResources K dim P P).E ∈ _
  simpa only [two_mul] using And.intro h.Pnative (And.intro h.nativeBudget h.E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

private theorem generalResource_nonneg
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ)
    {P L : ℝ} (hP : 0 ≤ P) (hPL : P ≤ L) :
    ∃ budget : ℝ, (preparedModularGeneralDetectorResources K dim P L).Bounds budget := by
  obtain ⟨C, _, hbound⟩ := exists_preparedModularGeneralDetector_resource_budget K dim
  exact ⟨(P + L + C) ^ C, (hbound hP hPL).1⟩

private theorem prepared_slicedGridGeometryLog_mono
    {D v w t D' v' w' t' : ℝ} (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hDD : D ≤ D') (hvv : v ≤ v') (hww : w ≤ w') (htt : t ≤ t') :
    slicedGridGeometryLog D v w t ≤ slicedGridGeometryLog D' v' w' t' := by
  have hD' : 0 ≤ D' := hD.trans hDD
  unfold slicedGridGeometryLog
  gcongr

private theorem prepared_affineAmbientPrimitiveBudget_mono
    {base Q base' Q' : ℝ} (hb : 0 ≤ base) (hQ : 0 ≤ Q)
    (hbb : base ≤ base') (hQQ : Q ≤ Q') :
    affineAmbientPrimitiveBudget base Q ≤ affineAmbientPrimitiveBudget base' Q' := by
  have hb' : 0 ≤ base' := hb.trans hbb
  have hQ' : 0 ≤ Q' := hQ.trans hQQ
  dsimp only [affineAmbientPrimitiveBudget, affineAmbientMassLog]
  gcongr

theorem preparedModularGeneralDetector_ideal_site_bound
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L : ℝ} (hP : 0 ≤ P)
    {outputs : ℕ} (hout : (outputs : ℝ) ≤ P) {sumlog : ℝ}
    (hsum : sumlog ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).sumlog) :
    idealSiteLogBudget outputs dim sumlog ∈
      Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).idealQ := by
  let r := preparedModularGeneralDetectorResources K dim P L
  have hprofile : (probabilityProfileLipschitz : ℝ) ≤ comparisonProfileBound :=
    (Nat.le_ceil _).trans (by unfold comparisonProfileBound; push_cast; linarith)
  refine ⟨(idealSiteLogBudget_bounds outputs dim hsum.1).1, ?_⟩
  change idealSiteLogBudget outputs dim sumlog ≤
    (dim : ℝ) + P * r.sumlog + (P + comparisonProfileBound + (P + 1) * r.sumlog) + r.sumlog + 1
  unfold idealSiteLogBudget affineProfileLogBound
  have hs0 := hsum.1
  have hs1 := hsum.2
  gcongr

theorem preparedModularGeneralDetector_ambient_bound
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L : ℝ} (hP : 0 ≤ P)
    {outputs : ℕ} (hout : (outputs : ℝ) ≤ P)
    {box Prho volume normalizer mask target base : ℝ}
    (hbox : box ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).Pbox)
    (hPrho : Prho ∈ Set.Icc 0 P)
    (hvolume : volume ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).Vlog)
    (hnormalizer : normalizer ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).Nlog)
    (hmask : mask ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).Q)
    (htarget : target ∈ Set.Icc 0 P)
    (hbase : base ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).baseAmbient) :
    let site := idealSiteLogBudget outputs dim (box + Prho + volume + normalizer + mask + target)
    site ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).idealQ ∧
    affineAmbientPrimitiveBudget base site ∈
      Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).ambient := by
  intro site
  have hsum : box + Prho + volume + normalizer + mask + target ∈
      Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).sumlog := by
    constructor
    · linarith only [hbox.1, hPrho.1, hvolume.1, hnormalizer.1, hmask.1, htarget.1]
    · exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hbox.2 hPrho.2)
        hvolume.2) hnormalizer.2) hmask.2) htarget.2
  have hsite := preparedModularGeneralDetector_ideal_site_bound K dim hP hout hsum
  refine ⟨hsite, ⟨?_, ?_⟩⟩
  · have hb := hbase.1
    have hq := hsite.1
    dsimp only [affineAmbientPrimitiveBudget, affineAmbientMassLog]
    positivity
  · exact prepared_affineAmbientPrimitiveBudget_mono hbase.1 hsite.1 hbase.2 hsite.2

theorem preparedModularGeneralDetector_grid_bound
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L pDetect qlog : ℝ}
    (hP : 0 ≤ P) (hPL : P ≤ L) (hp : pDetect ∈ Set.Icc 0 P)
    (hq : qlog ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).Q) :
    let r := preparedModularGeneralDetectorResources K dim P L
    let tg := (dim : ℝ) + qlog + (pDetect + 1) + 1
    let pg := (K.Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (pDetect + 1) + 4
    slicedGridGeometryLog r.Dg r.v (pDetect + 1) tg + pg ∈ Set.Icc 0 r.gridlog := by
  intro r tg pg
  obtain ⟨_, h⟩ := generalResource_nonneg K dim hP hPL
  have ht : tg ∈ Set.Icc 0 r.tq := by
    change 0 ≤ (dim : ℝ) + qlog + (pDetect + 1) + 1 ∧
      (dim : ℝ) + qlog + (pDetect + 1) + 1 ≤ (dim : ℝ) + r.Q + (P + 1) + 1
    constructor <;> linarith only [hq.1, hq.2, hp.1, hp.2, Nat.cast_nonneg (α := ℝ) dim]
  have hg : pg ∈ Set.Icc 0 r.pq := by
    change 0 ≤ (K.Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (pDetect + 1) + 4 ∧
      (K.Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (pDetect + 1) + 4 ≤ K.Cgrid + ((dim + 1 : ℕ) : ℝ) * r.Q + (P + 1) + 4
    have hq0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (dim + 1)) hq.1
    have hq1 := mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg (α := ℝ) (dim + 1))
    constructor <;> linarith only [hq0, hq1, hp.1, hp.2, Nat.cast_nonneg (α := ℝ) K.Cgrid]
  have hw : 0 ≤ pDetect + 1 := by linarith only [hp.1]
  constructor
  · have hD := h.Dg.1
    have hv := h.v.1
    have ht0 := ht.1
    have hg0 := hg.1
    unfold slicedGridGeometryLog
    positivity
  · exact add_le_add
      (prepared_slicedGridGeometryLog_mono h.Dg.1 h.v.1 hw ht.1 le_rfl le_rfl
        (by change pDetect + 1 ≤ P + 1; linarith only [hp.2]) ht.2) hg.2

theorem preparedModularGeneralDetector_grid_resource_width_bound
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L pDetect qlog : ℝ}
    (hP : 0 ≤ P) (hPL : P ≤ L) (hp : pDetect ∈ Set.Icc 0 P)
    (hq : qlog ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).Q) :
    let r := preparedModularGeneralDetectorResources K dim P L
    let tg := (dim : ℝ) + qlog + (pDetect + 1) + 1
    let pg := (K.Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (pDetect + 1) + 4
    slicedGridGeometryLog r.Dg r.v r.w tg + pg ∈ Set.Icc 0 r.gridlog := by
  intro r tg pg
  obtain ⟨_, h⟩ := generalResource_nonneg K dim hP hPL
  have ht : tg ∈ Set.Icc 0 r.tq := by
    change 0 ≤ (dim : ℝ) + qlog + (pDetect + 1) + 1 ∧
      (dim : ℝ) + qlog + (pDetect + 1) + 1 ≤ (dim : ℝ) + r.Q + (P + 1) + 1
    constructor <;> linarith only [hq.1, hq.2, hp.1, hp.2, Nat.cast_nonneg (α := ℝ) dim]
  have hg : pg ∈ Set.Icc 0 r.pq := by
    change 0 ≤ (K.Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (pDetect + 1) + 4 ∧
      (K.Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (pDetect + 1) + 4 ≤ K.Cgrid + ((dim + 1 : ℕ) : ℝ) * r.Q + (P + 1) + 4
    have hq0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (dim + 1)) hq.1
    have hq1 := mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg (α := ℝ) (dim + 1))
    constructor <;> linarith only [hq0, hq1, hp.1, hp.2, Nat.cast_nonneg (α := ℝ) K.Cgrid]
  have hw : 0 ≤ r.w := h.w.1
  constructor
  · have hD := h.Dg.1
    have hv := h.v.1
    have ht0 := ht.1
    have hg0 := hg.1
    unfold slicedGridGeometryLog
    positivity
  · exact add_le_add
      (prepared_slicedGridGeometryLog_mono h.Dg.1 h.v.1 hw ht.1 le_rfl le_rfl le_rfl ht.2) hg.2

theorem preparedModularGeneralDetector_native_inputs
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L : ℝ} (hP : 0 ≤ P) (hPL : P ≤ L) :
    let r := preparedModularGeneralDetectorResources K dim P L
    r.Dg ∈ Set.Icc 0 r.Pnative ∧ r.gridlog ∈ Set.Icc 0 r.Pnative ∧
    r.v ∈ Set.Icc 0 r.Pnative ∧ r.Fpref ∈ Set.Icc 0 r.Pnative ∧
    r.Banalytic ∈ Set.Icc 0 r.Pnative ∧ P ≤ r.Pnative ∧
    ∀ a ∈ Set.Icc (0 : ℝ) P, a ∈ Set.Icc 0 r.Pnative := by
  intro r
  obtain ⟨_, h⟩ := generalResource_nonneg K dim hP hPL
  have hD := h.Dg.1
  have hg := h.gridlog.1
  have hv := h.v.1
  have hf := h.Fpref.1
  have hb := h.Banalytic.1
  have heq : r.Pnative = r.Dg + r.gridlog + r.v + r.Fpref + 6 * P + r.Banalytic := rfl
  have hpv : P ≤ r.v := by change P ≤ P + 8; linarith
  have hPnative : P ≤ r.Pnative := by linarith only [heq, hpv, hD, hg, hf, hb, hP]
  refine ⟨⟨hD, ?_⟩, ⟨hg, ?_⟩, ⟨hv, ?_⟩, ⟨hf, ?_⟩, ⟨hb, ?_⟩, hPnative, ?_⟩
  all_goals first | linarith only [heq, hD, hg, hv, hf, hb, hP] |
    exact fun a ha => ⟨ha.1, ha.2.trans hPnative⟩

theorem preparedModularGeneralDetector_final_error_bound
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L u pModel : ℝ}
    (hu : u ≤ P) (hpModel : pModel ≤ P) :
    u + 2 * pModel + (preparedModularGeneralDetectorResources K dim P L).nativeBudget + 30 ≤
      (preparedModularGeneralDetectorResources K dim P L).E := by
  let r := preparedModularGeneralDetectorResources K dim P L
  have hE : r.E = 3 * P + r.nativeBudget + 30 := rfl
  change u + 2 * pModel + r.nativeBudget + 30 ≤ r.E
  rw [hE]
  linarith only [hu, hpModel]

theorem preparedModularGeneralDetector_native_budget_mono
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L native : ℝ}
    (hn : native ∈ Set.Icc 0 (preparedModularGeneralDetectorResources K dim P L).Pnative) :
    ((native + K.Cnative) ^ K.Cnative + K.Anorm) ^ K.Anorm ≤
      (preparedModularGeneralDetectorResources K dim P L).nativeBudget := by
  change ((native + K.Cnative) ^ K.Cnative + K.Anorm) ^ K.Anorm ≤
    (((preparedModularGeneralDetectorResources K dim P L).Pnative + K.Cnative) ^ K.Cnative +
      K.Anorm) ^ K.Anorm
  have hn0 := hn.1
  have hn1 := hn.2
  gcongr

theorem preparedModularGeneralDetector_required_bounds
    (K : PreparedModularCanonicalDetectorResourceConstants) (dim : ℕ) {P L : ℝ} (hP : 0 ≤ P) (hPL : P ≤ L) :
    let r := preparedModularGeneralDetectorResources K dim P L
    (r.Psample + K.Apert) ^ K.Apert ≤ r.required ∧
    (r.Pmass + K.AmassWindow) ^ K.AmassWindow ≤ r.required ∧
    (r.Pproj + K.Aproj) ^ K.Aproj ≤ r.required ∧
    (r.Pside + K.Aside) ^ K.Aside ≤ r.required ∧
    (r.full + r.E + K.Amarginal) ^ K.Amarginal ≤ r.required := by
  intro r
  obtain ⟨_, h⟩ := generalResource_nonneg K dim hP hPL
  have hs := h.Psample.1
  have hm := h.Pmass.1
  have hp := h.Pproj.1
  have hside := h.Pside.1
  have hf := h.full.1
  have he := h.E.1
  have h1 : 0 ≤ (r.Psample + K.Apert) ^ K.Apert := by positivity
  have h2 : 0 ≤ (r.Pmass + K.AmassWindow) ^ K.AmassWindow := by positivity
  have h3 : 0 ≤ (r.Pproj + K.Aproj) ^ K.Aproj := by positivity
  have h4 : 0 ≤ (r.Pside + K.Aside) ^ K.Aside := by positivity
  have h5 : 0 ≤ (r.full + r.E + K.Amarginal) ^ K.Amarginal := by positivity
  have hsum : r.required = (r.Psample + K.Apert) ^ K.Apert +
      (r.Pmass + K.AmassWindow) ^ K.AmassWindow + (r.Pproj + K.Aproj) ^ K.Aproj +
      (r.Pside + K.Aside) ^ K.Aside + (r.full + r.E + K.Amarginal) ^ K.Amarginal := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hsum, h1, h2, h3, h4, h5]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteStageNativeBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def preparedFiniteForwardParameterPolynomial (A : ℕ)
    (stageCountConstant : ℕ → ℕ) : ℕ → Polynomial ℕ
  | 0 => Polynomial.X
  | n + 1 =>
    let P := preparedFiniteForwardParameterPolynomial A stageCountConstant n
    let work := (P + Polynomial.C A) ^ A
    let cap := (4 * P + 4 * work + 16 + Polynomial.C A) ^ A
    let count := P + cap
    let branch := Polynomial.X * cap + (count + 8) ^ 8 +
      (count + Polynomial.C (stageCountConstant n)) ^ stageCountConstant n
    P + cap + branch + 1

noncomputable def preparedFiniteForwardWorkPolynomial (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) : Polynomial ℕ :=
  (preparedFiniteForwardParameterPolynomial A stageCountConstant n + Polynomial.C A) ^ A

noncomputable def preparedFiniteForwardCapPolynomial (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) : Polynomial ℕ :=
  (4 * preparedFiniteForwardParameterPolynomial A stageCountConstant n +
    4 * preparedFiniteForwardWorkPolynomial A stageCountConstant n + 16 + Polynomial.C A) ^ A

noncomputable def preparedFiniteForwardCountPolynomial (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) : Polynomial ℕ :=
  preparedFiniteForwardParameterPolynomial A stageCountConstant n +
    preparedFiniteForwardCapPolynomial A stageCountConstant n

noncomputable def preparedFiniteForwardBranchPolynomial (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) : Polynomial ℕ :=
  Polynomial.X * preparedFiniteForwardCapPolynomial A stageCountConstant n +
    (preparedFiniteForwardCountPolynomial A stageCountConstant n + 8) ^ 8 +
    (preparedFiniteForwardCountPolynomial A stageCountConstant n +
      Polynomial.C (stageCountConstant n)) ^ stageCountConstant n

@[simp] theorem preparedFiniteForwardParameterPolynomial_zero (A : ℕ)
    (stageCountConstant : ℕ → ℕ) :
    preparedFiniteForwardParameterPolynomial A stageCountConstant 0 = Polynomial.X := rfl

theorem preparedFiniteForwardParameterPolynomial_succ (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) :
    preparedFiniteForwardParameterPolynomial A stageCountConstant (n + 1) =
      preparedFiniteForwardParameterPolynomial A stageCountConstant n +
        preparedFiniteForwardCapPolynomial A stageCountConstant n +
        preparedFiniteForwardBranchPolynomial A stageCountConstant n + 1 := rfl

noncomputable def preparedFiniteForwardParameter (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (preparedFiniteForwardParameterPolynomial A stageCountConstant n).eval₂ (Nat.castRingHom ℝ) x

noncomputable def preparedFiniteForwardWork (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (preparedFiniteForwardWorkPolynomial A stageCountConstant n).eval₂ (Nat.castRingHom ℝ) x

noncomputable def preparedFiniteForwardCap (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (preparedFiniteForwardCapPolynomial A stageCountConstant n).eval₂ (Nat.castRingHom ℝ) x

noncomputable def preparedFiniteForwardCount (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (preparedFiniteForwardCountPolynomial A stageCountConstant n).eval₂ (Nat.castRingHom ℝ) x

noncomputable def preparedFiniteForwardBranch (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (preparedFiniteForwardBranchPolynomial A stageCountConstant n).eval₂ (Nat.castRingHom ℝ) x

@[simp] theorem preparedFiniteForwardParameter_zero (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (x : ℝ) :
    preparedFiniteForwardParameter A stageCountConstant 0 x = x := by
  simp [preparedFiniteForwardParameter]

theorem preparedFiniteForwardWork_eq (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    preparedFiniteForwardWork A stageCountConstant n x =
      (preparedFiniteForwardParameter A stageCountConstant n x + A) ^ A := by
  simp [preparedFiniteForwardWork, preparedFiniteForwardWorkPolynomial,
    preparedFiniteForwardParameter, Polynomial.eval₂_pow]

theorem preparedFiniteForwardCap_eq (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    preparedFiniteForwardCap A stageCountConstant n x =
      (4 * preparedFiniteForwardParameter A stageCountConstant n x +
        4 * preparedFiniteForwardWork A stageCountConstant n x + 16 + A) ^ A := by
  simp [preparedFiniteForwardCap, preparedFiniteForwardCapPolynomial,
    preparedFiniteForwardParameter, preparedFiniteForwardWork, Polynomial.eval₂_pow]

theorem preparedFiniteForwardCount_eq (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    preparedFiniteForwardCount A stageCountConstant n x =
      preparedFiniteForwardParameter A stageCountConstant n x +
        preparedFiniteForwardCap A stageCountConstant n x := by
  simp [preparedFiniteForwardCount, preparedFiniteForwardCountPolynomial,
    preparedFiniteForwardParameter, preparedFiniteForwardCap]

theorem preparedFiniteForwardBranch_eq (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    preparedFiniteForwardBranch A stageCountConstant n x =
      x * preparedFiniteForwardCap A stageCountConstant n x +
        (preparedFiniteForwardCount A stageCountConstant n x + 8) ^ 8 +
        (preparedFiniteForwardCount A stageCountConstant n x + stageCountConstant n) ^
          stageCountConstant n := by
  simp [preparedFiniteForwardBranch, preparedFiniteForwardBranchPolynomial,
    preparedFiniteForwardCap, preparedFiniteForwardCount, Polynomial.eval₂_pow]

theorem preparedFiniteForwardParameter_succ (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    preparedFiniteForwardParameter A stageCountConstant (n + 1) x =
      preparedFiniteForwardParameter A stageCountConstant n x +
        preparedFiniteForwardCap A stageCountConstant n x +
        preparedFiniteForwardBranch A stageCountConstant n x + 1 := by
  simp [preparedFiniteForwardParameter, preparedFiniteForwardParameterPolynomial_succ,
    preparedFiniteForwardCap, preparedFiniteForwardBranch]

theorem preparedFiniteForwardParameter_nonneg (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ preparedFiniteForwardParameter A stageCountConstant n x :=
  natPolynomial_eval_nonneg _ hx

theorem preparedFiniteForwardWork_nonneg (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ preparedFiniteForwardWork A stageCountConstant n x :=
  natPolynomial_eval_nonneg _ hx

theorem preparedFiniteForwardCap_nonneg (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ preparedFiniteForwardCap A stageCountConstant n x :=
  natPolynomial_eval_nonneg _ hx

theorem preparedFiniteForwardCount_nonneg (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ preparedFiniteForwardCount A stageCountConstant n x :=
  natPolynomial_eval_nonneg _ hx

theorem preparedFiniteForwardBranch_nonneg (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ preparedFiniteForwardBranch A stageCountConstant n x :=
  natPolynomial_eval_nonneg _ hx

theorem preparedFiniteForwardParameter_strictMono (A : ℕ)
    (stageCountConstant : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    StrictMono (fun n => preparedFiniteForwardParameter A stageCountConstant n x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [preparedFiniteForwardParameter_succ]
  have := preparedFiniteForwardCap_nonneg A stageCountConstant n hx
  have := preparedFiniteForwardBranch_nonneg A stageCountConstant n hx
  linarith

theorem preparedFiniteForwardParameter_monotone (A : ℕ)
    (stageCountConstant : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun n => preparedFiniteForwardParameter A stageCountConstant n x) :=
  (preparedFiniteForwardParameter_strictMono A stageCountConstant hx).monotone

theorem le_preparedFiniteForwardParameter (A : ℕ)
    (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ preparedFiniteForwardParameter A stageCountConstant n x := by
  simpa using preparedFiniteForwardParameter_monotone A stageCountConstant hx (Nat.zero_le n)

theorem exists_preparedFiniteForwardSchedule_budget (depth A : ℕ)
    (stageCountConstant : ℕ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, n ≤ depth →
      preparedFiniteForwardParameter A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardWork A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardCap A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardCount A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardBranch A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) := by
  let Q : ℕ → Polynomial ℕ := fun n =>
    preparedFiniteForwardParameterPolynomial A stageCountConstant n +
      preparedFiniteForwardWorkPolynomial A stageCountConstant n +
      preparedFiniteForwardCapPolynomial A stageCountConstant n +
      preparedFiniteForwardCountPolynomial A stageCountConstant n +
      preparedFiniteForwardBranchPolynomial A stageCountConstant n
  obtain ⟨C, hC, hbudget⟩ :=
    exists_natPolynomial_eval_budget (∑ n ∈ Finset.range (depth + 1), Q n)
  refine ⟨C, hC, ?_⟩
  intro x hx n hn
  have hentry : (Q n).eval₂ (Nat.castRingHom ℝ) x ≤ (x + C) ^ C := by
    apply le_trans _ (hbudget x hx)
    rw [Polynomial.eval₂_finsetSum]
    exact Finset.single_le_sum (fun i _ => natPolynomial_eval_nonneg (Q i) hx)
      (Finset.mem_range.mpr (by omega))
  have hp := preparedFiniteForwardParameter_nonneg A stageCountConstant n hx
  have hw := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hcap := preparedFiniteForwardCap_nonneg A stageCountConstant n hx
  have hcount := preparedFiniteForwardCount_nonneg A stageCountConstant n hx
  have hbranch := preparedFiniteForwardBranch_nonneg A stageCountConstant n hx
  simp only [Q, Polynomial.eval₂_add] at hentry
  change preparedFiniteForwardParameter A stageCountConstant n x +
      preparedFiniteForwardWork A stageCountConstant n x +
      preparedFiniteForwardCap A stageCountConstant n x +
      preparedFiniteForwardCount A stageCountConstant n x +
      preparedFiniteForwardBranch A stageCountConstant n x ≤ (x + C) ^ C at hentry
  exact ⟨⟨hp, by linarith⟩, ⟨hw, by linarith⟩, ⟨hcap, by linarith⟩,
    ⟨hcount, by linarith⟩, ⟨hbranch, by linarith⟩⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem exists_preparedFiniteStageNative_budget
    {ι : Type*} [Fintype ι]
    (K : ι → PreparedModularCanonicalDetectorResourceConstants)
    (dim : ι → ℕ) (Aprimitive : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ι, ∀ {b P : ℝ},
      0 ≤ b → P ∈ Set.Icc 0 ((b + Aprimitive) ^ Aprimitive) → ∀ L : ℝ,
      let r := preparedModularGeneralDetectorResources (K k) (dim k) P L
      r.Pnative ∈ Set.Icc 0 ((b + C) ^ C) ∧
      r.nativeBudget ∈ Set.Icc 0 ((b + C) ^ C) ∧
      r.E ∈ Set.Icc 0 ((b + C) ^ C) := by
  let Ck (k : ι) := Classical.choose
    (exists_preparedModularGeneralDetector_early_native_budget (K k) (dim k))
  let base : Polynomial ℕ := (Polynomial.X + Polynomial.C Aprimitive) ^ Aprimitive
  let poly : Polynomial ℕ := ∑ k : ι, (2 * base + Polynomial.C (Ck k)) ^ Ck k
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro k b P hb hP L r
  let piece (j : ι) : ℝ := (2 * (b + Aprimitive) ^ Aprimitive + Ck j) ^ Ck j
  have hpiece (j : ι) : 0 ≤ piece j := by dsimp only [piece]; positivity
  have hsum : piece k ≤ ∑ j : ι, piece j :=
    Finset.single_le_sum (fun j _ => hpiece j) (Finset.mem_univ k)
  have htotal : (∑ j : ι, piece j) ≤ (b + C) ^ C := by
    simpa [poly, base, piece, Polynomial.eval₂_pow, Polynomial.eval₂_finsetSum]
      using hpoly b hb
  have hlocal : (2 * P + Ck k) ^ Ck k ≤ piece k := by
    apply pow_le_pow_left₀ (by have := hP.1; positivity)
    linarith only [hP.2]
  have hraise := hlocal.trans (hsum.trans htotal)
  obtain ⟨hnative, hbudget, hE⟩ :=
    (Classical.choose_spec
      (exists_preparedModularGeneralDetector_early_native_budget (K k) (dim k))).2
        hP.1 L
  exact ⟨⟨hnative.1, hnative.2.trans hraise⟩,
    ⟨hbudget.1, hbudget.2.trans hraise⟩, ⟨hE.1, hE.2.trans hraise⟩⟩

theorem exists_preparedFiniteStageNative_work_budget
    {ι : Type*} [Fintype ι]
    (K : ι → PreparedModularCanonicalDetectorResourceConstants)
    (dim : ι → ℕ) (Aprimitive : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ),
      C ≤ A → ∀ {x : ℝ}, 0 ≤ x → ∀ k : ι, ∀ {P : ℝ},
      P ∈ Set.Icc 0
        ((preparedFiniteForwardParameter A stageCountConstant n x + Aprimitive) ^
          Aprimitive) → ∀ L : ℝ,
      let r := preparedModularGeneralDetectorResources (K k) (dim k) P L
      let work := preparedFiniteForwardWork A stageCountConstant n x
      r.Pnative ∈ Set.Icc 0 work ∧
      r.nativeBudget ∈ Set.Icc 0 work ∧ r.E ∈ Set.Icc 0 work := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedFiniteStageNative_budget K dim Aprimitive
  refine ⟨C, hC, ?_⟩
  intro A stageCountConstant n hCA x hx k P hP L r work
  let b := preparedFiniteForwardParameter A stageCountConstant n x
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A stageCountConstant n hx
  have hCA' : (C : ℝ) ≤ A := Nat.cast_le.mpr hCA
  have hA : (2 : ℝ) ≤ A := Nat.cast_le.mpr (hC.trans hCA)
  have hbase : 1 ≤ b + A := by linarith only [hb, hA]
  have hwork : (b + C) ^ C ≤ work := by
    change (b + C) ^ C ≤ preparedFiniteForwardWork A stageCountConstant n x
    rw [preparedFiniteForwardWork_eq]
    exact (pow_le_pow_left₀ (add_nonneg hb (Nat.cast_nonneg C))
      (add_le_add (le_refl b) hCA') C).trans (pow_le_pow_right₀ hbase hCA)
  obtain ⟨hnative, hbudget, hE⟩ := hbound k hb hP L
  exact ⟨⟨hnative.1, hnative.2.trans hwork⟩,
    ⟨hbudget.1, hbudget.2.trans hwork⟩, ⟨hE.1, hE.2.trans hwork⟩⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CanonicalSiteBlocks
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def siteSpectrumBlockCount (m : ℕ) : ℕ :=
  1 + ∑ j : Fin m, ∑ k : Fin (2 ^ (m + 1) + 1),
    positiveModerateSpectrumBlockCount j.val k.val ((layerTailDegree m + 2) * k.val)

theorem siteSpectrumBlockCount_pos (m : ℕ) : 0 < siteSpectrumBlockCount m := by
  unfold siteSpectrumBlockCount
  omega

theorem siteSpectrumBlockCount_bound (m : ℕ) (j : Fin m) (k : ℕ) (hk : k ≤ 2 ^ (m + 1)) :
    positiveModerateSpectrumBlockCount j.val k ((layerTailDegree m + 2) * k) ≤
      siteSpectrumBlockCount m := by
  have hi := Finset.single_le_sum
    (fun (k : Fin (2 ^ (m + 1) + 1)) _ => Nat.zero_le
      (positiveModerateSpectrumBlockCount j.val k.val ((layerTailDegree m + 2) * k.val)))
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 ^ (m + 1) + 1)))
  have ho := Finset.single_le_sum
    (fun (j : Fin m) _ => Nat.zero_le
      (∑ k : Fin (2 ^ (m + 1) + 1), positiveModerateSpectrumBlockCount j.val k.val
        ((layerTailDegree m + 2) * k.val))) (Finset.mem_univ j)
  exact (hi.trans ho).trans (Nat.le_add_left _ 1)

theorem principalProfileSize_le_radius {R : ℝ} (hR : 0 ≤ R) (b : ℕ) :
    principalProfileSize R b ≤ R := by
  unfold principalProfileSize
  exact div_le_self hR (by have hb := Nat.cast_nonneg (α := ℝ) b; linarith)

theorem principalProfileSize_le_natScale {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (b S : ℕ) (hS : 0 < S) : principalProfileSize R b ≤ S :=
  (principalProfileSize_le_radius hR b).trans (hR1.trans (by exact_mod_cast hS))

namespace VectorPolynomial

theorem allocatedUniformBlocks_spectrum_bound {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
    (hq : Fintype.card α ≤ m + 1)
    (hB : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (a : Σ j : Fin m, Fin (n j)) :
    positiveModerateSpectrumBlockCount a.1.val (rowSets a.1).card
        ((layerTailDegree m + 2) * (rowSets a.1).card) ≤ Fintype.card (B ⟨a.1, Sum.inr a.2⟩) :=
  (siteSpectrumBlockCount_bound m a.1 (rowSets a.1).card (finiteBooleanRows_card_le _ hq)).trans (hB a.1 a.2)

noncomputable def allocatedPositiveSitePeriod {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (α : Type*) [Fintype α] {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (S : LayerSamplerScale (G := G) B U b R σ)
    (a : {a // allocatedGridAxis (I := I) U b S.value a}) : ℕ+ :=
  ⟨allocatedGridTorusFactor B α (allocatedGridIntegerAxis B U b S a) *
      allocatedGridNaturalScale B U b S a,
    Nat.mul_pos (blockTorusFactor_pos _ _ _ _)
      (allocatedGridNaturalScale_pos B U b hR S a)⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

def allocatedSiteKernelMaskLog {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  (m * 2 ^ (m + 1) : ℕ) * p

def allocatedSiteScaleNumeric {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  (m + 2 : ℕ) * (p + 1) + p

noncomputable def allocatedSiteScaleLog {A : Type*} [Semiring A]
    (m : ℕ) (p e E : A) : A :=
  allocatedIdealScaleLog m (allocatedComparisonDimension m p)
    (allocatedSiteScaleNumeric m p) e (allocatedSiteKernelMaskLog m p) E

noncomputable def allocatedSiteSourceLog {A : Type*} [Semiring A]
    (m : ℕ) (p e E : A) : A :=
  canonicalScalarSourceLog m p + allocatedSiteScaleLog m p e E + p + e + E + 4

theorem allocatedSiteKernelMaskLog_nonneg (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedSiteKernelMaskLog m p := mul_nonneg (Nat.cast_nonneg _) hp

theorem allocatedSiteScaleNumeric_bounds (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedSiteScaleNumeric m p ∧ p ≤ allocatedSiteScaleNumeric m p ∧
      (m + 1 : ℕ) * p + (m + 2 : ℕ) ≤ allocatedSiteScaleNumeric m p := by
  unfold allocatedSiteScaleNumeric
  push_cast
  have hm := Nat.cast_nonneg (α := ℝ) m
  constructor
  · positivity
  constructor <;> nlinarith

theorem allocatedSiteSourceLog_bounds (m : ℕ) {p e E : ℝ}
    (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E) :
    0 ≤ allocatedSiteScaleLog m p e E ∧ 0 ≤ allocatedSiteSourceLog m p e E ∧
      p ≤ allocatedSiteSourceLog m p e E ∧ E + 4 ≤ allocatedSiteSourceLog m p e E ∧
      canonicalScalarSourceLog m p ≤ allocatedSiteSourceLog m p e E ∧
      allocatedSiteScaleLog m p e E ≤ allocatedSiteSourceLog m p e E := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hN := (allocatedSiteScaleNumeric_bounds m hp).1
  have hw := allocatedSiteKernelMaskLog_nonneg m hp
  obtain ⟨_, hQ, _, _, _, hQL⟩ := allocatedIdealScaleInput_bounds m hD hN he hw hE
  have hL : 0 ≤ allocatedSiteScaleLog m p e E := hQ.trans hQL
  have hC := (canonicalScalarSourceLog_bounds m hp).1
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold allocatedSiteSourceLog; linarith

theorem exists_allocatedSiteSourceLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → allocatedSiteSourceLog m p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedSiteSourceLog m Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedSiteSourceLog, allocatedSiteScaleLog, allocatedSiteScaleNumeric,
    allocatedSiteKernelMaskLog, canonicalScalarSourceLog, allocatedComparisonDimension,
    allocatedIdealScaleLog, allocatedIdealScaleInput, allocatedPhysicalIdealLengthEnvelope,
    allocatedTestLengthEnvelope, allocatedJointLengthEnvelope, allocatedTestEnvelope,
    allocatedFrontEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope,
    allocatedKernelEnvelope, allocatedIdealMeshEnvelope, allocatedIdealGridEnvelope,
    allocatedIdealRadiusEnvelope, allocatedProxyLipEnvelope, allocatedIdealLipEnvelope,
    allocatedSupportEnvelope, allocatedDensityEnvelope, kernelOutputEnvelope,
    kernelGeometryEnvelope, kernelInverseEnvelope, Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedSiteScale (p e E : ℝ) : LayerSamplerScale (G := G) B U b R σ :=
  allocatedIdealScale (G := G) B U b hR hσ (allocatedComparisonDimension m p)
    (allocatedSiteScaleNumeric m p) e (allocatedSiteKernelMaskLog m p) E

theorem allocatedSiteScale_lower {p e E : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E) :
    Real.exp (allocatedSiteScaleNumeric m p) ≤ (allocatedSiteScale (G := G) B U b hR hσ p e E).value :=
  allocatedIdealScale_ge_exp (G := G) B U b hR hσ (allocatedComparisonDimension_bounds m hp).1
    (allocatedSiteScaleNumeric_bounds m hp).1 he (allocatedSiteKernelMaskLog_nonneg m hp) hE

theorem allocatedSiteScale_period_window {dim M : ℕ} {p e E : ℝ}
    (hdim : dim ≤ m + 1) (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hM : (M : ℝ) ≤ Real.exp p) :
    (Fintype.card (Fin dim) + 1) * M ^ (m + 1) ≤ (allocatedSiteScale (G := G) B U b hR hσ p e E).value := by
  have hdim' : ((dim + 1 : ℕ) : ℝ) ≤ Real.exp (m + 2 : ℕ) := by
    have hd : ((dim + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (show dim + 1 ≤ m + 2 by omega)
    exact hd.trans (by linarith [Real.add_one_le_exp ((m + 2 : ℕ) : ℝ)])
  have hpow := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg M) hM hp (m + 1) le_rfl
  have hprod := (mul_le_mul hdim' hpow (pow_nonneg (Nat.cast_nonneg M) _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hnum := (allocatedSiteScaleNumeric_bounds m hp).2.2
  have hout := hprod.trans ((Real.exp_le_exp.mpr
    (by simpa only [add_comm] using hnum)).trans (allocatedSiteScale_lower (G := G) B U b hR hσ hp he hE))
  simpa only [Fintype.card_fin] using (show (dim + 1) * M ^ (m + 1) ≤
    (allocatedSiteScale (G := G) B U b hR hσ p e E).value by exact_mod_cast hout)

variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)

theorem allocatedSiteScale_upper
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    {p e E : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p) :
    ((allocatedSiteScale (G := G) B U b hR hσ p e E).value : ℝ) ≤ Real.exp (allocatedSiteScaleLog m p e E) := by
  have hd := allocatedComparisonDimensions_of_primitive B rows hq hinj hp hvars hI hn
  have hN := allocatedSiteScaleNumeric_bounds m hp
  exact allocatedIdealScale_upper (G := G) B U b hR hσ hd hN.1 he
    (allocatedSiteKernelMaskLog_nonneg m hp) hE
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hN.2.1))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hN.2.1))

theorem allocatedSiteScale_ready
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    {p e E : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    let D := allocatedComparisonDimension m p
    let q := allocatedSiteScaleNumeric m p
    let w := allocatedSiteKernelMaskLog m p
    let S := allocatedSiteScale (G := G) B U b hR hσ p e E
    Real.exp (allocatedJointLengthLog (G := G) B α O q
        (E + allocatedIdealVolumeEnvelope m D q + 3)) ≤ S.value ∧
      1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤
        physicalIdealErrorShare E (D * w + allocatedIdealMeshEnvelope m D q e) := by
  have hd := allocatedComparisonDimensions_of_primitive B rows hq hinj hp hvars hI hn
  exact allocatedIdealScale_ready (G := G) B U b hR hσ hd (allocatedSiteScaleNumeric_bounds m hp).1
    he (allocatedSiteKernelMaskLog_nonneg m hp) hE

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem boundedCoefficientExponent_card_add_one_le_site_numeric
    {K : Type*} [Fintype K] {m h : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hK : (Fintype.card K : ℝ) ≤ p) (hh : h ≤ m) :
    (Fintype.card (BoundedCoefficientExponent K h) : ℝ) + 1 ≤
      Real.exp (allocatedSiteScaleNumeric m p) := by
  have hbase : (Fintype.card K : ℝ) + 1 ≤ Real.exp p := by
    linarith [Real.add_one_le_exp p]
  have hfactor : ((h + 1 : ℕ) : ℝ) ≤ Real.exp (m + 1 : ℕ) := by
    have hm : ((h + 1 : ℕ) : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.add_le_add_right hh 1
    exact hm.trans (by linarith [Real.add_one_le_exp ((m + 1 : ℕ) : ℝ)])
  have hpow : ((Fintype.card K : ℝ) + 1) ^ h ≤ Real.exp ((m : ℝ) * p) :=
    pow_le_exp_mul_of_le_exp (by positivity) hbase hp h (Nat.cast_le.mpr hh)
  have hcount : (Fintype.card (BoundedCoefficientExponent K h) : ℝ) ≤
      Real.exp (((m + 1 : ℕ) : ℝ) + (m : ℝ) * p) := by
    have hc : (Fintype.card (BoundedCoefficientExponent K h) : ℝ) ≤
        ((h + 1 : ℕ) : ℝ) * ((Fintype.card K : ℝ) + 1) ^ h := by
      exact_mod_cast boundedCoefficientExponent_card_le (K := K) h
    exact hc.trans ((mul_le_mul hfactor hpow (by positivity) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm)
  have hlog : 0 ≤ ((m + 1 : ℕ) : ℝ) + (m : ℝ) * p := by positivity
  have hnumeric : ((m + 1 : ℕ) : ℝ) + (m : ℝ) * p + 1 ≤ allocatedSiteScaleNumeric m p := by
    unfold allocatedSiteScaleNumeric
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hout := (one_add_le_exp_succ hlog hcount).trans (Real.exp_le_exp.mpr hnumeric)
  simpa only [add_comm] using hout

theorem allocatedSiteScale_coefficient_count
    {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
    {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {p : ℝ} (hp : 0 ≤ p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p) :
    ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤
        Real.exp (allocatedSiteScaleNumeric m p) :=
  fun j => boundedCoefficientExponent_card_add_one_le_site_numeric hp hvars (Nat.succ_le_of_lt j.isLt)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

def canonicalSiteBlockCount (m : ℕ) : ℕ := siteSpectrumBlockCount m + 2 ^ (m + 1)

theorem canonicalSiteBlockCount_pos (m : ℕ) : 0 < canonicalSiteBlockCount m := by
  unfold canonicalSiteBlockCount
  exact lt_of_lt_of_le (siteSpectrumBlockCount_pos m) (Nat.le_add_right _ _)

instance canonicalSiteBlockCount_neZero (m : ℕ) : NeZero (canonicalSiteBlockCount m) :=
  ⟨(canonicalSiteBlockCount_pos m).ne'⟩

abbrev canonicalSiteBlocks {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ)
    (_ : LayerSamplerAxis I n) : Type := Fin (canonicalSiteBlockCount m)

theorem canonicalSiteBlocks_spectrum_count {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ)
    (j : Fin m) (i : Fin (n j)) :
    siteSpectrumBlockCount m ≤ Fintype.card (canonicalSiteBlocks I n ⟨j, Sum.inr i⟩) := by
  rw [Fintype.card_eq_nat_card]
  change siteSpectrumBlockCount m ≤ Nat.card (Fin (canonicalSiteBlockCount m))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Nat.le_add_right _ _

theorem canonicalSiteBlockCount_jet_bound {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α ≤ m + 1) (h : ℕ) :
    Fintype.card (BoundedBooleanJet α h) ≤ canonicalSiteBlockCount m := by
  have hcard : Fintype.card (BoundedBooleanJet α h) ≤ 2 ^ Fintype.card α := by
    simpa using Fintype.card_le_of_injective
      (fun r : BoundedBooleanJet α h => r.val) Subtype.val_injective
  have hp := Nat.pow_le_pow_right (by omega : 0 < (2 : ℕ)) hα
  unfold canonicalSiteBlockCount
  omega

noncomputable def canonicalSiteBlockEmbedding {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α ≤ m + 1) (h : ℕ) :
    BoundedBooleanJet α h ↪ Fin (canonicalSiteBlockCount m) := by
  let e := Fintype.equivFin (BoundedBooleanJet α h)
  refine ⟨fun x => ⟨(e x).val, lt_of_lt_of_le (e x).isLt (canonicalSiteBlockCount_jet_bound hα h)⟩, ?_⟩
  intro x y hxy
  apply e.injective
  exact Fin.ext (congrArg (fun z : Fin (canonicalSiteBlockCount m) => z.val) hxy)

noncomputable def canonicalSiteBlocks_jetEmbedding {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ)
    {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α ≤ m + 1)
    (a : LayerSamplerAxis I n) :
    BoundedBooleanJet α (a.1.val + 1) ↪ canonicalSiteBlocks I n a :=
  canonicalSiteBlockEmbedding hα (a.1.val + 1)

def canonicalSiteVariableFactor (m : ℕ) : ℕ := 1 + canonicalSiteBlockCount m * (2 * m) * m

theorem canonicalSiteBlocks_variables_card {m : ℕ} (G : Type*) [Fintype G]
    (I : Fin m → Type*) [∀ j, Fintype (I j)] (n : Fin m → ℕ) :
    Fintype.card (LayerSamplerVariables G I n (canonicalSiteBlocks I n)) =
      Fintype.card G + canonicalSiteBlockCount m * ∑ a : LayerSamplerAxis I n, layerSamplerDegree I n a := by
  simp only [LayerSamplerVariables, samplerTupleIndex_card, canonicalSiteBlocks, Fintype.card_fin,
    Finset.mul_sum]

theorem canonicalSiteBlocks_variables_bound {m : ℕ} (G : Type*) [Fintype G]
    (I : Fin m → Type*) [∀ j, Fintype (I j)] (n : Fin m → ℕ)
    {p : ℝ} (hG : (Fintype.card G : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    (Fintype.card (LayerSamplerVariables G I n (canonicalSiteBlocks I n)) : ℝ) ≤
      canonicalSiteVariableFactor m * p := by
  have haxes := allocatedAxes_card_le (I := I) (n := n) hI hn
  have hdegree : ((∑ a : LayerSamplerAxis I n, layerSamplerDegree I n a : ℕ) : ℝ) ≤
      (Fintype.card (LayerSamplerAxis I n) : ℝ) * m := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _a : LayerSamplerAxis I n, (m : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt a.1.isLt)
      _ = _ := by simp
  rw [canonicalSiteBlocks_variables_card, Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ p + (canonicalSiteBlockCount m : ℝ) * ((Fintype.card (LayerSamplerAxis I n) : ℝ) * m) :=
      add_le_add hG (mul_le_mul_of_nonneg_left hdegree (Nat.cast_nonneg _))
    _ ≤ p + (canonicalSiteBlockCount m : ℝ) * (((2 * m : ℕ) : ℝ) * p * m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right haxes (Nat.cast_nonneg m)) (Nat.cast_nonneg _))
    _ = _ := by unfold canonicalSiteVariableFactor; push_cast; ring

theorem canonicalSiteBlocks_coefficient_count {m : ℕ} (G : Type*) [Fintype G]
    (I : Fin m → Type*) [∀ j, Fintype (I j)] (n : Fin m → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hG : (Fintype.card G : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n (canonicalSiteBlocks I n))
        (j.val + 1)) : ℝ) + 1 ≤
          Real.exp (allocatedSiteScaleNumeric m (canonicalSiteVariableFactor m * p)) :=
  allocatedSiteScale_coefficient_count (canonicalSiteBlocks I n)
    (mul_nonneg (Nat.cast_nonneg _) hp) (canonicalSiteBlocks_variables_bound G I n hG hI hn)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCommonScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def allocatedCommonScaleNumeric {A : Type*} [Semiring A]
    (m : ℕ) (p c P E : A) : A :=
  allocatedSiteScaleNumeric m p + c + P +
    ((m + 1 : ℕ) * P + P ^ 2 + (m + 2 : ℕ)) + profileReferenceErrorLog P E

noncomputable def allocatedCommonScaleLog {A : Type*} [Semiring A]
    (m : ℕ) (p c P e E : A) : A :=
  allocatedIdealScaleLog m (allocatedComparisonDimension m p)
    (allocatedCommonScaleNumeric m p c P E) e (allocatedSiteKernelMaskLog m P)
    (allocatedReferenceIdealError m (allocatedComparisonDimension m p) P E)

noncomputable def allocatedCommonSourceLog {A : Type*} [Semiring A]
    (m : ℕ) (p c P e E : A) : A :=
  canonicalScalarSourceLog m P + allocatedCommonScaleLog m p c P e E +
    allocatedCommonScaleNumeric m p c P E + E + 4

theorem allocatedCommonScaleNumeric_bounds (m : ℕ) {p c P E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    let q := allocatedCommonScaleNumeric m p c P E
    0 ≤ q ∧ p ≤ q ∧ c ≤ q ∧ P ≤ q ∧ allocatedSiteScaleNumeric m p ≤ q ∧
      profileReferenceErrorLog P E ≤ q ∧
      (m + 1 : ℕ) * P + P ^ 2 + (m + 2 : ℕ) ≤ q := by
  obtain ⟨hs, hps, _⟩ := allocatedSiteScaleNumeric_bounds m hp
  have he : 0 ≤ profileReferenceErrorLog P E := by
    have hc := coefficientErrorSpatialLog_nonneg hP
    unfold profileReferenceErrorLog
    linarith
  have hr : 0 ≤ (m + 1 : ℕ) * P + P ^ 2 + (m + 2 : ℕ) := by positivity
  dsimp only [allocatedCommonScaleNumeric]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem allocatedCommonSourceLog_bounds (m : ℕ) {p c P e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    0 ≤ allocatedCommonScaleLog m p c P e E ∧
    0 ≤ allocatedCommonSourceLog m p c P e E ∧
    p ≤ allocatedCommonSourceLog m p c P e E ∧
    c ≤ allocatedCommonSourceLog m p c P e E ∧
    P ≤ allocatedCommonSourceLog m p c P e E ∧
    E + 4 ≤ allocatedCommonSourceLog m p c P e E ∧
    canonicalScalarSourceLog m P ≤ allocatedCommonSourceLog m p c P e E ∧
    allocatedCommonScaleLog m p c P e E ≤ allocatedCommonSourceLog m p c P e E ∧
    allocatedCommonScaleNumeric m p c P E ≤ allocatedCommonSourceLog m p c P e E := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  obtain ⟨hq, hpq, hcq, hPq, _⟩ := allocatedCommonScaleNumeric_bounds m hp hc hP hE
  have hw := allocatedSiteKernelMaskLog_nonneg m hP
  have herr := allocatedReferenceIdealError_nonneg m hD hP hE
  obtain ⟨_, hQ, _, _, _, hQL⟩ := allocatedIdealScaleInput_bounds m hD hq he hw herr
  have hL : 0 ≤ allocatedCommonScaleLog m p c P e E := hQ.trans hQL
  have hC := (canonicalScalarSourceLog_bounds m hP).1
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold allocatedCommonSourceLog; linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedCommonScalePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem allocatedCommonSourceLog_mono (m : ℕ) {p c P e E p' c' P' e' E' : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hpp : p ≤ p') (hcc : c ≤ c') (hPP : P ≤ P') (hee : e ≤ e') (hEE : E ≤ E') :
    allocatedCommonSourceLog m p c P e E ≤ allocatedCommonSourceLog m p' c' P' e' E' := by
  have hP' : 0 ≤ P' := hP.trans hPP
  have hprofile : profileReferenceErrorLog P E ≤ profileReferenceErrorLog P' E' := by
    unfold profileReferenceErrorLog coefficientErrorSpatialLog coefficientErrorVolumeLog anisotropicSpatialCapLog
    gcongr
  have hnum : allocatedCommonScaleNumeric m p c P E ≤ allocatedCommonScaleNumeric m p' c' P' E' := by
    unfold allocatedCommonScaleNumeric allocatedSiteScaleNumeric
    gcongr
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hDD := allocatedComparisonDimension_mono m hp hpp
  have hD' : 0 ≤ allocatedComparisonDimension m p' := hD.trans hDD
  have herror : allocatedReferenceIdealError m (allocatedComparisonDimension m p) P E ≤
      allocatedReferenceIdealError m (allocatedComparisonDimension m p') P' E' := by
    unfold allocatedReferenceIdealError
    gcongr
  have hw : allocatedSiteKernelMaskLog m P ≤ allocatedSiteKernelMaskLog m P' :=
    mul_le_mul_of_nonneg_left hPP (Nat.cast_nonneg _)
  have hlog := allocatedIdealScaleLog_mono m hD
    (allocatedCommonScaleNumeric_bounds m hp hc hP hE).1 he (allocatedSiteKernelMaskLog_nonneg m hP)
    (allocatedReferenceIdealError_nonneg m hD hP hE) hDD hnum hee hw herror
  have hsource : canonicalScalarSourceLog m P ≤ canonicalScalarSourceLog m P' := by
    unfold canonicalScalarSourceLog
    gcongr
  unfold allocatedCommonSourceLog
  exact add_le_add (add_le_add (add_le_add (add_le_add hsource hlog) hnum) hEE) le_rfl

theorem exists_allocatedCommonSourceLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p c P e E : ℝ}, 0 ≤ p → 0 ≤ c → 0 ≤ P → 0 ≤ e → 0 ≤ E →
      allocatedCommonSourceLog m p c P e E ≤ (p + c + P + e + E + a) ^ a := by
  let poly : Polynomial ℕ := allocatedCommonSourceLog m
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p c P e E hp hc hP he hE
  have hmono := allocatedCommonSourceLog_mono m hp hc hP he hE
    (show p ≤ p + c + P + e + E by linarith)
    (show c ≤ p + c + P + e + E by linarith) (show P ≤ p + c + P + e + E by linarith)
    (show e ≤ p + c + P + e + E by linarith) (show E ≤ p + c + P + e + E by linarith)
  apply hmono.trans
  simpa [poly, allocatedCommonSourceLog, allocatedCommonScaleLog, allocatedCommonScaleNumeric,
    allocatedSiteScaleNumeric, allocatedSiteKernelMaskLog, canonicalScalarSourceLog,
    allocatedReferenceIdealError, profileReferenceErrorLog, coefficientErrorSpatialLog,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, allocatedComparisonDimension,
    allocatedIdealScaleLog, allocatedIdealScaleInput, allocatedPhysicalIdealLengthEnvelope,
    allocatedTestLengthEnvelope, allocatedJointLengthEnvelope, allocatedTestEnvelope,
    allocatedFrontEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope,
    allocatedKernelEnvelope, allocatedIdealMeshEnvelope, allocatedIdealGridEnvelope,
    allocatedIdealRadiusEnvelope, allocatedProxyLipEnvelope, allocatedIdealLipEnvelope,
    allocatedSupportEnvelope, allocatedDensityEnvelope, kernelOutputEnvelope,
    kernelGeometryEnvelope, kernelInverseEnvelope, Polynomial.eval₂_pow] using
    hbound (p + c + P + e + E) (by positivity)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedReferencePrescribeData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

def AllocatedReferenceActualIdealAt (D Psp E e gainLog t : ℝ) (δ : ℝ≥0) (K : ℕ) : Prop :=
  ∀ (_hmPsp : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hGPsp : (Fintype.card G : ℝ) ≤ Psp)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1)
    (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0)
    (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1 ↪ B a.val)
    (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (jetRows j) (s j) (hA j) (1 / (Mk : ℝ)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (modulus : ℕ) [NeZero modulus]
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    (_hperiodSp : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    [NeZero (residueRefinedPeriod modulus q)]
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {pNum lengthLog Rrank : ℝ} (_hpNum : 0 ≤ pNum) (_hPspNum : Psp ≤ pNum)
    (_herrorNum : profileReferenceErrorLog Psp E ≤ pNum)
    (_hRP : ∀ j, R j ≤ Real.exp pNum) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp pNum)
    (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp pNum)
    (_hcount : ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp pNum)
    (_hlengthLog : 0 ≤ lengthLog) (_hlength : (S.value : ℝ) ≤ Real.exp lengthLog)
    (_hmeshLarge : Real.exp (profileReferenceErrorLog Psp E +
      (gainLog + allocatedIdealMeshEnvelope m D pNum e) + 3) ≤ (S.value : ℝ))
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (_hX : (Fintype.card X : ℝ) ≤ pNum)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ pNum)
    (_hτP : 1 / τ ≤ Real.exp pNum) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp pNum)
    (spatialMesh : ℝ) (_hspatialMesh : 0 < spatialMesh)
    (_hMkPsp : (Mk : ℝ) ≤ Real.exp Psp) (_hperiodM : modulus ≤ Mk ^ (m + 1))
    {Dsp : ℝ} (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (_hDsp : Dsp ≤ Real.exp Psp) (_hWscale : W ≤ Dsp * (S.value : ℝ)),
    let input := allocatedActualProfileInput m D pNum e gainLog lengthLog
    let Pout := allocatedProfileFourierOutput input
    (∀ a, Real.exp ((Pout + K) ^ K) ≤ (N a : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun a => (N a : ℝ)) Rrank (U j) (p j)) →
    Real.exp ((Pout + K) ^ K) ≤ Rrank →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ w, ‖test w‖ ≤ 1) →
    ∀ Z : ℝ, 1 / 2 ≤ Z →
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus s hA q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z δ‖ ≤ Real.exp (-E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

def AllocatedReferenceChosenIdealAt (D Psp E e t : ℝ) (δ : ℝ≥0) (K : ℕ) : Prop :=
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let error := allocatedReferenceIdealError m D Psp E
  let gainLog := allocatedProfileGainLog m D Psp w
  ∀ (_hmPsp : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hGPsp : (Fintype.card G : ℝ) ≤ Psp)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t)
    {pNum : ℝ} (_hPspNum : Psp ≤ pNum)
    (_hcount : ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp pNum)
    (_herrorNum : profileReferenceErrorLog Psp E ≤ pNum)
    (_hRP : ∀ j, R j ≤ Real.exp pNum) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp pNum)
    (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp pNum),
  let S := allocatedIdealScale (G := G) B U b hR hσ D pNum e w error
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  (S.value : ℝ) ≤ Real.exp lengthLog ∧
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1)
    (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0)
    (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1 ↪ B a.val)
    (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (jetRows j) (s j) (hA j) (1 / (Mk : ℝ)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (modulus : ℕ) [NeZero modulus]
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    (_hperiodSp : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    [NeZero (residueRefinedPeriod modulus q)]
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {Rrank : ℝ}
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (_hX : (Fintype.card X : ℝ) ≤ pNum)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ pNum)
    (_hτP : 1 / τ ≤ Real.exp pNum) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp pNum)
    (spatialMesh : ℝ) (_hspatialMesh : 0 < spatialMesh)
    (_hMkPsp : (Mk : ℝ) ≤ Real.exp Psp) (_hperiodM : modulus ≤ Mk ^ (m + 1))
    {Dsp : ℝ} (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (_hDsp : Dsp ≤ Real.exp Psp) (_hWscale : W ≤ Dsp * (S.value : ℝ)),
    let input := allocatedActualProfileInput m D pNum e gainLog lengthLog
    let Pout := allocatedProfileFourierOutput input
    (∀ a, Real.exp ((Pout + K) ^ K) ≤ (N a : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun a => (N a : ℝ)) Rrank (U j) (p j)) →
    Real.exp ((Pout + K) ^ K) ≤ Rrank →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ w, ‖test w‖ ≤ 1) →
    ∀ Z : ℝ, 1 / 2 ≤ Z →
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus s hA q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z δ‖ ≤ Real.exp (-E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem allocatedIdealMeshEnvelope_mono_smoothing (m : ℕ) {D p e e' : ℝ}
    (hD : 0 ≤ D) (hee : e ≤ e') :
    allocatedIdealMeshEnvelope m D p e ≤ allocatedIdealMeshEnvelope m D p e' := by
  have hi : allocatedIdealLipEnvelope D p e ≤ allocatedIdealLipEnvelope D p e' := by
    unfold allocatedIdealLipEnvelope
    gcongr
  have hg : allocatedIdealGridEnvelope m D p e ≤ allocatedIdealGridEnvelope m D p e' := by
    unfold allocatedIdealGridEnvelope
    linarith
  unfold allocatedIdealMeshEnvelope
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hD) hg

theorem allocatedActualProfileInput_mono_smoothing (m : ℕ) {D p e e' g s : ℝ}
    (hD : 0 ≤ D) (hee : e ≤ e') :
    allocatedActualProfileInput m D p e g s ≤ allocatedActualProfileInput m D p e' g s := by
  unfold allocatedActualProfileInput allocatedIdealLipEnvelope
  gcongr

theorem allocatedProfileFourierInput_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedProfileFourierInput p := by
  have h := allocatedProfileErrorLog_nonneg hp
  unfold allocatedProfileFourierInput
  positivity

theorem allocatedProfileFourierInput_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    allocatedProfileFourierInput p ≤ allocatedProfileFourierInput q := by
  unfold allocatedProfileFourierInput allocatedProfileErrorLog allocatedErrorKernelLog
  gcongr

-- Reuse the preceding proof of allocatedProfileFourierOutput_nonneg.

theorem allocatedProfileFourierOutput_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    allocatedProfileFourierOutput p ≤ allocatedProfileFourierOutput q := by
  have hL := allocatedProfileFourierInput_nonneg hp
  have hLq := allocatedProfileFourierInput_nonneg (hp.trans hpq)
  have hLL := allocatedProfileFourierInput_mono hp hpq
  dsimp only [allocatedProfileFourierOutput]
  gcongr

universe uGeom uCover uSpace

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem AllocatedReferenceActualIdealAt.mono_smoothing
    {D Psp E e e' gainLog t t' : ℝ} {δ : ℝ≥0} {K : ℕ}
    (hD : 0 ≤ D) (he : 0 ≤ e) (hg : 0 ≤ gainLog)
    (hee : e ≤ e') (htt : t' ≤ t)
    (h : AllocatedReferenceActualIdealAt.{_,_,_,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B D Psp E e gainLog t δ K) :
    AllocatedReferenceActualIdealAt.{_,_,_,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B D Psp E e' gainLog t' δ K := by
  intro hmPsp hdimPsp hGPsp J _ U b R σ hR hσ hσt S x Mk hMk selection hx hqDim s hA block hi
    _ hb o Q _ bW d _ C V hC hV ν _ _ modulus _ hperiod hperiodSp X _ _ q hq _ reference residue
    N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget base cells hmass p hp hm
    pNum lengthLog Rrank hpNum hPspNum herrorNum hRP hRi hσi hcount hlengthLog hlength hmeshLarge hCp hVp
    hX hdimNum hτP hstride spatialMesh hspatialMesh hMkPsp hperiodM Dsp hXPsp hDsp hWscale
    input Pout hsize hrank hRank test htest Z hZ
  have hmesh : Real.exp (profileReferenceErrorLog Psp E +
      (gainLog + allocatedIdealMeshEnvelope m D pNum e) + 3) ≤ (S.value : ℝ) := by
    apply le_trans _ hmeshLarge
    apply Real.exp_le_exp.mpr
    linarith [allocatedIdealMeshEnvelope_mono_smoothing m (p := pNum) hD hee]
  have hinput := allocatedActualProfileInput_mono_smoothing m (p := pNum)
    (g := gainLog) (s := lengthLog) hD hee
  have hinput0 := (allocatedActualProfileInput_bounds m hD hpNum he hg hlengthLog).1
  have hout := allocatedProfileFourierOutput_mono hinput0 hinput
  have hout0 := allocatedProfileFourierOutput_nonneg hinput0
  have hthreshold : Real.exp ((allocatedProfileFourierOutput
      (allocatedActualProfileInput m D pNum e gainLog lengthLog) + K) ^ K) ≤
      Real.exp ((Pout + K) ^ K) := by
    apply Real.exp_le_exp.mpr
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add hout le_rfl
  exact h hmPsp hdimPsp hGPsp U b hR hσ (fun j => (hσt j).trans htt)
    S x hMk selection hx hqDim s hA block hi hb o bW d C V hC hV ν modulus hperiod hperiodSp
    q hq reference residue N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget base cells hmass
    p hp hm hpNum hPspNum herrorNum hRP hRi hσi hcount hlengthLog hlength hmesh hCp hVp
    hX hdimNum hτP hstride spatialMesh hspatialMesh hMkPsp hperiodM hXPsp hDsp hWscale
    (fun a => hthreshold.trans (hsize a)) hrank (hthreshold.trans hRank) test htest Z hZ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))
local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_reference_actual_ideal
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {D Psp E : ℝ} (hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) :
    ∃ K : ℕ, 2 ≤ K ∧
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) hLayer A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          AllocatedReferenceActualIdealAt (G := G) (dim := dim) B D Psp E e gainLog t δ K := by
  obtain ⟨K, hK, hwindow⟩ := exists_allocated_reference_ideal_sampling m dim
  let target := profileReferenceErrorLog Psp E
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    dsimp [target, profileReferenceErrorLog]
    linarith
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  let gainLog := allocatedProfileGainLog m D Psp w
  have hgainLog : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) hLayer A T target gainLog
  have he : 0 ≤ e := physicalIdealSmoothingLog_nonneg hLayer A T htarget hgainLog
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcontrol⟩ :=
    exists_allocated_actual_profile_sampling_data (G := G) (α := Fin dim) (O := jets) B
      ψ hψ hrange hzero hone A T hLip hTransition hdim htarget hPsp hw
  refine ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_⟩
  intro hmPsp hdimPsp hGPsp J _ U b R σ hR hσ hσt S x Mk hMk selection hx hqDim s hA block hi
    _ hb o Q _ bW d _ C V hC hV ν _ _ modulus _ hperiod hperiodSp X _ _ q hq _ reference residue
    N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget base cells hmass p hp hm
    pNum lengthLog Rrank hpNum hPspNum herrorNum hRP hRi hσi hcount hlengthLog hlength hmeshLarge hCp hVp
    hX hdimNum hτP hstride spatialMesh hspatialMesh hMkPsp hperiodM Dsp hXPsp hDsp hWscale
    input Pout hsize hrank hRank test htest Z hZ
  let Cm : ℝ≥0 := ⟨(layerKernelIndexBound m Mk : ℝ), Nat.cast_nonneg _⟩
  have hCmw : (Cm : ℝ) ≤ Real.exp w := layerKernelIndexBound_le_exp m hMkPsp
  have hMkNum : (Mk : ℝ) ≤ Real.exp pNum := hMkPsp.trans (Real.exp_le_exp.mpr hPspNum)
  have hgrid := allocatedIdealGridEnvelope_nonneg m hdim.nonneg hpNum he
  have hD : 0 ≤ D := hdim.nonneg
  have hmeshCost : 0 ≤ gainLog + allocatedIdealMeshEnvelope m D pNum e := by
    unfold allocatedIdealMeshEnvelope
    positivity
  have hmesh0 := (physicalIdealErrorShare_pos target (gainLog + allocatedIdealMeshEnvelope m D pNum e)).le
  have hmesh1 := physicalIdealErrorShare_le_one htarget hmeshCost
  have hmesh := physicalIdealErrorShare_scale_mesh (layerTailDegree m) htarget hmeshCost hmeshLarge
  have haccuracy := profileReferenceAccuracy_bounds hPsp hE
  have hδF : (profileReferenceAccuracy Psp E)⁻¹ ≤ Real.exp pNum :=
    haccuracy.2.2.le.trans (Real.exp_le_exp.mpr herrorNum)
  obtain ⟨hPout, hdata⟩ := hcontrol U b hR hσ hσt S x jetRows
    (fun _ => Subtype.val_injective) (fun _ z => z.property) block s hA hMk hi
    hpNum hMkNum hRP hRi hσi hcount hmesh0 hmesh1 hmesh le_rfl hb o bW modulus hperiodM hMkPsp
    Cm hCmw hlengthLog hlength C V hCp hVp hδF
  have haccuracyPout : 1 / profileReferenceAccuracy Psp E ≤ Real.exp Pout := by
    simpa only [one_div] using hδF.trans (Real.exp_le_exp.mpr hPout)
  have hperiodPsp := coefficientErrorPeriod_exp_sq hPsp hmPsp hMkPsp hperiodM
  exact hwindow B U b hR hσ S x hMk selection hx hqDim s hA δ hb o bW d C V hC hV ν
    modulus hperiod hperiodSp q hq reference residue N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift
    hbudget base cells hmass p hp hm (hpNum.trans hPout) (hX.trans hPout) (hdimNum.trans hPout)
    (hτP.trans (Real.exp_le_exp.mpr hPout)) (fun a => (hstride a).trans (Real.exp_le_exp.mpr hPout))
    haccuracy.1 haccuracyPout hsize hrank hRank spatialMesh hspatialMesh
    haccuracy.1 hPsp hMkPsp hperiodPsp hdimPsp hGPsp hXPsp hDsp hWscale le_rfl le_rfl le_rfl
    hdata test htest Z hZ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

def AllocatedReferenceAtScale (D Psp E e pNum : ℝ) (δ : ℝ≥0) (K : ℕ) : Prop :=
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let error := allocatedReferenceIdealError m D Psp E
  let gainLog := allocatedProfileGainLog m D Psp w
  let S := allocatedIdealScale (G := G) B U b hR hσ D pNum e w error
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  (S.value : ℝ) ≤ Real.exp lengthLog ∧
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1) (_hMkPsp : (Mk : ℝ) ≤ Real.exp Psp)
    (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    ∀ (_hmodulusM : modulus ≤ Mk ^ (m + 1))
      (_hspatial : ∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection))
      (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range),
    ∃ (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0),
    (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (jetRows j) (s j) (hA j) (1 / (Mk : ℝ))) ∧
    ∀ (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1 ↪ B a.val)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type*} [Fintype X] [DecidableEq X]
    (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (q : X → ℕ) (_hq : ∀ t, 0 < q t) (_hqPsp : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let refined := residueRefinedPeriod modulus q
    ∃ hRefined : 0 < refined,
    let : NeZero refined := ⟨hRefined.ne'⟩
    (∀ t, q t * modulus ∣ refined) ∧
    (refined : ℝ) ≤ Real.exp ((m + 1 : ℕ) * Psp + Fintype.card X * Psp) ∧
    ∃ hsize : ∀ a, (Fintype.card (Fin dim) + 1) * refined ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S) a,
    ∃ (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
    (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
    (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
      ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u jetRows j v) modulus = residue u r j) ∧
    (∀ (hσ1 : ∀ j, σ j ≤ 1) u r (z : AllocatedLongJetRows B U b S jets),
      |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
          (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := jets) a) *
            allocatedLongJetDensity B U b hR hσ S x u v jetRows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u jetRows s hA modulus (residue u r) z| ≤
          physicalIdealErrorShare error (allocatedIdealVolumeEnvelope m D pNum)) ∧
    AllocatedFixedDataSourceAt B U b hR hσ S x jetRows X hMk selection hx modulus s hA
      q reference residue hb o bW d
      (physicalIdealErrorShare error (allocatedIdealVolumeEnvelope m D pNum)) ∧
    ∀ (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {Rrank : ℝ}
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (_hτP : 1 / τ ≤ Real.exp pNum)
    (spatialMesh : ℝ) (_hspatialMesh : 0 < spatialMesh)
    {Dsp : ℝ}
    (_hDsp : Dsp ≤ Real.exp Psp) (_hWscale : W ≤ Dsp * (S.value : ℝ)),
    let input := allocatedActualProfileInput m D pNum e gainLog lengthLog
    let Pout := allocatedProfileFourierOutput input
    (∀ a, Real.exp ((Pout + K) ^ K) ≤ (N a : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun a => (N a : ℝ)) Rrank (U j) (p j)) →
    Real.exp ((Pout + K) ^ K) ≤ Rrank →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ w, ‖test w‖ ≤ 1) →
    ∀ Z : ℝ, 1 / 2 ≤ Z →
    allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ)
      B U b hR hσ S x jetRows X hMk selection hx modulus q reference hb o bW d
      N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test
      (physicalIdealErrorShare error (allocatedIdealVolumeEnvelope m D pNum))
      (Z * Real.exp (-E)) ∧
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus s hA q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z δ‖ ≤ Real.exp (-E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))

theorem allocatedReferenceActualIdealAt_chooseScale
    {D Psp E e t : ℝ} {δ : ℝ≥0} {K : ℕ}
    (hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hcompare : AllocatedReferenceActualIdealAt.{_, _, _, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp E e
      (allocatedProfileGainLog m D Psp ((m * 2 ^ (m + 1) : ℕ) * Psp)) t δ K) :
    AllocatedReferenceChosenIdealAt.{_, _, _, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp E e t δ K := by
  intro hmPsp hdimPsp hGPsp J _ U b R σ hR hσ hσt pNum hPspNum hcount herrorNum hRP hRi hσi
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let error := allocatedReferenceIdealError m D Psp E
  let S := allocatedIdealScale (G := G) B U b hR hσ D pNum e w error
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  have hpNum : 0 ≤ pNum := hPsp.trans hPspNum
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have herror : 0 ≤ error := allocatedReferenceIdealError_nonneg m hdim.nonneg hPsp hE
  obtain ⟨_, hQ, _, _, _, hQL⟩ := allocatedIdealScaleInput_bounds m hdim.nonneg hpNum he hw herror
  have hlengthLog : 0 ≤ lengthLog := hQ.trans hQL
  have hlength : (S.value : ℝ) ≤ Real.exp lengthLog :=
    allocatedIdealScale_upper B U b hR hσ hdim hpNum he hw herror hRi hσi
  have hmesh : Real.exp (profileReferenceErrorLog Psp E +
      (allocatedProfileGainLog m D Psp w + allocatedIdealMeshEnvelope m D pNum e) + 3) ≤
      (S.value : ℝ) :=
    (Real.exp_le_exp.mpr (allocatedReferenceIdealLength_mesh m hdim.nonneg hPsp hE hpNum)).trans
      (allocatedIdealScale_lower B U b hR hσ D pNum e w error)
  refine ⟨hlength, ?_⟩
  intro x Mk hMk selection hx hqDim s hA block hi _ hb o Q _ bW d _ C V hC hV ν _ _
    modulus _ hperiod hperiodSp X _ _ q hq _ reference residue N hN W τ ξ ρ hW hτ hξ hξ1 hρ
    hsizeSp hρ8 hρshift hbudget base cells hmass p hp hm Rrank hCp hVp hX hdimNum hτP hstride
    spatialMesh hspatialMesh hMkPsp hperiodM Dsp hXPsp hDsp hWscale input Pout hsize hrank hRank test htest Z hZ
  exact hcompare hmPsp hdimPsp hGPsp U b hR hσ hσt S x hMk selection hx hqDim s hA block hi
    hb o bW d C V hC hV ν modulus hperiod hperiodSp q hq reference residue N hN hW hτ hξ hξ1 hρ
    hsizeSp hρ8 hρshift hbudget base cells hmass p hp hm hpNum hPspNum herrorNum hRP hRi hσi
    hcount hlengthLog hlength hmesh hCp hVp hX hdimNum hτP hstride spatialMesh hspatialMesh
    hMkPsp hperiodM hXPsp hDsp hWscale hsize hrank hRank test htest Z hZ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

def AllocatedReferencePrescribedIdealAt (D Psp E e t : ℝ) (δ : ℝ≥0) (K : ℕ) : Prop :=
  ∀ (_hmPsp : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hGPsp : (Fintype.card G : ℝ) ≤ Psp)
    {J : Fin m → Type uGeom} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t)
    {pNum : ℝ} (_hPspNum : Psp ≤ pNum)
    (_hcount : ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp pNum)
    (_herrorNum : profileReferenceErrorLog Psp E ≤ pNum)
    (_hRefineNum : (m + 1 : ℕ) * Psp + Psp ^ 2 + (dim + 1 : ℕ) ≤ pNum)
    (_hRP : ∀ j, R j ≤ Real.exp pNum) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp pNum)
    (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp pNum),
  AllocatedReferenceAtScale.{uG,uI,uB,uGeom,uCover,uSpace}
    (G := G) (dim := dim) B U b hR hσ D Psp E e pNum δ K

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

theorem allocatedReferenceChosenIdealAt_prescribeData
    {D Psp E e t : ℝ} {δ : ℝ≥0} {K Ktail : ℕ}
    (hdimensions : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hK : 2 ≤ K) (hKtail : 2 ≤ Ktail)
    (htail : AllocatedIdealReferenceTailAt.{uG, uI, uB, uGeom, uCover, uSpace} m dim Ktail)
    (hcompare : AllocatedReferenceChosenIdealAt.{_, _, _, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp E e t δ K) :
    AllocatedReferencePrescribedIdealAt.{_, _, _, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp E e t δ (max K Ktail) := by
  have hD := hdimensions.nonneg
  intro hmPsp hdimPsp hGPsp J _ U b R σ hR hσ hσt pNum hPspNum hcount
    herrorNum hRefineNum hRP hRi hσi
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let error := allocatedReferenceIdealError m D Psp E
  let S := allocatedIdealScale (G := G) B U b hR hσ D pNum e w error
  obtain ⟨hS, hcomparison⟩ := hcompare hmPsp hdimPsp hGPsp U b hR hσ hσt
    hPspNum hcount herrorNum hRP hRi hσi
  refine ⟨hS, ?_⟩
  intro x Mk hMk selection hx hqDim hMkPsp modulus hmodulus
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  intro _ hmodulusM hspatial hperiod
  obtain ⟨s, hA, hi⟩ := goodKernel_fixed_pivots S.positive selection
    (one_div_pos.mpr (Nat.cast_pos.mpr hMk)) x hx
    (fun j : Fin m => j.val + 1) jetRows
    (fun _ => Subtype.val_injective) (fun _ z => z.property)
  refine ⟨s, hA, hi, ?_⟩
  intro block _ hb o Q _ bW d _ C V hC hV ν _ _ X _ _ hXPsp q hq hqPsp
  let refined := residueRefinedPeriod modulus q
  have hRefined : 0 < refined := residueRefinedPeriod_pos hmodulus q hq
  let : NeZero refined := ⟨hRefined.ne'⟩
  have hp : 0 ≤ pNum := hPsp.trans hPspNum
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have herror : 0 ≤ error := allocatedReferenceIdealError_nonneg m hD hPsp hE
  have hsize := allocatedIdealScale_refined_window_size (G := G) (dim := dim)
    B U b hR hσ hD hp he hw herror
    hPsp hRefineNum hmodulusM hMkPsp hXPsp q hqPsp
  have hmodulusP : (modulus : ℝ) ≤ Real.exp ((m + 1 : ℕ) * Psp) := by
    calc
      _ ≤ (Mk : ℝ) ^ (m + 1) := by exact_mod_cast hmodulusM
      _ ≤ (Real.exp Psp) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hMkPsp _
      _ = _ := (Real.exp_nat_mul Psp (m + 1)).symm
  have hdiv : modulus ∣ refined := ⟨∏ a, q a, rfl⟩
  obtain ⟨reference, residue, href, hr⟩ :=
    allocated_refined_residue_data B U b S x jetRows hRefined hdiv hsize
  have hP2 : Psp * Psp ≤ pNum := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (m + 1)) hPsp]
  have hstride : (Fintype.card X : ℝ) * Psp ≤ pNum :=
    (mul_le_mul_of_nonneg_right hXPsp hPsp).trans hP2
  have hbound := residueRefinedPeriod_exp_bound modulus q hmodulusP hqPsp
  have hboundNum : (refined : ℝ) ≤
      Real.exp ((m + 1 : ℕ) * pNum + Fintype.card X * Psp) := by
    apply hbound.trans
    apply Real.exp_le_exp.mpr
    gcongr
  have hpoint : ∀ (hσ1 : ∀ j, σ j ≤ 1) u r (z : AllocatedLongJetRows B U b S jets),
      |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
          (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := jets) a) *
            allocatedLongJetDensity B U b hR hσ S x u v jetRows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u jetRows s hA modulus (residue u r) z| ≤
          physicalIdealErrorShare error (allocatedIdealVolumeEnvelope m D pNum) := by
    intro hσ1 u r
    exact allocatedIdealScale_refined_pointwise (D := D) (p := pNum) (e := e) (w := w) (E := error)
      B U b hR hσ hdimensions hp he hw herror hcount hRP hRi hσi x jetRows hMk
      (hMkPsp.trans (Real.exp_le_exp.mpr hPspNum)) selection hx
      (by simpa only [Fintype.card_fin] using hqDim)
      (fun _ => Subtype.val_injective) (fun _ z => z.property) hσ1 hPsp hstride
      modulus hperiod s hA hi refined hRefined hboundNum u r hsize (residue u r) (hr u r)
  refine ⟨hRefined, stride_mul_dvd_residueRefinedPeriod modulus q,
    hbound, hsize, reference, residue, href, hr, hpoint, ?_, ?_⟩
  · exact allocatedFixedData_source_of_pointwise B U b hR hσ S x jetRows X hMk selection hx
      modulus s hA q reference residue hb o bW d hRefined hsize href hperiod (hspatial _) hr hpoint
  intro N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget base cells hmass
    poly hpoly hmem Rrank hCp hVp hτP spatialMesh hspatialMesh Dsp hDsp hWscale
  have hdimX := (mul_le_mul hdimPsp hXPsp (Nat.cast_nonneg (Fintype.card X)) hPsp).trans hP2
  have hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ pNum := by
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hdimX
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  let gainLog := allocatedProfileGainLog m D Psp w
  let input := allocatedActualProfileInput m D pNum e gainLog lengthLog
  let Pout := allocatedProfileFourierOutput input
  obtain ⟨_, hQ, _, _, _, hQL⟩ := allocatedIdealScaleInput_bounds m hD hp he hw herror
  have hs : 0 ≤ lengthLog := hQ.trans hQL
  have hgain : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hD hPsp hw
  have hinput : 0 ≤ input := (allocatedActualProfileInput_bounds m hD hp he hgain hs).1
  have hPout : 0 ≤ Pout := by
    have hlog := allocatedProfileErrorLog_nonneg hinput
    dsimp only [Pout, allocatedProfileFourierOutput, allocatedProfileFourierInput]
    positivity
  intro _input _Pout hsizeN hrank hRankN test htest Z hZ
  have hold : Real.exp ((Pout + K) ^ K) ≤ Real.exp ((Pout + (max K Ktail : ℕ)) ^ max K Ktail) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hPout (Nat.le_trans (by decide) hK) (le_max_left _ _))
  have hnew : Real.exp ((Pout + Ktail) ^ Ktail) ≤ Real.exp ((Pout + (max K Ktail : ℕ)) ^ max K Ktail) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hPout (Nat.le_trans (by decide) hKtail) (le_max_right _ _))
  constructor
  · exact htail (G := G) (I := I) (n := n) (J := J) (Q := Q) (X := X) (M := Mk)
      (R := R) (σ := σ) (D := D) (Psp := Psp) (pNum := pNum) (E := E) (e := e)
      (w := w) (lengthLog := lengthLog) (Rrank := Rrank) (W := W) (τ := τ) (ξ := ξ)
      (ρ := ρ) (mesh := spatialMesh) (Dsp := Dsp)
      B U b hR hσ S x hb o bW d C V hC hV ν hMk selection hx modulus
      (hspatial _) hperiod q hq reference N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget
      hspatialMesh base cells hmass poly hpoly hmem test htest hdimensions hPsp hp hE he hw hs
      hmPsp hdimPsp hGPsp hXPsp (hXPsp.trans hPspNum) hdim hCp hVp hτP
      (fun a => (hqPsp a).trans (Real.exp_le_exp.mpr hPspNum)) herrorNum hmodulusM hMkPsp hS
      hDsp hWscale (fun a => hnew.trans (hsizeN a)) hrank (hnew.trans hRankN) Z hZ
  exact hcomparison x hMk selection hx hqDim s hA block hi hb o bW d C V hC hV ν
    modulus hperiod (hspatial _) q hq reference residue N hN hW hτ hξ hξ1 hρ
    hsizeSp hρ8 hρshift hbudget base cells hmass poly hpoly hmem hCp hVp
    (hXPsp.trans hPspNum) hdim hτP
    (fun a => (hqPsp a).trans (Real.exp_le_exp.mpr hPspNum))
    spatialMesh hspatialMesh hMkPsp hmodulusM hXPsp hDsp hWscale
    (fun a => hold.trans (hsizeN a)) hrank (hold.trans hRankN) test htest Z hZ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalPrescribedMesh
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

def AllocatedChosenProjectedIdealMeshAt (P E η : ℝ) (δideal : ℝ≥0) : Prop :=
    ∀ (_hP : 0 ≤ P) (_hE : 0 ≤ E)
    (_hmP : ((m + 1 : ℕ) : ℝ) ≤ P) (_hdimP : ((dim + 1 : ℕ) : ℝ) ≤ P)
    (_hGP : (Fintype.card G : ℝ) ≤ P) (_hXP : (Fintype.card X : ℝ) ≤ P)
    (_hMP : (M : ℝ) ≤ Real.exp P) (_hmodulus : modulus ≤ M ^ (m + 1))
    (_hqpos : ∀ t, 0 < q t) (_hσ1 : ∀ j, σ j ≤ 1),
    let indices := PrincipalTupleIndex B (layerSamplerDegree I n)
    let ξ := normalizedTupleNarrowWidth X indices selection M P (E + 1)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection M P (E + 1)
    ξ ≤ 1 ∧ ξ⁻¹ ≤ Real.exp (normalizedTupleWidthLog indices selection P (E + 1)) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
        [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j)
        (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
        (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) C 1 j)
        (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
        [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
        (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
        [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
        (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides → EuclideanJetLayers U O → ℝ)
        (_hg : ∀ w, Continuous (g w)) (_hg0 : ∀ w z, 0 ≤ g w z)
        (_hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
          (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
          (euclideanCoefficientJetMap U
            (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x w)
            (allocatedPhysicalCubeDirections B U b S x w) rows) =
          realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) (g w))
    {W τ C₀ Cg Z growth l : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hC₀ : 1 ≤ C₀) (_hLC : (S.value : ℝ) ≤ C₀) (_hWC : W ≤ C₀)
    (_hCg : 0 ≤ Cg) (_hZ : 1 / 2 ≤ Z)
    (_hgrowth : growth ≤ Real.exp P) (_hWscale : W ≤ growth * (S.value : ℝ))
    (_hl : 0 ≤ l) (_hC₀l : C₀ ≤ Real.exp l) (_hWl : W ≤ Real.exp l)
    (_hCgl : Cg ≤ Real.exp l)
    (_hentryl : allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ Real.exp l)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp l)
    (_hql : ∀ t, (q t : ℝ) ≤ Real.exp l) (_hτl : τ⁻¹ ≤ Real.exp l),
    let Centry := allocatedPhysicalEntryBudget B U b S (fun _ => 0)
    let δsp := normalizedTupleRadius X selection M P (E + 1) W
    let mesh := δsp / 4
    let ρ := normalizedTupleResolution X indices selection M P (E + 1) C₀ W Cg Centry
    0 < δsp ∧ 0 < mesh ∧ 0 < ρ ∧
    δsp⁻¹ ≤ Real.exp (3 * normalizedTupleLateBudget X indices selection P (E + 1) l + 8) ∧
    mesh⁻¹ ≤ Real.exp (3 * normalizedTupleLateBudget X indices selection P (E + 1) l + 8) ∧
    ρ ≤ Real.exp (3 * normalizedTupleLateBudget X indices selection P (E + 1) l + 8) ∧
    ∀ (small : ℝ) (_hsmall : 0 < small) (_hsmallMesh : small ≤ mesh)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hside : ∀ t, Real.exp (normalizedTupleSideLog X indices selection P (E + 1) l) ≤ (N t : ℝ))
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N) z)
    (point : (X → Unit ⊕ Fin dim → ℤ) → EuclideanJetLayers U O)
    (test : (X → Unit ⊕ Fin dim → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
    (_hcap : ∀ y v, g y (point v) ≤ Cg)
    (_hreferenceMass : ∀ y y₀ (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q),
      (∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
        g y (point (physicalResidueReconstruction
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
          (allocatedPhysicalCubeDirections B U b S x y₀) base
          (boundedColumnResidueRepresentative q a) q v))) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
          (∏ t, ∏ _i : Unit ⊕ Fin dim, trimmedSpatialRootScale τ N q t)),
    allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference hb o bW d
      N hW small base cells point test η (Z * Real.exp (-(E + 3))) →
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW small base cells point test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW small base cells point test Z δideal‖ ≤ Real.exp (-(E + 3)) →
    ‖allocatedProjectedTupleSource B U b S x X q g N hN hW hτ hξ base cells hmass point test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW small base cells point test Z δideal‖ ≤ Real.exp (-E)

theorem allocatedFixedData_chosen_projected_ideal_mesh {P E η : ℝ} (δideal : ℝ≥0)
    (hsource : AllocatedFixedDataSourceAt B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d η) :
    AllocatedChosenProjectedIdealMeshAt B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d P E η δideal := by
  unfold AllocatedChosenProjectedIdealMeshAt
  intro hP hE hmP hdimP hGP hXP hMP hmodulus hqpos hσ1 indices ξ hξ
  have hE1 : 0 ≤ E + 1 := by linarith
  obtain ⟨_hξ, hξ1, hξlog, hchoices⟩ := normalizedTupleSpatialChoices
    (N := indices) (X := X) (m := m) selection hM hP hE1 hmP hdimP hGP hXP hMP
  refine ⟨hξ1, hξlog, ?_⟩
  intro _ _ _ _ C hC hchart hsmall μ _ _ ν _ _ g hg hg0 hlaw
    W τ C₀ Cg Z growth l hW hτ hbudget hC₀ hLC hWC hCg hZ hgrowth hWscale
    hl hC₀l hWl hCgl hentryl hprofile hql hτl Centry δsp mesh ρ
  have hCentry : 0 ≤ Centry := zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U b S (fun _ => 0))
  have hC₀0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hS1 : (1 : ℝ) ≤ S.value := by exact_mod_cast (Nat.succ_le_iff.mpr S.positive)
  obtain ⟨hδ, _hδ1, hmesh, hρ, hmeshSize, hρ8, hshift, hmove, hboundary, hspatial⟩ :=
    hchoices hC₀0 hW hS1 hCg hCentry hgrowth hWscale
  have hqcard : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ P := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hdimP
  obtain ⟨hδlog, hmeshlog, hρlog⟩ := normalizedTupleLateParameters_bound X indices selection
    hP hE1 hl hM hMP hqcard hGP hXP hC₀0 hW hCentry hC₀l hWl hCgl hentryl hprofile
  refine ⟨hδ, hmesh, hρ, hδlog, hmeshlog, hρlog, ?_⟩
  intro small hsmallMeshPos hsmallMesh N hN hside base cells hmass point test htest hcap hreferenceMass htail hideal
  have hphysicalSize (t : X) : 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ) :=
    normalizedTupleSpatialSize X indices selection hP hE1 hl hM hmP hdimP hGP hXP hMP
      hC₀0 hW hCg hCentry hC₀l hWl hCgl hentryl hprofile (Nat.cast_nonneg _) (hql t)
      hτ hτl (hside t)
  have hZpos : 0 < Z := by linarith
  have hmassEstimate := hsource hqpos hσ1 C hC hchart hsmall μ ν g hg hg0 hlaw N hN
    hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hphysicalSize hmeshSize hρ8 hδ.le
    (by simpa only [mul_assoc] using hshift) hmove hsmallMeshPos base cells hmass point test htest hCg hZpos hcap hreferenceMass
  have htail' : allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference hb o bW d
      N hW small base cells point test η (Z * normalizedSpatialShare (E + 1)) := by
    simpa only [normalizedSpatialShare, show (E + 1) + 2 = E + 3 by ring] using htail
  have hscalar := allocatedRefinedTupleMassEstimate_scalar B U b hR hσ S x rows X hM selection hx
    modulus s hA q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δsp small
    base cells hmass point test Cg Z η hZpos hmassEstimate htail'
  have hspatialSmall := mul_le_mul_of_nonneg_right
    (allocatedTupleSpatialError_mono_mesh (Fintype.card X) selection indices M modulus
      hC₀0 hρ.le hξ.le hW hδ.le hsmallMesh)
    (show 0 ≤ coarseReferenceMassConstant dim X W S.value from by
      have hprofile0 := smoothProbabilityProfile_pos_zero
      unfold coarseReferenceMassConstant
      positivity)
  have hcomparison := allocatedRefinedTupleDifference_exp_bound B U b hR hσ S x rows X hM selection hx
    modulus s hA q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δsp small
    base cells hmass point test Cg Z hZ hscalar hboundary (hspatialSmall.trans (hspatial modulus hmodulus))
  rw [allocatedRefinedTupleDifference_decomposition] at hcomparison
  have hsmall : Real.exp (-(E + 1)) + Real.exp (-(E + 3)) ≤ Real.exp (-E) := by
    have hmono : Real.exp (-(E + 3)) ≤ Real.exp (-(E + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ 2 * Real.exp (-(E + 1)) := by linarith
      _ ≤ Real.exp 1 * Real.exp (-(E + 1)) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hcomparison hideal)).trans hsmall

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

universe uX

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "rows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type uX) [Fintype X] [DecidableEq X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j : Fin m, BoundedBooleanJet (Fin dim) (j.val + 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j : Fin m, ((scalarKernelIntegerJet x (j.val + 1)
  (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j : Fin m, Matrix (BoundedBooleanJet (Fin dim) (j.val + 1))
    (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

def AllocatedChosenOriginalIdealMeshAt (Pbase : ℝ) (Kproj : ℕ) (P E η : ℝ) (δideal : ℝ≥0) : Prop :=
    ∀ (_hP : 0 ≤ P) (_hE : 0 ≤ E)
    (_hmP : ((m + 1 : ℕ) : ℝ) ≤ P) (_hdimP : ((dim + 1 : ℕ) : ℝ) ≤ P)
    (_hGP : (Fintype.card G : ℝ) ≤ P) (_hXP : (Fintype.card X : ℝ) ≤ P)
    (_hMP : (M : ℝ) ≤ Real.exp P) (_hmodulus : modulus ≤ M ^ (m + 1))
    (_hqpos : ∀ t, 0 < q t) (_hσ1 : ∀ j, σ j ≤ 1),
    let indices := PrincipalTupleIndex B (layerSamplerDegree I n)
    let ξ := normalizedTupleNarrowWidth X indices selection M P (E + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection M P (E + 2)
    ξ ≤ 1 ∧ ξ⁻¹ ≤ Real.exp (normalizedTupleWidthLog indices selection P (E + 2)) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
        [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
        (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j)
        (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
        (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) C 1 j)
        (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
        [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
        (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
        [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
        (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides → EuclideanJetLayers U jets → ℝ)
        (_hg : ∀ w, Continuous (g w)) (_hg0 : ∀ w z, 0 ≤ g w z)
        (_hlaw : ∀ w, (realDensityMeasure μ (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
          (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d z))).map
          (euclideanCoefficientJetMap U
            (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x w)
            (allocatedPhysicalCubeDirections B U b S x w) rows) =
          realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : jets j => ν j))) (g w))
        (_hprojection : AllocatedOriginalSourceProjectionAt.{uX} B U b hR hσ S x hb o d g Pbase Kproj)
    {W τ C₀ Cg Z growth l : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hC₀ : 1 ≤ C₀) (_hLC : (S.value : ℝ) ≤ C₀) (_hWC : W ≤ C₀)
    (_hCg : 0 ≤ Cg) (_hZ : 1 / 2 ≤ Z)
    (_hgrowth : growth ≤ Real.exp P) (_hWscale : W ≤ growth * (S.value : ℝ))
    (_hl : 0 ≤ l) (_hC₀l : C₀ ≤ Real.exp l) (_hWl : W ≤ Real.exp l)
    (_hCgl : Cg ≤ Real.exp l)
    (_hentryl : allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ Real.exp l)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp l)
    (_hql : ∀ t, (q t : ℝ) ≤ Real.exp l) (_hτl : τ⁻¹ ≤ Real.exp l),
    let Centry := allocatedPhysicalEntryBudget B U b S (fun _ => 0)
    let δsp := normalizedTupleRadius X selection M P (E + 2) W
    let mesh := δsp / 4
    let ρ := normalizedTupleResolution X indices selection M P (E + 2) C₀ W Cg Centry
    0 < δsp ∧ 0 < mesh ∧ 0 < ρ ∧
    δsp⁻¹ ≤ Real.exp (3 * normalizedTupleLateBudget X indices selection P (E + 2) l + 8) ∧
    mesh⁻¹ ≤ Real.exp (3 * normalizedTupleLateBudget X indices selection P (E + 2) l + 8) ∧
    ρ ≤ Real.exp (3 * normalizedTupleLateBudget X indices selection P (E + 2) l + 8) ∧
    ∀ (small : ℝ) (_hsmall : 0 < small) (_hsmallMesh : small ≤ mesh)
    {Q : ℝ} (_hPbaseQ : Pbase ≤ Q) (_hlQ : l ≤ Q) (_hEQ : E + 1 ≤ Q)
    (_hwidthQ : normalizedTupleWidthLog indices selection P (E + 2) ≤ Q)
    (_hXQ : (Fintype.card X : ℝ) ≤ Q)
    (_hdimQ : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Q),
    ∀ (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hside : ∀ t, Real.exp (normalizedTupleSideLog X indices selection P (E + 2) l) ≤ (N t : ℝ))
    (_hsizeProj : ∀ t, Real.exp ((Q + Kproj) ^ Kproj) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Q + Kproj) ^ Kproj) ≤ rank)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N) z)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1),
    let point := physicalCubeEuclideanSample U d poly hmem
    let siteTest := physicalCubeSiteTest test
    ∀
    (_hcap : ∀ y v, g y (point v) ≤ Cg)
    (_hreferenceMass : ∀ y y₀ (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q),
      (∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
        g y (point (physicalResidueReconstruction
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
          (allocatedPhysicalCubeDirections B U b S x y₀) base
          (boundedColumnResidueRepresentative q a) q v))) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
          (∏ t, ∏ _i : Unit ⊕ Fin dim, trimmedSpatialRootScale τ N q t)),
    allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference hb o bW d
      N hW small base cells point siteTest η (Z * Real.exp (-(E + 4))) →
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW small base cells point siteTest Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW small base cells point siteTest Z δideal‖ ≤ Real.exp (-(E + 4)) →
    ‖allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
        siteTest Z poly hmem -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW small base cells point siteTest Z δideal‖ ≤ Real.exp (-E)

theorem allocatedFixedData_chosen_original_ideal_mesh {Pbase P E η : ℝ} {Kproj : ℕ} (δideal : ℝ≥0)
    (hsource : AllocatedFixedDataSourceAt B U b hR hσ S x rows X hM selection hx modulus s hA
      q reference residue hb o bW d η) :
    AllocatedChosenOriginalIdealMeshAt B U b hR hσ S x X hM selection hx modulus s hA
      q reference residue hb o bW d Pbase Kproj P E η δideal := by
  have hchosen := allocatedFixedData_chosen_projected_ideal_mesh B U b hR hσ S x rows X hM selection hx
    modulus s hA q reference residue hb o bW d (P := P) (E := E + 1) δideal hsource
  unfold AllocatedChosenProjectedIdealMeshAt at hchosen
  simp only [show (E + 1) + 1 = E + 2 by ring, show (E + 1) + 3 = E + 4 by ring] at hchosen
  unfold AllocatedChosenOriginalIdealMeshAt
  intro hP hE hmP hdimP hGP hXP hMP hmodulus hqpos hσ1 indices ξ hξ
  obtain ⟨hξ1, hξlog, hchosen⟩ :=
    hchosen hP (by linarith : 0 ≤ E + 1) hmP hdimP hGP hXP hMP hmodulus hqpos hσ1
  refine ⟨hξ1, hξlog, ?_⟩
  intro _ _ _ _ C hC hchart hsmall μ _ _ ν _ _ g hg hg0 hlaw hprojection
    W τ C₀ Cg Z growth l hW hτ hbudget hC₀ hLC hWC hCg hZ hgrowth hWscale
    hl hC₀l hWl hCgl hentryl hprofile hql hτl Centry δsp mesh ρ
  obtain ⟨hδ, hmesh, hρ, hδlog, hmeshlog, hρlog, hcomparison⟩ :=
    hchosen C hC hchart hsmall μ ν g hg hg0 hlaw hW hτ hbudget hC₀ hLC hWC hCg hZ
      hgrowth hWscale hl hC₀l hWl hCgl hentryl hprofile hql hτl
  refine ⟨hδ, hmesh, hρ, hδlog, hmeshlog, hρlog, ?_⟩
  intro small hsmallMeshPos hsmallMesh Q hPbaseQ hlQ hEQ hwidthQ hXQ hdimQ N hN hside hsizeProj poly hpoly hmem rank hrank hRank
    base cells hcells hmass test htest point siteTest hcap hreferenceMass htail hideal
  have htest' : ∀ v, ‖siteTest v‖ ≤ 1 := physicalCubeSiteTest_norm_le test htest
  have hprojected := hcomparison small hsmallMeshPos hsmallMesh N hN hside base cells hmass point siteTest htest' hcap
    hreferenceMass htail hideal
  have hlExp := Real.exp_le_exp.mpr hlQ
  have horiginal := hprojection hPbaseQ (by linarith : 1 ≤ Q) hXQ hdimQ
    poly hpoly hmem base q hqpos (fun t => (hql t).trans hlExp) hW hbudget
    (hWl.trans hlExp) hτ (hτl.trans hlExp) hξ hξ1
    (hξlog.trans (Real.exp_le_exp.mpr hwidthQ)) N hN hsizeProj hrank hRank test htest cells hcells hZ hmass
  have hsum : Real.exp (-Q) + Real.exp (-(E + 1)) ≤ Real.exp (-E) := by
    have hmono : Real.exp (-Q) ≤ Real.exp (-(E + 1)) :=
      Real.exp_le_exp.mpr (neg_le_neg hEQ)
    calc
      _ ≤ 2 * Real.exp (-(E + 1)) := by linarith
      _ ≤ Real.exp 1 * Real.exp (-(E + 1)) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add horiginal hprojected)).trans hsum

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

section FixedScale

variable {J : Fin m → Type uGeom} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

def AllocatedOriginalPrescribedMeshAtScale (D Psp E e pNum : ℝ) (δ : ℝ≥0)
    (A T Kproj Kideal : ℕ) : Prop :=
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let error := allocatedReferenceIdealError m D Psp (E + 4)
  let gainLog := allocatedProfileGainLog m D Psp w
  let S := allocatedIdealScale (G := G) B U b hR hσ D pNum e w error
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  let Pbase := allocatedIdealSourceBudget m D pNum e w error
  let l := allocatedSpatialLateLog (G := G) B Pbase Pbase
  let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
  let Q := allocatedSourceSamplingBudget m dim A Pbase E l F
  let K := max T (max Kproj Kideal)
  (S.value : ℝ) ≤ Real.exp lengthLog ∧
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1) (_hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
  ∃ (d : ℕ) (hd : 0 < d),
    let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((Pbase + A) ^ A) ∧
  ∀ (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    ∀ (_hmodulusSize : modulus ≤ Mk ^ (m + 1))
      (_hspatialPeriod : ∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection))
      (_hcoefficientPeriod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range),
    ∃ (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0),
    (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (jetRows j) (s j) (hA j) (1 / (Mk : ℝ))) ∧
    ∀ (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1 ↪ B a.val)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Kcov : Fin m → Type uCover} [∀ j, Fintype (Kcov j)]
    (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type uSpace} [Fintype X] [DecidableEq X]
    (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (q : X → ℕ) (_hq : ∀ t, 0 < q t) (_hqPsp : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let refined := residueRefinedPeriod modulus q
    ∃ hRefined : 0 < refined,
    let : NeZero refined := ⟨hRefined.ne'⟩
    (∀ t, q t * modulus ∣ refined) ∧
    (refined : ℝ) ≤ Real.exp ((m + 1 : ℕ) * Psp + Fintype.card X * Psp) ∧
    ∃ hsize : ∀ a, (Fintype.card (Fin dim) + 1) * refined ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S) a,
    ∃ (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
    (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
    (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
      ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u jetRows j v) modulus = residue u r j) ∧
    let W := allocatedPhysicalRootBudget B U b S (fun _ => 0)
    let hW := allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
    let indices := PrincipalTupleIndex B (layerSamplerDegree I n)
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp (E + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp (E + 2)
    let mesh := normalizedTupleRadius X selection Mk Psp (E + 2) W / 4
    ∀ (small : ℝ) (_hsmall : 0 < small) (_hsmallMesh : small ≤ mesh)
    {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Q + K) ^ K) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Q + K) ^ K) ≤ rank)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (Z : ℝ) (_hZ : 1 / 2 ≤ Z),
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N) z,
    ‖allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest test) Z poly hmem -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus q reference residue hb o bW d
        N hW small base cells (physicalCubeEuclideanSample U d poly hmem) (physicalCubeSiteTest test) Z δ‖ ≤
      Real.exp (-E)

end FixedScale

def AllocatedOriginalPrescribedMeshAt (D Psp E e t : ℝ) (δ : ℝ≥0) (A T Kproj Kideal : ℕ) : Prop :=
  ∀ (_hmPsp : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hGPsp : (Fintype.card G : ℝ) ≤ Psp)
    (_hvarsGrowth : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp Psp)
    {J : Fin m → Type uGeom} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t)
    {pNum : ℝ} (_hPspNum : Psp ≤ pNum)
    (_hcount : ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp pNum)
    (_herrorNum : profileReferenceErrorLog Psp (E + 4) ≤ pNum)
    (_hRefineNum : (m + 1 : ℕ) * Psp + Psp ^ 2 + (dim + 1 : ℕ) ≤ pNum)
    (_hRP : ∀ j, R j ≤ Real.exp pNum) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp pNum)
    (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp pNum),
  AllocatedOriginalPrescribedMeshAtScale.{uG,uI,uB,uGeom,uCover,uSpace}
    (G := G) (dim := dim) B U b hR hσ D Psp E e pNum δ A T Kproj Kideal

theorem allocatedReferencePrescribedIdealAt_original_mesh_of_family
    {D Psp E e t : ℝ} {δ : ℝ≥0} {Kideal : ℕ}
    (hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) (he : 0 ≤ e) (ht1 : t ≤ 1) (hKideal : 2 ≤ Kideal)
    (hselected : AllocatedReferencePrescribedIdealAt.{uG, uI, uB, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp (E + 4) e t δ Kideal) :
    ∀ {A T Kproj : ℕ}, 2 ≤ T → 2 ≤ Kproj →
      AllocatedIdealDensitySourceFamilyAt.{uSpace,uG,uI,uB,uGeom} m dim A T Kproj →
      AllocatedOriginalPrescribedMeshAt.{uG,uI,uB,uGeom,uCover,uSpace}
        (G := G) (dim := dim) B D Psp E e t δ A T Kproj Kideal := by
  intro A T Kproj hT hKproj hfamily
  unfold AllocatedOriginalPrescribedMeshAt
  intro hmPsp hdimPsp hGPsp hvarsGrowth J _ U b R σ hR hσ hσt
    pNum hPspNum hcount herrorNum hRefineNum hRP hRi hσi
  unfold AllocatedOriginalPrescribedMeshAtScale
  intro w error gainLog S lengthLog Pbase l F Q K
  have hpNum : 0 ≤ pNum := hPsp.trans hPspNum
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have herror : 0 ≤ error := allocatedReferenceIdealError_nonneg m hdim.nonneg hPsp (by linarith)
  have hgain : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  have hlength : 0 ≤ lengthLog := by
    have h := allocatedIdealScaleInput_bounds m hdim.nonneg hpNum he hw herror
    exact h.2.1.trans h.2.2.2.2.2
  have hinput := (allocatedActualProfileInput_bounds m hdim.nonneg hpNum he hgain hlength).1
  have hF : 0 ≤ F := by
    have hlog := allocatedProfileErrorLog_nonneg hinput
    dsimp only [F, allocatedProfileFourierOutput, allocatedProfileFourierInput]
    positivity
  obtain ⟨_hPbase1, _hDPbase, hpBase, _hLBase, _hWBase⟩ :=
    allocatedIdealSourceBudget_bounds m hdim.nonneg hpNum he hw herror
  have hPspBase : Psp ≤ Pbase := hPspNum.trans hpBase
  obtain ⟨hS, hselected⟩ := hselected hmPsp hdimPsp hGPsp U b hR hσ hσt
    hPspNum hcount herrorNum hRefineNum hRP hRi hσi
  obtain ⟨_hSfamily, hfamily⟩ := hfamily B U b hR hσ hdim hpNum he hw herror hRi hσi
  refine ⟨hS, ?_⟩
  intro x Mk hMk selection hx hqDim hMkPsp
  obtain ⟨d, hd, hdb, hfamily⟩ := hfamily x hx.2
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro modulus hmodulus
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  intro _ hmodulusSize hspatialPeriod hcoefficientPeriod
  obtain ⟨s, hA, hinverse, hselected⟩ :=
    hselected x hMk selection hx hqDim hMkPsp modulus hmodulus
      hmodulusSize hspatialPeriod hcoefficientPeriod
  refine ⟨s, hA, hinverse, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hsmall μ _ _ ν _ _
    X _ _ hXPsp q hq hqPsp refined
  have hσ1 (j) : σ j ≤ 1 := (hσt j).trans ht1
  have hjet := allocatedPhysicalChartRadius_bound (G := G) B (Fin dim) Cinv hCinv
    (le_refl 1) (fun j => (hR j).le) hsmall (le_refl 1) (le_refl 1)
  have hsmallDensity := allocatedJetRadius_implies_chartRadius (B := B) (hR := hR)
    (le_refl 1) Cinv hCinv hjet
  obtain ⟨hnum, g, hgc, hgb, _hgi, _hgm, hglaw, _hproject, horiginal, hdata⟩ :=
    hfamily hb o C V hC hV hCp hVp hσ1 Cinv hCinv hchart hsmallDensity μ ν
  obtain ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, _hpointwise,
    hsource, hideal⟩ := hselected block hb o bW d C V hC hV ν hXPsp q hq hqPsp
  let : NeZero (residueRefinedPeriod modulus q) := ⟨hRefined.ne'⟩
  refine ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, ?_⟩
  intro W hW indices ξ hξ mesh small hsmallMeshPos hsmallMesh τ hτ hτP N hN hsizeN poly hpoly hmem rank hrank hRank
    base cells hcells test htest Z hZ
  let C₀ : ℝ := 1 + (S.value : ℝ) + W
  let cap : ℝ := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
    Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
  let Centry := allocatedPhysicalEntryBudget B U b S (fun _ => 0)
  let ρ := normalizedTupleResolution X indices selection Mk Psp (E + 2) C₀ W cap Centry
  have hcap : 0 ≤ cap := pow_nonneg (NNReal.coe_nonneg _) _
  obtain ⟨_hW, hl, hBaseL, hC₀, hLC, hWC, hC₀l, hcapl, hentryl, hWl, hprofilel⟩ :=
    AllocatedSourceNumerics.late_bounds B U b S C V hnum hR hσ
  have hWscale : W ≤ (Fintype.card (LayerSamplerVariables G I n B) : ℝ) * S.value := by
    simp only [W, allocatedPhysicalRootBudget, Int.cast_zero, abs_zero, Finset.sum_const_zero, zero_add, le_refl]
  have hPspL : Psp ≤ l := hPspBase.trans hBaseL
  have hql (a : X) : (q a : ℝ) ≤ Real.exp l := (hqPsp a).trans (Real.exp_le_exp.mpr hPspL)
  have hτl : τ⁻¹ ≤ Real.exp l := by
    simpa only [one_div] using hτP.trans (Real.exp_le_exp.mpr (hpBase.trans hBaseL))
  have hE2 : 0 ≤ E + 2 := by linarith
  have hS1 : (1 : ℝ) ≤ S.value := by exact_mod_cast Nat.succ_le_iff.mpr S.positive
  have hentry : 0 ≤ Centry := zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U b S (fun _ => 0))
  obtain ⟨_hξ, hξ1, _hξlog, hchoices⟩ := normalizedTupleSpatialChoices
    (N := indices) (X := X) (m := m) selection hMk hPsp hE2 hmPsp hdimPsp hGPsp hXPsp hMkPsp
  obtain ⟨_hδ, _hδ1, _hmesh, hρ, _hmeshSize, hρ8, hshift, _hmove, _hboundary, _hspatial⟩ :=
    hchoices (zero_le_one.trans hC₀) hW hS1 hcap hentry hvarsGrowth hWscale
  have hqdimBase : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ Pbase := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using
      hdimPsp.trans hPspBase
  have hXBase : (Fintype.card X : ℝ) ≤ Pbase := hXPsp.trans hPspBase
  obtain ⟨_hQ1, hBaseQ, hE1Q, hlQ, _hFQ, hJetQ, hProdQ, _hWidthQ, _hSideQ⟩ :=
    allocatedSourceSamplingBudget_bounds m dim A hnum.nonneg hE hl hF
  obtain ⟨hwidthQ, hsideQ, hdimQ⟩ := allocatedSourceSamplingBudget_spatial m A X indices selection
    hPsp hE hl hF hPspBase hqdimBase hnum.variable_count hXBase
  have hXQ := hXBase.trans hBaseQ
  have hOptionBase : (Fintype.card (Option (Fin dim)) : ℝ) ≤ Pbase := by
    simpa only [Fintype.card_option, Fintype.card_fin, Fintype.card_sum, Fintype.card_unit, Nat.add_comm 1]
      using hqdimBase
  have hsmallDim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Q := by
    calc
      _ = (Fintype.card (Option (Fin dim)) : ℝ) * Fintype.card X := by
        simp only [Fintype.card_prod, Nat.cast_mul]
      _ ≤ Pbase * Pbase := mul_le_mul hOptionBase hXBase (Nat.cast_nonneg _) hnum.nonneg
      _ ≤ (Pbase + 1) * Pbase := mul_le_mul_of_nonneg_right (by linarith) hnum.nonneg
      _ ≤ Q := hProdQ
  obtain ⟨hQcut, hMassCut, hProjCut, hIdealCut⟩ := allocatedSourceSamplingBudget_cutoffs m dim A
    hnum.nonneg hE hl hF T Kproj Kideal (Nat.le_trans (by decide) hT)
      (Nat.le_trans (by decide) hKproj) (Nat.le_trans (by decide) hKideal)
  have hside (a : X) : Real.exp (normalizedTupleSideLog X indices selection Psp (E + 2) l) ≤ (N a : ℝ) :=
    (Real.exp_le_exp.mpr (hsideQ.trans hQcut)).trans (hsizeN a)
  have hphysical (a : X) : 8 * (1 + W) * (q a : ℝ) * ρ ≤ (ξ * τ) * (N a : ℝ) :=
    normalizedTupleSpatialSize X indices selection hPsp hE2 hl hMk hmPsp hdimPsp hGPsp hXPsp hMkPsp
      (zero_le_one.trans hC₀) hW hcap hentry hC₀l hWl hcapl hentryl hprofilel (Nat.cast_nonneg _) (hql a)
      hτ hτl (hside a)
  have hshift' : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ := by
    simpa only [mul_assoc] using hshift
  obtain ⟨hmass, _hphysicalCap⟩ := exists_selectedResidue_physical_cap
    (fun _ : LayerSamplerVariables G I n B => 0) q hq cells hcells
    (narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N)
    (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN)
    (fun z => hρ8.trans (narrowTrimmedSpatial_residue_width_lower hW hτ hξ1 hρ.le N q hN hq hphysical z))
  refine ⟨hmass, ?_⟩
  have hmassReference := fun y y₀ a => (hdata y).2 hJetQ hXQ hsmallDim poly hpoly hmem N q hq
    hW hτ hξ1 hρ (hτP.trans (Real.exp_le_exp.mpr (hpBase.trans hBaseQ)))
    (fun a => (hqPsp a).trans (Real.exp_le_exp.mpr (hPspBase.trans hBaseQ)))
    (fun a => (Real.exp_le_exp.mpr hMassCut).trans (hsizeN a)) hrank
    ((Real.exp_le_exp.mpr hMassCut).trans hRank) hphysical hρ8 hshift' y₀ base a
  have htest' := physicalCubeSiteTest_norm_le test htest
  have htailIdeal := hideal N hN hW hτ hξ hξ1 hρ hphysical hρ8 hshift' le_rfl base cells hmass
    poly hpoly hmem hCp hVp hτP small hsmallMeshPos hvarsGrowth hWscale
    (fun a => (Real.exp_le_exp.mpr hIdealCut).trans (hsizeN a)) hrank
    ((Real.exp_le_exp.mpr hIdealCut).trans hRank) (physicalCubeSiteTest test) htest' Z hZ
  have hcomparison := allocatedFixedData_chosen_original_ideal_mesh B U b hR hσ S x X hMk selection hx
    modulus s hA q reference residue hb o bW d (Pbase := Pbase) (Kproj := Kproj) (P := Psp) (E := E) δ hsource
  obtain ⟨_hξ1', _hξlog', hcomparison⟩ :=
    hcomparison hPsp hE hmPsp hdimPsp hGPsp hXPsp hMkPsp hmodulusSize hq hσ1
  obtain ⟨_hδ', _hmesh', _hρ', _hδlog, _hmeshlog, _hρlog, hcomparison⟩ :=
    hcomparison Cinv hCinv hchart hsmall μ ν g hgc (fun y z => (hgb y z).1) hglaw horiginal
      hW hτ le_rfl hC₀ hLC hWC hcap hZ hvarsGrowth hWscale hl hC₀l hWl hcapl hentryl hprofilel hql hτl
  exact hcomparison small hsmallMeshPos hsmallMesh hBaseQ hlQ hE1Q hwidthQ hXQ hdimQ N hN hside
    (fun a => (Real.exp_le_exp.mpr hProjCut).trans (hsizeN a)) poly hpoly hmem hrank
    ((Real.exp_le_exp.mpr hProjCut).trans hRank) base cells hcells hmass test htest
    (fun y v => (hgb y (physicalCubeEuclideanSample U d poly hmem v)).2)
    hmassReference htailIdeal.1 htailIdeal.2

theorem allocatedReferencePrescribedIdealAt_original_mesh
    {D Psp E e t : ℝ} {δ : ℝ≥0} {Kideal : ℕ}
    (hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) (he : 0 ≤ e) (ht1 : t ≤ 1) (hKideal : 2 ≤ Kideal)
    (hselected : AllocatedReferencePrescribedIdealAt.{uG, uI, uB, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp (E + 4) e t δ Kideal) :
    ∃ A T Kproj : ℕ, 2 ≤ A ∧ 2 ≤ T ∧ 2 ≤ Kproj ∧
      AllocatedOriginalPrescribedMeshAt.{uG, uI, uB, uGeom, uCover, uSpace}
        (G := G) (dim := dim) B D Psp E e t δ A T Kproj Kideal := by
  obtain ⟨A, T, Kproj, hAconst, hT, hKproj, hfamily⟩ :=
    exists_allocated_ideal_density_source_family.{uSpace, uG, uI, uB, uGeom} m dim
  exact ⟨A, T, Kproj, hAconst, hT, hKproj,
    allocatedReferencePrescribedIdealAt_original_mesh_of_family B
      hdim hPsp hE he ht1 hKideal hselected hT hKproj hfamily⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedUniformReferencePrescribed
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

variable (m dim : ℕ)
local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

theorem exists_uniform_allocated_reference_actual_ideal :
    ∃ K : ℕ, 2 ≤ K ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
    (ψ : ℝ → ℝ) (_hψ : ContDiff ℝ ∞ ψ) (_hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (_hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (_hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (_hLip : LipschitzWith A ψ) (_hTransition : LipschitzWith T Real.smoothTransition)
    {D Psp E : ℝ} (_hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (_hPsp : 0 ≤ Psp) (_hE : 0 ≤ E),
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a)) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          AllocatedReferenceActualIdealAt.{uG,uI,uB,uJ,uQ,uX} (G := G) (dim := dim) B D Psp E e gainLog t δ K := by
  obtain ⟨K, hK, hwindow⟩ :=
    exists_allocated_reference_ideal_sampling.{uG,uI,uB,uJ,uQ,uX} m dim
  refine ⟨K, hK, ?_⟩
  intro G _ _ I _ n B _ ψ hψ hrange hzero hone A T hLip hTransition D Psp E hdim hPsp hE
  let target := profileReferenceErrorLog Psp E
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    dsimp [target, profileReferenceErrorLog]
    linarith
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  let gainLog := allocatedProfileGainLog m D Psp w
  have hgainLog : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
  have he : 0 ≤ e := physicalIdealSmoothingLog_nonneg (layerSamplerDegree I n) A T htarget hgainLog
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcontrol⟩ :=
    exists_allocated_actual_profile_sampling_data (G := G) (α := Fin dim) (O := jets) B
      ψ hψ hrange hzero hone A T hLip hTransition hdim htarget hPsp hw
  refine ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_⟩
  intro hmPsp hdimPsp hGPsp J _ U b R σ hR hσ hσt S x Mk hMk selection hx hqDim s hA block hi
    _ hb o Q _ bW d _ C V hC hV ν _ _ modulus _ hperiod hperiodSp X _ _ q hq _ reference residue
    N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget base cells hmass p hp hm
    pNum lengthLog Rrank hpNum hPspNum herrorNum hRP hRi hσi hcount hlengthLog hlength hmeshLarge hCp hVp
    hX hdimNum hτP hstride spatialMesh hspatialMesh hMkPsp hperiodM Dsp hXPsp hDsp hWscale
    input Pout hsize hrank hRank test htest Z hZ
  let Cm : ℝ≥0 := ⟨(layerKernelIndexBound m Mk : ℝ), Nat.cast_nonneg _⟩
  have hCmw : (Cm : ℝ) ≤ Real.exp w := layerKernelIndexBound_le_exp m hMkPsp
  have hMkNum : (Mk : ℝ) ≤ Real.exp pNum := hMkPsp.trans (Real.exp_le_exp.mpr hPspNum)
  have hgrid := allocatedIdealGridEnvelope_nonneg m hdim.nonneg hpNum he
  have hD : 0 ≤ D := hdim.nonneg
  have hmeshCost : 0 ≤ gainLog + allocatedIdealMeshEnvelope m D pNum e := by
    unfold allocatedIdealMeshEnvelope
    positivity
  have hmesh0 := (physicalIdealErrorShare_pos target (gainLog + allocatedIdealMeshEnvelope m D pNum e)).le
  have hmesh1 := physicalIdealErrorShare_le_one htarget hmeshCost
  have hmesh := physicalIdealErrorShare_scale_mesh (layerTailDegree m) htarget hmeshCost hmeshLarge
  have haccuracy := profileReferenceAccuracy_bounds hPsp hE
  have hδF : (profileReferenceAccuracy Psp E)⁻¹ ≤ Real.exp pNum :=
    haccuracy.2.2.le.trans (Real.exp_le_exp.mpr herrorNum)
  obtain ⟨hPout, hdata⟩ := hcontrol U b hR hσ hσt S x jetRows
    (fun _ => Subtype.val_injective) (fun _ z => z.property) block s hA hMk hi
    hpNum hMkNum hRP hRi hσi hcount hmesh0 hmesh1 hmesh le_rfl hb o bW modulus hperiodM hMkPsp
    Cm hCmw hlengthLog hlength C V hCp hVp hδF
  have haccuracyPout : 1 / profileReferenceAccuracy Psp E ≤ Real.exp Pout := by
    simpa only [one_div] using hδF.trans (Real.exp_le_exp.mpr hPout)
  have hperiodPsp := coefficientErrorPeriod_exp_sq hPsp hmPsp hMkPsp hperiodM
  exact hwindow B U b hR hσ S x hMk selection hx hqDim s hA δ hb o bW d C V hC hV ν
    modulus hperiod hperiodSp q hq reference residue N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift
    hbudget base cells hmass p hp hm (hpNum.trans hPout) (hX.trans hPout) (hdimNum.trans hPout)
    (hτP.trans (Real.exp_le_exp.mpr hPout)) (fun a => (hstride a).trans (Real.exp_le_exp.mpr hPout))
    haccuracy.1 haccuracyPout hsize hrank hRank spatialMesh hspatialMesh
    haccuracy.1 hPsp hMkPsp hperiodPsp hdimPsp hGPsp hXPsp hDsp hWscale le_rfl le_rfl le_rfl
    hdata test htest Z hZ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

variable (m dim : ℕ)
local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

theorem exists_uniform_allocated_reference_prescribed_flexible :
    ∃ K : ℕ, 2 ≤ K ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
    (ψ : ℝ → ℝ) (_hψ : ContDiff ℝ ∞ ψ) (_hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (_hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (_hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (_hLip : LipschitzWith A ψ) (_hTransition : LipschitzWith T Real.smoothTransition)
    {D Psp E : ℝ} (_hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (_hPsp : 0 ≤ Psp) (_hE : 0 ≤ E),
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a)) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          ∀ (e' t' : ℝ), e ≤ e' → t' ≤ t →
          AllocatedReferencePrescribedIdealAt.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B D Psp E e' t' δ K := by
  obtain ⟨K, hK, hactual⟩ :=
    exists_uniform_allocated_reference_actual_ideal.{uG,uI,uB,uJ,uQ,uX} m dim
  obtain ⟨Ktail, hKtail, htail⟩ :=
    exists_allocated_ideal_reference_tail.{uG,uI,uB,uJ,uQ,uX} m dim
  refine ⟨max K Ktail, hK.trans (le_max_left _ _), ?_⟩
  intro G _ _ I _ n B _ ψ hψ hrange hzero hone A T hLip hTransition D Psp E hdim hPsp hE
  have htarget : 0 ≤ profileReferenceErrorLog Psp E := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    unfold profileReferenceErrorLog
    linarith
  have hw : 0 ≤ (m * 2 ^ (m + 1) : ℕ) * Psp := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  have he := physicalIdealSmoothingLog_nonneg (B := B)
    (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
    (layerSamplerDegree I n) A T htarget hgain
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    hactual B ψ hψ hrange hzero hone A T hLip hTransition hdim hPsp hE
  refine ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_⟩
  intro e' t' hee htt
  have he' : 0 ≤ e' := he.trans hee
  have hflex := hcompare.mono_smoothing B hdim.nonneg he hgain hee htt
  exact allocatedReferenceChosenIdealAt_prescribeData B hdim hPsp hE he' hK hKtail htail
    (allocatedReferenceActualIdealAt_chooseScale B hdim hPsp hE he' hflex)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

variable (m dim : ℕ)
local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

theorem exists_uniform_allocated_reference_prescribed_ideal :
    ∃ K : ℕ, 2 ≤ K ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
    (ψ : ℝ → ℝ) (_hψ : ContDiff ℝ ∞ ψ) (_hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (_hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (_hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (_hLip : LipschitzWith A ψ) (_hTransition : LipschitzWith T Real.smoothTransition)
    {D Psp E : ℝ} (_hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (_hPsp : 0 ≤ Psp) (_hE : 0 ≤ E),
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a)) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          AllocatedReferencePrescribedIdealAt.{uG,uI,uB,uJ,uQ,uX} (G := G) (dim := dim) B D Psp E e t δ K := by
  obtain ⟨K, hK, hactual⟩ :=
    exists_uniform_allocated_reference_actual_ideal.{uG,uI,uB,uJ,uQ,uX} m dim
  obtain ⟨Ktail, hKtail, htail⟩ :=
    exists_allocated_ideal_reference_tail.{uG,uI,uB,uJ,uQ,uX} m dim
  refine ⟨max K Ktail, hK.trans (le_max_left _ _), ?_⟩
  intro G _ _ I _ n B _ ψ hψ hrange hzero hone A T hLip hTransition D Psp E hdim hPsp hE
  have htarget : 0 ≤ profileReferenceErrorLog Psp E := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    unfold profileReferenceErrorLog
    linarith
  have hw : 0 ≤ (m * 2 ^ (m + 1) : ℕ) * Psp := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  have he := physicalIdealSmoothingLog_nonneg (B := B)
    (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
    (layerSamplerDegree I n) A T htarget hgain
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    hactual B ψ hψ hrange hzero hone A T hLip hTransition hdim hPsp hE
  refine ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_⟩
  exact allocatedReferenceChosenIdealAt_prescribeData B hdim hPsp hE he hK hKtail htail
    (allocatedReferenceActualIdealAt_chooseScale B hdim hPsp hE he hcompare)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteForwardTreeStorage
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def preparedFiniteForwardPrefixLog
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, preparedFiniteForwardBranch A stageCountConstant j x

noncomputable def preparedFiniteForwardCumulative
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, preparedFiniteForwardCap A stageCountConstant j x

noncomputable def preparedFiniteForwardModelPrecision
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (x gainLog stageLog : ℝ) : ℝ :=
  preparedFiniteForwardPrefixLog A stageCountConstant n x + gainLog +
    preparedFiniteForwardWork A stageCountConstant n x + stageLog + 6

noncomputable def preparedFiniteForwardSourcePrecision
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (x gainLog stageLog : ℝ) : ℝ :=
  preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog +
    2 * preparedFiniteForwardWork A stageCountConstant n x + 1

theorem preparedFiniteForwardParameter_prefix
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    preparedFiniteForwardParameter A stageCountConstant n x = x +
      preparedFiniteForwardCumulative A stageCountConstant n x +
      preparedFiniteForwardPrefixLog A stageCountConstant n x + n := by
  induction n with
  | zero => simp [preparedFiniteForwardCumulative, preparedFiniteForwardPrefixLog,
      preparedFiniteForwardParameter_zero]
  | succ n ih =>
    rw [preparedFiniteForwardParameter_succ, ih]
    simp only [preparedFiniteForwardCumulative, preparedFiniteForwardPrefixLog,
      Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring

theorem preparedFiniteForward_prefix_bounds
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    preparedFiniteForwardCumulative A stageCountConstant n x ∈
      Set.Icc 0 (preparedFiniteForwardParameter A stageCountConstant n x) ∧
    preparedFiniteForwardPrefixLog A stageCountConstant n x ∈
      Set.Icc 0 (preparedFiniteForwardParameter A stageCountConstant n x) := by
  have hc : 0 ≤ preparedFiniteForwardCumulative A stageCountConstant n x :=
    Finset.sum_nonneg (fun j _ => preparedFiniteForwardCap_nonneg A stageCountConstant j hx)
  have hb : 0 ≤ preparedFiniteForwardPrefixLog A stageCountConstant n x :=
    Finset.sum_nonneg (fun j _ => preparedFiniteForwardBranch_nonneg A stageCountConstant j hx)
  have heq := preparedFiniteForwardParameter_prefix A stageCountConstant n x
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  exact ⟨⟨hc, by linarith only [heq, hb, hx, hn]⟩,
    ⟨hb, by linarith only [heq, hc, hx, hn]⟩⟩

theorem preparedFiniteForward_model_precision_bounds
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x gainLog stageLog : ℝ}
    (hx : 0 ≤ x) (hg : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x) :
    let b := preparedFiniteForwardParameter A stageCountConstant n x
    let w := preparedFiniteForwardWork A stageCountConstant n x
    let u := preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog
    let sourceU := preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog
    0 ≤ u ∧ 0 ≤ sourceU ∧ sourceU = u + 2 * w + 1 ∧
      preparedFiniteForwardPrefixLog A stageCountConstant n x + gainLog + w + stageLog + 6 ≤ u ∧
      sourceU + w ≤ 4 * b + 4 * w + 16 := by
  intro b w u sourceU
  have hp := preparedFiniteForward_prefix_bounds A stageCountConstant n hx
  have hw : 0 ≤ w := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hbase : x ≤ b := by
    have heq := preparedFiniteForwardParameter_prefix A stageCountConstant n x
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    change x ≤ preparedFiniteForwardParameter A stageCountConstant n x
    linarith only [heq, hp.1.1, hp.2.1, hn]
  have hu : 0 ≤ u := by
    dsimp only [u, preparedFiniteForwardModelPrecision]
    linarith only [hp.2.1, hg.1, hw, hstage.1]
  have hs : sourceU = u + 2 * w + 1 := rfl
  refine ⟨hu, by linarith only [hs, hu, hw], hs, le_rfl, ?_⟩
  have hueq : u = preparedFiniteForwardPrefixLog A stageCountConstant n x +
      gainLog + w + stageLog + 6 := rfl
  have hb : 0 ≤ b := hx.trans hbase
  have hg' : gainLog ≤ b := hg.2.trans hbase
  have ht' : stageLog ≤ b := hstage.2.trans hbase
  linarith only [hs, hueq, hp.2.2, hg', ht', hb]

theorem preparedFiniteForward_phase_cap
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n Cphase : ℕ) {x gainLog stageLog : ℝ}
    (hx : 0 ≤ x) (hg : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (hphase : Cphase ≤ A) :
    (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
      preparedFiniteForwardWork A stageCountConstant n x + Cphase) ^ Cphase ≤
        preparedFiniteForwardCap A stageCountConstant n x := by
  have hp := preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hstage
  have hb := preparedFiniteForwardParameter_nonneg A stageCountConstant n hx
  have hw := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ Cphase := Nat.cast_nonneg _
  rw [preparedFiniteForwardCap_eq]
  apply (pow_le_pow_left₀ (by linarith only [hp.2.1, hw, hC])
    (show preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
      preparedFiniteForwardWork A stageCountConstant n x + Cphase ≤
      4 * preparedFiniteForwardParameter A stageCountConstant n x +
        4 * preparedFiniteForwardWork A stageCountConstant n x + 16 + A by
      have hC' : (Cphase : ℝ) ≤ A := Nat.cast_le.mpr hphase
      linarith only [hp.2.2.2.2, hC']) Cphase).trans
  exact pow_le_pow_right₀ (by linarith only [hb, hw, hA]) hphase

theorem preparedFiniteForward_branch_count_log
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x d : ℝ}
    (hx : 0 ≤ x) (hd : d ≤ x) :
    d * preparedFiniteForwardCap A stageCountConstant n x +
      (preparedFiniteForwardCount A stageCountConstant n x + 8) ^ 8 +
      (preparedFiniteForwardCount A stageCountConstant n x + stageCountConstant n) ^
        stageCountConstant n ≤ preparedFiniteForwardBranch A stageCountConstant n x := by
  rw [preparedFiniteForwardBranch_eq]
  have h := mul_le_mul_of_nonneg_right hd
    (preparedFiniteForwardCap_nonneg A stageCountConstant n hx)
  linarith only [h]

theorem preparedFiniteForward_model_scalar_bounds
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n count : ℕ) {x : ℝ}
    (hA : 2 ≤ A) (hx : 0 ≤ x) (hcount : (count : ℝ) ≤ x) :
    let b := preparedFiniteForwardParameter A stageCountConstant n x
    let w := preparedFiniteForwardWork A stageCountConstant n x
    0 ≤ w ∧ b ≤ w ∧ (count : ℝ) ≤ Real.exp w ∧ b * count ≤ w := by
  intro b w
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A stageCountConstant n hx
  have hw : 0 ≤ w := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hxb : x ≤ b := le_preparedFiniteForwardParameter A stageCountConstant n hx
  have hshift : b ≤ b + A := le_add_of_nonneg_right (Nat.cast_nonneg A)
  have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
  have hbase : 1 ≤ b + A := by linarith only [hb, hAreal]
  have hbw : b ≤ w := by
    rw [show w = (b + A) ^ A from preparedFiniteForwardWork_eq A stageCountConstant n x]
    have hAone : 1 ≤ A := by omega
    have hpower : b + A ≤ (b + A) ^ A := by
      simpa only [pow_one] using (pow_le_pow_right₀ hbase hAone)
    exact hshift.trans hpower
  have hsquare : b ^ 2 ≤ w := by
    rw [show w = (b + A) ^ A from preparedFiniteForwardWork_eq A stageCountConstant n x]
    exact (pow_le_pow_left₀ hb hshift 2).trans (pow_le_pow_right₀ hbase hA)
  refine ⟨hw, hbw, ?_, ?_⟩
  · have hc : (count : ℝ) ≤ w := hcount.trans (hxb.trans hbw)
    have he := Real.add_one_le_exp w
    linarith only [hc, he]
  · exact (mul_le_mul_of_nonneg_left (hcount.trans hxb) hb).trans
      (by simpa only [pow_two] using hsquare)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem preparedFiniteForwardCumulative_succ
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (r : ℕ) (x : ℝ) :
    preparedFiniteForwardCumulative A stageCountConstant (r + 1) x =
      preparedFiniteForwardCumulative A stageCountConstant r x +
        preparedFiniteForwardCap A stageCountConstant r x := by
  simp only [preparedFiniteForwardCumulative, Finset.sum_range_succ]

theorem preparedFiniteForwardCumulative_nonneg
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ preparedFiniteForwardCumulative A stageCountConstant r x :=
  (preparedFiniteForward_prefix_bounds A stageCountConstant r hx).1.1

theorem preparedFiniteForwardCumulative_le_succ
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    preparedFiniteForwardCumulative A stageCountConstant r x ≤
      preparedFiniteForwardCumulative A stageCountConstant (r + 1) x := by
  rw [preparedFiniteForwardCumulative_succ]
  exact le_add_of_nonneg_right (preparedFiniteForwardCap_nonneg A stageCountConstant r hx)

theorem preparedFiniteForwardCumulative_monotone
    (A : ℕ) (stageCountConstant : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun r => preparedFiniteForwardCumulative A stageCountConstant r x) := by
  apply monotone_nat_of_le_succ
  intro r
  exact preparedFiniteForwardCumulative_le_succ A stageCountConstant r hx

theorem preparedFiniteForwardCap_le_cumulative_succ
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    preparedFiniteForwardCap A stageCountConstant r x ≤
      preparedFiniteForwardCumulative A stageCountConstant (r + 1) x := by
  rw [preparedFiniteForwardCumulative_succ]
  exact le_add_of_nonneg_left (preparedFiniteForwardCumulative_nonneg A stageCountConstant r hx)

theorem preparedFiniteForwardCap_le_cumulative
    (A : ℕ) (stageCountConstant : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x)
    {j r : ℕ} (hjr : j < r) :
    preparedFiniteForwardCap A stageCountConstant j x ≤
      preparedFiniteForwardCumulative A stageCountConstant r x :=
  (preparedFiniteForwardCap_le_cumulative_succ A stageCountConstant j hx).trans
    (preparedFiniteForwardCumulative_monotone A stageCountConstant hx hjr)

theorem allocatedCandidateForwardStage_bounds
    (A : ℕ) (stageCountConstant : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∀ r, 0 ≤ preparedFiniteForwardCumulative A stageCountConstant r x) ∧
    (∀ r, preparedFiniteForwardCumulative A stageCountConstant r x ≤
      preparedFiniteForwardCumulative A stageCountConstant (r + 1) x) ∧
    (∀ r, preparedFiniteForwardCap A stageCountConstant r x ≤
      preparedFiniteForwardCumulative A stageCountConstant (r + 1) x) ∧
    (∀ r j, j < r → preparedFiniteForwardCap A stageCountConstant j x ≤
      preparedFiniteForwardCumulative A stageCountConstant r x) := by
  exact ⟨fun r => preparedFiniteForwardCumulative_nonneg A stageCountConstant r hx,
    fun r => preparedFiniteForwardCumulative_le_succ A stageCountConstant r hx,
    fun r => preparedFiniteForwardCap_le_cumulative_succ A stageCountConstant r hx,
    fun _ _ hjr => preparedFiniteForwardCap_le_cumulative A stageCountConstant hx hjr⟩

theorem allocatedCandidateForwardStage_phase_bounds
    (A : ℕ) (stageCountConstant Cphase : ℕ → ℕ) (depth : ℕ)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (hphase : ∀ r < depth, Cphase r ≤ A) :
    let phase := fun r =>
      preparedFiniteForwardSourcePrecision A stageCountConstant r x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant r x
    (∀ r, 0 ≤ phase r) ∧
    (∀ r < depth, (phase r + Cphase r) ^ Cphase r ≤
      preparedFiniteForwardCap A stageCountConstant r x) := by
  intro phase
  refine ⟨?_, ?_⟩
  · intro r
    exact add_nonneg
      (preparedFiniteForward_model_precision_bounds A stageCountConstant r hx hg hstage).2.1
      (preparedFiniteForwardWork_nonneg A stageCountConstant r hx)
  · intro r hr
    exact preparedFiniteForward_phase_cap A stageCountConstant r (Cphase r) hx hg hstage
      (hphase r hr)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForward_controlled_slice_bounds
    (A Cslice : ℕ) (stageCountConstant : ℕ → ℕ) (n count : ℕ) {x : ℝ}
    (hA : 2 ≤ A) (hC : Cslice + 1 ≤ A)
    (hx : 0 ≤ x) (hcount : (count : ℝ) ≤ x) :
    let b := preparedFiniteForwardParameter A stageCountConstant n x
    let w := preparedFiniteForwardWork A stageCountConstant n x
    let pSlice := (b + Cslice) ^ Cslice
    0 ≤ pSlice ∧ pSlice ≤ w ∧ pSlice * count ≤ w := by
  intro b w pSlice
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A stageCountConstant n hx
  have hA' : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
  have hCnat : Cslice ≤ A := (Nat.le_succ _).trans hC
  have hC' : (Cslice : ℝ) ≤ A := Nat.cast_le.mpr hCnat
  have hbase : 1 ≤ b + A := by linarith only [hb, hA']
  have hbase0 : 0 ≤ b + A := le_trans (by norm_num) hbase
  have hslice0 : 0 ≤ pSlice := pow_nonneg (add_nonneg hb (Nat.cast_nonneg Cslice)) Cslice
  have hpow : pSlice ≤ (b + A) ^ Cslice :=
    pow_le_pow_left₀ (add_nonneg hb (Nat.cast_nonneg Cslice))
      (add_le_add (le_refl b) hC') Cslice
  have hcb : (count : ℝ) ≤ b + A := by
    have hxb : x ≤ b := le_preparedFiniteForwardParameter A stageCountConstant n hx
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    linarith only [hcount, hxb, hA0]
  have hw : w = (b + A) ^ A := preparedFiniteForwardWork_eq A stageCountConstant n x
  refine ⟨hslice0, hpow.trans ?_, ?_⟩
  · rw [hw]
    exact pow_le_pow_right₀ hbase hCnat
  · rw [hw]
    calc
      pSlice * count ≤ (b + A) ^ Cslice * (b + A) :=
        mul_le_mul hpow hcb (Nat.cast_nonneg count) (pow_nonneg hbase0 Cslice)
      _ = (b + A) ^ (Cslice + 1) := (pow_succ _ _).symm
      _ ≤ (b + A) ^ A := pow_le_pow_right₀ hbase hC

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForward_slice_mul_count_le_work
    (A Cslice : ℕ) (constants : ℕ → ℕ) (n count : ℕ) {x : ℝ}
    (hA : 2 ≤ A) (hC : Cslice + 1 ≤ A) (hx : 0 ≤ x)
    (hcount : (count : ℝ) ≤ x) :
    (preparedFiniteForwardParameter A constants n x + Cslice) ^ Cslice * count ≤
      preparedFiniteForwardWork A constants n x := by
  let b := preparedFiniteForwardParameter A constants n x
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A constants n hx
  have hxb : x ≤ b := le_preparedFiniteForwardParameter A constants n hx
  have hCA : (Cslice : ℝ) ≤ A := Nat.cast_le.mpr (by omega)
  have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
  have hbase : 1 ≤ b + A := by linarith
  have hpow : (b + Cslice) ^ Cslice ≤ (b + A) ^ Cslice :=
    pow_le_pow_left₀ (add_nonneg hb (Nat.cast_nonneg Cslice))
      (add_le_add (le_refl b) hCA) Cslice
  have hcount' : (count : ℝ) ≤ b + A :=
    (hcount.trans hxb).trans (le_add_of_nonneg_right (Nat.cast_nonneg A))
  rw [preparedFiniteForwardWork_eq]
  change (b + Cslice) ^ Cslice * count ≤ (b + A) ^ A
  calc
    _ ≤ (b + A) ^ Cslice * (b + A) :=
      mul_le_mul hpow hcount' (Nat.cast_nonneg count)
        (pow_nonneg (le_trans zero_le_one hbase) Cslice)
    _ = (b + A) ^ (Cslice + 1) := (pow_succ _ _).symm
    _ ≤ (b + A) ^ A := pow_le_pow_right₀ hbase hC

theorem preparedFiniteForward_endpoint_scalar_bounds
    (A Cslice : ℕ) (constants : ℕ → ℕ) (n count : ℕ)
    {x gainLog stageLog : ℝ}
    (hA : 2 ≤ A) (hCslice : 1 ≤ Cslice) (hC : Cslice + 1 ≤ A)
    (hx : 0 ≤ x) (hgain : 0 ≤ gainLog) (hstage : 0 ≤ stageLog)
    (hcount : (count : ℝ) ≤ x) :
    let b := preparedFiniteForwardParameter A constants n x
    let p := preparedFiniteForwardWork A constants n x
    let u := preparedFiniteForwardModelPrecision A constants n x gainLog stageLog
    let cost := b + 1
    let slice := (b + Cslice) ^ Cslice
    0 ≤ p ∧ 0 ≤ u ∧ 0 ≤ cost ∧ 0 ≤ slice ∧ cost ≤ slice ∧
      slice * count ≤ p ∧ (∀ chartCost : ℝ, chartCost ≤ x → chartCost ≤ slice) ∧
      2 * cost + 6 ≤ u := by
  intro b p u cost slice
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A constants n hx
  have hp : 0 ≤ p := preparedFiniteForwardWork_nonneg A constants n hx
  have hprefix : 0 ≤ preparedFiniteForwardPrefixLog A constants n x :=
    (preparedFiniteForward_prefix_bounds A constants n hx).2.1
  have hueq : u = preparedFiniteForwardPrefixLog A constants n x + gainLog +
      p + stageLog + 6 := rfl
  have hu : 0 ≤ u := by linarith
  have hCsliceReal : (1 : ℝ) ≤ Cslice := by exact_mod_cast hCslice
  have hbase : 1 ≤ b + Cslice := by linarith
  have hcost : 0 ≤ cost := by dsimp [cost]; linarith
  have hslice : 0 ≤ slice := pow_nonneg (le_trans zero_le_one hbase) _
  have hcostSlice : cost ≤ slice := by
    have hpower : b + Cslice ≤ (b + Cslice) ^ Cslice := by
      simpa only [pow_one] using pow_le_pow_right₀ hbase hCslice
    dsimp only [cost, slice]
    linarith
  have hsliceCount : slice * count ≤ p :=
    preparedFiniteForward_slice_mul_count_le_work A Cslice constants n count hA hC hx hcount
  have hchart : ∀ chartCost : ℝ, chartCost ≤ x → chartCost ≤ slice := by
    intro chartCost hchartCost
    have hxb : x ≤ b := le_preparedFiniteForwardParameter A constants n hx
    have hbcost : b ≤ cost := by dsimp [cost]; linarith
    exact hchartCost.trans (hxb.trans (hbcost.trans hcostSlice))
  have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
  have hbaseA : 1 ≤ b + A := by linarith
  have hsquare : (b + 2) ^ 2 ≤ p := by
    rw [show p = (b + A) ^ A from preparedFiniteForwardWork_eq A constants n x]
    exact (pow_le_pow_left₀ (by linarith) (by linarith : b + 2 ≤ b + A) 2).trans
      (pow_le_pow_right₀ hbaseA hA)
  have hcostWork : 2 * cost ≤ p := by
    dsimp only [cost]
    nlinarith [sq_nonneg b]
  refine ⟨hp, hu, hcost, hslice, hcostSlice, hsliceCount, hchart, ?_⟩
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def allocatedCandidateForwardControlInput (s d : ℕ) (b : ℝ) : ℝ :=
  ((s : ℝ) + 3) * ((d : ℝ) + 1) * (b + 1)

theorem allocatedCandidateForwardControlInput_bounds (s d : ℕ) {b : ℝ}
    (hb : 0 ≤ b) :
    0 ≤ allocatedCandidateForwardControlInput s d b ∧
    b ≤ allocatedCandidateForwardControlInput s d b ∧
    3 * b ≤ allocatedCandidateForwardControlInput s d b := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hfactor : 3 ≤ ((s : ℝ) + 3) * ((d : ℝ) + 1) := by
    nlinarith only [hs, hd, mul_nonneg hs hd]
  have hthree : 3 * b ≤ allocatedCandidateForwardControlInput s d b := by
    calc
      3 * b ≤ (((s : ℝ) + 3) * ((d : ℝ) + 1)) * b :=
        mul_le_mul_of_nonneg_right hfactor hb
      _ ≤ (((s : ℝ) + 3) * ((d : ℝ) + 1)) * (b + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
      _ = allocatedCandidateForwardControlInput s d b := rfl
  have hbthree : b ≤ 3 * b := by linarith only [hb]
  exact ⟨(mul_nonneg (by norm_num) hb).trans hthree, hbthree.trans hthree, hthree⟩

theorem allocatedCandidateForwardControlInput_denominator_bound
    (s d q : ℕ) {b x cumulative : ℝ}
    (hb : 0 ≤ b) (hxb : x ≤ b) (hcb : cumulative ≤ b)
    (hq : (q : ℝ) ≤ Real.exp x) :
    (q : ℝ) * Real.exp ((s : ℝ) * (d : ℝ) * cumulative) ≤
      Real.exp (allocatedCandidateForwardControlInput s d b) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hfactor : (s : ℝ) * d + 1 ≤ ((s : ℝ) + 3) * ((d : ℝ) + 1) := by
    nlinarith only [hs, hd]
  have hexponent : x + (s : ℝ) * d * cumulative ≤
      allocatedCandidateForwardControlInput s d b := by
    calc
      x + (s : ℝ) * d * cumulative ≤ b + (s : ℝ) * d * b :=
        add_le_add hxb (mul_le_mul_of_nonneg_left hcb (mul_nonneg hs hd))
      _ = ((s : ℝ) * d + 1) * b := by ring
      _ ≤ (((s : ℝ) + 3) * ((d : ℝ) + 1)) * b :=
        mul_le_mul_of_nonneg_right hfactor hb
      _ ≤ (((s : ℝ) + 3) * ((d : ℝ) + 1)) * (b + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
      _ = allocatedCandidateForwardControlInput s d b := rfl
  calc
    (q : ℝ) * Real.exp ((s : ℝ) * d * cumulative) ≤
        Real.exp x * Real.exp ((s : ℝ) * d * cumulative) :=
      mul_le_mul_of_nonneg_right hq (Real.exp_nonneg _)
    _ = Real.exp (x + (s : ℝ) * d * cumulative) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexponent

theorem allocatedCandidateForwardControlInput_cost_bound
    (s d : ℕ) {b x cumulative Bbound : ℝ}
    (hxb : x ≤ b) (hcb : cumulative ≤ b) (hd : (d : ℝ) ≤ x)
    (hBbound : Bbound ≤ Real.exp x) :
    (d : ℝ) * Bbound * Real.exp cumulative ≤
      Real.exp (allocatedCandidateForwardControlInput s d b + 2) := by
  have hx : 0 ≤ x := (Nat.cast_nonneg d).trans hd
  have hb : 0 ≤ b := hx.trans hxb
  have hdexp : (d : ℝ) ≤ Real.exp x :=
    hd.trans (by linarith only [Real.add_one_le_exp x])
  have hthree := (allocatedCandidateForwardControlInput_bounds s d hb).2.2
  calc
    (d : ℝ) * Bbound * Real.exp cumulative ≤
        (d : ℝ) * Real.exp x * Real.exp cumulative :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBbound (Nat.cast_nonneg d)) (Real.exp_nonneg _)
    _ ≤ Real.exp x * Real.exp x * Real.exp cumulative :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdexp (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (x + x + cumulative) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (allocatedCandidateForwardControlInput s d b + 2) :=
      Real.exp_le_exp.mpr (by linarith only [hxb, hcb, hthree])

theorem allocatedCandidateForwardControlInput_power_bound
    (s d C A : ℕ) {b : ℝ} (hb : 0 ≤ b) (hd : (d : ℝ) ≤ b)
    (hA : 2 ≤ A) (hsA : s + 3 ≤ A) (hCA : 4 * C ≤ A) :
    (allocatedCandidateForwardControlInput s d b + C) ^ C ≤ (b + A) ^ A := by
  let K : ℝ := b + A
  have hKtwo : 2 ≤ K := by
    have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
    dsimp only [K]
    linarith only [hb, hAreal]
  have hK : 0 ≤ K := by linarith only [hKtwo]
  have hsK : (s : ℝ) + 3 ≤ K := by
    have hsreal : (s : ℝ) + 3 ≤ A := by exact_mod_cast hsA
    dsimp only [K]
    linarith only [hb, hsreal]
  have hdK : (d : ℝ) + 1 ≤ K := by
    have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
    dsimp only [K]
    linarith only [hd, hAreal]
  have hbK : b + 1 ≤ K := by
    have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
    dsimp only [K]
    linarith only [hAreal]
  have hinput : allocatedCandidateForwardControlInput s d b ≤ K ^ 3 := by
    unfold allocatedCandidateForwardControlInput
    calc
      _ ≤ (K * K) * K :=
        mul_le_mul (mul_le_mul hsK hdK (by positivity) hK) hbK (by positivity)
          (mul_nonneg hK hK)
      _ = K ^ 3 := by ring
  have hCK : (C : ℝ) ≤ K := by
    have hCnat : C ≤ A := by omega
    have hCreal : (C : ℝ) ≤ A := Nat.cast_le.mpr hCnat
    dsimp only [K]
    linarith only [hb, hCreal]
  have hKcube : K ≤ K ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hKtwo] : 1 ≤ K)
      (by norm_num : (1 : ℕ) ≤ 3)
  have hbase : allocatedCandidateForwardControlInput s d b + C ≤ K ^ 4 := by
    calc
      _ ≤ K ^ 3 + K ^ 3 := add_le_add hinput (hCK.trans hKcube)
      _ = 2 * K ^ 3 := by ring
      _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_right hKtwo (pow_nonneg hK _)
      _ = K ^ 4 := by ring
  calc
    _ ≤ (K ^ 4) ^ C := pow_le_pow_left₀
      (add_nonneg (allocatedCandidateForwardControlInput_bounds s d hb).1 (Nat.cast_nonneg C)) hbase C
    _ = K ^ (4 * C) := (pow_mul _ _ _).symm
    _ ≤ K ^ A := pow_le_pow_right₀ (by linarith only [hKtwo]) hCA
    _ = (b + A) ^ A := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem le_preparedFiniteForwardCumulative
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (depth : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hA : 1 ≤ A) (hdepth : 0 < depth) :
    x ≤ preparedFiniteForwardCumulative A stageCountConstant depth x := by
  have hcap : x ≤ preparedFiniteForwardCap A stageCountConstant 0 x := by
    rw [preparedFiniteForwardCap_eq, preparedFiniteForwardParameter_zero]
    have hw := preparedFiniteForwardWork_nonneg A stageCountConstant 0 hx
    have hbase : 1 ≤ 4 * x +
        4 * preparedFiniteForwardWork A stageCountConstant 0 x + 16 + A := by
      linarith only [hx, hw, Nat.cast_nonneg (α := ℝ) A]
    have hshift : x ≤ 4 * x +
        4 * preparedFiniteForwardWork A stageCountConstant 0 x + 16 + A := by
      linarith only [hx, hw, Nat.cast_nonneg (α := ℝ) A]
    exact hshift.trans (by simpa only [pow_one] using pow_le_pow_right₀ hbase hA)
  exact hcap.trans (preparedFiniteForwardCap_le_cumulative A stageCountConstant hx hdepth)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForwardParameter_le_count
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    preparedFiniteForwardParameter A stageCountConstant n x ≤
      preparedFiniteForwardCount A stageCountConstant n x := by
  rw [preparedFiniteForwardCount_eq]
  exact le_add_of_nonneg_right (preparedFiniteForwardCap_nonneg A stageCountConstant n hx)

theorem le_preparedFiniteForwardCount
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ preparedFiniteForwardCount A stageCountConstant n x :=
  (le_preparedFiniteForwardParameter A stageCountConstant n hx).trans
    (preparedFiniteForwardParameter_le_count A stageCountConstant n hx)

theorem preparedFiniteForwardCap_le_count
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    preparedFiniteForwardCap A stageCountConstant n x ≤
      preparedFiniteForwardCount A stageCountConstant n x := by
  rw [preparedFiniteForwardCount_eq]
  exact le_add_of_nonneg_left (preparedFiniteForwardParameter_nonneg A stageCountConstant n hx)

theorem preparedFiniteForwardCumulative_le_count
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    preparedFiniteForwardCumulative A stageCountConstant n x ≤
      preparedFiniteForwardCount A stageCountConstant n x :=
  (preparedFiniteForward_prefix_bounds A stageCountConstant n hx).1.2.trans
    (preparedFiniteForwardParameter_le_count A stageCountConstant n hx)

theorem preparedFiniteForwardCount_le_parameter_succ
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    preparedFiniteForwardCount A stageCountConstant n x ≤
      preparedFiniteForwardParameter A stageCountConstant (n + 1) x := by
  rw [preparedFiniteForwardCount_eq, preparedFiniteForwardParameter_succ]
  have hbranch := preparedFiniteForwardBranch_nonneg A stageCountConstant n hx
  linarith only [hbranch]

theorem preparedFiniteForwardCount_le_parameter
    (A : ℕ) (stageCountConstant : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x)
    {n depth : ℕ} (hn : n < depth) :
    preparedFiniteForwardCount A stageCountConstant n x ≤
      preparedFiniteForwardParameter A stageCountConstant depth x :=
  (preparedFiniteForwardCount_le_parameter_succ A stageCountConstant n hx).trans
    (preparedFiniteForwardParameter_monotone A stageCountConstant hx hn)

theorem preparedFiniteForwardTreeStorage_bounds
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (depth : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let Bphase := preparedFiniteForwardCumulative A stageCountConstant depth x
    let pTree := preparedFiniteForwardParameter A stageCountConstant depth x
    0 ≤ pTree ∧ Bphase ≤ pTree ∧
      ∀ n : ℕ, n < depth →
        preparedFiniteForwardCap A stageCountConstant n x ≤ Bphase ∧
        preparedFiniteForwardCount A stageCountConstant n x ∈ Set.Icc 0 pTree ∧
        preparedFiniteForwardCumulative A stageCountConstant n x ≤
          preparedFiniteForwardCount A stageCountConstant n x ∧
        preparedFiniteForwardCap A stageCountConstant n x ≤
          preparedFiniteForwardCount A stageCountConstant n x ∧
        x ≤ preparedFiniteForwardCount A stageCountConstant n x := by
  refine ⟨preparedFiniteForwardParameter_nonneg A stageCountConstant depth hx,
    (preparedFiniteForward_prefix_bounds A stageCountConstant depth hx).1.2, ?_⟩
  intro n hn
  exact ⟨preparedFiniteForwardCap_le_cumulative A stageCountConstant hx hn,
    ⟨preparedFiniteForwardCount_nonneg A stageCountConstant n hx,
      preparedFiniteForwardCount_le_parameter A stageCountConstant hx hn⟩,
    preparedFiniteForwardCumulative_le_count A stageCountConstant n hx,
    preparedFiniteForwardCap_le_count A stageCountConstant n hx,
    le_preparedFiniteForwardCount A stageCountConstant n hx⟩

theorem preparedFiniteForwardTreeStorage_structural_bounds
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (depth dim blocksPerStage : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hdim : (dim : ℝ) ≤ x)
    (hblocks : ((depth * blocksPerStage : ℕ) : ℝ) ≤ x) :
    (dim : ℝ) ≤ preparedFiniteForwardParameter A stageCountConstant depth x ∧
      ((depth * blocksPerStage : ℕ) : ℝ) ≤
        preparedFiniteForwardParameter A stageCountConstant depth x ∧
      ∀ n : ℕ, n < depth →
        (dim : ℝ) ≤ preparedFiniteForwardCount A stageCountConstant n x ∧
        (((n + 1) * blocksPerStage : ℕ) : ℝ) ≤
          preparedFiniteForwardCount A stageCountConstant n x := by
  have hstored := le_preparedFiniteForwardParameter A stageCountConstant depth hx
  refine ⟨hdim.trans hstored, hblocks.trans hstored, ?_⟩
  intro n hn
  have hlocal := le_preparedFiniteForwardCount A stageCountConstant n hx
  refine ⟨hdim.trans hlocal, ?_⟩
  exact (Nat.cast_le.mpr (Nat.mul_le_mul_right blocksPerStage hn)).trans
    (hblocks.trans hlocal)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteForwardStageBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedFiniteForwardStage_budget (depth A : ℕ)
    (stageCountConstant : ℕ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ x gainLog stageLog : ℝ, 0 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x → ∀ n : ℕ, n ≤ depth →
      preparedFiniteForwardParameter A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardWork A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardCap A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardCount A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardBranch A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardCumulative A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardPrefixLog A stageCountConstant n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog ∈
        Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog ∈
        Set.Icc 0 ((x + C) ^ C) := by
  obtain ⟨B, hB, hschedule⟩ :=
    exists_preparedFiniteForwardSchedule_budget depth A stageCountConstant
  let Q : Polynomial ℕ := 8 * (Polynomial.X + Polynomial.C B) ^ B + 32
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro x gainLog stageLog hx hg hstage n hn
  have hbound : 8 * (x + B) ^ B + 32 ≤ (x + C) ^ C := by
    simpa [Q, Polynomial.eval₂_pow] using hbudget x hx
  have hT : 0 ≤ (x + B) ^ B := pow_nonneg (add_nonneg hx (Nat.cast_nonneg B)) _
  have hraise : (x + B) ^ B ≤ (x + C) ^ C := by linarith only [hbound, hT]
  obtain ⟨hp, hw, hcap, hcount, hbranch⟩ := hschedule x hx n hn
  have hprefix := preparedFiniteForward_prefix_bounds A stageCountConstant n hx
  have hprecision :=
    preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hstage
  have hsource :
      preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog ≤
        (x + C) ^ C := by
    linarith only [hprecision.2.2.2.2, hp.2, hw.1, hw.2, hbound]
  have hmodel :
      preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog ≤
        preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog := by
    linarith only [hprecision.2.2.1, hw.1]
  exact ⟨⟨hp.1, hp.2.trans hraise⟩, ⟨hw.1, hw.2.trans hraise⟩,
    ⟨hcap.1, hcap.2.trans hraise⟩, ⟨hcount.1, hcount.2.trans hraise⟩,
    ⟨hbranch.1, hbranch.2.trans hraise⟩,
    ⟨hprefix.1.1, hprefix.1.2.trans (hp.2.trans hraise)⟩,
    ⟨hprefix.2.1, hprefix.2.2.trans (hp.2.trans hraise)⟩,
    ⟨hprecision.1, hmodel.trans hsource⟩, ⟨hprecision.2.1, hsource⟩⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteForwardFixedCenterThreshold
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedFiniteForwardPairedSourcePrecision
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (isDirect : Bool)
    (x gainLog stageLog : ℝ) : ℝ :=
  preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
    if isDirect then
      (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant n x + Cdirect) ^ Cdirect
    else 0

@[simp] theorem preparedFiniteForwardPairedSourcePrecision_model
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (x gainLog stageLog : ℝ) :
    preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n false x gainLog stageLog =
      preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog := by
  simp only [preparedFiniteForwardPairedSourcePrecision, Bool.false_eq_true, ↓reduceIte, add_zero]

@[simp] theorem preparedFiniteForwardPairedSourcePrecision_direct
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (x gainLog stageLog : ℝ) :
    preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n true x gainLog stageLog =
      preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
        (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
          preparedFiniteForwardWork A stageCountConstant n x + Cdirect) ^ Cdirect := by
  simp only [preparedFiniteForwardPairedSourcePrecision, ↓reduceIte]

theorem preparedFiniteForwardPairedSourcePrecision_nonneg
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (isDirect : Bool)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    0 ≤ preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n isDirect x gainLog stageLog := by
  have hsource := (preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hs).2.1
  have hwork := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  cases isDirect <;> simp only [preparedFiniteForwardPairedSourcePrecision_model,
    preparedFiniteForwardPairedSourcePrecision_direct] <;> positivity

theorem exists_preparedFiniteForwardPairedSourcePrecision_budget
    (depth A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x gainLog stageLog : ℝ}, 0 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      ∀ n ≤ depth, ∀ isDirect : Bool,
      preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n isDirect x gainLog stageLog ∈
        Set.Icc 0 ((x + C) ^ C) := by
  obtain ⟨B, _, hb⟩ := exists_preparedFiniteForwardStage_budget depth A stageCountConstant
  let X : Polynomial ℕ := Polynomial.X
  let T : Polynomial ℕ := (X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget
    (T + (2 * T + Polynomial.C Cdirect) ^ Cdirect)
  refine ⟨C, hC, ?_⟩
  intro x gainLog stageLog hx hg hs n hn isDirect
  have hstage := hb x gainLog stageLog hx hg hs n hn
  have hwork := hstage.2.1
  have hsource := hstage.2.2.2.2.2.2.2.2
  have hbound : (x + B) ^ B + (2 * (x + B) ^ B + Cdirect) ^ Cdirect ≤ (x + C) ^ C := by
    simpa [T, X, Polynomial.eval₂_pow] using hpoly x hx
  refine ⟨preparedFiniteForwardPairedSourcePrecision_nonneg A Cdirect stageCountConstant n isDirect hx hg hs, ?_⟩
  cases isDirect with
  | false =>
    rw [preparedFiniteForwardPairedSourcePrecision_model]
    apply hsource.2.trans
    apply le_trans _ hbound
    have hnonneg : 0 ≤ (2 * (x + B) ^ B + Cdirect) ^ Cdirect := by positivity
    linarith only [hnonneg]
  | true =>
    rw [preparedFiniteForwardPairedSourcePrecision_direct]
    apply le_trans _ hbound
    apply add_le_add hsource.2
    apply pow_le_pow_left₀ (add_nonneg (add_nonneg hsource.1 hwork.1) (Nat.cast_nonneg Cdirect))
    linarith only [hsource.2, hwork.2]

theorem preparedFiniteForwardPairedSourcePrecision_threshold
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
    {x gainLog stageLog loss α : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hloss : loss ≤ (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
      preparedFiniteForwardWork A stageCountConstant n x + Cdirect) ^ Cdirect)
    (hα : Real.exp (-loss) ≤ α) :
    Real.exp (-(2 * preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n true
      x gainLog stageLog + 4 * preparedFiniteForwardWork A stageCountConstant n x + 7)) ≤ α / 2 := by
  have hsource := (preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hs).2.1
  have hwork := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hpower : 0 ≤ (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
      preparedFiniteForwardWork A stageCountConstant n x + Cdirect) ^ Cdirect :=
    pow_nonneg (add_nonneg (add_nonneg hsource hwork) (Nat.cast_nonneg Cdirect)) Cdirect
  have hfloor : loss + 1 ≤ 2 * preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n true
      x gainLog stageLog + 4 * preparedFiniteForwardWork A stageCountConstant n x + 7 := by
    rw [preparedFiniteForwardPairedSourcePrecision_direct]
    linarith only [hloss, hsource, hwork, hpower]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : 2 * Real.exp (-(loss + 1)) ≤ Real.exp (-loss) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-(loss + 1)) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (Real.exp_le_exp.mpr (neg_le_neg hfloor)).trans
  linarith only [hhalf, hα]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def candidateNestedForwardSeedPolynomial
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth : ℕ) : ℕ → Polynomial ℕ
  | 0 => Polynomial.X
  | outer + 1 => (preparedFiniteForwardWorkPolynomial A constants innerDepth).comp
      (candidateNestedForwardSeedPolynomial A constants innerDepth outer)

noncomputable def candidateNestedForwardSeed
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outer : ℕ) (x : ℝ) : ℝ :=
  (candidateNestedForwardSeedPolynomial A constants innerDepth outer).eval₂ (Nat.castRingHom ℝ) x

@[simp] theorem candidateNestedForwardSeed_zero (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth : ℕ) (x : ℝ) : candidateNestedForwardSeed A constants innerDepth 0 x = x := by
  simp [candidateNestedForwardSeed, candidateNestedForwardSeedPolynomial]

@[simp] theorem candidateNestedForwardSeed_succ (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth outer : ℕ) (x : ℝ) :
    candidateNestedForwardSeed A constants innerDepth (outer + 1) x =
      preparedFiniteForwardWork A constants innerDepth
        (candidateNestedForwardSeed A constants innerDepth outer x) := by
  simp only [candidateNestedForwardSeed, candidateNestedForwardSeedPolynomial,
    Polynomial.eval₂_comp, preparedFiniteForwardWork]

theorem candidateNestedForwardSeed_nonneg (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth outer : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ candidateNestedForwardSeed A constants innerDepth outer x :=
  natPolynomial_eval_nonneg _ hx

theorem candidateNestedForwardSeed_monotone (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth : ℕ) {x : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x) :
    Monotone (fun outer => candidateNestedForwardSeed A constants innerDepth outer x) := by
  apply monotone_nat_of_le_succ
  intro outer
  rw [candidateNestedForwardSeed_succ, preparedFiniteForwardWork_eq]
  let y := candidateNestedForwardSeed A constants innerDepth outer x
  have hy : 0 ≤ y := candidateNestedForwardSeed_nonneg A constants innerDepth outer hx
  have hparam := le_preparedFiniteForwardParameter A constants innerDepth hy
  have hp0 := preparedFiniteForwardParameter_nonneg A constants innerDepth hy
  have hAreal : (2 : ℝ) ≤ A := Nat.cast_le.mpr hA
  calc
    y ≤ preparedFiniteForwardParameter A constants innerDepth y + A := by linarith only [hparam, hAreal]
    _ = (preparedFiniteForwardParameter A constants innerDepth y + A) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [hp0, hAreal]) (by omega)

theorem le_candidateNestedForwardSeed (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth outer : ℕ) {x : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x) :
    x ≤ candidateNestedForwardSeed A constants innerDepth outer x := by
  simpa only [candidateNestedForwardSeed_zero] using
    candidateNestedForwardSeed_monotone A constants innerDepth hA hx (Nat.zero_le outer)

theorem candidateNestedForwardWork_le_next_seed
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outer inner : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hi : inner ≤ innerDepth) :
    preparedFiniteForwardWork A constants inner
      (candidateNestedForwardSeed A constants innerDepth outer x) ≤
        candidateNestedForwardSeed A constants innerDepth (outer + 1) x := by
  rw [candidateNestedForwardSeed_succ, preparedFiniteForwardWork_eq, preparedFiniteForwardWork_eq]
  have hy := candidateNestedForwardSeed_nonneg A constants innerDepth outer hx
  have hp := preparedFiniteForwardParameter_nonneg A constants inner hy
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add (preparedFiniteForwardParameter_monotone A constants hy hi) le_rfl) A

theorem exists_candidateNestedForwardSeed_polynomial_budget
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ) (Q : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x : ℝ}, 0 ≤ x → ∀ outer ≤ outerDepth,
      Q.eval₂ (Nat.castRingHom ℝ)
        (candidateNestedForwardSeed A constants innerDepth outer x) ≤ (x + 2) ^ C := by
  let polys := fun o => Q.comp (candidateNestedForwardSeedPolynomial A constants innerDepth o)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (∑ o ∈ Finset.range (outerDepth + 1), polys o)
  refine ⟨C, hC, ?_⟩
  intro x hx outer ho
  apply le_trans _ (hbound x hx)
  rw [Polynomial.eval₂_finsetSum]
  have hentry := Finset.single_le_sum (f := fun o => (polys o).eval₂ (Nat.castRingHom ℝ) x)
    (fun o _ => natPolynomial_eval_nonneg (polys o) hx) (Finset.mem_range.mpr (Nat.lt_succ_of_le ho))
  simpa only [polys, Polynomial.eval₂_comp, candidateNestedForwardSeed] using hentry

theorem exists_candidateNestedForwardLocal_budget
    (A Cdirect : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ) (hA : 2 ≤ A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x gainLog stageLog : ℝ}, 0 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      ∀ outer ≤ outerDepth, ∀ inner ≤ innerDepth,
      let seed := candidateNestedForwardSeed A constants innerDepth outer x
      seed ∈ Set.Icc 0 ((x + 2) ^ C) ∧
      preparedFiniteForwardParameter A constants inner seed ∈ Set.Icc 0 ((x + 2) ^ C) ∧
      preparedFiniteForwardWork A constants inner seed ∈ Set.Icc 0 ((x + 2) ^ C) ∧
      preparedFiniteForwardCumulative A constants inner seed ∈ Set.Icc 0 ((x + 2) ^ C) ∧
      preparedFiniteForwardModelPrecision A constants inner seed gainLog stageLog ∈
        Set.Icc 0 ((x + 2) ^ C) ∧
      ∀ direct : Bool, preparedFiniteForwardPairedSourcePrecision A Cdirect constants
        inner direct seed gainLog stageLog ∈ Set.Icc 0 ((x + 2) ^ C) := by
  obtain ⟨B, _, hstage⟩ := exists_preparedFiniteForwardStage_budget innerDepth A constants
  obtain ⟨D, _, hpaired⟩ :=
    exists_preparedFiniteForwardPairedSourcePrecision_budget innerDepth A Cdirect constants
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C B) ^ B +
    (Polynomial.X + Polynomial.C D) ^ D
  obtain ⟨C, hC, hbound⟩ :=
    exists_candidateNestedForwardSeed_polynomial_budget A constants innerDepth outerDepth Q
  refine ⟨C, hC, ?_⟩
  intro x gainLog stageLog hx hg hs outer ho inner hi seed
  have hseed : 0 ≤ seed := candidateNestedForwardSeed_nonneg A constants innerDepth outer hx
  have hxs : x ≤ seed := le_candidateNestedForwardSeed A constants innerDepth outer hA hx
  have hg' : gainLog ∈ Set.Icc 0 seed := ⟨hg.1, hg.2.trans hxs⟩
  have hs' : stageLog ∈ Set.Icc 0 seed := ⟨hs.1, hs.2.trans hxs⟩
  have htotal : seed + (seed + B) ^ B + (seed + D) ^ D ≤ (x + 2) ^ C := by
    simpa [Q, seed, Polynomial.eval₂_pow] using hbound hx outer ho
  have hB0 : 0 ≤ (seed + B) ^ B := by positivity
  have hD0 : 0 ≤ (seed + D) ^ D := by positivity
  have hBup : (seed + B) ^ B ≤ (x + 2) ^ C := by linarith only [htotal, hseed, hD0]
  have hDup : (seed + D) ^ D ≤ (x + 2) ^ C := by linarith only [htotal, hseed, hB0]
  obtain ⟨hparam, hwork, _, _, _, hcum, _, hmodel, _⟩ :=
    hstage seed gainLog stageLog hseed hg' hs' inner hi
  refine ⟨⟨hseed, by linarith only [htotal, hB0, hD0]⟩,
    ⟨hparam.1, hparam.2.trans hBup⟩, ⟨hwork.1, hwork.2.trans hBup⟩,
    ⟨hcum.1, hcum.2.trans hBup⟩, ⟨hmodel.1, hmodel.2.trans hBup⟩, ?_⟩
  intro direct
  have h := hpaired hseed hg' hs' inner hi direct
  exact ⟨h.1, h.2.trans hDup⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForwardInnerDetectionThreshold_bound
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    Real.exp (-(2 * preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog +
      4 * preparedFiniteForwardWork A stageCountConstant n x + 8)) ≤
        Real.exp (-gainLog) / 2 := by
  have hp := (preparedFiniteForward_prefix_bounds A stageCountConstant n hx).2.1
  have hw := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hfloor : gainLog + 1 ≤
      2 * preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog +
        4 * preparedFiniteForwardWork A stageCountConstant n x + 8 := by
    dsimp only [preparedFiniteForwardModelPrecision]
    linarith only [hp, hw, hg.1, hs.1]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : 2 * Real.exp (-(gainLog + 1)) ≤ Real.exp (-gainLog) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-(gainLog + 1)) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hthreshold := Real.exp_le_exp.mpr (neg_le_neg hfloor)
  linarith only [hthreshold, hhalf]

theorem preparedFiniteForwardInnerDetectionThreshold_loss
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
    (hCdirect : 1 ≤ Cdirect)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    gainLog + 1 ≤
      (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant n x + Cdirect) ^ Cdirect := by
  have hp := (preparedFiniteForward_prefix_bounds A stageCountConstant n hx).2.1
  have hw := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hC : (0 : ℝ) ≤ Cdirect := Nat.cast_nonneg Cdirect
  have hbase : gainLog + 1 ≤
      preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant n x + Cdirect := by
    dsimp only [preparedFiniteForwardSourcePrecision, preparedFiniteForwardModelPrecision]
    linarith only [hp, hw, hs.1, hC]
  have hone : 1 ≤
      preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant n x + Cdirect := by
    linarith only [hg.1, hbase]
  exact hbase.trans (by simpa only [pow_one] using pow_le_pow_right₀ hone hCdirect)

theorem preparedFiniteForwardInnerDetectionThreshold_le_gain_half
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
    (hCdirect : 1 ≤ Cdirect)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    2 * Real.exp (-(2 * preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant
      n true x gainLog stageLog + 4 * preparedFiniteForwardWork A stageCountConstant n x + 7)) ≤
        Real.exp (-gainLog) / 2 := by
  have hthreshold := preparedFiniteForwardPairedSourcePrecision_threshold
    A Cdirect stageCountConstant n hx hg hs
    (preparedFiniteForwardInnerDetectionThreshold_loss A Cdirect stageCountConstant n
      hCdirect hx hg hs) (le_refl (Real.exp (-(gainLog + 1))))
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : 2 * Real.exp (-(gainLog + 1)) ≤ Real.exp (-gainLog) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-(gainLog + 1)) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith only [hthreshold, hhalf]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def preparedFiniteNestedSourceRequired
    {Slot : Type*} [Fintype Slot]
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth cutoff : ℕ)
    (x anchorGoodRequired conditionalRequired : ℝ) (detectorRequired : Slot → ℝ) : ℝ :=
  1 + max 0 anchorGoodRequired + max 0 conditionalRequired +
    (∑ slot, max 0 (detectorRequired slot)) +
    ∑ outer : Fin (outerDepth + 1), ∑ degree : Fin (cutoff + 1),
      max 0 (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x))

variable {Slot : Type*} [Fintype Slot]
variable (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth cutoff : ℕ)
variable (x anchorGoodRequired conditionalRequired : ℝ) (detectorRequired : Slot → ℝ)

theorem one_le_preparedFiniteNestedSourceRequired :
    1 ≤ preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired := by
  unfold preparedFiniteNestedSourceRequired
  have hdet : 0 ≤ ∑ slot, max 0 (detectorRequired slot) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hcum : 0 ≤ ∑ outer : Fin (outerDepth + 1), ∑ degree : Fin (cutoff + 1),
      max 0 (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  linarith [le_max_left (0 : ℝ) anchorGoodRequired,
    le_max_left (0 : ℝ) conditionalRequired]

theorem preparedFiniteNestedSourceRequired_nonneg :
    0 ≤ preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired :=
  (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired)

theorem anchorGoodRequired_le_preparedFiniteNestedSourceRequired :
    anchorGoodRequired ≤ preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired := by
  unfold preparedFiniteNestedSourceRequired
  have hdet : 0 ≤ ∑ slot, max 0 (detectorRequired slot) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hcum : 0 ≤ ∑ outer : Fin (outerDepth + 1), ∑ degree : Fin (cutoff + 1),
      max 0 (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  linarith [le_max_right (0 : ℝ) anchorGoodRequired,
    le_max_left (0 : ℝ) conditionalRequired]

theorem conditionalRequired_le_preparedFiniteNestedSourceRequired :
    conditionalRequired ≤ preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired := by
  unfold preparedFiniteNestedSourceRequired
  have hdet : 0 ≤ ∑ slot, max 0 (detectorRequired slot) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hcum : 0 ≤ ∑ outer : Fin (outerDepth + 1), ∑ degree : Fin (cutoff + 1),
      max 0 (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  linarith [le_max_left (0 : ℝ) anchorGoodRequired,
    le_max_right (0 : ℝ) conditionalRequired]

theorem detectorRequired_le_preparedFiniteNestedSourceRequired (slot : Slot) :
    detectorRequired slot ≤ preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired := by
  unfold preparedFiniteNestedSourceRequired
  have hdet : max 0 (detectorRequired slot) ≤ ∑ slot, max 0 (detectorRequired slot) :=
    Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ slot)
  have hcum : 0 ≤ ∑ outer : Fin (outerDepth + 1), ∑ degree : Fin (cutoff + 1),
      max 0 (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  linarith [le_max_left (0 : ℝ) anchorGoodRequired,
    le_max_left (0 : ℝ) conditionalRequired, le_max_right (0 : ℝ) (detectorRequired slot)]

theorem cumulative_le_preparedFiniteNestedSourceRequired
    (outer : Fin (outerDepth + 1)) (degree : Fin (cutoff + 1)) :
    preparedFiniteForwardCumulative A constants degree.val
      (candidateNestedForwardSeed A constants innerDepth outer.val x) ≤
    preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired := by
  have hinner : max 0 (preparedFiniteForwardCumulative A constants degree.val
      (candidateNestedForwardSeed A constants innerDepth outer.val x)) ≤
      ∑ degree : Fin (cutoff + 1), max 0 (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) :=
    Finset.single_le_sum
      (f := fun degree : Fin (cutoff + 1) => max 0
        (preparedFiniteForwardCumulative A constants degree.val
          (candidateNestedForwardSeed A constants innerDepth outer.val x)))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ degree)
  have houter : (∑ degree : Fin (cutoff + 1), max 0
      (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x))) ≤
      ∑ outer : Fin (outerDepth + 1), ∑ degree : Fin (cutoff + 1),
        max 0 (preparedFiniteForwardCumulative A constants degree.val
          (candidateNestedForwardSeed A constants innerDepth outer.val x)) :=
    Finset.single_le_sum
      (f := fun outer : Fin (outerDepth + 1) => ∑ degree : Fin (cutoff + 1), max 0
        (preparedFiniteForwardCumulative A constants degree.val
          (candidateNestedForwardSeed A constants innerDepth outer.val x)))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _)) (Finset.mem_univ outer)
  have hdet : 0 ≤ ∑ slot, max 0 (detectorRequired slot) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  unfold preparedFiniteNestedSourceRequired
  linarith [le_max_left (0 : ℝ) anchorGoodRequired, le_max_left (0 : ℝ) conditionalRequired,
    le_max_right (0 : ℝ) (preparedFiniteForwardCumulative A constants degree.val
      (candidateNestedForwardSeed A constants innerDepth outer.val x))]

theorem cumulative_le_preparedFiniteNestedSourceRequired_of_le
    (outer degree : ℕ) (houter : outer ≤ outerDepth) (hdegree : degree ≤ cutoff) :
    preparedFiniteForwardCumulative A constants degree
      (candidateNestedForwardSeed A constants innerDepth outer x) ≤
    preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired :=
  cumulative_le_preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
    x anchorGoodRequired conditionalRequired detectorRequired
    ⟨outer, Nat.lt_succ_of_le houter⟩ ⟨degree, Nat.lt_succ_of_le hdegree⟩

theorem preparedFiniteNestedSourceRequired_size_rank
    {X : Type*} (N : X → ℕ) (rank : ℝ)
    (hN : ∀ i, Real.exp (preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired) ≤ (N i : ℝ))
    (hRank : Real.exp (preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorGoodRequired conditionalRequired detectorRequired) ≤ rank) :
    ((∀ i, Real.exp anchorGoodRequired ≤ (N i : ℝ)) ∧ Real.exp anchorGoodRequired ≤ rank) ∧
    ((∀ i, Real.exp conditionalRequired ≤ (N i : ℝ)) ∧ Real.exp conditionalRequired ≤ rank) ∧
    (∀ slot, (∀ i, Real.exp (detectorRequired slot) ≤ (N i : ℝ)) ∧
      Real.exp (detectorRequired slot) ≤ rank) ∧
    ∀ (outer : Fin (outerDepth + 1)) (degree : Fin (cutoff + 1)),
      (∀ i, Real.exp (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) ≤ (N i : ℝ)) ∧
      Real.exp (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) ≤ rank := by
  have hfloor : ∀ required : ℝ,
      required ≤ preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
        x anchorGoodRequired conditionalRequired detectorRequired →
      (∀ i, Real.exp required ≤ (N i : ℝ)) ∧ Real.exp required ≤ rank := by
    intro required hrequired
    exact ⟨fun i => (Real.exp_le_exp.mpr hrequired).trans (hN i),
      (Real.exp_le_exp.mpr hrequired).trans hRank⟩
  exact ⟨hfloor _ (anchorGoodRequired_le_preparedFiniteNestedSourceRequired
      A constants innerDepth outerDepth cutoff x anchorGoodRequired conditionalRequired detectorRequired),
    hfloor _ (conditionalRequired_le_preparedFiniteNestedSourceRequired
      A constants innerDepth outerDepth cutoff x anchorGoodRequired conditionalRequired detectorRequired),
    fun slot => hfloor _ (detectorRequired_le_preparedFiniteNestedSourceRequired
      A constants innerDepth outerDepth cutoff x anchorGoodRequired conditionalRequired detectorRequired slot),
    fun outer degree => hfloor _ (cumulative_le_preparedFiniteNestedSourceRequired
      A constants innerDepth outerDepth cutoff x anchorGoodRequired conditionalRequired detectorRequired outer degree)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_preparedFiniteNestedSourceRequired_power_budget
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth inputPower slotBound : ℕ)
    (hA : 2 ≤ A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (Slot : Type*) [Fintype Slot],
      ∀ cutoff ≤ innerDepth, ∀ {x anchorGoodRequired conditionalRequired : ℝ},
      Fintype.card Slot ≤ slotBound → 0 ≤ x →
      anchorGoodRequired ≤ (x + 2) ^ inputPower →
      conditionalRequired ≤ (x + 2) ^ inputPower →
      ∀ (detectorRequired : Slot → ℝ),
      (∀ slot, detectorRequired slot ≤ (x + 2) ^ inputPower) →
      preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff x
        anchorGoodRequired conditionalRequired detectorRequired ≤ (x + 2) ^ C := by
  obtain ⟨D, _, hlocal⟩ :=
    exists_candidateNestedForwardLocal_budget A 0 constants innerDepth outerDepth hA
  let P : Polynomial ℕ := 1 + Polynomial.C (slotBound + 2) *
    (Polynomial.X + Polynomial.C 2) ^ inputPower +
    Polynomial.C ((outerDepth + 1) * (innerDepth + 1)) *
      (Polynomial.X + Polynomial.C 2) ^ D
  obtain ⟨C, hC, hP⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨C, hC, ?_⟩
  intro Slot _ cutoff hcutoff x anchorGoodRequired conditionalRequired hcard hx
    hanchor hconditional detectorRequired hdetector
  classical
  have hinputNonneg : 0 ≤ (x + 2) ^ inputPower := pow_nonneg (by linarith) _
  have hlocalNonneg : 0 ≤ (x + 2) ^ D := pow_nonneg (by linarith) _
  have hanchor' : max 0 anchorGoodRequired ≤ (x + 2) ^ inputPower :=
    max_le hinputNonneg hanchor
  have hconditional' : max 0 conditionalRequired ≤ (x + 2) ^ inputPower :=
    max_le hinputNonneg hconditional
  have hdetectorSum : (∑ slot, max 0 (detectorRequired slot)) ≤
      (slotBound : ℝ) * (x + 2) ^ inputPower := by
    calc
      _ ≤ ∑ _slot : Slot, (x + 2) ^ inputPower :=
        Finset.sum_le_sum (fun slot _ => max_le hinputNonneg (hdetector slot))
      _ = (Fintype.card Slot : ℝ) * (x + 2) ^ inputPower := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hinputNonneg
  have hcumulative (outer : Fin (outerDepth + 1)) (degree : Fin (cutoff + 1)) :
      max 0 (preparedFiniteForwardCumulative A constants degree.val
        (candidateNestedForwardSeed A constants innerDepth outer.val x)) ≤ (x + 2) ^ D := by
    have h := hlocal (gainLog := 0) (stageLog := 0) hx ⟨le_rfl, hx⟩ ⟨le_rfl, hx⟩
      outer.val (Nat.le_of_lt_succ outer.isLt) degree.val
      ((Nat.le_of_lt_succ degree.isLt).trans hcutoff)
    exact max_le hlocalNonneg h.2.2.2.1.2
  have hdegreeSum (outer : Fin (outerDepth + 1)) :
      (∑ degree : Fin (cutoff + 1),
        max 0 (preparedFiniteForwardCumulative A constants degree.val
          (candidateNestedForwardSeed A constants innerDepth outer.val x))) ≤
        ((innerDepth + 1 : ℕ) : ℝ) * (x + 2) ^ D := by
    calc
      _ ≤ ∑ _degree : Fin (cutoff + 1), (x + 2) ^ D :=
        Finset.sum_le_sum (fun degree _ => hcumulative outer degree)
      _ = ((cutoff + 1 : ℕ) : ℝ) * (x + 2) ^ D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.succ_le_succ hcutoff)) hlocalNonneg
  have houterSum :
      (∑ outer : Fin (outerDepth + 1), ∑ degree : Fin (cutoff + 1),
        max 0 (preparedFiniteForwardCumulative A constants degree.val
          (candidateNestedForwardSeed A constants innerDepth outer.val x))) ≤
      (((outerDepth + 1) * (innerDepth + 1) : ℕ) : ℝ) * (x + 2) ^ D := by
    calc
      _ ≤ ∑ _outer : Fin (outerDepth + 1),
          ((innerDepth + 1 : ℕ) : ℝ) * (x + 2) ^ D :=
        Finset.sum_le_sum (fun outer _ => hdegreeSum outer)
      _ = _ := by simp [Nat.cast_mul, mul_assoc]
  have hpoly : 1 + ((slotBound + 2 : ℕ) : ℝ) * (x + 2) ^ inputPower +
      (((outerDepth + 1) * (innerDepth + 1) : ℕ) : ℝ) * (x + 2) ^ D ≤
      (x + 2) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hP x hx
  apply le_trans _ hpoly
  unfold preparedFiniteNestedSourceRequired
  have hmain := add_le_add
    (add_le_add (add_le_add (le_refl (1 : ℝ)) hanchor') hconditional') hdetectorSum
  have htotal := add_le_add hmain houterSum
  convert htotal using 1
  push_cast
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedFiniteNestedSourceRequired_raised_power_budget
    (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth outerDepth basePower lateExponent slotBound : ℕ)
    (hA : 2 ≤ A) (hBase : 1 ≤ basePower) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p →
      ∀ (Slot : Type*) [Fintype Slot], ∀ cutoff ≤ innerDepth,
        Fintype.card Slot ≤ slotBound →
        ∀ detectorRequired : Slot → ℝ,
          (∀ slot, detectorRequired slot ≤ (p + 2) ^ lateExponent) →
          preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
            ((p + 2) ^ basePower) 0 0 detectorRequired ≤ (p + 2) ^ C := by
  obtain ⟨D, _, hrequired⟩ := exists_preparedFiniteNestedSourceRequired_power_budget
    A constants innerDepth outerDepth lateExponent slotBound hA
  let bound : Polynomial ℕ := ((Polynomial.X + 2) ^ basePower + 2) ^ D
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget bound
  refine ⟨C, hC, ?_⟩
  intro p hp Slot _ cutoff hcutoff hcard detectorRequired hdetector
  have hp0 : 0 ≤ p := by linarith
  have hstruct0 : 0 ≤ (p + 2) ^ basePower := by positivity
  have hpStruct : p ≤ (p + 2) ^ basePower := le_power_budget hp0 hBase
  have hinput : (p + 2) ^ lateExponent ≤
      ((p + 2) ^ basePower + 2) ^ lateExponent :=
    pow_le_pow_left₀ (by linarith) (by linarith) lateExponent
  have hactual := hrequired Slot cutoff hcutoff
    (x := (p + 2) ^ basePower) (anchorGoodRequired := 0) (conditionalRequired := 0)
    hcard hstruct0 (by positivity) (by positivity) detectorRequired
    (fun slot => (hdetector slot).trans hinput)
  apply hactual.trans
  simpa [bound, Polynomial.eval₂_pow] using hbound p hp0

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem four_le_exp_neg_mul_of_exp_floor {t required value : ℝ}
    (hgap : t + 2 ≤ required) (hfloor : Real.exp required ≤ value) :
    4 ≤ Real.exp (-t) * value := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      4 = (2 : ℝ) * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul htwo htwo (by norm_num) (Real.exp_nonneg _)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  calc
    4 ≤ Real.exp 2 := hfour
    _ ≤ Real.exp (-t + required) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-t) * Real.exp required := Real.exp_add _ _
    _ ≤ Real.exp (-t) * value :=
      mul_le_mul_of_nonneg_left hfloor (Real.exp_nonneg _)

theorem preparedFiniteNestedSourceTrimExponential (nX : ℕ) {X : Type*}
    (N : X → ℕ) {gainLog required : ℝ} (hg : 0 ≤ gainLog)
    (hgap : gainLog + (nX : ℝ) + 10 ≤ required)
    (hN : ∀ i, Real.exp required ≤ (N i : ℝ)) :
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    0 < τ ∧ τ ≤ 1 / 2 ∧ (nX : ℝ) * τ ≤ 1 / 2 ∧
      ∀ i, 4 ≤ τ * (N i : ℝ) := by
  have hwidth := preparedEarlySpatialWidth nX hg
  refine ⟨hwidth.2.1, hwidth.2.2.1, hwidth.2.2.2.1, ?_⟩
  intro i
  exact four_le_exp_neg_mul_of_exp_floor (by linarith) (hN i)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem two_mul_add_ten_le_preparedFiniteForwardCumulative_one
    (A : ℕ) (constants : ℕ → ℕ) {Bstruct : ℝ}
    (hA : 2 ≤ A) (hBstruct : 0 ≤ Bstruct) :
    2 * Bstruct + 10 ≤ preparedFiniteForwardCumulative A constants 1 Bstruct := by
  have hwork := preparedFiniteForwardWork_nonneg A constants 0 hBstruct
  have hbase : 1 ≤ 4 * Bstruct +
      4 * preparedFiniteForwardWork A constants 0 Bstruct + 16 + A := by
    linarith only [hBstruct, hwork, Nat.cast_nonneg (α := ℝ) A]
  have hlinear : 2 * Bstruct + 10 ≤ 4 * Bstruct +
      4 * preparedFiniteForwardWork A constants 0 Bstruct + 16 + A := by
    linarith only [hBstruct, hwork, Nat.cast_nonneg (α := ℝ) A]
  have hpower : 4 * Bstruct + 4 * preparedFiniteForwardWork A constants 0 Bstruct + 16 + A ≤
      (4 * Bstruct + 4 * preparedFiniteForwardWork A constants 0 Bstruct + 16 + A) ^ A := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (show 1 ≤ A by omega)
  simpa only [preparedFiniteForwardCumulative, Finset.sum_range_one,
    preparedFiniteForwardCap_eq, preparedFiniteForwardParameter_zero] using hlinear.trans hpower

theorem preparedFiniteNestedSourceRequired_trim_log
    {Slot : Type*} [Fintype Slot]
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth cutoff : ℕ)
    (Bstruct anchorGoodRequired conditionalRequired : ℝ) (detectorRequired : Slot → ℝ)
    (nX : ℕ) {gainLog : ℝ}
    (hA : 2 ≤ A) (hcutoff : 1 ≤ cutoff) (hBstruct : 0 ≤ Bstruct)
    (hgain : gainLog ≤ Bstruct) (hdimension : (nX : ℝ) ≤ Bstruct) :
    gainLog + (nX : ℝ) + 10 ≤
      preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff Bstruct
        anchorGoodRequired conditionalRequired detectorRequired := by
  have hfirst := two_mul_add_ten_le_preparedFiniteForwardCumulative_one A constants hA hBstruct
  have htotal : preparedFiniteForwardCumulative A constants 1 Bstruct ≤
      preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff Bstruct
        anchorGoodRequired conditionalRequired detectorRequired := by
    simpa only [candidateNestedForwardSeed_zero] using
      cumulative_le_preparedFiniteNestedSourceRequired_of_le
        A constants innerDepth outerDepth cutoff Bstruct
        anchorGoodRequired conditionalRequired detectorRequired 0 1 (Nat.zero_le _) hcutoff
  exact (by linarith only [hgain, hdimension] :
    gainLog + (nX : ℝ) + 10 ≤ 2 * Bstruct + 10).trans (hfirst.trans htotal)

theorem preparedFiniteNestedSourceRequired_trim_bounds
    {Slot X : Type*} [Fintype Slot]
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth cutoff : ℕ)
    (Bstruct anchorGoodRequired conditionalRequired : ℝ) (detectorRequired : Slot → ℝ)
    (nX : ℕ) (N : X → ℕ) {gainLog : ℝ}
    (hA : 2 ≤ A) (hcutoff : 1 ≤ cutoff) (hBstruct : 0 ≤ Bstruct)
    (hgain : gainLog ≤ Bstruct) (hdimension : (nX : ℝ) ≤ Bstruct)
    (hg : 0 ≤ gainLog)
    (hN : ∀ i, Real.exp
      (preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff Bstruct
        anchorGoodRequired conditionalRequired detectorRequired) ≤ (N i : ℝ)) :
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    0 < τ ∧ τ ≤ 1 / 2 ∧ (nX : ℝ) * τ ≤ 1 / 2 ∧
      ∀ i, 4 ≤ τ * (N i : ℝ) := by
  exact preparedFiniteNestedSourceTrimExponential nX N hg
    (preparedFiniteNestedSourceRequired_trim_log A constants innerDepth outerDepth cutoff
      Bstruct anchorGoodRequired conditionalRequired detectorRequired nX
      hA hcutoff hBstruct hgain hdimension) hN

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForwardPairedSourcePrecision_model_lower
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (isDirect : Bool)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog +
        2 * preparedFiniteForwardWork A stageCountConstant n x + 1 ≤
      preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n isDirect
        x gainLog stageLog := by
  change preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog ≤ _
  have hsource := (preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hs).2.1
  have hwork := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  cases isDirect with
  | false => simp only [preparedFiniteForwardPairedSourcePrecision_model, le_refl]
  | true =>
    rw [preparedFiniteForwardPairedSourcePrecision_direct]
    exact le_add_of_nonneg_right
      (pow_nonneg (add_nonneg (add_nonneg hsource hwork) (Nat.cast_nonneg Cdirect)) Cdirect)

theorem preparedFiniteForwardFixedCenterThreshold_lower
    (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (isDirect : Bool)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    Real.exp (-(2 * preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n
        isDirect x gainLog stageLog + 4 * preparedFiniteForwardWork A stageCountConstant n x + 7)) ≤
      Real.exp (-(2 * preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog +
        4 * preparedFiniteForwardWork A stageCountConstant n x + 8)) / 2 :=
  fixedCenterForecast_source_threshold
    (preparedFiniteForwardPairedSourcePrecision_model_lower A Cdirect stageCountConstant n isDirect
      hx hg hs)
    (preparedFiniteForwardWork_nonneg A stageCountConstant n hx)

theorem preparedFiniteForwardFixedCenterThreshold_half_le_one
    (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    Real.exp (-(2 * preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog +
      4 * preparedFiniteForwardWork A stageCountConstant n x + 8)) / 2 ≤ 1 :=
  fixedCenterForecast_source_threshold_half_le_one
    (preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hs).1
    (preparedFiniteForwardWork_nonneg A stageCountConstant n hx)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.OrdinaryPolynomialPhaseAffineInverse
noncomputable section
namespace OAI

section

namespace Erdos3.OrdinaryPolynomialPhase

noncomputable def factorizationInputOffset (s : ℕ) : ℕ :=
  ⌈budget s⌉₊ + 2

theorem budget_le_factorizationInputOffset (s : ℕ) :
    budget s ≤ (factorizationInputOffset s : ℝ) := by
  apply (Nat.le_ceil _).trans
  exact_mod_cast (Nat.le_add_right ⌈budget s⌉₊ 2)

theorem le_factorizationInputBudget (s : ℕ) {p : ℝ} (_hp : 0 ≤ p) :
    p ≤ p + factorizationInputOffset s :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem factorizationInputBudget_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ p + factorizationInputOffset s :=
  hp.trans (le_factorizationInputBudget s hp)

theorem budget_le_factorizationInputBudget (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    budget s ≤ p + factorizationInputOffset s :=
  (budget_le_factorizationInputOffset s).trans (le_add_of_nonneg_left hp)

theorem factorizationInputBudget_le_power (s c : ℕ) (hc : 2 ≤ c)
    {p : ℝ} (hp : 0 ≤ p) :
    p + factorizationInputOffset s ≤ (p + factorizationInputOffset s + c) ^ c := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hbase : 1 ≤ p + factorizationInputOffset s + c := by
    linarith [factorizationInputBudget_nonneg s hp]
  calc
    p + factorizationInputOffset s ≤ p + factorizationInputOffset s + c :=
      le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ = (p + factorizationInputOffset s + c) ^ 1 := (pow_one _).symm
    _ ≤ (p + factorizationInputOffset s + c) ^ c := pow_le_pow_right₀ hbase (by omega)

theorem exists_factorizationBudget (s c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + factorizationInputOffset s + c) ^ c ≤ (p + C) ^ C := by
  let P : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C (factorizationInputOffset s) + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open _root_.MvPolynomial _root_.OAI.MvPolynomial PolynomialTranslationLie
open scoped TensorProduct NNReal

variable {U : Type*}

noncomputable def orbit (s : ℕ) (_hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) :
    (nilmanifold s).filtration.realification.PolynomialOrbit (fun _ : U => 1) :=
  translationCoordinatePolynomialOrbit weight s weight_pos (weight_le s)
    (fun _ : Fin 0 => (0 : MvPolynomial U ℝ)) (fun i => Fin.elim0 i)
    (rename Sum.inl P)
    (majorParameterRename_degree (fun _ : U => 1) weight
      ((mem_weightedSupportLE_one_iff P s).mpr hP))

theorem orbit_realEval (s : ℕ) (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) (u : U → ℝ) :
    bchRealTranslationHom weight s (weight_le s)
      ((nilmanifold s).filtration.realification.polynomialOrbitRealEval
        (fun _ : U => 1) u (orbit s hs P hP)) = ⟨0, C (eval u P)⟩ := by
  have hslot : ∀ u : U → ℝ,
      specializeMajorParameters (RingHom.id ℝ) (rename (Sum.inl : U → U ⊕ Fin 0) P) u ∈
        weightedSupportLT weight s := by
    intro u α _
    have hα : α = 0 := Subsingleton.elim _ _
    change Finsupp.weight weight α < s
    simpa only [hα, map_zero] using hs
  change bchRealTranslationHom weight s (weight_le s)
    ((weightedFiltration weight s (weight_le s)).realification.polynomialOrbitRealEval
      (fun _ : U => 1) u _) = _
  rw [orbit, translationCoordinatePolynomialOrbit_realEval _ _ _ _ _ _ _ _ hslot,
    specialize_rename]
  rfl

theorem orbit_integerEval (s : ℕ) (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) (x : U → ℤ) :
    bchRealTranslationHom weight s (weight_le s)
      ((nilmanifold s).filtration.realification.polynomialOrbitEval
        (fun _ : U => 1) x (orbit s hs P hP)) =
      ⟨0, C (eval (fun i => (x i : ℝ)) P)⟩ := by
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer, orbit_realEval]

theorem orbit_buffered_eval (s : ℕ) (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) (u : U → ℝ) :
    bufferedTranslationPhase (localTentKernel 0 8 (by decide)) 0
      (bchRealTranslationHom weight s (weight_le s)
        ((nilmanifold s).filtration.realification.polynomialOrbitRealEval
          (fun _ : U => 1) u (orbit s hs P hP))) =
      (Real.fourierChar (eval u P) : ℂ) := by
  rw [orbit_realEval]
  rw [bufferedTranslationPhase_eq_chart (localTentKernel 0 8 (by decide)) 0 _ 0
    (fun i => Fin.elim0 i)]
  have hd : ∀ x y : Fin 0 → ℝ, dist x y = 0 := by
    intro x y
    rw [Subsingleton.elim x y, dist_self]
  simp [bufferedTranslationTerm, translationPhaseArgument, localTentKernel, hd]

private theorem zero_base_orbit (s : ℕ) :
    translationBasePolynomialOrbit weight s weight_pos (weight_le s)
      (fun _ : Fin 0 => (0 : MvPolynomial U ℝ)) (fun i => Fin.elim0 i) = 1 := by
  let := phaseBasisFintype s
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (translationBasePolynomialOrbit weight s weight_pos (weight_le s)
    (fun _ : Fin 0 => (0 : MvPolynomial U ℝ)) (fun i => Fin.elim0 i)).log = 0
  rw [translationBasePolynomialOrbit_log]
  apply VectorPolynomial.coefficients.injective
  ext α
  rw [VectorPolynomial.coefficients_ofCoordinates]
  simp [translationBaseCoordinatePolynomial]

theorem orbit_eq_pure (s : ℕ) (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) :
    orbit s hs P hP = translationPurePolynomialOrbit weight s weight_pos (weight_le s)
      (rename Sum.inl P)
      (majorParameterRename_degree (fun _ : U => 1) weight
        ((mem_weightedSupportLE_one_iff P s).mpr hP)) := by
  rw [orbit, translationCoordinatePolynomialOrbit, zero_base_orbit, one_mul]

theorem orbit_log (s : ℕ) (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) :
    letI := phaseBasisFintype s
    (orbit s hs P hP).log =
      VectorPolynomial.ofCoordinates (R := ℚ) ((weightedBasis weight s weight_pos).baseChange ℝ)
        (translationPolynomialCoordinatePolynomial weight s (rename Sum.inl P)) := by
  rw [orbit_eq_pure]
  rfl

theorem phaseSlotCoefficient_rename (P : MvPolynomial U ℝ) :
    polynomialSlotCoefficient (0 : Fin 0 →₀ ℕ)
      (rename (Sum.inl : U → U ⊕ Fin 0) P) = P := by
  ext α
  rw [polynomialSlotCoefficient_coeff, Finsupp.sumElim_eq_add]
  simp only [Finsupp.mapDomain_zero, add_zero]
  exact coeff_rename_mapDomain _ Sum.inl_injective P α

theorem orbit_coordinate (s : ℕ) (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s)
    (i : WeightedBasisIndex weight s) :
    VectorPolynomial.coordinate
      (((weightedBasis weight s weight_pos).baseChange ℝ).coord i).toAddMonoidHom
      (orbit s hs P hP).log = P := by
  let := phaseBasisFintype s
  rw [orbit_log, VectorPolynomial.coordinate_ofCoordinates]
  cases i with
  | inl i => exact Fin.elim0 i
  | inr α =>
      change polynomialSlotCoefficient α.val (rename Sum.inl P) = P
      rw [Subsingleton.elim α.val 0, phaseSlotCoefficient_rename]

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def preparedFiniteForwardDetectorOffset (depth : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (depth + 1), OrdinaryPolynomialPhase.factorizationInputOffset r

noncomputable def preparedFiniteForwardDetectorPolynomial (depth : ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (preparedFiniteForwardDetectorOffset depth)

theorem preparedFiniteForwardDetectorOffset_phase (depth r : ℕ) (hr : r ≤ depth) :
    OrdinaryPolynomialPhase.budget r ≤ (preparedFiniteForwardDetectorOffset depth : ℝ) := by
  apply (OrdinaryPolynomialPhase.budget_le_factorizationInputOffset r).trans
  exact_mod_cast (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (show r ∈ Finset.range (depth + 1) by simpa using Nat.lt_succ_of_le hr) :
    OrdinaryPolynomialPhase.factorizationInputOffset r ≤ preparedFiniteForwardDetectorOffset depth)

@[simp] theorem preparedFiniteForwardDetectorPolynomial_eval (depth : ℕ) (p : ℝ) :
    (preparedFiniteForwardDetectorPolynomial depth).eval₂ (Nat.castRingHom ℝ) p =
      p + preparedFiniteForwardDetectorOffset depth := by
  simp [preparedFiniteForwardDetectorPolynomial]

theorem preparedFiniteForwardDetectorPolynomial_bounds (depth : ℕ)
    {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) :
    p ≤ (preparedFiniteForwardDetectorPolynomial depth).eval₂ (Nat.castRingHom ℝ)
      (allocatedModelTestLog u p) ∧
    ∀ r ≤ depth, OrdinaryPolynomialPhase.budget r ≤
      (preparedFiniteForwardDetectorPolynomial depth).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog u p) := by
  rw [preparedFiniteForwardDetectorPolynomial_eval]
  have hc : 0 ≤ (preparedFiniteForwardDetectorOffset depth : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ allocatedModelTestLog u p := by
    unfold allocatedModelTestLog
    positivity
  constructor
  · unfold allocatedModelTestLog
    linarith only [hu, hp, hc]
  · intro r hr
    exact (preparedFiniteForwardDetectorOffset_phase depth r hr).trans
      (le_add_of_nonneg_left hlog)

theorem preparedFiniteForwardDetectorPolynomial_stage_bounds
    (depth A Cdirect : ℕ) (constants : ℕ → ℕ) (n : ℕ) (isDirect : Bool)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    preparedFiniteForwardWork A constants n x ≤
      (preparedFiniteForwardDetectorPolynomial depth).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision A Cdirect constants n isDirect x gainLog stageLog)
          (preparedFiniteForwardWork A constants n x)) ∧
    ∀ r ≤ depth, OrdinaryPolynomialPhase.budget r ≤
      (preparedFiniteForwardDetectorPolynomial depth).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision A Cdirect constants n isDirect x gainLog stageLog)
          (preparedFiniteForwardWork A constants n x)) :=
  preparedFiniteForwardDetectorPolynomial_bounds depth
    (preparedFiniteForwardPairedSourcePrecision_nonneg A Cdirect constants n isDirect hx hg hs)
    (preparedFiniteForwardWork_nonneg A constants n hx)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open Module PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

theorem phasePair_finrank_le_of_geometry
    {L : Type} [LieRing L] [LieAlgebra ℚ L] {s t e : ℕ}
    (D : RationalFilteredNilmanifold L t e) {p : ℝ}
    (hD : D.GeometryComplexityLE p) :
    (finrank ℚ (PairAlgebra (weightedSubalgebra weight s) L) : ℝ) ≤ budget s + p := by
  let : FiniteDimensional ℚ (weightedSubalgebra weight s) :=
    (nilmanifold s).basis.finiteDimensional_of_finite
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let : ∀ i : Bool, Module.Finite ℚ (BoolLieFamily (weightedSubalgebra weight s) L i) := by
    intro i
    cases i
    · exact (inferInstance : Module.Finite ℚ L)
    · exact (inferInstance : Module.Finite ℚ (weightedSubalgebra weight s))
  have hphase : (finrank ℚ (weightedSubalgebra weight s) : ℝ) ≤ budget s := by
    rw [Module.finrank_eq_card_basis (nilmanifold s).basis, Fintype.card_fin]
    exact (nilmanifold_geometry s).1
  have hdim : (finrank ℚ L : ℝ) ≤ p := by
    rw [Module.finrank_eq_card_basis D.basis, Fintype.card_fin]
    exact hD.1
  have hpair : finrank ℚ (PairAlgebra (weightedSubalgebra weight s) L) =
      finrank ℚ (weightedSubalgebra weight s) + finrank ℚ L := by
    change finrank ℚ (∀ i : Bool, BoolLieFamily (weightedSubalgebra weight s) L i) = _
    rw [Module.finrank_pi_fintype, Fintype.sum_bool]
    rfl
  rw [hpair, Nat.cast_add]
  exact add_le_add hphase hdim

theorem phasePair_finrank_le
    {L : Type} [LieRing L] [LieAlgebra ℚ L] {s t e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L t e) {U : Type*} {ω : U → ℕ}
    (R : D.Niltest ω) {p : ℝ} (hR : R.ComplexityLE p) :
    (finrank ℚ (PairAlgebra (weightedSubalgebra weight s) L) : ℝ) ≤ budget s + p :=
  phasePair_finrank_le_of_geometry D hR.1

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_polynomial_phase_factorization (s : ℕ) (hs : 0 < s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra weight s)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra weight s)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight s)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra weight s)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L t e) (hts : t < s)
      (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s)
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        (Real.fourierChar (eval (fun i => (x i : ℝ)) P) : ℂ) * R.eval x‖ →
      let N := pi (pairModels (nilmanifold s) (D.raiseStep hts.le))
      ∃ (η : weightedSubalgebra weight s →ₗ[ℚ] ℚ)
        (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra weight s) L)))
          ℚ (PairAlgebra (weightedSubalgebra weight s) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra weight s) L)) → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        η (centralRationalElement weight s hs 1) = 1 ∧
        (∀ i, rationalLogHeight (η ((nilmanifold s).basis i)) ≤ (p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        (finrank ℚ (PairAlgebra (weightedSubalgebra weight s) L) : ℝ) ≤ (p + C) ^ C ∧
        N.filtration.ControlledSymbolFactorization b ω hLayers
          (pairFrequency η (0 : L →ₗ[ℚ] ℚ)) (fun i => (lengths i : ℝ))
          (pairOrbitSymbol (nilmanifold s) (D.raiseStep hts.le)
            (orbit s hs P hP) (D.raiseStepRealOrbit hts.le R.orbit) b ω hLayers)
          ((p + C) ^ C) := by
  obtain ⟨c, hc, hstep⟩ := exists_translation_major_correlation_step_drop s hs
  obtain ⟨C, hC, hbudget⟩ := exists_factorizationBudget s c
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ t e _ _ _ _ _ _ _ _ D hts P hP R p hp hR hRcap
    origin lengths hlengths hU hlarge hcorr
  let := phaseBasisFintype s
  dsimp only
  let q : ℝ := p + factorizationInputOffset s
  have hpq : p ≤ q := le_factorizationInputBudget s hp
  have hq : 0 ≤ q := hp.trans hpq
  have hfixed : budget s ≤ q := budget_le_factorizationInputBudget s hp
  have hcost : (q + c) ^ c ≤ (p + C) ^ C := hbudget p hp
  have hgeometry : (nilmanifold s).GeometryComplexityLE q :=
    GeometryComplexityLE.mono _ (nilmanifold_geometry s) hfixed
  have hlog : Real.log (3 + (2 * bufferedTranslationTermLip weight s
      (localTentKernel 0 8 (by decide)) 0 : ℝ≥0)) ≤ q :=
    (le_max_right _ _).trans hfixed
  have hdetector (x : U → ℤ) :
      bufferedTranslationPhase (localTentKernel 0 8 (by decide)) 0
        (bchRealTranslationHom weight s (weight_le s)
          ((nilmanifold s).filtration.realification.polynomialOrbitEval (fun _ : U => 1)
            x (orbit s hs P hP))) = (Real.fourierChar (eval (fun i => (x i : ℝ)) P) : ℂ) := by
    rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
    exact orbit_buffered_eval s hs P hP (fun i => (x i : ℝ))
  have hcorrelation : Real.exp (-q) ≤
      ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        bufferedTranslationPhase (localTentKernel 0 8 (by decide)) 0
          (bchRealTranslationHom weight s (weight_le s)
            ((nilmanifold s).filtration.realification.polynomialOrbitEval (fun _ : U => 1)
              x (orbit s hs P hP))) * R.eval x‖ := by
    simp_rw [hdetector]
    exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hcorr
  obtain ⟨η, b, ω, hLayers, hη, hηheight, hbheight, hfactor⟩ :=
    hstep weight weight_pos (weight_le s) D hts (localTentKernel 0 8 (by decide)) 0 0
      (by simp) (by simp [realPolynomialMass]) (orbit s hs P hP)
      R q hq hgeometry hlog (hR.mono hpq) hRcap origin lengths hlengths (hU.trans hpq)
      (fun i => (Real.exp_le_exp.mpr hcost).trans (hlarge i)) hcorrelation
  have hdim : (finrank ℚ (PairAlgebra (weightedSubalgebra weight s) L) : ℝ) ≤
      (p + C) ^ C := by
    apply (phasePair_finrank_le (s := s) D R hR).trans
    apply le_trans (b := q)
    · dsimp [q]
      linarith [budget_le_factorizationInputOffset s]
    · exact (factorizationInputBudget_le_power s c hc hp).trans hcost
  refine ⟨η, b, ω, hLayers, hη, fun i => (hηheight i).trans hcost,
    fun i j => (hbheight i j).trans hcost, hdim, ?_⟩
  exact NilpotentLieFiltration.ControlledSymbolFactorization.mono _ b ω hLayers
    hfactor hcost (fun i => by exact_mod_cast hlengths i)

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module PolynomialTranslationLie RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

theorem orbit_symbol_constantCoefficient {U : Type*} (s : ℕ) (hs : 0 < s)
    (G : NilpotentLieFiltration (weightedSubalgebra weight s) s)
    (hG : ∀ j, G.layer j = Submodule.span ℚ
      (weightedBasis weight s weight_pos '' {i | j ≤ weightedBasisGrade weight s i}))
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) :
    coordinate (realifyFunctional (constantCoefficient s)).toAddMonoidHom
      (G.realSymbolRepresentative
        (weightedBasis weight s weight_pos) (weightedBasisGrade weight s)
        hG (fun _ : U => 1)
        (G.realSymbolOfPolynomial
          (weightedBasis weight s weight_pos) (weightedBasisGrade weight s)
          hG (fun _ : U => 1)
          (orbit s hs P hP).log)) = homogeneousComponent s P := by
  let := phaseBasisFintype s
  rw [orbit_log, NilpotentLieFiltration.realSymbolRepresentative_ofCoordinates,
    constantCoefficient_coordinate_ofCoordinates s hs]
  have hcoord := orbit_coordinate s hs P hP (constantBasisIndex s hs)
  rw [orbit_log, coordinate_ofCoordinates] at hcoord
  rw [hcoord, constantBasisIndex_grade]
  rfl

theorem pairOrbitSymbol_scalar_top {U ι L : Type} [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (hs : 0 < s) {e : ℕ} (D : RationalFilteredNilmanifold L s e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra weight s) L)) (ω : ι → ℕ)
    (hF : ∀ j, (pi (pairModels (nilmanifold s) D)).filtration.layer j =
      Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s)
    (q : D.filtration.realification.PolynomialOrbit (fun _ : U => 1)) :
    (pi (pairModels (nilmanifold s) D)).filtration.scalarSymbolPolynomial b ω hF
      (fun _ : U => 1)
      ((constantCoefficient s).comp
        (gradedProjection (pi (pairModels (nilmanifold s) D)).filtration
          (liePiEval (R := ℚ)
            (M := BoolLieFamily (weightedSubalgebra weight s) L) true)).toLinearMap)
      (pairOrbitSymbol (nilmanifold s) D (orbit s hs P hP) q b ω hF) =
        homogeneousComponent s P := by
  let N := pi (pairModels (nilmanifold s) D)
  let c := weightedBasis weight s weight_pos
  let ν := weightedBasisGrade weight s
  have hG : ∀ j, (weightedFiltration weight s (weight_le s)).layer j =
      Submodule.span ℚ (c '' {i | j ≤ ν i}) :=
    weightedFiltration_layer_eq_span weight s weight_pos (weight_le s)
  let φ : PairAlgebra (weightedSubalgebra weight s) L →ₗ⁅ℚ⁆ weightedSubalgebra weight s :=
    liePiEval (R := ℚ) (M := BoolLieFamily (weightedSubalgebra weight s) L) true
  have hfirst := pairOrbitSymbol_first_projection (nilmanifold s) D (fun _ : U => 1)
    b ω hF c ν hG (orbit s hs P hP) q
  have hphase : coordinate (realifyFunctional (constantCoefficient s)).toAddMonoidHom
      ((weightedFiltration weight s (weight_le s)).realSymbolRepresentative c ν hG (fun _ : U => 1)
        ((weightedFiltration weight s (weight_le s)).realSymbolOfPolynomial c ν hG (fun _ : U => 1)
          (orbit s hs P hP).log)) = homogeneousComponent s P := by
    have hh := orbit_symbol_constantCoefficient s hs (weightedFiltration weight s (weight_le s)) hG P hP
    simpa only [c, ν] using hh
  have hresult := N.filtration.homogeneousProjected_scalar_identity
    (weightedFiltration weight s (weight_le s)) b ω hF c ν hG
    (weightedBasis_homogeneous_brackets weight s weight_pos) φ
    (projection_filtered N.filtration φ) (fun _ : U => 1)
    (constantCoefficient s)
    (pairOrbitSymbol (nilmanifold s) D (orbit s hs P hP) q b ω hF).coord
    ((weightedFiltration weight s (weight_le s)).realSymbolOfPolynomial c ν hG (fun _ : U => 1)
      (orbit s hs P hP).log) (homogeneousComponent s P) hfirst hphase
  simpa only [N, c, ν, φ,
    NilpotentLieFiltration.scalarSymbolPolynomial, gradedProjection] using hresult

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_ordinary_polynomial_phase_inverse (s : ℕ) (hs : 0 < s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L t e) (_hts : t < s)
      (P : MvPolynomial U ℝ) (_hP : P.totalDegree ≤ s)
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        (Real.fourierChar (eval (fun i => (x i : ℝ)) P) : ℂ) * R.eval x‖ →
      PolynomialRationalApproximation (fun i => (lengths i : ℝ))
        (Real.exp ((p + C) ^ C)) (homogeneousComponent s P) := by
  obtain ⟨a, _ha, hfactorization⟩ := exists_polynomial_phase_factorization s hs
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 3) ^ 3)
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ t e _ _ _ _ D hts P hP R p hp hR hRcap
    origin lengths hlengths hU hlarge hcorr
  let : FiniteDimensional ℚ (weightedSubalgebra weight s) :=
    (nilmanifold s).basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight s)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra weight s) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] weightedSubalgebra weight s) :=
    realification_moduleTopology_t2 (nilmanifold s).basis
  let q : ℝ := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : q + (q + 3) ^ 3 ≤ (p + C) ^ C := by
    simpa [Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hfirst : q ≤ (p + C) ^ C := by nlinarith [show 0 ≤ (q + 3) ^ 3 by positivity]
  have hlast : (q + 3) ^ 3 ≤ (p + C) ^ C := by linarith
  obtain ⟨η, b, ω, hF, hη, _hηheight, hb, hdim, hfactor⟩ :=
    hfactorization D hts P hP R p hp hR hRcap origin lengths hlengths hU
      (fun i => (Real.exp_le_exp.mpr hfirst).trans (hlarge i)) hcorr
  let N := pi (pairModels (nilmanifold s) (D.raiseStep hts.le))
  let φ : PairAlgebra (weightedSubalgebra weight s) L →ₗ⁅ℚ⁆ weightedSubalgebra weight s :=
    liePiEval (R := ℚ) (M := BoolLieFamily (weightedSubalgebra weight s) L) true
  let X := pairOrbitSymbol (nilmanifold s) (D.raiseStep hts.le)
    (orbit s hs P hP) (D.raiseStepRealOrbit hts.le R.orbit) b ω hF
  have hT : ∀ i, 0 < (lengths i : ℝ) := fun i => by exact_mod_cast hlengths i
  have hθ : ∀ i, rationalLogHeight
      (projectedScalarFunctional N.filtration φ
        (N.filtration.associatedGradedBasis b ω hF i)) ≤ q :=
    pairScalarFunctional_basis_logHeight s hs (D.raiseStep hts.le) b ω hF hq hb
  have hfactor' : N.filtration.ControlledSymbolFactorization b ω hF
      (η.comp φ.toLinearMap) (fun i => (lengths i : ℝ)) X q := by
    rw [← pairFrequency_zero_comp]
    exact hfactor
  have happ := controlledFactorization_approximation_of_normalized_frequency
    N.filtration b ω hF φ hs η hη (fun i => (lengths i : ℝ)) hT X q hq
    (by simpa only [Fintype.card_fin] using hdim) hθ hfactor'
  have htop : N.filtration.scalarSymbolPolynomial b ω hF (fun _ : U => 1)
      (projectedScalarFunctional N.filtration φ) X = homogeneousComponent s P :=
    pairOrbitSymbol_scalar_top s hs (D.raiseStep hts.le) b ω hF P hP
      (D.raiseStepRealOrbit hts.le R.orbit)
  rw [htop] at happ
  exact happ.mono (Real.exp_le_exp.mpr hlast) hT

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_ordinary_polynomial_phase_affine_inverse (s : ℕ) (hs : 0 < s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L t e) (_hts : t < s)
      (P : MvPolynomial U ℝ) (_hP : P.totalDegree ≤ s)
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∀ (r : U → ℤ) (K : ℝ), 1 ≤ K → K ≤ Real.exp p →
      ∀ (N : U → ℝ), (∀ i, 0 < N i) →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, N i ≤ K * (q : ℝ) * lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        (Real.fourierChar (eval (fun i => ((r i + (q : ℤ) * x i : ℤ) : ℝ)) P) : ℂ) *
          R.eval x‖ →
      PolynomialRationalApproximation N (Real.exp ((p + C) ^ C))
        (homogeneousComponent s P) := by
  obtain ⟨a, _, hinverse⟩ := exists_ordinary_polynomial_phase_inverse s hs
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + Polynomial.C s * Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ t e _ _ _ _ D hts P hP R p hp hR hRcap
    q hq hqp r K hK hKp N hN origin lengths hlengths hNL hdim hlarge hcorr
  let b : ℝ := (p + a) ^ a
  have hcost : b + (s : ℝ) * p ≤ (p + C) ^ C := by
    simpa [Q, b, Polynomial.eval₂_pow] using hbudget p hp
  have hfirst : b ≤ (p + C) ^ C := by
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg s) hp)).trans hcost
  let P' := residueAffinePolynomial q r P
  have hP' : P'.totalDegree ≤ s := residueAffinePolynomial_totalDegree_le q r P s hP
  have hcorr' : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
      (Real.fourierChar (eval (fun i => (x i : ℝ)) P') : ℂ) * R.eval x‖ := by
    simpa only [P', residueAffinePolynomial_eval] using hcorr
  have happ : PolynomialRationalApproximation (fun i => (lengths i : ℝ))
      (Real.exp b) (homogeneousComponent s P') :=
    hinverse D hts P' hP' R p hp hR hRcap origin lengths hlengths hdim
      (fun i => (Real.exp_le_exp.mpr hfirst).trans (hlarge i)) hcorr'
  have hbound {z : ℝ} (hz : 0 ≤ z) (hzp : z ≤ Real.exp p) :
      z ^ s * Real.exp b ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ ≤ (Real.exp p) ^ s * Real.exp b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hzp s) (Real.exp_nonneg b)
      _ = Real.exp (b + (s : ℝ) * p) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr hcost
  exact happ.affine_pullback N (fun i => (lengths i : ℝ)) hN
    (fun i => by exact_mod_cast hlengths i) q s hq r K hK hNL
    (Real.exp b) (Real.exp ((p + C) ^ C))
    (hbound (Nat.cast_nonneg q) hqp) (hbound (by linarith) hKp) P hP

end Erdos3.OrdinaryPolynomialPhase

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.MajorPhaseLowFourierExtraction
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_majorPhaseLowFourierExtraction_budget (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := (p + a) ^ a + p + 1
      q ≤ (p + C) ^ C ∧ (q + b) ^ b ≤ (p + C) ^ C ∧
        3 * q + 16 ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + Polynomial.X + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Q + (Q + Polynomial.C b) ^ b + 3 * Q + 16)
  refine ⟨C, hC, ?_⟩
  intro p hp
  dsimp only
  let q : ℝ := (p + a) ^ a + p + 1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb : 0 ≤ (q + b) ^ b := by positivity
  have htotal : q + (q + b) ^ b + 3 * q + 16 ≤ (p + C) ^ C := by
    simpa [Q, q, Polynomial.eval₂_pow] using hbudget p hp
  change q ≤ _ ∧ (q + b) ^ b ≤ _ ∧ 3 * q + 16 ≤ _
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

theorem normalizedTwistFrequencyPolynomial_truncate_correlation
    {X Ω : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (cover d : ℕ) (W : ∀ j, Submodule ℝ (J j → ℝ))
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j)
    (hann : ∀ j, d < j.val + 1 →
      W j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩)))
    (s : Finset Ω) (u : Ω → X → ℝ) (signal : Ω → ℂ) :
    ‖𝔼 x ∈ s, (Real.fourierChar (MvPolynomial.eval (u x)
      (normalizedTwistFrequencyPolynomial cover a poly)) : ℂ) * signal x‖ =
    ‖𝔼 x ∈ s, (Real.fourierChar (MvPolynomial.eval (u x)
      (normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly)) : ℂ) *
        signal x‖ := by
  have he (x : Ω) :
      (Real.fourierChar (MvPolynomial.eval (u x)
        (normalizedTwistFrequencyPolynomial cover a poly)) : ℂ) * signal x =
      (Real.fourierChar (normalizedTwistHighFrequencyConstant cover d a poly) : ℂ) *
        ((Real.fourierChar (MvPolynomial.eval (u x)
          (normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly)) : ℂ) *
            signal x) := by
    rw [normalizedTwistFrequencyPolynomial_low_add_constant cover d W a poly hcoeff hann,
      map_add, eval_C, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
    ring
  simp_rw [he]
  rw [← Finset.mul_expect, norm_mul, Circle.norm_coe, one_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_normalizedTwist_high_frequency_removal_on_progression (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L : Type} [Fintype X] [DecidableEq X]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (J : Fin m → Type) [∀ j, Fintype (J j)] (d : ℕ)
      (D : RationalFilteredNilmanifold L t e) (_htd : t ≤ d)
      (R : D.Niltest (fun _ : X => 1))
      (cover : ℕ) (_hcover : 0 < cover) (a : (Σ j, J j) → ℤ)
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (W : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j)
      (p Rrank : ℝ), 0 ≤ p → R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      (cover : ℝ) ≤ Real.exp p → (∀ i, |(a i : ℝ)| ≤ Real.exp p) →
      ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∀ (start : X → ℤ) (K : ℝ), 1 ≤ K → K ≤ Real.exp p →
      ∀ (N : X → ℝ), (∀ i, 0 < N i) →
      ∀ (origin : X → ℤ) (lengths : X → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, N i ≤ K * (q : ℝ) * (lengths i : ℝ)) →
      (Fintype.card X : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, d < j.val + 1 → HasLayerSamplingRank (j.val + 1)
        N Rrank (W j) (poly j)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        (Real.fourierChar (MvPolynomial.eval (fun i => (start i : ℝ) + (q : ℝ) * (x i : ℝ))
          (normalizedTwistFrequencyPolynomial cover a poly)) : ℂ) * R.eval x‖ →
      ∀ j, d < j.val + 1 → W j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩)) := by
  classical
  choose c hc hinverse using fun j : Fin m =>
    OrdinaryPolynomialPhase.exists_ordinary_polynomial_phase_affine_inverse (j.val + 1)
      (Nat.succ_pos _)
  let B := (∑ j, c j) + 2
  have hcB (j : Fin m) : c j ≤ B :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Nat.le_add_right _ _)
  have hB : 2 ≤ B := by dsimp [B]; omega
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C B) ^ B + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro X L _ _ _ _ t e _ _ _ _ J _ d D htd R cover hcover a poly hpoly W hcoeff p Rrank hp
    hR hRcap hcoverp ha q hq hqp start K hK hKp N hN origin lengths hlengths hNL hX hlarge hRrank hrank hcorr
  have hbudget' : p + (p + B) ^ B + 2 ≤ (p + C) ^ C := by
    simpa [Q, Polynomial.eval₂_pow] using hbudget p hp
  have hbase : 1 ≤ p + B := by
    have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hlocal (j : Fin m) : (p + c j) ^ c j ≤ (p + B) ^ B := by
    have hb : p + (c j : ℝ) ≤ p + B := by
      have hh : (c j : ℝ) ≤ B := Nat.cast_le.mpr (hcB j)
      linarith
    apply (pow_le_pow_left₀ (by positivity) hb _).trans
    exact pow_le_pow_right₀ hbase (hcB j)
  rcases highest_nonannihilating_tag d W a with hann | ⟨h, hd, hw, hhigher⟩
  · exact hann
  · exfalso
    have hhigh (j : Fin m) (hj : h < j) :
        integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j) =
          MvPolynomial.C ((integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j)).coeff 0) :=
      integerRowPolynomial_constant_of_annihilates (W j) _ _ (hcoeff j) (hhigher j hj)
    have hdegree (j : Fin m) := integerRowPolynomial_totalDegree_le
      (fun i => a ⟨j, i⟩) (hpoly j)
    have hphase : (normalizedTwistFrequencyPolynomial cover a poly).totalDegree ≤ h.val + 1 := by
      apply (totalDegree_mul _ _).trans
      simp only [totalDegree_C, zero_add]
      exact taggedScalar_sum_degree h _ hdegree hhigh
    have htop : homogeneousComponent (h.val + 1) (normalizedTwistFrequencyPolynomial cover a poly) =
        MvPolynomial.C (1 / (cover : ℝ)) * homogeneousComponent (h.val + 1)
          (integerRowPolynomial (fun i => a ⟨h, i⟩) (poly h)) := by
      rw [normalizedTwistFrequencyPolynomial, homogeneousComponent_C_mul,
        taggedScalar_sum_top h _ hdegree hhigh]
    have hcost : p + (p + c h) ^ c h ≤ (p + C) ^ C := by linarith [hlocal h]
    have hap := hinverse h D (by omega) (normalizedTwistFrequencyPolynomial cover a poly)
      hphase R p hp hR hRcap q hq hqp start K hK hKp N hN origin lengths hlengths hNL hX
      (fun i => (Real.exp_le_exp.mpr (by linarith : (p + c h) ^ c h ≤ (p + C) ^ C)).trans
        (hlarge i)) (by
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcorr)
    apply normalizedTwistFrequencyPolynomial_top_not_approximation cover hcover h a poly
      (W h) N Rrank (Real.exp ((p + c h) ^ c h)) hN
      ?_ (hrank h hd) ?_ hw htop hap
    · calc
        _ ≤ Real.exp p * Real.exp ((p + c h) ^ c h) :=
          mul_le_mul_of_nonneg_right hcoverp (Real.exp_nonneg _)
        _ = Real.exp (p + (p + c h) ^ c h) := (Real.exp_add _ _).symm
        _ ≤ Rrank := (Real.exp_le_exp.mpr hcost).trans hRrank
    · intro i
      exact (ha ⟨h, i⟩).trans ((Real.exp_le_exp.mpr
        (by linarith [pow_nonneg (show 0 ≤ p + B by positivity) B] : p ≤ (p + C) ^ C)).trans hRrank)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_rank_localized_correlating_frequency (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L : Type} [Fintype X] [DecidableEq X]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (d : ℕ) (D : RationalFilteredNilmanifold L t e) (_htd : t ≤ d)
      (R : D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (p Rrank : ℝ), 0 ≤ p → R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      (Fintype.card X : ℝ) ≤ p → (Fintype.card (Σ j, J j) : ℝ) ≤ p →
      (W.modulus : ℝ) ≤ Real.exp p → (W.cover : ℝ) ≤ Real.exp p →
      (Lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, d < j.val + 1 → HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N, W.eval N poly u * R.eval u‖ →
      ∃ (start length : X → ℕ) (a : (Σ j, J j) → ℤ),
        (∀ i, 0 < length i) ∧
        (∀ i, (N i : ℝ) * Real.exp (-(3 * p + 16)) ≤ length i) ∧
        (∀ i, (N i : ℝ) ≤ Real.exp (3 * p + 16) * W.modulus * length i) ∧
        (∀ v ∈ integerBox length,
          (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i) ∈ integerBox N) ∧
        (∀ j, |(a j : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 v ∈ integerBox length,
          (Real.fourierChar (MvPolynomial.eval
            (fun i => (start i : ℝ) + (W.modulus : ℝ) * v i)
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
          R.eval (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i)‖ ∧
        ∀ j, d < j.val + 1 → U j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩)) := by
  obtain ⟨aC, _, hselect⟩ := exists_localized_correlating_frequency
  obtain ⟨bC, _, hremove⟩ := exists_normalizedTwist_high_frequency_removal_on_progression m
  obtain ⟨C, hC, hbudget⟩ := exists_normalizedTwistExtractionBudget aC bC
  refine ⟨C, hC, ?_⟩
  intro X L _ _ _ _ t e _ _ _ _ J _ periodCap coverCap Lip W d D htd R N poly hpoly
    U hcoeff p Rrank hp hR hcap hX hJ hmod hcover hLip hN hRrank hrank hcorr
  let q : ℝ := (p + aC) ^ aC + 3 * p + 16
  have hpow : 0 ≤ (p + aC) ^ aC := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hsideq : 3 * p + 16 ≤ q := by dsimp [q]; linarith
  have hfreqq : (p + aC) ^ aC ≤ q := by dsimp [q]; linarith
  have hbudget' : q + (q + bC) ^ bC + 3 * p + 16 ≤ (p + C) ^ C := hbudget p hp
  have hremoven : 0 ≤ (q + bC) ^ bC := by positivity
  have hqfinal : q ≤ (p + C) ^ C := by linarith
  have hremovefinal : (q + bC) ^ bC ≤ (p + C) ^ C := by linarith
  have hsidefinal : 3 * p + 16 ≤ (p + C) ^ C := hsideq.trans hqfinal
  have hsmallN (i : X) : Real.exp (3 * p + 16) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hsidefinal).trans (hN i)
  obtain ⟨start, length, a, hpos, hlength, hcomparison, hinside, ha, hselected⟩ :=
    hselect W N poly R.eval p hp hJ hmod hLip hsmallN
      (fun u _ => (R.norm_eval_le u).trans hcap) hcorr
  let R' := R.scalarAffinePullback (W.modulus : ℚ) (fun i => (start i : ℚ))
  have hR' : R'.ComplexityLE q := hR.mono hpq
  have hR'cap : (R'.normBound : ℝ) ≤ 1 := hcap
  have hR'eval (v : X → ℤ) :
      R'.eval v = R.eval (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i) := by
    simpa only [R', Int.cast_natCast, add_comm] using
      R.scalarAffinePullback_eval_integer (W.modulus : ℤ) (fun i => (start i : ℤ)) v
  have hzero : translatedIntegerBox (0 : X → ℤ) length = integerBox length := by
    ext v
    simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
  have hlong (i : X) : Real.exp ((q + bC) ^ bC) ≤ (length i : ℝ) := by
    calc
      _ = Real.exp ((q + bC) ^ bC + (3 * p + 16)) * Real.exp (-(3 * p + 16)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp ((p + C) ^ C) * Real.exp (-(3 * p + 16)) := by
        gcongr
        linarith
      _ ≤ (N i : ℝ) * Real.exp (-(3 * p + 16)) :=
        mul_le_mul_of_nonneg_right (hN i) (Real.exp_nonneg _)
      _ ≤ _ := hlength i
  have hselected' : Real.exp (-q) ≤ ‖𝔼 v ∈ translatedIntegerBox (0 : X → ℤ) length,
      (Real.fourierChar (MvPolynomial.eval
        (fun i => ((start i : ℤ) : ℝ) + (W.modulus : ℝ) * (v i : ℝ))
        (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) * R'.eval v‖ := by
    rw [hzero]
    simpa only [hR'eval, Int.cast_natCast] using
      (Real.exp_le_exp.mpr (neg_le_neg hfreqq)).trans hselected
  have hann := hremove J d D htd R' W.cover W.cover_pos a poly hpoly U hcoeff q Rrank
    hq hR' hR'cap (hcover.trans (Real.exp_le_exp.mpr hpq))
    (fun i => (ha i).trans (Real.exp_le_exp.mpr hfreqq))
    W.modulus W.modulus_pos (hmod.trans (Real.exp_le_exp.mpr hpq))
    (fun i => (start i : ℤ)) (Real.exp (3 * p + 16))
    (Real.one_le_exp (by positivity)) (Real.exp_le_exp.mpr hsideq)
    (fun i => (N i : ℝ)) (fun i => (Real.exp_pos _).trans_le (hN i))
    0 length hpos hcomparison (hX.trans hpq) hlong
    ((Real.exp_le_exp.mpr hremovefinal).trans hRrank) hrank hselected'
  refine ⟨start, length, a, hpos, hlength, hcomparison, hinside, ?_, ?_, hann⟩
  · exact fun i => (ha i).trans (Real.exp_le_exp.mpr (hfreqq.trans hqfinal))
  · exact (Real.exp_le_exp.mpr (neg_le_neg (hfreqq.trans hqfinal))).trans hselected

theorem exists_low_localized_correlating_frequency (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L : Type} [Fintype X] [DecidableEq X]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (d : ℕ) (D : RationalFilteredNilmanifold L t e) (_htd : t ≤ d)
      (R : D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (p Rrank : ℝ), 0 ≤ p → R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      (Fintype.card X : ℝ) ≤ p → (Fintype.card (Σ j, J j) : ℝ) ≤ p →
      (W.modulus : ℝ) ≤ Real.exp p → (W.cover : ℝ) ≤ Real.exp p →
      (Lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, d < j.val + 1 → HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N, W.eval N poly u * R.eval u‖ →
      ∃ (start length : X → ℕ) (a : (Σ j, J j) → ℤ),
        (∀ i, 0 < length i) ∧
        (∀ i, (N i : ℝ) * Real.exp (-(3 * p + 16)) ≤ length i) ∧
        (∀ i, (N i : ℝ) ≤ Real.exp (3 * p + 16) * W.modulus * length i) ∧
        (∀ v ∈ integerBox length,
          (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i) ∈ integerBox N) ∧
        (∀ j, |(a j : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 v ∈ integerBox length,
          (Real.fourierChar (MvPolynomial.eval
            (fun i => (start i : ℝ) + (W.modulus : ℝ) * v i)
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
          R.eval (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i)‖ ∧
        (∀ j, d < j.val + 1 → ∀ i, a ⟨j, i⟩ = 0) ∧
        (normalizedTwistFrequencyPolynomial W.cover a poly).totalDegree ≤ d := by
  obtain ⟨C, hC, hextract⟩ := exists_rank_localized_correlating_frequency m
  refine ⟨C, hC, ?_⟩
  intro X L _ _ _ _ t e _ _ _ _ J _ periodCap coverCap Lip W d D htd R N poly hpoly
    U hcoeff p Rrank hp hR hcap hX hJ hmod hcover hLip hN hRrank hrank hcorr
  obtain ⟨start, length, a, hpos, hlength, hcomparison, hinside, ha, hselected, hann⟩ :=
    hextract J W d D htd R N poly hpoly U hcoeff p Rrank hp hR hcap hX hJ
      hmod hcover hLip hN hRrank hrank hcorr
  refine ⟨start, length, truncateTaggedFrequency d a, hpos, hlength, hcomparison, hinside,
    ?_, ?_, ?_, normalizedTwistFrequencyPolynomial_low_degree W.cover d a poly hpoly⟩
  · intro i
    by_cases hi : i.1.val + 1 ≤ d
    · simpa only [truncateTaggedFrequency, ite_eq_left hi] using ha i
    · simp only [truncateTaggedFrequency, ite_eq_right hi, Int.cast_zero, abs_zero]
      exact Real.exp_nonneg _
  · rw [← normalizedTwistFrequencyPolynomial_truncate_correlation W.cover d U a poly
      hcoeff hann (integerBox length)
      (fun v i => (start i : ℝ) + (W.modulus : ℝ) * v i)
      (fun v => R.eval (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i))]
    exact hselected
  · intro j hj i
    simp only [truncateTaggedFrequency, ite_eq_right (not_le_of_gt hj)]

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial RationalFilteredNilmanifold
open scoped BigOperators TensorProduct Classical

variable {X : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem normalizedTwistFrequencyPolynomial_eq_zero_of_annihilates
    (cover : ℕ) (a : (Σ j, J j) → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (hm : ∀ j α, coefficients (poly j) α ∈ U j)
    (ha : ∀ j, U j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩))) :
    normalizedTwistFrequencyPolynomial cover a poly = 0 := by
  have hz (j : Fin m) : integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j) = 0 := by
    ext α
    rw [integerRowPolynomial_coeff, AddMonoidAlgebra.coeff_zero, ← integerRowLinear_apply]
    exact ha j (hm j α)
  simp only [normalizedTwistFrequencyPolynomial, hz, Finset.sum_const_zero, mul_zero]

theorem exists_normalizedTwist_uniform_box_frequency_comparison (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      {J : Fin m → Type} [∀ j, Fintype (J j)]
      (cover : ℕ), 0 < cover → ∀ (a : (Σ j, J j) → ℤ)
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
      (∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) →
      ∀ (U : ∀ j, Submodule ℝ (J j → ℝ)),
      (∀ j α, coefficients (poly j) α ∈ U j) →
      ∀ (p Rrank : ℝ), 2 ≤ p →
      (cover : ℝ) ≤ Real.exp p → (∀ i, |(a i : ℝ)| ≤ Real.exp p) →
      ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∀ (start : X → ℤ) (K : ℝ), 1 ≤ K → K ≤ Real.exp p →
      ∀ (N : X → ℝ), (∀ i, 0 < N i) →
      ∀ (origin : X → ℤ) (lengths : X → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, N i ≤ K * (q : ℝ) * (lengths i : ℝ)) →
      (Fintype.card X : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1) N Rrank (U j) (poly j)) →
      ‖(𝔼 x ∈ translatedIntegerBox origin lengths,
        (Real.fourierChar (MvPolynomial.eval
          (fun i => (start i : ℝ) + (q : ℝ) * (x i : ℝ))
          (normalizedTwistFrequencyPolynomial cover a poly)) : ℂ)) -
        (if ∀ j, U j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩))
          then 1 else 0)‖ ≤ Real.exp (-p) := by
  classical
  obtain ⟨C, hC, hremove⟩ := exists_normalizedTwist_high_frequency_removal_on_progression m
  refine ⟨C, hC, ?_⟩
  intro X _ _ J _ cover hcover a poly hpoly U hm p Rrank hp hcoverp ha
    q hq hqp start K hK hKp N hN origin lengths hlengths hNL hdim hlarge hRrank hrank
  by_cases hann : ∀ j, U j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩))
  · rw [ite_eq_left hann, normalizedTwistFrequencyPolynomial_eq_zero_of_annihilates cover a poly U hm hann]
    let : ∀ i, NeZero (lengths i) := fun i => ⟨(hlengths i).ne'⟩
    simp only [map_zero, Real.fourierChar.map_zero_eq_one, Circle.coe_one,
      Finset.expect_const (translatedIntegerBox_nonempty lengths origin), sub_self, norm_zero]
    exact (Real.exp_pos _).le
  · rw [ite_eq_right hann, sub_zero]
    apply le_of_lt
    by_contra! hcorr
    let R := Niltest.const (RationalTorus.trivialNilmanifold 0) (fun _ : X => 1) 1
    have hR : R.ComplexityLE p := RationalTorus.trivialNilmanifold_const_one_complexity 0 _ hp
    have hcap : (R.normBound : ℝ) ≤ 1 := by simp [R, Niltest.const]
    have hcorr' : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        (Real.fourierChar (MvPolynomial.eval
          (fun i => (start i : ℝ) + (q : ℝ) * (x i : ℝ))
          (normalizedTwistFrequencyPolynomial cover a poly)) : ℂ) * R.eval x‖ := by
      simpa only [R, Niltest.eval_const, mul_one] using hcorr
    have hall := hremove J 0 (RationalTorus.trivialNilmanifold 0) le_rfl R cover hcover a poly hpoly U
      (fun j α _ => hm j α) p Rrank (by linarith) hR hcap hcoverp ha q hq hqp
      start K hK hKp N hN origin lengths hlengths hNL hdim hlarge hRrank
      (fun j _ => hrank j) hcorr'
    exact hann (fun j => hall j (Nat.succ_pos _))

theorem exists_normalizedTwist_uniform_box_fourier_comparison (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      {J : Fin m → Type} [∀ j, Fintype (J j)]
      {F : Type*} [Fintype F] (cover : ℕ), 0 < cover →
      ∀ (frequency : F → (Σ j, J j) → ℤ) (coeff : F → ℂ)
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
      (∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) →
      ∀ (U : ∀ j, Submodule ℝ (J j → ℝ)),
      (∀ j α, coefficients (poly j) α ∈ U j) →
      ∀ (p Rrank : ℝ), 2 ≤ p →
      (cover : ℝ) ≤ Real.exp p → (∀ b i, |(frequency b i : ℝ)| ≤ Real.exp p) →
      ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∀ (start : X → ℤ) (K : ℝ), 1 ≤ K → K ≤ Real.exp p →
      ∀ (N : X → ℝ), (∀ i, 0 < N i) →
      ∀ (origin : X → ℤ) (lengths : X → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, N i ≤ K * (q : ℝ) * (lengths i : ℝ)) →
      (Fintype.card X : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1) N Rrank (U j) (poly j)) →
      ‖(𝔼 x ∈ translatedIntegerBox origin lengths,
        ∑ b, coeff b * (Real.fourierChar (MvPolynomial.eval
          (fun i => (start i : ℝ) + (q : ℝ) * (x i : ℝ))
          (normalizedTwistFrequencyPolynomial cover (frequency b) poly)) : ℂ)) -
        ∑ b, coeff b * (if ∀ j, U j ≤ LinearMap.ker
          (integerRowLinear (fun i => frequency b ⟨j, i⟩)) then 1 else 0)‖ ≤
        (∑ b, ‖coeff b‖) * Real.exp (-p) := by
  obtain ⟨C, hC, hfreq⟩ := exists_normalizedTwist_uniform_box_frequency_comparison m
  refine ⟨C, hC, ?_⟩
  intro X _ _ J _ F _ cover hcover frequency coeff poly hpoly U hm p Rrank hp hcoverp ha
    q hq hqp start K hK hKp N hN origin lengths hlengths hNL hdim hlarge hRrank hrank
  simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (hfreq cover hcover (frequency b) poly hpoly U hm p Rrank hp hcoverp (ha b)
      q hq hqp start K hK hKp N hN origin lengths hlengths hNL hdim hlarge hRrank hrank)
    (norm_nonneg _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold PolynomialTranslationLie
open scoped TensorProduct NNReal BigOperators

noncomputable def majorPhaseSample {m : ℕ} {X : Type}
    (J : Fin m → Type) [∀ j, Fintype (J j)] (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
    (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
    (r : (X → ℤ) → ℂ) (u : X → ℤ) : ℂ :=
  ((Ψ.value (fun i => MvPolynomial.eval (fun x => (u x : ℝ))
      (lowTaggedPolynomial J d poly i) - c i - (β u i : ℝ)) : ℂ) *
    (Real.fourierChar (MvPolynomial.eval (fun j => ((Sum.elim u (β u) j : ℤ) : ℝ)) F) : ℂ)) * r u

theorem exists_majorPhase_low_localized_correlating_frequency (m d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L : Type} [Fintype X] [DecidableEq X]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold L t e) (_htd : t ≤ d)
      (R : D.Niltest (fun _ : X => 1)) (_hd : 0 < d)
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
      (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
      (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
      (_hF : F ∈ weightedSupportLE
        (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J d poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (W.modulus : ℝ) ≤ Real.exp p → (W.cover : ℝ) ≤ Real.exp p →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, d < j.val + 1 → HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        W.eval N poly u * majorPhaseSample J d poly Ψ c F β R.eval u‖ →
      ∃ (start length : X → ℕ) (a : (Σ j, J j) → ℤ),
        (∀ i, 0 < length i) ∧
        (∀ i, (N i : ℝ) * Real.exp (-((p + C) ^ C)) ≤ length i) ∧
        (∀ i, (N i : ℝ) ≤ Real.exp ((p + C) ^ C) * W.modulus * length i) ∧
        (∀ v ∈ integerBox length,
          (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i) ∈ integerBox N) ∧
        (∀ j, |(a j : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 v ∈ integerBox length,
          (Real.fourierChar (MvPolynomial.eval
            (fun i => (start i : ℝ) + (W.modulus : ℝ) * v i)
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
          majorPhaseSample J d poly Ψ c F β R.eval
            (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i)‖ ∧
        (∀ j, d < j.val + 1 → ∀ i, a ⟨j, i⟩ = 0) ∧
        (normalizedTwistFrequencyPolynomial W.cover a poly).totalDegree ≤ d := by
  obtain ⟨aC, _, hpartner⟩ := exists_majorTranslation_partner_niltest d
  obtain ⟨bC, _, hextract⟩ :=
    NormalizedPolynomialTwist.exists_low_localized_correlating_frequency m
  obtain ⟨C, hC, hbudget⟩ := exists_majorPhaseLowFourierExtraction_budget aC bC
  refine ⟨C, hC, ?_⟩
  intro X L _ _ _ _ t e _ _ _ _ J _ periodCap coverCap Lip W D htd R hd
    N poly hpoly U hcoeff Ψ c F hF β hβ p Rrank hp hR hcap hdim hmod hcover hLip hΨ
    hN hRrank hrank hcorr
  let w := lowTaggedWeight J d
  have hw : ∀ i, 0 < w i := lowTaggedWeight_pos J d
  have hwd : ∀ i, w i ≤ d := lowTaggedWeight_le J d
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  let := moduleTopology ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    realification_moduleTopology_t2 (weightedBasis w d hw)
  let A := fun i => lowTaggedPolynomial J d poly i - MvPolynomial.C (c i)
  have hA : ∀ i, (A i).totalDegree ≤ w i := fun i =>
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (lowTaggedPolynomial_degree J d poly hpoly i)
  have hdimMajor : ((Fintype.card X + Fintype.card (LowTaggedIndex J d) : ℕ) : ℝ) ≤ p := by
    apply le_trans _ hdim
    exact_mod_cast Nat.add_le_add_left (lowTaggedIndex_card_le J d) _
  let M := majorTranslationPartnerModel w d hw hwd D htd
  let : FiniteDimensional ℚ (PairAlgebra (weightedSubalgebra w d) L) :=
    M.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L) :=
    realification_moduleTopology_t2 M.basis
  obtain ⟨S, hSnorm, hS, hSeval⟩ :=
    hpartner w hw hwd D htd R hd Ψ F hF A hA p hp hdimMajor hΨ hR hcap
  have hsample (u : X → ℤ) (hu : u ∈ integerBox N) :
      S.eval u = majorPhaseSample J d poly Ψ c F β R.eval u := by
    have hclose : ∀ i, |MvPolynomial.eval (fun j => (u j : ℝ)) (A i) - (β u i : ℝ)| ≤ 1/2 := by
      simpa only [A, map_sub, eval_C] using hβ u hu
    simpa only [majorPhaseSample, A, map_sub, eval_C] using hSeval u (β u) hclose
  let q : ℝ := (p + aC) ^ aC + p + 1
  have hpow : 0 ≤ (p + aC) ^ aC := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hSq : S.ComplexityLE q := hS.mono (by dsimp [q]; linarith)
  have hcapS : (S.normBound : ℝ) ≤ 1 := by rw [hSnorm]; rfl
  have hX : (Fintype.card X : ℝ) ≤ p := by
    apply le_trans _ hdim
    exact_mod_cast Nat.le_add_right (Fintype.card X) (Fintype.card (Σ j, J j))
  have hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p := by
    apply le_trans _ hdim
    exact_mod_cast Nat.le_add_left (Fintype.card (Σ j, J j)) (Fintype.card X)
  obtain ⟨_, hfinal, hside⟩ := hbudget p hp
  have hcorrS : Real.exp (-q) ≤ ‖𝔼 u ∈ integerBox N, W.eval N poly u * S.eval u‖ := by
    have heq : (𝔼 u ∈ integerBox N, W.eval N poly u * S.eval u) =
        𝔼 u ∈ integerBox N, W.eval N poly u * majorPhaseSample J d poly Ψ c F β R.eval u := by
      apply Finset.expect_congr rfl
      intro u hu
      rw [hsample u hu]
    rw [heq]
    exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hcorr
  obtain ⟨start, length, a, hpos, hlength, hcomparison, hinside, ha, hselected, hhigh, hdegree⟩ :=
    hextract J W d M le_rfl S N poly hpoly U hcoeff q Rrank hq hSq hcapS
      (hX.trans hpq) (hJ.trans hpq)
      (hmod.trans (Real.exp_le_exp.mpr hpq)) (hcover.trans (Real.exp_le_exp.mpr hpq))
      (hLip.trans (Real.exp_le_exp.mpr hpq))
      (fun i => (Real.exp_le_exp.mpr hfinal).trans (hN i))
      ((Real.exp_le_exp.mpr hfinal).trans hRrank) hrank hcorrS
  refine ⟨start, length, a, hpos, ?_, ?_, hinside, ?_, ?_, hhigh, hdegree⟩
  · intro i
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hside))
      (Nat.cast_nonneg (N i))).trans (hlength i)
  · intro i
    exact (hcomparison i).trans (by
      gcongr)
  · exact fun j => (ha j).trans (Real.exp_le_exp.mpr hfinal)
  · have heq : (𝔼 v ∈ integerBox length,
        (Real.fourierChar (MvPolynomial.eval
          (fun i => (start i : ℝ) + (W.modulus : ℝ) * v i)
          (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
        S.eval (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i)) =
        𝔼 v ∈ integerBox length,
        (Real.fourierChar (MvPolynomial.eval
          (fun i => (start i : ℝ) + (W.modulus : ℝ) * v i)
          (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
        majorPhaseSample J d poly Ψ c F β R.eval
          (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i) := by
      apply Finset.expect_congr rfl
      intro v hv
      rw [hsample _ (hinside v hv)]
    rw [heq] at hselected
    exact (Real.exp_le_exp.mpr (neg_le_neg hfinal)).trans hselected

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedFiniteForwardPolynomialCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedFiniteForward_polynomial_cap (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
      {x gainLog stageLog : ℝ}, C ≤ A → 0 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      P.eval₂ (Nat.castRingHom ℝ)
        (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
          preparedFiniteForwardWork A stageCountConstant n x) ≤
        preparedFiniteForwardCap A stageCountConstant n x := by
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro A stageCountConstant n x gainLog stageLog hCA hx hg hs
  have hprec := preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hs
  have hw := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  exact (hpoly _ (add_nonneg hprec.2.1 hw)).trans
    (preparedFiniteForward_phase_cap A stageCountConstant n C hx hg hs hCA)

theorem exists_preparedFiniteForward_composed_phase_cap (Cnative Cmajor : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
      {x gainLog stageLog pMajor : ℝ}, C ≤ A → 0 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x → 0 ≤ pMajor →
      pMajor ≤ (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant n x + Cnative) ^ Cnative →
      (pMajor + Cmajor) ^ Cmajor ≤ preparedFiniteForwardCap A stageCountConstant n x := by
  let P : Polynomial ℕ := ((Polynomial.X + Polynomial.C Cnative) ^ Cnative +
    Polynomial.C Cmajor) ^ Cmajor
  obtain ⟨C, hC, hpoly⟩ := exists_preparedFiniteForward_polynomial_cap P
  refine ⟨C, hC, ?_⟩
  intro A stageCountConstant n x gainLog stageLog pMajor hCA hx hg hs hp hbound
  apply le_trans (pow_le_pow_left₀ (add_nonneg hp (Nat.cast_nonneg Cmajor))
    (add_le_add hbound (le_refl (Cmajor : ℝ))) Cmajor)
  simpa [P, Polynomial.eval₂_pow] using hpoly A stageCountConstant n hCA hx hg hs

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteForwardPairedResourceBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedFiniteForwardPairedResource_budget (Cdirect Cresource : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
      {x gainLog stageLog : ℝ}, 0 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      (preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n true x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant n x + Cresource) ^ Cresource ≤
      (preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
        preparedFiniteForwardWork A stageCountConstant n x + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + (X + Polynomial.C Cdirect) ^ Cdirect +
    Polynomial.C Cresource) ^ Cresource
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro A stageCountConstant n x gainLog stageLog hx hg hs
  let t := preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog +
    preparedFiniteForwardWork A stageCountConstant n x
  have ht : 0 ≤ t := add_nonneg
    (preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hs).2.1
    (preparedFiniteForwardWork_nonneg A stageCountConstant n hx)
  have heq : preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n true x gainLog stageLog +
      preparedFiniteForwardWork A stageCountConstant n x + Cresource =
      t + (t + Cdirect) ^ Cdirect + Cresource := by
    rw [preparedFiniteForwardPairedSourcePrecision_direct]
    dsimp only [t]
    ring
  rw [heq]
  simpa [P, X, Polynomial.eval₂_pow, t] using hpoly t ht

end Erdos3.VectorPolynomial

end

end OAI
end

