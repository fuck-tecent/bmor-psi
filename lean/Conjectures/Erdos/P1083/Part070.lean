import Mathlib
import Conjectures.Erdos.P1083.Part062
import Conjectures.Erdos.P1083.Part063

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.NarrowScale
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators
noncomputable section
theorem regime_B_pow_dimension {d : ℕ} (r : Regime d) (i : ℕ) : r.B i ^ d = r.N i := by
  have hd : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by have := r.dimension_ge_three; omega)
  rw [Regime.B, ← Real.rpow_natCast, ← Real.rpow_mul (r.N_pos i).le,
    one_div_mul_cancel hd, Real.rpow_one]
theorem balanced_cut_product {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) :
    (∏ t : Fin d, D.cutDegree i t) = regime.N i := by
  simp only [TrackA.SeparatedDepthData.cutDegree]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, ← Finset.sum_mul, D.b_sum, zero_mul, Real.exp_zero, mul_one]
  exact regime_B_pow_dimension regime i
theorem degreeBudget_mul_tailBudget {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) :
    D.degreeBudget i * D.tailBudget i = regime.N i := by
  have h := Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun t : Fin d => t.val < j) (D.cutDegree i)
  have heq : D.degreeBudget i * D.tailBudget i = ∏ t : Fin d, D.cutDegree i t := by
    simpa only [TrackA.SeparatedDepthData.degreeBudget,
      TrackA.SeparatedDepthData.tailBudget, not_lt] using h
  exact heq.trans (balanced_cut_product D i)
theorem narrowRate_mul_final_tail {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j) (hlast : j + 1 = d) (i : ℕ) :
    D.narrowRate i * D.tailBudget i = regime.A i := by
  classical
  have htail : Finset.univ.filter (fun t : Fin d => j ≤ t.val) = {⟨j, D.j_lt⟩} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ht
      apply Fin.ext
      change t.val = j
      have := t.isLt
      omega
    · intro h
      rw [h]
  have ht : D.tailBudget i = regime.B i * Real.exp (D.b ⟨j, D.j_lt⟩ * D.s i) := by
    rw [TrackA.SeparatedDepthData.tailBudget, htail, Finset.prod_singleton]
    rfl
  have hn : D.narrowRate i = regime.B i * Real.exp (-D.s i * D.b ⟨j, D.j_lt⟩) := by
    rw [TrackA.SeparatedDepthData.narrowRate, htail, Finset.sum_singleton]
  have he : Real.exp (-D.s i * D.b ⟨j, D.j_lt⟩) *
      Real.exp (D.b ⟨j, D.j_lt⟩ * D.s i) = 1 := by
    rw [← Real.exp_add]
    have hz : -D.s i * D.b ⟨j, D.j_lt⟩ + D.b ⟨j, D.j_lt⟩ * D.s i = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [ht, hn, regime.A_eq_B_sq]
  calc
    _ = regime.B i ^ 2 * (Real.exp (-D.s i * D.b ⟨j, D.j_lt⟩) *
        Real.exp (D.b ⟨j, D.j_lt⟩ * D.s i)) := by ring
    _ = _ := by rw [he, mul_one]
theorem final_narrow_scale {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j) (hlast : j + 1 = d) (i : ℕ) :
    D.degreeBudget i / D.narrowRate i = regime.N i / regime.A i := by
  have hn : 0 < D.narrowRate i := by
    unfold TrackA.SeparatedDepthData.narrowRate
    exact mul_pos (regime.B_pos i) (Real.exp_pos _)
  have ht : 0 < D.tailBudget i := by
    unfold TrackA.SeparatedDepthData.tailBudget
    apply Finset.prod_pos
    intro t _
    exact mul_pos (regime.B_pos i) (Real.exp_pos _)
  calc
    _ = (D.degreeBudget i * D.tailBudget i) / (D.narrowRate i * D.tailBudget i) := by
      field_simp [ne_of_gt hn, ne_of_gt ht]
    _ = _ := by rw [degreeBudget_mul_tailBudget D i, narrowRate_mul_final_tail D hlast i]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackA.DepthHypotheses
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open Filter
open scoped BigOperators Classical Topology
abbrev ProperFlat (d : ℕ) :=
  {a : Point d × Submodule ℂ (Point d) // Module.finrank ℂ a.2 < d}
namespace SeparatedDepthData
variable {d j : ℕ} {regime : Regime d} (D : SeparatedDepthData regime j)
def UniformFlatCap : Prop :=
  Framework.UniformLittleO (fun _ => ProperFlat d)
    (fun i a => ((D.centers i).filter (fun p => p-a.val.1 ∈ a.val.2)).card)
    (fun i _ => (D.centers i).card)
def InitialNoCapture : Prop :=
  ∀ q : ℕ, Framework.UniformLittleO
    (fun _ => {f : Poly d // f ≠ 0 ∧ f.totalDegree ≤ q})
    (fun i f => ((D.centers i).filter (fun p => MvPolynomial.eval p f.val = 0)).card)
    (fun i _ => (D.centers i).card)
def FirstCutInput : Prop :=
  ∃ (E : ℕ → Finset (Poly d)) (bad : ℕ → Finset (Point d)),
    (∀ i, bad i ⊆ D.targets i) ∧
    Framework.LittleO (fun i => ((bad i).card : ℝ)) (fun i => (D.targets i).card) ∧
    Framework.ExpUpper (fun i => {f : Poly d // f ∈ E i})
      (fun _ f => f.val.totalDegree) (fun i _ => D.firstRate i) D.s ∧
    (∀ i Y, Y ∈ D.carriers i →
      Y.Subvariety (AffineVariety.ofIdeal (Ideal.span (E i : Set (Poly d))))) ∧
    ∀ᶠ i in atTop, ∀ q ∈ D.targets i, q ∉ bad i →
      (AffineVariety.ofIdeal (Ideal.span (E i : Set (Poly d)))).IsSmoothAt q ∧
      (AffineVariety.ofIdeal (Ideal.span (E i : Set (Poly d)))).localDimension q < d
def NarrowInput : Prop :=
  ∃ (L : ℕ → ℕ) (E : ℕ → Finset (Poly d)),
    (∀ i, 1 ≤ L i ∧ (∀ f ∈ E i, f.totalDegree ≤ L i) ∧
      IsolatedPoints (E i : Set (Poly d)) (D.centers i)) ∧
    Framework.ExpUpper (fun _ => Unit) (fun i _ => (L i : ℝ)) (fun i _ => regime.B i) D.s
def ComponentTests (sources : ℕ → AffineFamily.Family d) (C : ℝ) (i : ℕ) :=
  {h : AffineVariety d → Poly d // ∀ X ∈ sources i,
    h X ∉ X.ideal ∧ ((h X).totalDegree : ℝ) ≤ regime.B i * Real.exp (C*D.s i)}
def WideInput : Prop :=
  ∃ (k : ℕ) (sources : ℕ → AffineFamily.Family d)
    (sourceOwner : ℕ → Point d → AffineVariety d)
    (lists : ℕ → AffineVariety d → AffineFamily.Family d)
    (ignored : ℕ → Finset (Point d)),
    d-j ≤ k ∧ k < d ∧ (∀ i, AffineFamily.IsPure (sources i) k) ∧
    (∀ i, ignored i ⊆ D.centers i) ∧
    Framework.LittleO (fun i => ((ignored i).card : ℝ)) (fun i => (D.centers i).card) ∧
    (∀ i p, p ∈ D.centers i → p ∉ ignored i →
      sourceOwner i p ∈ sources i ∧ p ∈ (sourceOwner i p).points) ∧
    (∀ i X, X ∈ sources i → lists i X ⊆ D.carriers i) ∧
    (∀ᶠ i in atTop, ∀ X ∈ sources i, ∀ Y ∈ lists i X,
      GenericMovingRootBound X Y (lists i X) ⌊regime.B i ^ (1/2 : ℝ)⌋₊) ∧
    Framework.LittleO
      (fun i => D.incidenceMass i (((D.centers i).product (D.carriers i)).filter
        (fun a => a.1 ∈ ignored i ∨ a.2 ∉ lists i (sourceOwner i a.1)))) (fun _ => 1) ∧
    ∀ C : ℝ, 0 < C → Framework.UniformLittleO (D.ComponentTests sources C)
      (fun i h => ((D.centers i).filter
        (fun p => p ∉ ignored i ∧ MvPolynomial.eval p (h.val (sourceOwner i p)) = 0)).card)
      (fun i _ => (D.centers i).card)
def Hypotheses : Prop :=
  D.DegreeBudgets ∧ D.UniformFlatCap ∧ D.InitialNoCapture ∧ D.FirstCutInput ∧
  (Tendsto (fun i => D.v i / D.s i) atTop (𝓝 0) → D.NarrowInput) ∧
  (Tendsto (fun i => D.s i / D.v i) atTop (𝓝 0) →
    0 < D.b ⟨j, D.j_lt⟩ → d-j < d-1 → D.WideInput)
end SeparatedDepthData
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackD.TripleDegrees
noncomputable section
namespace DistinctDistances.TrackD
open scoped Classical
noncomputable section
theorem radialMapDegree_pos_has_degree {d : ℕ} (p : Point d) (Y : AffineVariety d)
    (ht : 0 < radialMapDegree p Y) :
    GenericallyFiniteRadialDegree p Y (radialMapDegree p Y) := by
  by_cases h : ∃ r, GenericallyFiniteRadialDegree p Y r
  · simpa only [radialMapDegree, dif_pos h] using Nat.find_spec h
  · have hz : radialMapDegree p Y = 0 := by simp only [radialMapDegree, dif_neg h]
    omega
theorem curveTripleValid_mapDegree_pos (p : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hvalid : CurveTripleValid p Y₁ Y₂ Y₃) (hY : Y ∈ ({Y₁, Y₂, Y₃} : Finset _)) :
    0 < radialMapDegree p Y := by
  have hc := hvalid.2.2.2.2.2 Y hY
  have hmem : Y = Y₁ ∨ Y = Y₂ ∨ Y = Y₃ := by simpa using hY
  rcases hmem with rfl | rfl | rfl
  all_goals
    simp only [ite_true, eq_self] at hc
    split_ifs at hc <;> omega
theorem curveTripleValid_projection_comparison
    (p : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hvalid : CurveTripleValid p Y₁ Y₂ Y₃) (hY : Y ∈ ({Y₁, Y₂, Y₃} : Finset _))
    (hcurve : IsCurve Y) :
    (Y.degree : ℝ) / 2 ≤ (radialMapDegree p Y : ℝ) *
      ((radialImage p Y₁).degree : ℝ) := by
  have hv := hvalid
  obtain ⟨h12, h13, hdim, _, hmult, _⟩ := hv
  have hmem : Y = Y₁ ∨ Y = Y₂ ∨ Y = Y₃ := by simpa using hY
  have himage : radialImage p Y = radialImage p Y₁ := by
    rcases hmem with rfl | rfl | rfl
    · rfl
    · exact h12.symm
    · exact h13.symm
  have hdimY : (radialImage p Y).dimension = 1 := by rw [himage]; exact hdim
  have hproj := TrackA.poly_projection_radial Y hcurve.1 1 (by omega) hcurve.2 p
    hdimY (radialMapDegree p Y)
    (radialMapDegree_pos_has_degree p Y (curveTripleValid_mapDegree_pos p Y₁ Y₂ Y₃ Y hvalid hY))
  rw [himage] at hproj
  have hmultY := hmult Y hY
  have hbound : Y.degree / 2 ≤ (radialMapDegree p Y : ℚ) * (radialImage p Y₁).degree := by
    linarith
  exact_mod_cast hbound
theorem curveTripleValid_target_removal_bound
    (p : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hvalid : CurveTripleValid p Y₁ Y₂ Y₃) (hY : Y ∈ ({Y₂, Y₃} : Finset _)) :
    2 * (if Y₁ = Y then 1 else 0 : ℕ) ≤ radialMapDegree p Y := by
  by_cases hs : Y₁ = Y
  · have hmem : Y = Y₂ ∨ Y = Y₃ := by simpa using hY
    have hYall : Y ∈ ({Y₁, Y₂, Y₃} : Finset _) := by simp [← hs]
    have hc := hvalid.2.2.2.2.2 Y hYall
    rw [if_pos hs]
    rcases hmem with rfl | rfl
    all_goals
      simp only [ite_true, eq_self] at hc
      split_ifs at hc <;> omega
  · simp [hs]
theorem curveTripleValid_target_multiplicity_lower
    (p : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hvalid : CurveTripleValid p Y₁ Y₂ Y₃) (hY : Y ∈ ({Y₂, Y₃} : Finset _))
    (hcurve : IsCurve Y) (μ : ℝ)
    (hbranches : ((radialMapDegree p Y - (if Y₁ = Y then 1 else 0) : ℕ) : ℝ) ≤ μ) :
    (Y.degree : ℝ) ≤ 4 * ((radialImage p Y₁).degree : ℝ) * μ := by
  have hYall : Y ∈ ({Y₁, Y₂, Y₃} : Finset _) := by
    have hmem : Y = Y₂ ∨ Y = Y₃ := by simpa using hY
    rcases hmem with rfl | rfl <;> simp
  have hdegree := hvalid.2.2.2.1
  apply residual_branch_degree_lower (Y.degree : ℝ) ((radialImage p Y₁).degree : ℝ) μ
    (radialMapDegree p Y) (if Y₁ = Y then 1 else 0)
  · exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 2) hdegree)
  · exact curveTripleValid_target_removal_bound p Y₁ Y₂ Y₃ Y hvalid hY
  · exact curveTripleValid_projection_comparison p Y₁ Y₂ Y₃ Y hvalid hYall hcurve
  · exact hbranches
theorem curveTripleValid_repeated_target_residual_ge_two
    (p : Point 3) (Y₁ Y₂ : AffineVariety 3) (hvalid : CurveTripleValid p Y₁ Y₂ Y₂) :
    2 ≤ radialMapDegree p Y₂ - (if Y₁ = Y₂ then 1 else 0) := by
  have hc := hvalid.2.2.2.2.2 Y₂ (by simp)
  simp only [ite_true, eq_self] at hc
  by_cases hs : Y₁ = Y₂
  · simp only [if_pos hs] at hc ⊢
    omega
  · simp only [if_neg hs] at hc ⊢
    omega
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.TriplePlaneBudget
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem projective_irreducible_isPure {n : ℕ} (C : ProjectiveVariety n)
    (hC : C.IsIrreducible) (k : ℕ) (hdim : C.dimension = k) : C.IsPure k := by
  letI : C.ideal.IsPrime := hC
  intro W
  have hW : W.val.ideal ∈ C.ideal.minimalPrimes := W.property
  rw [Ideal.minimalPrimes_eq_subsingleton_self] at hW
  have hI : W.val.ideal = C.ideal := by simpa using hW
  have heq : W.val = C := ProjectiveVariety.ext hI
  simpa [heq] using hdim
theorem projective_irreducible_degree_pos {n : ℕ} (C : ProjectiveVariety n)
    (hC : C.IsIrreducible) : 0 < C.degree := by
  have hdegree := C.affineCone.one_le_degree hC.ne_top
  rw [ProjectiveVariety.degree_cone] at hdegree
  linarith
private theorem aux815_irreducible_subvariety_eq_of_pos_dimension_eq {n : ℕ}
    (V W : AffineVariety n) (hV : V.IsIrreducible) (hW : W.IsIrreducible)
    (hVW : V.Subvariety W) (hpos : 0 < W.dimension)
    (hdim : V.dimension = W.dimension) : V = W := by
  letI : V.ideal.IsPrime := hV
  by_contra hne
  have hstrict : W.ideal < V.ideal := lt_of_le_of_ne hVW (by
    intro heq
    exact hne (AffineVariety.ext heq.symm))
  obtain ⟨f, hfV, hfW⟩ := SetLike.exists_of_lt hstrict
  have hcut : W.ideal ⊔ Ideal.span {f} ≤ V.ideal := by
    apply sup_le hVW
    apply Ideal.span_le.mpr
    intro a ha
    have heq : a = f := Set.mem_singleton_iff.mp ha
    change a ∈ V.ideal
    rw [heq]
    exact hfV
  obtain ⟨J, hJ, hJV⟩ := Ideal.exists_minimalPrimes_le hcut
  let Z : AffineVariety n := ⟨J, hJ.isPrime.isRadical⟩
  letI : Z.ideal.IsPrime := hJ.isPrime
  have hcomp : Z.IsComponentOf (W.ideal ⊔ Ideal.span {f}) := hJ
  have hZd : Z.dimension = W.dimension - 1 :=
    TrackA.fa_bezout_proper_dimension W Z hW f hfW hcomp (W.dimension - 1) (by omega)
  have hle : V.dimension ≤ Z.dimension :=
    OAI.QuarticPowerFree.affineDimension_antitone Z.ideal V.ideal hJV
  omega
private theorem projective_curve_equation_not_mem {C D : ProjectiveVariety 3}
    (hC : C.IsIrreducible) (hD : D.IsIrreducible)
    (hdimC : C.dimension = 1) (hdimD : D.dimension = 1) (hne : C ≠ D)
    (fD : Poly 3) (hfD : D.ideal = Ideal.span {fD}) : fD ∉ C.ideal := by
  intro hf
  have hCne : C.points.Nonempty := ProjectiveFamily.irreducible_points_nonempty C hC
  have hDne : D.points.Nonempty := ProjectiveFamily.irreducible_points_nonempty D hD
  have hCdim : C.affineCone.dimension = 2 := by
    rw [ProjectiveVariety.dimension_cone C hCne, hdimC]
  have hDdim : D.affineCone.dimension = 2 := by
    rw [ProjectiveVariety.dimension_cone D hDne, hdimD]
  have hsub : C.affineCone.Subvariety D.affineCone := by
    change D.ideal ≤ C.ideal
    rw [hfD]
    exact Ideal.span_le.mpr (by
      intro q hq
      have hq' : q = fD := by simpa using hq
      rw [hq']
      exact hf)
  have heq := aux815_irreducible_subvariety_eq_of_pos_dimension_eq C.affineCone D.affineCone
    hC hD hsub (by rw [hDdim]; norm_num) (by rw [hCdim, hDdim])
  apply hne
  apply ProjectiveVariety.ext
  exact congrArg AffineVariety.ideal heq
private theorem projective_affineChart_irreducible {C : ProjectiveVariety 3}
    (hC : C.IsIrreducible) (i : Fin 3) (p : ProjectivePoint 3)
    (hp : p ∈ C.points) (hpi : p.rep i ≠ 0) :
    (C.affineChart i).IsIrreducible := by
  let ℓ : Poly 3 := MvPolynomial.X i
  have hℓhom : ℓ.IsHomogeneous 1 := by
    simpa [ℓ] using MvPolynomial.isHomogeneous_X ℂ i
  have hℓnot : ℓ ∉ C.ideal := by
    intro hℓ
    have hz := hp p.rep p.rep_nonzero (Projectivization.mk_rep p) ℓ hℓ
    exact hpi (by simpa [ℓ, MvPolynomial.aeval_eq_eval] using hz)
  let Z : AffineVariety 3 := TrackA.projectiveLinearSlice C ℓ
  have hZprime : Z.ideal.IsPrime :=
    TrackA.linearSlice_irreducible C hC ℓ hℓhom hℓnot
  have hZideal : Z.ideal = C.ideal ⊔ Ideal.span {ℓ - 1} :=
    TrackA.linearSlice_ideal C hC ℓ hℓhom hℓnot
  have hsurj : Function.Surjective (chartPullback i) := by
    intro q
    exact ⟨MvPolynomial.rename i.succAbove q, TrackA.chartPullback_rename i q⟩
  have hkerZ : RingHom.ker (chartPullback i).toRingHom ≤ Z.ideal := by
    intro q hq
    rw [← AffineVariety.vanishingIdeal_points Z, MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hydata : y ∈ C.affineCone.points ∧ MvPolynomial.eval y ℓ = 1 :=
      (TrackA.linearSlice_points C ℓ y).mp hy
    have hyi : y i = 1 := by simpa [ℓ] using hydata.2
    let x : Point 2 := fun j => y (i.succAbove j)
    have hvec : Fin.insertNth i 1 x = y := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨a, rfl⟩
      · simp [x, hyi]
      · simp [x]
    have hqzero : chartPullback i q = 0 := RingHom.mem_ker.mp hq
    change MvPolynomial.eval y q = 0
    rw [← hvec, ← TrackA.chartPullback_eval i q x, hqzero]
    simp
  have hspanMap : (Ideal.span {ℓ - 1}).map (chartPullback i).toRingHom = ⊥ := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [ℓ, chartPullback]
  have hchartIdeal : (C.affineChart i).ideal = Z.ideal.map (chartPullback i).toRingHom := by
    calc
      (C.affineChart i).ideal = C.ideal.map (chartPullback i).toRingHom :=
        TrackA.affineChart_ideal_exact C i
      _ = (C.ideal ⊔ Ideal.span {ℓ - 1}).map (chartPullback i).toRingHom := by
        rw [Ideal.map_sup, hspanMap]
        simp
      _ = Z.ideal.map (chartPullback i).toRingHom := by rw [← hZideal]
  letI : Z.ideal.IsPrime := hZprime
  change (C.affineChart i).ideal.IsPrime
  rw [hchartIdeal]
  exact Ideal.map_isPrime_of_surjective hsurj hkerZ
private def budgetPointVariety {n : ℕ} (x : Point n) : AffineVariety n :=
  ⟨pointIdeal x, (pointIdeal_isMaximal x).isPrime.isRadical⟩
private theorem budgetPointVariety_injective {n : ℕ} :
    Function.Injective (budgetPointVariety (n := n)) := by
  intro x y h
  have hI : pointIdeal x = pointIdeal y := congrArg AffineVariety.ideal h
  funext i
  have hxi : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal x := by
    change MvPolynomial.X i - MvPolynomial.C (x i) ∈
      MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have hyi : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal y := by
    rw [← hI]
    exact hxi
  have heval := (MvPolynomial.mem_vanishingIdeal_singleton_iff y _).mp hyi
  have heval' : y i - x i = 0 := by simpa using heval
  exact (sub_eq_zero.mp heval').symm
private theorem budgetPointVariety_irreducible {n : ℕ} (x : Point n) :
    (budgetPointVariety x).IsIrreducible := (pointIdeal_isMaximal x).isPrime
private theorem budgetPointVariety_dimension {n : ℕ} (x : Point n) :
    (budgetPointVariety x).dimension = 0 := by
  let I : Ideal (Poly n) := pointIdeal x
  let ev : Poly n →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  have hI : I = RingHom.ker ev.toRingHom := by
    ext f
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n)) ↔
      f ∈ RingHom.ker ev.toRingHom
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
    rfl
  have hev : Function.Surjective ev := by
    intro c
    exact ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly n ⧸ I) ≃ₐ[ℂ] ℂ := by
    rw [hI]
    exact Ideal.quotientKerAlgEquivOfSurjective hev
  have htrdeg : Algebra.trdeg ℂ (Poly n ⧸ I) = 0 := by
    letI : Algebra.IsAlgebraic ℂ (Poly n ⧸ I) := e.symm.isAlgebraic
    exact trdeg_eq_zero_iff.mpr ‹Algebra.IsAlgebraic ℂ (Poly n ⧸ I)›
  have hdim := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg I
    (OAI.QuarticPowerFree.coordinateHilbert I)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually I)
  have hnat : (OAI.QuarticPowerFree.coordinateHilbert I).natDegree = 0 := by
    exact_mod_cast hdim.trans htrdeg
  change OAI.QuarticPowerFree.affineDimension I = 0
  exact hnat
private theorem chartCoordinates_injective_on {i : Fin 3}
    {S : Finset (ProjectivePoint 3)}
    (hchart : ∀ p ∈ S, chartIndex p = i) :
    Set.InjOn (chartCoordinates i) (S : Set (ProjectivePoint 3)) := by
  intro p hp q hq hcoord
  have hpi : p.rep i ≠ 0 := by rw [← hchart p hp]; exact chartIndex_nonzero p
  have hqi : q.rep i ≠ 0 := by rw [← hchart q hq]; exact chartIndex_nonzero q
  let vp : Point 3 := (p.rep i)⁻¹ • p.rep
  let vq : Point 3 := (q.rep i)⁻¹ • q.rep
  have hnorm : vp = vq := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with hij | ⟨k, hk⟩
    · subst j
      simp [vp, vq, hpi, hqi]
    · subst j
      have h := congrFun hcoord k
      dsimp [chartCoordinates] at h
      dsimp [vp, vq, Pi.smul_apply, smul_eq_mul]
      simpa only [div_eq_mul_inv, mul_comm] using h
  have hpne : vp ≠ 0 := smul_ne_zero (inv_ne_zero hpi) p.rep_nonzero
  have hqne : vq ≠ 0 := smul_ne_zero (inv_ne_zero hqi) q.rep_nonzero
  have hmkp : Projectivization.mk ℂ vp hpne = p := by
    rw [← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' ℂ vp p.rep hpne p.rep_nonzero).2
      ⟨(p.rep i)⁻¹, by simp [vp]⟩
  have hmkq : Projectivization.mk ℂ vq hqne = q := by
    rw [← Projectivization.mk_rep q]
    exact (Projectivization.mk_eq_mk_iff' ℂ vq q.rep hqne q.rep_nonzero).2
      ⟨(q.rep i)⁻¹, by simp [vq]⟩
  have hmk : Projectivization.mk ℂ vp hpne = Projectivization.mk ℂ vq hqne := by
    apply (Projectivization.mk_eq_mk_iff' ℂ vp vq hpne hqne).2
    exact ⟨1, by simpa only [one_smul] using hnorm.symm⟩
  calc
    p = Projectivization.mk ℂ vp hpne := hmkp.symm
    _ = Projectivization.mk ℂ vq hqne := hmk
    _ = q := hmkq
private theorem totalDegree_pos_of_eval_zero {n : ℕ} (f : Poly n)
    (hf : f ≠ 0) (x : Point n) (hfx : MvPolynomial.eval x f = 0) :
    0 < f.totalDegree := by
  by_contra hnot
  have hz : f.totalDegree = 0 := Nat.eq_zero_of_not_pos hnot
  have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
  rw [hconst, MvPolynomial.eval_C] at hfx
  apply hf
  rw [hconst, hfx, map_zero]
private theorem projective_chart_product_budget
    (C D : ProjectiveVariety 3) (hC : C.IsIrreducible) (hD : D.IsIrreducible)
    (hdimC : C.dimension = 1) (hdimD : D.dimension = 1) (hne : C ≠ D)
    (fC fD : Poly 3) (hfC : fC ≠ 0) (hfD : fD ≠ 0)
    (hhomC : fC.IsHomogeneous fC.totalDegree) (hhomD : fD.IsHomogeneous fD.totalDegree)
    (hCIdeal : C.ideal = Ideal.span {fC}) (hDIdeal : D.ideal = Ideal.span {fD})
    (hdegreeC : (fC.totalDegree : ℚ) = C.degree)
    (hdegreeD : (fD.totalDegree : ℚ) = D.degree)
    (i : Fin 3) (S : Finset (ProjectivePoint 3))
    (hchart : ∀ p ∈ S, chartIndex p = i)
    (hS : ∀ p ∈ S, p ∈ C.points ∧ p ∈ D.points) :
    ∑ p ∈ S, C.multiplicity p * D.multiplicity p ≤ C.degree * D.degree := by
  classical
  have hCdegreeNonneg := (projective_irreducible_degree_pos C hC).le
  have hDdegreeNonneg := (projective_irreducible_degree_pos D hD).le
  by_cases hSempty : S = ∅
  · simpa [hSempty] using mul_nonneg hCdegreeNonneg hDdegreeNonneg
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
  obtain ⟨p₀, hp₀⟩ := hSne
  have hpi (p : ProjectivePoint 3) (hp : p ∈ S) : p.rep i ≠ 0 := by
    rw [← hchart p hp]
    exact chartIndex_nonzero p
  have hXi : MvPolynomial.X i ∉ C.ideal := by
    intro h
    have heval := (hS p₀ hp₀).1 p₀.rep p₀.rep_nonzero (Projectivization.mk_rep p₀)
      (MvPolynomial.X i) h
    have heval' : MvPolynomial.eval p₀.rep (MvPolynomial.X i) = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using heval
    exact hpi p₀ hp₀ (by simpa using heval')
  let u : Poly 2 := chartPullback i fC
  let v : Poly 2 := chartPullback i fD
  let φ : Poly 3 →ₐ[ℂ] Poly 2 := chartPullback i
  let V : AffineVariety 2 := C.affineChart i
  let W : AffineVariety 2 := D.affineChart i
  obtain ⟨hu, hVIdeal⟩ := TrackA.principal_chart_equation C fC hfC hhomC hCIdeal i
  obtain ⟨hv, hWIdeal⟩ := TrackA.principal_chart_equation D fD hfD hhomD hDIdeal i
  have hVirr : V.IsIrreducible := projective_affineChart_irreducible
    hC i p₀ (hS p₀ hp₀).1 (hpi p₀ hp₀)
  have hVpoint₀ : chartCoordinates i p₀ ∈ V.points :=
    (C.chart_mem_iff p₀ i (hpi p₀ hp₀)).mpr (hS p₀ hp₀).1
  have huEval₀ : MvPolynomial.eval (chartCoordinates i p₀) u = 0 := by
    have humem : u ∈ V.ideal := by rw [hVIdeal]; exact Ideal.subset_span rfl
    exact hVpoint₀ u humem
  have hvEval₀ : MvPolynomial.eval (chartCoordinates i p₀) v = 0 := by
    have hvmem : v ∈ W.ideal := by rw [hWIdeal]; exact Ideal.subset_span rfl
    have hWpoint₀ : chartCoordinates i p₀ ∈ W.points :=
      (D.chart_mem_iff p₀ i (hpi p₀ hp₀)).mpr (hS p₀ hp₀).2
    exact hWpoint₀ v hvmem
  have huDegree : 0 < u.totalDegree := by
    exact totalDegree_pos_of_eval_zero u hu (chartCoordinates i p₀) huEval₀
  have hvDegree : 0 < v.totalDegree := by
    exact totalDegree_pos_of_eval_zero v hv (chartCoordinates i p₀) hvEval₀
  have hVdim : V.dimension = 1 := by
    change OAI.QuarticPowerFree.affineDimension V.ideal = 1
    rw [hVIdeal]
    exact OAI.QuarticPowerFree.affineDimension_hypersurface u hu huDegree
  have hVchartMap : V.ideal = C.ideal.map φ.toRingHom :=
    TrackA.affineChart_ideal_exact C i
  have hvNotV : v ∉ V.ideal := by
    intro hvV
    have hDnotC : fD ∉ C.ideal :=
      projective_curve_equation_not_mem hC hD hdimC hdimD hne fD hDIdeal
    have hvMap : v ∈ C.ideal.map φ.toRingHom := by rw [← hVchartMap]; exact hvV
    obtain ⟨a, haC, hmapa⟩ :=
      (Ideal.mem_map_iff_of_surjective φ.toRingHom (by
        intro q
        exact ⟨MvPolynomial.rename i.succAbove q, TrackA.chartPullback_rename i q⟩)).mp hvMap
    have hmapfD : φ.toRingHom fD = v := rfl
    have hker : fD - a ∈ RingHom.ker φ.toRingHom := by
      rw [RingHom.mem_ker, map_sub, hmapfD, hmapa, sub_self]
    let Z : AffineVariety 3 := TrackA.projectiveLinearSlice C (MvPolynomial.X i)
    have hℓhom : (MvPolynomial.X i).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ i
    have hZideal : Z.ideal = C.ideal ⊔ Ideal.span {MvPolynomial.X i - 1} :=
      TrackA.linearSlice_ideal C hC (MvPolynomial.X i) hℓhom hXi
    have hkerZ : RingHom.ker φ.toRingHom ≤ Z.ideal := by
      intro q hq
      rw [← AffineVariety.vanishingIdeal_points Z, MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      have hydata : y ∈ C.affineCone.points ∧ MvPolynomial.eval y (MvPolynomial.X i) = 1 :=
        (TrackA.linearSlice_points C (MvPolynomial.X i) y).mp hy
      have hyi : y i = 1 := by simpa using hydata.2
      let x : Point 2 := fun j => y (i.succAbove j)
      have hvec : Fin.insertNth i 1 x = y := by
        funext j
        rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, hk⟩
        · subst j; simp [x, hyi]
        · subst j; simp [x]
      have hqzero : φ q = 0 := RingHom.mem_ker.mp hq
      change MvPolynomial.eval y q = 0
      rw [← hvec, ← TrackA.chartPullback_eval i q x, hqzero]
      simp
    have hfslice : fD ∈ Z.ideal := by
      have hqa : fD - a ∈ Z.ideal := hkerZ hker
      have haZ : a ∈ Z.ideal := by
        rw [hZideal]
        exact (le_sup_left : C.ideal ≤ C.ideal ⊔ Ideal.span {MvPolynomial.X i - 1}) haC
      have hsum : (fD - a) + a ∈ Z.ideal := Z.ideal.add_mem hqa haZ
      simpa using hsum
    have hlin := (TrackA.homogeneous_mem_linearSlice_iff C hC
      (MvPolynomial.X i) fD hℓhom hXi hhomD).mp hfslice
    exact hDnotC hlin
  let eqs : Fin 2 → Poly 2 := fun j => if j.val = 0 then u else v
  have hrange : Set.range eqs = {u, v} := by
    ext q
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [eqs]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [eqs]
      · refine ⟨⟨1, by omega⟩, ?_⟩
        simp [eqs]
  let J : Ideal (Poly 2) := Ideal.span (Set.range eqs)
  have hJsystem : J = Ideal.span {u, v} := by
    change Ideal.span (Set.range eqs) = Ideal.span {u, v}
    rw [hrange]
  have hJpair : J = V.ideal ⊔ Ideal.span {v} := by
    rw [hJsystem, Ideal.span_insert, ← hVIdeal]
  have hpointMinimal (p : ProjectivePoint 3) (hp : p ∈ S) :
      pointIdeal (chartCoordinates i p) ∈ J.minimalPrimes := by
    let x : Point 2 := chartCoordinates i p
    have hxV : x ∈ V.points := (C.chart_mem_iff p i (hpi p hp)).mpr (hS p hp).1
    have hxW : x ∈ W.points := (D.chart_mem_iff p i (hpi p hp)).mpr (hS p hp).2
    have humem : u ∈ V.ideal := by rw [hVIdeal]; exact Ideal.subset_span rfl
    have hvmem : v ∈ W.ideal := by rw [hWIdeal]; exact Ideal.subset_span rfl
    have hux : MvPolynomial.eval x u = 0 := hxV u humem
    have hvx : MvPolynomial.eval x v = 0 := hxW v hvmem
    have hJle : J ≤ pointIdeal x := by
      rw [hJsystem]
      apply Ideal.span_le.mpr
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x u).2 hux
      · exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x v).2 hvx
    letI : (pointIdeal x).IsPrime := (pointIdeal_isMaximal x).isPrime
    obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le hJle
    let Z : AffineVariety 2 := ⟨Q, hQmin.isPrime.isRadical⟩
    have hZcomp : Z.IsComponentOf (V.ideal ⊔ Ideal.span {v}) := by
      change Q ∈ (V.ideal ⊔ Ideal.span {v}).minimalPrimes
      rw [← hJpair]
      exact hQmin
    have hZdim : Z.dimension = 0 :=
      TrackA.fa_bezout_proper_dimension V Z hVirr v hvNotV hZcomp 0 hVdim
    letI : Q.IsPrime := hQmin.isPrime
    have hQdim : OAI.QuarticPowerFree.affineDimension Q = 0 := hZdim
    have hQmax : Q.IsMaximal := OAI.QuarticPowerFree.zeroDim_isMaximal Q hQdim
    have hQeq : Q = pointIdeal x :=
      hQmax.eq_of_le (pointIdeal_isMaximal x).ne_top hQle
    rw [← hQeq]
    exact hQmin
  let T : Finset (Point 2) := S.image (chartCoordinates i)
  let F : AffineFamily.Family 2 := T.image budgetPointVariety
  have hFpure : AffineFamily.IsPure F 0 := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨budgetPointVariety_irreducible x, budgetPointVariety_dimension x⟩
  have hcomponents : ∀ U ∈ F, U.IsComponentOf J := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hpointMinimal p hp
  have hdegree : ∀ j, 1 ≤ (eqs j).totalDegree := by
    intro j
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst j
      simpa [eqs] using (Nat.succ_le_of_lt huDegree)
    · have hj' : j.val = 1 := by omega
      have hj1 : j = 1 := Fin.ext hj'
      subst j
      simpa [eqs] using (Nat.succ_le_of_lt hvDegree)
  obtain ⟨m, hm, hbezout⟩ :=
    TrackA.fa_bezout_refined_two (by omega) eqs hdegree F hFpure hcomponents
  have hweightSum : (∑ U ∈ F, (m U : ℚ) * U.degree) =
      ∑ x ∈ T, (m (budgetPointVariety x) : ℚ) := by
    change (∑ U ∈ T.image budgetPointVariety, (m U : ℚ) * U.degree) = _
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x hx
      have hd : (budgetPointVariety x).degree = 1 := by
        change OAI.QuarticPowerFree.affineDegree (pointIdeal x) = 1
        exact TrackA.affine_point_degree_one x
      rw [hd]
      ring
    · exact fun x hx y hy heq => budgetPointVariety_injective heq
  have hdegProd : ∏ j : Fin 2, ((eqs j).totalDegree : ℚ) =
      (u.totalDegree : ℚ) * (v.totalDegree : ℚ) := by
    simp [eqs, Fin.prod_univ_two]
  have hdegreeBudget : (∑ x ∈ T, (m (budgetPointVariety x) : ℚ)) ≤
      (u.totalDegree : ℚ) * (v.totalDegree : ℚ) := by
    calc
      _ = ∑ U ∈ F, (m U : ℚ) * U.degree := hweightSum.symm
      _ ≤ ∏ j : Fin 2, ((eqs j).totalDegree : ℚ) := hbezout
      _ = _ := hdegProd
  have hlocal (x : Point 2) (hx : x ∈ T) :
      localLengthAt (Ideal.span {u, v}) x = (m (budgetPointVariety x) : ℕ∞) := by
    have hFmem : budgetPointVariety x ∈ F := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have h := hm (budgetPointVariety x) hFmem (budgetPointVariety_irreducible x)
    rw [hrange] at h
    change Module.length (Localization.AtPrime (pointIdeal x))
      (Localization.AtPrime (pointIdeal x) ⧸
        (Ideal.span {u, v}).map (algebraMap (Poly 2) (Localization.AtPrime (pointIdeal x)))) = _ at h
    unfold localLengthAt localizedIdeal
    exact h
  have hpointLower (p : ProjectivePoint 3) (hp : p ∈ S) :
      C.multiplicity p * D.multiplicity p ≤
        (m (budgetPointVariety (chartCoordinates i p)) : ℚ) := by
    let x : Point 2 := chartCoordinates i p
    have hxT : x ∈ T := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hxV : x ∈ V.points := (C.chart_mem_iff p i (hpi p hp)).mpr (hS p hp).1
    have hxW : x ∈ W.points := (D.chart_mem_iff p i (hpi p hp)).mpr (hS p hp).2
    obtain ⟨r, hr⟩ := TrackA.multiplicity_eq_nat V x hxV
    obtain ⟨s, hs⟩ := TrackA.multiplicity_eq_nat W x hxW
    have hCmult : C.multiplicity p = (r : ℚ) :=
      (ProjectiveVariety.multiplicity_chart C p i (hpi p hp)).trans hr
    have hDmult : D.multiplicity p = (s : ℚ) :=
      (ProjectiveVariety.multiplicity_chart D p i (hpi p hp)).trans hs
    have hordC : TrackA.OrderAtLeast u x r :=
      (TrackA.poly_hypersurface_order V u hu hVIdeal x r).2 (by rw [← hr])
    have hordD : TrackA.OrderAtLeast v x s :=
      (TrackA.poly_hypersurface_order W v hv hWIdeal x s).2 (by rw [← hs])
    have hlen := TrackA.fa_bezout_plane_local_orders u v x r s hordC hordD
    have hnat : r * s ≤ m (budgetPointVariety x) := by
      rw [hlocal x hxT] at hlen
      exact_mod_cast hlen
    rw [hCmult, hDmult]
    exact_mod_cast hnat
  have himageM :
      (∑ x ∈ T, (m (budgetPointVariety x) : ℚ)) =
        ∑ p ∈ S, (m (budgetPointVariety (chartCoordinates i p)) : ℚ) := by
    change (∑ x ∈ S.image (chartCoordinates i),
        (m (budgetPointVariety x) : ℚ)) = _
    rw [Finset.sum_image]
    intro p hp q hq heq
    exact chartCoordinates_injective_on hchart hp hq heq
  calc
    (∑ p ∈ S, C.multiplicity p * D.multiplicity p) ≤
        ∑ p ∈ S, (m (budgetPointVariety (chartCoordinates i p)) : ℚ) :=
      Finset.sum_le_sum (fun p hp => hpointLower p hp)
    _ = ∑ x ∈ T, (m (budgetPointVariety x) : ℚ) := himageM.symm
    _ ≤ (u.totalDegree : ℚ) * (v.totalDegree : ℚ) := hdegreeBudget
    _ ≤ C.degree * D.degree := by
      have hdu : (u.totalDegree : ℚ) ≤ C.degree := by
        calc
          _ ≤ (fC.totalDegree : ℚ) := by
            exact_mod_cast (TrackA.chartPullback_degree i fC)
          _ = C.degree := hdegreeC
      have hdv : (v.totalDegree : ℚ) ≤ D.degree := by
        calc
          _ ≤ (fD.totalDegree : ℚ) := by
            exact_mod_cast (TrackA.chartPullback_degree i fD)
          _ = D.degree := hdegreeD
      calc
        _ ≤ C.degree * (v.totalDegree : ℚ) :=
          mul_le_mul_of_nonneg_right hdu (by exact_mod_cast Nat.zero_le v.totalDegree)
        _ ≤ C.degree * D.degree :=
          mul_le_mul_of_nonneg_left hdv (projective_irreducible_degree_pos C hC).le
theorem projective_plane_multiplicity_product_budget
    (C D : ProjectiveVariety 3) (hC : C.IsIrreducible) (hD : D.IsIrreducible)
    (hdimC : C.dimension = 1) (hdimD : D.dimension = 1) (hne : C ≠ D)
    (S : Finset (ProjectivePoint 3))
    (hS : ∀ p ∈ S, p ∈ C.points ∧ p ∈ D.points) :
    ∑ p ∈ S, C.multiplicity p * D.multiplicity p ≤ 3 * C.degree * D.degree := by
  obtain ⟨fC, polarC, weightsC, hfC, _, hhomC, hCIdeal, hdegreeC, _, _, _, _⟩ :=
    TrackA.poly_polar_choice C (projective_irreducible_isPure C hC 1 hdimC)
      (ProjectiveFamily.irreducible_points_nonempty C hC)
  obtain ⟨fD, polarD, weightsD, hfD, _, hhomD, hDIdeal, hdegreeD, _, _, _, _⟩ :=
    TrackA.poly_polar_choice D (projective_irreducible_isPure D hD 1 hdimD)
      (ProjectiveFamily.irreducible_points_nonempty D hD)
  let Sᵢ : Fin 3 → Finset (ProjectivePoint 3) := fun i =>
    S.filter (fun p => chartIndex p = i)
  have hmap : ∀ p ∈ S, chartIndex p ∈ Finset.univ := fun _ _ => Finset.mem_univ _
  have hpartition : (∑ p ∈ S, C.multiplicity p * D.multiplicity p) =
      ∑ i ∈ Finset.univ, ∑ p ∈ Sᵢ i, C.multiplicity p * D.multiplicity p := by
    simpa [Sᵢ] using (Finset.sum_fiberwise_of_maps_to hmap
      (fun p => C.multiplicity p * D.multiplicity p)).symm
  have hchartBudget (i : Fin 3) :
      (∑ p ∈ Sᵢ i, C.multiplicity p * D.multiplicity p) ≤ C.degree * D.degree := by
    apply projective_chart_product_budget C D hC hD hdimC hdimD hne fC fD
      hfC hfD hhomC hhomD hCIdeal hDIdeal hdegreeC hdegreeD i (Sᵢ i)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp
      exact hS p (Finset.mem_filter.mp hp).1
  calc
    (∑ p ∈ S, C.multiplicity p * D.multiplicity p) =
        ∑ i ∈ Finset.univ, ∑ p ∈ Sᵢ i, C.multiplicity p * D.multiplicity p := hpartition
    _ ≤ ∑ i ∈ Finset.univ, C.degree * D.degree :=
      Finset.sum_le_sum (fun i hi => hchartBudget i)
    _ = 3 * C.degree * D.degree := by simp; ring
theorem projective_plane_polar_square_budget
    (C : ProjectiveVariety 3) (hC : C.IsIrreducible) (hdim : C.dimension = 1)
    (S : Finset (ProjectivePoint 3)) (hS : ∀ p ∈ S, 2 ≤ C.multiplicity p) :
    ∑ p ∈ S, C.multiplicity p ^ 2 ≤ 2 * C.degree ^ 2 := by
  obtain ⟨T, hT, _, hbudget⟩ := TrackA.poly_polar C
    (projective_irreducible_isPure C hC 1 hdim)
  have hsub : S ⊆ T := by intro p hp; exact (hT p).mpr (hS p hp)
  have hsum : ∑ p ∈ S, C.multiplicity p ^ 2 ≤ ∑ p ∈ T, C.multiplicity p ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p hp hnot; exact sq_nonneg _)
  have hdegree := (projective_irreducible_degree_pos C hC).le
  apply hsum.trans (hbudget.trans ?_)
  nlinarith
theorem projective_plane_product_budget_pullback {α : Type*}
    (Pc : Finset α) (z : α → ProjectivePoint 3) (hz : Set.InjOn z (Pc : Set α))
    (C D : ProjectiveVariety 3) (hC : C.IsIrreducible) (hD : D.IsIrreducible)
    (hdimC : C.dimension = 1) (hdimD : D.dimension = 1) (hne : C ≠ D)
    (hpoints : ∀ p ∈ Pc, z p ∈ C.points ∧ z p ∈ D.points) :
    ∑ p ∈ Pc, C.multiplicity (z p) * D.multiplicity (z p) ≤ 3 * C.degree * D.degree := by
  have hsum : (∑ q ∈ Pc.image z, C.multiplicity q * D.multiplicity q) =
      ∑ p ∈ Pc, C.multiplicity (z p) * D.multiplicity (z p) := by
    rw [Finset.sum_image]
    intro p hp q hq heq
    exact hz hp hq heq
  rw [← hsum]
  apply projective_plane_multiplicity_product_budget C D hC hD hdimC hdimD hne
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact hpoints p hp
theorem projective_plane_polar_budget_pullback {α : Type*}
    (Pc : Finset α) (z : α → ProjectivePoint 3) (hz : Set.InjOn z (Pc : Set α))
    (C : ProjectiveVariety 3) (hC : C.IsIrreducible) (hdim : C.dimension = 1)
    (hbranches : ∀ p ∈ Pc, 2 ≤ C.multiplicity (z p)) :
    ∑ p ∈ Pc, C.multiplicity (z p) ^ 2 ≤ 2 * C.degree ^ 2 := by
  have hsum : (∑ q ∈ Pc.image z, C.multiplicity q ^ 2) =
      ∑ p ∈ Pc, C.multiplicity (z p) ^ 2 := by
    rw [Finset.sum_image]
    intro p hp q hq heq
    exact hz hp hq heq
  rw [← hsum]
  apply projective_plane_polar_square_budget C hC hdim
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact hbranches p hp
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.TripleProjectionData
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
structure TripleProjectionData (Y₁ Y₂ Y₃ : AffineVariety 3) (Pc : Finset (Point 3)) where
  viewpoint : Point 3
  viewpoint_mem : viewpoint ∈ Y₁.points
  z : Point 3 → ProjectivePoint 3
  radial : ∀ p ∈ Pc, ∃ hp : p ≠ viewpoint, z p = radialProjection viewpoint p hp
  injective : Set.InjOn z (Pc : Set (Point 3))
  image₂_curve : (radialImage viewpoint Y₂).IsIrreducible ∧ (radialImage viewpoint Y₂).dimension = 1
  image₃_curve : (radialImage viewpoint Y₃).IsIrreducible ∧ (radialImage viewpoint Y₃).dimension = 1
  image₂_degree : (radialImage viewpoint Y₂).degree ≤ Y₂.degree
  image₃_degree : (radialImage viewpoint Y₃).degree ≤ Y₃.degree
  distinct : Y₂ ≠ Y₃ → radialImage viewpoint Y₂ ≠ radialImage viewpoint Y₃
  points : ∀ p ∈ Pc, z p ∈ (radialImage viewpoint Y₂).points ∧ z p ∈ (radialImage viewpoint Y₃).points
  branches₂ : ∀ p ∈ Pc,
    ((radialMapDegree p Y₂ - (if Y₁ = Y₂ then 1 else 0) : ℕ) : ℚ) ≤
      (radialImage viewpoint Y₂).multiplicity (z p)
  branches₃ : ∀ p ∈ Pc,
    ((radialMapDegree p Y₃ - (if Y₁ = Y₃ then 1 else 0) : ℕ) : ℚ) ≤
      (radialImage viewpoint Y₃).multiplicity (z p)
theorem terminal_triple_bound_of_projection_data
    (Y₁ Y₂ Y₃ : AffineVariety 3) (hY₂ : IsCurve Y₂) (hY₃ : IsCurve Y₃)
    (Pc : Finset (Point 3)) (hvalid : ∀ p ∈ Pc, CurveTripleValid p Y₁ Y₂ Y₃)
    (data : TripleProjectionData Y₁ Y₂ Y₃ Pc) :
    ∑ p ∈ Pc, (((radialImage p Y₁).degree : ℝ))⁻¹ ^ 2 ≤ 48 := by
  let C := radialImage data.viewpoint Y₂
  let D := radialImage data.viewpoint Y₃
  let e : Point 3 → ℝ := fun p => ((radialImage p Y₁).degree : ℝ)
  let μ : Point 3 → ℝ := fun p => (C.multiplicity (data.z p) : ℝ)
  let ν : Point 3 → ℝ := fun p => (D.multiplicity (data.z p) : ℝ)
  have hA : 0 < (Y₂.degree : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) (Y₂.one_le_degree hY₂.1.ne_top))
  have hB : 0 < (Y₃.degree : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) (Y₃.one_le_degree hY₃.1.ne_top))
  have he : ∀ p ∈ Pc, 0 < e p := by
    intro p hp
    have h := (hvalid p hp).2.2.2.1
    have hq : (0 : ℚ) < (radialImage p Y₁).degree := lt_of_lt_of_le (by norm_num) h
    dsimp [e]
    exact_mod_cast hq
  have hμ : ∀ p ∈ Pc, 0 ≤ μ p := by
    intro p hp
    have hq : (0 : ℚ) ≤ C.multiplicity (data.z p) :=
      (Nat.cast_nonneg _).trans (data.branches₂ p hp)
    dsimp [μ]
    exact_mod_cast hq
  have hν : ∀ p ∈ Pc, 0 ≤ ν p := by
    intro p hp
    have hq : (0 : ℚ) ≤ D.multiplicity (data.z p) :=
      (Nat.cast_nonneg _).trans (data.branches₃ p hp)
    dsimp [ν]
    exact_mod_cast hq
  have hbudget : ∑ p ∈ Pc, μ p * ν p ≤ 3 * (Y₂.degree : ℝ) * (Y₃.degree : ℝ) := by
    have hq : ∑ p ∈ Pc, C.multiplicity (data.z p) * D.multiplicity (data.z p) ≤
        3 * Y₂.degree * Y₃.degree := by
      by_cases hsame : Y₂ = Y₃
      · have hCD : C = D := congrArg (radialImage data.viewpoint) hsame
        have hbranches : ∀ p ∈ Pc, 2 ≤ C.multiplicity (data.z p) := by
          intro p hp
          have hv : CurveTripleValid p Y₁ Y₂ Y₂ := by simpa only [← hsame] using hvalid p hp
          have hr := curveTripleValid_repeated_target_residual_ge_two p Y₁ Y₂ hv
          have hrq : (2 : ℚ) ≤
              ((radialMapDegree p Y₂ - (if Y₁ = Y₂ then 1 else 0) : ℕ) : ℚ) := by exact_mod_cast hr
          exact hrq.trans (data.branches₂ p hp)
        have hpolar := projective_plane_polar_budget_pullback Pc data.z data.injective C
          data.image₂_curve.1 data.image₂_curve.2 hbranches
        have hC0 : 0 ≤ C.degree := (projective_irreducible_degree_pos C data.image₂_curve.1).le
        have hY0 : 0 ≤ Y₂.degree := le_trans (by norm_num) (Y₂.one_le_degree hY₂.1.ne_top)
        have hgap := mul_nonneg (sub_nonneg.mpr data.image₂_degree) (add_nonneg hY0 hC0)
        have hsq : C.degree ^ 2 ≤ Y₂.degree ^ 2 := by nlinarith
        calc
          ∑ p ∈ Pc, C.multiplicity (data.z p) * D.multiplicity (data.z p) =
              ∑ p ∈ Pc, C.multiplicity (data.z p) ^ 2 := by rw [← hCD]; simp only [sq]
          _ ≤ 2 * C.degree ^ 2 := hpolar
          _ ≤ 3 * Y₂.degree * Y₃.degree := by rw [← hsame]; nlinarith [sq_nonneg Y₂.degree]
      · have hprod := projective_plane_product_budget_pullback Pc data.z data.injective C D
          data.image₂_curve.1 data.image₃_curve.1 data.image₂_curve.2 data.image₃_curve.2
          (data.distinct hsame) data.points
        have hC0 : 0 ≤ C.degree := (projective_irreducible_degree_pos C data.image₂_curve.1).le
        have hD0 : 0 ≤ D.degree := (projective_irreducible_degree_pos D data.image₃_curve.1).le
        have hY0 : 0 ≤ Y₂.degree := le_trans (by norm_num) (Y₂.one_le_degree hY₂.1.ne_top)
        have hdegrees := mul_le_mul data.image₂_degree data.image₃_degree hD0 hY0
        apply hprod.trans
        nlinarith only [hdegrees]
    dsimp [μ, ν]
    exact_mod_cast hq
  have hsum := inverse_square_sum_of_multiplicity_budget Pc e μ ν
    (Y₂.degree : ℝ) (Y₃.degree : ℝ) 3 hA hB he hμ hν
    (by
      intro p hp
      apply curveTripleValid_target_multiplicity_lower p Y₁ Y₂ Y₃ Y₂ (hvalid p hp) (by simp) hY₂ (μ p)
      dsimp [μ, C]
      exact_mod_cast data.branches₂ p hp)
    (by
      intro p hp
      apply curveTripleValid_target_multiplicity_lower p Y₁ Y₂ Y₃ Y₃ (hvalid p hp) (by simp) hY₃ (ν p)
      dsimp [ν, D]
      exact_mod_cast data.branches₃ p hp) hbudget
  simpa only [e, show (16 : ℝ) * 3 = 48 by norm_num] using hsum
end
end DistinctDistances.TrackD
end

-- DistinctDistances.Bridges.HighMultiplicity
noncomputable section
namespace DistinctDistances.Bridges
open scoped BigOperators Classical
noncomputable section
 theorem nonlinear_curve_degree_ge_two {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) (hline : ¬ TrackD.IsLine Y) :
    2 ≤ Y.degree := by
  obtain ⟨a,ha⟩ := curve_degree_nat Y hY hdim
  have hone := Y.one_le_degree hY.ne_top
  have hne : a ≠ 1 := by
    intro he
    apply hline
    apply degree_one_curve_line Y hY hdim
    simpa [he] using ha
  have hapos : 1 ≤ a := by exact_mod_cast (ha ▸ hone)
  rw [ha]
  exact_mod_cast (by omega : 2 ≤ a)
 theorem highmult_mem_curve {n : ℕ} (Y : AffineVariety n) (hY : Y.IsIrreducible)
    (p : Point n) (hp : Y.degree / 2 < Y.multiplicity p) : p ∈ Y.points := by
  by_contra h
  have hz := Y.multiplicity_eq_zero_off p h
  have ha := Y.one_le_degree hY.ne_top
  linarith
 theorem highmult_ge_two {n : ℕ} (Y : AffineVariety n) (hY : Y.IsIrreducible)
    (hdim : Y.dimension = 1) (ha : 2 ≤ Y.degree)
    (p : Point n) (hp : Y.degree / 2 < Y.multiplicity p) : 2 ≤ Y.multiplicity p := by
  obtain ⟨m,hm⟩ := curve_multiplicity_nat Y hY hdim p
  have hmpos : (1 : ℚ) < m := by rw [hm] at hp; linarith
  have hm2 : 2 ≤ m := by
    have h : 1 < m := by exact_mod_cast hmpos
    omega
  rw [hm]
  exact_mod_cast hm2
 theorem curve_exists_point_off {n : ℕ} (Y : AffineVariety n)
    (hdim : Y.dimension = 1) (hn : 2 ≤ n) : ∃ x : Point n, x ∉ Y.points := by
  by_contra! h
  apply curve_ideal_ne_bot Y hdim hn
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  apply MvPolynomial.funext
  intro x
  simpa using (h x) f hf
 theorem curve_highmult_finset_bound {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) (hline : ¬ TrackD.IsLine Y)
    (S : Finset (Point n)) (hS : ∀ p ∈ S, Y.degree / 2 < Y.multiplicity p) :
    S.card ≤ 8 := by
  classical
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    by_contra hpq
    rcases TrackA.exists_linear_through_two_or_line Y hY hdim p q hpq with
      ⟨f, hfdeg, hfY, hfp, hfq⟩ | hline'
    · have hsum := TrackA.curve_two_point_cut Y hY hdim f hfY hfdeg p q hpq
        (highmult_mem_curve Y hY p (hS p hp)) (highmult_mem_curve Y hY q (hS q hq)) hfp hfq
      have h1 := hS p hp
      have h2 := hS q hq
      linarith
    · exact hline hline'
  omega
 theorem curve_highmult_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : AffineVariety n,
      TrackD.IsCurve Y → ¬ TrackD.IsLine Y →
      {p : Point n | Y.degree / 2 < Y.multiplicity p}.Finite ∧
        ({p : Point n | Y.degree / 2 < Y.multiplicity p}.ncard : ℝ) ≤ C := by
  refine ⟨8,by norm_num,?_⟩
  intro Y hY hline
  let S := {p : Point n | Y.degree / 2 < Y.multiplicity p}
  have hfin : S.Finite := by
    by_contra h
    obtain ⟨T,hTS,hcard⟩ := Set.Infinite.exists_subset_card_eq h 9
    have hc := curve_highmult_finset_bound Y hY.1 hY.2 hline T (fun p hp => hTS hp)
    omega
  refine ⟨hfin,?_⟩
  have hc := curve_highmult_finset_bound Y hY.1 hY.2 hline hfin.toFinset
    (fun p hp => hfin.mem_toFinset.mp hp)
  change (S.ncard : ℝ) ≤ 8
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact_mod_cast hc
end
end DistinctDistances.Bridges
end
