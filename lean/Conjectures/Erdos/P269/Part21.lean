import Conjectures.Erdos.P269.Part20
noncomputable section
/- Inlined local module PrimeLogSourceArithmetic. -/
section






/-! Common log tests on rational source determinants and integer source rows. -/

namespace Erdos269Proof

open Matrix Filter

theorem PrimeLogSignAgreement.rational_log_det {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P] {primes : P → ℕ} {approximation : P → ℚ}
    {B gap H : ℝ} (hagree : PrimeLogSignAgreement primes approximation B gap) (hH : 0 ≤ H)
    (rows : Matrix ι ι ℚ) (selected : ι) (coefficients : P → ι → ℚ)
    (hrows : ∀ i j, |(rows i j : ℝ)| ≤ H) (hcoefficients : ∀ p i, |(coefficients p i : ℝ)| ≤ H)
    (hrowDen : ∀ i j, ((rows i j).den : ℝ) ≤ H)
    (hcoeffDen : ∀ p i, ((coefficients p i).den : ℝ) ≤ H)
    (hheight : (Nat.factorial (Fintype.card ι) : ℝ) *
      (H ^ (Fintype.card ((ι × ι) ⊕ (P × ι)) + 1)) ^ Fintype.card ι ≤ B) :
    let original := (rationalLogRowMatrix rows selected (fun p => Real.log (primes p)) coefficients).det
    let rounded := (rationalLogRowMatrix rows selected (fun p => (approximation p : ℝ)) coefficients).det
    (original = 0 ↔ rounded = 0) ∧ (0 < original ↔ 0 < rounded) := by
  classical
  let values : (ι × ι) ⊕ (P × ι) → ℚ :=
    Sum.elim (fun ij => rows ij.1 ij.2) (fun pi => coefficients pi.1 pi.2)
  obtain ⟨D, hD, _, numerators, hnumerators, hbound⟩ :=
    rational_family_integer_multiple values hH
      (by intro j; cases j with
          | inl ij => exact hrowDen ij.1 ij.2
          | inr pi => exact hcoeffDen pi.1 pi.2)
      (by intro j; cases j with
          | inl ij => exact hrows ij.1 ij.2
          | inr pi => exact hcoefficients pi.1 pi.2)
  let intRows : Matrix ι ι ℤ := fun i j => numerators (.inl (i, j))
  let intCoefficients : P → ι → ℤ := fun p i => numerators (.inr (p, i))
  have hscale (logs : P → ℝ) :
      (rationalLogRowMatrix rows selected logs coefficients).det =
        ((D : ℝ)⁻¹) ^ Fintype.card ι * (oneLogRowMatrix intRows selected logs intCoefficients).det := by
    rw [rationalLogRowMatrix_eq_scaled_integer rows intRows selected logs coefficients
      intCoefficients D hD (fun i j => hnumerators (.inl (i, j)))
      (fun p i => hnumerators (.inr (p, i))), Matrix.det_smul]
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hfactor : 0 < ((D : ℝ)⁻¹) ^ Fintype.card ι := pow_pos (inv_pos.mpr hDpos) _
  obtain ⟨hzero, hsign, _⟩ := hagree.one_log_det intRows selected intCoefficients
    (fun i j => hbound (.inl (i, j))) (fun p i => hbound (.inr (p, i))) hheight
  dsimp only
  rw [hscale, hscale]
  simpa only [mul_eq_zero, hfactor.ne', false_or, mul_pos_iff_of_pos_left hfactor] using
    And.intro hzero hsign

theorem PrimeLogSignAgreement.parallel_log_feasibility {ι P : Type*}
    [Fintype ι] [Fintype P] {primes : P → ℕ} {approximation : P → ℚ} {B gap : ℝ}
    (hagree : PrimeLogSignAgreement primes approximation B gap)
    (A A' : Matrix ι ι ℝ) (b row x b' row' x' : ι → ℝ) (selected : ι)
    (active unused : P → ℤ) (n d : ℤ) (hd : 0 < d)
    (hsolve : A *ᵥ x = b) (hsolve' : A' *ᵥ x' = b')
    (hrow : row = ((n : ℝ) / d) • A selected) (hrow' : row' = ((n : ℝ) / d) • A' selected)
    (hactive : b selected = ∑ p, (active p : ℝ) * Real.log (primes p))
    (hactive' : b' selected = ∑ p, (active p : ℝ) * (approximation p : ℝ))
    (hheight : ∀ p, |((d * unused p - n * active p : ℤ) : ℝ)| ≤ B) :
    let original := (∑ p, (unused p : ℝ) * Real.log (primes p)) - ∑ j, row j * x j
    let rounded := (∑ p, (unused p : ℝ) * (approximation p : ℝ)) - ∑ j, row' j * x' j
    (original = 0 ↔ rounded = 0) ∧ (0 < original ↔ 0 < rounded) := by
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hraw := parallel_log_feasibility_numerator A b row x selected
    (fun p => Real.log (primes p)) active unused n d hd.ne' hsolve hrow hactive
  have hround := parallel_log_feasibility_numerator A' b' row' x' selected
    (fun p => (approximation p : ℝ)) active unused n d hd.ne' hsolve' hrow' hactive'
  dsimp only
  obtain ⟨hzero, hsign, _⟩ := hagree (fun p => d * unused p - n * active p) hheight
  simp only [primeLogForm, ← hraw, ← hround] at hzero hsign
  simpa only [mul_eq_zero, hdreal.ne', false_or, mul_pos_iff_of_pos_left hdreal] using
    And.intro hzero hsign

theorem PrimeLogSignAgreement.exact_signed_gate {P : Type*} [Fintype P]
    {primes : P → ℕ} {approximation : P → ℚ} {B gap e : ℝ}
    (hagree : PrimeLogSignAgreement primes approximation B gap) (hgap : 0 < gap)
    (z : P → ℤ) (hz : ∀ p, |(z p : ℝ)| ≤ B) (tag : GateBoundary)
    (he : |e| ≤ gap / 2 / 2) (htag : match tag with | .strict => e < 0 | .weak => 0 < e) :
    upperCondition tag (primeLogForm primes z) 0 ↔
      0 ≤ (∑ p, (z p : ℝ) * (approximation p : ℝ)) + e := by
  let original := primeLogForm primes z
  let rounded := ∑ p, (z p : ℝ) * (approximation p : ℝ)
  have htests : (original = 0 ↔ rounded = 0) ∧ (0 < original ↔ 0 < rounded) ∧
      (original ≠ 0 → gap / 2 ≤ |rounded|) := hagree z hz
  obtain ⟨hzero, hpos, hmargin⟩ := htests
  have hkeep : upperCondition tag original 0 ↔ upperCondition tag rounded 0 := by
    cases tag with
    | strict => exact hpos
    | weak =>
      change 0 ≤ original ↔ 0 ≤ rounded
      simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), hzero, hpos]
  have hsep : rounded - 0 = 0 ∨ gap / 2 ≤ |rounded - 0| := by
    rw [sub_zero]
    by_cases h : original = 0
    · exact Or.inl (hzero.mp h)
    · exact Or.inr (hmargin h)
  exact hkeep.trans (sourcePerturbation_exact_gate tag (half_pos hgap) he hsep htag)

theorem PrimeLogSeparation.log_source_row_lower_bound {ι P : Type*} [Fintype ι] [Fintype P]
    {primes : P → ℕ} {c κ A H : ℝ} (hsep : PrimeLogSeparation primes c κ)
    (coefficients : P → ι → ℤ) (z : ι → ℤ)
    (hcoeff : ∀ p i, |(coefficients p i : ℝ)| ≤ A) (hz : ∀ i, |(z i : ℝ)| ≤ H)
    (hnonzero : logSourceFunctional (fun p => Real.log (primes p)) coefficients
      (integerVectorCast ι z) ≠ 0) :
    let B : ℝ := max 1 (Fintype.card ι * A * H)
    c * B ^ (-κ) ≤ |logSourceFunctional (fun p => Real.log (primes p)) coefficients
      (integerVectorCast ι z)| := by
  let form : P → ℤ := fun p => ∑ i, coefficients p i * z i
  have heq : logSourceFunctional (fun p => Real.log (primes p)) coefficients (integerVectorCast ι z) =
      primeLogForm primes form := by
    simpa only [logSourceFunctional_apply, integerVectorCast_apply, form, primeLogForm] using
      logRow_integer_pullback (fun p => Real.log (primes p)) coefficients z
  have hform : ∃ p, form p ≠ 0 := by
    by_contra! hall
    apply hnonzero
    rw [heq]
    simp [primeLogForm, hall]
  rw [heq]
  exact hsep _ (le_max_left _ _) form
    (fun p => (integer_log_coefficients_pullback_bound coefficients (fun _ : Unit => z)
      hcoeff (fun _ => hz) p ()).trans (le_max_right _ _)) hform

theorem eventually_prime_log_source_bottom_excludes_short_basis {P : Type*} [Fintype P]
    {primes : P → ℕ} (hp : ∀ p, (primes p).Prime) (hinj : Function.Injective primes)
    (m n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ H D W η A : ℝ, ∀ (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
        (active : Fin m → Fin n) (selected : Fin n) (coefficients : P → Fin m → ℤ),
      Y ^ (-D) ≤ |(sourceActiveMatrix rows active).det| →
      (∀ i j, |sourceActiveMatrix rows active i j| ≤ Y ^ H) →
      (∀ i, width (active i) ≤ Y ^ W) → rows selected ≠ 0 →
      rows selected = logSourceFunctional (fun p => Real.log (primes p)) coefficients →
      (∀ p i, |(coefficients p i : ℝ)| ≤ A) →
      width selected * Y ^ η < c * (max 1 (m * A * Y ^ (max H (W + η) * m + D + ε))) ^ (-κ) →
      ¬ ∃ vectors : Fin m → (Fin m → ℤ), ∃ basis : Module.Basis (Fin m) ℝ (Fin m → ℝ),
        (∀ j, basis j = integerVectorCast (Fin m) (vectors j)) ∧
        ∀ i j, |rows i (basis j)| ≤ width i * Y ^ η := by
  obtain ⟨c, κ, hc, hκ, hsep⟩ := exists_primeLogSeparation hp hinj
  refine ⟨c, κ, hc, hκ, ?_⟩
  filter_upwards [eventually_uniform_short_source_height m hε] with Y hY
  intro H D W η A rows width active selected coefficients hdet hA hwidth hselected hrow hcoeff hsmall
  rintro ⟨vectors, basis, hbasis, hshort⟩
  have hheight j i : |(vectors j i : ℝ)| ≤ Y ^ (max H (W + η) * m + D + ε) := by
    apply hY H D W η (sourceActiveMatrix rows active) (fun i => width (active i))
      (vectors j) hdet hA hwidth
    intro k
    rw [sourceActiveMatrix_mulVec]
    simpa only [← hbasis j] using hshort (active k) j
  have hgap (z : Fin m → ℤ) (hz : ∀ i, |(z i : ℝ)| ≤ Y ^ (max H (W + η) * m + D + ε))
      (hne : rows selected (integerVectorCast (Fin m) z) ≠ 0) :
      c * (max 1 (m * A * Y ^ (max H (W + η) * m + D + ε))) ^ (-κ) ≤
        |rows selected (integerVectorCast (Fin m) z)| := by
    rw [hrow] at hne ⊢
    simpa only [Fintype.card_fin] using hsep.log_source_row_lower_bound coefficients z hcoeff hz hne
  exact (not_le_of_gt hsmall) (short_integer_basis_row_lower_bound vectors basis hbasis (rows selected)
    hselected hheight hgap (fun j => hshort selected j))






end Erdos269Proof

end

/- Inlined local module SourceStageClipPullback. -/
section


/-! Explicit clip inequalities survive the integral rational graph substitution. -/

namespace Erdos269Proof

noncomputable def SourceStageGate.pullback {X : Type*} {k l q : ℕ}
    (g : SourceStageGate X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) : SourceStageGate X l :=
  ⟨sourceKernelRow basis g.row,
   (fun x => g.base x - g.row (realExtensionIntegerMap sectionMap (fun i => (L x i : ℝ)))),
   g.own - g.row (realExtensionIntegerMap sectionMap (fun i => (β i : ℝ))),
   g.scale - g.row (realExtensionIntegerMap sectionMap (fun i => (θ i : ℝ))), g.boundary⟩

theorem SourceStageGate.pullback_holds {X : Type*} {k l q : ℕ}
    (g : SourceStageGate X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) (x : X) (h m : ℤ) (c : Fin l → ℤ)
    (hi : integralRationalVector (L x + h • β + m • θ)) :
    let v := rationalVectorNumerators (L x + h • β + m • θ)
    (g.pullback Q sectionMap basis L β θ).holds x c h m ↔
      g.holds x ((integerFiberCoordinates Q sectionMap hsec v basis).symm c) h m := by
  dsimp only
  rw [integerFiberCoordinates_inverse]
  simp only [pullback, SourceStageGate.holds]
  rw [rational_source_chart_row_value Q sectionMap hsec basis g.row g.base g.own g.scale L β θ
    x c h m hi]

theorem SourceStageRawChart.quotient_mem_points {X : Type*} {k l q : ℕ}
    (chart : SourceStageRawChart X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) (x : X) (h m : ℤ) (c : Fin l → ℤ) :
    let v := rationalVectorNumerators (L x + h • β + m • θ)
    c ∈ (chart.quotient Q sectionMap hsec basis L β θ).points x h m ↔
      ((integerFiberCoordinates Q sectionMap hsec v basis).symm c : Fin k → ℤ) ∈ chart.points x h m := by
  classical
  let v := rationalVectorNumerators (L x + h • β + m • θ)
  let e := integerFiberCoordinates Q sectionMap hsec v basis
  change c ∈ ((chart.points x h m).subtype (fun z => Q z = v)).map e.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z, hz, hzc⟩
    have heq : z = e.symm c := e.injective (hzc.trans (e.apply_symm_apply c).symm)
    rw [← heq]
    exact Finset.mem_subtype.mp hz
  · intro hz
    exact ⟨e.symm c, Finset.mem_subtype.mpr hz, e.apply_symm_apply c⟩

theorem SourceStageRawChart.quotient_explicit_clip_count {X : Type*} {k l q : ℕ}
    (chart : SourceStageRawChart X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) (x : X) (h m : ℤ)
    (capGates : List (SourceStageGate X k))
    (hcap : ∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ capGates, g.holds x z h m)
    (ambient : X → ℤ → ℤ → Finset (Fin l → ℤ))
    (hamb : (chart.quotient Q sectionMap hsec basis L β θ).points x h m ⊆ ambient x h m) :
    let next := chart.quotient Q sectionMap hsec basis L β θ
    next.count x h m = SourceStageRawChart.count
      ⟨next.gates ++ capGates.map (fun g => g.pullback Q sectionMap basis L β θ),
        next.masks, ambient⟩ x h m := by
  classical
  dsimp only
  let next := chart.quotient Q sectionMap hsec basis L β θ
  by_cases hi : integralRationalVector (L x + h • β + m • θ)
  · apply next.explicit_clip_count
    intro c
    have hmem := chart.quotient_mem_points Q sectionMap hsec basis L β θ x h m c
    dsimp only at hmem
    rw [hmem, hcap, List.forall_mem_map]
    have hg := fun g => SourceStageGate.pullback_holds g Q sectionMap hsec basis L β θ x h m c hi
    simp only at hg
    constructor
    · intro hold
      exact ⟨hamb (hmem.mpr ((hcap _).mpr hold)), fun g hm => (hg g).mpr (hold g hm)⟩
    · intro hold g hg'
      exact (hg g).mp (hold.2 g hg')
  · unfold SourceStageRawChart.count
    have hzero : sourceStageMaskValue next.masks x h m = 0 := by
      simp only [next, SourceStageRawChart.quotient, sourceStageMaskValue, List.forall_mem_cons,
        hi, false_and, predicateBit, if_false]
    rw [hzero]
    simp

end Erdos269Proof


end

/- Inlined local module PrimeLogSourcePullback. -/
section





/-! Coefficients of true source values survive an integral graph restriction. -/
namespace Erdos269Proof

open scoped BigOperators

private theorem stageMainLogRow_zsmul {P : Type*} [Fintype P] (logs : P → ℝ)
    (m : ℤ) (a : P → ℤ) : mainLogRow logs (m • a) = (m : ℝ) * mainLogRow logs a := by
  rw [map_zsmul, zsmul_eq_mul]

structure SourceStageLogData (X P : Type*) (k : ℕ) where
  row : P → Fin k → ℤ
  base : X → P → ℤ
  own : P → ℤ
  scale : P → ℤ
  boundary : GateBoundary

noncomputable def SourceStageLogData.gate {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageLogData X P k) (logs : P → ℝ) : SourceStageGate X k :=
  ⟨logSourceFunctional logs data.row, fun x => mainLogRow logs (data.base x),
    mainLogRow logs data.own, mainLogRow logs data.scale, data.boundary⟩

def SourceStageLogData.coefficients {X P : Type*} {k : ℕ}
    (data : SourceStageLogData X P k) (x : X) (z : Fin k → ℤ) (h m : ℤ) : P → ℤ :=
  (fun p => ∑ j, data.row p j * z j) - data.base x - h • data.own - m • data.scale

theorem SourceStageLogData.raw_value {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageLogData X P k) (logs : P → ℝ) (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    let g := data.gate logs
    sourceRowValue g.row g.base g.own g.scale x z h m =
      mainLogRow logs (data.coefficients x z h m) := by
  simp only [SourceStageLogData.gate, SourceStageLogData.coefficients, sourceRowValue, map_sub,
    stageMainLogRow_zsmul, logSourceFunctional_apply]
  rw [logRow_integer_pullback]
  change _ - _ - _ - _ = (∑ p, ((∑ j, data.row p j * z j : ℤ) : ℝ) * logs p) - _ - _ - _
  ring

def SourceStageLogData.translate {X P : Type*} {k : ℕ} (data : SourceStageLogData X P k)
    (e A : ℤ) : SourceStageLogData X P k :=
  {data with scale := e • data.own + A • data.scale}

theorem SourceStageLogData.gate_translate {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageLogData X P k) (logs : P → ℝ) (e A : ℤ) :
    (data.translate e A).gate logs = (data.gate logs).translateLabels e A := by
  unfold SourceStageLogData.translate SourceStageLogData.gate SourceStageGate.translateLabels
  simp only [map_add, stageMainLogRow_zsmul]
  congr 1
  ring

theorem SourceStageLogData.coefficients_translate {X P : Type*} {k : ℕ}
    (data : SourceStageLogData X P k) (e A : ℤ) (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (data.translate e A).coefficients x z h m = data.coefficients x z (h + m * e) (A * m) := by
  funext p
  simp only [SourceStageLogData.coefficients, SourceStageLogData.translate, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem SourceStageGate.pullback_raw_value {X : Type*} {k l q : ℕ}
    (g : SourceStageGate X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) (x : X) (h m : ℤ) (c : Fin l → ℤ)
    (hi : integralRationalVector (L x + h • β + m • θ)) :
    let v := rationalVectorNumerators (L x + h • β + m • θ)
    let z := ((integerFiberCoordinates Q sectionMap hsec v basis).symm c : Fin k → ℤ)
    let g' := g.pullback Q sectionMap basis L β θ
    sourceRowValue g'.row g'.base g'.own g'.scale x c h m =
      sourceRowValue g.row g.base g.own g.scale x z h m := by
  dsimp only
  rw [integerFiberCoordinates_inverse]
  exact (rational_source_chart_row_value Q sectionMap hsec basis g.row g.base g.own g.scale
    L β θ x c h m hi).symm

theorem sourceStage_pullback_preserves_bounded_log_forms {X P : Type*} [Fintype P] {k l q : ℕ}
    (chart : SourceStageRawChart X k) (g : SourceStageGate X k) (primes : P → ℕ) {B : ℝ}
    (coefficients : X → (Fin k → ℤ) → ℤ → ℤ → P → ℤ)
    (hlog : ∀ x h m, ∀ z ∈ chart.points x h m,
      sourceRowValue g.row g.base g.own g.scale x z h m = primeLogForm primes (coefficients x z h m))
    (hheight : ∀ x h m, ∀ z ∈ chart.points x h m, ∀ p, |(coefficients x z h m p : ℝ)| ≤ B)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) :
    ∃ coefficients' : X → (Fin l → ℤ) → ℤ → ℤ → P → ℤ, ∀ x h m,
      integralRationalVector (L x + h • β + m • θ) →
      ∀ c ∈ (chart.quotient Q sectionMap hsec basis L β θ).points x h m,
        let g' := g.pullback Q sectionMap basis L β θ
        (sourceRowValue g'.row g'.base g'.own g'.scale x c h m =
          primeLogForm primes (coefficients' x c h m)) ∧
        ∀ p, |(coefficients' x c h m p : ℝ)| ≤ B := by
  let z (x : X) (h m : ℤ) (c : Fin l → ℤ) : Fin k → ℤ :=
    ((integerFiberCoordinates Q sectionMap hsec
      (rationalVectorNumerators (L x + h • β + m • θ)) basis).symm c : Fin k → ℤ)
  refine ⟨fun x c h m => coefficients x (z x h m c) h m, fun x h m hi c hc => ?_⟩
  have hz : z x h m c ∈ chart.points x h m :=
    (chart.quotient_mem_points Q sectionMap hsec basis L β θ x h m c).mp hc
  exact ⟨(g.pullback_raw_value Q sectionMap hsec basis L β θ x h m c hi).trans
    (hlog x h m _ hz), hheight x h m _ hz⟩




end Erdos269Proof

end

/- Inlined local module PrimeLogSourceRationalPullback. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Rational log coefficients in the ambient chart, including pre-mask vertex tests. -/
namespace Erdos269Proof

open scoped BigOperators

noncomputable def sourceStageLogCombination {P : Type*} [Fintype P] (logs : P → ℝ) :
    (P → ℚ) →ₗ[ℚ] ℝ :=
  ∑ p, (LinearMap.proj p).smulRight (logs p)

theorem sourceStageLogCombination_apply {P : Type*} [Fintype P] (logs : P → ℝ) (a : P → ℚ) :
    sourceStageLogCombination logs a = ∑ p, (a p : ℝ) * logs p := by
  simp [sourceStageLogCombination, Rat.smul_def]

private theorem sourceStageLogCombination_clear {P : Type*} [Fintype P]
    (logs : P → ℝ) (a : P → ℚ) (z : P → ℤ) (D : ℝ)
    (hz : ∀ p, (z p : ℝ) = D * (a p : ℝ)) :
    (∑ p, (z p : ℝ) * logs p) = D * sourceStageLogCombination logs a := by
  rw [sourceStageLogCombination_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [hz, mul_assoc]

theorem PrimeLogSeparation.rational_log_form_lower_bound {P : Type*} [Fintype P]
    {primes : P → ℕ} {c κ H : ℝ} (hsep : PrimeLogSeparation primes c κ)
    (hH : 1 ≤ H) (a : P → ℚ) (hden : ∀ p, ((a p).den : ℝ) ≤ H)
    (ha : ∀ p, |(a p : ℝ)| ≤ H)
    (hne : sourceStageLogCombination (fun p => Real.log (primes p)) a ≠ 0) :
    let B := H ^ (Fintype.card P + 1)
    c * B ^ (-κ) / H ^ Fintype.card P ≤
      |sourceStageLogCombination (fun p => Real.log (primes p)) a| := by
  obtain ⟨D, hD, hDupper, z, hz, hzheight⟩ :=
    rational_family_integer_multiple a (zero_le_one.trans hH) hden ha
  let y := sourceStageLogCombination (fun p => Real.log (primes p)) a
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have hscale : primeLogForm primes z = (D : ℝ) * y :=
    sourceStageLogCombination_clear _ a z D hz
  have hz0 : ∃ p, z p ≠ 0 := by
    by_contra! h
    have hzero : primeLogForm primes z = 0 := by simp [primeLogForm, h]
    rw [hscale] at hzero
    exact (mul_ne_zero hDreal.ne' hne) hzero
  have hlower := hsep _ (one_le_pow₀ hH) z hzheight hz0
  rw [hscale, abs_mul, abs_of_pos hDreal] at hlower
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hH) _)).mpr
  exact hlower.trans (by
    rw [mul_comm |y|]
    exact mul_le_mul_of_nonneg_right hDupper (abs_nonneg y))

theorem PrimeLogSignAgreement.rational_log_form {P : Type*} [Fintype P]
    {primes : P → ℕ} {approximation : P → ℚ} {B gap H : ℝ}
    (hagree : PrimeLogSignAgreement primes approximation B gap) (hH : 0 ≤ H) (a : P → ℚ)
    (hden : ∀ p, ((a p).den : ℝ) ≤ H) (ha : ∀ p, |(a p : ℝ)| ≤ H)
    (hheight : H ^ (Fintype.card P + 1) ≤ B) :
    let original := sourceStageLogCombination (fun p => Real.log (primes p)) a
    let rounded := sourceStageLogCombination (fun p => (approximation p : ℝ)) a
    (original = 0 ↔ rounded = 0) ∧ (0 < original ↔ 0 < rounded) := by
  obtain ⟨D, hD, _, z, hz, hzheight⟩ := rational_family_integer_multiple a hH hden ha
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have hscale (logs : P → ℝ) := sourceStageLogCombination_clear logs a z D hz
  obtain ⟨hzero, hpos, _⟩ := hagree z (fun p => (hzheight p).trans hheight)
  simp only [primeLogForm, hscale, mul_eq_zero, hDreal.ne', false_or,
    mul_pos_iff_of_pos_left hDreal] at hzero hpos
  exact ⟨hzero, hpos⟩

theorem PrimeLogSeparation.rational_log_det_lower_bound {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P] {primes : P → ℕ} {c κ H : ℝ}
    (hsep : PrimeLogSeparation primes c κ) (hc : 0 < c) (hH : 1 ≤ H)
    (rows : Matrix ι ι ℚ) (selected : ι) (coefficients : P → ι → ℚ)
    (hrows : ∀ i j, |(rows i j : ℝ)| ≤ H) (hcoeff : ∀ p i, |(coefficients p i : ℝ)| ≤ H)
    (hrowDen : ∀ i j, ((rows i j).den : ℝ) ≤ H)
    (hcoeffDen : ∀ p i, ((coefficients p i).den : ℝ) ≤ H)
    (hne : (rationalLogRowMatrix rows selected (fun p => Real.log (primes p)) coefficients).det ≠ 0) :
    let k := Fintype.card ι
    let d := Fintype.card ((ι × ι) ⊕ (P × ι))
    let B := max 1 ((Nat.factorial k : ℝ) * (H ^ (d + 1)) ^ k)
    c * B ^ (-κ) / (H ^ d) ^ k ≤
      |(rationalLogRowMatrix rows selected (fun p => Real.log (primes p)) coefficients).det| := by
  classical
  let k := Fintype.card ι
  let d := Fintype.card ((ι × ι) ⊕ (P × ι))
  let B := max 1 ((Nat.factorial k : ℝ) * (H ^ (d + 1)) ^ k)
  let logs := fun p => Real.log (primes p)
  let entries : (ι × ι) ⊕ (P × ι) → ℚ :=
    Sum.elim (fun ij => rows ij.1 ij.2) (fun pi => coefficients pi.1 pi.2)
  obtain ⟨D, hD, hDupper, numerators, hnum, hnumHeight⟩ :=
    rational_family_integer_multiple entries (zero_le_one.trans hH)
      (by intro i; cases i with
          | inl ij => exact hrowDen ij.1 ij.2
          | inr pi => exact hcoeffDen pi.1 pi.2)
      (by intro i; cases i with
          | inl ij => exact hrows ij.1 ij.2
          | inr pi => exact hcoeff pi.1 pi.2)
  let intRows : Matrix ι ι ℤ := fun i j => numerators (.inl (i, j))
  let intCoeff : P → ι → ℤ := fun p i => numerators (.inr (p, i))
  have hscale := rationalLogRowMatrix_eq_scaled_integer rows intRows selected logs coefficients
    intCoeff D hD (fun i j => hnum (.inl (i, j))) (fun p i => hnum (.inr (p, i)))
  have hnonzero : (oneLogRowMatrix intRows selected logs intCoeff).det ≠ 0 := by
    intro he
    apply hne
    change (rationalLogRowMatrix rows selected logs coefficients).det = 0
    rw [hscale, Matrix.det_smul, he, mul_zero]
  have hgap := oneLogRowMatrix_lower_bound_from_forms intRows selected logs intCoeff
    (fun i j => hnumHeight (.inl (i, j))) (fun p i => hnumHeight (.inr (p, i)))
    (lower := c * B ^ (-κ))
    (fun a ha hheight => hsep B (le_max_left _ _) a
      (fun p => (hheight p).trans (le_max_right _ _)) ha) hnonzero
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have hscaled := scaled_oneLogRowMatrix_lower_bound intRows selected logs intCoeff hDreal hgap
  dsimp only
  rw [hscale]
  apply le_trans _ hscaled
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hDreal _)
    (pow_le_pow_left₀ hDreal.le hDupper _)

structure SourceStageRationalLogData (X P : Type*) (k : ℕ) where
  row : P → Fin k → ℤ
  base : X → P → ℚ
  own : P → ℚ
  scale : P → ℚ
  boundary : GateBoundary

noncomputable def SourceStageRationalLogData.gate {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageRationalLogData X P k) (logs : P → ℝ) : SourceStageGate X k :=
  ⟨logSourceFunctional logs data.row, fun x => sourceStageLogCombination logs (data.base x),
    sourceStageLogCombination logs data.own, sourceStageLogCombination logs data.scale,
    data.boundary⟩

def SourceStageRationalLogData.coefficients {X P : Type*} {k : ℕ}
    (data : SourceStageRationalLogData X P k) (x : X) (z : Fin k → ℤ) (h m : ℤ) : P → ℚ :=
  (fun p => ((∑ j, data.row p j * z j : ℤ) : ℚ)) - data.base x -
    (h : ℚ) • data.own - (m : ℚ) • data.scale

theorem SourceStageRationalLogData.raw_value {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageRationalLogData X P k) (logs : P → ℝ) (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    let g := data.gate logs
    sourceRowValue g.row g.base g.own g.scale x z h m =
      sourceStageLogCombination logs (data.coefficients x z h m) := by
  simp only [SourceStageRationalLogData.gate, SourceStageRationalLogData.coefficients, sourceRowValue,
    logSourceFunctional_apply, map_sub, map_smul, Rat.smul_def, Rat.cast_intCast]
  rw [logRow_integer_pullback]
  simp only [sourceStageLogCombination_apply, Rat.cast_intCast]
  ring

def SourceStageRationalLogData.translate {X P : Type*} {k : ℕ}
    (data : SourceStageRationalLogData X P k) (e A : ℤ) : SourceStageRationalLogData X P k :=
  {data with scale := (e : ℚ) • data.own + (A : ℚ) • data.scale}

theorem SourceStageRationalLogData.gate_translate {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageRationalLogData X P k) (logs : P → ℝ) (e A : ℤ) :
    (data.translate e A).gate logs = (data.gate logs).translateLabels e A := by
  unfold SourceStageRationalLogData.translate SourceStageRationalLogData.gate SourceStageGate.translateLabels
  simp only [map_add, map_smul, Rat.smul_def, Rat.cast_intCast]
  congr 1
  ring

noncomputable def sourceStageLogSection {P : Type*} {k q : ℕ}
    (row : P → Fin k → ℤ) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (a : Fin q → ℚ) : P → ℚ :=
  ∑ j, a j • (fun p => ((∑ i, row p i * (sectionMap (Pi.basisFun ℤ (Fin q) j)) i : ℤ) : ℚ))

theorem sourceStageLogSection_eval {P : Type*} [Fintype P] {k q : ℕ}
    (logs : P → ℝ) (row : P → Fin k → ℤ)
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (a : Fin q → ℚ) :
    logSourceFunctional logs row (realExtensionIntegerMap sectionMap (fun j => (a j : ℝ))) =
      sourceStageLogCombination logs (sourceStageLogSection row sectionMap a) := by
  have hvec : realExtensionIntegerMap sectionMap (fun j => (a j : ℝ)) =
      ∑ j, (a j : ℝ) • integerVectorCast (Fin k) (sectionMap (Pi.basisFun ℤ (Fin q) j)) := by
    simp only [realExtensionIntegerMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
  rw [hvec, map_sum, sourceStageLogSection, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, smul_eq_mul, Rat.smul_def, logSourceFunctional_apply, integerVectorCast_apply,
    logRow_integer_pullback, sourceStageLogCombination_apply, Rat.cast_intCast]

theorem sourceStageLogSection_bounded_numerators {P : Type*} {k q : ℕ}
    (row : P → Fin k → ℤ) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (a : Fin q → ℚ) {A H S : ℝ} (hH : 0 ≤ H)
    (ha : ∀ j, |(a j : ℝ)| ≤ H) (hden : ∀ j, ((a j).den : ℝ) ≤ H)
    (hjac : ∀ p j, |((∑ i, row p i * sectionMap (Pi.basisFun ℤ (Fin q) j) i : ℤ) : ℝ)| ≤ A)
    (hrows : H ^ (q + 1) * A ≤ S) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ H ^ q ∧ ∃ z : P → ℤ,
      (∀ p, (z p : ℝ) = (D : ℝ) * (sourceStageLogSection row sectionMap a p : ℝ)) ∧
      ∀ p, |(z p : ℝ)| ≤ q * S := by
  obtain ⟨D, hD, hDbound, n, hn, hnBound⟩ := rational_family_integer_multiple a hH hden ha
  let jac (p : P) (j : Fin q) := ∑ i, row p i * sectionMap (Pi.basisFun ℤ (Fin q) j) i
  let z (p : P) := ∑ j, n j * jac p j
  refine ⟨D, hD, by simpa only [Fintype.card_fin] using hDbound, z, ?_, ?_⟩
  · intro p
    simp only [z, sourceStageLogSection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum, hn, jac, mul_assoc]
  · intro p
    simp only [z, Int.cast_sum, Int.cast_mul]
    calc
      _ ≤ ∑ j, |(n j : ℝ) * (jac p j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin q, S := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have hn' : |(n j : ℝ)| ≤ H ^ (q + 1) := by simpa only [Fintype.card_fin] using hnBound j
        exact (mul_le_mul hn' (hjac p j) (abs_nonneg _) (pow_nonneg hH _)).trans hrows
      _ = _ := by simp

noncomputable def SourceStageRationalLogData.pullback {X P : Type*} {k l q : ℕ}
    (data : SourceStageRationalLogData X P k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) : SourceStageRationalLogData X P l :=
  ⟨fun p j => ∑ i, data.row p i * (basis j : Fin k → ℤ) i,
   fun x => data.base x - sourceStageLogSection data.row sectionMap (L x),
   data.own - sourceStageLogSection data.row sectionMap β,
   data.scale - sourceStageLogSection data.row sectionMap θ, data.boundary⟩

theorem SourceStageRationalLogData.gate_pullback {X P : Type*} [Fintype P] {k l q : ℕ}
    (data : SourceStageRationalLogData X P k) (logs : P → ℝ)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) :
    (data.pullback Q sectionMap basis L β θ).gate logs =
      (data.gate logs).pullback Q sectionMap basis L β θ := by
  unfold SourceStageRationalLogData.pullback SourceStageRationalLogData.gate SourceStageGate.pullback
  simp only [map_sub, sourceKernelRow_log_functional, sourceStageLogSection_eval]

noncomputable def sourceRootStageLogData {X Z P : Type*} [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {k : ℕ} {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L) (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (coefficients : (Z × ℤ) → P → ℤ) (D : ℤ) (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    (boundary : GateBoundary) : SourceStageRationalLogData X P k :=
  let sectionCoeff (v : (X × ℤ) × ℤ) (j : P) :=
    (coefficients (sectionMap ⟨D • v, hD v⟩ : Z × ℤ) j : ℚ) / (D : ℚ)
  ⟨fun j i => coefficients ((basis i : L) : Z × ℤ) j,
    fun x => -sectionCoeff ((x, 0), 0), -sectionCoeff ((0, 1), 0),
    -sectionCoeff ((0, 0), 1), boundary⟩

theorem sourceRootStageLogData_gate {X Z P : Type*} [Fintype P] [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {k : ℕ} {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L) (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : (Z × ℤ) →ₗ[ℤ] ℝ) (logs : P → ℝ) (coefficients : (Z × ℤ) → P → ℤ)
    (hraw : ∀ z, raw z = mainLogRow logs (coefficients z))
    (D : ℤ) (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range) (boundary : GateBoundary) :
    (sourceRootStageLogData sectionMap basis coefficients D hD boundary).gate logs =
      sourceRootStageGate sectionMap basis raw D hD boundary := by
  let sectionCoeff (v : (X × ℤ) × ℤ) (j : P) :=
    (coefficients (sectionMap ⟨D • v, hD v⟩ : Z × ℤ) j : ℚ) / (D : ℚ)
  have hfit (v : (X × ℤ) × ℤ) : sourceRootSectionRow sectionMap raw D hD v =
      sourceStageLogCombination logs (sectionCoeff v) := by
    change (D : ℝ)⁻¹ * raw (sectionMap ⟨D • v, hD v⟩ : Z × ℤ) = _
    rw [hraw, sourceStageLogCombination_apply]
    change (D : ℝ)⁻¹ * (∑ j, (coefficients (sectionMap ⟨D • v, hD v⟩ : Z × ℤ) j : ℝ) * logs j) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sectionCoeff, Rat.cast_div, Rat.cast_intCast]
    ring
  have hrows : logSourceFunctional logs
      (fun j i => coefficients ((basis i : L) : Z × ℤ) j) =
      ∑ i, raw ((basis i : L) : Z × ℤ) • LinearMap.proj i := by
    apply LinearMap.ext
    intro c
    simp only [logSourceFunctional_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, hraw, logRow]
    rfl
  unfold sourceRootStageLogData SourceStageRationalLogData.gate sourceRootStageGate
  simp only [hrows, map_neg, hfit, sectionCoeff]







end Erdos269Proof

end

/- Inlined local module MainFilterGlobalArithmetic. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Integer and prime-log tests for every actual root crossing of the global main word. -/
namespace Erdos269Proof

open scoped BigOperators Classical

private theorem forcingPacketTerms_offset_abs_le (shifts : List ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hshifts : ∀ f ∈ shifts, |(f : ℝ)| ≤ H) (term : ℤ × ℤ)
    (ht : term ∈ forcingPacketTerms shifts) : |(term.2 : ℝ)| ≤ shifts.length * H := by
  induction shifts generalizing term with
  | nil =>
    have he : term = (1, 0) := by simpa only [forcingPacketTerms, List.mem_singleton] using ht
    subst term
    simp
  | cons f tail ih =>
    have hf := hshifts f (List.mem_cons_self ..)
    have htail : ∀ g ∈ tail, |(g : ℝ)| ≤ H := fun g hg => hshifts g (List.mem_cons_of_mem f hg)
    simp only [forcingPacketTerms, List.mem_append] at ht
    rcases ht with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      have ht' := ih htail t ht
      simp only [Int.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h := (abs_add_le (f : ℝ) (t.2 : ℝ)).trans (add_le_add hf ht')
      linarith only [h]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      have ht' := ih htail t ht
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [ht', hH]

theorem forcingRosterActualTerms_offset_abs_le {Clock State : Type*}
    (own : Clock → ℤ) (E : List Clock) (A : List (MainRosterTerm Clock State))
    {H : ℝ} (hH : 0 ≤ H) (hclock : ∀ e ∈ E, |(own e : ℝ)| ≤ H)
    (hA : ∀ a ∈ A, a.outerWord.length ≤ E.length ∧ ∀ e ∈ a.outerWord, e ∈ E)
    (t : ℤ × State × ℤ) (ht : t ∈ forcingRosterActualTerms own A) :
    |(t.2.2 : ℝ)| ≤ E.length * H := by
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  have hlen : (a.outerWord.length : ℝ) ≤ E.length := by exact_mod_cast (hA a ha).1
  have hh : ∀ f ∈ a.outerWord.map own, |(f : ℝ)| ≤ H := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact hclock e ((hA a ha).2 e he)
  exact ((forcingPacketTerms_offset_abs_le (a.outerWord.map own) hH hh s hs).trans
    (by rw [List.length_map]; exact mul_le_mul_of_nonneg_right hlen hH))

noncomputable def mainRootCrossingAxisValue {J : Type*}
    (box : J → MainFilterAxis) (z : J → ℤ) (m : ℤ) : SourceRootCrossingRow J → ℤ
  | .axisLower j => m * (box j).lower - z j
  | .axisUpper j => ((box j).upper.map fun u => z j - m * u).getD 0
  | .logLower | .logUpper => 0

noncomputable def mainRootCrossingLogValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (logs : ι → ℝ) (i : ι) (d z : {j : ι // j ≠ i} → ℤ) (e f n m : ℤ) :
    SourceRootCrossingRow {j : ι // j ≠ i} → (ι → ℤ) :=
  let ends := mainCrossingLogCoefficients Subtype.val i (Pi.single i f) d e m n z
  let ordered := mainLogRow (logs ∘ Subtype.val) d ≤ logs i * (e : ℝ)
  fun label => match label with
    | .axisLower _ | .axisUpper _ => 0
    | .logLower => if ordered then -ends.1 else -ends.2
    | .logUpper => if ordered then ends.2 else ends.1

theorem mainRootCrossingRaw_value {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    (logs : ι → ℝ) (i : ι) (box : {j : ι // j ≠ i} → MainFilterAxis)
    (d z : {j : ι // j ≠ i} → ℤ) (e f n m : ℤ) (x : X)
    (label : SourceRootCrossingRow {j : ι // j ≠ i}) :
    sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X label
      (((z,n),x),m) =
      (mainRootCrossingAxisValue box z m label : ℝ) +
        mainLogRow logs (mainRootCrossingLogValue logs i d z e f n m label) := by
  have hlog := sourceRootCrossingRaw_log_forms logs Subtype.val i (Pi.single i f) box d e m n z x
  dsimp only at hlog
  rw [mainLogRow_single, mul_comm (f : ℝ)] at hlog
  cases label with
  | axisLower j =>
    simp [sourceRootCrossingRaw, mainRootCrossingAxisValue, mainRootCrossingLogValue, zsmul_eq_mul]
  | axisUpper j =>
    cases hj : (box j).upper <;>
      simp [sourceRootCrossingRaw, mainRootCrossingAxisValue, mainRootCrossingLogValue, hj, zsmul_eq_mul]
  | logLower => simpa only [mainRootCrossingAxisValue, mainRootCrossingLogValue, Int.cast_zero, zero_add] using hlog.1
  | logUpper => simpa only [mainRootCrossingAxisValue, mainRootCrossingLogValue, Int.cast_zero, zero_add] using hlog.2

def mainGlobalCrossingHeight (r : ℕ) (H : ℝ) : ℝ := ((r : ℝ) + 1) * (H + 1)^2

theorem mainRootCrossingLogValue_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (logs : ι → ℝ) (i : ι) (d z : {j : ι // j ≠ i} → ℤ) (e f n m : ℤ)
    {H : ℝ} (hH : 0 ≤ H) (hd : ∀ j, |(d j : ℝ)| ≤ H) (hz : ∀ j, |(z j : ℝ)| ≤ H)
    (he : |(e : ℝ)| ≤ H) (hf : |(f : ℝ)| ≤ H) (hn : |(n : ℝ)| ≤ H) (hm : |(m : ℝ)| ≤ H)
    (label : SourceRootCrossingRow {j : ι // j ≠ i}) (a : ι) :
    |(mainRootCrossingLogValue logs i d z e f n m label a : ℝ)| ≤
      mainGlobalCrossingHeight (Fintype.card ι) H := by
  let J := {j : ι // j ≠ i}
  let T : ℝ := Fintype.card J * H
  have hcard : Fintype.card J ≤ Fintype.card ι := Fintype.card_le_of_injective
    (Subtype.val : J → ι) Subtype.val_injective
  have hT : T ≤ Fintype.card ι * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hH
  have hr : (1 : ℝ) ≤ Fintype.card ι := by
    let : Nonempty ι := ⟨i⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hmax : max T H ≤ (Fintype.card ι : ℝ) * H :=
    max_le hT (le_mul_of_one_le_left hH hr)
  have hb : T + H + H * (H + max T H) ≤ mainGlobalCrossingHeight (Fintype.card ι) H := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add le_rfl hmax : H + max T H ≤ H + ↑(Fintype.card ι) * H) hH
    unfold mainGlobalCrossingHeight
    nlinarith only [hmul, hT, hH, hr, mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hH]
  have hoff (j : ι) : |(((Pi.single i f : ι → ℤ) j) : ℝ)| ≤ H := by
    by_cases hj : j = i
    · simpa [hj] using hf
    · simpa [hj] using hH
  obtain ⟨hl,hr⟩ := mainCrossingLogCoefficients_height
    (Subtype.val : J → ι) i (Pi.single i f) d e m n z hH hoff hd he hm hn hz a
  have hl' := hl.trans hb
  have hr' := hr.trans hb
  cases label with
  | axisLower j => simp only [mainRootCrossingLogValue, Pi.zero_apply, Int.cast_zero, abs_zero]; unfold mainGlobalCrossingHeight; positivity
  | axisUpper j => simp only [mainRootCrossingLogValue, Pi.zero_apply, Int.cast_zero, abs_zero]; unfold mainGlobalCrossingHeight; positivity
  | logLower =>
    simp only [mainRootCrossingLogValue]
    split
    · simpa only [Pi.neg_apply, Int.cast_neg, abs_neg] using hl'
    · simpa only [Pi.neg_apply, Int.cast_neg, abs_neg] using hr'
  | logUpper =>
    simp only [mainRootCrossingLogValue]
    split
    · exact hr'
    · exact hl'

theorem mainRowChart_endpoints_common_bound {ι : Type*} [Fintype ι] {cap : ℕ → ℤ}
    {bands : ℕ} {stepCap : ℤ} (s : MainRowChart ι cap bands stepCap)
    {H : ℝ} (hH : 0 ≤ H) (hStep : (stepCap : ℝ) ≤ H) (j : ι) :
    let B : ℝ := (Fintype.card ι * (bands + 1) : ℕ) * H
    |((s.box j).lower : ℝ)| ≤ B ∧ ∀ r ∈ (s.box j).upper, |(r : ℝ)| ≤ B := by
  have hdepth : s.depth ≤ Fintype.card ι * (bands + 1) := by have := s.room; omega
  have hcast : (s.depth : ℝ) ≤ (Fintype.card ι * (bands + 1) : ℕ) := by exact_mod_cast hdepth
  have hB : (s.depth : ℝ) * stepCap ≤ (Fintype.card ι * (bands + 1) : ℕ) * H :=
    (mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg s.depth)).trans (mul_le_mul_of_nonneg_right hcast hH)
  have bound (u : ℤ) (hu : |u| ≤ (s.depth : ℤ) * stepCap) : |(u : ℝ)| ≤
      (Fintype.card ι * (bands + 1) : ℕ) * H := by
    have ht : |(u : ℝ)| ≤ (((s.depth : ℤ) * stepCap : ℤ) : ℝ) := by exact_mod_cast hu
    simpa only [Int.cast_mul, Int.cast_natCast] using ht.trans (by simpa using hB)
  exact ⟨bound _ (s.endpoints j).1, fun u hu => bound _ ((s.endpoints j).2 u hu)⟩

theorem mainGlobalCrossingHeight_power (r T : ℕ) {Y H γ : ℝ}
    (hY : 1 ≤ Y) (hYlarge : ((r : ℝ) + 1) * ((T : ℝ) + 3)^2 ≤ Y)
    (hH : 1 ≤ H) (hHpow : H ≤ Y ^ γ) :
    mainGlobalCrossingHeight r (((T : ℝ) + 2) * H) ≤ Y ^ (2 * γ + 1) := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT : (((T : ℝ) + 2) * H + 1) ≤ ((T : ℝ) + 3) * H := by linarith only [hH]
  change ((r : ℝ) + 1) * ((((T : ℝ) + 2) * H) + 1)^2 ≤ _
  calc
    _ ≤ ((r : ℝ) + 1) * (((T : ℝ) + 3) * H)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT _) (by positivity)
    _ = (((r : ℝ) + 1) * ((T : ℝ) + 3)^2) * H^2 := by ring
    _ ≤ Y * (Y ^ γ)^2 := mul_le_mul hYlarge (pow_le_pow_left₀ (zero_le_one.trans hH) hHpow _)
      (by positivity) hY0.le
    _ = Y ^ (1 : ℝ) * Y ^ (γ * (2 : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_mul hY0.le]
      norm_num
    _ = _ := by rw [← Real.rpow_add hY0]; congr 1; ring

theorem mainRootCrossingRaw_abs_le {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    (logs : ι → ℝ) (i : ι) (box : {j : ι // j ≠ i} → MainFilterAxis)
    (d z : {j : ι // j ≠ i} → ℤ) (e f n m : ℤ) (x : X)
    {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U) (hlogs : ∀ j, |logs j| ≤ U)
    (hbox : ∀ j, |((box j).lower : ℝ)| ≤ H ∧ ∀ r ∈ (box j).upper, |(r : ℝ)| ≤ H)
    (hd : ∀ j, |(d j : ℝ)| ≤ H) (hz : ∀ j, |(z j : ℝ)| ≤ H)
    (he : |(e : ℝ)| ≤ H) (hf : |(f : ℝ)| ≤ H) (hn : |(n : ℝ)| ≤ H) (hm : |(m : ℝ)| ≤ H)
    (label : SourceRootCrossingRow {j : ι // j ≠ i}) :
    |sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X label
      (((z,n),x),m)| ≤ H ^ 2 + H +
        Fintype.card ι * mainGlobalCrossingHeight (Fintype.card ι) H * U := by
  have haxis (j : {j : ι // j ≠ i}) (b : ℤ) (hb : |(b : ℝ)| ≤ H) :
      |(m : ℝ) * b - z j| ≤ H^2 + H := by
    refine (abs_sub _ _).trans (add_le_add ?_ (hz j))
    rw [abs_mul, pow_two]
    exact mul_le_mul hm hb (abs_nonneg _) hH
  have ha : |(mainRootCrossingAxisValue box z m label : ℝ)| ≤ H^2 + H := by
    cases label with
    | axisLower j =>
      simpa only [mainRootCrossingAxisValue, Int.cast_sub, Int.cast_mul] using haxis j _ (hbox j).1
    | axisUpper j =>
      cases hj : (box j).upper with
      | none => simp only [mainRootCrossingAxisValue, hj, Option.map_none, Option.getD_none,
          Int.cast_zero, abs_zero]; positivity
      | some b =>
        simpa only [mainRootCrossingAxisValue, hj, Option.map_some, Option.getD_some, Int.cast_sub,
          Int.cast_mul, abs_sub_comm (z j : ℝ)] using haxis j b ((hbox j).2 b (by simp [hj]))
    | logLower => simp only [mainRootCrossingAxisValue, Int.cast_zero, abs_zero]; positivity
    | logUpper => simp only [mainRootCrossingAxisValue, Int.cast_zero, abs_zero]; positivity
  rw [mainRootCrossingRaw_value]
  apply (abs_add_le _ _).trans (add_le_add ha _)
  let B := mainGlobalCrossingHeight (Fintype.card ι) H
  change |∑ j, (mainRootCrossingLogValue logs i d z e f n m label j : ℝ) * logs j| ≤ _
  calc
    _ ≤ ∑ j, |(mainRootCrossingLogValue logs i d z e f n m label j : ℝ) * logs j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, B * U := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (mainRootCrossingLogValue_height logs i d z e f n m hH hd hz he hf hn hm label j)
        (hlogs j) (abs_nonneg _) (by dsimp [B, mainGlobalCrossingHeight]; positivity)
    _ = _ := by simp [B, mul_assoc]





end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingProspectiveFamily. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Prospective positive observation tubes and their nested source domains. -/

namespace Erdos269Proof

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Γ : Submodule ℤ E} {time : E →L[ℝ] ℝ} {direction : E} {hdir : time direction = 1}

def sourceStageCompressedTubes (Γ : Submodule ℤ E) (time : E →L[ℝ] ℝ) (direction : E)
    (hdir : time direction = 1) (Y T P timeLoss phaseLoss ε : ℝ) :
    Set (SourceStageProspectiveTube Γ time direction hdir) :=
  {tube | tube.center = (3 * tube.T) • direction ∧
    T * Y ^ (-timeLoss) ≤ 4 * tube.T ∧ 4 * tube.T ≤ T ∧
    P * Y ^ (-phaseLoss) ≤ tube.P ∧ tube.P ≤ P ∧ tube.ε = ε}

def sourceStageTubeOuter (Γ : Submodule ℤ E) (time : E →L[ℝ] ℝ) (direction : E)
    (hdir : time direction = 1) (T P : ℝ) : Set Γ :=
  {x | (x : E) ∈ sourceChamberPhysicalTube time direction hdir 0 T P}

theorem sourceStageTubeOuter_mono {T T' P P' : ℝ} (hT : T' ≤ T) (hP : P' ≤ P) :
    sourceStageTubeOuter Γ time direction hdir T' P' ⊆ sourceStageTubeOuter Γ time direction hdir T P :=
  fun _ hx => ⟨hx.1.trans hT, hx.2.trans hP⟩

theorem sourceStageTubeOuter_antitone {I : Type*} [Preorder I] {T P : I → ℝ}
    (hT : Antitone T) (hP : Antitone P) :
    Antitone (fun i => sourceStageTubeOuter Γ time direction hdir (T i) (P i)) :=
  fun _ _ hij => sourceStageTubeOuter_mono (hT hij) (hP hij)

theorem sourceStageCompressedTubes_step {Y T P T' P' timeStep phaseStep timeRest phaseRest ε : ℝ}
    (hY : 0 < Y) (hT : T * Y ^ (-timeStep) ≤ T') (hT' : T' ≤ T)
    (hP : P * Y ^ (-phaseStep) ≤ P') (hP' : P' ≤ P) :
    sourceStageCompressedTubes Γ time direction hdir Y T' P' timeRest phaseRest ε ⊆
      sourceStageCompressedTubes Γ time direction hdir Y T P (timeStep + timeRest) (phaseStep + phaseRest) ε := by
  intro tube h
  obtain ⟨hc, ht, ht', hp, hp', he⟩ := h
  have hfloor {a a' step rest : ℝ} (ha : a * Y ^ (-step) ≤ a') :
      a * Y ^ (-(step + rest)) ≤ a' * Y ^ (-rest) := by
    rw [neg_add, Real.rpow_add hY, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hY.le _)
  exact ⟨hc, (hfloor hT).trans ht, ht'.trans hT', (hfloor hP).trans hp, hp'.trans hP', he⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem SourceStageProspectiveTube.mem_bases_iff_positive_window
    (tube : SourceStageProspectiveTube Γ time direction hdir)
    (hc : tube.center = (3 * tube.T) • direction) (x : Γ) :
    x ∈ tube.bases ↔ time (x : E) ∈ Set.Icc (2 * tube.T) (4 * tube.T) ∧
      ‖sourceChamberPhaseCoordinate time direction hdir (x : E)‖ ≤ tube.P := by
  rw [tube.physical x, hc]
  have he := forcing_physical_tube_iff time direction hdir (3 * tube.T) 0 tube.T tube.P (x : E)
  have he' : (x : E) ∈ sourceChamberPhysicalTube time direction hdir ((3 * tube.T) • direction) tube.T tube.P ↔
      |time (x : E) - 3 * tube.T| ≤ tube.T ∧ ‖sourceChamberPhaseCoordinate time direction hdir (x : E)‖ ≤ tube.P := by
    simpa only [Submodule.coe_zero, add_zero, sub_zero] using he
  rw [he', abs_le]
  refine and_congr_left' ⟨?_, ?_⟩
  · exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩

theorem sourceStageCompressedTubes_bases_subset_outer {Y T P timeLoss phaseLoss ε : ℝ}
    {tube : SourceStageProspectiveTube Γ time direction hdir}
    (htube : tube ∈ sourceStageCompressedTubes Γ time direction hdir Y T P timeLoss phaseLoss ε) :
    (tube.bases : Set Γ) ⊆ sourceStageTubeOuter Γ time direction hdir T P := by
  intro x hx
  obtain ⟨hc, _, ht, _, hp, _⟩ := htube
  obtain ⟨⟨hl, hh⟩, hw⟩ := (tube.mem_bases_iff_positive_window hc x).mp hx
  constructor
  · rw [sub_zero, abs_of_nonneg ((mul_nonneg (by norm_num) tube.Tpos.le).trans hl)]
    exact hh.trans ht
  · rw [sub_zero]
    exact hw.trans hp

theorem sourceStageCompressedTubes_difference_radii {Y T P timeLoss phaseLoss ε : ℝ}
    (hY : 1 ≤ Y) {tube : SourceStageProspectiveTube Γ time direction hdir}
    (htube : tube ∈ sourceStageCompressedTubes Γ time direction hdir Y T P timeLoss phaseLoss ε) :
    let K := 2 * Y ^ max timeLoss phaseLoss
    T ≤ 2 * K * tube.T ∧ P ≤ 2 * K * tube.P := by
  obtain ⟨_, ht, _, hp, _, _⟩ := htube
  dsimp only
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have ht' : T ≤ (4 * tube.T) * Y ^ max timeLoss phaseLoss := calc
    _ = (T * Y ^ (-timeLoss)) * Y ^ timeLoss := by
      rw [mul_assoc, ← Real.rpow_add hY₀, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (4 * tube.T) * Y ^ timeLoss := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hY₀.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (le_max_left _ _))
      (by positivity [tube.Tpos])
  refine ⟨ht'.trans_eq (by ring), ?_⟩
  calc
    P = (P * Y ^ (-phaseLoss)) * Y ^ phaseLoss := by
      rw [mul_assoc, ← Real.rpow_add hY₀, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ tube.P * Y ^ phaseLoss := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hY₀.le _)
    _ ≤ tube.P * Y ^ max timeLoss phaseLoss :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (le_max_right _ _)) tube.Ppos.le
    _ ≤ _ := by nlinarith [mul_nonneg tube.Ppos.le (Real.rpow_nonneg hY₀.le (max timeLoss phaseLoss))]

variable [DiscreteTopology Γ] [IsZLattice ℝ Γ]

theorem SourceStageProspectiveTube.card_bounds_of_small_mesh
    (tube : SourceStageProspectiveTube Γ time direction hdir)
    (hsmall : (Module.finrank ℝ E : ℝ) * tube.ε ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ Module.finrank ℝ E * tube.nominalPopulation ≤ (tube.bases.card : ℝ) ∧
      (tube.bases.card : ℝ) ≤ (3 / 2 : ℝ) ^ Module.finrank ℝ E * tube.nominalPopulation := by
  have hmesh : ForcingTubeMesh Γ time direction hdir tube.T tube.P :=
    ⟨tube.Tpos, tube.Ppos, tube.ε, tube.εpos, hsmall, tube.basis, tube.basisSpan, tube.basisShort⟩
  obtain ⟨bases, hmem, hlow, hhigh⟩ := forcing_tube_mesh_population Γ time direction hdir hmesh tube.center
  have hb : bases = tube.bases := Finset.ext (fun x => (hmem x).trans (tube.physical x).symm)
  rw [tube.nominal_eq_tube_population, forcing_tube_population_eq Γ time direction hdir tube.center tube.Tpos tube.Ppos]
  exact hb ▸ ⟨hlow, hhigh⟩

theorem sourceStageCompressedTubes_nominal_bounds {Y T P timeLoss phaseLoss ε : ℝ}
    (hY : 0 < Y) {tube : SourceStageProspectiveTube Γ time direction hdir}
    (htube : tube ∈ sourceStageCompressedTubes Γ time direction hdir Y T P timeLoss phaseLoss ε) :
    let d := Module.finrank ℝ time.toLinearMap.ker
    let N := T * P ^ d / (4 * forcingTimePhaseCovolume Γ time direction hdir)
    N * Y ^ (-(timeLoss + (d : ℝ) * phaseLoss)) ≤ tube.nominalPopulation ∧
      tube.nominalPopulation ≤ N := by
  obtain ⟨_, ht, ht', hp, hp', _⟩ := htube
  dsimp only
  let d := Module.finrank ℝ time.toLinearMap.ker
  let Δ := forcingTimePhaseCovolume Γ time direction hdir
  have hΔ := forcing_time_phase_covolume_pos Γ time direction hdir
  have hT₀ : 0 < T := (show 0 < 4 * tube.T from mul_pos (by norm_num) tube.Tpos).trans_le ht'
  have hP₀ : 0 < P := tube.Ppos.trans_le hp'
  have htlow : (T * Y ^ (-timeLoss)) / 4 ≤ tube.T := by linarith
  have hthi : tube.T ≤ T / 4 := by linarith
  have hyPow : Y ^ (-timeLoss) * (Y ^ (-phaseLoss)) ^ d =
      Y ^ (-(timeLoss + (d : ℝ) * phaseLoss)) := by
    rw [← Real.rpow_mul_natCast hY.le, ← Real.rpow_add hY]
    congr 1
    ring
  rw [tube.nominal_eq_tube_population, forcing_tube_population_eq Γ time direction hdir tube.center tube.Tpos tube.Ppos]
  constructor
  · change (T * P ^ d / (4 * Δ)) * Y ^ (-(timeLoss + (d : ℝ) * phaseLoss)) ≤ tube.T * tube.P ^ d / Δ
    rw [← hyPow]
    calc
      _ = ((T * Y ^ (-timeLoss)) / 4) * (P * Y ^ (-phaseLoss)) ^ d / Δ := by rw [mul_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul htlow
        (pow_le_pow_left₀ (by positivity) hp _) (by positivity) tube.Tpos.le) hΔ.le
  · change tube.T * tube.P ^ d / Δ ≤ T * P ^ d / (4 * Δ)
    rw [show T * P ^ d / (4 * Δ) = (T / 4) * P ^ d / Δ by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul hthi (pow_le_pow_left₀ tube.Ppos.le hp' _)
      (pow_nonneg tube.Ppos.le _) (div_nonneg hT₀.le (by norm_num))) hΔ.le

end

end Erdos269Proof

end

/- Inlined local module ForcingLiteralArcCutoff. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Offsets and cutoff for every literal original row, early or terminal. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

private theorem forcing_long_term_offset (word : List ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hword : ∀ v ∈ word, |(v : ℝ)| ≤ D) (t : ℤ × ℤ) (ht : t ∈ forcingPacketTerms word) :
    |(t.2 : ℝ)| ≤ word.length * D :=
  forcingPacketTerms_offset_abs_le word hD hword t ht

private theorem list_int_sum_abs_le {ι : Type*} (l : List ι) (v : ι → ℤ) {B : ℝ}
    (hv : ∀ i ∈ l, |(v i : ℝ)| ≤ B) : |((l.map v).sum : ℝ)| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := hv i List.mem_cons_self
    have hl := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add hi hl).trans_eq (by ring))

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

theorem original_own_bound (hP : ∀ q ∈ P, q.Prime)
    (hπ : ∀ i, (mainRowPeriods (fun k => (p k : ℕ)) i)⁻¹ ≤ Q)
    (hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε)) (i : Fin r) (z : Fin r → ℤ) (hz : z ∈ G.clocks) :
    |(z i : ℝ)| ≤ 2 * Q * Y ^ (1 - ε) := by
  obtain ⟨k,s,rfl⟩ := G.origins z hz
  let period := mainRowPeriods (fun k => (p k : ℕ))
  let a := G.returns k s
  have hp : 0 < period i := Real.log_pos (by exact_mod_cast (hP (p i) (p i).property).one_lt)
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hr := (G.returns_valid k s).1
  have htime := (main_row_return_coordinate_time period ref a.clock hr.referenceTime hr.upperPhase i).trans
    (show Y ^ (1-ε) + Y ^ (-c₀) ≤ 2 * Y ^ (1-ε) by linarith only [hHigh])
  rw [abs_mul, abs_of_pos hp] at htime
  have hreal : 0 ≤ Y ^ (1-ε) := (abs_nonneg _).trans hr.referenceTime
  calc
    |(a.clock i : ℝ)| ≤ (2 * Y ^ (1-ε)) * (period i)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm]
      exact htime
    _ ≤ (2 * Y ^ (1-ε)) * Q :=
      mul_le_mul_of_nonneg_left (hπ i) (mul_nonneg (by norm_num) hreal)
    _ = _ := by ring

theorem literalReflection_abs_le (i : Fin r) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z ∈ G.clocks, |(z i : ℝ)| ≤ D) :
    |(G.literalReflection i : ℝ)| ≤ G.clocks.length * D := by
  unfold literalReflection
  exact (list_int_sum_abs_le G.physical.reversed (fun a => G.clocks.get a i)
    (fun a _ => h _ (List.get_mem ..))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show G.physical.reversed.length ≤ G.clocks.length from
        (List.length_filter_le ..).trans_eq List.length_finRange)) hD)


theorem literalOffset_bound
    (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (m : ℤ) (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (hk : key ∈ G.literalAllKeys events long short) {Dlong Dmain EventCap ShortCap : ℝ}
    (hL : 0 ≤ Dlong) (hM : 0 ≤ Dmain)
    (hevent : ∀ a ∈ events, |(a.2 : ℝ)| ≤ EventCap)
    (hshort : ∀ q, ((short q).natAbs : ℝ) ≤ ShortCap)
    (hlong : ∀ z ∈ long, ∀ q, |(z q : ℝ)| ≤ Dlong)
    (hmain : ∀ z ∈ G.clocks, ∀ i, |(z i : ℝ)| ≤ Dmain) :
    |(G.literalOffset m key : ℝ)| ≤ EventCap + long.length * Dlong + ShortCap +
      |(m : ℝ)| * (2 * G.clocks.length * Dmain) := by
  let i := p.symm key.1.1
  have ⟨ha,ht,hj,hs⟩ := (G.mem_literalAllKeys events long short key).mp hk
  have hz := hevent key.1 ha
  have ht' := forcing_long_term_offset (long.map (forcingOwnClock key.1.1)) hL
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact hlong w hw key.1.1) key.2.1 ht
  rw [List.length_map] at ht'
  have hj' : (key.2.2.1 : ℝ) ≤ ShortCap :=
    (by exact_mod_cast hj.le : (key.2.2.1 : ℝ) ≤ (short key.1.1).natAbs).trans (hshort _)
  have hu := forcingRosterActualTerms_offset_abs_le (fun e : Fin r → ℤ => e i)
    G.clocks (G.terms i) hM (fun e he => hmain e he i)
    (G.term_bounds i).2.2 key.2.2.2 hs
  have hr := G.literalReflection_abs_le i hM (fun z hz => hmain z hz i)
  have hum : |(key.2.2.2.2.2 : ℝ) - G.literalReflection i| ≤ 2 * G.clocks.length * Dmain :=
    (abs_sub _ _).trans ((add_le_add hu hr).trans_eq (by ring))
  unfold literalOffset
  push_cast
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hum (abs_nonneg _))
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hz ht'))
    ((abs_of_nonneg (Nat.cast_nonneg _)).trans_le hj'))

theorem literalOffset_power_bound
    (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (m : ℤ) (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (hk : key ∈ G.literalAllKeys events long short) (hP : ∀ q ∈ P, q.Prime)
    (hπ : ∀ i, (mainRowPeriods (fun k => (p k : ℕ)) i)⁻¹ ≤ Q)
    (hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε)) {boost power Cevent Clong Cshort : ℝ}
    (hY : 1 ≤ Y) (hQ : 0 ≤ Q) (hClong : 0 ≤ Clong)
    (hmain : 1 - ε + boost ≤ power) (hm : |(m : ℝ)| ≤ Y ^ boost)
    (hevent : ∀ a ∈ events, |(a.2 : ℝ)| ≤ Cevent * Y ^ power)
    (hshort : ∀ q, ((short q).natAbs : ℝ) ≤ Cshort * Y ^ power)
    (hlong : ∀ z ∈ long, ∀ q, |(z q : ℝ)| ≤ Clong * Y ^ power)
    (L : ℕ) (hL : long.length ≤ L) :
    |(G.literalOffset m key : ℝ)| ≤
      (Cevent + L * Clong + Cshort + 4 * (r * mainPrimeRosterBound r bands : ℕ) * Q) * Y ^ power := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hb := G.literalOffset_bound events long short m key hk
    (mul_nonneg hClong (Real.rpow_nonneg hy.le _))
    (by positivity : 0 ≤ 2 * Q * Y ^ (1 - ε)) hevent hshort hlong
    (fun z hz i => G.original_own_bound hP hπ hHigh i z hz)
  have hm' : |(m : ℝ)| * (2 * G.clocks.length * (2 * Q * Y ^ (1 - ε))) ≤
      (4 * (r * mainPrimeRosterBound r bands : ℕ) * Q) * Y ^ power := by
    have hN : (G.clocks.length : ℝ) ≤ (r * mainPrimeRosterBound r bands : ℕ) := by
      exact_mod_cast G.clock_count
    calc
      _ ≤ Y ^ boost * (2 * (r * mainPrimeRosterBound r bands : ℕ) * (2 * Q * Y ^ (1 - ε))) := by
        exact mul_le_mul hm
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) (by positivity))
          (by positivity) (by positivity)
      _ = (4 * (r * mainPrimeRosterBound r bands : ℕ) * Q) * Y ^ (1 - ε + boost) := by
        rw [Real.rpow_add hy]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY hmain) (by positivity)
  apply hb.trans
  have hcap : (long.length : ℝ) ≤ L := by exact_mod_cast hL
  have hl := mul_le_mul_of_nonneg_right hcap (show 0 ≤ Clong * Y ^ power by positivity)
  linarith only [hm',hl]

end MainPrimeOrientedRoster

theorem forcing_compressed_tube_cutoff_geometry
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    {Y C P θ ω ρ : ℝ} (hY : 0 < Y)
    (htube : tube ∈ sourceStageCompressedTubes frame.lattice frame.time frame.speed
      frame.reference_time_speed Y (C * Y) P θ ω ρ) :
    C / 2 * Y ^ (1 - θ) ≤ frame.time tube.center - tube.T ∧
      ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center‖ = 0 ∧
      tube.T ≤ (C / 4) * Y ∧ tube.P ≤ P := by
  obtain ⟨hcenter,hlo,hhi,_,hp,_⟩ := htube
  have ht : frame.time tube.center = 3 * tube.T := by
    rw [hcenter, map_smul, frame.reference_time_speed, smul_eq_mul, mul_one]
  have he : C * Y * Y ^ (-θ) = C * Y ^ (1 - θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hY, Real.rpow_one, mul_assoc]
  rw [he] at hlo
  refine ⟨by linarith only [ht, hlo], ?_, by linarith only [hhi], hp⟩
  have hz : sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center
      = 0 := by
    apply Subtype.ext
    change tube.center - frame.time tube.center • frame.speed = 0
    rw [ht, hcenter, sub_self]
  simp [hz]

theorem eventually_forcing_literal_row_cutoff
    {r : ℕ} {P : Finset ℕ} (p : Fin r ≃ P) (ref : Fin r)
    {A γ ε c c₀ a₀ ν b Q lower δ cutoffPower errorPower boost : ℝ} {bands : ℕ}
    (hA : 0 ≤ A) (hc : 0 < c) (hLower : 0 < lower) (hδ : 0 < δ)
    (hperiod : ∀ i, δ ≤ mainRowPeriods (fun k => (p k : ℕ)) i)
    (hpow : errorPower < cutoffPower) (hboost : 1 - ε + boost < cutoffPower)
    (htop : mainRowBandExponent γ ε bands = 1 - ε) (hε : 0 ≤ 1 - ε) (C : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {X h H τ ℓ μ g : ℝ}
      (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
      (G : MainPrimeOrientedRoster p ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
      (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
      (x : frame.lattice) (m : ℤ)
      (key : MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y)
        (γ := γ) (ε := ε) (bands := bands)),
      x ∈ tube.bases → 0 ≤ m → (m : ℝ) ≤ Y ^ boost → Y ^ (-c₀) ≤ Y ^ (1 - ε) →
      lower * Y ^ cutoffPower ≤ frame.time tube.center - tube.T →
      ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center‖ +
        tube.P + |(G.literalOffset m key : ℝ)| ≤ C * Y ^ errorPower →
      let period := mainRowPeriods (fun k => (p k : ℕ))
      let i := p.symm key.1.1
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j) (period i)
        bands (mainFundedBandCap A Y γ ε bands) ((G.returns i key.2.2.2.2.1).clock i) m
        (frame.integralCoordinates x i + G.literalOffset m key) := by
  let period := mainRowPeriods (fun k => (p k : ℕ))
  have hp (i : Fin r) : 0 ≤ period i := hδ.le.trans (hperiod i)
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hx := Filter.eventually_all.2 (fun i : Fin r =>
    main_eventually_funded_return_cutoff period hp ref i hA
      (mul_pos hδ (half_pos (mul_pos hc hLower))) hboost bands htop hε)
  have hf := eventually_forcing_shifted_cutoff_lower (C := C) (lower := c * lower)
    (mul_pos hc hLower) hpow
  filter_upwards [eventually_gt_atTop (0 : ℝ), hx, hf] with Y hY hx hf
  intro X h H τ ℓ μ g frame G tube x m key hxt hm hmCap hhi hleft herr
  dsimp only
  let i := p.symm key.1.1
  let shift := G.literalOffset m key
  have hlow := frame.own_index_lower_on_tube tube i shift hc
    ((mul_nonneg hLower.le (Real.rpow_nonneg hY.le _)).trans hleft) x hxt
  have hs : (c * lower) * Y ^ cutoffPower - C * Y ^ errorPower ≤
      (frame.integralCoordinates x i : ℝ) + shift := by
    rw [mul_assoc]
    exact (sub_le_sub (mul_le_mul_of_nonneg_left hleft hc.le) herr).trans hlow
  have hfront := hf _ hs
  have hmul : (δ * (c * lower / 2)) * Y ^ cutoffPower ≤
      period i * ((frame.integralCoordinates x i + shift : ℤ) : ℝ) := by
    rw [Int.cast_add, mul_assoc]
    exact mul_le_mul (hperiod i) hfront (by positivity) (hp i)
  exact hx i _ _ _ _ m _ hhi (G.returns_valid i key.2.2.2.2.1).1 hm hmCap hmul

end
end Erdos269Proof

end

/- Inlined local module MainFilterRootWitness. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Actual crossing witnesses in the signed ordinary coordinates. -/
namespace Erdos269Proof

open scoped Classical

theorem main_signed_ordinary_lift_crossscale {ι : Type*} (i : ι)
    (z z' : MainComplement ι i → ℤ) (n n' m m' : ℤ) :
    mainSignedOrdinaryLift i (fun j => m' * z j - m * z' j) (m' * n - m * n') =
      m' • mainSignedOrdinaryLift i z n - m • mainSignedOrdinaryLift i z' n' := by
  funext k
  by_cases h : k = i
  · subst k
    change mainSignedOrdinaryLift i _ _ i =
      m' * mainSignedOrdinaryLift i z n i - m * mainSignedOrdinaryLift i z' n' i
    simp only [main_signed_ordinary_lift_own]
    ring
  · let j : MainComplement ι i := ⟨k,h⟩
    change mainSignedOrdinaryLift i _ _ j =
      m' * mainSignedOrdinaryLift i z n j - m * mainSignedOrdinaryLift i z' n' j
    simp only [main_signed_ordinary_lift_source]

theorem main_funded_crossing_log_center {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (ref i : ι) {A Y γ ε low high length : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (r : MainRowReturn (MainComplement ι i) (ι → ℤ))
    (hR : MainFundedReturnSpec period ref i A Y γ ε low high length bands s r)
    (θ : ℝ) (m n : ℤ) (hm : 0 ≤ m) (z : MainComplement ι i → ℤ)
    (hz : z ∈ mainCrossingSet (fun j : MainComplement ι i => period j)
      s.box (period i) θ r.source (r.clock i) m n) :
    let center := θ + (mainLogRow (fun j : MainComplement ι i => period j) r.source +
        period i * (r.clock i : ℝ)) / 2
    |mainLogRow period (mainSignedOrdinaryLift i z n) - (m : ℝ) * center| ≤
      (m : ℝ) * r.width / 2 := by
  let a := θ + mainLogRow (fun j : MainComplement ι i => period j) r.source
  let b := θ + period i * (r.clock i : ℝ)
  let band : SourceRootBand := ⟨GateBoundary.weak, GateBoundary.strict, min a b, max a b⟩
  have hholds : band.Holds (m : ℝ) (mainLogRow period (mainSignedOrdinaryLift i z n)) := by
    rw [main_signed_ordinary_lift_log]
    exact ⟨hz.2.1,hz.2.2⟩
  have hcenter := band.center_bound hholds
  have he : min a b + max a b = a + b := min_add_max _ _
  have hwidth : max a b - min a b ≤ r.width := by
    have hres : |b - a| ≤ r.width := (show |b - a| =
        |period i * (r.clock i : ℝ) - mainLogRow (fun j : MainComplement ι i => period j) r.source| by
      congr 1
      dsimp [a,b]
      ring).trans_le hR.residual
    rcases le_total a b with h | h
    · simpa [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)] using hres
    · simpa [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using hres
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp only
  change |mainLogRow period (mainSignedOrdinaryLift i z n) -
    (m : ℝ) * ((min a b + max a b) / 2)| ≤
    (m : ℝ) * ((max a b - min a b) / 2) at hcenter
  rw [he, show (a + b) / 2 = θ + (mainLogRow (fun j : MainComplement ι i => period j) r.source +
      period i * (r.clock i : ℝ)) / 2 by dsimp [a,b]; ring] at hcenter
  refine hcenter.trans ?_
  calc
    _ ≤ (m : ℝ) * (r.width / 2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hwidth (show (0 : ℝ) ≤ 2 by norm_num)) hmR
    _ = _ := by ring

theorem main_funded_crossing_crossscale_log {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (ref i : ι) {A Y γ ε low high length : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (r : MainRowReturn (MainComplement ι i) (ι → ℤ))
    (hR : MainFundedReturnSpec period ref i A Y γ ε low high length bands s r)
    (θ : ℝ) (m m' n n' : ℤ) (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (z z' : MainComplement ι i → ℤ)
    (hz : z ∈ mainCrossingSet (fun j : MainComplement ι i => period j)
      s.box (period i) θ r.source (r.clock i) m n)
    (hz' : z' ∈ mainCrossingSet (fun j : MainComplement ι i => period j)
      s.box (period i) θ r.source (r.clock i) m' n') :
    |mainLogRow period (m' • mainSignedOrdinaryLift i z n -
      m • mainSignedOrdinaryLift i z' n')| ≤ (m : ℝ) * (m' : ℝ) * r.width := by
  rw [← main_signed_ordinary_lift_crossscale, main_signed_ordinary_lift_log]
  have h := main_crossing_log_crossscale (fun j : MainComplement ι i => period j)
    s.box (period i) θ r.source (r.clock i) hm hm' hz hz'
  have hprod : 0 ≤ (m : ℝ) * (m' : ℝ) := by exact_mod_cast mul_nonneg hm hm'
  exact h.trans (mul_le_mul_of_nonneg_left hR.residual hprod)

theorem main_funded_crossing_offset_center {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (i : ι) {A Y γ ε : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (r : MainRowReturn (MainComplement ι i) (ι → ℤ))
    (θ : ℝ) (m n : ℤ) (hm : 0 ≤ m) (z : MainComplement ι i → ℤ)
    (hz : z ∈ mainCrossingSet (fun j : MainComplement ι i => period j)
      s.box (period i) θ r.source (r.clock i) m n)
    (j : MainComplement ι i) (k : ℕ) (hk : s.band j = some k)
    (u : ℤ) (hu : (s.box j).upper = some u) :
    |(z j : ℝ) - (m : ℝ) * (((s.box j).lower + (u : ℝ)) / 2)| ≤
      (m : ℝ) * (mainFundedBandCap A Y γ ε k : ℝ) / 2 := by
  let band : SourceRootBand := ⟨GateBoundary.weak, GateBoundary.strict, (s.box j).lower,u⟩
  have hholds : band.Holds (m : ℝ) (z j : ℝ) := by
    constructor
    · change (m : ℝ) * (s.box j).lower ≤ z j
      exact_mod_cast (hz.1 j).1
    · change (z j : ℝ) < (m : ℝ) * u
      exact_mod_cast (hz.1 j).2 u (by simp [hu])
  have hw := ((s.valid j).2 k hk).2
  have hc : u - (s.box j).lower ≤ mainFundedBandCap A Y γ ε k := by
    unfold MainFilterAxis.width at hw
    rw [hu, Option.getD_some] at hw
    exact (le_max_left _ _).trans hw
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hcR : (u : ℝ) - (s.box j).lower ≤ (mainFundedBandCap A Y γ ε k : ℝ) := by
    exact_mod_cast hc
  refine (band.center_bound hholds).trans ?_
  change (m : ℝ) * (((u : ℝ) - (s.box j).lower) / 2) ≤ _
  calc
    _ ≤ (m : ℝ) * ((mainFundedBandCap A Y γ ε k : ℝ) / 2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hcR (show (0 : ℝ) ≤ 2 by norm_num)) hmR
    _ = _ := by ring

theorem main_funded_crossing_upper_source {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (i : ι) {A Y γ ε : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (r : MainRowReturn (MainComplement ι i) (ι → ℤ))
    (θ : ℝ) (m n : ℤ) (z : MainComplement ι i → ℤ)
    (hz : z ∈ mainCrossingSet (fun j : MainComplement ι i => period j)
      s.box (period i) θ r.source (r.clock i) m n) :
    z ∈ mainSourceSet (fun j : MainComplement ι i => period j) s.box m
      (period i * (n : ℝ) + (m : ℝ) *
        max (θ + mainLogRow (fun j : MainComplement ι i => period j) r.source)
          (θ + period i * (r.clock i : ℝ))) :=
  ⟨hz.1, by linarith [hz.2.2]⟩

end Erdos269Proof

end

/- Inlined local module MainFilterInitialOrdinaryCap. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! All original crossing fibers use the same linear-height ordinary coordinate cap. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

def forcingInitialOrdinaryCap (C Y : ℝ) : Finset ℤ := Finset.Icc (-⌈C*Y⌉) ⌈C*Y⌉

theorem mem_forcingInitialOrdinaryCap {C Y : ℝ} {z : ℤ} (hz : |(z : ℝ)| ≤ C * Y) :
    z ∈ forcingInitialOrdinaryCap C Y := by
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  exact_mod_cast hz.trans (Int.le_ceil _)

theorem forcingInitialOrdinaryCap_card {C Y : ℝ} (hC : 0 ≤ C) (hY : 1 ≤ Y) :
    0 < (forcingInitialOrdinaryCap C Y).card ∧
      ((forcingInitialOrdinaryCap C Y).card : ℝ) ≤ (2*C+3) * Y := by
  have hCY : 0 ≤ C * Y := mul_nonneg hC (zero_le_one.trans hY)
  let k : ℤ := ⌈C*Y⌉
  have hk : 0 ≤ k := Int.ceil_nonneg hCY
  have hcard : ((forcingInitialOrdinaryCap C Y).card : ℤ) = 2*k+1 := by
    unfold forcingInitialOrdinaryCap
    rw [Int.card_Icc]
    change ((k + 1 - -k).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hcardR : ((forcingInitialOrdinaryCap C Y).card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hcard
  exact ⟨Finset.card_pos.mpr ⟨0,mem_forcingInitialOrdinaryCap (by simpa using hCY)⟩,
    by rw [hcardR]; linarith only [(Int.ceil_lt_add_one (C*Y)).le,hY]⟩

private theorem main_log_row_upper_of_coordinate_cap {J : Type*} [Fintype J]
    (period : J → ℝ) (v : J → ℤ) {Λ D : ℝ} (hΛ : 0 ≤ Λ)
    (hp : ∀ j, 0 ≤ period j ∧ period j ≤ Λ)
    (_hD : 0 ≤ D) (hv : ∀ j, |(v j : ℝ)| ≤ D) :
    |mainLogRow period v| ≤ (Fintype.card J : ℝ) * (Λ*D) := by
  change |∑ j, (v j : ℝ) * period j| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : J, Λ*D := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hp j).1, mul_comm]
      exact mul_le_mul (hp j).2 (hv j) (abs_nonneg _) hΛ
    _ = _ := by simp [nsmul_eq_mul]

theorem main_source_uniform_linear_cap {J : Type*} [Fintype J]
    (period : J → ℝ) (box : J → MainFilterAxis) (m : ℤ) (T : ℝ)
    {ℓ Λ C E Y : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hp : ∀ j, ℓ ≤ period j ∧ period j ≤ Λ)
    (hT : T ≤ C * Y) (hFloor : ∀ j, |((m * (box j).lower : ℤ) : ℝ)| ≤ E * Y)
    {z : J → ℤ} (hz : z ∈ mainSourceSet period box m T) (j : J) :
    |(z j : ℝ)| ≤ (E + (C + (Fintype.card J : ℝ) * Λ * E)/ℓ) * Y := by
  let low (k : J) := m * (box k).lower
  let V : ℝ := (Fintype.card J : ℝ) * Λ * E
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hLog := main_log_row_upper_of_coordinate_cap period low hΛ
    (fun k => ⟨hℓ.le.trans (hp k).1,(hp k).2⟩) (mul_nonneg hE hY) hFloor
  have hNegLog : - (V * Y) ≤ mainLogRow period low := by
    have hl := (abs_le.mp hLog).1
    convert hl using 1
    dsimp only [V]
    ring
  have hdiv : (T - mainLogRow period low) / period j ≤ (C+V) * Y / ℓ := by
    calc
      _ ≤ ((C+V)*Y) / period j := by
        apply div_le_div_of_nonneg_right _ (hℓ.le.trans (hp j).1)
        linarith only [hT,hNegLog]
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (add_nonneg hC hV) hY) hℓ (hp j).1
  have hBound := main_source_coordinate_bound period (fun k => hℓ.trans_le (hp k).1) box m T hz j
  have hlo : ((low j : ℤ) : ℝ) ≤ z j := by exact_mod_cast hBound.1
  have hfl := abs_le.mp (hFloor j)
  have hZ : -E*Y ≤ (z j : ℝ) ∧ (z j : ℝ) ≤ (E + (C+V)/ℓ)*Y := by
    constructor
    · linarith only [hlo,hfl.1]
    · have hUp := hBound.2.le
      rw [show (E + (C+V)/ℓ)*Y = ((C+V)*Y)/ℓ + E*Y by ring]
      exact hUp.trans (add_le_add hdiv hfl.2)
  apply abs_le.mpr
  have hcap : E*Y ≤ (E + (C+V)/ℓ)*Y :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hY
  exact ⟨(neg_le_neg hcap).trans (by simpa only [neg_mul] using hZ.1),hZ.2⟩

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

theorem initialTermLogOffset_abs_le (hP : ∀ q ∈ P, q.Prime)
    (hπ : ∀ i, (mainRowPeriods (fun k => (p k : ℕ)) i)⁻¹ ≤ Q)
    (hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε)) (hY : 0 < Y) (hQ : 0 ≤ Q)
    (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (ha : a ∈ G.initialTerms i) :
    |(G.initialTermLogOffset i a : ℝ)| ≤
      (4 * (r * mainPrimeRosterBound r bands : ℕ) * Q) * Y ^ (1-ε) := by
  let D := 2 * Q * Y ^ (1-ε)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hClock : ∀ z ∈ G.clocks, |(z i : ℝ)| ≤ D :=
    fun z hz => G.original_own_bound hP hπ hHigh i z hz
  have hUnused := forcingRosterActualTerms_offset_abs_le (fun e : Fin r → ℤ => e i)
    G.clocks (G.terms i) hD hClock (G.term_bounds i).2.2 a ha
  have hRefl := G.literalReflection_abs_le i hD hClock
  rw [initialTermLogOffset, Int.cast_sub]
  apply (abs_sub _ _).trans ((add_le_add hUnused hRefl).trans _)
  have hCount : (G.clocks.length : ℝ) ≤ (r * mainPrimeRosterBound r bands : ℕ) := by
    exact_mod_cast G.clock_count
  calc
    _ = 2 * (G.clocks.length : ℝ) * D := by ring
    _ ≤ 2 * (r * mainPrimeRosterBound r bands : ℕ) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by norm_num)) hD
    _ = _ := by dsimp [D]; ring

def initialOrdinaryCoefficient (r bands : ℕ) (A Q Λ ℓ N : ℝ) : ℝ :=
  let E := (r : ℝ) * (bands+1) * (A+1)
  let C := Λ * (N + 4 * (r * mainPrimeRosterBound r bands : ℕ) * Q) + r * Λ * (A+1) + 2
  N + (E + (C + r * Λ * E)/ℓ)

theorem initialOrdinaryCoefficient_nonneg (r bands : ℕ) {A Q Λ ℓ N : ℝ}
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hΛ : 0 ≤ Λ) (hℓ : 0 < ℓ) (hN : 0 ≤ N) :
    0 ≤ initialOrdinaryCoefficient r bands A Q Λ ℓ N := by
  unfold initialOrdinaryCoefficient
  positivity


theorem initialTermCrossing_ordinary_cap (hP : ∀ q ∈ P, q.Prime) {Λ ℓ N boost : ℝ}
    (hℓ : 0 < ℓ) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hY : 1 ≤ Y)
    (hπ : ∀ i, ℓ ≤ mainRowPeriods (fun k => (p k : ℕ)) i ∧
      mainRowPeriods (fun k => (p k : ℕ)) i ≤ Λ ∧
      (mainRowPeriods (fun k => (p k : ℕ)) i)⁻¹ ≤ Q)
    (hTop : mainRowBandExponent γ ε bands = 1-ε) (hε : 0 ≤ 1-ε)
    (hHigh : Y ^ (-c₀) ≤ Y ^ (1-ε)) (hboost : boost ≤ ε)
    (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (ha : a ∈ G.initialTerms i) (m n : ℤ) (hm : 0 < m) (hmCap : (m : ℝ) ≤ Y ^ boost)
    (hn : |(n : ℝ)| ≤ N*Y) (z : MainComplement (Fin r) i → ℤ)
    (hz : z ∈ G.initialTermCrossing i a m n) :
    let C := initialOrdinaryCoefficient r bands A Q Λ ℓ N
    (∀ j, |z j| ≤ ⌈C*Y⌉ * m) ∧
      ∀ j, mainSignedOrdinaryLift i z n j ∈ forcingInitialOrdinaryCap C Y := by
  dsimp only
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let π := mainRowPeriods (fun k => (p k : ℕ))
  let J := MainComplement (Fin r) i
  let s := a.2.1
  let ret := G.returns i s
  let L := Y ^ (1-ε)
  let U := 4 * (r*mainPrimeRosterBound r bands : ℕ) * Q
  let E := (r : ℝ) * (bands+1) * (A+1)
  let D := Λ * (N+U) + r * Λ * (A+1) + 2
  let C := initialOrdinaryCoefficient r bands A Q Λ ℓ N
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hm₀ : (0 : ℝ) ≤ m := by exact_mod_cast hm.le
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD : 0 ≤ D := by dsimp [D,U]; positivity
  have hMul : (m : ℝ) * L ≤ Y := by
    refine (mul_le_mul_of_nonneg_right hmCap hL).trans ?_
    dsimp only [L]
    rw [← Real.rpow_add hy]
    exact (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hboost] :
      boost + (1-ε) ≤ (1:ℝ))).trans_eq (Real.rpow_one Y)
  have hStep : (mainFundedBandCap A Y γ ε bands : ℝ) ≤ (A+1)*L := by
    unfold mainFundedBandCap
    rw [hTop]
    have h := (Int.ceil_lt_add_one (A*L)).le
    have hL₁ : 1 ≤ L := Real.one_le_rpow hY hε
    change (⌈A*L⌉ : ℝ) ≤ _
    linarith only [h,hL₁]
  have hCard : (Fintype.card J : ℝ) ≤ r := by
    exact_mod_cast (show Fintype.card J ≤ r by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun x : J => (x : Fin r)) Subtype.coe_injective)
  have hFloor (j : J) : |((m * (s.box j).lower : ℤ) : ℝ)| ≤ E*Y := by
    have hEnd := (mainRowChart_endpoints_common_bound s
      (show 0 ≤ (A+1)*L by positivity) hStep j).1
    have hBd : |((s.box j).lower : ℝ)| ≤ E*L := by
      refine hEnd.trans ?_
      push_cast
      calc
        _ ≤ (r : ℝ) * (bands+1) * ((A+1)*L) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (by positivity)) (by positivity)
        _ = _ := by dsimp [E]; ring
    rw [Int.cast_mul, abs_mul, abs_of_nonneg hm₀]
    calc
      _ ≤ (m : ℝ) * (E*L) := mul_le_mul_of_nonneg_left hBd hm₀
      _ = E * ((m : ℝ)*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMul hE
  have hθ : (π i) * (G.initialTermLogOffset i a : ℝ) ≤ Λ*U*L := by
    have h := G.initialTermLogOffset_abs_le hP (fun i => (hπ i).2.2) hHigh hy hQ i a ha
    have hp : 0 ≤ π i := hℓ.le.trans (hπ i).1
    calc
      _ ≤ π i * |(G.initialTermLogOffset i a : ℝ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hp
      _ ≤ Λ * (U*L) := mul_le_mul (hπ i).2.1 h (abs_nonneg _) hΛ
      _ = _ := by ring
  have hlog : mainLogRow (fun j : J => π j) ret.source ≤ ((r : ℝ)*Λ*(A+1))*L := by
    have h := main_log_row_upper_of_coordinate_cap (fun j : J => π j) ret.source hΛ
      (fun j => ⟨hℓ.le.trans (hπ j).1,(hπ j).2.1⟩) (show 0 ≤ (A+1)*L by positivity)
      (fun j => (by exact_mod_cast (G.returns_valid i s).1.stepCap j :
        |(ret.source j : ℝ)| ≤ mainFundedBandCap A Y γ ε bands).trans hStep)
    calc
      _ ≤ _ := (le_abs_self _).trans h
      _ ≤ (r : ℝ) * (Λ * ((A+1)*L)) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by ring
  have hclock : π i * (ret.clock i : ℝ) ≤ 2*L :=
    (le_abs_self _).trans ((main_row_return_coordinate_time π ref ret.clock
      (G.returns_valid i s).1.referenceTime (G.returns_valid i s).1.upperPhase i).trans (by
        dsimp only [L]; linarith only [hHigh]))
  let θ := π i * (G.initialTermLogOffset i a : ℝ)
  let T := π i * (n : ℝ) + (m : ℝ) *
    max (θ + mainLogRow (fun j : J => π j) ret.source) (θ + π i * (ret.clock i : ℝ))
  have hMax : max (θ + mainLogRow (fun j : J => π j) ret.source) (θ + π i * (ret.clock i : ℝ)) ≤
      (Λ*U + (r:ℝ)*Λ*(A+1)+2)*L := by
    dsimp only [θ]
    have hnon : 0 ≤ (r : ℝ)*Λ*(A+1)*L := by positivity
    exact max_le (by linarith only [hθ,hlog,hL]) (by linarith only [hθ,hclock,hnon])
  have hTime : T ≤ D*Y := by
    have hn' : π i * (n : ℝ) ≤ Λ*(N*Y) := calc
      _ ≤ π i * |(n : ℝ)| := mul_le_mul_of_nonneg_left (le_abs_self _) (hℓ.le.trans (hπ i).1)
      _ ≤ _ := mul_le_mul (hπ i).2.1 hn (abs_nonneg _) hΛ
    have hr : 0 ≤ Λ*U+(r:ℝ)*Λ*(A+1)+2 := by dsimp [U]; positivity
    dsimp only [T,D]
    calc
      _ ≤ Λ*(N*Y) + (m : ℝ)*((Λ*U+(r:ℝ)*Λ*(A+1)+2)*L) :=
        (add_le_add) hn' (mul_le_mul_of_nonneg_left hMax hm₀)
      _ = Λ*(N*Y) + (Λ*U+(r:ℝ)*Λ*(A+1)+2)*((m : ℝ)*L) := by ring
      _ ≤ Λ*(N*Y) + (Λ*U+(r:ℝ)*Λ*(A+1)+2)*Y :=
        (add_le_add) le_rfl (mul_le_mul_of_nonneg_left hMul hr)
      _ = _ := by ring
  have hzSet : z ∈ mainSourceSet (fun j : J => π j) s.box m T :=
    main_funded_crossing_upper_source π i s ret θ m n z hz
  have hs' (j : J) : |(z j : ℝ)| ≤ C*Y := by
    have h := main_source_uniform_linear_cap (fun j : J => π j) s.box m T hℓ hΛ
      hy.le hD hE (fun j => ⟨(hπ j).1,(hπ j).2.1⟩) hTime hFloor hzSet j
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hy.le
    dsimp only [C, initialOrdinaryCoefficient, D]
    have hr : (Fintype.card J : ℝ)*Λ*E ≤ (r : ℝ)*Λ*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard hΛ) hE
    have hv := div_le_div_of_nonneg_right (add_le_add (le_refl D) hr) hℓ.le
    change E + (D + (Fintype.card J : ℝ)*Λ*E)/ℓ ≤ N + (E + (D + (r : ℝ)*Λ*E)/ℓ)
    linarith only [hv,hN]
  have hC : 0 ≤ C := by dsimp [C,initialOrdinaryCoefficient,U]; positivity
  refine ⟨fun j => ?_,fun j => ?_⟩
  · have h₁ : |z j| ≤ ⌈C*Y⌉ := by exact_mod_cast (hs' j).trans (Int.le_ceil _)
    have h₂ : 1 ≤ m := by omega
    have h₃ : (0 : ℤ) ≤ ⌈C*Y⌉ := Int.ceil_nonneg (mul_nonneg hC hy.le)
    exact h₁.trans (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left h₂ h₃))
  · apply mem_forcingInitialOrdinaryCap
    by_cases hji : j = i
    · subst j
      rw [main_signed_ordinary_lift_own, Int.cast_neg, abs_neg]
      exact hn.trans (mul_le_mul_of_nonneg_right
        (by dsimp [C,initialOrdinaryCoefficient]; exact le_add_of_nonneg_right (by positivity)) hy.le)
    · let j' : J := ⟨j,hji⟩
      change |(mainSignedOrdinaryLift i z n (j' : Fin r) : ℝ)| ≤ C*Y
      rw [main_signed_ordinary_lift_source i z n j']
      exact hs' j'

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module MainFilterInitialArithmeticMagnitude. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The original crossing coefficients fit a common intrinsic root magnitude. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

theorem eventually_main_initial_arithmetic_magnitude
    {r : ℕ} {P : Finset ℕ} (p : Fin r ≃ P) (ref : Fin r) (hP : ∀ q ∈ P, q.Prime)
    {A Q : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hπ : ∀ i, (mainRowPeriods (fun k => (p k : ℕ)) i)⁻¹ ≤ Q)
    (hLog : ∀ i, mainRowPeriods (fun k => (p k : ℕ)) i ≤ Q) (bands : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (γ ε c₀ a₀ ν b : ℝ),
      0 ≤ ε → 0 ≤ 1 - ε → Y ^ (-c₀) ≤ Y ^ (1 - ε) →
      mainRowBandExponent γ ε bands = 1 - ε →
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
        (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands) i a,
        a ∈ G.initialTerms i →
        (∀ j, |Real.log (p j : ℕ)| ≤ Y ^ (4 : ℝ)) ∧
        (∀ j, |((G.returns i a.2.1).source j : ℝ)| ≤ Y ^ (4 : ℝ)) ∧
        |((G.returns i a.2.1).clock i : ℝ)| ≤ Y ^ (4 : ℝ) ∧
        |(G.initialTermLogOffset i a : ℝ)| ≤ Y ^ (4 : ℝ) ∧
        (∀ j, |(((mainFundedChartBox a.2.1) j).lower : ℝ)| ≤ Y ^ (4 : ℝ)) ∧
        ∀ j u, ((mainFundedChartBox a.2.1) j).upper = some u → |(u : ℝ)| ≤ Y ^ (4 : ℝ) := by
  classical
  let Coffset : ℝ := 4 * (r * mainPrimeRosterBound r bands : ℕ) * Q
  let Cbox : ℝ := (r : ℝ) * ((bands : ℝ) + 1) * (A + 1)
  let C := max Q (max (A + 1) (max (2 * Q) (max Coffset Cbox)))
  have hAtTop : ∀ᶠ Y : ℝ in atTop, C ≤ Y ^ (3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)).eventually (eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hAtTop] with Y hY hC
  intro γ ε c₀ a₀ ν b hε hε₁ hHigh hTop W G i a ha
  let L := Y ^ (1 - ε)
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hL : 1 ≤ L := Real.one_le_rpow hY hε₁
  have hLY : L ≤ Y := by
    rw [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hε])
  have hcap {D : ℝ} (hDC : D ≤ C) : D * L ≤ Y ^ (4 : ℝ) := by
    calc
      D * L ≤ Y ^ (3 : ℝ) * Y :=
        mul_le_mul (hDC.trans hC) hLY (zero_le_one.trans hL) (Real.rpow_nonneg hYp.le _)
      _ = Y ^ (4 : ℝ) := by rw [← Real.rpow_add_one hYp.ne']; norm_num
  have hQcap : Q ≤ C := le_max_left _ _
  have hAcap : A + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hClockCap : 2 * Q ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hOffsetCap : Coffset ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hBoxCap : Cbox ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let period := mainRowPeriods (fun k => (p k : ℕ))
  have hπp (j : Fin r) : 0 < period j :=
    Real.log_pos (by exact_mod_cast (hP _ (p j).property).one_lt)
  have hStep : (mainFundedBandCap A Y γ ε bands : ℝ) ≤ (A + 1) * L := by
    unfold mainFundedBandCap
    rw [hTop]
    have h := (Int.ceil_lt_add_one (A * L)).le
    change (⌈A * L⌉ : ℝ) ≤ _
    nlinarith only [h, hL]
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hCard : (Fintype.card (MainComplement (Fin r) i) : ℝ) ≤ r := by
    exact_mod_cast (show Fintype.card (MainComplement (Fin r) i) ≤ r by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun x : MainComplement (Fin r) i => (x : Fin r)) Subtype.coe_injective)
  have hB (j : MainComplement (Fin r) i) :=
    mainRowChart_endpoints_common_bound a.2.1 (by positivity : 0 ≤ (A+1)*L) hStep j
  have hBB :
      ((Fintype.card (MainComplement (Fin r) i) * (bands + 1) : ℕ) : ℝ) * ((A+1)*L) ≤ Y ^ (4 : ℝ) := by
    calc
      _ ≤ Cbox * L := by
        push_cast
        dsimp only [Cbox]
        rw [show (r : ℝ) * (bands + 1) * (A + 1) * L =
          (r : ℝ) * ((bands + 1) * ((A + 1) * L)) by ring, mul_assoc]
        exact mul_le_mul_of_nonneg_right hCard (by positivity)
      _ ≤ _ := hcap hBoxCap
  have hRet := (G.returns_valid i a.2.1).1
  have hE : |((G.returns i a.2.1).clock i : ℝ)| ≤ (2 * Q) * L := by
    let z := (G.returns i a.2.1).clock
    have hz := (main_row_return_coordinate_time period ref z hRet.referenceTime hRet.upperPhase i).trans
      (show L + Y ^ (-c₀) ≤ 2 * L by linarith only [hHigh])
    rw [abs_mul, abs_of_pos (hπp i)] at hz
    calc
      _ ≤ (2 * L) * (period i)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ (hπp i)).mpr (by simpa only [mul_comm] using hz)
      _ ≤ (2 * L) * Q := mul_le_mul_of_nonneg_left (hπ i) (by positivity)
      _ = _ := by ring
  refine ⟨fun j => ?_, fun j => ?_, hE.trans (hcap hClockCap),
    (G.initialTermLogOffset_abs_le hP hπ hHigh hYp hQ i a ha).trans (hcap hOffsetCap),
    fun j => (hB j).1.trans hBB, fun j u hu => ?_⟩
  · change |period j| ≤ _
    rw [abs_of_pos (hπp j)]
    exact (hLog j).trans ((le_mul_of_one_le_right hQ hL).trans (hcap hQcap))
  · have hD : |((G.returns i a.2.1).source j : ℝ)| ≤ (mainFundedBandCap A Y γ ε bands : ℝ) := by
      exact_mod_cast hRet.stepCap j
    exact (hD.trans hStep).trans (hcap hAcap)
  · exact ((hB j).2 u (by simp [hu])).trans hBB

end
end Erdos269Proof

end

/- Inlined local module SourceStageAdaptiveTrace. -/
section


/-! Each source step chooses its shared clock vectors from the current multirow roster. -/

namespace Erdos269Proof

structure SourceStageAdaptiveState (R X : Type*) where
  roster : R → RecursiveSourceRoster X
  outer : Set X
  guard : X → ℤ → Prop
  allGuards : X → ℤ → Prop

structure SourceStageAdaptiveLink {R X ι : Type*} (old : SourceStageAdaptiveState R X)
    (M U arity : ℕ) (A H A' H' ampCap stepCap : ℤ) where
  roster : R → RecursiveSourceRoster X
  outer : Set X
  guard : X → ℤ → Prop
  amplifier : ℤ
  slots : Finset ι
  clock : ι → R → ℤ
  outer_subset : outer ⊆ old.outer
  amplifier_bounds : 0 < amplifier ∧ amplifier ≤ ampCap
  clock_bounds : ∀ j ∈ slots, ∀ row, -stepCap ≤ clock j row ∧ clock j row < 0
  length_bound : ∀ row, (roster row).length ≤ (old.roster row).length * arity
  rank_drop : ∀ (row : R) (c : ℤ) (k : ℕ) (chart : SourceStageRawChart X k), (c, .continued k chart) ∈ roster row →
    ∃ (c₀ : ℤ) (k₀ : ℕ) (prior : SourceStageRawChart X k₀), (c₀, .continued k₀ prior) ∈ old.roster row ∧ k < k₀
  forecast_prepend : ∀ row S, S ⊆ slots → ∀ x h m,
    sourceStageForecastDomain outer M U A' H' x h m →
    sourceStageForecastDomain old.outer M U A H x
      (h + m * sourceStageOffset (fun j => clock j row) S) (amplifier * m)
  exact_count : ∀ row x h m, sourceStageForecastDomain outer M U A' H' x h m →
    guard x m → old.allGuards x (amplifier * m) →
    sourceStagePacketSum slots (fun S => recursiveSourceRosterCount (old.roster row) x
      (h + m * sourceStageOffset (fun j => clock j row) S) (amplifier * m)) =
      recursiveSourceRosterCount (roster row) x h m

def SourceStageAdaptiveLink.next {R X ι : Type*} {old : SourceStageAdaptiveState R X}
    {M U arity : ℕ} {A H A' H' ampCap stepCap : ℤ}
    (link : SourceStageAdaptiveLink (ι := ι) old M U arity A H A' H' ampCap stepCap) :
    SourceStageAdaptiveState R X :=
  ⟨link.roster, link.outer, link.guard, fun x m => link.guard x m ∧ old.allGuards x (link.amplifier * m)⟩

structure SourceStageRealizedTrace (R X ι : Type*) (steps M U arity : ℕ)
    (scaleCap shiftCap ampCap stepCap : ℕ → ℤ) where
  level : ℕ → SourceStageAdaptiveState R X
  link : (i : Fin steps) → SourceStageAdaptiveLink (ι := ι) (level i) M U arity
    (scaleCap i) (shiftCap i) (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i)
  advance : ∀ i : Fin steps, level (i.val + 1) = (link i).next

theorem exists_sourceStage_realized_trace {R X ι : Type*}
    (steps M U arity : ℕ) (scaleCap shiftCap ampCap stepCap : ℕ → ℤ)
    (initial : SourceStageAdaptiveState R X) (valid : ℕ → SourceStageAdaptiveState R X → Prop)
    (certify : ∀ (i : Fin steps) (old : SourceStageAdaptiveState R X),
      SourceStageAdaptiveLink (ι := ι) old M U arity
        (scaleCap i) (shiftCap i) (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i) → Prop)
    (hinit : valid 0 initial)
    (prepare : ∀ (i : Fin steps) (old : SourceStageAdaptiveState R X), valid i old →
      ∃ link : SourceStageAdaptiveLink (ι := ι) old M U arity
        (scaleCap i) (shiftCap i) (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i),
        valid (i.val + 1) link.next ∧ certify i old link) :
    ∃ trace : SourceStageRealizedTrace R X ι steps M U arity scaleCap shiftCap ampCap stepCap,
      trace.level 0 = initial ∧ (∀ i ≤ steps, valid i (trace.level i)) ∧
        ∀ i : Fin steps, certify i (trace.level i) (trace.link i) := by
  classical
  let select (i : Fin steps) (old : SourceStageAdaptiveState R X) (hv : valid i old) :=
    (prepare i old hv).choose
  have hselect (i : Fin steps) (old : SourceStageAdaptiveState R X) (hv : valid i old) :
      valid (i.val + 1) (select i old hv).next := (prepare i old hv).choose_spec.1
  let state (i : ℕ) := {s : SourceStageAdaptiveState R X // i ≤ steps → valid i s}
  let path : (i : ℕ) → state i := Nat.rec ⟨initial, fun _ => hinit⟩ (fun i old =>
    if hi : i < steps then
      let j : Fin steps := ⟨i, hi⟩
      let hv := old.2 hi.le
      ⟨(select j old.1 hv).next, fun _ => hselect j old.1 hv⟩
    else
      ⟨old.1, fun h => (hi (Nat.lt_of_succ_le h)).elim⟩)
  let link (i : Fin steps) := select i (path i).1 ((path i).2 i.isLt.le)
  have hadvance (i : Fin steps) : (path (i.val + 1)).1 = (link i).next := by
    dsimp only [path, link]
    rw [dite_eq_left i.isLt]
  refine ⟨⟨fun i => (path i).1, link, hadvance⟩, rfl, (fun i hi => (path i).2 hi), ?_⟩
  intro i
  exact (prepare i (path i).1 ((path i).2 i.isLt.le)).choose_spec.2

end Erdos269Proof


end

/- Inlined local module SourceStageLiveOccurrence. -/
section


/-! Every continued term is identified by its actual row and its position in the incoming roster. -/
namespace Erdos269Proof

open scoped BigOperators

abbrev SourceStageLiveOccurrence {R X : Type*} (old : SourceStageAdaptiveState R X) :=
  {p : Σ row : R, Fin (old.roster row).length // ¬ ((old.roster p.1).get p.2).2.continuedRanksBelow 0}

noncomputable abbrev SourceStageLiveOccurrence.fintype {R X : Type*} [Fintype R]
    (old : SourceStageAdaptiveState R X) :
    Fintype (SourceStageLiveOccurrence old) := by
  classical
  unfold SourceStageLiveOccurrence
  infer_instance

namespace SourceStageLiveOccurrence

variable {R X : Type*} {old : SourceStageAdaptiveState R X}

def row (e : SourceStageLiveOccurrence old) : R := e.val.1

def term (e : SourceStageLiveOccurrence old) : ℤ × RecursiveSourceChart X :=
  (old.roster e.row).get e.val.2

theorem term_mem (e : SourceStageLiveOccurrence old) : e.term ∈ old.roster e.row :=
  List.get_mem _ _

private def continued (e : SourceStageLiveOccurrence old) :
    {t : (Σ k : ℕ, SourceStageRawChart X k) // e.term.2 = .continued t.1 t.2} := by
  cases h : e.term.2 with
  | continued k chart => exact ⟨⟨k, chart⟩, rfl⟩
  | terminal k small chart =>
    have hbad : ¬ e.term.2.continuedRanksBelow 0 := e.property
    exact (hbad (h.symm ▸ trivial)).elim
  | deferred k chart =>
    have hbad : ¬ e.term.2.continuedRanksBelow 0 := e.property
    exact (hbad (h.symm ▸ trivial)).elim

def rank (e : SourceStageLiveOccurrence old) : ℕ := e.continued.val.1

def chart (e : SourceStageLiveOccurrence old) : SourceStageRawChart X e.rank := e.continued.val.2

theorem term_continued (e : SourceStageLiveOccurrence old) : e.term.2 = .continued e.rank e.chart :=
  e.continued.property

theorem continued_mem (e : SourceStageLiveOccurrence old) :
    (e.term.1, .continued e.rank e.chart) ∈ old.roster e.row := by
  rw [← e.term_continued]
  exact e.term_mem

theorem exists_of_continued_mem (row : R) (c : ℤ) (k : ℕ) (chart : SourceStageRawChart X k)
    (hm : (c, .continued k chart) ∈ old.roster row) :
    ∃ e : SourceStageLiveOccurrence old, e.row = row ∧ e.term = (c, .continued k chart) := by
  obtain ⟨pos, hp⟩ := List.mem_iff_get.mp hm
  have ha : ¬ ((old.roster row).get pos).2.continuedRanksBelow 0 := by
    rw [hp]
    exact Nat.not_lt_zero _
  exact ⟨⟨⟨row, pos⟩, ha⟩, rfl, hp⟩

theorem card_le [Fintype R] (old : SourceStageAdaptiveState R X) :
    @Fintype.card (SourceStageLiveOccurrence old) (SourceStageLiveOccurrence.fintype old) ≤
      ∑ row : R, (old.roster row).length := by
  classical
  letI := SourceStageLiveOccurrence.fintype old
  have h := Fintype.card_le_of_injective
    (f := fun e : SourceStageLiveOccurrence old => e.val) Subtype.val_injective
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

end SourceStageLiveOccurrence

end Erdos269Proof

end

/- Inlined local module ClockHeight. -/
section



/-! A modulus-uniform height bound for the joint source clock. -/

namespace Erdos269Proof

open Filter

theorem clock_precision_factor_bound {Y η B q a b : ℝ}
    (hY : 1 ≤ Y) (hη : 0 ≤ η) (hB : 1 ≤ B) (hq : 1 ≤ q)
    (ha : a ≤ B) (hb : b ≤ B) :
    max a (q * b / Y ^ (-η)) + 1 ≤ (B + 1) * q * Y ^ η := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hpower : 1 ≤ Y ^ η := Real.one_le_rpow hY hη
  have hqpower : 1 ≤ q * Y ^ η := one_le_mul_of_one_le_of_one_le hq hpower
  have hrewrite : q * b / Y ^ (-η) = q * b * Y ^ η := by
    rw [Real.rpow_neg hY0.le, div_inv_eq_mul]
  have hfirst : a ≤ B * (q * Y ^ η) := by
    exact ha.trans (le_mul_of_one_le_right (by linarith) hqpower)
  have hsecond : q * b / Y ^ (-η) ≤ B * (q * Y ^ η) := by
    rw [hrewrite]
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ q * Y ^ η by positivity)]
  have hmax := max_le hfirst hsecond
  nlinarith

theorem clock_height_product_bound {r k : ℕ} (reference : Fin r)
    (period : Fin r → ℝ) (hperiodPos : ∀ i, 0 < period i) {Y η B : ℝ} {Q : ℕ}
    (hY : 1 ≤ Y) (hη : 0 ≤ η) (hB : 1 ≤ B) (hQ : 0 < Q)
    (hratio : ∀ i, period i / period reference ≤ B)
    (hperiod : ∀ i, period i ≤ B) :
    (Q : ℝ) *
        (∏ i ∈ Finset.univ.erase reference,
          (max (period i / period reference) ((Q : ℝ) * period i / Y ^ (-η)) + 1)) *
        (2 * Y ^ (4 * η)) ^ k ≤
      (B + 1) ^ (r - 1) * 2 ^ k * (Q : ℝ) ^ r *
        Y ^ ((((r - 1 : ℕ) : ℝ) + 4 * k) * η) := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hcard : (Finset.univ.erase reference).card = r - 1 := by simp
  have hproduct :
      (∏ i ∈ Finset.univ.erase reference,
        (max (period i / period reference) ((Q : ℝ) * period i / Y ^ (-η)) + 1)) ≤
      ((B + 1) * Q * Y ^ η) ^ (r - 1) := by
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro i hi
      have hp : 0 ≤ (Q : ℝ) * period i / Y ^ (-η) := by
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hperiodPos i).le)
          (Real.rpow_pos_of_pos hY0 _).le
      linarith [le_max_right (period i / period reference)
        ((Q : ℝ) * period i / Y ^ (-η))]
    · intro i hi
      exact clock_precision_factor_bound hY hη hB hQ1 (hratio i) (hperiod i)
  have hQpower : (Q : ℝ) * (Q : ℝ) ^ (r - 1) = (Q : ℝ) ^ r := by
    rw [← pow_succ']
    congr 1
    have := reference.isLt
    omega
  calc
    _ ≤ (Q : ℝ) * (((B + 1) * Q * Y ^ η) ^ (r - 1)) *
        (2 * Y ^ (4 * η)) ^ k := by
      gcongr
    _ = (B + 1) ^ (r - 1) * 2 ^ k *
        ((Q : ℝ) * (Q : ℝ) ^ (r - 1)) *
        ((Y ^ η) ^ (r - 1) * (Y ^ (4 * η)) ^ k) := by
      simp only [mul_pow]
      ring
    _ = (B + 1) ^ (r - 1) * 2 ^ k * (Q : ℝ) ^ r *
        Y ^ ((((r - 1 : ℕ) : ℝ) + 4 * k) * η) := by
      rw [hQpower, ← Real.rpow_mul_natCast hY0.le,
        ← Real.rpow_mul_natCast hY0.le, ← Real.rpow_add hY0]
      congr 2
      ring

theorem eventually_exists_uniform_source_clock {r : ℕ} {κ ι : Type*} [Fintype κ]
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    {η s : ℝ} (hη : 0 < η) (hs : s < η / 20)
    (hdimension : Fintype.card κ ≤ r) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (Q : ℕ), 0 < Q →
      ∀ (rows : ι → κ → ℝ) (coefficient : κ → ℝ) (width : ι → ℝ),
        (∀ i, 0 < width i) → (∀ i j, |rows i j| ≤ width i * Y ^ η) →
        ∃ clock : Fin r → ℤ, ∃ reindex : κ → ℤ,
          (∀ i, clock i < 0) ∧ (∀ i, (Q : ℤ) ∣ clock i) ∧
          (∀ i, |period i * clock i - period reference * clock reference| < Y ^ (-η)) ∧
          ((-clock reference : ℤ) : ℝ) ≤ (Q : ℝ) ^ r * Y ^ ((5 * r + 1) * η) ∧
          ∀ m : ℝ, 0 ≤ m → m ≤ Y ^ s → ∀ i,
            |m * ((clock reference : ℝ) * (∑ j, coefficient j * rows i j) -
              ∑ j, (reindex j : ℝ) * rows i j)| < width i * Y ^ (-2 * η) := by
  obtain ⟨B₀, hB₀⟩ := (Set.finite_range
    (fun i : Fin r => max (period i / period reference) (period i))).bddAbove
  let B := max 1 B₀
  have hB : 1 ≤ B := le_max_left _ _
  have hratio (i : Fin r) : period i / period reference ≤ B := by
    exact (le_max_left _ _).trans
      ((hB₀ (Set.mem_range_self i)).trans (le_max_right _ _))
  have hperiodBound (i : Fin r) : period i ≤ B := by
    exact (le_max_right _ _).trans
      ((hB₀ (Set.mem_range_self i)).trans (le_max_right _ _))
  let C : ℝ := (B + 1) ^ (r - 1) * 2 ^ Fintype.card κ
  have hconstant : ∀ᶠ Y : ℝ in atTop, C ≤ Y ^ η :=
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop C)
  have hcard : ∀ᶠ Y : ℝ in atTop, (Fintype.card κ : ℝ) ≤ Y ^ (η / 2) :=
    (tendsto_rpow_atTop (half_pos hη)).eventually
      (eventually_ge_atTop (Fintype.card κ : ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hconstant, hcard] with Y hY hC hcardY
  intro Q hQ rows coefficient width hwidth hrows
  have hY0 : 0 < Y := zero_lt_one.trans hY
  obtain ⟨clock, reindex, hnegative, hdiv, hphysical, hheight, herror⟩ :=
    exists_uniform_source_clock_with_tolerance reference period hperiod hQ
      (fun _ => Y ^ (-η)) (fun _ => Real.rpow_pos_of_pos hY0 _)
      hY hη hs hcardY rows coefficient width hwidth hrows
  refine ⟨clock, reindex, hnegative, hdiv, hphysical, ?_, herror⟩
  have hbound := clock_height_product_bound (k := Fintype.card κ) reference period hperiod
    hY.le hη.le hB hQ hratio hperiodBound
  have hsmall : (((r - 1 : ℕ) : ℝ) + 4 * Fintype.card κ) * η ≤ 5 * r * η := by
    have hr : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
    have hk : (Fintype.card κ : ℝ) ≤ r := by exact_mod_cast hdimension
    nlinarith
  have hpowers := Real.rpow_le_rpow_of_exponent_le hY.le hsmall
  apply hheight.trans (hbound.trans _)
  change C * (Q : ℝ) ^ r * Y ^ ((((r - 1 : ℕ) : ℝ) + 4 * Fintype.card κ) * η) ≤ _
  calc
    _ ≤ Y ^ η * (Q : ℝ) ^ r * Y ^ (5 * r * η) := by gcongr
    _ = (Q : ℝ) ^ r * (Y ^ η * Y ^ (5 * r * η)) := by ring
    _ = (Q : ℝ) ^ r * Y ^ ((5 * r + 1) * η) := by
      rw [← Real.rpow_add hY0]
      congr 2
      ring

end Erdos269Proof

end

/- Inlined local module SourcePeriodProduct. -/
section



/-! One bounded modulus preserves all inherited rational source masks. -/

namespace Erdos269Proof

theorem source_period_product {ι κ X : Type*} [Fintype ι]
    (period : ι → ℕ) (hperiod : ∀ i, 0 < period i)
    (base : ι → X → κ → ℚ) (slope scale : ι → κ → ℚ)
    (hden : ∀ i j, (slope i j).den ∣ period i) :
    0 < ∏ i, period i ∧
      ∀ (x : X) (h m e : ℤ), ((∏ i, period i : ℕ) : ℤ) ∣ e →
        ∀ i, integralRationalVector (base i x + (h + m * e) • slope i + m • scale i) ↔
          integralRationalVector (base i x + h • slope i + m • scale i) := by
  classical
  refine ⟨Finset.prod_pos (fun i hi => hperiod i), ?_⟩
  intro x h m e hdiv i
  apply rational_source_mask_periodic (base i) (slope i) (scale i) x h m e
    ((∏ j, period j : ℕ) : ℤ) hdiv
  intro j
  have hdvd : (slope i j).den ∣ ∏ k, period k :=
    (hden i j).trans (Finset.dvd_prod_of_mem period (Finset.mem_univ i))
  exact_mod_cast hdvd

theorem source_period_product_height {ι : Type*} [Fintype ι] {r : ℕ}
    (hcard : Fintype.card ι ≤ r + 1) (period : ι → ℕ)
    {Y p : ℝ} (hY : 1 ≤ Y) (hp : 0 ≤ p)
    (hperiod : ∀ i, (period i : ℝ) ≤ Y ^ p) :
    ((∏ i, period i : ℕ) : ℝ) ≤ Y ^ (((r : ℝ) + 1) * p) := by
  have hpower : 1 ≤ Y ^ p := Real.one_le_rpow hY hp
  calc
    _ = ∏ i, (period i : ℝ) := by push_cast; rfl
    _ ≤ ∏ _i : ι, Y ^ p := Finset.prod_le_prod₀ (fun i hi => Nat.cast_nonneg _) (fun i hi => hperiod i)
    _ = (Y ^ p) ^ Fintype.card ι := by simp
    _ ≤ (Y ^ p) ^ (r + 1) := pow_le_pow_right₀ hpower hcard
    _ = Y ^ (((r : ℝ) + 1) * p) := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hY)]
      push_cast
      congr 1
      ring

theorem source_clock_height_from_periods {ι : Type*} [Fintype ι] {r : ℕ}
    (hcard : Fintype.card ι ≤ r + 1) (period : ι → ℕ)
    {Y p η height : ℝ} (hY : 1 ≤ Y) (hp : 0 ≤ p)
    (hperiod : ∀ i, (period i : ℝ) ≤ Y ^ p)
    (hheight : height ≤ ((∏ i, period i : ℕ) : ℝ) ^ r * Y ^ ((5 * r + 1) * η)) :
    height ≤ Y ^ ((r : ℝ) * ((r : ℝ) + 1) * p + (5 * r + 1) * η) := by
  have hprod := source_period_product_height hcard period hY hp hperiod
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  calc
    height ≤ ((∏ i, period i : ℕ) : ℝ) ^ r * Y ^ ((5 * r + 1) * η) := hheight
    _ ≤ (Y ^ (((r : ℝ) + 1) * p)) ^ r * Y ^ ((5 * r + 1) * η) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hprod r) (by positivity)
    _ = Y ^ ((((r : ℝ) + 1) * p) * r + (5 * r + 1) * η) := by
      rw [← Real.rpow_mul_natCast hY0.le, ← Real.rpow_add hY0]
    _ = _ := by congr 1; ring

end Erdos269Proof

end

/- Inlined local module SourceStageClock. -/
section





/-! The arithmetic floor and clock estimates for a fixed nominal-width tuple. -/

namespace Erdos269Proof

open Filter

noncomputable def sourceStageWidth (Y η floor : ℝ) (b : ℕ) : ℝ :=
  Y ^ (floor + η * (b : ℝ))

theorem sourceStageWidth_positive {Y η floor : ℝ} (hY : 0 < Y) (b : ℕ) :
    0 < sourceStageWidth Y η floor b :=
  Real.rpow_pos_of_pos hY _

theorem sourceStageWidth_drop {Y η floor : ℝ} (hY : 1 ≤ Y) (hη : 0 ≤ η)
    {b : ℕ} (hb : 0 < b) :
    sourceStageWidth Y η floor b * Y ^ (-2 * η) ≤ sourceStageWidth Y η floor (b - 1) := by
  unfold sourceStageWidth
  rw [← Real.rpow_add (zero_lt_one.trans_le hY)]
  apply Real.rpow_le_rpow_of_exponent_le hY
  rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  linarith

def SourceStageShort {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (Y η : ℝ) (W : Fin n → ℝ) : Prop :=
  ∃ vectors : Fin k → (Fin k → ℤ), ∃ basis : Module.Basis (Fin k) ℝ (Fin k → ℝ),
    (∀ j, basis j = integerVectorCast (Fin k) (vectors j)) ∧
    ∀ i j, |R.row i (basis j)| ≤ W i * Y ^ η

theorem eventually_sourceStage_bottom {X : Type*} {k n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ (R : SourceStageRows X k n) (H D W η L : ℝ)
      (width : Fin n → ℝ) (active : Fin k → Fin n),
      Y ^ (-D) ≤ |(sourceActiveMatrix R.row active).det| →
      (∀ i j, |sourceActiveMatrix R.row active i j| ≤ Y ^ H) →
      (∀ i, width (active i) ≤ Y ^ W) →
      (∀ i, R.row i ≠ 0) →
      (∀ i (z : Fin k → ℤ),
        (∀ j, |(z j : ℝ)| ≤ Y ^ (max H (W + η) * k + D + ε)) →
        R.row i (integerVectorCast (Fin k) z) ≠ 0 →
        Y ^ (-L) ≤ |R.row i (integerVectorCast (Fin k) z)|) →
      SourceStageShort R Y η width →
      ∀ i, Y ^ (-L) ≤ width i * Y ^ η := by
  filter_upwards [eventually_source_bottom_excludes_short_basis k n hε] with Y hY
  intro R H D W η L width active hdet hmatrix hcap hnonzero hsep hshort i
  by_contra! hsmall
  exact hY H D W η L R.row width active i hdet hmatrix hcap (hnonzero i) (hsep i)
    hsmall hshort

theorem eventually_sourceStage_clock {X : Type*} {r k n : ℕ}
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    {η s : ℝ} (hη : 0 < η) (hs : s < η / 20) (hkr : k ≤ r) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (R : SourceStageRows X k n) (Q : ℕ), 0 < Q →
      ∀ (source : Fin k → ℝ), (∀ i, R.own i = R.row i source) →
      ∀ width : Fin n → ℝ, (∀ i, 0 < width i) → SourceStageShort R Y η width →
      ∃ clock : Fin r → ℤ, ∃ d : Fin k → ℤ,
        (∀ i, clock i < 0) ∧ (∀ i, (Q : ℤ) ∣ clock i) ∧
        (∀ i, |period i * clock i - period reference * clock reference| < Y ^ (-η)) ∧
        ((-clock reference : ℤ) : ℝ) ≤ (Q : ℝ) ^ r * Y ^ ((5 * r + 1) * η) ∧
        ∀ (m : ℤ), 0 ≤ m → (m : ℝ) ≤ Y ^ s → ∀ i,
          |(m : ℝ) * R.increment (clock reference) d i| < width i * Y ^ (-2 * η) := by
  have hcard : Fintype.card (Fin k) ≤ r := by simpa using hkr
  filter_upwards [eventually_exists_uniform_source_clock (κ := Fin k) (ι := Fin n)
    reference period hperiod hη hs hcard] with Y hY
  intro R Q hQ source hsource width hw ⟨vectors, basis, hbasis, hrows⟩
  have hmatrix (i : Fin n) (j : Fin k) :
      |R.row i (fun l => (vectors j l : ℝ))| ≤ width i * Y ^ η := by
    simpa only [hbasis j, integerVectorCast_apply] using hrows i j
  obtain ⟨clock, coefficient, hn, hdiv, hp, hheight, herror⟩ :=
    hY Q hQ (fun i j => R.row i (fun l => (vectors j l : ℝ)))
      (fun j => basis.repr source j) width hw hmatrix
  let d : Fin k → ℤ := fun l => ∑ j, coefficient j * vectors j l
  refine ⟨clock, d, hn, hdiv, hp, hheight, ?_⟩
  intro m hm hcap i
  unfold SourceStageRows.increment
  rw [hsource i, source_row_basis_expansion vectors basis hbasis source (R.row i)]
  have hd := integer_source_reindex_row vectors coefficient (R.row i)
  change R.row i (fun j => (d j : ℝ)) = _ at hd
  rw [hd, mul_comm (∑ j, basis.repr source j * R.row i (fun l => (vectors j l : ℝ)))]
  exact herror m (by exact_mod_cast hm) hcap i

theorem sourceStage_backward_label_bounds {J ι : Type*}
    (suffix : Finset J) (chosen : J → Finset ι)
    (clock : J → ι → ℤ) (multiplier clockHeight : J → ℤ)
    (u U : ℤ) (hshort : -U ≤ u ∧ u ≤ -1)
    (hm : ∀ j ∈ suffix, 0 ≤ multiplier j)
    (hclock : ∀ j ∈ suffix, ∀ a ∈ chosen j, -clockHeight j ≤ clock j a ∧ clock j a ≤ 0) :
    -(U + ∑ j ∈ suffix, multiplier j * ((chosen j).card : ℤ) * clockHeight j) ≤
      u + ∑ j ∈ suffix, multiplier j * ∑ a ∈ chosen j, clock j a ∧
      u + ∑ j ∈ suffix, multiplier j * ∑ a ∈ chosen j, clock j a ≤ -1 := by
  have hupper : ∀ j ∈ suffix, multiplier j * ∑ a ∈ chosen j, clock j a ≤ 0 := by
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos (hm j hj)
      (Finset.sum_nonpos (fun a ha => (hclock j hj a ha).2))
  have hlower : ∀ j ∈ suffix, -(multiplier j * ((chosen j).card : ℤ) * clockHeight j) ≤
      multiplier j * ∑ a ∈ chosen j, clock j a := by
    intro j hj
    have hsum : (∑ _a ∈ chosen j, -clockHeight j) ≤ ∑ a ∈ chosen j, clock j a :=
      Finset.sum_le_sum (fun a ha => (hclock j hj a ha).1)
    have hmul := mul_le_mul_of_nonneg_left hsum (hm j hj)
    simpa [mul_assoc] using hmul
  have hsumLower := Finset.sum_le_sum hlower
  rw [Finset.sum_neg_distrib] at hsumLower
  have hsumUpper := Finset.sum_nonpos hupper
  constructor <;> linarith [hshort.1, hshort.2]

theorem sourceStage_width_tuple_card (n bands : ℕ) :
    Fintype.card (Fin n → Fin (bands + 1)) = (bands + 1) ^ n := by
  simp

theorem sourceStage_clock_height_budget {J : Type*} [Fintype J] {r : ℕ}
    (hcard : Fintype.card J ≤ r + 1) (period : J → ℕ)
    {Y p η b height : ℝ} (hY : 1 ≤ Y) (hp : 0 ≤ p)
    (hperiod : ∀ i, (period i : ℝ) ≤ Y ^ p)
    (hheight : height ≤ ((∏ i, period i : ℕ) : ℝ) ^ r * Y ^ ((5 * r + 1) * η))
    (hbudget : (r : ℝ) * ((r : ℝ) + 1) * p + (5 * r + 1) * η ≤ b) :
    height ≤ Y ^ b :=
  (source_clock_height_from_periods hcard period hY hp hperiod hheight).trans
    (Real.rpow_le_rpow_of_exponent_le hY hbudget)

end Erdos269Proof

end

/- Inlined local module SourceStagePreclockGrid. -/
section


/-! A finite nominal width grid is fixed from the exponent bounds before the clock slots are chosen. -/

namespace Erdos269Proof

open Filter

theorem sourceStage_width_grid_bottom {Y η L : ℝ} (hY : 1 < Y) (hη : 0 < η) :
    sourceStageWidth Y η (-L - 2 * η) 0 * Y ^ η < Y ^ (-L) := by
  unfold sourceStageWidth
  rw [← Real.rpow_add (zero_lt_one.trans hY)]
  apply Real.rpow_lt_rpow_of_exponent_lt hY
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith

theorem sourceStage_width_grid_top {η L W : ℝ} (hη : 0 < η) :
    ∃ bands : ℕ, ∀ Y : ℝ, 1 ≤ Y → Y ^ W ≤ sourceStageWidth Y η (-L - 2 * η) bands := by
  obtain ⟨bands, hbands⟩ := exists_nat_gt ((W - (-L - 2 * η)) / η)
  have hW := (div_lt_iff₀ hη).mp hbands
  refine ⟨bands, fun Y hY => ?_⟩
  unfold sourceStageWidth
  exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)

theorem sourceStage_width_grid_short_above_bottom {n : ℕ} {Y η L : ℝ} (hY : 1 < Y) (hη : 0 < η)
    (tuple : Fin n → ℕ)
    (hshort : ∀ j, Y ^ (-L) ≤ sourceStageWidth Y η (-L - 2 * η) (tuple j) * Y ^ η) :
    ∀ j, 0 < tuple j := by
  intro j
  by_contra! hj
  have hzero : tuple j = 0 := Nat.le_zero.mp hj
  exact (not_le_of_gt (sourceStage_width_grid_bottom hY hη)) (hzero ▸ hshort j)

theorem sourceStage_width_grid_place {J : Type*} {η L W : ℝ} (hη : 0 < η)
    (cap : ℝ → J → ℝ) (hcap : ∀ Y : ℝ, 1 ≤ Y → ∀ j, cap Y j ≤ Y ^ W) :
    ∃ bands : ℕ, ∀ Y : ℝ, 1 ≤ Y → ∃ tuple : J → Fin (bands + 1),
      ∀ j, cap Y j ≤ sourceStageWidth Y η (-L - 2 * η) (tuple j).val := by
  obtain ⟨bands, htop⟩ := sourceStage_width_grid_top (L := L) (W := W) hη
  refine ⟨bands, fun Y hY => ⟨fun _ => ⟨bands, Nat.lt_succ_self _⟩, ?_⟩⟩
  exact fun j => (hcap Y hY j).trans (htop Y hY)

theorem eventually_sourceStage_clock_grid {X : Type*} {r k n : ℕ}
    (reference : Fin r) (period : Fin r → ℝ) (hperiod : ∀ j, 0 < period j)
    {η s : ℝ} (hη : 0 < η) (hs : s < η / 20) (hkr : k ≤ r) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (R : SourceStageRows X k n) (Q : ℕ), 0 < Q →
      ∀ source : Fin k → ℝ, (∀ j, R.own j = R.row j source) →
      ∀ (bands : ℕ) (width : Fin n → Fin (bands + 1) → ℝ), (∀ j b, 0 < width j b) →
      ∃ (clock : (Fin n → Fin (bands + 1)) → Fin r → ℤ)
        (d : (Fin n → Fin (bands + 1)) → Fin k → ℤ),
        ∀ tuple,
          (∀ j, clock tuple j < 0) ∧ (∀ j, (Q : ℤ) ∣ clock tuple j) ∧
          (∀ j, |period j * clock tuple j - period reference * clock tuple reference| < Y ^ (-η)) ∧
          ((-clock tuple reference : ℤ) : ℝ) ≤ (Q : ℝ) ^ r * Y ^ ((5 * r + 1) * η) ∧
          (SourceStageShort R Y η (fun j => width j (tuple j)) →
            ∀ (m : ℤ), 0 ≤ m → (m : ℝ) ≤ Y ^ s → ∀ j,
              |(m : ℝ) * R.increment (clock tuple reference) (d tuple) j| < width j (tuple j) * Y ^ (-2 * η)) := by
  filter_upwards [eventually_sourceStage_clock (X := X) (n := n) reference period hperiod hη hs hkr,
    eventually_exists_uniform_source_clock (κ := Fin 0) (ι := Fin 0) reference period hperiod hη hs
      (by simp)] with Y hY hEmpty
  intro R Q hQ source hsource bands width hwidth
  obtain ⟨fallback, _, hneg, hdiv, hphase, hheight, _⟩ :=
    hEmpty Q hQ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have htuple (tuple : Fin n → Fin (bands + 1)) :
      ∃ (clock : Fin r → ℤ) (d : Fin k → ℤ),
        (∀ j, clock j < 0) ∧ (∀ j, (Q : ℤ) ∣ clock j) ∧
        (∀ j, |period j * clock j - period reference * clock reference| < Y ^ (-η)) ∧
        ((-clock reference : ℤ) : ℝ) ≤ (Q : ℝ) ^ r * Y ^ ((5 * r + 1) * η) ∧
        (SourceStageShort R Y η (fun j => width j (tuple j)) →
          ∀ (m : ℤ), 0 ≤ m → (m : ℝ) ≤ Y ^ s → ∀ j,
            |(m : ℝ) * R.increment (clock reference) d j| < width j (tuple j) * Y ^ (-2 * η)) := by
    by_cases hshort : SourceStageShort R Y η (fun j => width j (tuple j))
    · obtain ⟨clock, d, hn, hd, hph, hh, herr⟩ :=
        hY R Q hQ source hsource _ (fun j => hwidth j (tuple j)) hshort
      exact ⟨clock, d, hn, hd, hph, hh, fun _ => herr⟩
    · exact ⟨fallback, 0, hneg, hdiv, hphase, hheight, fun h => False.elim (hshort h)⟩
  choose clock d hchoose using htuple
  exact ⟨clock, d, hchoose⟩

end Erdos269Proof

end

/- Inlined local module SourceStageComplexity. -/
section


/-! Finite branching budgets from the actual endpoint and width updates. -/

namespace Erdos269Proof

open scoped BigOperators

def sourceStageEndpointCount {n : ℕ} (B : SourceStageBands n) : ℕ := ∑ i, (B i).length

theorem sourceStageBandChildren_length {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ) :
    (sourceStageBandChildren B δ).length = 2 * sourceStageEndpointCount B := by
  classical
  unfold sourceStageBandChildren sourceStageEndpointCount
  simp only [List.length_flatMap, List.length_map, sourceStageBandDifference_length]
  rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.mul_sum]

theorem sourceStageBandChild_endpointCount {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ)
    {child : ℤ × SourceStageBands n} (hchild : child ∈ sourceStageBandChildren B δ) :
    sourceStageEndpointCount child.2 = sourceStageEndpointCount B + 1 := by
  classical
  simp only [sourceStageBandChildren, List.mem_flatMap, List.mem_map] at hchild
  obtain ⟨j, _, part, hpart, rfl⟩ := hchild
  have hself := (sourceStageBandDifference_atom_bound hpart).1
  unfold sourceStageEndpointCount
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
  have hrest :
      (∑ i ∈ Finset.univ.erase j, (sourceStageMixedBands B δ j part.2 i).length) =
        ∑ i ∈ Finset.univ.erase j, (B i).length := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [sourceStageMixedBands, ite_eq_right (Finset.ne_of_mem_erase hi)]
    split
    · rfl
    · simp [sourceStageShiftBands]
  rw [hrest]
  simp only [sourceStageMixedBands, eq_self, ite_true, hself]
  omega

theorem sourceStage_width_branch_budgets {n : ℕ}
    (tuple : ℕ → Fin n → ℕ) (band : ℕ → SourceStageBands n) (steps : ℕ)
    (hstep : ∀ t < steps, ∃ δ : Fin n → ℝ, ∃ c : ℤ,
      (c, band (t + 1)) ∈ sourceStageBandChildren (band t) δ ∧
      (∃ i, (∀ j, tuple (t + 1) j ≤ tuple t j) ∧ tuple (t + 1) i < tuple t i)) :
    steps ≤ (∑ i, tuple 0 i) ∧
      sourceStageEndpointCount (band steps) =
        sourceStageEndpointCount (band 0) + steps ∧
      ∀ δ : Fin n → ℝ, (sourceStageBandChildren (band steps) δ).length ≤
        2 * (sourceStageEndpointCount (band 0) + ∑ i, tuple 0 i) := by
  have hcount : sourceStageEndpointCount (band steps) = sourceStageEndpointCount (band 0) + steps := by
    induction steps with
    | zero => simp
    | succ t ih =>
      obtain ⟨δ, c, hc, _⟩ := hstep t (by omega)
      have hcurrent := sourceStageBandChild_endpointCount (band t) δ hc
      rw [hcurrent, ih (fun j hj => hstep j (by omega))]
      omega
  have hlen := width_descent_length_bound tuple steps (fun t ht => (hstep t ht).choose_spec.choose_spec.2)
  refine ⟨by omega, hcount, ?_⟩
  intro δ
  rw [sourceStageBandChildren_length, hcount]
  omega

theorem sourceStage_forecast_level_card {T : Type*}
    (roster : ℕ → List T) (next : ℕ → T → List T) (depth arity : ℕ)
    (hnext : ∀ i < depth, roster (i + 1) = (roster i).flatMap (next i))
    (harity : ∀ i < depth, ∀ t ∈ roster i, (next i t).length ≤ arity) :
    (roster depth).length ≤ (roster 0).length * arity ^ depth := by
  have hmap (children : T → List T) (parents : List T)
      (h : ∀ t ∈ parents, (children t).length ≤ arity) :
      (parents.flatMap children).length ≤ parents.length * arity := by
    induction parents with
    | nil => simp
    | cons t more ih =>
      have ht := h t List.mem_cons_self
      have hm := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega
  induction depth with
  | zero => simp
  | succ d ih =>
    have hn := ih (fun i hi => hnext i (by omega)) (fun i hi => harity i (by omega))
    rw [hnext d (by omega)]
    calc
      _ ≤ (roster d).length * arity := hmap (next d) (roster d) (harity d (by omega))
      _ ≤ ((roster 0).length * arity ^ d) * arity := Nat.mul_le_mul_right _ hn
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

end Erdos269Proof

end
