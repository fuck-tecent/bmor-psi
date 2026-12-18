import Conjectures.Erdos.P269.Part29
noncomputable section
/- Inlined local module SourceRootNativeNormalized. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The exact intrinsic initial chart acquires a uniform rational and boxed replacement. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

def sourceRootInitialGridHeight (r : ℕ) (H : ℝ) : ℝ :=
  1 + H + mainGlobalCrossingHeight r (sourceRootNativeArithmeticCap r H) +
    (sourceRootNativeBoxHeight r H : ℝ) * (H + 1)

theorem sourceRootInitialGridHeight_polynomial (r : ℕ) :
    PolynomialUpperBound (sourceRootInitialGridHeight r) := by
  let h1 := polynomialUpperBound_const 1 zero_le_one
  let hH := polynomialUpperBound_id
  have hCross : PolynomialUpperBound
      (fun H => mainGlobalCrossingHeight r (sourceRootNativeArithmeticCap r H)) :=
    (polynomialUpperBound_const ((r : ℝ) + 1) (by positivity)).mul
      (((sourceRootNativeArithmeticCap_polynomial r).add h1).pow 2)
  exact (((h1.add hH).add hCross).add ((sourceRootNativeBoxHeight_polynomial r).mul (hH.add h1)))

def sourceRootInitialFinalHeight (r κ : ℕ) (c H : ℝ) : ℝ :=
  sourceRootNormalizedHeight r κ c (sourceRootInitialGridHeight r H)

theorem sourceRootInitialFinalHeight_polynomial (r κ : ℕ) {c : ℝ} (hc : 0 < c) :
    PolynomialUpperBound (sourceRootInitialFinalHeight r κ c) :=
  (sourceRootNormalizedHeight_polynomial r κ hc).comp (sourceRootInitialGridHeight_polynomial r)


theorem SourceRootInitialNativeData.exists_normalized_boxed
    {r k κ : ℕ} (i : Fin r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {J : Type*} (basis : Module.Basis J ℤ (witnessIntegerLattice W))
    {L : Submodule ℤ (SourceRootOrdinaryTuple (Fin r) (witnessIntegerLattice W) i)}
    {chart : SourceStageRawChart (witnessIntegerLattice W) k}
    (data : SourceStageContinuedData chart (fun x : witnessIntegerLattice W => (x : W)))
    (primes : Fin r → ℕ) (hp : ∀ p, (primes p).Prime) (hinj : Function.Injective primes)
    {c : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation primes c (κ : ℝ))
    (box : MainComplement (Fin r) i → MainFilterAxis)
    (d : MainComplement (Fin r) i → ℤ) (e f B D : ℤ) {H : ℝ}
    (n : SourceRootInitialNativeData i W L chart (fun j => Real.log (primes j)) box
      (Real.log (primes i)) (Real.log (primes i) * (f : ℝ)) d e B D H)
    (hH : 1 ≤ H) (hDH : (D : ℝ) ≤ H) (hk : k ≤ r)
    (samples : Set (witnessIntegerLattice W))
    (hBase : ∀ x ∈ samples, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hlogs : ∀ p, |Real.log (primes p)| ≤ H)
    (hB : |(B : ℝ)| ≤ H) (hd : ∀ j, |(d j : ℝ)| ≤ H)
    (he : |(e : ℝ)| ≤ H) (hf : |(f : ℝ)| ≤ H)
    (hLower : ∀ j, |((box j).lower : ℝ)| ≤ H)
    (hUpper : ∀ j u, (box j).upper = some u → |(u : ℝ)| ≤ H)
    (hLow : data.low = fun _ => -sourceRootNativeBoxHeight r H)
    (hHigh : data.high = fun _ => sourceRootNativeBoxHeight r H)
    (domain : SourceStageDomain (witnessIntegerLattice W))
    (hDomain : ∀ x h m, domain x h m → x ∈ samples ∧ |(h : ℝ)| ≤ H ∧ 0 ≤ m ∧ (m : ℝ) ≤ H) :
    ∃ replacement : SourceStageRawChart (witnessIntegerLattice W) k,
      ∃ cert : SourceStageContinuedData replacement (fun x : witnessIntegerLattice W => (x : W)),
      Nonempty (SourceStageCapAxes replacement cert.low cert.high) ∧
      Nonempty (SourceStageRationalChartBounds replacement cert samples (sourceRootInitialFinalHeight r κ c H)) ∧
      replacement.gates.length = chart.gates.length + 2 * k ∧
      cert.period = data.period ∧ cert.integrality = data.integrality ∧ cert.frozen = data.frozen ∧
      ∀ x h m, domain x h m → chart.count x h m = replacement.count x h m := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let logs := fun p => Real.log (primes p)
  let own := SourceRootOwnReal.integerOwn i W
  let saved := sourceRootInitialArithmeticRoster logs i own n.sectionMap n.basis n.grid box d e f B
  let K := (sourceRootNativeBoxHeight r H : ℝ)
  let T := H + K * (H + 1)
  let A := mainGlobalCrossingHeight r (sourceRootNativeArithmeticCap r H)
  let H₁ := sourceRootInitialGridHeight r H
  have hRows : saved.map (SourceStageArithmeticGate.gate logs) = chart.gates := by
    rw [n.gates_exact]
    exact sourceRootInitialArithmeticRoster_exact logs i own n.sectionMap n.basis n.grid box d e f B
  have hNe : 0 < saved.length := by
    have hlen : 0 < (sourceRootOriginalRows (MainComplement (Fin r) i)).length := by
      simp [sourceRootOriginalRows]
    unfold saved sourceRootInitialArithmeticRoster
    simpa only [List.length_append, List.length_map] using
      hlen.trans_le (Nat.le_add_right _ _)
  have hH₀ := zero_le_one.trans hH
  have hK : 0 ≤ K := by
    obtain ⟨_,_,_,h⟩ := sourceRootNativeBoxHeight_polynomial r
    exact (h H hH₀).1
  have hA : 0 ≤ A := by unfold A mainGlobalCrossingHeight; positivity
  have hT : 0 ≤ T := add_nonneg hH₀ (by positivity)
  have hTH : H ≤ T := le_add_of_nonneg_right (by positivity)
  have hH₁ : 1 ≤ H₁ := by change 1 ≤ 1 + H + A + K * (H + 1); linarith only [hH, hA,
    show 0 ≤ K * (H + 1) by positivity]
  have hT₁ : T ≤ H₁ := by change H + K * (H+1) ≤ 1 + H + A + K * (H+1); linarith only [hA]
  have hA₁ : A ≤ H₁ := by change A ≤ 1 + H + A + K * (H+1); linarith only [hH, show 0 ≤ K * (H+1) by positivity]
  have hK₁ : K ≤ H₁ := by
    have he := le_mul_of_one_le_right hK (show 1 ≤ H + 1 by linarith)
    change K ≤ 1 + H + A + K * (H + 1)
    linarith only [hH,hA,he]
  have hD : 0 < D.toNat := by have := n.grid_positive; omega
  have hD₁ : (D.toNat : ℝ) ≤ H₁ := by
    have he : (D.toNat : ℤ) = D := Int.toNat_of_nonneg n.grid_positive.le
    have hd : (D.toNat : ℝ) = (D : ℝ) := by exact_mod_cast he
    rw [hd]
    exact hDH.trans (hTH.trans hT₁)
  have hCoeff := sourceRootNativeInitialArithmetic_bounded i W L logs box d e f B n.imageRank_le
    n.grid_positive hH hDH samples hBase hB hd he hf hLower hUpper
    n.grid n.sectionMap n.basis n.imageBasis n.imageHeight n.sectionHeight n.basisHeight
  have hZ (x : witnessIntegerLattice W) (h m : ℤ) (hm : 0 ≤ m) (hmH : (m : ℝ) ≤ H) :
      ∀ z ∈ chart.points x h m, ∀ j, |(z j : ℝ)| ≤ T := by
    intro z hz j
    rw [data.points x h m, mem_sourceStageIntegerBox] at hz
    have hj := hz j
    rw [hLow,hHigh] at hj
    have hNorm : |(z j : ℝ)| ≤ (m : ℝ) * K := by
      have hl : (((m * -sourceRootNativeBoxHeight r H : ℤ)) : ℝ) ≤ (z j : ℝ) := by
        exact_mod_cast hj.1
      have hu : (z j : ℝ) ≤ (((m * sourceRootNativeBoxHeight r H : ℤ)) : ℝ) := by
        exact_mod_cast hj.2
      push_cast at hl hu
      exact abs_le.mpr ⟨by simpa only [mul_neg, K] using hl, hu⟩
    exact hNorm.trans ((mul_le_mul_of_nonneg_right hmH hK).trans (by dsimp [T]; nlinarith only [hH₀,hK]))
  refine exists_sourceRoot_normalized_boxed (witnessIntegerLattice W) basis data saved hNe primes hp hinj
    hRows hc hsep samples hD hH₁ hD₁ hH₀ (hTH.trans hT₁) hT hT₁ hk hlogs
    (fun a ha => (hCoeff a ha).mono_height hA₁) ?_ ?_ domain ?_
  · intro j
    rw [hLow, Int.cast_neg, abs_neg]
    change |K| ≤ H₁
    rwa [abs_of_nonneg hK]
  · intro j
    rw [hHigh]
    change |K| ≤ H₁
    rwa [abs_of_nonneg hK]
  · intro x h m hx
    obtain ⟨hs, hh, hm, hmH⟩ := hDomain x h m hx
    refine ⟨hs, hZ x h m hm hmH, hh.trans hTH, ?_⟩
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)]
    exact hmH.trans hTH

end
end Erdos269Proof

end

/- Inlined local module MainFilterInitialBoundedRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Each retained initial term can use the polynomial intrinsic box and its exact original count. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section
namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)

def InitialDenseData.gridDenominator {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)}
    {loss : ℝ} (R : G.InitialDenseData i a bases labels loss) (q : ℕ) : ℤ :=
  let hor := ((R.space.restrictScalars ℤ).comap (sourceRootSignedLift i W)).map
    (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))
  let D := (hor.comap (LinearMap.inl ℤ (witnessIntegerLattice W) ℤ)).toAddSubgroup.index
  (D : ℤ) * q * R.m₀

theorem InitialDenseData.gridDenominator_bound {bases : Finset (witnessIntegerLattice W)}
    {labels : Finset (ℤ × ℤ)} {loss : ℝ} (R : G.InitialDenseData i a bases labels loss)
    (q : ℕ) {H : ℝ} (hHeight : ∀ l ∈ labels, (l.2 : ℝ) ≤ H) :
    (InitialDenseData.gridDenominator G i a R q : ℝ) ≤ InitialIndexBound (W := W) loss * q * H := by
  obtain ⟨x,hx,l,hl,z,hz,_,hScale⟩ := R.anchor_actual
  have hM : (R.m₀ : ℝ) ≤ H := by rw [hScale]; exact hHeight l hl
  unfold InitialDenseData.gridDenominator
  push_cast
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right R.index_bound (by positivity)
  · exact hM
  · exact_mod_cast R.m₀_pos.le
  · exact mul_nonneg ((Nat.cast_nonneg _).trans R.index_bound) (Nat.cast_nonneg q)

def InitialDenseData.intrinsicData {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)} {loss : ℝ}
    (R : G.InitialDenseData i a bases labels loss) {k : ℕ} (raw : SourceStageRawChart (witnessIntegerLattice W) k)
    (q : ℕ) (B : ℤ) (H : ℝ) : Type :=
  let L := sourceRootAffineLattice R.space (sourceRootSignedLift i W) ((R.m₀ : ℝ)⁻¹ • sourceRootSignedLift i W R.anchor)
  let period := mainRowPeriods (fun j => (p j : ℕ))
  SourceRootInitialNativeData i W L raw (fun j : MainComplement (Fin r) i => period j) (mainFundedChartBox a.2.1) (period i)
    (period i * G.initialTermLogOffset i a) (G.returns i a.2.1).source
    ((G.returns i a.2.1).clock i) B (InitialDenseData.gridDenominator G i a R q) H



theorem InitialDenseData.bounded_retained [IsZLattice ℝ (witnessIntegerLattice W)]
    {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)} {loss : ℝ}
    (R : G.InitialDenseData i a bases labels loss)
    {q : ℕ} (hq : 0 < q) (hVert : InitialDenseData.verticalPeriod G i a R q)
    {B MaxM : ℤ} (hB : 0 ≤ B) {H : ℝ} (hH : 0 ≤ H) (hBH : (B : ℝ) ≤ H) (hMH : (MaxM : ℝ) ≤ H)
    (hS : InitialDenseData.witnessBound G i a R H)
    (hBase : ∀ x ∈ bases, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hLabel : ∀ l ∈ labels, |(l.1 : ℝ)| ≤ H ∧ 0 < l.2 ∧ l.2 ≤ MaxM)
    (hBox : ∀ x ∈ bases, ∀ l ∈ labels, ∀ z ∈
      G.initialTermCrossing i a l.2 (SourceRootOwnReal.integerOwn i W x + l.1),
      (∀ k, |z k| ≤ B * l.2) ∧
      ∀ k, |(mainSignedOrdinaryLift i z (SourceRootOwnReal.integerOwn i W x + l.1) k : ℝ)| ≤ H) :
    ∃ root : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
      (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) (G.initialCount i a) (r - Module.finrank ℝ W - 1),
      root.data.period = q ∧
      root.raw.gates.length = 2 + 4 * (letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
        Fintype.card (MainComplement (Fin r) i)) ∧
      root.data.integrality = [InitialDenseData.rangeMask G i a R] ∧
      root.data.low = (fun _ => -sourceRootNativeBoxHeight r H) ∧
      root.data.high = (fun _ => sourceRootNativeBoxHeight r H) ∧
      Nonempty (InitialDenseData.intrinsicData G i a R root.raw q B H) := by
  classical
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨x,hx,l,hl,z,hz,hAnchor,hScale⟩ := R.anchor_actual
  have hScaleCap : |(R.m₀ : ℝ)| ≤ H := by
    rw [hScale, abs_of_pos (by exact_mod_cast (hLabel l hl).2.1 : (0 : ℝ) < (l.2 : ℝ))]
    exact (by exact_mod_cast (hLabel l hl).2.2 : (l.2 : ℝ) ≤ MaxM).trans hMH
  have hAnchorCap (j : Fin (r+r)) : |(sourceRootFlatCoordinates i W R.anchor j : ℝ)| ≤ H := by
    rw [hAnchor]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r)).surjective j
    cases j with
    | inl j =>
      rw [sourceRootFixedWitness, sourceRootFlatCoordinates_inl]
      exact (hBox x hx l hl z hz).2 j
    | inr j =>
      rw [sourceRootFixedWitness, sourceRootFlatCoordinates_inr]
      exact hBase x hx j
  let period := mainRowPeriods (fun j => (p j : ℕ))
  let V := Submodule.span ℝ ((sourceRootSignedLift i W) '' R.witnesses)
  have hSpace : R.space = V := R.span_exact
  have hOrd : Function.Injective (horizontalProjection V) := by
    rw [← hSpace]
    exact R.ordinary
  have hHorizontal : ∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range := by
    rw [← hSpace]
    exact R.horizontal
  have hI := R.index_pos
  have hP := hVert
  unfold InitialDenseData.verticalPeriod at hP
  rw [hSpace] at hI hP
  obtain ⟨root,hPeriod,hGates,hMask,hLow,hHigh,hNative⟩ :=
    sourceRoot_bounded_retained_chart i W R.witnesses R.anchor R.m₀_pos
      (by exact_mod_cast hq : (0 : ℤ) < (q : ℤ))
      (fun j : MainComplement (Fin r) i => period j) (mainFundedChartBox a.2.1) (period i)
      (period i * G.initialTermLogOffset i a) (G.returns i a.2.1).source ((G.returns i a.2.1).clock i)
      bases labels hB hH hBH hMH hS hAnchorCap hScaleCap hBase hLabel
      hOrd hHorizontal hI hP (fun y hy k hk w hw => by
        refine ⟨?_,(hBox y hy k hk w hw).1⟩
        rw [← R.span_exact]
        exact R.covers y hy k hk w hw)
  refine ⟨root, by simpa using hPeriod, hGates, ?_, hLow, hHigh, ?_⟩
  · unfold InitialDenseData.rangeMask
    rwa [hSpace]
  · unfold InitialDenseData.intrinsicData InitialDenseData.gridDenominator
    rwa [hSpace]


variable
    (t : W →L[ℝ] ℝ) (direction : W) (ht : t direction = 1)
    (allowed : Set (SourceStageProspectiveTube (witnessIntegerLattice W) t direction ht))
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    (loss : ℝ) (M U : ℤ) (cap : Finset ℤ)

def InitialChoiceBoxBound (B : ℤ) (H : ℝ)
    (choice : G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a) : Prop :=
  match choice with
  | .retained _ root =>
    root.data.low = (fun _ => -sourceRootNativeBoxHeight r H) ∧
    root.data.high = (fun _ => sourceRootNativeBoxHeight r H) ∧
    ∃ R : G.InitialDenseData i a bases labels loss,
      root.data.integrality = [InitialDenseData.rangeMask G i a R] ∧
      Nonempty (InitialDenseData.intrinsicData G i a R root.raw root.data.period B H)
  | _ => True



theorem exists_bounded_initial_source_choices [IsZLattice ℝ (witnessIntegerLattice W)]
    (hP : ∀ q ∈ P, q.Prime) {B MaxM : ℤ} (hM : 0 < M) (hU : 0 < U) (hB : 0 ≤ B)
    {H : ℝ} (hH : 0 ≤ H) (hBH : (B : ℝ) ≤ H) (hMH : (MaxM : ℝ) ≤ H)
    (hBase : ∀ x ∈ bases, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hLabel : ∀ l ∈ labels, |(l.1 : ℝ)| ≤ H ∧ 0 < l.2 ∧ l.2 ≤ MaxM)
    (hCap : 0 < cap.card) (hCapHeight : ∀ n ∈ cap, |(n : ℝ)| ≤ H)
    (hBox : ∀ i a, a ∈ G.initialTerms i → ¬mainRowTerminal (mainFundedChartBand a.2.1) →
      ∀ x ∈ bases, ∀ l ∈ labels, ∀ z ∈
        G.initialTermCrossing i a l.2 (SourceRootOwnReal.integerOwn i W x + l.1),
        (∀ k, |z k| ≤ B * l.2) ∧
        ∀ k, mainSignedOrdinaryLift i z (SourceRootOwnReal.integerOwn i W x + l.1) k ∈ cap)
    (hDense : ∀ i a, a ∈ G.initialTerms i → ¬mainRowTerminal (mainFundedChartBand a.2.1) → ∀ tube ∈ allowed, ∀ l ∈ labels,
      tube.nominalPopulation / loss ≤ (G.initialOccupied i a tube.bases l.1 l.2).card →
        ∃ R : G.InitialDenseData i a bases labels loss, InitialDenseData.witnessBound G i a R H) :
    ∃ choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a,
      ∀ i a, a ∈ G.initialTerms i →
        G.InitialChoiceCertified t direction ht allowed bases labels loss M U cap i a (choices i a) ∧
        G.InitialChoiceBoxBound i a bases labels loss B H (choices i a) := by
  classical
  have each (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
      (ha : a ∈ G.initialTerms i) :
      ∃ choice, G.InitialChoiceCertified t direction ht allowed bases labels loss M U cap i a choice ∧
        G.InitialChoiceBoxBound i a bases labels loss B H choice := by
    by_cases hEarly : mainRowTerminal (mainFundedChartBand a.2.1)
    · exact ⟨.originalTerminal hEarly, trivial, trivial⟩
    rcases G.initial_root_classification i a hP t direction ht allowed bases labels loss hM hU hB
      (fun l hl => (hLabel l hl).2) cap hCap (hBox i a ha hEarly)
      (fun R => InitialDenseData.witnessBound G i a R H) (hDense i a ha hEarly)
      with sparse | ⟨fiber, ratio | retained⟩
    · exact ⟨.sparse hEarly, sparse, trivial⟩
    · exact ⟨.ratio hEarly, ⟨fiber,ratio⟩, trivial⟩
    · obtain ⟨old,hPeriod,_,R,_,hVert,hWitness⟩ := retained
      obtain ⟨root,hSame,hGates,hMask,hLow,hHigh,hNative⟩ :=
        InitialDenseData.bounded_retained G i a R old.data.positive_period hVert
          hB hH hBH hMH hWitness hBase hLabel (fun x hx l hl z hz => by
            have hc := hBox i a ha hEarly x hx l hl z hz
            exact ⟨hc.1, fun j => hCapHeight _ (hc.2 j)⟩)
      refine ⟨.retained hEarly root, ⟨fiber,?_,hGates,⟨R,hMask,?_⟩⟩, ⟨hLow,hHigh,R,hMask,?_⟩⟩
      · simpa only [hSame] using hPeriod
      · simpa only [hSame] using hVert
      · simpa only [hSame] using hNative
  choose chosen hChosen using each
  let choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a :=
    fun i a => if ha : a ∈ G.initialTerms i then chosen i a ha
      else if hT : mainRowTerminal (mainFundedChartBand a.2.1) then .originalTerminal hT else .sparse hT
  exact ⟨choices, fun i a ha => by simpa only [choices, dite_eq_left ha] using hChosen i a ha⟩
end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module MainFilterNormalizedInitialRoots. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The arithmetic replacement of a retained occurrence on the actual main roster. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

theorem exists_sourceRoot_initial_exponent (r κ : ℕ) {c E : ℝ} (hc : 0 < c) (hE : 0 ≤ E) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ᶠ Y : ℝ in atTop,
      sourceRootInitialFinalHeight r κ c (Y ^ E) ≤ Y ^ F₀ := by
  obtain ⟨d, hd⟩ := (sourceRootInitialFinalHeight_polynomial r κ hc).eventually_uniform_power
  exact ⟨E * d + 1, by positivity, (hd 1 zero_lt_one).mono (fun _ h => h E hE)⟩

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
  (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)


theorem InitialDenseData.actual_normalized_root
    {J : Type*} (basis : Module.Basis J ℤ (witnessIntegerLattice W))
    {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)} {loss : ℝ}
    (R : G.InitialDenseData i a bases labels loss)
    (root : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
      (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) (G.initialCount i a) (r - Module.finrank ℝ W - 1))
    {B : ℤ} {H F : ℝ} {κ : ℕ} {c : ℝ}
    (intrinsic : InitialDenseData.intrinsicData G i a R root.raw root.data.period B H)
    (hP : ∀ q ∈ P, q.Prime) (hc : 0 < c)
    (hsep : PrimeLogSeparation (fun j => (p j : ℕ)) c (κ : ℝ))
    (hH : 1 ≤ H) (hYF : sourceRootInitialFinalHeight r κ c H ≤ Y ^ F)
    (hD : (InitialDenseData.gridDenominator G i a R root.data.period : ℝ) ≤ H)
    (hBase : ∀ x ∈ bases, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hLabels : ∀ l ∈ labels, |(l.1 : ℝ)| ≤ H ∧ 0 ≤ l.2 ∧ (l.2 : ℝ) ≤ H)
    (hlog : ∀ j, |Real.log (p j : ℕ)| ≤ H)
    (hB : |(B : ℝ)| ≤ H) (hd : ∀ j, |((G.returns i a.2.1).source j : ℝ)| ≤ H)
    (he : |((G.returns i a.2.1).clock i : ℝ)| ≤ H)
    (hf : |(G.initialTermLogOffset i a : ℝ)| ≤ H)
    (hLower : ∀ j, |(((mainFundedChartBox a.2.1) j).lower : ℝ)| ≤ H)
    (hUpper : ∀ j u, ((mainFundedChartBox a.2.1) j).upper = some u → |(u : ℝ)| ≤ H)
    (hLow : root.data.low = fun _ => -sourceRootNativeBoxHeight r H)
    (hHigh : root.data.high = fun _ => sourceRootNativeBoxHeight r H) :
    ∃ replacement : SourceStageRawChart (witnessIntegerLattice W) root.rank,
      ∃ cert : SourceStageContinuedData replacement (fun x : witnessIntegerLattice W => (x : W)),
      Nonempty (SourceStageCapAxes replacement cert.low cert.high) ∧
      Nonempty (SourceStageRationalChartBounds replacement cert (bases : Set (witnessIntegerLattice W)) (Y ^ F)) ∧
      replacement.gates.length = root.raw.gates.length + 2 * root.rank ∧
      cert.period = root.data.period ∧ cert.integrality = root.data.integrality ∧ cert.frozen = [] ∧
      ∀ x ∈ bases, ∀ l ∈ labels, replacement.count x l.1 l.2 = G.initialCount i a x l.1 l.2 := by
  let primes (j : Fin r) := (p j : ℕ)
  have hp (j : Fin r) : (primes j).Prime := hP _ (p j).property
  have hinj : Function.Injective primes := Subtype.coe_injective.comp p.injective
  have hRank : root.rank ≤ r := root.rank_le.trans (by omega)
  let domain : SourceStageDomain (witnessIntegerLattice W) := fun x h m => x ∈ bases ∧ (h,m) ∈ labels
  obtain ⟨child, cert, haxes, ⟨arith⟩, hlen, hPeriod, hMask, hFrozen, hEq⟩ :=
    SourceRootInitialNativeData.exists_normalized_boxed i W basis root.data primes hp hinj hc hsep
      (mainFundedChartBox a.2.1) (G.returns i a.2.1).source ((G.returns i a.2.1).clock i)
      (G.initialTermLogOffset i a) B (InitialDenseData.gridDenominator G i a R root.data.period)
      intrinsic hH hD hRank (↑bases) hBase hlog hB hd he hf hLower hUpper hLow hHigh domain
      (fun x h m hx => ⟨hx.1, hLabels (h,m) hx.2⟩)
  refine ⟨child, cert, haxes, ⟨arith.mono_height hYF⟩, hlen, hPeriod, hMask,
    hFrozen.trans root.frozen_empty, fun x hx l hl => ?_⟩
  exact (hEq x l.1 l.2 ⟨hx,hl⟩).symm.trans (root.exact_count x l.1 l.2 ⟨hx,hl⟩)

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedRational. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Use literal bounded rational coefficients as the carried arithmetic of physical charts. -/

namespace Erdos269Proof

def sourceStageRationalArithmetic {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) : SourceStageLiveArithmetic W :=
  fun _ chart data samples height => Nonempty (SourceStageRationalChartBounds chart data samples height)

namespace SourceStageCarriedLiveData

variable {r k : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {P : Type*}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {chart : SourceStageRawChart (witnessIntegerLattice W) k}
  {samples : Set (witnessIntegerLattice W)} {height periodCap : ℝ}
  {budget : SourceForcingPrefixCapacity} {saved : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W))}

noncomputable def rationalBounds
    (d : SourceStageCarriedLiveData root (sourceStageRationalArithmetic W) chart samples height periodCap budget saved) :
    SourceStageRationalChartBounds chart d.data samples height :=
  Classical.choice d.coefficients

end SourceStageCarriedLiveData

end Erdos269Proof

end

/- Inlined local module MainFilterNativeAnnotatedInitial. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual bounded initial choices produce the normalized physical state before multiplier selection. -/
namespace Erdos269Proof

namespace SourceStageRationalChartBounds

def restrictSamples {X E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {embed : X → E} {chart : SourceStageRawChart X k} {data : SourceStageContinuedData chart embed}
    {s t : Set X} {H : ℝ} (h : SourceStageRationalChartBounds chart data s H) (ht : t ⊆ s) :
    SourceStageRationalChartBounds chart data t H where
  denominator := h.denominator
  denominator_pos := h.denominator_pos
  denominator_le := h.denominator_le
  coefficients := h.coefficients
  gate_eq := h.gate_eq
  coefficient_bounds i :=
    ⟨(h.coefficient_bounds i).1, fun x hx => (h.coefficient_bounds i).2.1 x (ht hx),
      (h.coefficient_bounds i).2.2⟩
  low_le := h.low_le
  high_le := h.high_le

end SourceStageRationalChartBounds

namespace MainPrimeOrientedRoster

open scoped Classical

noncomputable section


variable {r κ : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
  {A Q Y γ ε c₀ a₀ ν b c : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
  (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
  (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
  (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
  (loss : ℝ) (M U B : ℤ) (cap : Finset ℤ)
  (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)


theorem exists_intrinsic_annotatedInitial {H : ℝ} {J : Type*} (basis : Module.Basis J ℤ (witnessIntegerLattice W))
    (hChoices : ∀ i a, a ∈ G.initialTerms i →
      G.InitialChoiceCertified time direction hdir family bases labels loss M U cap i a (choices i a) ∧
      G.InitialChoiceBoxBound i a bases labels loss B H (choices i a))
    {pExp timeRadius phaseRadius exponent periodCap : ℝ}
    (hLoss : 0 < loss) (hDensity : loss ≤ Y ^ pExp)
    (hTime : 0 < timeRadius) (hPhase : 0 < phaseRadius) (hExp : 0 ≤ exponent)
    (hPeriodCap : InitialIndexBound (W := W) loss * (4 * M * U) ≤ periodCap)
    (hOuter : sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir timeRadius phaseRadius ⊆
      (bases : Set (witnessIntegerLattice W)))
    (hP : ∀ q ∈ P, q.Prime) (hc : 0 < c)
    (hsep : PrimeLogSeparation (fun j => (p j : ℕ)) c (κ : ℝ))
    (hH : 1 ≤ H) (hHeight : sourceRootInitialFinalHeight r κ c H ≤ Y ^ exponent)
    (hGrid : ∀ i a, a ∈ G.initialTerms i →
      ∀ (R : G.InitialDenseData i a bases labels loss) (q : ℕ),
        (q : ℝ) ≤ InitialIndexBound (W := W) loss * (4 * M * U) →
        (InitialDenseData.gridDenominator G i a R q : ℝ) ≤ H)
    (hBase : ∀ x ∈ bases, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hLabels : ∀ l ∈ labels, |(l.1 : ℝ)| ≤ H ∧ 0 ≤ l.2 ∧ (l.2 : ℝ) ≤ H)
    (hB : |(B : ℝ)| ≤ H)
    (hArithmetic : ∀ i a, a ∈ G.initialTerms i →
      (∀ j, |Real.log (p j : ℕ)| ≤ H) ∧
      (∀ j, |((G.returns i a.2.1).source j : ℝ)| ≤ H) ∧
      |((G.returns i a.2.1).clock i : ℝ)| ≤ H ∧
      |(G.initialTermLogOffset i a : ℝ)| ≤ H ∧
      (∀ j, |(((mainFundedChartBox a.2.1) j).lower : ℝ)| ≤ H) ∧
      ∀ j u, ((mainFundedChartBox a.2.1) j).upper = some u → |(u : ℝ)| ≤ H) :
    let domain : SourceStageDomain (witnessIntegerLattice W) := fun x h m => x ∈ bases ∧ (h,m) ∈ labels
    let outer := sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir timeRadius phaseRadius
    let initial := G.initialSourceTrainingState domain choices outer
    let Cdensity : ℝ := (2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r
    ∃ root : G.InitialRootProfileIndex domain choices → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
      Fintype.card (G.InitialRootProfileIndex domain choices) ≤ sourceForcingRootCap r bands ∧
      (∀ i, Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i))) ∧
      (∀ i, (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤ Cdensity * Y ^ pExp) ∧
      ∃ start : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W),
        start.state.outer = outer ∧ start.state.guard = initial.guard ∧ start.state.allGuards = initial.allGuards ∧
        start.timeRadius = timeRadius ∧ start.phaseRadius = phaseRadius ∧ start.exponent = exponent ∧
        start.density = loss ∧ start.periodCap = periodCap ∧ start.family = family ∧
        start.budget = SourceForcingPrefixCapacity.root r bands ∧ start.saved = ∅ ∧ start.processed = 0 ∧
        (∀ row, (start.state.roster row).length = (initial.roster row).length) ∧
        (∀ row c k (chart : SourceStageRawChart (witnessIntegerLattice W) k),
          (c, .continued k chart) ∈ start.state.roster row → k ≤ r - Module.finrank ℝ W - 1) ∧
        (∀ row t, t ∈ start.state.roster row → ¬t.2.IsDeferred) ∧
        ∀ row x h m, domain x h m →
          recursiveSourceRosterCount (initial.roster row) x h m =
            recursiveSourceRosterCount (start.state.roster row) x h m := by
  have hRank : Module.finrank ℝ W ≤ r := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le W
  apply G.exists_annotatedInitial_of_replacement time direction hdir family bases labels loss M U cap choices
    (fun i a ha => (hChoices i a ha).1) hRank hLoss hDensity hTime hPhase hExp hPeriodCap (sourceStageRationalArithmetic W)
  intro i a ha early chart hChoice _
  obtain ⟨hCert, hBox⟩ := hChoices i a ha
  rw [hChoice] at hCert hBox
  obtain ⟨hLow, hHigh, R, _, ⟨intrinsic⟩⟩ := hBox
  obtain ⟨hLog, hd, he, hf, hLower, hUpper⟩ := hArithmetic i a ha
  obtain ⟨child, cert, axes, ⟨arithmetic⟩, hLen, hPer, hInt, hFrozen, hCount⟩ :=
    InitialDenseData.actual_normalized_root G i a basis R chart intrinsic hP hc hsep hH hHeight
      (hGrid i a ha R chart.data.period hCert.2.1) hBase hLabels hLog hB hd he hf hLower hUpper hLow hHigh
  exact ⟨child, cert, axes, ⟨arithmetic.restrictSamples hOuter⟩, hLen, hPer, hInt, hFrozen, hCount⟩

end

end MainPrimeOrientedRoster

end Erdos269Proof

end

/- Inlined local module MainFilterInitialNativeRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A live initial roster entry retains its exact source term and intrinsic witness. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))



theorem initialSourceTrainingState_intrinsic [IsZLattice ℝ (witnessIntegerLattice W)]
    (t : W →L[ℝ] ℝ) (direction : W) (ht : t direction = 1)
    (allowed : Set (SourceStageProspectiveTube (witnessIntegerLattice W) t direction ht))
    (loss : ℝ) (M U : ℤ) (cap : Finset ℤ) (B : ℤ) (H : ℝ)
    (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)
    (hChoices : ∀ i a, a ∈ G.initialTerms i →
      G.InitialChoiceCertified t direction ht allowed bases labels loss M U cap i a (choices i a) ∧
      G.InitialChoiceBoxBound i a bases labels loss B H (choices i a))
    (outer : Set (witnessIntegerLattice W)) (i : Fin r) (w : ℤ)
    (T : RecursiveSourceChart (witnessIntegerLattice W))
    (hm : (w,T) ∈ (G.initialSourceTrainingState (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) choices outer).roster i) :
    ∃ a ∈ G.initialTerms i, ∃ early : ¬mainRowTerminal (mainFundedChartBand a.2.1),
      ∃ root : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
        (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) (G.initialCount i a) (r - Module.finrank ℝ W - 1),
        choices i a = .retained early root ∧
        w = (-1 : ℤ)^G.physical.reversed.length * a.1 * G.initialTermSign i a ∧
        T = root.recursive ∧
        (root.data.period : ℝ) ≤ InitialIndexBound (W := W) loss * (4 * M * U) ∧
        root.raw.gates.length = 2 + 4 *
          (letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
           Fintype.card (MainComplement (Fin r) i)) ∧
        root.data.low = (fun _ => -sourceRootNativeBoxHeight r H) ∧
        root.data.high = (fun _ => sourceRootNativeBoxHeight r H) ∧
        ∃ R : G.InitialDenseData i a bases labels loss,
          root.data.integrality = [InitialDenseData.rangeMask G i a R] ∧
          Nonempty (InitialDenseData.intrinsicData G i a R root.raw root.data.period B H) := by
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hm
  have hCert := hChoices i a ha
  cases hw : choices i a with
  | sparse _ | ratio _ | originalTerminal _ =>
    simp [InitialChoice.entry, hw] at he
  | retained early root =>
    have hp : some ((-1 : ℤ)^G.physical.reversed.length * a.1 * G.initialTermSign i a,root.recursive) =
      some (w,T) := by simpa only [InitialChoice.entry, hw] using he
    have hPair := Option.some.inj hp
    have hCert' :
        G.InitialChoiceCertified t direction ht allowed bases labels loss M U cap i a (.retained early root) ∧
        G.InitialChoiceBoxBound i a bases labels loss B H (.retained early root) := by
      simpa only [hw] using hCert
    exact ⟨a,ha,early,root,hw,(congrArg Prod.fst hPair).symm,(congrArg Prod.snd hPair).symm,
      hCert'.1.2.1,hCert'.1.2.2.1,hCert'.2.1,hCert'.2.2.1,hCert'.2.2.2⟩

end MainPrimeOrientedRoster
end
end Erdos269Proof



end

/- Inlined local module ForcingClockArcScaling. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Freeze the long-factor occurrences at scale one and evaluate the same keys at any multiplier. -/
namespace Erdos269Proof

theorem sourceStageScaledClocks_mul {ι G : Type*} [AddCommGroup G]
    (slots : ℕ → Finset ι) (clock : ℕ → ι → G) (amp : ℕ → ℤ)
    (steps : ℕ) (μ ν : ℤ) :
    sourceStageScaledClocks slots clock amp steps (μ * ν) =
      (sourceStageScaledClocks slots clock amp steps ν).map (fun e => μ • e) := by
  induction steps generalizing ν with
  | zero => rfl
  | succ n ih =>
    simp only [sourceStageScaledClocks, List.map_append, List.map_map, Function.comp_def, smul_smul]
    rw [show amp n * (μ * ν) = μ * (amp n * ν) by ring, ih]

theorem sourceStageInitialScale_mul (amp : ℕ → ℤ) (steps : ℕ) (μ ν : ℤ) :
    sourceStageInitialScale amp steps (μ * ν) = μ * sourceStageInitialScale amp steps ν := by
  induction steps generalizing ν with
  | zero => rfl
  | succ n ih =>
    simp only [sourceStageInitialScale]
    rw [show amp n * (μ * ν) = μ * (amp n * ν) by ring, ih]

theorem forcingPacketTerms_map_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (xs : List G) :
    forcingPacketTerms (xs.map f) = (forcingPacketTerms xs).map (fun a => (a.1, f a.2)) := by
  induction xs with
  | nil => simp [forcingPacketTerms]
  | cons x xs ih =>
    simp only [List.map_cons, forcingPacketTerms, ih, List.map_append, List.map_map,
      Function.comp_def, map_add]

namespace MainPrimeOrientedRoster

open scoped Classical

noncomputable section


variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

noncomputable def literalKeyAt (μ : ℤ) (key : LiteralArcKey (p := p) (A := A) (Y := Y)
    (γ := γ) (ε := ε) (bands := bands)) :
    LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) :=
  ⟨key.1, (key.2.1.1, μ * key.2.1.2), key.2.2⟩

theorem literalAllKeys_at {ι : Type*}
    (events : Finset (P × ℤ)) (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ)
    (amp : ℕ → ℤ) (steps : ℕ) (short : P → ℤ) (μ : ℤ) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    G.literalAllKeys events (sourceStageScaledClocks slots clock amp steps μ) short =
      (G.literalAllKeys events (sourceStageScaledClocks slots clock amp steps 1) short).image
        (literalKeyAt (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) μ) := by
  let L := sourceStageScaledClocks slots clock amp steps (1 : ℤ)
  have hL : sourceStageScaledClocks slots clock amp steps μ = L.map (fun e => μ • e) := by
    simpa only [mul_one] using sourceStageScaledClocks_mul slots clock amp steps μ 1
  have hterms (j : P) :
      forcingPacketTerms ((sourceStageScaledClocks slots clock amp steps μ).map (forcingOwnClock j)) =
        (forcingPacketTerms (L.map (forcingOwnClock j))).map (fun a => (a.1, μ * a.2)) := by
    let f : ℤ →+ ℤ := { toFun := (μ * ·), map_zero' := mul_zero _, map_add' := mul_add _ }
    have hmap :
        (L.map (fun e => μ • e)).map (forcingOwnClock j) =
          (L.map (forcingOwnClock j)).map f := by
      simp only [List.map_map, Function.comp_def]
      apply congrArg (fun g => L.map g)
      funext e
      rw [map_zsmul]
      rfl
    rw [hL, hmap]
    exact forcingPacketTerms_map_addMonoidHom f _
  ext key
  rw [G.mem_literalAllKeys, Finset.mem_image]
  constructor
  · rintro ⟨he, hl, hs, ht⟩
    rw [hterms] at hl
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hl
    refine ⟨⟨key.1, v, key.2.2⟩, (G.mem_literalAllKeys events L short _).mpr
      ⟨he, hv, hs, ht⟩, ?_⟩
    rcases key with ⟨a, l, rest⟩
    simp only [literalKeyAt]
    rw [heq]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨he, hl, hs, ht⟩ := (G.mem_literalAllKeys events L short k).mp hk
    refine ⟨he, ?_, hs, ht⟩
    rw [hterms]
    exact List.mem_map.mpr ⟨k.2.1, hl, rfl⟩

theorem literalArcKeys_at {ι : Type*}
    (events : Finset (P × ℤ)) (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ)
    (amp : ℕ → ℤ) (steps : ℕ) (short : P → ℤ) (μ : ℤ) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    G.literalArcKeys events (sourceStageScaledClocks slots clock amp steps μ) short =
      (G.literalArcKeys events (sourceStageScaledClocks slots clock amp steps 1) short).image
        (literalKeyAt (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) μ) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hfilter (l : List (P → ℤ)) (k : LiteralArcKey (p := p) (A := A) (Y := Y)
      (γ := γ) (ε := ε) (bands := bands)) :
      k ∈ G.literalArcKeys events l short ↔
        k ∈ G.literalAllKeys events l short ∧ mainRowTerminal k.2.2.2.2.1.band := by
    simp only [G.mem_literalArcKeys, G.mem_literalAllKeys, and_assoc]
  ext k
  rw [hfilter, G.literalAllKeys_at, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    exact ⟨a, (hfilter _ _).mpr ⟨ha, hc⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, hc⟩ := (hfilter _ _).mp ha
    exact ⟨⟨a, ha, rfl⟩, hc⟩

theorem literalCrossingKeys_at {ι : Type*}
    (events : Finset (P × ℤ)) (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ)
    (amp : ℕ → ℤ) (steps : ℕ) (short : P → ℤ) (μ : ℤ) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    G.literalCrossingKeys events (sourceStageScaledClocks slots clock amp steps μ) short =
      (G.literalCrossingKeys events (sourceStageScaledClocks slots clock amp steps 1) short).image
        (literalKeyAt (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) μ) := by
  ext k
  rw [literalCrossingKeys, Finset.mem_filter, G.literalAllKeys_at, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hc⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    exact ⟨⟨a, ha, rfl⟩, hc⟩

theorem literalOffset_at (amp : ℕ → ℤ) (steps : ℕ) (μ : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    G.literalOffset (sourceStageInitialScale amp steps μ) (literalKeyAt μ key) =
      key.1.2 - (key.2.2.1 : ℤ) +
        μ * (key.2.1.2 + sourceStageInitialScale amp steps 1 *
          (key.2.2.2.2.2 - G.literalReflection (p.symm key.1.1))) := by
  have hscale := sourceStageInitialScale_mul amp steps μ 1
  rw [mul_one] at hscale
  simp only [literalOffset, literalKeyAt, hscale]
  ring

end

end MainPrimeOrientedRoster

end Erdos269Proof

end

/- Inlined local module ForcingClockCopyWords. -/
section




/-! Common genuine words and phase approximation for the indexed clock copies. -/

namespace Erdos269Proof

theorem forcing_copied_clock_offset {P : Finset ℕ} (ref : P) (base shift : P → ℤ) (t : ℝ)
    (p : P) :
    clockCopyOffset (base + shift) (t + forcingClockTime ref shift) (p, 0) =
      ((base p : ℝ) * Real.log (p : ℕ) - t) + forcingClockRelativePhase ref shift p := by
  simp only [clockCopyOffset, Pi.add_apply, add_zero, Int.cast_add, forcingClockRelativePhase_apply,
    forcingClockTime, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  ring

theorem forcing_clock_copy_height_spread {P : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (ref : P) (value : ι → P → ℤ) {word : List ι} (hn : word.Nodup)
    (height spread : ι → ℝ)
    (hheight : ∀ j ∈ word, ∀ p, |(value j p : ℝ)| ≤ height j)
    (hspread : ∀ j ∈ word, ∀ p, |forcingClockRelativePhase ref (value j) p| ≤ spread j)
    (d : Fin (forcingPacketTerms (word.map value)).length) (p : P) :
    let shift := forcingPacketShift (word.map value) d
    |(shift p : ℝ)| ≤ ∑ j ∈ word.toFinset, height j ∧
      |forcingClockRelativePhase ref shift p| ≤ ∑ j ∈ word.toFinset, spread j := by
  dsimp only
  let term := forcingClockCopyAt value word d
  have hs : term.shift = forcingPacketShift (word.map value) d :=
    congrArg Prod.snd (forcingClockCopyAt_forget value word d)
  obtain ⟨hsub, _, hsum⟩ := forcingClockCopyAt_spec value hn d
  change term.selected ⊆ word.toFinset at hsub
  change term.shift = ∑ j ∈ term.selected, value j at hsum
  rw [← hs, hsum]
  constructor
  · apply (forcing_sum_clock_coordinates_le term.selected value height
      (fun j hj => hheight j (List.mem_toFinset.mp (hsub hj))) p).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => (abs_nonneg _).trans (hheight j (List.mem_toFinset.mp hj) ref))
  · apply (forcing_sum_clock_spread_le ref term.selected value spread
      (fun j hj => hspread j (List.mem_toFinset.mp (hsub hj))) p).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => (abs_nonneg _).trans (hspread j (List.mem_toFinset.mp hj) ref))

theorem forcing_clock_copy_model_offset_error {P : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (ref : P) (value : ι → P → ℤ) {word : List ι} (hn : word.Nodup)
    (gap : ι → P → ℝ) (base : P → ℤ) (model : P → ℝ) (t : ℝ) {ε₀ : ℝ} (error : ι → ℝ)
    (hbase : ∀ p, |(base p : ℝ) * Real.log (p : ℕ) - t - model p| ≤ ε₀)
    (hgap : ∀ j ∈ word, ∀ p, |forcingClockRelativePhase ref (value j) p - gap j p| ≤ error j)
    (d : Fin (forcingPacketTerms (word.map value)).length) (p : P) :
    let shift := forcingPacketShift (word.map value) d
    let selected := (forcingClockCopyAt value word d).selected
    |clockCopyOffset (base + shift) (t + forcingClockTime ref shift) (p, 0) -
      (model p + ∑ j ∈ selected, gap j p)| ≤ ε₀ + ∑ j ∈ word.toFinset, error j := by
  dsimp only
  let term := forcingClockCopyAt value word d
  have hs : term.shift = forcingPacketShift (word.map value) d :=
    congrArg Prod.snd (forcingClockCopyAt_forget value word d)
  obtain ⟨hsub, _, hsum⟩ := forcingClockCopyAt_spec value hn d
  change term.selected ⊆ word.toFinset at hsub
  change term.shift = ∑ j ∈ term.selected, value j at hsum
  rw [← hs, forcing_copied_clock_offset, hsum, map_sum, Finset.sum_apply]
  rw [show (base p : ℝ) * Real.log (p : ℕ) - t +
      (∑ j ∈ term.selected, forcingClockRelativePhase ref (value j) p) -
      (model p + ∑ j ∈ term.selected, gap j p) =
      ((base p : ℝ) * Real.log (p : ℕ) - t - model p) +
      ∑ j ∈ term.selected, (forcingClockRelativePhase ref (value j) p - gap j p) by
    rw [Finset.sum_sub_distrib]; ring]
  apply (abs_add_le _ _).trans
  apply add_le_add (hbase p)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j hj =>
    hgap j (List.mem_toFinset.mp (hsub hj)) p)).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => (abs_nonneg _).trans (hgap j (List.mem_toFinset.mp hj) ref))

theorem exists_forcing_common_clock_words {P : Finset ℕ} {ι I : Type*} [DecidableEq ι]
    (hP : ∀ p ∈ P, p.Prime) (ref : P) {c κ : ℝ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ)
    (value : ι → P → ℤ) {word : List ι} (hn : word.Nodup)
    (height spread : ι → ℝ)
    (hheight : ∀ j ∈ word, ∀ p, |(value j p : ℝ)| ≤ height j)
    (hspread : ∀ j ∈ word, ∀ p, |forcingClockRelativePhase ref (value j) p| ≤ spread j)
    (base : I → P → ℤ) (time : I → ℝ) {H : ℕ} {A ε₀ ε ℓ : ℝ}
    (hH : 0 < H) (hε : 0 < ε) (hA : 2 * ε ≤ A)
    (hℓ : 0 < ℓ) (hperiod : ∀ p : P, ℓ ≤ Real.log (p : ℕ))
    (hspan : A + 1 + ε ≤ (H : ℝ) * ℓ)
    (hgap : 3 * ε < bareClockGap c κ H)
    (hsmall : 2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1))
    (hbaseHeight : ∀ i p, (H : ℝ) + (∑ j ∈ word.toFinset, height j) < (base i p : ℝ))
    (hbaseSpread : ∀ i p, |(base i p : ℝ) * Real.log (p : ℕ) - time i| ≤ ε₀)
    (hbudget : ε₀ + (∑ j ∈ word.toFinset, spread j) ≤ ε) :
    let Copies := Fin (forcingPacketTerms (word.map value)).length
    let shift := forcingPacketShift (word.map value)
    Nonempty (NoncentralClockPacket P
      (fun i : I × Copies => time i.1 + forcingClockTime ref (shift i.2))
      (fun i : I × Copies => base i.1 + shift i.2) H A (2 * ε) ε) := by
  dsimp only
  apply exists_noncentralClockPacket hP ref.property hsep hH hε.le (by linarith)
    (by linarith) hA hℓ hperiod hspan hsmall
  · intro i p
    have h := (forcing_clock_copy_height_spread ref value hn height spread hheight hspread i.2 p).1
    have hb := hbaseHeight i.1 p
    suffices (H : ℝ) < ((base i.1 + forcingPacketShift (word.map value) i.2) p : ℝ) from by
      exact_mod_cast this
    rw [Pi.add_apply, Int.cast_add]
    linarith only [hb, (abs_le.mp h).1]
  · intro i p
    let e := forcingPacketShift (word.map value) i.2
    have h := (forcing_clock_copy_height_spread ref value hn height spread hheight hspread i.2 p).2
    have hv : |clockCopyOffset (base i.1 + e) (time i.1 + forcingClockTime ref e) (p, 0)| ≤ ε := by
      rw [forcing_copied_clock_offset]
      exact (abs_add_le _ _).trans ((add_le_add (hbaseSpread i.1 p) h).trans hbudget)
    simpa only [clockCopyOffset, add_zero] using hv

end Erdos269Proof

end

/- Inlined local module ForcingSampleMargin. -/
section



/-! The exponent margins comparing the exact forcing correction to the digit and model errors. -/

namespace Erdos269Proof

open Filter

def forcingErrorExponents (r s : ℕ) (a σ phaseSaving fiberSlack : ℝ) : Fin 6 → ℝ :=
  ![(r : ℝ) - 1 - 10 * a, (r : ℝ) - 2, (r : ℝ) - 1 - σ,
    (r : ℝ) - 1 - phaseSaving, (r : ℝ) - s + fiberSlack, 0]

theorem forcing_error_exponents_lt {r s : ℕ} {a σ phaseSaving fiberSlack loss : ℝ}
    (hr : 3 ≤ r) (hphase : loss < 3 * a)
    (htaylor : 7 * a + loss < 1) (hcount : 7 * a + loss < σ)
    (hreplace : 7 * a + loss < phaseSaving)
    (hfiber : 7 * a + loss < (s : ℝ) - 1 - fiberSlack) :
    ∀ j, forcingErrorExponents r s a σ phaseSaving fiberSlack j < (r : ℝ) - 1 - 7 * a - loss := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  intro j
  fin_cases j <;> simp [forcingErrorExponents] <;> linarith

theorem eventually_forcing_finite_powers_dominate {J : Type*} [Fintype J] [Nonempty J]
    (coefficient exponent : J → ℝ) {lead goalPower : ℝ}
    (hlead : 0 < lead) (hc : ∀ j, 0 ≤ coefficient j)
    (hexp : ∀ j, exponent j < goalPower) :
    ∀ᶠ Y : ℝ in atTop, (∑ j, coefficient j * Y ^ (exponent j)) < lead * Y ^ goalPower := by
  classical
  let powers := (Finset.univ : Finset J).image exponent
  have hn : powers.Nonempty := Finset.univ_nonempty.image _
  let maxPower := powers.max' hn
  have hL : maxPower < goalPower := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.max'_mem powers hn)
    change powers.max' hn < _
    rw [← hj]
    exact hexp j
  let total := ∑ j, coefficient j
  have hbig : ∀ᶠ Y : ℝ in atTop, total / lead < Y ^ (goalPower - maxPower) :=
    (tendsto_rpow_atTop (sub_pos.mpr hL)).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hbig] with Y hY hsize
  have hY0 : 0 < Y := zero_lt_one.trans hY
  have htotal : total < lead * Y ^ (goalPower - maxPower) := by
    simpa only [mul_comm] using (div_lt_iff₀ hlead).mp hsize
  calc
    _ ≤ ∑ j, coefficient j * Y ^ maxPower := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : exponent j ≤ maxPower := Finset.le_max' powers _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY.le hj') (hc j)
    _ = total * Y ^ maxPower := by rw [Finset.sum_mul]
    _ < (lead * Y ^ (goalPower - maxPower)) * Y ^ maxPower :=
      mul_lt_mul_of_pos_right htotal (Real.rpow_pos_of_pos hY0 _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hY0, sub_add_cancel]

theorem eventually_forcing_curvature_dominates_errors {r s : ℕ}
    (coefficient : Fin 6 → ℝ) {c a σ phaseSaving fiberSlack loss : ℝ}
    (hc : 0 < c) (hcoeff : ∀ j, 0 ≤ coefficient j)
    (hr : 3 ≤ r) (hphase : loss < 3 * a)
    (htaylor : 7 * a + loss < 1) (hcount : 7 * a + loss < σ)
    (hreplace : 7 * a + loss < phaseSaving)
    (hfiber : 7 * a + loss < (s : ℝ) - 1 - fiberSlack) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ curvature edge errorBudget : ℝ,
        c * Y ^ ((r : ℝ) - 3 - a - loss) ≤ curvature →
        Y ^ (1 - 3 * a) ≤ edge →
        errorBudget ≤ ∑ j, coefficient j *
          Y ^ (forcingErrorExponents r s a σ phaseSaving fiberSlack j) →
        errorBudget < curvature * edge ^ 2 := by
  have hpow := eventually_forcing_finite_powers_dominate coefficient
    (forcingErrorExponents r s a σ phaseSaving fiberSlack) hc hcoeff
    (forcing_error_exponents_lt hr hphase htaylor hcount hreplace hfiber)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hpow] with Y hY hsize
  intro curvature edge errorBudget hcurv hedge herror
  have hY0 : 0 < Y := zero_lt_one.trans hY
  have hnonneg : 0 ≤ c * Y ^ ((r : ℝ) - 3 - a - loss) :=
    mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
  have hedge0 : 0 ≤ Y ^ (1 - 3 * a) := Real.rpow_nonneg hY0.le _
  have htwo : c * Y ^ ((r : ℝ) - 3 - a - loss) * (Y ^ (1 - 3 * a)) ^ 2 ≤ curvature * edge ^ 2 :=
    mul_le_mul hcurv (pow_le_pow_left₀ hedge0 hedge 2) (sq_nonneg _) (hnonneg.trans hcurv)
  apply (herror.trans_lt hsize).trans_le
  rwa [mul_assoc, pow_two, ← Real.rpow_add hY0, ← Real.rpow_add hY0, show
    (r : ℝ) - 3 - a - loss + (1 - 3 * a + (1 - 3 * a)) =
      (r : ℝ) - 1 - 7 * a - loss by ring] at htwo

end Erdos269Proof

end

/- Inlined local module DependentTripleRates. -/
section



/-! Uniform power margins and domination of the exceptional supports by a logarithmic arc. -/

namespace Erdos269Proof.DependentTriple

open Filter Asymptotics
open scoped Topology

theorem eventually_const_mul_rpow_lt {a b A B : ℝ} (hab : a < b) (hB : 0 < B) :
    ∀ᶠ N : ℝ in atTop, A * N^a < B * N^b := by
  have h0 : Tendsto (fun x : ℝ => x^(a-b)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
    rw [neg_sub] at h
    exact h
  have h : Tendsto (fun x : ℝ => A * x^(a-b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := A)).mul h0
  filter_upwards [(tendsto_order.1 h).2 B hB, eventually_gt_atTop (0 : ℝ)] with N hh hN
  rw [Real.rpow_sub hN] at hh
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hN b)).mp
  simpa only [mul_div_assoc] using hh

theorem eventually_polylog_deletion_lt_population {A C ν p q : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hν : 0 < ν) :
    ∀ᶠ N : ℝ in atTop, A * N^(1 - ν) * (Real.log N)^p < C * N / (Real.log N)^q := by
  have hAp : 0 < A + 1 := by linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop (p + q) hν).bound (div_pos hC hAp)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with N hN hN₁
  have hN₀ := zero_lt_one.trans hN₁
  have hlog := Real.log_pos hN₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hN₀ _)] at hN
  have hcoef : A * (C / (A + 1)) < C := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hAp).mpr (by linarith)
  have hprod : A * (Real.log N)^(p + q) < C * N^ν := calc
    _ ≤ A * ((C / (A + 1)) * N^ν) := mul_le_mul_of_nonneg_left hN hA
    _ = (A * (C / (A + 1))) * N^ν := by ring
    _ < _ := mul_lt_mul_of_pos_right hcoef (Real.rpow_pos_of_pos hN₀ _)
  have hm := mul_lt_mul_of_pos_right hprod
    (div_pos (Real.rpow_pos_of_pos hN₀ (1 - ν)) (Real.rpow_pos_of_pos hlog q))
  rw [Real.rpow_add hlog, ← mul_div_assoc, ← mul_div_assoc] at hm
  have heq : N^ν * N^(1-ν) = N := by rw [← Real.rpow_add hN₀]; ring_nf; simp
  have hlhs : A * ((Real.log N)^p * (Real.log N)^q) * N^(1-ν) / (Real.log N)^q =
      A * N^(1-ν) * (Real.log N)^p := by
    field_simp [(Real.rpow_pos_of_pos hlog q).ne']
  rw [hlhs, mul_assoc C, heq] at hm
  exact hm

theorem two_slab_exponent_margins {b κ : ℝ}
    (hb : 0 < b) (hb' : b < 1 / 20) (hsmall : (κ + 1) * (b / 10) < 1) :
    let ν := b / 10
    (1 + ν < 2 ∧ (1 + ν) + (-1 - b + ν) < 0 ∧ -1 - b + ν < -1 ∧
        1 - b < 1 - ν ∧ -2 - b + ν < -κ * ν) ∧
      (1 - b + ν < 2 ∧ (1 - b + ν) + (-1 + b/2 + ν) < 0 ∧ -1 - b/2 + ν < -1 ∧
        1 - b/2 < 1 - ν ∧ -2 + b/2 + ν < -κ * ν) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> nlinarith

end Erdos269Proof.DependentTriple

end

/- Inlined local module ContinuedFractionErrors. -/
section





/-! The signs and successive decrease of continued-fraction errors. -/

namespace Erdos269Proof

open GenContFract

theorem continuedFraction_signed_error {θ : ℝ} (hθ : Irrational θ) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * ((GenContFract.of θ).dens n * θ - (GenContFract.of θ).nums n) := by
  have hn := continuedFraction_not_terminated hθ n
  have hstream : IntFractPair.stream θ (n + 1) ≠ none := by
    exact mt of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hn
  obtain ⟨next, hnext⟩ := Option.ne_none_iff_exists'.mp hstream
  obtain ⟨current, hc, hcne, _⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hnext
  have hcpos : 0 < current.fr :=
    lt_of_le_of_ne (IntFractPair.nth_stream_fr_nonneg hc) hcne.symm
  have hden := continuedFraction_den_pos hθ n
  have hprev : 0 ≤ ((GenContFract.of θ).contsAux n).b := zero_le_of_contsAux_b
  have hformula := GenContFract.sub_convs_eq hc
  simp only [ite_eq_right hcne] at hformula
  change θ - (GenContFract.of θ).convs n = (-1 : ℝ) ^ n /
    ((GenContFract.of θ).dens n *
      (current.fr⁻¹ * (GenContFract.of θ).dens n + ((GenContFract.of θ).contsAux n).b)) at hformula
  have hsquare : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hsign : 0 < (-1 : ℝ) ^ n * (θ - (GenContFract.of θ).convs n) := by
    rw [hformula, ← mul_div_assoc, hsquare]
    positivity
  have hmul := mul_pos hden hsign
  convert hmul using 1
  rw [conv_eq_num_div_den]
  field_simp [ne_of_gt hden]

theorem continuedFraction_lower_error {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    0 < (GenContFract.of θ).dens (2 * k) * θ - (GenContFract.of θ).nums (2 * k) := by
  simpa [pow_mul] using continuedFraction_signed_error hθ (2 * k)

theorem continuedFraction_upper_error {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    0 < (GenContFract.of θ).nums (2 * k + 1) -
      (GenContFract.of θ).dens (2 * k + 1) * θ := by
  have h := continuedFraction_signed_error hθ (2 * k + 1)
  simpa [pow_add, pow_mul] using h

theorem continuedFraction_error_decreases {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    (GenContFract.of θ).nums (2 * k + 1) - (GenContFract.of θ).dens (2 * k + 1) * θ <
      (GenContFract.of θ).dens (2 * k) * θ - (GenContFract.of θ).nums (2 * k) := by
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp
    (continuedFraction_not_terminated hθ (2 * k + 1))
  have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hgp)
  have hb : 1 ≤ gp.b := of_one_le_get?_partDen (partDen_eq_s_b hgp)
  have hA := GenContFract.nums_recurrence hgp rfl rfl
  have hB := GenContFract.dens_recurrence hgp rfl rfl
  have hlower := continuedFraction_lower_error hθ (k + 1)
  have hupper := continuedFraction_upper_error hθ k
  have hproduct := mul_nonneg (sub_nonneg.mpr hb) hupper.le
  have hindex : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hindex, hA, hB, ha] at hlower
  nlinarith

theorem continuedFraction_den_gap {θ : ℝ} (hθ : Irrational θ) (n : ℕ) :
    (GenContFract.of θ).dens n ≤
      (GenContFract.of θ).dens (n + 2) - (GenContFract.of θ).dens (n + 1) := by
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp
    (continuedFraction_not_terminated hθ (n + 1))
  have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hgp)
  have hb : 1 ≤ gp.b := of_one_le_get?_partDen (partDen_eq_s_b hgp)
  have hB := GenContFract.dens_recurrence hgp rfl rfl
  rw [hB, ha]
  have hproduct := mul_nonneg (sub_nonneg.mpr hb) (continuedFraction_den_pos hθ (n + 1)).le
  nlinarith

end Erdos269Proof

end

/- Inlined local module ContinuedFractionPairs. -/
section


/-! Adjacent lower and upper approximants with an arbitrarily large denominator gap. -/

namespace Erdos269Proof

open GenContFract

theorem continuedFraction_large_gap_pair {θ : ℝ} (hθ : Irrational θ) (M : ℕ) :
    ∃ n N : ℕ, ∃ num num' : ℤ,
      0 < n ∧ n + M ≤ N ∧ (n : ℤ) * num' - num * N = 1 ∧
      0 < (n : ℝ) * θ - num ∧ (n : ℝ) * θ - num < 1 ∧
      0 < (num' : ℝ) - N * θ ∧
      (num' : ℝ) - N * θ < (n : ℝ) * θ - num := by
  let k : ℕ := M + 6
  obtain ⟨num, den, hnum, hden⟩ := continuedFraction_integral θ (2 * k)
  obtain ⟨num', den', hnum', hden'⟩ := continuedFraction_integral θ (2 * k + 1)
  have hdenpos : 0 < den := by
    exact_mod_cast (hden ▸ continuedFraction_den_pos hθ (2 * k))
  have hdenpos' : 0 < den' := by
    exact_mod_cast (hden' ▸ continuedFraction_den_pos hθ (2 * k + 1))
  let n : ℕ := den.toNat
  let N : ℕ := den'.toNat
  have hnZ : (n : ℤ) = den := Int.natCast_toNat_eq_self.mpr hdenpos.le
  have hNZ : (N : ℤ) = den' := Int.natCast_toNat_eq_self.mpr hdenpos'.le
  have hnR : (n : ℝ) = (GenContFract.of θ).dens (2 * k) := by
    rw [hden]
    exact_mod_cast hnZ
  have hNR : (N : ℝ) = (GenContFract.of θ).dens (2 * k + 1) := by
    rw [hden']
    exact_mod_cast hNZ
  have hn : 0 < n := by exact_mod_cast (show (0 : ℤ) < n by rw [hnZ]; exact hdenpos)
  have hN : 0 < N := by exact_mod_cast (show (0 : ℤ) < N by rw [hNZ]; exact hdenpos')
  have hleft : 0 < (n : ℝ) * θ - num := by
    rw [hnR, ← hnum]
    exact continuedFraction_lower_error hθ k
  have hright : 0 < (num' : ℝ) - N * θ := by
    rw [hNR, ← hnum']
    exact continuedFraction_upper_error hθ k
  have hdecrease : (num' : ℝ) - N * θ < (n : ℝ) * θ - num := by
    rw [hnR, hNR, ← hnum, ← hnum']
    exact continuedFraction_error_decreases hθ k
  have hdet := (SimpContFract.of θ).determinant (continuedFraction_not_terminated hθ (2 * k))
  change (GenContFract.of θ).nums (2 * k) * (GenContFract.of θ).dens (2 * k + 1) -
    (GenContFract.of θ).dens (2 * k) * (GenContFract.of θ).nums (2 * k + 1) =
      (-1 : ℝ) ^ (2 * k + 1) at hdet
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at hdet
  rw [hnum, hnum', ← hnR, ← hNR] at hdet
  have hdetR : (n : ℝ) * num' - num * N = 1 := by linarith
  have hdetZ : (n : ℤ) * num' - num * N = 1 := by exact_mod_cast hdetR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hprod : 0 < (n : ℝ) * ((num' : ℝ) - N * θ) :=
    mul_pos (by exact_mod_cast hn) hright
  have hscale := le_mul_of_one_le_left hleft.le hN1
  have hsmall : (n : ℝ) * θ - num < 1 := by nlinarith [hdetR]
  have hgap := continuedFraction_den_gap hθ (2 * k - 1)
  have hindex1 : 2 * k - 1 + 1 = 2 * k := by dsimp [k]; omega
  have hindex2 : 2 * k - 1 + 2 = 2 * k + 1 := by dsimp [k]; omega
  rw [hindex1, hindex2, ← hnR, ← hNR] at hgap
  have hfib := GenContFract.succ_nth_fib_le_of_nth_den (v := θ) (n := 2 * k - 1)
    (Or.inr (continuedFraction_not_terminated hθ (2 * k - 1 - 1)))
  rw [hindex1] at hfib
  have hMf : M ≤ Nat.fib (2 * k) :=
    (by dsimp [k]; omega : M ≤ 2 * k).trans (Nat.le_fib_self (by dsimp [k]; omega))
  have hgapM : (M : ℝ) ≤ (N : ℝ) - n :=
    (by exact_mod_cast hMf : (M : ℝ) ≤ Nat.fib (2 * k)).trans (hfib.trans hgap)
  have hnM : n + M ≤ N := by exact_mod_cast (show (n : ℝ) + M ≤ N by linarith)
  exact ⟨n, N, num, num', hn, hnM, hdetZ, hleft, hsmall, hright, hdecrease⟩

end Erdos269Proof

end

/- Inlined local module DependentTripleConvergents. -/
section



/-! The preceding convergent separates every pair at the current scale. -/

namespace Erdos269Proof.DependentTriple

structure ConvergentScale (α : ℝ) where
  previousDenominator : ℕ
  denominator : ℕ
  previousNumerator : ℤ
  numerator : ℤ
  previousPositive : 0 < previousDenominator
  denominatorsOrdered : previousDenominator ≤ denominator
  determinant : (previousDenominator : ℤ) * numerator - previousNumerator * denominator = 1
  previousErrorPositive : 0 < (previousDenominator : ℝ) * α - previousNumerator
  errorPositive : 0 < (numerator : ℝ) - denominator * α
  errorDecreasing : (numerator : ℝ) - denominator * α <
    (previousDenominator : ℝ) * α - previousNumerator

theorem exists_convergentScale {α : ℝ} (hα : Irrational α) (M : ℕ) :
    ∃ s : ConvergentScale α, M < s.denominator := by
  obtain ⟨n, N, a, b, hn, hgap, hdet, herr, _, herr', hdec⟩ :=
    continuedFraction_large_gap_pair hα M
  exact ⟨⟨n, N, a, b, hn, by omega, hdet, herr, herr', hdec⟩, (show M < N by omega)⟩

theorem ConvergentScale.error_bounds {α : ℝ} (s : ConvergentScale α) :
    (s.numerator : ℝ) - s.denominator * α < 1 / s.denominator ∧
      1 / (2 * s.denominator) < (s.previousDenominator : ℝ) * α - s.previousNumerator := by
  have hn := s.previousPositive
  have hle := s.denominatorsOrdered
  have hdet := s.determinant
  have hnR : 0 < (s.previousDenominator : ℝ) := by exact_mod_cast hn
  have hleR : (s.previousDenominator : ℝ) ≤ s.denominator := by exact_mod_cast hle
  have hNR := hnR.trans_le hleR
  have hdetR : (s.previousDenominator : ℝ) * s.numerator -
      s.previousNumerator * (s.denominator : ℝ) = 1 := by exact_mod_cast hdet
  let e := (s.previousDenominator : ℝ) * α - s.previousNumerator
  let f := (s.numerator : ℝ) - s.denominator * α
  have he : 0 < e := s.previousErrorPositive
  have hf : 0 < f := s.errorPositive
  have hfe : f < e := s.errorDecreasing
  have hsum : (s.denominator : ℝ) * e + s.previousDenominator * f = 1 := by
    dsimp [e, f]
    linear_combination hdetR
  have hpos := mul_pos hnR hf
  have hstep := mul_lt_mul_of_pos_left hfe hNR
  have hbound := mul_le_mul_of_nonneg_right hleR hf.le
  constructor
  · exact (lt_div_iff₀ hNR).mpr (by nlinarith)
  · exact (div_lt_iff₀ (by positivity : 0 < 2 * (s.denominator : ℝ))).mpr (by nlinarith)

theorem ConvergentScale.pair_bound_positive {α : ℝ} (s : ConvergentScale α)
    {u v : ℤ} (hu : 0 < u) (hu' : u < s.denominator) :
    (s.previousDenominator : ℝ) * α - s.previousNumerator ≤ |(u : ℝ) * α - v| := by
  let k := u * s.numerator - v * s.denominator
  let l := v * s.previousDenominator - u * s.previousNumerator
  have huEq : u = k * (s.previousDenominator : ℤ) + l * s.denominator := by
    dsimp [k, l]
    linear_combination -u * s.determinant
  have hvEq : v = k * s.previousNumerator + l * s.numerator := by
    dsimp [k, l]
    linear_combination -v * s.determinant
  have hn := s.previousPositive
  have hle := s.denominatorsOrdered
  have hnZ : 0 < (s.previousDenominator : ℤ) := by exact_mod_cast hn
  have hNZ : 0 < (s.denominator : ℤ) := by omega
  have hk : k ≠ 0 := by
    intro hk
    rw [hk, zero_mul, zero_add] at huEq
    by_cases hl : l ≤ 0
    · have := mul_nonpos_of_nonpos_of_nonneg hl hNZ.le
      omega
    · have hL : 1 ≤ l := by omega
      have := mul_le_mul_of_nonneg_right hL hNZ.le
      simp only [one_mul] at this
      omega
  let e := (s.previousDenominator : ℝ) * α - s.previousNumerator
  let f := (s.numerator : ℝ) - s.denominator * α
  have he : 0 < e := s.previousErrorPositive
  have hf : 0 < f := s.errorPositive
  have hcalc : (u : ℝ) * α - v = (k : ℝ) * e - (l : ℝ) * f := by
    have huR : (u : ℝ) = (k : ℝ) * s.previousDenominator + (l : ℝ) * s.denominator := by
      exact_mod_cast huEq
    have hvR : (v : ℝ) = (k : ℝ) * s.previousNumerator + (l : ℝ) * s.numerator := by
      exact_mod_cast hvEq
    dsimp [e, f]
    linear_combination α * huR - hvR
  change e ≤ |(u : ℝ) * α - v|
  rw [hcalc]
  by_cases hkp : 0 < k
  · have hl : l ≤ 0 := by
      by_contra hln
      have hl1 : 1 ≤ l := by omega
      have h1 := mul_le_mul_of_nonneg_right hl1 hNZ.le
      have h2 := mul_nonneg hkp.le hnZ.le
      simp only [one_mul] at h1
      omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hlR : (l : ℝ) ≤ 0 := by exact_mod_cast hl
    have hke := mul_le_mul_of_nonneg_right hkR he.le
    have hlf := mul_nonpos_of_nonpos_of_nonneg hlR hf.le
    exact (show e ≤ (k : ℝ) * e - (l : ℝ) * f by linarith).trans (le_abs_self _)
  · have hkn : k < 0 := lt_of_le_of_ne (le_of_not_gt hkp) hk
    have hl : 0 ≤ l := by
      by_contra hln
      have h1 := mul_nonpos_of_nonpos_of_nonneg hkn.le hnZ.le
      have h2 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hln)) hNZ.le
      omega
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hlR : (0 : ℝ) ≤ l := by exact_mod_cast hl
    have hke := mul_le_mul_of_nonneg_right hkR he.le
    have hlf := mul_nonneg hlR hf.le
    exact (show e ≤ -((k : ℝ) * e - (l : ℝ) * f) by linarith).trans (neg_le_abs _)

theorem ConvergentScale.pair_bound {α : ℝ} (s : ConvergentScale α)
    {u v : ℤ} (hpair : u ≠ 0 ∨ v ≠ 0) (hu : |u| < s.denominator) :
    1 / (2 * (s.denominator : ℝ)) < |(u : ℝ) * α - v| := by
  rcases lt_trichotomy u 0 with hneg | hzero | hpos
  · have hnegpos : 0 < -u := neg_pos.mpr hneg
    have hsmall : -u < (s.denominator : ℤ) := by simpa [abs_of_neg hneg] using hu
    apply s.error_bounds.2.trans_le
    simpa only [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm] using
      (s.pair_bound_positive (v := -v) hnegpos hsmall)
  · subst u
    simp only [ne_eq, not_true_eq_false, false_or] at hpair
    have hvZ : (1 : ℤ) ≤ |v| := by
      rcases lt_or_gt_of_ne hpair with hvneg | hvpos
      · rw [abs_of_neg hvneg]; omega
      · exact (show (1 : ℤ) ≤ v by omega).trans (le_abs_self _)
    have hvR : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast hvZ
    have hN := s.previousPositive.trans_le s.denominatorsOrdered
    have hNR : (1 : ℝ) ≤ s.denominator := by exact_mod_cast hN
    simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg]
    exact ((div_lt_iff₀ (by positivity : 0 < 2 * (s.denominator : ℝ))).mpr
      (show (1 : ℝ) < 1 * (2 * (s.denominator : ℝ)) by linarith)).trans_le hvR
  · have hsmall : u < (s.denominator : ℤ) := by simpa [abs_of_pos hpos] using hu
    exact s.error_bounds.2.trans_le (s.pair_bound_positive hpos hsmall)

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleReturns. -/
section


/-! Return times and transfer of separation to each pair of logarithms. -/

namespace Erdos269Proof.DependentTriple

theorem reference_ratio_affine {a b c : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0) :
    (c : ℝ) * (l₁ / l₃) = -(a : ℝ) - (b : ℝ) * (l₁ / l₂) := by
  field_simp at h ⊢
  linear_combination h

theorem pair_form_affine {D rᵢ sᵢ rⱼ sⱼ x y : ℤ} {l₀ lᵢ lⱼ α : ℝ}
    (hi : lᵢ ≠ 0) (hj : lⱼ ≠ 0)
    (hri : (D : ℝ) * (l₀ / lᵢ) = rᵢ + (sᵢ : ℝ) * α)
    (hrj : (D : ℝ) * (l₀ / lⱼ) = rⱼ + (sⱼ : ℝ) * α) :
    ((D : ℝ) * l₀ / (lᵢ * lⱼ)) * ((x : ℝ) * lᵢ + (y : ℝ) * lⱼ) =
      ((x * sⱼ + y * sᵢ : ℤ) : ℝ) * α + ((x * rⱼ + y * rᵢ : ℤ) : ℝ) := by
  push_cast
  field_simp at hri hrj ⊢
  linear_combination (y : ℝ) * lⱼ * hri + (x : ℝ) * lᵢ * hrj

theorem pair_form_separation {D rᵢ sᵢ rⱼ sⱼ x y : ℤ} {l₀ lᵢ lⱼ α : ℝ}
    (s : ConvergentScale α) (hi : lᵢ ≠ 0) (hj : lⱼ ≠ 0) (h₀ : l₀ ≠ 0) (hD : D ≠ 0)
    (hri : (D : ℝ) * (l₀ / lᵢ) = rᵢ + (sᵢ : ℝ) * α)
    (hrj : (D : ℝ) * (l₀ / lⱼ) = rⱼ + (sⱼ : ℝ) * α)
    (hheight : |x * sⱼ + y * sᵢ| < s.denominator)
    (hform : (x : ℝ) * lᵢ + (y : ℝ) * lⱼ ≠ 0) :
    (1 / (2 * (s.denominator : ℝ))) / |(D : ℝ) * l₀ / (lᵢ * lⱼ)| <
      |(x : ℝ) * lᵢ + (y : ℝ) * lⱼ| := by
  let u := x * sⱼ + y * sᵢ
  let v := -(x * rⱼ + y * rᵢ)
  let factor := (D : ℝ) * l₀ / (lᵢ * lⱼ)
  have hfactor : factor ≠ 0 := div_ne_zero (mul_ne_zero (by exact_mod_cast hD) h₀)
    (mul_ne_zero hi hj)
  have heq : factor * ((x : ℝ) * lᵢ + (y : ℝ) * lⱼ) = (u : ℝ) * α - v := by
    dsimp [factor, u, v]
    rw [Int.cast_neg, sub_neg_eq_add]
    exact pair_form_affine hi hj hri hrj
  have hpair : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hzero
    have hne := mul_ne_zero hfactor hform
    apply hne
    simp [heq, hzero.1, hzero.2]
  have hb := s.pair_bound hpair hheight
  rw [← heq, abs_mul] at hb
  apply (div_lt_iff₀ (abs_pos.mpr hfactor)).mpr
  rw [mul_comm |(x : ℝ) * lᵢ + (y : ℝ) * lⱼ| |factor|]
  exact hb

theorem normalized_pair_separation {D rᵢ sᵢ rⱼ sⱼ x y : ℤ} {l₀ lᵢ lⱼ α E : ℝ}
    (s : ConvergentScale α) (hi : 0 < lᵢ) (hj : 0 < lⱼ) (h₀ : 0 < l₀) (hD : D ≠ 0)
    (hri : (D : ℝ) * (l₀ / lᵢ) = rᵢ + (sᵢ : ℝ) * α)
    (hrj : (D : ℝ) * (l₀ / lⱼ) = rⱼ + (sⱼ : ℝ) * α)
    (hsize : E * (|(sᵢ : ℝ)| + |(sⱼ : ℝ)|) < s.denominator)
    (hheight : max |(x : ℝ)| |(y : ℝ)| < E)
    (hform : (x : ℝ) * lⱼ - (y : ℝ) * lᵢ ≠ 0) :
    ((1 / (2 * (s.denominator : ℝ))) / |(D : ℝ) * l₀ / (lᵢ * lⱼ)|) / lⱼ <
      |(x : ℝ) - lᵢ / lⱼ * y| := by
  have hbound : |((-(y : ℝ)) * (sⱼ : ℝ)) + ((x : ℝ) * (sᵢ : ℝ))| < s.denominator := by
    calc
      _ ≤ |(-(y : ℝ)) * (sⱼ : ℝ)| + |(x : ℝ) * (sᵢ : ℝ)| := abs_add_le ..
      _ ≤ E * |(sⱼ : ℝ)| + E * |(sᵢ : ℝ)| := by
        simp only [abs_mul, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hheight.le) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hheight.le) (abs_nonneg _))
      _ < _ := by linear_combination hsize
  have hboundZ : |(-y) * sⱼ + x * sᵢ| < (s.denominator : ℤ) := by exact_mod_cast hbound
  have hf : ((-y : ℤ) : ℝ) * lᵢ + (x : ℝ) * lⱼ ≠ 0 := by
    simpa only [Int.cast_neg, neg_mul, add_comm, sub_eq_add_neg] using hform
  have hs := pair_form_separation s hi.ne' hj.ne' h₀.ne' hD hri hrj hboundZ hf
  have hlog : |(x : ℝ) - lᵢ / lⱼ * y| * lⱼ = |((-y : ℤ) : ℝ) * lᵢ + (x : ℝ) * lⱼ| := calc
    _ = |((x : ℝ) - lᵢ / lⱼ * y) * lⱼ| := by rw [abs_mul, abs_of_pos hj]
    _ = _ := by
      congr 1
      push_cast
      field_simp
      ring
  exact (div_lt_iff₀ hj).mpr (by rwa [hlog])

theorem grouped_return_integer_relation (a b c N P : ℤ) :
    a * (c^2 * N) + b * (c^2 * P) + c * (-c * (a * N + b * P)) = 0 := by ring

theorem return_third_gap {a b c n₁ n₂ n₃ : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (hc : c ≠ 0)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0)
    (hz : a * n₁ + b * n₂ + c * n₃ = 0) :
    (n₃ : ℝ) * l₃ - (n₁ : ℝ) * l₁ =
      (-(b : ℝ) * l₃ / ((c : ℝ) * l₂)) * ((n₂ : ℝ) * l₂ - (n₁ : ℝ) * l₁) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hzR : (a : ℝ) * n₁ + (b : ℝ) * n₂ + (c : ℝ) * n₃ = 0 := by exact_mod_cast hz
  field_simp at h ⊢
  linear_combination l₂ * l₃ * hzR - (n₁ : ℝ) * h

theorem grouped_return_first_gap {α l₁ l₂ : ℝ} (h₂ : 0 < l₂)
    (hα : α = l₁ / l₂) (s : ConvergentScale α) (c : ℤ) (hc : c ≠ 0) :
    |(((c^2 * s.numerator : ℤ) : ℝ) * l₂) - (((c^2 * s.denominator : ℤ) : ℝ) * l₁)| <
      (c : ℝ)^2 * l₂ / s.denominator := by
  have hlog : l₁ = α * l₂ := by rw [hα, div_mul_cancel₀ _ h₂.ne']
  have heq : (((c^2 * s.numerator : ℤ) : ℝ) * l₂) - (((c^2 * s.denominator : ℤ) : ℝ) * l₁) =
      ((s.numerator : ℝ) - s.denominator * α) * ((c : ℝ)^2 * l₂) := by
    push_cast
    rw [hlog]
    ring
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hpos : 0 < (c : ℝ)^2 * l₂ := by positivity
  rw [heq, abs_of_pos (mul_pos s.errorPositive hpos)]
  calc
    _ < (1 / (s.denominator : ℝ)) * ((c : ℝ)^2 * l₂) :=
      mul_lt_mul_of_pos_right s.error_bounds.1 hpos
    _ = _ := by ring

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTriplePhases. -/
section



/-! Residue isolation and the weighted-average choiceCase for central events. -/

namespace Erdos269Proof.DependentTriple

theorem primitive_phase_residue {a b c : ℤ}
    (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) :
    ∃ n m k : ℤ, -(a * n + b * m) = c * k + 1 := by
  let g := (Int.gcd a b : ℤ)
  have hbez₁ : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  have hbez₂ : 1 = g * Int.gcdA g c + c * Int.gcdB g c := by
    simpa only [g, hprim, Nat.cast_one] using Int.gcd_eq_gcd_ab g c
  refine ⟨-(Int.gcdA a b * Int.gcdA g c), -(Int.gcdB a b * Int.gcdA g c),
    - Int.gcdB g c, ?_⟩
  linear_combination -hbez₂ - Int.gcdA g c * hbez₁

theorem phase_residue_translation {a b c n m k : ℤ}
    (h : -(a * n + b * m) = c * k + 1) (s t : ℤ) :
    -(a * (n + c * s) + b * (m + c * t)) = c * (k - a * s - b * t) + 1 := by
  linear_combination h

theorem isolated_third_phase {a b c n m k : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (hc : c ≠ 0)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0)
    (hphase : -(a * n + b * m) = c * k + 1) :
    (n : ℝ) * (l₁ / l₃) = k + 1 / (c : ℝ) -
      (b : ℝ) / (c : ℝ) * ((n : ℝ) * (l₁ / l₂) - m) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hb := reference_ratio_affine h₁ h₂ h₃ h
  have hk : -((a : ℝ) * n + (b : ℝ) * m) = (c : ℝ) * k + 1 := by exact_mod_cast hphase
  field_simp at hb ⊢
  linear_combination (n : ℝ) * hb + l₂ * l₃ * hk

theorem integer_return_relation_of_small_gaps {a b c n₁ n₂ n₃ : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0)
    (hsmall : |(b : ℝ) / l₂ * ((n₂ : ℝ) * l₂ - (n₁ : ℝ) * l₁)| +
      |(c : ℝ) / l₃ * ((n₃ : ℝ) * l₃ - (n₁ : ℝ) * l₁)| < 1) :
    a * n₁ + b * n₂ + c * n₃ = 0 := by
  have heq : ((a * n₁ + b * n₂ + c * n₃ : ℤ) : ℝ) =
      (b : ℝ) / l₂ * ((n₂ : ℝ) * l₂ - (n₁ : ℝ) * l₁) +
      (c : ℝ) / l₃ * ((n₃ : ℝ) * l₃ - (n₁ : ℝ) * l₁) := by
    push_cast
    field_simp at h ⊢
    linear_combination (n₁ : ℝ) * h
  have hLt : |((a * n₁ + b * n₂ + c * n₃ : ℤ) : ℝ)| < 1 := by
    rw [heq]
    exact (abs_add_le _ _).trans_lt hsmall
  have hZ : |a * n₁ + b * n₂ + c * n₃| < (1 : ℤ) := by exact_mod_cast hLt
  have hbound := abs_lt.mp hZ
  omega

theorem unit_relation_middle_time {l₁ l₂ l₃ : ℝ}
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃)
    (h : 1 / l₁ + 1 / l₂ = 1 / l₃) (n m : ℤ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ((n + m : ℤ) : ℝ) * l₃ = θ * ((n : ℝ) * l₁) + (1 - θ) * ((m : ℝ) * l₂) := by
  have heq : l₃ / l₁ + l₃ / l₂ = 1 := by
    field_simp at h ⊢
    linear_combination h
  refine ⟨l₃ / l₁, div_pos h₃ h₁, ?_, ?_⟩
  · have hc : 0 < l₃ / l₂ := div_pos h₃ h₂
    linarith
  · have hc : 1 - l₃ / l₁ = l₃ / l₂ := by linarith
    rw [hc]
    push_cast
    field_simp

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalScales. -/
section




/-! Common power and logarithmic margins for the focal clock construction. -/

namespace Erdos269Proof.DependentTriple

open Filter
open scoped Topology

theorem exists_focal_power_exponent {κ : ℝ} (hκ : 2 ≤ κ) :
    let k := max 1 ⌈κ⌉₊
    let σ := rotationPowerSaving k
    ∃ b : ℝ, 0 < b ∧ b < 1/20 ∧ (κ+1)*(b/10) < 1 ∧
      -σ/2 + 10*b < -σ/4 ∧ -1 + 9*b + σ/(4*(k : ℝ)) < -σ/4 := by
  intro k σ
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ⟨hσ, hσ'⟩ := rotationPowerSaving_bounds hk
  let b := min (1/100 : ℝ) (min (σ/80) (1/(κ+1)))
  have hκpos : 0 < κ + 1 := by linarith only [hκ]
  have hb : 0 < b := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hb₁ : b ≤ 1/100 := min_le_left _ _
  have hb₂ : b ≤ σ/80 := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b ≤ 1/(κ+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hκb : (κ+1)*b ≤ 1 := by
    have h := (le_div_iff₀ hκpos).mp hb₃
    linarith only [h]
  have hσdiv : σ/(4*(k : ℝ)) ≤ σ/4 := div_le_div_of_nonneg_left hσ.le (by norm_num) (by linarith only [hk₁])
  refine ⟨b, hb, by linarith only [hb₁], by linarith only [hκb], ?_, ?_⟩
  · linarith only [hb₂, hσ]
  · linarith only [hb₁, hσ', hσdiv]

theorem eventually_power_gap_lt_log_gap {A C b K : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hb : 0 < b) :
    ∀ᶠ N : ℝ in atTop, A*N^(-b) < C*(Real.log N)^(-K) := by
  have h := eventually_polylog_deletion_lt_population (p := 0) (q := K) hA hC hb
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with N h hN
  have hN₀ := zero_lt_one.trans hN
  have hL := Real.log_pos hN
  simp only [Real.rpow_zero, mul_one] at h
  have he : A*N^(1-b) = (A*N^(-b))*N := by
    rw [show 1-b = -b+1 by ring, Real.rpow_add hN₀, Real.rpow_one, mul_assoc]
  have hf : C*N/(Real.log N)^K = (C*(Real.log N)^(-K))*N := by
    rw [Real.rpow_neg hL.le]
    ring
  rw [he, hf] at h
  exact (mul_lt_mul_iff_of_pos_right hN₀).mp h

theorem eventually_clock_roster_error_lt_linear {J B U K δ ℓ : ℝ}
    (hJ : 0 < J) (hB : 0 ≤ B) (hU : 0 ≤ U) (hδ : 0 ≤ δ) (hℓ : 0 ≤ ℓ) :
    ∀ᶠ N : ℝ in atTop,
      ((⌈J*Real.log N⌉₊ : ℕ) : ℝ)*ℓ + U*ℓ*(Real.log N)^K + B*Real.log N + 1 + δ < N := by
  let M := max 1 K
  let A := (J+1)*ℓ + U*ℓ + B + 1 + δ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlarge := eventually_polylog_deletion_lt_population (A := A) (C := 1) (ν := 1) (p := M) (q := 0)
    hA (by norm_num) (by norm_num)
  filter_upwards [hlarge, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with N hlarge hL
  let L := Real.log N
  have h₁ : L ≤ L^M := calc
    _ = L^(1 : ℝ) := (Real.rpow_one L).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
  have h₂ : L^K ≤ L^M := Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)
  have h₀ : 1 ≤ L^M := hL.trans h₁
  have hceil : (⌈J*L⌉₊ : ℝ) ≤ (J+1)*L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ J*L by positivity)
    nlinarith only [h, hL]
  have hprod := mul_le_mul_of_nonneg_right hceil hℓ
  have hprod₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (J+1)*ℓ by positivity)
  have hprod₂ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hU hℓ)
  have hprod₃ := mul_le_mul_of_nonneg_left h₁ hB
  have hprod₄ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 1+δ)
  change (⌈J*L⌉₊ : ℝ)*ℓ + U*ℓ*L^K + B*L + 1 + δ < N
  refine lt_of_le_of_lt (b := A*L^M) ?_ ?_
  · dsimp [A]; linarith only [hprod, hprod₁, hprod₂, hprod₃, hprod₄]
  · simpa only [sub_self, Real.rpow_zero, mul_one, one_mul, div_one] using hlarge

theorem eventually_small_return_obeys_relation {a b c : ℤ} {l₁ l₂ l₃ : ℝ} {ε : ℝ → ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0)
    (hrel : (a : ℝ)/l₁ + (b : ℝ)/l₂ + (c : ℝ)/l₃ = 0)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ N : ℝ in atTop, ∀ n m k : ℤ,
      |(m : ℝ)*l₂ - (n : ℝ)*l₁| ≤ ε N → |(k : ℝ)*l₃ - (n : ℝ)*l₁| ≤ ε N →
      a*n + b*m + c*k = 0 := by
  let A := |(b : ℝ)/l₂| + |(c : ℝ)/l₃|
  have hA : 0 ≤ A := by positivity
  have hA' : 0 < A+1 := by positivity
  have hlarge := (tendsto_order.1 hε).2 (1/(A+1)) (by positivity)
  filter_upwards [hlarge] with N hN
  intro n m k hm hk
  apply integer_return_relation_of_small_gaps h₁ h₂ h₃ hrel
  have hg := (lt_div_iff₀ hA').mp hN
  have hprod : A * ε N ≤ (A+1)*ε N :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) ((abs_nonneg _).trans hm)
  calc
    _ ≤ |(b : ℝ)/l₂| * ε N + |(c : ℝ)/l₃| * ε N := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
    _ = A*ε N := by dsimp [A]; ring
    _ ≤ (A+1)*ε N := hprod
    _ < 1 := by linarith only [hg]

end Erdos269Proof.DependentTriple

end

/- Inlined local module ForcingClockScales. -/
section




/-! Polylogarithmic widths fund the genuine common clock words. -/

namespace Erdos269Proof

open Filter

private theorem eventually_clock_log_power_lt {C D a b : ℝ}
    (hC : 0 ≤ C) (hD : 0 < D) (hab : a < b) :
    ∀ᶠ Y : ℝ in atTop, C * (Real.log Y) ^ a < D * (Real.log Y) ^ b := by
  have h := eventually_forcing_finite_powers_dominate (J := Unit)
    (fun _ => C) (fun _ => a) hD (fun _ => hC) (fun _ => hab)
  exact Real.tendsto_log_atTop.eventually (by simpa using h)

theorem eventually_forcing_common_word_scales (P : Finset ℕ)
    {c κ ℓ B E D : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hB : 0 < B) (hE : 0 < E) (hDκ : κ < D) (hD₁ : 1 < D) :
    ∀ᶠ Y : ℝ in atTop,
      let A := B * Real.log Y
      let ε := E * (Real.log Y) ^ (-D)
      let H := ⌈(A + 2) / ℓ⌉₊
      0 < H ∧ 0 < ε ∧ 2 * ε ≤ A ∧ A + 1 + ε ≤ (H : ℝ) * ℓ ∧
        3 * ε < bareClockGap c κ H ∧
        2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1) := by
  let C := (B + 2) / ℓ + 1
  let V := (P.card : ℝ) * (2 * C + 1) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hcut := eventually_clock_log_power_lt hE.le (lt_min zero_lt_one (half_pos hB))
    (by linarith : -D < 0)
  have hgap := eventually_clock_log_power_lt (C := 3 * E) (D := c * (2 * C) ^ (-κ))
    (by positivity) (by positivity) (neg_lt_neg hDκ)
  have hcard := eventually_clock_log_power_lt (C := 2 * E) (D := V⁻¹) (b := -1)
    (by positivity) (inv_pos.mpr hV) (neg_lt_neg hD₁)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlog, hcut, hgap, hcard] with Y hlog hcut hgap hcard
  dsimp only
  let A := B * Real.log Y
  let ε := E * (Real.log Y) ^ (-D)
  let H := ⌈(A + 2) / ℓ⌉₊
  have hlog₀ : 0 < Real.log Y := zero_lt_one.trans_le hlog
  have hA : 0 < A := mul_pos hB hlog₀
  have hε : 0 < ε := mul_pos hE (Real.rpow_pos_of_pos hlog₀ _)
  have hceil : (A + 2) / ℓ ≤ (H : ℝ) := Nat.le_ceil _
  have hH : 0 < H := by exact Nat.one_le_ceil_iff.mpr (by positivity)
  have hHcap : (H : ℝ) ≤ C * Real.log Y := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ (A + 2) / ℓ by positivity)).le.trans
    have h := mul_le_mul_of_nonneg_right hlog (show (0 : ℝ) ≤ 2 / ℓ + 1 by positivity)
    calc
      _ = (B / ℓ) * Real.log Y + (2 / ℓ + 1) := by dsimp [A]; ring
      _ ≤ (B / ℓ) * Real.log Y + (Real.log Y) * (2 / ℓ + 1) :=
        (add_le_add) le_rfl (by simpa using h)
      _ = _ := by dsimp [C]; ring
  have hεcap : ε ≤ min 1 (B / 2) := by
    simpa only [Real.rpow_zero, mul_one] using hcut.le
  refine ⟨hH, hε, ?_, ?_, ?_, ?_⟩
  · have h := hεcap.trans (min_le_right _ _)
    linarith only [h, mul_le_mul_of_nonneg_left hlog hB.le]
  · have h := (div_le_iff₀ hℓ).mp hceil
    linarith only [h, hεcap.trans (min_le_left _ _)]
  · change 3 * ε < c * (2 * (H : ℝ)) ^ (-κ)
    have hp : c * (2 * C) ^ (-κ) * (Real.log Y) ^ (-κ) ≤ c * (2 * (H : ℝ)) ^ (-κ) := by
      rw [mul_assoc, ← Real.mul_rpow (by positivity) hlog₀.le,
        show 2 * C * Real.log Y = 2 * (C * Real.log Y) by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by exact_mod_cast (show 0 < 2 * H by omega))
        (mul_le_mul_of_nonneg_left hHcap (by norm_num)) (neg_nonpos.mpr hκ)) hc.le
    exact (by dsimp [ε]; linarith only [hgap] : 3 * ε < _).trans_le hp
  · have hR : (((clockOffsetRoster P H).card : ℝ) + 1) ≤ V * Real.log Y := by
      rw [clockOffsetRoster_card]
      push_cast
      dsimp only [V]
      have h₁ := mul_le_mul_of_nonneg_left hHcap (show (0 : ℝ) ≤ 2 * P.card by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (P.card : ℝ) + 1 by positivity)
      linarith only [h₁, h₂]
    apply (by dsimp [ε]; linarith only [hcard] : 2 * ε < V⁻¹ * (Real.log Y) ^ (-1 : ℝ)).trans_le
    rw [Real.rpow_neg_one, ← mul_inv, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hR

theorem eventually_forcing_auxiliary_phase_margins {c κ CA CB a b Cshort Clong u v : ℝ}
    (hc : 0 < c) (hκ : 0 ≤ κ) (hCA : 0 < CA) (hCB : 0 < CB)
    (hCshort : 0 ≤ Cshort) (hClong : 0 ≤ Clong) (hu : 0 < u) (hv : κ * b < v) :
    ∀ᶠ Y : ℝ in atTop, ∀ A₀ B : ℝ,
      1 ≤ A₀ → A₀ ≤ CA * (Real.log Y) ^ a → 1 ≤ B → B ≤ CB * Y ^ b →
      Cshort * Y ^ (-u) ≤ c * A₀ ^ (-κ) ∧ Clong * Y ^ (-v) ≤ c * B ^ (-κ) := by
  have hAscale : 0 < c * CA ^ (-κ) := by positivity
  have hBscale : 0 < c * CB ^ (-κ) := by positivity
  have hshort := DependentTriple.eventually_power_gap_lt_log_gap
    (K := a * κ) hCshort hAscale hu
  have hlong := eventually_forcing_finite_powers_dominate (J := Unit)
    (fun _ => Clong) (fun _ => -v) (goalPower := -(b * κ)) hBscale (fun _ => hClong)
    (fun _ => by nlinarith only [hv])
  filter_upwards [eventually_gt_atTop (1 : ℝ), hshort, hlong] with Y hY hshort hlong
  intro A₀ B hA₀ hAcap hB hBcap
  have hy := zero_lt_one.trans hY
  have hl := Real.log_pos hY
  constructor
  · apply hshort.le.trans
    calc
      _ = c * (CA * (Real.log Y) ^ a) ^ (-κ) := by
        rw [Real.mul_rpow hCA.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le]
        rw [show a * -κ = -(a * κ) by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hA₀) hAcap (neg_nonpos.mpr hκ)) hc.le
  · have hlong' : Clong * Y ^ (-v) ≤ c * CB ^ (-κ) * Y ^ (-(b * κ)) := by
      simpa using hlong.le
    apply hlong'.trans
    calc
      _ = c * (CB * Y ^ b) ^ (-κ) := by
        rw [Real.mul_rpow hCB.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le]
        rw [show b * -κ = -(b * κ) by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hB) hBcap (neg_nonpos.mpr hκ)) hc.le

end Erdos269Proof

end

/- Inlined local module ForcingClockPreband. -/
section



/-! Choice of the short backward clock before a multiplier band is selected. -/

namespace Erdos269Proof

open Filter

structure ForcingClockPreband (P : Finset ℕ) (ref : P) (Y B ℓ D c κ : ℝ) where
  short : P → ℤ
  U : ℕ
  negative : ∀ p, short p < 0
  height : ∀ p, ⌈(B * Real.log Y + 2) / ℓ⌉₊ + (short p).natAbs ≤ U
  spread : ∀ p, |forcingClockRelativePhase ref short p| ≤ (Real.log Y) ^ (-D) / 4
  buffer : 1 ≤ B * Real.log Y
  tolerance_le_one : (Real.log Y) ^ (-D) ≤ 1
  H_pos : 0 < ⌈(B * Real.log Y + 2) / ℓ⌉₊
  tolerance_pos : 0 < (Real.log Y) ^ (-D)
  middle_le_buffer : 2 * (Real.log Y) ^ (-D) ≤ B * Real.log Y
  aperture : B * Real.log Y + 1 + (Real.log Y) ^ (-D) ≤
    (⌈(B * Real.log Y + 2) / ℓ⌉₊ : ℕ) * ℓ
  separation : 3 * (Real.log Y) ^ (-D) < bareClockGap c κ ⌈(B * Real.log Y + 2) / ℓ⌉₊
  roster : 2 * (Real.log Y) ^ (-D) <
    1 / (((clockOffsetRoster P ⌈(B * Real.log Y + 2) / ℓ⌉₊).card : ℝ) + 1)

theorem exists_eventually_forcing_clock_preband {P : Finset ℕ} (ref : P)
    {B ℓ M D c κ : ℝ} (hB : 0 < B) (hℓ : 0 < ℓ) (hc : 0 < c) (hκ : 0 ≤ κ)
    (hDκ : κ < D) (hD₁ : 1 < D)
    (hperiod : ∀ p : P, ℓ ≤ Real.log (p : ℕ) ∧ Real.log (p : ℕ) ≤ M) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ setup : ForcingClockPreband P ref Y B ℓ D c κ,
        (setup.U : ℝ) ≤ C_U * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) := by
  obtain ⟨C, hC, hshort⟩ :=
    exists_forcing_backward_clock_at_scale (fun p : P => Real.log (p : ℕ)) ref hℓ hperiod
  let C_H := (B + 2) / ℓ + 1
  refine ⟨C_H + C + 1, by dsimp [C_H]; positivity, ?_⟩
  have hscales := eventually_forcing_common_word_scales P hc hκ hℓ hB
    (show (0 : ℝ) < 1 by norm_num) hDκ hD₁
  have hlarge := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 B⁻¹))
  filter_upwards [hscales, hlarge] with Y hs hlarge
  let Z := Real.log Y
  let H := ⌈(B * Z + 2) / ℓ⌉₊
  let e := (P.card : ℝ) * (D + 1)
  have hZ₄ : 4 ≤ Z := (le_max_left _ _).trans hlarge
  have hZ : 1 ≤ Z := by linarith only [hZ₄]
  have hZ₀ : 0 < Z := by linarith only [hZ₄]
  have hBcap : 1 ≤ B * Z := by
    rw [← mul_inv_cancel₀ hB.ne']
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlarge) hB.le
  have htemp : Z ^ (-D) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hZ (by linarith only [hD₁])
  have hpow : Z ^ (-(D + 1)) ≤ Z ^ (-D) / 4 := by
    rw [show -(D + 1) = -D + (-1) by ring, Real.rpow_add hZ₀, Real.rpow_neg_one]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hZ₄
    rw [one_div, one_div] at h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hZ₀.le _)
  obtain ⟨short, hshort⟩ := hshort (Q := 1) (K := 1) (Z := Z) (β := D + 1) (γ := 0)
    (by norm_num) hZ (by linarith only [hD₁]) (by norm_num) (by simp)
  have hcshort (p : P) : |(short p : ℝ)| ≤ C * Z ^ e := by
    simpa [e] using (hshort p).2.2.1
  have hHcap : (H : ℝ) ≤ C_H * Z := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ (B * Z + 2) / ℓ by positivity)).le.trans
    have h := mul_le_mul_of_nonneg_right hZ (show (0 : ℝ) ≤ 2 / ℓ + 1 by positivity)
    calc
      _ = B / ℓ * Z + (2 / ℓ + 1) := by ring
      _ ≤ B / ℓ * Z + Z * (2 / ℓ + 1) := by simpa using add_le_add_left h (B / ℓ * Z)
      _ = _ := by dsimp [C_H]; ring
  have hcard : (1 : ℝ) ≤ P.card := by
    exact_mod_cast (show 1 ≤ P.card from Finset.card_pos.mpr ⟨(ref : ℕ), ref.property⟩)
  have he : 1 ≤ e := by
    dsimp [e]
    exact (show 1 ≤ D + 1 by linarith only [hD₁]).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard (by linarith only [hD₁] : 0 ≤ D + 1))
  have hZpow : Z ≤ Z ^ e := by
    simpa using Real.rpow_le_rpow_of_exponent_le hZ he
  let U := H + ⌈C * Z ^ e⌉₊
  obtain ⟨hH, hε, hmiddle, haperture, hsep, hroster⟩ := hs
  simp only [one_mul] at hε hmiddle haperture hsep hroster
  refine ⟨⟨short, U, fun p => (hshort p).1, ?_, ?_, hBcap, htemp,
    hH, hε, hmiddle, haperture, hsep, hroster⟩, ?_⟩
  · intro p
    apply Nat.add_le_add_left
    have hp := (hcshort p).trans (Nat.le_ceil (C * Z ^ e))
    rw [abs_of_neg (by exact_mod_cast (hshort p).1)] at hp
    have hnegative := (hshort p).1
    have heq : -short p = ((short p).natAbs : ℤ) := by omega
    rw [← Int.cast_neg, heq] at hp
    exact_mod_cast hp
  · intro p
    rw [forcingClockRelativePhase_apply]
    simpa only [mul_comm] using (hshort p).2.2.2.le.trans hpow
  · change (U : ℝ) ≤ _
    dsimp [U]
    push_cast
    have hu := (Nat.ceil_lt_add_one (show 0 ≤ C * Z ^ e by positivity)).le
    have h₁ := hHcap.trans (mul_le_mul_of_nonneg_left hZpow (by dsimp [C_H]; positivity))
    have h₂ : 1 ≤ Z ^ e := hZ.trans hZpow
    change _ ≤ (C_H + C + 1) * Z ^ e
    linarith only [hu, h₁, h₂]

end Erdos269Proof

end

/- Inlined local module ForcingLiteralArcSize. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Uniform size of the literal left, central and right terminal arc roster. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

def forcingCommonLiteralEvents (P : Finset ℕ) (H : ℕ) (left middle right : ℝ) : Finset (P × ℤ) :=
  forcingLiteralEvents (bareClockWord P H left (-middle)) (bareClockWord P H middle right)

theorem mem_forcingCommonLiteralEvents {P : Finset ℕ} {H : ℕ} {left middle right : ℝ}
    (a : P × ℤ) :
    a ∈ forcingCommonLiteralEvents P H left middle right ↔
      a ∈ bareClockWord P H left (-middle) ∨ a.2 = 0 ∨ a ∈ bareClockWord P H middle right :=
  mem_forcingLiteralEvents _ _ a

theorem forcingCommonLiteralEvents_subset (P : Finset ℕ) (H : ℕ) (left middle right : ℝ) :
    forcingCommonLiteralEvents P H left middle right ⊆ clockOffsetRoster P H := by
  intro a ha
  rcases (mem_forcingLiteralEvents _ _ a).mp ha with h | h | h
  · exact (mem_bareClockWord.mp h).1
  · simp [mem_clockOffsetRoster, h]
  · exact (mem_bareClockWord.mp h).1

def forcingCommonArcRosterConstant (r bands L : ℕ) : ℝ :=
  r * (2 : ℝ) ^ L * mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands)

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

theorem literalAllKeys_common_card (H L U : ℕ) (left middle right : ℝ)
    (long : List (P → ℤ)) (short : P → ℤ)
    (hL : long.length ≤ L) (hU : ∀ q, (short q).natAbs ≤ U) :
    ((G.literalAllKeys (forcingCommonLiteralEvents P H left middle right) long short).card : ℝ) ≤
      forcingCommonArcRosterConstant r bands L * (2 * (H : ℝ) + 1) * U := by
  have hP : P.card = r := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr p).symm
  have he := (Finset.card_le_card (forcingCommonLiteralEvents_subset P H left middle right))
  rw [clockOffsetRoster_card, hP] at he
  have hpow (j k : ℕ) (hle : j ≤ k) : 2 ^ j ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) hle
  have h := (G.literalAllKeys_card _ long short U (fun a _ => hU a.1)).trans
    (Nat.mul_le_mul he (Nat.mul_le_mul
      (Nat.mul_le_mul (hpow _ _ hL) (le_refl U))
      (Nat.mul_le_mul (le_refl (mainPrimeRosterBound r bands)) (hpow _ _ G.clock_count))))
  have hc : ((G.literalAllKeys (forcingCommonLiteralEvents P H left middle right) long short).card : ℝ)
      ≤ (r * (2 * H + 1) * (2 ^ L * U *
        (mainPrimeRosterBound r bands * 2 ^ (r * mainPrimeRosterBound r bands))) : ℕ) := by
    exact_mod_cast h
  convert hc using 1
  push_cast
  unfold forcingCommonArcRosterConstant
  ring

theorem literalAllKeys_polylog (H L U : ℕ) (left middle right : ℝ)
    (long : List (P → ℤ)) (short : P → ℤ) (hL : long.length ≤ L)
    (hU : ∀ q, (short q).natAbs ≤ U)
    {CH CU hPow uPow : ℝ} (hY : 1 < Y)
    (hHcap : 2 * (H : ℝ) + 1 ≤ CH * (Real.log Y) ^ hPow)
    (hUcap : (U : ℝ) ≤ CU * (Real.log Y) ^ uPow) :
    ((G.literalAllKeys (forcingCommonLiteralEvents P H left middle right) long short).card : ℝ) ≤
      (forcingCommonArcRosterConstant r bands L * CH * CU) * (Real.log Y) ^ (hPow + uPow) := by
  have hC : 0 ≤ forcingCommonArcRosterConstant r bands L := by
    unfold forcingCommonArcRosterConstant
    positivity
  calc
    _ ≤ forcingCommonArcRosterConstant r bands L * (2 * (H : ℝ) + 1) * U :=
      G.literalAllKeys_common_card H L U left middle right long short hL hU
    _ ≤ forcingCommonArcRosterConstant r bands L *
        (CH * (Real.log Y) ^ hPow) * (CU * (Real.log Y) ^ uPow) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hHcap hC) hUcap (by positivity)
          (mul_nonneg hC ((by positivity : 0 ≤ 2 * (H : ℝ) + 1).trans hHcap))
    _ = _ := by rw [Real.rpow_add (Real.log_pos hY)]; ring

theorem literalAllKeys_preband_polylog (q : P) {Buf δ D sep κ : ℝ}
    (setup : ForcingClockPreband P q Y Buf δ D sep κ)
    (L : ℕ) (left middle right : ℝ) (long : List (P → ℤ)) (hL : long.length ≤ L)
    {CU : ℝ} (hY : 1 < Y)
    (hUcap : (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (D + 1))) :
    let H := ⌈(Buf * Real.log Y + 2) / δ⌉₊
    ((G.literalAllKeys (forcingCommonLiteralEvents P H left middle right) long setup.short).card : ℝ) ≤
      (3 * forcingCommonArcRosterConstant r bands L * CU ^ 2) *
        (Real.log Y) ^ (2 * (P.card : ℝ) * (D + 1)) := by
  let H := ⌈(Buf * Real.log Y + 2) / δ⌉₊
  have hHU : H ≤ setup.U := (Nat.le_add_right _ _).trans (setup.height q)
  have h1 : (1 : ℝ) ≤ (setup.U : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt setup.H_pos).trans hHU
  have h2 : (H : ℝ) ≤ setup.U := by exact_mod_cast hHU
  have he : 2 * (H : ℝ) + 1 ≤ (3 * CU) * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) := by
    linarith only [h1,h2,hUcap]
  have hb := G.literalAllKeys_polylog H L setup.U left middle right long setup.short hL
    (fun j => (Nat.le_add_left _ _).trans (setup.height j)) hY he hUcap
  dsimp only
  convert hb using 1 <;> ring_nf

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module ForcingClockSourceLabels. -/
section


/-! The actual buffer offsets lie in the source stages' short-label domains. -/

namespace Erdos269Proof

theorem forcing_buffer_short_label_range {P : Finset ℕ} {H short j : ℕ} {left right : ℝ}
    {a : P × ℤ} (ha : a ∈ bareClockWord P H left right) (hj : j < short) :
    -((H + short : ℕ) : ℤ) ≤ a.2 - (j : ℤ) ∧ a.2 - (j : ℤ) ≤ (H + short : ℕ) := by
  have h := abs_le.mp (mem_clockOffsetRoster.mp (mem_bareClockWord.mp ha).1)
  have h' : -(H : ℤ) ≤ a.2 ∧ a.2 ≤ (H : ℤ) := by exact_mod_cast h
  omega

theorem forcing_left_short_label_negative {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {I : Type*} {reference : I → ℝ} {center : I → P → ℤ}
    {H : ℕ} {A middle ε : ℝ} (packet : NoncentralClockPacket P reference center H A middle ε)
    {short j : ℕ} {a : P × ℤ} (ha : a ∈ bareClockWord P H packet.leftCut (-middle)) (hj : j < short) :
    -((H + short : ℕ) : ℤ) ≤ a.2 - (j : ℤ) ∧ a.2 - (j : ℤ) ≤ -1 := by
  refine ⟨(forcing_buffer_short_label_range ha hj).1, ?_⟩
  have hmiddle : 0 ≤ middle := by linarith only [packet.center_order]
  have hbare : bareClockOffset a < 0 := ((mem_bareClockWord.mp ha).2.2).trans_le
    (neg_nonpos.mpr hmiddle)
  have hlog : 0 < Real.log (a.1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (hP a.1 a.1.property).one_lt)
  have hneg : (a.2 : ℝ) < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hn hlog.le)) hbare
  have hneg' : a.2 < 0 := by exact_mod_cast hneg
  omega

end Erdos269Proof


end

/- Inlined local module ForcingSourceTerminalCancellation. -/
section



/-! A balanced recursive source word gives the actual zero digits on the left buffer. -/

namespace Erdos269Proof

theorem forcing_source_physical_horizontal_zero {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {ι X : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (base : X → P → ℤ) (x : Fin 4 → X)
    (short : P → ℤ) (main : List (P → ℤ)) (a : P × ℤ) (hshort : short a.1 < 0) :
    let word := forcingSourcePhysicalFactors slots clock amp steps μ short main
    let Copies := Fin (forcingPacketTerms word).length
    let root := fun (y : X) h m => ownClockPacket
      ((main.map (forcingOwnClock a.1)).map (fun e => m * e))
      (forcingSmoothOwnCount (P.erase (a.1 : ℕ)) (a.1 : ℕ)) (base y a.1 + h)
    let reduced (i : Fin 4) (j : ℕ) :=
      recursiveSourceWord slots (fun k j => clock k j a.1) amp root steps (x i)
        (a.2 - (j : ℤ)) μ
    (∀ (i : Fin 4) (d : Copies), 0 ≤ (base (x i) + forcingPacketShift word d) a.1 + a.2) →
    (∀ j ∈ Finset.range (short a.1).natAbs, reduced 0 j + reduced 3 j = reduced 1 j + reduced 2 j) →
    (∑ k : Fin 4 × Copies, (forcingHorizontalWeight (forcingPacketSign word) k : ℝ) *
      (primeClockDigit P (clockCopyEvent (base (x k.1) + forcingPacketShift word k.2) a)).2) = 0 := by
  intro word Copies root reduced hlive hbalanced
  let J := Finset.range (short a.1).natAbs
  let sums (i : Fin 4) := ∑ j ∈ J, reduced i j
  have hdigit (i : Fin 4) : forcingCopySum (forcingPacketSign word) (fun d =>
      (primeClockDigit P (clockCopyEvent (base (x i) + forcingPacketShift word d) a)).2) =
      ((-(sums i) : ℤ) : ℝ) :=
    forcing_source_physical_digit_eq_recursive hP slots clock amp steps μ base (x i) short main a hshort
      (hlive i)
  have hsum : sums 0 + sums 3 = sums 1 + sums 2 := by
    dsimp only [sums]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hbalanced
  have hR : (sums 0 : ℝ) + (sums 3 : ℝ) = (sums 1 : ℝ) + (sums 2 : ℝ) := by
    exact_mod_cast hsum
  rw [forcingHorizontalWeight_sum, hdigit 3, hdigit 1, hdigit 2, hdigit 0]
  simp only [Int.cast_neg]
  linarith only [hR]

theorem forcing_source_packet_left_zero {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {ι X : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (base : X → P → ℤ) (x : Fin 4 → X)
    (short : P → ℤ) (main : List (P → ℤ)) (hshort : ∀ p, short p < 0)
    {H : ℕ} {A middle ε : ℝ} :
    let word := forcingSourcePhysicalFactors slots clock amp steps μ short main
    let Copies := Fin (forcingPacketTerms word).length
    let center (i : Fin 4 × Copies) := base (x i.1) + forcingPacketShift word i.2
    ∀ {reference : Fin 4 × Copies → ℝ}
      (packet : NoncentralClockPacket P reference center H A middle ε),
      (∀ (i : Fin 4 × Copies) p, (H : ℤ) < center i p) →
      (∀ (p : P) (h : ℤ), -((H + (short p).natAbs : ℕ) : ℤ) ≤ h → h ≤ -1 →
        let root := fun (y : X) u m => ownClockPacket
          ((main.map (forcingOwnClock p)).map (fun e => m * e))
          (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) (base y p + u)
        let reduced (i : Fin 4) := recursiveSourceWord slots (fun k j => clock k j p)
          amp root steps (x i) h μ
        reduced 0 + reduced 3 = reduced 1 + reduced 2) →
      ∀ a ∈ bareClockWord P H packet.leftCut (-middle),
        (∑ i, (forcingHorizontalWeight (forcingPacketSign word) i : ℝ) *
          (primeClockDigit P (clockCopyEvent (center i) a)).2) = 0 := by
  intro word Copies center reference packet hheight hbalance a ha
  apply forcing_source_physical_horizontal_zero hP slots clock amp steps μ base x short main a (hshort a.1)
  · intro i d
    have hh := hheight (i, d) a.1
    change (H : ℤ) < base (x i) a.1 + forcingPacketShift word d a.1 at hh
    have hn := (abs_le.mp (mem_clockOffsetRoster.mp (mem_bareClockWord.mp ha).1)).1
    have hn' : -(H : ℤ) ≤ a.2 := by exact_mod_cast hn
    change 0 ≤ base (x i) a.1 + forcingPacketShift word d a.1 + a.2
    omega
  · intro j hj
    obtain ⟨hlo, hhi⟩ := forcing_left_short_label_negative hP packet ha (Finset.mem_range.mp hj)
    exact hbalance a.1 (a.2 - (j : ℤ)) hlo hhi

end Erdos269Proof

end

/- Inlined local module ForcingAdaptiveLeftPacket. -/
section



/-! The balanced row counts give zero digits in the exact packet's left buffer. -/
namespace Erdos269Proof.SourceStageRealizedTrace

noncomputable def forcingPrimeClock {r : ℕ} {P : Finset ℕ} {X ι : Type*}
    {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) X ι steps M U arity scaleCap shiftCap ampCap stepCap)
    (labels : Fin r ≃ P) (k : ℕ) (a : ι) (p : P) : ℤ :=
  run.clock k a (labels.symm p)

theorem packet_left_zero_of_row_balance
    {r : ℕ} {P : Finset ℕ} {X ι : Type*}
    {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) X ι steps M U arity scaleCap shiftCap ampCap stepCap)
    (labels : Fin r ≃ P) (hP : ∀ p ∈ P, p.Prime)
    (μ : ℤ) (base : X → P → ℤ) (x : Fin 4 → X)
    (short : P → ℤ) (main word : List (P → ℤ)) (hshort : ∀ p, short p < 0)
    (hword : word = forcingSourcePhysicalFactors run.slots (run.forcingPrimeClock labels)
      run.amplifier steps μ short main)
    {H : ℕ} {A middle ε : ℝ} (hcap : ∀ p, H + (short p).natAbs ≤ U) :
    let Copies := Fin (forcingPacketTerms word).length
    let center (i : Fin 4 × Copies) := base (x i.1) + forcingPacketShift word i.2
    ∀ {reference : Fin 4 × Copies → ℝ}
      (packet : NoncentralClockPacket P reference center H A middle ε),
      (∀ i p, (H : ℤ) < center i p) →
      (∀ (row : Fin r) (u : ℤ), -(U : ℤ) ≤ u → u ≤ -1 →
        let p := labels row
        let root := fun (y : X) h m => ownClockPacket
          ((main.map (forcingOwnClock p)).map (fun e => m * e))
          (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) (base y p + h)
        let value := fun i => recursiveSourceWord run.slots (fun k a => run.clock k a row)
          run.amplifier root steps (x i) u μ
        value 0 + value 3 = value 1 + value 2) →
      ∀ a ∈ bareClockWord P H packet.leftCut (-middle),
        (∑ i, (forcingHorizontalWeight (forcingPacketSign word) i : ℝ) *
          (primeClockDigit P (clockCopyEvent (center i) a)).2) = 0 := by
  subst word
  intro Copies center reference packet hcenter hbalance
  apply forcing_source_packet_left_zero hP run.slots (run.forcingPrimeClock labels) run.amplifier
    steps μ base x short main hshort packet hcenter
  intro p u hlo hhi
  have hH : ((H + (short p).natAbs : ℕ) : ℤ) ≤ U := by exact_mod_cast hcap p
  have hU : -(U : ℤ) ≤ u := (neg_le_neg hH).trans hlo
  simpa only [Equiv.apply_symm_apply, forcingPrimeClock] using hbalance (labels.symm p) u hU hhi

end Erdos269Proof.SourceStageRealizedTrace

end

/- Inlined local module ForcingClockSourceScaleCaps. -/
section


/-! The amplifier envelope controls every actual long factor and the initial main scale. -/
namespace Erdos269Proof

private theorem sourceStageInitialScale_shift_le (amp cap : ℕ → ℤ)
    {i n : ℕ} {μ : ℤ}
    (hamp : ∀ k, i ≤ k → k < i + n → 0 ≤ amp k)
    (hcap : ∀ k, i ≤ k → k < i + n → amp k * cap (k + 1) ≤ cap k)
    (hμ : μ ≤ cap (i + n)) :
    sourceStageInitialScale (fun k => amp (i + k)) n μ ≤ cap i := by
  induction n generalizing μ with
  | zero => simpa only [sourceStageInitialScale, Nat.add_zero] using hμ
  | succ n ih =>
    rw [sourceStageInitialScale]
    have hn₁ : i + n < i + (n + 1) := by omega
    have heq : i + (n + 1) = i + n + 1 := by omega
    rw [heq] at hμ
    apply ih (fun k hk hkn => hamp k hk (hkn.trans hn₁)) (fun k hk hkn => hcap k hk (hkn.trans hn₁))
    exact (mul_le_mul_of_nonneg_left hμ (hamp (i + n) (by omega) hn₁)).trans
      (hcap (i + n) (by omega) hn₁)

theorem sourceStageInitialScale_le_of_caps (amp cap : ℕ → ℤ)
    {steps : ℕ} {μ : ℤ} (hamp : ∀ k < steps, 0 ≤ amp k)
    (hcap : ∀ k < steps, amp k * cap (k + 1) ≤ cap k) (hμ : μ ≤ cap steps) :
    sourceStageInitialScale amp steps μ ≤ cap 0 := by
  simpa only [Nat.zero_add] using sourceStageInitialScale_shift_le amp cap (i := 0) (n := steps)
    (fun k _ hk => hamp k (by simpa only [Nat.zero_add] using hk))
    (fun k _ hk => hcap k (by simpa only [Nat.zero_add] using hk))
    (by simpa only [Nat.zero_add] using hμ)

theorem sourceStageFactorScale_le_of_caps (amp cap : ℕ → ℤ)
    {steps : ℕ} {μ : ℤ} (hamp : ∀ k < steps, 0 ≤ amp k)
    (hcap : ∀ k < steps, amp k * cap (k + 1) ≤ cap k) (hμ : μ ≤ cap steps)
    {k : ℕ} (hk : k < steps) :
    sourceStageFactorScale amp steps μ k ≤ cap (k + 1) := by
  have hlen : k + 1 + (steps - (k + 1)) = steps := by omega
  unfold sourceStageFactorScale
  exact sourceStageInitialScale_shift_le amp cap
    (fun a _ ha => hamp a (hlen ▸ ha)) (fun a _ ha => hcap a (hlen ▸ ha)) (hlen.symm ▸ hμ)

/-- A source stage measures its error against its own row. The common clock uses one fixed row. -/
theorem forcingClockRelativePhase_of_owner {P : Finset ℕ} (owner ref : P)
    (clock : P → ℤ) {ε : ℝ}
    (hphase : ∀ p : P, |forcingClockRelativePhase owner clock p| ≤ ε) (p : P) :
    |forcingClockRelativePhase ref clock p| ≤ 2 * ε := by
  have he : forcingClockRelativePhase ref clock p =
      forcingClockRelativePhase owner clock p - forcingClockRelativePhase owner clock ref := by
    simp only [forcingClockRelativePhase_apply]
    ring
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add (hphase p) (hphase ref))).trans_eq (by ring)

end Erdos269Proof

end

/- Inlined local module SourcePolarityConePreparation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Prepare real cone plans from the signed frozen packet and a preclock grid. -/
namespace Erdos269Proof

open scoped BigOperators

namespace SourceFrozenPolarData
namespace PreclockGrid

variable {X F P R ι : Type*} {k : ℕ}
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R] [DecidableEq R] [DecidableEq ι]
  {D : SourceFrozenPolarData X F P R k}
  {Y η L envelope : ℝ} {top : ℕ} (grid : D.PreclockGrid Y η L envelope top)
  {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι}
  {e : ι → ℤ} {d : ι → Fin k → ℤ} {Q : ℕ}

/-- The geometric choice of the clocks is supplied only after the width tuple is fixed. -/
structure ClockSlots (allowed : ℤ → Prop) (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (Q : ℕ) where
  slot : D.Basis → (Fin k → ℕ) → ι
  injectiveOn : ∀ I, Set.InjOn (slot I) {t | ∀ j, t j ≤ grid.initial I j}
  available : ∀ I t, (∀ j, t j ≤ grid.initial I j) → grid.short I t → slot I t ∈ U
  modulus : ∀ I t, (∀ j, t j ≤ grid.initial I j) → grid.short I t → (Q : ℤ) ∣ e (slot I t)
  floor : ∀ I t, (∀ j, t j ≤ grid.initial I j) → grid.short I t →
    ∀ j, Y ^ (-L) ≤ grid.width (t j) * Y ^ η
  contracts : ∀ I t, (∀ j, t j ≤ grid.initial I j) → grid.short I t →
    ∀ (m : ℤ), allowed m → ∀ j,
      |(m : ℝ) * (D.polarRows I (fun _ _ => ∅)).increment (e (slot I t)) (d (slot I t)) j| ≤
        grid.width (t j) * Y ^ (-2 * η)

/-- Resolve the stopped leaves on the same domain as the prepared cone. -/
structure StopResolver (good : SourceStageDomain X) (allowed : ℤ → Prop)
    (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (I : D.Basis) (C : SourceStageClipCell U) where
  deferred : SourceStageRawChart X k → Prop
  resolve : ∀ leaf : SourceStageLeaf X k, (∀ j, leaf.tuple j ≤ grid.initial I j) →
    ¬ grid.short I leaf.tuple →
    (∀ j, (D.clippedRows I C d).hasWidth allowed j (leaf.bands j) (grid.width (leaf.tuple j))) →
    (∃ S ⊆ U, leaf.masks = sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)) →
    let chart : SourceStageRawChart X k :=
      ⟨(D.clippedRows I C d).endpointGates leaf.bands, leaf.masks, fun x _ m => (D.clippedRows I C d).clip x m⟩
    let domain : SourceStageDomain X := fun x h m => good x h m ∧ allowed m
    deferred chart ∨ Nonempty (SourceStageTerminalFit chart domain) ∨ Nonempty (SourceStageAffineFit chart domain)

noncomputable def prepareCone (hY : 1 < Y) (hη : 0 < η)
    (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
    (hperiod : D.integrality.HasOwnPeriod Q) (clocks : grid.ClockSlots allowed U e d Q)
    (I : D.Basis) (C : SourceStageClipCell U) (stop : grid.StopResolver good allowed U e d I C) :
    SourceStageConePlan X ι k good allowed U e where
  rowCount := k
  rows := D.clippedRows I C d
  bands := D.polarBands I
  masks := D.polarMasks I
  reindex := d
  bandWidth := fun _ => grid.width
  tuple := grid.initial I
  short := grid.short I
  slot := clocks.slot I
  slotInjective := clocks.injectiveOn I
  shortAboveBottom t ht hs :=
    sourceStage_width_grid_short_above_bottom hY hη t (clocks.floor I t ht hs)
  clockPeriods t ht hs x _ m _ _ f hf H :=
    (D.polarMasks_own_period I hperiod).clock (clocks.modulus I t ht hs) x H m f hf
  clockErrors t ht hs j m hma :=
    (clocks.contracts I t ht hs m hma j).trans (sourceStageWidth_drop hY.le hη.le
      (sourceStage_width_grid_short_above_bottom hY hη t (clocks.floor I t ht hs) j))
  initialWidths := grid.initialWidths I C d allowed hm
  slotAvailable := clocks.available I
  deferred := stop.deferred
  resolve := stop.resolve

noncomputable def prepareSignedCones (hY : 1 < Y) (hη : 0 < η)
    (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
    (hperiod : D.integrality.HasOwnPeriod Q) (clocks : grid.ClockSlots allowed U e d Q)
    (stop : ∀ I C, grid.StopResolver good allowed U e d I C) :
    List (ℤ × SourceStageConePlan X ι k good allowed U e) := by
  classical
  exact (Finset.univ : Finset (D.Basis × SourceStageClipCell U)).toList.map fun p =>
    (D.clippedSign p.1 p.2, grid.prepareCone hY hη hm hperiod clocks p.1 p.2 (stop p.1 p.2))

theorem prepareSignedCones_count (hY : 1 < Y) (hη : 0 < η)
    (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
    (hperiod : D.integrality.HasOwnPeriod Q) (clocks : grid.ClockSlots allowed U e d Q)
    (stop : ∀ I C, grid.StopResolver good allowed U e d I C) (S : Finset ι) (x : X) (h m : ℤ)
    (corner : D.Corner U e d S x h m) :
    D.parentChart.count x (h + m * sourceStageOffset e S) ((D.amplifier : ℤ) * m) =
      ((grid.prepareSignedCones hY hη hm hperiod clocks stop).map (fun p => p.1 * p.2.count S x h m)).sum := by
  classical
  rw [D.aligned_count e d S x h m corner]
  simp only [prepareSignedCones, List.map_map, Function.comp_def, Finset.sum_map_toList, Fintype.sum_prod_type]
  rfl

theorem prepareSignedCones_bounds (hY : 1 < Y) (hη : 0 < η)
    (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
    (hperiod : D.integrality.HasOwnPeriod Q) (clocks : grid.ClockSlots allowed U e d Q)
    (stop : ∀ I C, grid.StopResolver good allowed U e d I C) :
    let pieces := grid.prepareSignedCones hY hη hm hperiod clocks stop
    pieces.length ≤ 2 ^ Fintype.card R * 2 ^ (2 ^ U.card) ∧
      ∀ p ∈ pieces, sourceStageEndpointCount p.2.bands ≤ k ∧ (∑ j, p.2.tuple j) ≤ k * top := by
  classical
  dsimp only
  constructor
  · simp only [prepareSignedCones, List.length_map, Finset.length_toList, Finset.card_univ,
      Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul (sourceActiveRowBases_card D.normals) (sourceStageClipCells_card U)
  · intro p hp
    obtain ⟨⟨I,C⟩, _, rfl⟩ := List.mem_map.mp hp
    change sourceStageEndpointCount (D.polarBands I) ≤ k ∧ (∑ j : Fin k, grid.initial I j) ≤ k * top
    constructor
    · simp [sourceStageEndpointCount, SourceFrozenPolarData.polarBands, sourceStagePolarBands]
    · exact (Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (grid.tuple I j).isLt)).trans_eq (by simp)

end PreclockGrid
end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageUniformGridReturns. -/
section


/-! The clock threshold depends on the ambient rank and the periods, uniformly over every live roster. -/
namespace Erdos269Proof

open Filter

def SourceStageGridReturns {r : ℕ} (period : Fin r → ℝ) (Y η s : ℝ) : Prop :=
  ∀ (reference : Fin r) (k : ℕ), k ≤ r →
    ∀ (R : SourceStageRows Unit k k) (Q : ℕ), 0 < Q →
    ∀ source : Fin k → ℝ, (∀ j, R.own j = R.row j source) →
    ∀ (bands : ℕ) (width : Fin k → Fin (bands + 1) → ℝ), (∀ j b, 0 < width j b) →
      ∃ (clock : (Fin k → Fin (bands + 1)) → Fin r → ℤ)
        (d : (Fin k → Fin (bands + 1)) → Fin k → ℤ),
        ∀ tuple,
          (∀ j, clock tuple j < 0) ∧ (∀ j, (Q : ℤ) ∣ clock tuple j) ∧
          (∀ j, |period j * clock tuple j - period reference * clock tuple reference| < Y ^ (-η)) ∧
          ((-clock tuple reference : ℤ) : ℝ) ≤ (Q : ℝ) ^ r * Y ^ ((5 * r + 1) * η) ∧
          (SourceStageShort R Y η (fun j => width j (tuple j)) →
            ∀ (m : ℤ), 0 ≤ m → (m : ℝ) ≤ Y ^ s → ∀ j,
              |(m : ℝ) * R.increment (clock tuple reference) (d tuple) j| < width j (tuple j) * Y ^ (-2 * η))

theorem eventually_sourceStage_grid_returns {r : ℕ} (period : Fin r → ℝ) (hperiod : ∀ j, 0 < period j)
    {η s : ℝ} (hη : 0 < η) (hs : s < η / 20) :
    ∀ᶠ Y : ℝ in atTop, SourceStageGridReturns period Y η s := by
  have hfinite := (eventually_all (ι := Fin r)).mpr (fun ref =>
    (eventually_all (ι := Fin (r + 1))).mpr fun k =>
      eventually_sourceStage_clock_grid (X := Unit) (n := k.val) ref period hperiod hη hs
        (Nat.le_of_lt_succ k.isLt))
  filter_upwards [hfinite] with Y hY
  intro ref k hk
  exact hY ref ⟨k, Nat.lt_succ_of_le hk⟩

end Erdos269Proof

end
