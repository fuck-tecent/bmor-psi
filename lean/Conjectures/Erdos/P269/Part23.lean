import Conjectures.Erdos.P269.Part22
noncomputable section
/- Inlined local module ForcingAffineTerminalProfile. -/
section



/-! Terminal profile cardinality with all actual raw tests in one real linear chart. -/

namespace Erdos269Proof

variable {G E Raw Rounded Period : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
  [Fintype Raw] [DecidableEq Raw]

abbrev ForcingAffineTerminalProfile (period : Period → AddSubgroup G)
    (rawSlope : Raw → E →ₗ[ℝ] ℝ) (rawIntercept : Raw → ℝ)
    (offsets : Rounded → Finset ℝ) :=
  (∀ p, G ⧸ period p) × AffineSignProfiles rawSlope rawIntercept ×
    (∀ j, Fin 8 × Fin ((forcingBreakpoints (offsets j)).card + 1) ×
      Fin ((forcingBreakpoints (offsets j)).card + 1))

noncomputable def forcingAffineTerminalProfile (period : Period → AddSubgroup G)
    (rawSlope : Raw → E →ₗ[ℝ] ℝ) (rawIntercept : Raw → ℝ)
    (offsets : Rounded → Finset ℝ) (roundSlope : Rounded → G →+ ℝ) (point : G → E)
    (x : G) : ForcingAffineTerminalProfile period rawSlope rawIntercept offsets :=
  (fun p => (QuotientAddGroup.mk x : G ⧸ period p),
    affineSignProfile rawSlope rawIntercept (point x),
    fun j => forcingRoundProfile (offsets j) (roundSlope j x))

theorem forcingAffineTerminalProfile_period_preserves (period : Period → AddSubgroup G)
    (rawSlope : Raw → E →ₗ[ℝ] ℝ) (rawIntercept : Raw → ℝ)
    (offsets : Rounded → Finset ℝ) (roundSlope : Rounded → G →+ ℝ) (point : G → E)
    {x y : G}
    (h : forcingAffineTerminalProfile period rawSlope rawIntercept offsets roundSlope point x =
      forcingAffineTerminalProfile period rawSlope rawIntercept offsets roundSlope point y)
    (i : Period) (a : G) : x - a ∈ period i ↔ y - a ∈ period i := by
  have he : (QuotientAddGroup.mk x : G ⧸ period i) = QuotientAddGroup.mk y :=
    congrArg (fun c => c.1 i) h
  simp_rw [← QuotientAddGroup.eq_iff_sub_mem, he]

theorem forcingAffineTerminalProfile_raw_preserves (period : Period → AddSubgroup G)
    (rawSlope : Raw → E →ₗ[ℝ] ℝ) (rawIntercept : Raw → ℝ)
    (offsets : Rounded → Finset ℝ) (roundSlope : Rounded → G →+ ℝ) (point : G → E)
    {x y : G}
    (h : forcingAffineTerminalProfile period rawSlope rawIntercept offsets roundSlope point x =
      forcingAffineTerminalProfile period rawSlope rawIntercept offsets roundSlope point y)
    (i : Raw) :
    (0 < rawSlope i (point x) + rawIntercept i ↔ 0 < rawSlope i (point y) + rawIntercept i) ∧
      (rawSlope i (point x) + rawIntercept i < 0 ↔ rawSlope i (point y) + rawIntercept i < 0) ∧
      (rawSlope i (point x) + rawIntercept i = 0 ↔ rawSlope i (point y) + rawIntercept i = 0) :=
  affineSignProfile_preserves rawSlope rawIntercept (congrArg (fun c => c.2.1) h) i

theorem forcingAffineTerminalProfile_round_preserves (period : Period → AddSubgroup G)
    (rawSlope : Raw → E →ₗ[ℝ] ℝ) (rawIntercept : Raw → ℝ)
    (offsets : Rounded → Finset ℝ) (roundSlope : Rounded → G →+ ℝ) (point : G → E)
    {x y : G}
    (h : forcingAffineTerminalProfile period rawSlope rawIntercept offsets roundSlope point x =
      forcingAffineTerminalProfile period rawSlope rawIntercept offsets roundSlope point y)
    (i : Rounded) :
    forcingRoundProfile (offsets i) (roundSlope i x) =
      forcingRoundProfile (offsets i) (roundSlope i y) :=
  congrArg (fun c => c.2.2 i) h

theorem card_forcingAffineTerminalProfile_bound [FiniteDimensional ℝ E] [Fintype Period]
    [Fintype Rounded] [DecidableEq Period] [DecidableEq Rounded]
    (period : Period → AddSubgroup G) [∀ p, Fintype (G ⧸ period p)]
    (rawSlope : Raw → E →ₗ[ℝ] ℝ) (rawIntercept : Raw → ℝ)
    (offsets : Rounded → Finset ℝ) :
    Fintype.card (ForcingAffineTerminalProfile period rawSlope rawIntercept offsets) ≤
      (∏ i, Fintype.card (G ⧸ period i)) *
      ((Module.finrank ℝ E + 2) * (2 * Fintype.card Raw + 1) ^ (Module.finrank ℝ E + 1)) *
      ∏ i, 8 * ((offsets i).card + 2) ^ 2 := by
  classical
  have hround : (∏ j : Rounded,
      Fintype.card (Fin 8 × Fin ((forcingBreakpoints (offsets j)).card + 1) ×
        Fin ((forcingBreakpoints (offsets j)).card + 1))) ≤
      ∏ j, 8 * ((offsets j).card + 2) ^ 2 :=
    Finset.prod_le_prod (fun j _ => card_forcingRoundProfile_bound (offsets j))
  rw [mul_assoc]
  change Fintype.card ((∀ p, G ⧸ period p) × AffineSignProfiles rawSlope rawIntercept ×
    (∀ j, Fin 8 × Fin ((forcingBreakpoints (offsets j)).card + 1) ×
      Fin ((forcingBreakpoints (offsets j)).card + 1))) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_affineSignProfiles_le rawSlope rawIntercept) hround)

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalProfile. -/
section





/-! A common affine profile balances the actual finite terminal source roster. -/
namespace Erdos269Proof

open scoped BigOperators

section TerminalRoster

variable {G E I R P : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    {point : G →+ E}

def sourceStageTerminalRationalBase {κ : Type*} (point : G →+ E) (base : G → κ → ℚ)
    (linear : E →ₗ[ℝ] (κ → ℝ)) (h : ∀ x j, (base x j : ℝ) = linear (point x) j) :
    G →+ (κ → ℚ) where
  toFun := base
  map_zero' := by
    funext j
    change base 0 j = 0
    have hz : (base 0 j : ℝ) = 0 := by simp only [h, map_zero, Pi.zero_apply]
    exact_mod_cast hz
  map_add' x y := by
    funext j
    change base (x + y) j = base x j + base y j
    have ha : (base (x + y) j : ℝ) = (base x j : ℝ) + (base y j : ℝ) := by
      simp only [h, map_add, Pi.add_apply]
    exact_mod_cast ha

/-- The period of a rational linear base is independent of the label's rational offset. -/
noncomputable def sourceStageTerminalMaskPeriod {κ : Type*} (L : G →+ (κ → ℚ)) : AddSubgroup G :=
  (LinearMap.range (integerVectorRatCast κ)).toAddSubgroup.comap L

theorem sourceStageTerminalMaskPeriod_preserves {κ : Type*} (L : G →+ (κ → ℚ))
    (offset : κ → ℚ) {x y : G} (hxy : x - y ∈ sourceStageTerminalMaskPeriod L) :
    integralRationalVector (L x + offset) ↔ integralRationalVector (L y + offset) := by
  let T := LinearMap.range (integerVectorRatCast κ)
  change L (x - y) ∈ T at hxy
  rw [map_sub] at hxy
  simp only [integralRationalVector_iff_mem]
  change L x + offset ∈ T ↔ L y + offset ∈ T
  constructor
  · intro hx
    rw [show L y + offset = (L x + offset) - (L x - L y) by abel]
    exact T.sub_mem hx hxy
  · intro hy
    rw [show L x + offset = (L y + offset) + (L x - L y) by abel]
    exact T.add_mem hy hxy

theorem sourceStageTerminalMaskPeriod_contains_mul {κ : Type*} (L : G →+ (κ → ℚ))
    (D : ℤ) (hD : ∀ x j, ((L x j).den : ℤ) ∣ D) (x : G) :
    D • x ∈ sourceStageTerminalMaskPeriod L := by
  change L (D • x) ∈ LinearMap.range (integerVectorRatCast κ)
  rw [map_zsmul]
  exact rational_vector_period (L x) (hD x)

theorem sourceStageTerminalMaskPeriod_index {κ : Type*} [Module.Free ℤ G] [Module.Finite ℤ G]
    (L : G →+ (κ → ℚ)) {D : ℕ} (hD : 0 < D) (hden : ∀ x j, (L x j).den ∣ D) :
    Finite (G ⧸ sourceStageTerminalMaskPeriod L) ∧
      Nat.card (G ⧸ sourceStageTerminalMaskPeriod L) ≤ D ^ Module.finrank ℤ G := by
  have hsub : (nsmulAddMonoidHom (α := G) D).range ≤ sourceStageTerminalMaskPeriod L := by
    rintro _ ⟨x, rfl⟩
    change D • x ∈ sourceStageTerminalMaskPeriod L
    simpa only [natCast_zsmul] using sourceStageTerminalMaskPeriod_contains_mul L (D : ℤ)
      (fun a j => by exact_mod_cast hden a j) x
  have hdiv := AddSubgroup.index_dvd_of_le hsub
  rw [AddSubgroup.index_range_nsmul G D] at hdiv
  have hpow : 0 < D ^ Module.finrank ℤ G := pow_pos hD _
  refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mp ?_, ?_⟩
  · exact AddSubgroup.finiteIndex_iff.mpr (ne_zero_of_dvd_ne_zero hpow.ne' hdiv)
  · simpa only [AddSubgroup.index_eq_card] using Nat.le_of_dvd hpow hdiv

def SourceStageTerminalFamily.HasPeriods {rank : ℕ}
    (F : SourceStageTerminalFamily I point rank) (period : P → AddSubgroup G) : Prop :=
  ∀ l x y, (∀ p, x - y ∈ period p) → ∀ f ∈ (F.chart l).masks,
    f x (F.ownLabel l) (F.scaleLabel l) ↔ f y (F.ownLabel l) (F.scaleLabel l)

theorem SourceStageTerminalFamily.mask_eq_of_periods {rank : ℕ}
    (F : SourceStageTerminalFamily I point rank) (period : P → AddSubgroup G)
    (h : F.HasPeriods period) (l : I) {x y : G} (hxy : ∀ p, x - y ∈ period p) :
    sourceStageMaskValue (F.chart l).masks x (F.ownLabel l) (F.scaleLabel l) =
      sourceStageMaskValue (F.chart l).masks y (F.ownLabel l) (F.scaleLabel l) := by
  unfold sourceStageMaskValue
  congr 1
  exact propext ⟨fun hx f hf => (h l x y hxy f hf).mp (hx f hf),
    fun hy f hf => (h l x y hxy f hf).mpr (hy f hf)⟩

private theorem terminal_upper_zero_profile (tag : GateBoundary) {a b : ℝ}
    (hpos : 0 < a ↔ 0 < b) (hneg : a < 0 ↔ b < 0) :
    upperCondition tag a 0 ↔ upperCondition tag b 0 := by
  cases tag
  · exact hpos
  · simpa only [upperCondition, not_lt] using not_congr hneg

variable {I₀ I₁ : Type*} [Fintype I₀] [Fintype I₁] [DecidableEq I₀] [DecidableEq I₁]
    (Z : SourceStageTerminalFamily I₀ point 0) (O : SourceStageTerminalFamily I₁ point 1)
    (period : P → AddSubgroup G) (key : O.Gate → R) (roundLinear : R → E →ₗ[ℝ] ℝ)

abbrev SourceStageTerminalProfile :=
  ForcingAffineTerminalProfile period (sourceStageTerminalTestSlope Z O)
    (sourceStageTerminalTestOffset Z O) (O.roundOffsets key)

noncomputable def sourceStageTerminalProfile (x : G) : SourceStageTerminalProfile Z O period key :=
  forcingAffineTerminalProfile period (sourceStageTerminalTestSlope Z O) (sourceStageTerminalTestOffset Z O)
    (O.roundOffsets key) (fun r => (roundLinear r).toAddMonoidHom.comp point) point x

theorem card_sourceStageTerminalProfile_bound [FiniteDimensional ℝ E] [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] [∀ p, Fintype (G ⧸ period p)] :
    let tests := (∑ i, (Z.chart i).gates.length) +
      ((∑ i, (O.chart i).gates.length) + ∑ i, (O.chart i).gates.length ^ 2)
    Fintype.card (SourceStageTerminalProfile Z O period key) ≤
      (∏ p, Fintype.card (G ⧸ period p)) *
      ((Module.finrank ℝ E + 2) * (2 * tests + 1) ^ (Module.finrank ℝ E + 1)) *
      (8 * (Fintype.card O.Gate + 2) ^ 2) ^ Fintype.card R := by
  dsimp only
  have h := card_forcingAffineTerminalProfile_bound period (sourceStageTerminalTestSlope Z O)
    (sourceStageTerminalTestOffset Z O) (O.roundOffsets key)
  rw [card_sourceStageTerminalTest Z O] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _r : R, 8 * (Fintype.card O.Gate + 2) ^ 2 := by
      apply Finset.prod_le_prod
      intro r _
      exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left
        (Nat.add_le_add_right (O.roundOffsets_card_le key r) 2) 2)
    _ = _ := by simp

noncomputable def sourceStageTerminalRosterTerm (x : G) : I₀ ⊕ I₁ → ℤ :=
  Sum.elim
    (fun l => (Z.chart l).count x (Z.ownLabel l) (Z.scaleLabel l))
    (fun l => (O.chart l).count x (O.ownLabel l) (O.scaleLabel l))

/-- Every actual terminal summand balances on four corners of the same profile.
The point-cap hypotheses ensure the displayed gates describe the true finite count. -/
theorem sourceStageTerminalRosterTerm_balanced
    (x : Fin 4 → G) (hclass : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, sourceStageTerminalProfile Z O period key roundLinear (x 0) =
      sourceStageTerminalProfile Z O period key roundLinear (x i))
    (hkey : ∀ j, O.endpointSlope j = roundLinear (key j))
    (hmask₀ : Z.HasPeriods period) (hmask₁ : O.HasPeriods period)
    (hcap₀ : ∀ l i, sourceStageMaskValue (Z.chart l).masks (x i) (Z.ownLabel l) (Z.scaleLabel l) ≠ 0 →
      (∀ g ∈ (Z.chart l).gates, g.holds (x i) 0 (Z.ownLabel l) (Z.scaleLabel l)) →
      0 ∈ (Z.chart l).points (x i) (Z.ownLabel l) (Z.scaleLabel l))
    (hL : ∀ l, ∃ g ∈ (O.chart l).gates, g.terminalCoefficient < 0)
    (hU : ∀ l, ∃ g ∈ (O.chart l).gates, 0 < g.terminalCoefficient)
    (hcap₁ : ∀ l i, sourceStageMaskValue (O.chart l).masks (x i) (O.ownLabel l) (O.scaleLabel l) ≠ 0 →
      ∀ z : Fin 1 → ℤ, (∀ g ∈ (O.chart l).gates, g.holds (x i) z (O.ownLabel l) (O.scaleLabel l)) →
        z ∈ (O.chart l).points (x i) (O.ownLabel l) (O.scaleLabel l)) :
    ∀ l, sourceStageTerminalRosterTerm Z O (x 0) l + sourceStageTerminalRosterTerm Z O (x 3) l =
      sourceStageTerminalRosterTerm Z O (x 1) l + sourceStageTerminalRosterTerm Z O (x 2) l := by
  unfold sourceStageTerminalProfile at hprofile
  have hp (i : Fin 4) (p : P) : x 0 - x i ∈ period p := by
    have hcoset := forcingAffineTerminalProfile_period_preserves _ _ _ _ _ _ (hprofile i) p (x i)
    exact hcoset.mpr (by simp)
  have hRaw (i : Fin 4) (j : SourceStageTerminalTest Z O) :=
    forcingAffineTerminalProfile_raw_preserves _ _ _ _ _ _ (hprofile i) j
  rintro (l | l)
  · unfold sourceStageTerminalRosterTerm
    apply (Z.chart l).terminal_rank_zero_same_profile x (Z.ownLabel l) (Z.scaleLabel l)
      (hcap₀ l) (fun i => Z.mask_eq_of_periods period hmask₀ l (hp i))
    intro i g hg
    obtain ⟨j, rfl⟩ := Z.exists_gate_index hg
    rw [Z.rankZero_gate_holds ⟨l, j⟩ (x 0), Z.rankZero_gate_holds ⟨l, j⟩ (x i)]
    have hs := hRaw i (.inl ⟨l, j⟩)
    exact terminal_upper_zero_profile _ hs.1 hs.2.1
  · unfold sourceStageTerminalRosterTerm
    apply (O.chart l).terminal_rank_one_same_profile x hclass (O.ownLabel l) (O.scaleLabel l)
      (hL l) (hU l) (hcap₁ l) (fun i => O.mask_eq_of_periods period hmask₁ l (hp i))
    · have hz (i : Fin 4) (g : SourceStageGate G 1) (hg : g ∈ (O.chart l).gates) :
          upperCondition g.boundary 0 (-g.terminalCutoff (x 0) (O.ownLabel l) (O.scaleLabel l)) ↔
          upperCondition g.boundary 0 (-g.terminalCutoff (x i) (O.ownLabel l) (O.scaleLabel l)) := by
        obtain ⟨j, rfl⟩ := O.exists_gate_index hg
        rw [O.rankOne_zero_gate ⟨l, j⟩ (x 0), O.rankOne_zero_gate ⟨l, j⟩ (x i)]
        have hs := hRaw i (.inr (.inl ⟨l, j⟩))
        exact terminal_upper_zero_profile _ hs.1 hs.2.1
      intro i
      exact ⟨fun h g hg hz' => (hz i g hg).mp (h g hg hz'),
        fun h g hg hz' => (hz i g hg).mpr (h g hg hz')⟩
    · intro i g hg q hq
      obtain ⟨j, rfl⟩ := O.exists_gate_index hg
      obtain ⟨k, rfl⟩ := O.exists_gate_index hq
      have hs := hRaw i (.inr (.inr ⟨l, j, k⟩))
      rw [sourceStageTerminalTest_comparison Z O ⟨l, j, k⟩ (x 0),
        sourceStageTerminalTest_comparison Z O ⟨l, j, k⟩ (x i)] at hs
      constructor
      · simpa only [not_lt, sub_nonneg] using not_congr hs.2.1
      · have he := hs.2.2
        simp only [sub_eq_zero] at he
        exact ⟨fun h => (he.mp h.symm).symm, fun h => (he.mpr h.symm).symm⟩
    · intro g hg
      obtain ⟨j, rfl⟩ := O.exists_gate_index hg
      let entry : O.Gate := ⟨l, j⟩
      refine ⟨(roundLinear (key entry)).toAddMonoidHom.comp point, O.endpointOffset entry,
        O.roundOffsets key (key entry), fun i => ?_,
        O.endpointOffset_mem_roundOffsets key entry, fun i => ?_⟩
      · have he := O.endpoint_eq entry (x i)
        rw [hkey entry] at he
        exact he
      · exact forcingAffineTerminalProfile_round_preserves _ _ _ _ _ _ (hprofile i) (key entry)

end TerminalRoster

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalProfileBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The label-dependent factors are polylogarithmic, while only mask denominators cost a power. -/
namespace Erdos269Proof

open scoped BigOperators
open Filter

section TerminalBudget

variable {G E I₀ I₁ P R : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] [Fintype I₀] [Fintype I₁] [DecidableEq I₀] [DecidableEq I₁]
  [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  {point : G →+ E} (Z : SourceStageTerminalFamily I₀ point 0) (O : SourceStageTerminalFamily I₁ point 1)
  (period : P → AddSubgroup G) [∀ p, Fintype (G ⧸ period p)] (key : O.Gate → R)

theorem sourceStageTerminalProfile_short_label_bound
    (d maskCount roundCount testCoeff shortCount : ℕ) {Dmax : ℝ} (hDmax : 1 ≤ Dmax)
    (hd : Module.finrank ℝ E ≤ d) (hP : Fintype.card P ≤ maskCount)
    (hR : Fintype.card R ≤ roundCount)
    (hcoset : ∀ p, (Fintype.card (G ⧸ period p) : ℝ) ≤ Dmax ^ d)
    (hRaw : Fintype.card (SourceStageTerminalTest Z O) ≤ testCoeff * shortCount)
    (hGate : Fintype.card O.Gate ≤ testCoeff * shortCount) :
    let C : ℝ := (d + 2) * (2 * (testCoeff : ℝ) + 1) ^ (d + 1) *
      (8 * ((testCoeff : ℝ) + 2) ^ 2) ^ roundCount
    (Fintype.card (SourceStageTerminalProfile Z O period key) : ℝ) ≤
      C * ((shortCount : ℝ) + 1) ^ (d + 1 + 2 * roundCount) * Dmax ^ (d * maskCount) := by
  dsimp only
  have hCard := card_sourceStageTerminalProfile_bound Z O period key
  dsimp only at hCard
  rw [← card_sourceStageTerminalTest Z O] at hCard
  have hCast := (Nat.cast_le (α := ℝ)).mpr hCard
  push_cast at hCast
  have hPBound : (∏ p, (Fintype.card (G ⧸ period p) : ℝ)) ≤ Dmax ^ (d * maskCount) := by
    calc
      _ ≤ ∏ _p : P, Dmax ^ d :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => hcoset p)
      _ = Dmax ^ (d * Fintype.card P) := by simp only [Finset.prod_const, Finset.card_univ, ← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hDmax (Nat.mul_le_mul_left d hP)
  let S : ℝ := (shortCount : ℝ) + 1
  let T : ℝ := testCoeff
  have hS : 1 ≤ S := by
    dsimp only [S]
    exact le_add_of_nonneg_left (by positivity)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hraw : (Fintype.card (SourceStageTerminalTest Z O) : ℝ) ≤ T * (shortCount : ℝ) := by
    dsimp only [T]
    exact_mod_cast hRaw
  have hgate : (Fintype.card O.Gate : ℝ) ≤ T * (shortCount : ℝ) := by
    dsimp only [T]
    exact_mod_cast hGate
  have hRawBase : 2 * (Fintype.card (SourceStageTerminalTest Z O) : ℝ) + 1 ≤ (2 * T + 1) * S := by
    dsimp only [S]
    nlinarith only [hraw, hT, Nat.cast_nonneg (α := ℝ) shortCount]
  have hGateBase : (Fintype.card O.Gate : ℝ) + 2 ≤ (T + 2) * S := by
    dsimp only [S]
    nlinarith only [hgate, hT, Nat.cast_nonneg (α := ℝ) shortCount]
  have hRawPow : (2 * (Fintype.card (SourceStageTerminalTest Z O) : ℝ) + 1) ^
      (Module.finrank ℝ E + 1) ≤ (2 * T + 1) ^ (d + 1) * S ^ (d + 1) := by
    rw [← mul_pow]
    apply (pow_le_pow_left₀ (by positivity) hRawBase _).trans
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hS)
      (Nat.add_le_add_right hd 1)
  have hGatePow : (8 * ((Fintype.card O.Gate : ℝ) + 2) ^ 2) ^ Fintype.card R ≤
      (8 * (T + 2) ^ 2) ^ roundCount * S ^ (2 * roundCount) := by
    rw [pow_mul, ← mul_pow, mul_assoc, ← mul_pow]
    have hts : 1 ≤ (T + 2) * S := one_le_mul_of_one_le_of_one_le (by linarith) hS
    have hp : 1 ≤ ((T + 2) * S) ^ 2 := one_le_pow₀ hts
    have hInner : 8 * ((Fintype.card O.Gate : ℝ) + 2) ^ 2 ≤ 8 * ((T + 2) * S) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hGateBase 2) (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) hInner _).trans
      (pow_le_pow_right₀ (by linarith only [hp]) hR)
  have hdCast : ((Module.finrank ℝ E : ℕ) : ℝ) + 2 ≤ (d : ℝ) + 2 := by
    exact_mod_cast (Nat.add_le_add_right hd 2)
  have hHalf : ((Module.finrank ℝ E : ℕ) : ℝ) + 2 ≥ 0 := by positivity
  apply hCast.trans
  calc
    _ ≤ Dmax ^ (d * maskCount) *
        (((d : ℝ) + 2) * ((2 * T + 1) ^ (d + 1) * S ^ (d + 1))) *
        ((8 * (T + 2) ^ 2) ^ roundCount * S ^ (2 * roundCount)) := by
      gcongr
    _ = _ := by
      change _ = ((d : ℝ) + 2) * (2 * T + 1) ^ (d + 1) * (8 * (T + 2) ^ 2) ^ roundCount *
        S ^ (d + 1 + 2 * roundCount) * Dmax ^ (d * maskCount)
      rw [pow_add S (d + 1) (2 * roundCount)]
      ring

end TerminalBudget

/-- A fixed roster costs a fixed power of the short-label length and of the density bound. -/
theorem eventually_sourceStageTerminalProfile_absorb_short_labels
    (shortDegree densityDegree : ℕ) {C Cshort CD shortPower p profileExponent : ℝ}
    (hC : 0 ≤ C) (hCs : 0 ≤ Cshort) (hCD : 0 ≤ CD)
    (hslack : (densityDegree : ℝ) * p < profileExponent) :
    ∀ᶠ Y : ℝ in atTop, ∀ N S : ℝ, 0 ≤ S →
      S ≤ Cshort * (Real.log Y) ^ shortPower →
      N ≤ C * S ^ shortDegree * (CD * Y ^ p) ^ densityDegree →
      N ≤ Y ^ profileExponent := by
  let ε := profileExponent - (densityDegree : ℝ) * p
  let K := C * Cshort ^ shortDegree * CD ^ densityDegree
  have hε : 0 < ε := sub_pos.mpr hslack
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [sourceChamber_polylog_roster_absorbed (p := shortPower * (shortDegree : ℝ)) hK hε,
    eventually_gt_atTop (1 : ℝ)] with Y hYlog hY
  intro N S hS hshort hN
  have hy : 0 < Y := zero_lt_one.trans hY
  have hl := Real.log_pos hY
  have hsp := pow_le_pow_left₀ hS hshort shortDegree
  calc
    N ≤ C * (Cshort * (Real.log Y) ^ shortPower) ^ shortDegree * (CD * Y ^ p) ^ densityDegree :=
      hN.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp hC) (by positivity))
    _ = (K * (Real.log Y) ^ (shortPower * (shortDegree : ℝ))) * Y ^ ((densityDegree : ℝ) * p) := by
      rw [mul_pow, mul_pow, Real.rpow_mul hl.le, Real.rpow_natCast,
        mul_comm (densityDegree : ℝ) p, Real.rpow_mul hy.le, Real.rpow_natCast]
      dsimp [K]
      ring
    _ ≤ Y ^ ε * Y ^ ((densityDegree : ℝ) * p) :=
      mul_le_mul_of_nonneg_right hYlog (Real.rpow_nonneg hy.le _)
    _ = _ := by rw [← Real.rpow_add hy, sub_add_cancel]

end Erdos269Proof

end

/- Inlined local module SpectralMeshSlice. -/
section


/-! A proper affine slice occupies a small fraction of a translated lattice mesh. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 2000000 in
theorem lattice_mesh_proper_slice {ι : Type*} [Fintype ι]
    (basis : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ i, ‖basis i‖ ≤ δ) {B : Set E} (hconv : Convex ℝ B)
    (hB : Metric.closedBall 0 1 ⊆ B) (hbounded : Bornology.IsBounded B)
    (c p : E) (U : Submodule ℝ E) (hU : U ≠ ⊤)
    (slice : Finset (Submodule.span ℤ (Set.range basis)))
    (hpoints : ∀ x ∈ slice, (x : E) ∈ c +ᵥ B)
    (hslice : ∀ x ∈ slice, (x : E) - p ∈ U) :
    (slice.card : ℝ) ≤ δ * (2 + (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E *
      (volume.real B / ZLattice.covolume (Submodule.span ℤ (Set.range basis))) := by
  classical
  let L := Submodule.span ℤ (Set.range basis)
  obtain ⟨i, hi⟩ : ∃ i, basis i ∉ U := by
    by_contra h
    push Not at h
    apply hU
    exact top_unique (basis.span_eq ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr h))
  let d : L := ⟨basis i, Submodule.subset_span (Set.mem_range_self i)⟩
  let N := ⌊δ⁻¹⌋₊ + 1
  let pairs := slice ×ˢ Finset.range N
  let translate : L × ℕ → L := fun pair => pair.1 + pair.2 • d
  let points := pairs.image translate
  have hshift (k : ℕ) (hk : k < N) : ‖(k : ℝ) • (d : E)‖ ≤ 1 := by
    have hle : (k : ℝ) ≤ δ⁻¹ := by
      apply le_trans _ (Nat.floor_le (inv_nonneg.mpr hδ.le))
      exact_mod_cast (Nat.lt_succ_iff.mp hk)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_left (hshort i) (Nat.cast_nonneg _)
      _ ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_right hle hδ.le
      _ = 1 := inv_mul_cancel₀ hδ.ne'
  have hinj : Set.InjOn translate (pairs : Set (L × ℕ)) := by
    rintro ⟨x, j⟩ hx ⟨y, k⟩ hy heq
    obtain ⟨hx, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    obtain ⟨hy, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    have heq' : (x : E) + (j : ℝ) • (d : E) =
        (y : E) + (k : ℝ) • (d : E) := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact congrArg (fun z : L => (z : E)) heq
    have hdiff : ((j : ℝ) - k) • (d : E) = ((y : E) - p) - ((x : E) - p) := by
      rw [sub_smul]
      rw [sub_sub_sub_cancel_right]
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using heq')
    have hd : ((j : ℝ) - k) • (d : E) ∈ U := by
      rw [hdiff]
      exact U.sub_mem (hslice y hy) (hslice x hx)
    have hjk : j = k := by
      by_contra hne
      apply hi
      exact (U.smul_mem_iff (sub_ne_zero.mpr (by exact_mod_cast hne))).mp hd
    subst k
    exact Prod.ext (add_right_cancel heq) rfl
  have hcard : points.card = slice.card * N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  have hp : ∀ z ∈ points, (z : E) ∈ c +ᵥ ((2 : ℝ) • B) := by
    intro z hz
    obtain ⟨⟨x, k⟩, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hk⟩ := Finset.mem_product.mp hk
    obtain ⟨w, hw, heq⟩ := hpoints x hx
    have hdB := hB (mem_closedBall_zero_iff.mpr (hshift k (Finset.mem_range.mp hk)))
    have h := convex_dilate_add hconv (by norm_num : 0 ≤ (1 : ℝ))
      (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 < (1 : ℝ) + 1)
      (by simpa using hw : w ∈ (1 : ℝ) • B)
      (by simpa using hdB : (k : ℝ) • (d : E) ∈ (1 : ℝ) • B)
    refine ⟨w + (k : ℝ) • (d : E), by norm_num at h ⊢; exact h, ?_⟩
    change c + w = (x : E) at heq
    change c + (w + (k : ℝ) • (d : E)) = (x : E) + k • (d : E)
    rw [← add_assoc, heq, Nat.cast_smul_eq_nsmul]
  have hupper := translated_basis_lattice_count_upper basis hδ hshort hconv hB hbounded c
    (by norm_num : 0 ≤ (2 : ℝ)) points hp
  rw [hcard, Nat.cast_mul] at hupper
  have hn : δ⁻¹ ≤ (N : ℝ) := by
    exact (Nat.lt_floor_add_one (δ⁻¹)).le.trans_eq (by simp [N])
  have hcov := ZLattice.covolume_pos L
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hcov).mpr
  change (slice.card : ℝ) * ZLattice.covolume L ≤
    δ * (2 + (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E * volume.real B
  have hscaled := mul_le_mul_of_nonneg_left hupper hδ.le
  calc
    (slice.card : ℝ) * ZLattice.covolume L =
        ((slice.card : ℝ) * ZLattice.covolume L) * (δ * δ⁻¹) := by
      rw [mul_inv_cancel₀ hδ.ne', mul_one]
    _ = δ * ((slice.card : ℝ) * δ⁻¹ * ZLattice.covolume L) := by ring
    _ ≤ δ * ((slice.card : ℝ) * (N : ℝ) * ZLattice.covolume L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) hcov.le) hδ.le
    _ ≤ δ * ((2 + (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E * volume.real B) := hscaled
    _ = δ * (2 + (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E * volume.real B :=
      (mul_assoc _ _ _).symm

end Erdos269Proof

end

/- Inlined local module SourceStageSpectralSlice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A dense occupied spectral slice spans in the actual horizontal coordinates. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

theorem sourceStage_spectral_anchor_spans {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (e : E ≃L[ℝ] F) {ι : Type} [Fintype ι] (basis : Module.Basis ι ℝ F)
    (hb : Submodule.span ℤ (Set.range basis) = ZLattice.comap ℝ Γ e.symm.toLinearMap)
    {ε : ℝ} (hε : 0 < ε) (hshort : ∀ i, ‖basis i‖ ≤ ε)
    {B : Set F} (hB : Convex ℝ B) (hball : Metric.closedBall 0 1 ⊆ B)
    (hbounded : Bornology.IsBounded B) (hmeasure : MeasurableSet B)
    (c : F) (anchor : Γ) (points : Finset Γ)
    (hpoints : ∀ x ∈ points, e (x : E) ∈ c +ᵥ B)
    (hdense : ε * (2 + (Module.finrank ℝ F : ℝ) * ε) ^ Module.finrank ℝ F *
      (volume.real (e.symm '' B) / ZLattice.covolume Γ) < points.card) :
    Submodule.span ℝ ((fun x : Γ => (x : E) - anchor) '' (points : Set Γ)) = ⊤ := by
  classical
  let K := Submodule.span ℤ (Set.range basis)
  let U := Submodule.span ℝ ((fun x : Γ => (x : E) - anchor) '' (points : Set Γ))
  let image : Γ ↪ K := ⟨fun z => ⟨e (z : E), by
    change e (z : E) ∈ Submodule.span ℤ (Set.range basis)
    rw [hb]
    change e.symm (e (z : E)) ∈ Γ
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using z.property⟩,
    fun a b h => Subtype.ext (e.injective (congrArg (fun z : K => (z : F)) h))⟩
  let sample := points.map image
  by_contra hProper
  have hU : U.map e.toLinearMap ≠ ⊤ := by
    intro heq
    apply hProper
    change U = ⊤
    apply (Submodule.map_injective_of_injective e.injective).eq_iff.mp
    rw [heq, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  have hsample : ∀ y ∈ sample, (y : F) ∈ c +ᵥ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hpoints x hx
  have haffine : ∀ y ∈ sample, (y : F) - e (anchor : E) ∈ U.map e.toLinearMap := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨(x : E) - anchor, Submodule.subset_span ⟨x, hx, rfl⟩, e.map_sub _ _⟩
  have hcount := lattice_mesh_proper_slice basis hε hshort hB hball hbounded c
    (e (anchor : E)) _ hU sample hsample haffine
  have hvol := normalized_volume_linear_coordinates Γ (Module.Free.chooseBasis ℤ Γ) e.symm hmeasure
  rw [← hb] at hvol
  simp only [sample, Finset.card_map, ← Module.finrank_eq_card_basis basis] at hcount
  rw [← hvol] at hcount
  exact (not_lt_of_ge hcount) hdense

theorem sourceStage_spectral_difference_mem {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {B : Set F} (hB : Convex ℝ B)
    (hsym : ∀ y ∈ B, -y ∈ B) (c : F) (x a : E)
    (hx : e x ∈ c +ᵥ B) (ha : e a ∈ c +ᵥ B) :
    x - a ∈ e.symm '' ((2 : ℝ) • B) := by
  obtain ⟨x', hx', heq⟩ := hx
  obtain ⟨a', ha', hea⟩ := ha
  have h : x' + -a' ∈ (2 : ℝ) • B := by
    have hmem := convex_dilate_add hB (a := 1) (b := 1) zero_le_one zero_le_one
      (by norm_num) (by simpa using hx') (by simpa using hsym a' ha')
    norm_num at hmem
    exact hmem
  refine ⟨x' + -a', h, e.injective ?_⟩
  rw [e.apply_symm_apply, map_sub, ← heq, ← hea]
  change x' + -a' = (c + x') - (c + a')
  abel

theorem sourceStage_spectral_difference_body {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) {B : Set F} (hconv : Convex ℝ B)
    (hball : Metric.closedBall 0 1 ⊆ B) (hsym : ∀ y ∈ B, -y ∈ B)
    (hbounded : Bornology.IsBounded B) (hmeasure : MeasurableSet B) :
    let T := e.symm '' ((2 : ℝ) • B)
    Convex ℝ T ∧ (0 : E) ∈ T ∧ (∀ x ∈ T, -x ∈ T) ∧
    Bornology.IsBounded T ∧ MeasurableSet T ∧ 0 < volume.real (e.symm '' B) ∧
    volume.real T = (2 : ℝ) ^ Module.finrank ℝ E * volume.real (e.symm '' B) := by
  let A := e.symm '' B
  have heq : e.symm '' ((2 : ℝ) • B) = (2 : ℝ) • A := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, (map_smul e.symm _ _).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(2 : ℝ) • y, ⟨y, hy, rfl⟩, map_smul e.symm _ _⟩
  have hAc : Convex ℝ A := hconv.linear_image e.symm.toLinearMap
  have hAz : (0 : E) ∈ A := ⟨0, hball (by simp), e.symm.map_zero⟩
  have hAs : ∀ x ∈ A, -x ∈ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hsym y hy, e.symm.map_neg y⟩
  have hAb : Bornology.IsBounded A := e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hbounded
  have hAm : MeasurableSet A := e.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hmeasure
  have hApos : 0 < volume.real A := by
    let U := e.symm '' Metric.ball (0 : F) 1
    have hUo : IsOpen U := e.symm.toHomeomorph.isOpenMap _ Metric.isOpen_ball
    have hUne : U.Nonempty := ⟨0, ⟨0, by simp, e.symm.map_zero⟩⟩
    have hUA : U ⊆ A := Set.image_mono (Metric.ball_subset_closedBall.trans hball)
    have hpos : 0 < volume A := (hUo.measure_pos volume hUne).trans_le (measure_mono hUA)
    exact ENNReal.toReal_pos hpos.ne' hAb.measure_lt_top.ne
  dsimp only
  rw [heq]
  refine ⟨hAc.smul _, ⟨0, hAz, smul_zero _⟩, ?_, ?_, ?_, hApos, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hAs x hx, smul_neg _ _⟩
  · exact hAb.smul₀ (2 : ℝ)
  · exact hAm.const_smul₀ (2 : ℝ)
  · rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ Module.finrank ℝ E),
      measureReal_def, A]

end Erdos269Proof

end

/- Inlined local module SourceStageTrainSlab. -/
section


/-! A directional volume bound for a centered slab on a symmetric convex training body. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal

theorem sourceStage_centered_slab_volume {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    {T : Set F} (hconv : Convex ℝ T) (hzero : (0 : F) ∈ T)
    (hsym : ∀ x ∈ T, -x ∈ T) (hbounded : Bornology.IsBounded T) (hT : MeasurableSet T)
    (f : F →ₗ[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) (y : F) (hy : y ∈ T) :
    volume.real (T ∩ {x | |f x| ≤ δ}) * |f y| ≤
      (3 * δ) * 2 ^ Module.finrank ℝ F * volume.real T := by
  classical
  by_cases hy0 : f y = 0
  · simp only [hy0, abs_zero, mul_zero]
    positivity
  let S : Set F := T ∩ {x | |f x| ≤ δ}
  let u := if 0 ≤ f y then y else -y
  have hu : u ∈ T := by
    dsimp [u]
    split
    · exact hy
    · exact hsym y hy
  have hf : f u = |f y| := by
    by_cases h : 0 ≤ f y <;> simp [u, h, abs_of_nonneg, abs_of_nonpos, le_of_not_ge]
  have ha : 0 < |f y| := abs_pos.mpr hy0
  let N := ⌊|f y| / (3 * δ)⌋₊ + 1
  let step (i : ℕ) : F := ((i : ℝ) * (3 * δ) / |f y|) • u
  have hstep (i : ℕ) : f (step i) = (i : ℝ) * (3 * δ) := by
    simp only [step, map_smul, smul_eq_mul, hf]
    exact div_mul_cancel₀ _ ha.ne'
  have hstepT (i : ℕ) (hi : i ∈ Finset.range N) : step i ∈ T := by
    have hiN : i ≤ ⌊|f y| / (3 * δ)⌋₊ :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi' : (i : ℝ) ≤ |f y| / (3 * δ) :=
      (by exact_mod_cast hiN : (i : ℝ) ≤ (⌊|f y| / (3 * δ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hratio : (i : ℝ) * (3 * δ) / |f y| ≤ 1 := by
      apply (div_le_one₀ ha).mpr
      exact (le_div_iff₀ (by positivity)).mp hi'
    exact contraction_mem hconv hzero hu (by positivity) hratio
  have hsub : (⋃ i ∈ Finset.range N, step i +ᵥ S) ⊆ (2 : ℝ) • T := by
    intro x hx
    obtain ⟨i, hi, w, hw, rfl⟩ := Set.mem_iUnion₂.mp hx
    change step i + w ∈ (2 : ℝ) • T
    have h := convex_dilate_add hconv (a := 1) (b := 1) zero_le_one zero_le_one
      (by norm_num) (by simpa using hstepT i hi) (by simpa using hw.1)
    norm_num at h
    exact h
  have hdisjoint : Set.Pairwise (↑(Finset.range N))
      (fun i j => AEDisjoint volume (step i +ᵥ S) (step j +ᵥ S)) := by
    intro i hi j hj hne
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro x hx hy'
    obtain ⟨a, haS, hax⟩ := hx
    obtain ⟨b, hbS, hbx⟩ := hy'
    have heq : step i + a = step j + b := hax.trans hbx.symm
    have heq' := congrArg f heq
    simp only [map_add, hstep] at heq'
    have hba := abs_le.mp (show |f a| ≤ δ from haS.2)
    have hbb := abs_le.mp (show |f b| ≤ δ from hbS.2)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hgap : (i : ℝ) + 1 ≤ j := by
        exact_mod_cast (show i + 1 ≤ j from hlt)
      have := mul_le_mul_of_nonneg_right hgap (show 0 ≤ 3 * δ by positivity)
      linarith [hba.1, hba.2, hbb.1, hbb.2]
    · have hgap : (j : ℝ) + 1 ≤ i := by
        exact_mod_cast (show j + 1 ≤ i from hlt)
      have := mul_le_mul_of_nonneg_right hgap (show 0 ≤ 3 * δ by positivity)
      linarith [hba.1, hba.2, hbb.1, hbb.2]
  have hS : MeasurableSet S :=
    hT.inter ((isClosed_le f.continuous_of_finiteDimensional.abs continuous_const).measurableSet)
  have hmeas (i : ℕ) : MeasurableSet (step i +ᵥ S) :=
    (Homeomorph.addLeft (step i)).measurableEmbedding.measurableSet_image.mpr hS
  have hup := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset₀ hdisjoint (fun i _ => (hmeas i).nullMeasurableSet),
    Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2)] at hup
  simp only [measure_vadd, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hup
  have hfiniteT : volume T ≠ ∞ := hbounded.measure_lt_top.ne
  have hfiniteS : volume S ≠ ∞ := (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    hbounded.measure_lt_top).ne
  have hreal := ENNReal.toReal_mono (by finiteness) hup
  simp only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
    (by positivity : (0 : ℝ) ≤ 2 ^ Module.finrank ℝ F)] at hreal ⊢
  have hN : |f y| / (3 * δ) ≤ (N : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans_eq (by simp [N])
  have hmul := (div_le_iff₀ (show 0 < 3 * δ by positivity)).mp hN
  calc
    _ ≤ volume.real S * ((N : ℝ) * (3 * δ)) :=
      mul_le_mul_of_nonneg_left hmul measureReal_nonneg
    _ ≤ (3 * δ) * (2 ^ Module.finrank ℝ F * volume.real T) := by
      rw [show volume.real S * ((N : ℝ) * (3 * δ)) = (3 * δ) * ((N : ℝ) * volume.real S) by ring]
      exact mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by simp only [measureReal_def]; ring

end Erdos269Proof

end

/- Inlined local module RationalGraph. -/
section



/-! Rational graph coefficients and one common denominator from the projected index. -/

namespace Erdos269Proof

theorem lattice_relative_index_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (M Γ : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hsub : M ≤ Γ) :
    0 < M.toAddSubgroup.relIndex Γ.toAddSubgroup := by
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' M Γ hsub
  have hpos : (0 : ℝ) < M.toAddSubgroup.relIndex Γ.toAddSubgroup := by
    rw [← hratio]
    exact div_pos (ZLattice.covolume_pos M) (ZLattice.covolume_pos Γ)
  exact_mod_cast hpos

theorem rational_graph_coefficients {E F ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι] [Fintype κ]
    (M Γ : Submodule ℤ E) (Λ : Submodule ℤ F)
    [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hsub : M ≤ Γ) (P : E →ₗ[ℝ] F) (hP : ∀ x ∈ M, P x ∈ Λ)
    (bΓ : Module.Basis ι ℤ Γ) (bΛ : Module.Basis κ ℤ Λ) :
    ∃ coefficients : κ → ι → ℚ,
      (∀ j, P (bΓ j : E) = ∑ i, (coefficients i j : ℝ) • (bΛ i : F)) ∧
      ∀ i j, (coefficients i j).den ∣ M.toAddSubgroup.relIndex Γ.toAddSubgroup := by
  classical
  let D := M.toAddSubgroup.relIndex Γ.toAddSubgroup
  have hD : 0 < D := lattice_relative_index_pos M Γ hsub
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  let multiple (j : ι) : Λ :=
    ⟨(D : ℝ) • P (bΓ j : E),
      finite_index_clears_lattice_denominator Γ M hsub P Λ hP (bΓ j)⟩
  let coefficients : κ → ι → ℚ := fun i j =>
    Rat.divInt (bΛ.repr (multiple j) i) (D : ℤ)
  have hcoefficient (i : κ) (j : ι) :
      (coefficients i j : ℝ) = (bΛ.ofZLatticeBasis ℝ Λ).repr (P (bΓ j : E)) i := by
    have hrepr : (bΛ.repr (multiple j) i : ℝ) =
        (D : ℝ) * (bΛ.ofZLatticeBasis ℝ Λ).repr (P (bΓ j : E)) i := by
      rw [← Module.Basis.ofZLatticeBasis_repr_apply]
      change (bΛ.ofZLatticeBasis ℝ Λ).repr ((D : ℝ) • P (bΓ j : E)) i = _
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    change (Rat.divInt (bΛ.repr (multiple j) i) (D : ℤ) : ℝ) = _
    rw [Rat.cast_divInt, Int.cast_natCast, hrepr]
    exact mul_div_cancel_left₀ _ hDR
  refine ⟨coefficients, ?_, ?_⟩
  · intro j
    simpa only [hcoefficient, Module.Basis.ofZLatticeBasis_apply] using
      ((bΛ.ofZLatticeBasis ℝ Λ).sum_repr (P (bΓ j : E))).symm
  · intro i j
    have h := Rat.den_dvd (bΛ.repr (multiple j) i) (D : ℤ)
    change (coefficients i j).den ∣ D
    exact_mod_cast h

end Erdos269Proof

end

/- Inlined local module SourceStageTrainingGraph. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The trained rational graph, its projected index, and its slope estimate on the difference body. -/

namespace Erdos269Proof

open MeasureTheory




private theorem sourceStage_train_slab_combine {V S A C D G n B a : ℝ}
    (hV : 0 < V) (hA : 0 < A) (hC : 0 ≤ C) (hD : 0 < D) (hG : 0 < G)
    (ha : 0 ≤ a)
    (hlower : V / (A * G) ≤ n) (hupper : n ≤ C * (S / (D * G)))
    (hslab : S * a ≤ B * V) :
    D * a ≤ C * A * B := by
  have h := (div_le_div_iff₀ (mul_pos hA hG) (mul_pos hD hG)).mp
    (hlower.trans ((by rw [mul_div_assoc] : C * (S / (D * G)) = C * S / (D * G)) ▸ hupper))
  have hc : V * D ≤ C * A * S := by
    apply (mul_le_mul_iff_right₀ hG).mp
    convert h using 1 <;> ring
  have hmul : V * (D * a) ≤ V * (C * A * B) := calc
      V * (D * a) = (V * D) * a := by ring
      _ ≤ (C * A * S) * a := mul_le_mul_of_nonneg_right hc ha
      _ = (C * A) * (S * a) := by ring
      _ ≤ (C * A) * (B * V) := mul_le_mul_of_nonneg_left hslab (by positivity)
      _ = _ := by ring
  exact le_of_not_gt (fun hgt => (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hgt hV))

private theorem sourceStage_rationalize_projection {r q : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (P : W →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (D : ℕ) (hD : 0 < D)
    (hclear : ∀ x : witnessIntegerLattice W,
      (D : ℝ) • P (x : W) ∈ integerEuclideanLattice (Fin q)) :
    ∃ Pq : witnessIntegerLattice W →+ (Fin q → ℚ),
      (∀ x j, (Pq x j : ℝ) = P (x : W) j) ∧
      ∀ x j, (Pq x j).den ∣ D := by
  classical
  choose z hz using fun x => (mem_integerEuclideanLattice _).mp (hclear x)
  let c : witnessIntegerLattice W → Fin q → ℚ := fun x j => Rat.divInt (z x j) D
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hc (x : witnessIntegerLattice W) (j : Fin q) : (c x j : ℝ) = P (x : W) j := by
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v j) (hz x)
    change (D : ℝ) * P (x : W) j = (z x j : ℝ) at heq
    change (Rat.divInt (z x j) D : ℝ) = _
    rw [Rat.cast_divInt, Int.cast_natCast, ← heq]
    exact mul_div_cancel_left₀ _ hDR
  refine ⟨{ toFun := c, map_zero' := ?_, map_add' := ?_ }, hc, ?_⟩
  · funext j
    apply Rat.cast_injective (α := ℝ)
    simp [hc]
  · intro x y
    funext j
    apply Rat.cast_injective (α := ℝ)
    simp [hc]
  · intro x j
    change (Rat.divInt (z x j) D).den ∣ D
    exact_mod_cast Rat.den_dvd (z x j) (D : ℤ)

theorem sourceStage_train_integral_graph {F G ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (E : Submodule ℝ (WithLp 2 (F × G))) (Λ : Submodule ℤ G)
    (L : Submodule ℤ E) (Γ : Submodule ℤ F)
    [DiscreteTopology L] [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hint : ∀ x : L, ∃ v : ι → ℤ, embedding (x : E) =
      WithLp.toLp 2 (fun i => (v i : ℝ)))
    (hhor : ∀ x ∈ L, horizontalProjection E x ∈ Γ)
    (hvert : ∀ x ∈ L, verticalProjection E x ∈ Λ)
    (L₀ : F →L[ℝ] G) {T : Set F} (hT : MeasurableSet T) (hconv : Convex ℝ T)
    (hzero : (0 : F) ∈ T) (hsym : ∀ x ∈ T, -x ∈ T) (hbounded : Bornology.IsBounded T)
    (hV : 0 < volume.real T)
    {δ A : ℝ} (hδ : 0 < δ) (hsmall : 4 * δ ≤ 1) (hA : 0 < A)
    (points : Finset L) (hbase : ∀ x ∈ points, horizontalProjection E (x : E) ∈ T)
    (hthin : ∀ x ∈ points, ‖verticalProjection E (x : E) - L₀ (horizontalProjection E (x : E))‖ ≤ δ)
    (hspan : Submodule.span ℝ ((fun x : L => (x : E)) '' (points : Set L)) = ⊤)
    (hbaseSpan : Submodule.span ℝ
      ((fun x : L => horizontalProjection E (x : E)) '' (points : Set L)) = ⊤)
    (hdense : volume.real T / (A * ZLattice.covolume Γ) ≤ (points.card : ℝ))
    (hmargin : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E * (4 * δ) * A < 1) :
    ∃ (P : F →ₗ[ℝ] G) (D : ℕ), 0 < D ∧
      (D : ℝ) ≤ (2 + Module.finrank ℝ F : ℝ) ^ Module.finrank ℝ F * A ∧
      (∀ x : Γ, (D : ℝ) • P (x : F) ∈ Λ) ∧
      (∀ x : E, verticalProjection E x = P (horizontalProjection E x)) ∧
      ∀ (y : F), y ∈ T → ∀ g : G →ₗ[ℝ] ℝ, (∀ v, |g v| ≤ ‖v‖) →
        (D : ℝ) * |g (P y - L₀ y)| ≤
          (2 + Module.finrank ℝ F : ℝ) ^ Module.finrank ℝ F * A * (3 * δ) * 2 ^ Module.finrank ℝ F := by
  classical
  let f := horizontalProjection E
  let C₀ : ℝ := (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E
  let cov := ZLattice.covolume Γ (volume : Measure F)
  have hΓ : 0 < cov := ZLattice.covolume_pos (μ := (volume : Measure F)) Γ
  have hthinDense : C₀ * (volume.real T / cov) * (4 * δ) < (points.card : ℝ) := by
    apply lt_of_lt_of_le _ hdense
    apply (lt_div_iff₀ (mul_pos hA hΓ)).mpr
    rw [show C₀ * (volume.real T / cov) * (4 * δ) * (A * cov) =
      (C₀ * (4 * δ) * A) * volume.real T by field_simp [hΓ.ne'] <;> ring]
    exact (mul_lt_mul_of_pos_right hmargin hV).trans_eq (one_mul _)
  obtain ⟨P, hP⟩ := dense_witness_graph_over_region E L Γ embedding hint
    hhor L₀ hconv hzero hsym hbounded hT hδ.le hsmall points hbase hthin hspan hbaseSpan hthinDense
  have hf_inj : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext heq ((hP x).trans ((congrArg P heq).trans (hP y).symm))
  have hf_surj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    rw [← hbaseSpan]
    exact Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact ⟨(x : E), rfl⟩)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F :=
    (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq
  let : IsZLattice ℝ L := ⟨witness_lattice_spans L
    (by rintro _ ⟨x, _, rfl⟩; exact x.property) hspan⟩
  let M := L.map (f.restrictScalars ℤ)
  have hMΓ : M ≤ Γ := by rintro _ ⟨x, hx, rfl⟩; exact hhor x hx
  let : DiscreteTopology M := discrete_sublattice M Γ hMΓ
  let : IsZLattice ℝ M := ⟨projected_lattice_spans L f hf_surj⟩
  have hmap : ∀ x ∈ L, f x ∈ M := fun x hx => ⟨x, hx, rfl⟩
  have hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y := fun _ hy => hy
  let D := M.toAddSubgroup.relIndex Γ.toAddSubgroup
  have hD : 0 < D := lattice_relative_index_pos M Γ hMΓ
  have hcovM : ZLattice.covolume M (volume : Measure F) = (D : ℝ) * cov := by
    apply (div_eq_iff hΓ.ne').mp
    exact ZLattice.covolume_div_covolume_eq_relIndex' M Γ hMΓ
  let B := thinRegion E L₀ T δ
  have hpoints : ∀ x ∈ points, (x : E) ∈ B := fun x hx => ⟨hbase x hx, hthin x hx⟩
  have hBSpan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤ := by
    apply top_le_iff.mp
    rw [← hspan]
    exact Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hpoints x hx, x.property⟩)
  have hcount {V : Set F} (hV : MeasurableSet V) (hVbound : Bornology.IsBounded V)
      (hsup : ∀ x ∈ B, f x ∈ V) :
      (points.card : ℝ) ≤ C₀ * (volume.real V / ZLattice.covolume M (volume : Measure F)) :=
    injective_projection_count L M embedding hint f hf_inj hmap hsurj
      (thinRegion_convex E L₀ hconv δ) (thinRegion_zero E L₀ hzero hδ.le)
      (thinRegion_symmetric E L₀ hsym δ) (thinRegion_bounded E L₀ hbounded hδ.le)
      (thinRegion_measurable E L₀ hT δ) hBSpan points hpoints hV hVbound.measure_lt_top.ne hsup
  have hindex : (D : ℝ) ≤ C₀ * A :=
    dense_projection_index_bound M Γ hMΓ hV (by positivity) hA hdense
      (by simpa only [mul_div_assoc] using hcount hT hbounded (fun x hx => hx.1))
  have hintP : ∀ x ∈ M, P x ∈ Λ := by
    rintro _ ⟨x, hx, rfl⟩
    change P (horizontalProjection E x) ∈ Λ
    rw [← hP x]
    exact hvert x hx
  refine ⟨P, D, hD, by simpa [C₀, hdim] using hindex,
    finite_index_clears_lattice_denominator Γ M hMΓ P Λ hintP, hP, ?_⟩
  intro y hy g hg
  let row := g.comp (P - L₀.toLinearMap)
  let V := T ∩ {x | |row x| ≤ δ}
  have hVm : MeasurableSet V :=
    hT.inter (isClosed_le row.continuous_of_finiteDimensional.abs continuous_const).measurableSet
  have hVs : ∀ x ∈ B, f x ∈ V := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hu := (hg (verticalProjection E x - L₀ (f x))).trans hx.2
    rw [hP x] at hu
    exact hu
  have hupper := hcount hVm (hbounded.subset Set.inter_subset_left) hVs
  rw [hcovM] at hupper
  have hslab := sourceStage_centered_slab_volume hconv hzero hsym hbounded hT row hδ y hy
  have hbound := sourceStage_train_slab_combine hV hA (by positivity : 0 ≤ C₀)
    (show (0 : ℝ) < D by exact_mod_cast hD) hΓ (abs_nonneg (row y)) hdense hupper hslab
  change (D : ℝ) * |row y| ≤ _
  simpa [C₀, hdim, mul_assoc, mul_left_comm, mul_comm] using hbound

theorem SourceStageTrainingPoints.train {r q : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)] (S : SourceStageTrainingPoints (q := q) W)
    (L₀ : W →L[ℝ] EuclideanSpace ℝ (Fin q)) {T : Set W}
    (hT : MeasurableSet T) (hconv : Convex ℝ T) (hzero : (0 : W) ∈ T)
    (hsym : ∀ x ∈ T, -x ∈ T) (hbounded : Bornology.IsBounded T)
    (hV : 0 < volume.real T)
    {δ A : ℝ} (hδ : 0 < δ) (hsmall : 4 * δ ≤ 1) (hA : 0 < A)
    (hbase : ∀ x ∈ S.occupied, (x : W) - S.anchor ∈ T)
    (hthin : ∀ x ∈ S.occupied, ‖integerEuclideanCast q (S.quotient x - S.quotient S.anchor) -
      L₀ ((x : W) - S.anchor)‖ ≤ δ)
    (hspan : Submodule.span ℝ ((fun x : witnessIntegerLattice W => (x : W) - S.anchor) ''
      (S.occupied : Set (witnessIntegerLattice W))) = ⊤)
    (hdense : volume.real T / (A * ZLattice.covolume (witnessIntegerLattice W)) ≤ S.occupied.card)
    (hmargin : (2 + Module.finrank ℝ S.space : ℝ) ^ Module.finrank ℝ S.space * (4 * δ) * A < 1) :
    ∃ (P : W →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (D : ℕ)
      (Pq : witnessIntegerLattice W →+ (Fin q → ℚ)),
      0 < D ∧ (D : ℝ) ≤ (2 + Module.finrank ℝ W : ℝ) ^ Module.finrank ℝ W * A ∧
      (∀ x j, (Pq x j : ℝ) = P (x : W) j) ∧ (∀ x j, (Pq x j).den ∣ D) ∧
      (∀ x ∈ S.occupied, integerEuclideanCast q (S.quotient x - S.quotient S.anchor) =
        P ((x : W) - S.anchor)) ∧
      ∀ y ∈ T, ∀ j : Fin q, (D : ℝ) * |P y j - L₀ y j| ≤
        ((2 + Module.finrank ℝ W : ℝ) ^ Module.finrank ℝ W) * A * (3 * δ) * 2 ^ Module.finrank ℝ W := by
  classical
  letI : DiscreteTopology S.lattice := S.lattice_discrete
  have hsbase : ∀ x ∈ S.sample, horizontalProjection S.space (x : S.space) ∈ T := by
    intro x hx
    obtain ⟨y, rfl⟩ := (S.sample_mem x).mp hx
    exact hbase y.val y.property
  have hsthin : ∀ x ∈ S.sample,
      ‖verticalProjection S.space (x : S.space) - L₀ (horizontalProjection S.space (x : S.space))‖ ≤ δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (S.sample_mem x).mp hx
    exact hthin y.val y.property
  have hsSpan : Submodule.span ℝ
      ((fun x : S.lattice => horizontalProjection S.space (x : S.space)) '' (S.sample : Set S.lattice)) = ⊤ := by
    rw [S.sample_horizontal_image]
    exact hspan
  have hden : volume.real T / (A * ZLattice.covolume (witnessIntegerLattice W)) ≤ (S.sample.card : ℝ) := by
    rw [S.sample_card]
    exact hdense
  obtain ⟨P, D, hD, hindex, hclear, hP, hslope⟩ := sourceStage_train_integral_graph
    S.space (integerEuclideanLattice (Fin q)) S.lattice (witnessIntegerLattice W)
    S.embedding S.lattice_integral S.lattice_horizontal S.lattice_vertical
    L₀ hT hconv hzero hsym hbounded hV hδ hsmall hA S.sample hsbase hsthin
    S.sample_spans hsSpan hden hmargin
  obtain ⟨Pq, hPq, hPqden⟩ := sourceStage_rationalize_projection W P D hD hclear
  refine ⟨P, D, Pq, hD, hindex, hPq, hPqden, ?_, ?_⟩
  · intro x hx
    exact hP (S.lift ⟨x, hx⟩ : S.space)
  · intro y hy j
    exact hslope y hy (EuclideanSpace.proj j).toLinearMap (fun v => by
      change |v j| ≤ ‖v‖
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j)

end Erdos269Proof

end

/- Inlined local module SourceStageSpectralGraph. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Train on a fixed-label occupied slice of the actual normalized spectral mesh. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise




theorem SourceStageTrainingPoints.train_spectral_slice {r q : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)] (S : SourceStageTrainingPoints (q := q) W)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : W ≃L[ℝ] F) {ι : Type} [Fintype ι] (basis : Module.Basis ι ℝ F)
    (hb : Submodule.span ℤ (Set.range basis) =
      ZLattice.comap ℝ (witnessIntegerLattice W) e.symm.toLinearMap)
    {ε : ℝ} (hε : 0 < ε) (hshort : ∀ i, ‖basis i‖ ≤ ε)
    {B : Set F} (hconv : Convex ℝ B) (hball : Metric.closedBall 0 1 ⊆ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B) (hB : MeasurableSet B)
    (c : F) (hanchor : S.anchor ∈ S.occupied)
    (hpoints : ∀ x ∈ S.occupied, e (x : W) ∈ c +ᵥ B)
    (L₀ : W →L[ℝ] EuclideanSpace ℝ (Fin q)) (center : Fin q → ℝ)
    {σ A : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hA : 0 < A)
    (hthin : ∀ x ∈ S.occupied, ∀ j, |(S.quotient x j : ℝ) - (L₀ (x : W) j + center j)| ≤ σ)
    (hdense : volume.real (e.symm '' B) / (A * ZLattice.covolume (witnessIntegerLattice W)) ≤
      (S.occupied.card : ℝ))
    (hmeshMargin : ε * (2 + (Module.finrank ℝ F : ℝ) * ε) ^ Module.finrank ℝ F * A < 1)
    (hsmall : 4 * (2 * (q : ℝ) * σ) ≤ 1)
    (hgraphMargin : (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
      ((2 : ℝ) ^ Module.finrank ℝ W * A) < 1) :
    ∃ (P : W →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (D : ℕ)
      (Pq : witnessIntegerLattice W →+ (Fin q → ℚ)),
      0 < D ∧ (D : ℝ) ≤ (2 + Module.finrank ℝ W : ℝ) ^ Module.finrank ℝ W *
        ((2 : ℝ) ^ Module.finrank ℝ W * A) ∧
      (∀ x j, (Pq x j : ℝ) = P (x : W) j) ∧ (∀ x j, (Pq x j).den ∣ D) ∧
      (∀ x ∈ S.occupied, integerEuclideanCast q (S.quotient x - S.quotient S.anchor) =
        P ((x : W) - S.anchor)) ∧
      ∀ y ∈ e.symm '' ((2 : ℝ) • B), ∀ j : Fin q, (D : ℝ) * |P y j - L₀ y j| ≤
        (2 + Module.finrank ℝ W : ℝ) ^ Module.finrank ℝ W *
          ((2 : ℝ) ^ Module.finrank ℝ W * A) * (3 * (2 * (q : ℝ) * σ)) * 2 ^ Module.finrank ℝ W := by
  let T := e.symm '' ((2 : ℝ) • B)
  let Fvol : ℝ := (2 : ℝ) ^ Module.finrank ℝ W
  let V : ℝ := volume.real (e.symm '' B)
  let Γ := witnessIntegerLattice W
  let cov := ZLattice.covolume Γ (volume : Measure W)
  have hΓ : 0 < cov := ZLattice.covolume_pos (μ := (volume : Measure W)) Γ
  obtain ⟨hTconv, hTzero, hTs, hTb, hTm, hV, hTvol⟩ :=
    sourceStage_spectral_difference_body e hconv hball hsym hbounded hB
  have hFvol : 0 < Fvol := by dsimp [Fvol]; positivity
  have hTvol' : volume.real T = Fvol * V := hTvol
  have hTV : 0 < volume.real T := by rw [hTvol']; exact mul_pos hFvol hV
  have hmesh : ε * (2 + (Module.finrank ℝ F : ℝ) * ε) ^ Module.finrank ℝ F *
      (V / cov) < (S.occupied.card : ℝ) := by
    apply lt_of_lt_of_le _ hdense
    apply (lt_div_iff₀ (mul_pos hA hΓ)).mpr
    rw [show ε * (2 + (Module.finrank ℝ F : ℝ) * ε) ^ Module.finrank ℝ F *
        (V / cov) * (A * cov) =
      (ε * (2 + (Module.finrank ℝ F : ℝ) * ε) ^ Module.finrank ℝ F * A) * V by
        field_simp [hΓ.ne'] <;> ring]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hmeshMargin hV
  have hspan := sourceStage_spectral_anchor_spans Γ e basis hb hε hshort hconv hball hbounded hB
    c S.anchor S.occupied hpoints hmesh
  have hbase : ∀ x ∈ S.occupied, (x : W) - S.anchor ∈ T := fun x hx =>
    sourceStage_spectral_difference_mem e hconv hsym c (x : W) (S.anchor : W)
      (hpoints x hx) (hpoints S.anchor hanchor)
  let δ := 2 * (q : ℝ) * σ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ : 0 < δ := mul_pos (mul_pos (by norm_num) hqR) hσ
  have hdiff : ∀ x ∈ S.occupied, ‖integerEuclideanCast q (S.quotient x - S.quotient S.anchor) -
      L₀ ((x : W) - S.anchor)‖ ≤ δ := by
    intro x hx
    have hraw := sourceStage_anchored_thin_coordinates
      ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap.comp L₀.toLinearMap)
      (x : W) (S.anchor : W) (S.quotient x) (S.quotient S.anchor) center
      (hthin x hx) (hthin S.anchor hanchor)
    have h := meshIntegerBasis_norm_le
      (integerEuclideanCast q (S.quotient x - S.quotient S.anchor) -
        L₀ ((x : W) - S.anchor)) (B := 2 * σ) (by positivity) hraw
    exact h.trans (by dsimp [δ]; nlinarith)
  have hTD : volume.real T / ((Fvol * A) * cov) ≤ (S.occupied.card : ℝ) := by
    rw [hTvol', mul_assoc, mul_div_mul_left _ _ hFvol.ne']
    exact hdense
  have hdim : Module.finrank ℝ S.space ≤ r + q := by
    have hm := LinearMap.finrank_le_finrank_of_injective S.embedding.injective
    simpa using hm
  have hC : (2 + (Module.finrank ℝ S.space : ℝ)) ^ Module.finrank ℝ S.space ≤
      (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) := by
    have hlin : (2 + (Module.finrank ℝ S.space : ℝ)) ≤ 2 + ((r + q : ℕ) : ℝ) := by
      gcongr
    calc
      _ ≤ (2 + ((r + q : ℕ) : ℝ)) ^ Module.finrank ℝ S.space :=
        pow_le_pow_left₀ (by positivity) hlin _
      _ ≤ _ := pow_le_pow_right₀
        (by linarith [Nat.cast_nonneg (α := ℝ) (r + q)]) hdim
  have hmargin : (2 + Module.finrank ℝ S.space : ℝ) ^ Module.finrank ℝ S.space * (4 * δ) *
      (Fvol * A) < 1 := by
    apply lt_of_le_of_lt _ hgraphMargin
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
  exact S.train L₀ hTm hTconv hTzero hTs hTb hTV hδ hsmall (mul_pos hFvol hA) hbase hdiff hspan hTD hmargin

end Erdos269Proof

end

/- Inlined local module SourceStageActualTraining. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Train on actual raw witnesses at a fixed source label. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise




theorem sourceStage_train_actual_fixed_label
    {r k q : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : W ≃L[ℝ] F) {ι : Type} [Fintype ι] (basis : Module.Basis ι ℝ F)
    (hb : Submodule.span ℤ (Set.range basis) =
      ZLattice.comap ℝ (witnessIntegerLattice W) e.symm.toLinearMap)
    {ε : ℝ} (hε : 0 < ε) (hshort : ∀ i, ‖basis i‖ ≤ ε)
    {B : Set F} (hconv : Convex ℝ B) (hball : Metric.closedBall 0 1 ⊆ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B) (hB : MeasurableSet B)
    (c : F) (bases : Finset (witnessIntegerLattice W))
    (hbases : ∀ x ∈ bases, e (x : W) ∈ c +ᵥ B)
    (chart : SourceStageRawChart W k) (h m : ℤ) (Q : (Fin k → ℤ) → Fin q → ℤ)
    (L₀ : W →L[ℝ] EuclideanSpace ℝ (Fin q)) (center : Fin q → ℝ)
    {σ A : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hA : 0 < A)
    (hthin : ∀ (x : witnessIntegerLattice W) (z : Fin k → ℤ), z ∈ chart.points x h m →
      (∀ g ∈ chart.gates, g.holds x z h m) →
      ∀ j, |(Q z j : ℝ) - (L₀ (x : W) j + center j)| ≤ σ)
    (hdense : volume.real (e.symm '' B) / (A * ZLattice.covolume (witnessIntegerLattice W)) ≤
      ((sourceStageFixedLabelOccupied W chart bases h m).card : ℝ))
    (hmeshMargin : ε * (2 + (Module.finrank ℝ F : ℝ) * ε) ^ Module.finrank ℝ F * A < 1)
    (hsmall : 4 * (2 * (q : ℝ) * σ) ≤ 1)
    (hgraphMargin : (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
      ((2 : ℝ) ^ Module.finrank ℝ W * A) < 1) :
    ∃ (P : W →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (D : ℕ)
      (Pq : witnessIntegerLattice W →+ (Fin q → ℚ)) (intercept : EuclideanSpace ℝ (Fin q)),
      0 < D ∧ (D : ℝ) ≤ (2 + Module.finrank ℝ W : ℝ) ^ Module.finrank ℝ W *
        ((2 : ℝ) ^ Module.finrank ℝ W * A) ∧
      (∀ x j, (Pq x j : ℝ) = P (x : W) j) ∧ (∀ x j, (Pq x j).den ∣ D) ∧
      (∀ (x : witnessIntegerLattice W), x ∈ bases → ∀ z ∈ chart.points x h m,
        (∀ g ∈ chart.gates, g.holds x z h m) →
          integerEuclideanCast q (Q z) = P (x : W) + intercept) ∧
      ∀ y ∈ e.symm '' ((2 : ℝ) • B), ∀ j : Fin q, (D : ℝ) * |P y j - L₀ y j| ≤
        (2 + Module.finrank ℝ W : ℝ) ^ Module.finrank ℝ W *
          ((2 : ℝ) ^ Module.finrank ℝ W * A) * (3 * (2 * (q : ℝ) * σ)) * 2 ^ Module.finrank ℝ W := by
  classical
  let occupied := sourceStageFixedLabelOccupied W chart bases h m
  obtain ⟨_, _, _, _, _, hV, _⟩ := sourceStage_spectral_difference_body e hconv hball hsym hbounded hB
  have hΓ := ZLattice.covolume_pos (μ := (volume : Measure W)) (witnessIntegerLattice W)
  have hpositive : (0 : ℝ) < occupied.card := (div_pos hV (mul_pos hA hΓ)).trans_le hdense
  have hne : occupied.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpositive)
  obtain ⟨S, hS, hanchor, hwit⟩ := sourceStage_occupied_training_points W chart bases h m Q hne
  have hSthin (x : witnessIntegerLattice W) (hx : x ∈ S.occupied) :
      ∀ j, |(S.quotient x j : ℝ) - (L₀ (x : W) j + center j)| ≤ σ := by
    obtain ⟨z, hz, hg, heq⟩ := hwit x hx
    rw [heq]
    exact hthin x z hz hg
  have hpoints : ∀ x ∈ S.occupied, e (x : W) ∈ c +ᵥ B := by
    intro x hx
    rw [hS] at hx
    exact hbases x (Finset.mem_filter.mp hx).1
  have hSdense : volume.real (e.symm '' B) /
      (A * ZLattice.covolume (witnessIntegerLattice W)) ≤ (S.occupied.card : ℝ) := by
    rw [hS]
    exact hdense
  obtain ⟨P, D, Pq, hD, hindex, hrat, hden, hgraph, hslope⟩ :=
    S.train_spectral_slice e basis hb hε hshort hconv hball hsym hbounded hB c hanchor hpoints
      L₀ center hσ hq hA hSthin hSdense hmeshMargin hsmall hgraphMargin
  let a := integerEuclideanCast q (S.quotient S.anchor) - P (S.anchor : W)
  refine ⟨P, D, Pq, a, hD, hindex, hrat, hden, ?_, hslope⟩
  intro x hx z hz hg
  have hxS : x ∈ S.occupied := by
    rw [hS]
    exact Finset.mem_filter.mpr ⟨hx, z, hz, hg⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hthinSmall : 2 * σ < 1 := by nlinarith
  have hv := sourceStage_fixed_label_quotient_unique (Q z) (S.quotient x)
    (fun j => L₀ (x : W) j + center j) hthinSmall (hthin x z hz hg) (hSthin x hxS)
  have hvGraph := hgraph x hxS
  rw [← hv, map_sub, map_sub] at hvGraph
  calc
    integerEuclideanCast q (Q z) =
      (integerEuclideanCast q (Q z) - integerEuclideanCast q (S.quotient S.anchor)) +
        integerEuclideanCast q (S.quotient S.anchor) := (sub_add_cancel _ _).symm
    _ = P (x : W) + a := by rw [hvGraph]; dsimp [a]; abel

end Erdos269Proof

end

/- Inlined local module SourceStageForecastTraining. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The choice of a dense training slice ranges over the whole forecast before later decisions. -/

namespace Erdos269Proof

open MeasureTheory




def sourceStageForecastLabelAt (M U : ℕ) (A H h m : ℤ) : Prop :=
  sourceStageForecastDomain (Set.univ : Set Unit) M U A H () h m

theorem sourceStageForecastDomain.label {X : Type*} {outer : Set X} {M U : ℕ} {A H : ℤ}
    {x : X} {h m : ℤ} (hx : sourceStageForecastDomain outer M U A H x h m) :
    sourceStageForecastLabelAt M U A H h m :=
  ⟨Set.mem_univ _, hx.2⟩

noncomputable def sourceStageIndexCap (s : ℕ) (density : ℝ) : ℝ :=
  (2 + (s : ℝ)) ^ s * ((2 : ℝ) ^ s * density)

noncomputable def sourceStageSlopeCap (s q : ℕ) (density σ : ℝ) : ℝ :=
  sourceStageIndexCap s density * (3 * (2 * (q : ℝ) * σ)) * (2 : ℝ) ^ s

open scoped Pointwise

private theorem withTrainingCoordinates {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Γ : Submodule ℤ E} {time : E →L[ℝ] ℝ} {u : E} {hu : time u = 1}
    (v : SourceStageProspectiveTube Γ time u hu) {goal : Prop}
    (useData : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (e : E ≃L[ℝ] F) (ι : Type) [Fintype ι] (b : Module.Basis ι ℝ F) (B : Set F),
      Submodule.span ℤ (Set.range b) = ZLattice.comap ℝ Γ e.symm.toLinearMap →
      (∀ i, ‖b i‖ ≤ v.ε) → Convex ℝ B → Metric.closedBall 0 1 ⊆ B →
      (∀ x ∈ B, -x ∈ B) → Bornology.IsBounded B → MeasurableSet B →
      (∀ x ∈ v.bases, e (x : E) ∈ e v.center +ᵥ B) →
      e.symm '' B = v.coordinates.symm '' SourceStageProspectiveTube.unitBody time →
      e.symm '' ((2 : ℝ) • B) = v.coordinates.symm '' ((2 : ℝ) • SourceStageProspectiveTube.unitBody time) →
      Module.finrank ℝ F = Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) → goal) :
    goal := by
  obtain ⟨hc,hb,hs,hd,hm⟩ := sourceStage_timePhaseBody_closedBall_geometry (F := time.toLinearMap.ker)
  exact useData _ v.coordinates _ v.basis (SourceStageProspectiveTube.unitBody time)
    v.basisSpan v.basisShort hc hb hs hd hm v.mem_normalized rfl rfl rfl

set_option maxHeartbeats 2000000 in
theorem sourceStage_select_forecast_training
    {r k q : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (chart : SourceStageRawChart W k) (Q : (Fin k → ℤ) → Fin q → ℤ)
    (L : W →L[ℝ] EuclideanSpace ℝ (Fin q)) (β C : Fin q → ℝ)
    (M U : ℕ) (A H : ℤ) {σ density T₀ P₀ K : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hdensity : 0 < density) (hK : 0 < K)
    (hradii : ∀ v ∈ family, T₀ ≤ 2 * K * v.T ∧ P₀ ≤ 2 * K * v.P)
    (hmesh : ∀ v ∈ family, v.ε *
      (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
        Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * density < 1)
    (hsmall : 4 * (2 * (q : ℝ) * σ) ≤ 1)
    (hgraph : (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
      ((2 : ℝ) ^ Module.finrank ℝ W * density) < 1)
    (hthin : ∀ h m, sourceStageForecastLabelAt M U A H h m →
      ∀ (x : witnessIntegerLattice W) (z : Fin k → ℤ), z ∈ chart.points x h m →
        (∀ g ∈ chart.gates, g.holds x z h m) →
        ∀ j, |(Q z j : ℝ) - (L (x : W) j + β j * (h : ℝ) + C j * (m : ℝ))| ≤ σ) :
    (∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
      ((sourceStageFixedLabelOccupied W chart v.bases h m).card : ℝ) < v.nominalPopulation / density) ∨
    ∃ (P : W →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (D : ℕ)
      (Pq : witnessIntegerLattice W →+ (Fin q → ℚ)),
      0 < D ∧ (D : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) density ∧
      (∀ x j, (Pq x j : ℝ) = P (x : W) j) ∧ (∀ x j, (Pq x j).den ∣ D) ∧
      ∀ x ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀, ∀ j : Fin q,
        (D : ℝ) * |P x j - L x j| ≤ K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ := by
  classical
  by_cases hdense : ∃ v ∈ family, ∃ h m, sourceStageForecastLabelAt M U A H h m ∧
      v.nominalPopulation / density ≤ ((sourceStageFixedLabelOccupied W chart v.bases h m).card : ℝ)
  · right
    obtain ⟨v, hv, h, m, hlabel, hcard⟩ := hdense
    apply withTrainingCoordinates v
    intro F _ _ _ _ _ e ι _ basis B hbasis hshort hc hb hsym hbounded hmeas hmem hbody htwice hdim
    have ht :
        ∀ (x : witnessIntegerLattice W) (z : Fin k → ℤ), z ∈ chart.points x h m →
        (∀ g ∈ chart.gates, g.holds x z h m) →
        ∀ j, |(Q z j : ℝ) - (L (x : W) j + (β j * (h : ℝ) + C j * (m : ℝ)))| ≤ σ := by
      intro x z hz hg j
      simpa only [add_assoc] using hthin h m hlabel x z hz hg j
    have hd : volume.real (e.symm '' B) /
        (density * ZLattice.covolume (witnessIntegerLattice W)) ≤
        ((sourceStageFixedLabelOccupied W chart v.bases h m).card : ℝ) := by
      rw [hbody]
      simpa only [SourceStageProspectiveTube.nominalPopulation, div_div, mul_comm] using hcard
    have trained := sourceStage_train_actual_fixed_label (r := r) (k := k) (q := q)
      W e basis hbasis v.εpos hshort (B := B)
      hc hb hsym hbounded hmeas (e v.center) v.bases hmem
      chart h m Q L (fun j => β j * (h : ℝ) + C j * (m : ℝ))
      (σ := σ) (A := density) hσ hq hdensity ht hd (by rw [hdim]; exact hmesh v hv) hsmall hgraph
    obtain ⟨P, D, Pq, _, hD, hindex, hrat, hden, _, hslope⟩ := trained
    refine ⟨P, D, Pq, hD, hindex, hrat, hden, ?_⟩
    intro x hx j
    obtain ⟨y, hy, rfl⟩ := v.difference_cover hK (hradii v hv).1 (hradii v hv).2 x hx
    rw [map_smul, map_smul]
    change (D : ℝ) * |K * P y j - K * L y j| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hK, mul_left_comm (D : ℝ)]
    rw [htwice] at hslope
    exact mul_le_mul_of_nonneg_left (hslope y hy j) hK.le
  · left
    intro v hv h m hlabel
    exact lt_of_not_ge (fun hcard => hdense ⟨v, hv, h, m, hlabel, hcard⟩)

end Erdos269Proof

end

/- Inlined local module SourceStageSavedTerminalBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Pre-multiplier size bounds for the actual saved terminal labels and mask bases. -/
namespace Erdos269Proof

open scoped BigOperators
open Filter

noncomputable def sourceStageSavedTerminalLabels {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps U : ℕ) (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ) :
    Finset ((J × SourceStageLongLabel) × ℤ) :=
  sourceStageSavedKeys entries depth steps slots clock amp ×ˢ Finset.Icc (-(U : ℤ)) (-1)

theorem sourceStageSavedTerminalLabels_card_le {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps maxSlots U : ℕ) (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (hslots : ∀ i, (slots i).card ≤ maxSlots) :
    (sourceStageSavedTerminalLabels entries depth steps U slots clock amp).card ≤
      (entries.card * 2 ^ (steps * maxSlots)) * U := by
  have hshort : (Finset.Icc (-(U : ℤ)) (-1)).card = U := by simp [Int.card_Icc]
  rw [sourceStageSavedTerminalLabels, Finset.card_product, hshort]
  exact Nat.mul_le_mul_right U (sourceStage_saved_keys_card entries depth steps maxSlots slots clock amp hslots)

theorem sourceStageSavedTerminalLabelPair_card_le {J₀ J₁ ι : Type*}
    (entries₀ : Finset J₀) (entries₁ : Finset J₁) (depth₀ : J₀ → ℕ) (depth₁ : J₁ → ℕ)
    (steps maxSlots U entryCap : ℕ) (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (hslots : ∀ i, (slots i).card ≤ maxSlots) (hentries : entries₀.card + entries₁.card ≤ entryCap) :
    (sourceStageSavedTerminalLabels entries₀ depth₀ steps U slots clock amp).card +
      (sourceStageSavedTerminalLabels entries₁ depth₁ steps U slots clock amp).card ≤
      (entryCap * 2 ^ (steps * maxSlots)) * U := by
  have h₀ := sourceStageSavedTerminalLabels_card_le entries₀ depth₀ steps maxSlots U slots clock amp hslots
  have h₁ := sourceStageSavedTerminalLabels_card_le entries₁ depth₁ steps maxSlots U slots clock amp hslots
  apply (Nat.add_le_add h₀ h₁).trans
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ hentries)

theorem sourceStageTerminalShapeKey_card_le {J E : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype J] {rank cap : ℕ} (shapes : J → List (SourceStageTerminalGateShape E rank))
    (hshapes : ∀ j, (shapes j).length ≤ cap) :
    Fintype.card (SourceStageTerminalShapeKey shapes) ≤ Fintype.card J * cap := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : J, cap := Finset.sum_le_sum (fun j _ => by simpa only [Fintype.card_fin] using hshapes j)
    _ = _ := by simp

theorem sourceStageTerminalTest_label_budget {G E I₀ I₁ : Type*} [AddCommGroup G]
    [AddCommGroup E] [Module ℝ E] [Fintype I₀] [Fintype I₁] {point : G →+ E}
    (Z : SourceStageTerminalFamily I₀ point 0) (O : SourceStageTerminalFamily I₁ point 1)
    (labelCoeff gateCap U : ℕ) (hlabels : Fintype.card I₀ + Fintype.card I₁ ≤ labelCoeff * U)
    (hZ : ∀ i, (Z.chart i).gates.length ≤ gateCap) (hO : ∀ i, (O.chart i).gates.length ≤ gateCap) :
    let testCoeff := labelCoeff * (gateCap + gateCap ^ 2)
    Fintype.card (SourceStageTerminalTest Z O) ≤ testCoeff * U ∧
      Fintype.card O.Gate ≤ testCoeff * U := by
  dsimp only
  have hz : (∑ i, (Z.chart i).gates.length) ≤ Fintype.card I₀ * gateCap :=
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hZ i)).trans_eq (by simp)
  have ho : (∑ i, (O.chart i).gates.length) ≤ Fintype.card I₁ * gateCap :=
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hO i)).trans_eq (by simp)
  have ho2 : (∑ i, (O.chart i).gates.length ^ 2) ≤ Fintype.card I₁ * gateCap ^ 2 :=
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.pow_le_pow_left (hO i) 2)).trans_eq (by simp)
  have htests : Fintype.card (SourceStageTerminalTest Z O) ≤ (labelCoeff * (gateCap + gateCap ^ 2)) * U := by
    rw [card_sourceStageTerminalTest]
    calc
      _ ≤ Fintype.card I₀ * gateCap + (Fintype.card I₁ * gateCap + Fintype.card I₁ * gateCap ^ 2) :=
        Nat.add_le_add hz (Nat.add_le_add ho ho2)
      _ ≤ Fintype.card I₀ * (gateCap + gateCap ^ 2) + Fintype.card I₁ * (gateCap + gateCap ^ 2) := by
        rw [Nat.mul_add, Nat.mul_add]
        omega
      _ = (Fintype.card I₀ + Fintype.card I₁) * (gateCap + gateCap ^ 2) := by ring
      _ ≤ (labelCoeff * U) * (gateCap + gateCap ^ 2) := Nat.mul_le_mul_right _ hlabels
      _ = _ := by ring
  refine ⟨htests, ?_⟩
  apply le_trans _ htests
  simp only [SourceStageTerminalTest, Fintype.card_sum]
  omega

/-- One record per inherited rational linear base. The intercept is supplied at each label. -/
structure SourceStageSavedMaskBase (G : Type*) [AddCommGroup G] where
  coordinates : ℕ
  base : G →+ (Fin coordinates → ℚ)
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_dvd : ∀ x j, (base x j).den ∣ denominator

namespace SourceStageSavedMaskBase

variable {G : Type*} [AddCommGroup G]

noncomputable def period (S : SourceStageSavedMaskBase G) : AddSubgroup G :=
  sourceStageTerminalMaskPeriod S.base

theorem period_preserves (S : SourceStageSavedMaskBase G) (intercept : Fin S.coordinates → ℚ)
    {x y : G} (h : x - y ∈ S.period) :
    integralRationalVector (S.base x + intercept) ↔ integralRationalVector (S.base y + intercept) :=
  sourceStageTerminalMaskPeriod_preserves S.base intercept h

noncomputable def quotientFintype [Module.Free ℤ G] [Module.Finite ℤ G]
    (S : SourceStageSavedMaskBase G) : Fintype (G ⧸ S.period) :=
  @Fintype.ofFinite _ (sourceStageTerminalMaskPeriod_index S.base S.denominator_pos S.denominator_dvd).1

theorem quotient_card_bound [Module.Free ℤ G] [Module.Finite ℤ G]
    (S : SourceStageSavedMaskBase G) [Fintype (G ⧸ S.period)] {d : ℕ} {Dmax : ℝ}
    (hd : Module.finrank ℤ G ≤ d) (hDmax : 1 ≤ Dmax) (hD : (S.denominator : ℝ) ≤ Dmax) :
    (Fintype.card (G ⧸ S.period) : ℝ) ≤ Dmax ^ d := by
  have h := (sourceStageTerminalMaskPeriod_index S.base S.denominator_pos S.denominator_dvd).2
  change Nat.card (G ⧸ S.period) ≤ _ at h
  rw [Nat.card_eq_fintype_card] at h
  calc
    _ ≤ (S.denominator : ℝ) ^ Module.finrank ℤ G := by exact_mod_cast h
    _ ≤ Dmax ^ Module.finrank ℤ G := pow_le_pow_left₀ (by positivity) hD _
    _ ≤ _ := pow_le_pow_right₀ hDmax hd

end SourceStageSavedMaskBase

def SourceStageTerminalFit.savedMaskBase {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {chart : SourceStageRawChart G k} {domain : SourceStageDomain G}
    (fit : SourceStageTerminalFit chart domain) (point : G →+ E)
    (P : E →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (point x) j)
    (D : ℕ) (hD : 0 < D) (hden : ∀ x j, (fit.base x j).den ∣ D) : SourceStageSavedMaskBase G :=
  ⟨fit.q, sourceStageTerminalRationalBase point fit.base P hP, D, hD, hden⟩

theorem sourceStageTerminalFamily_has_periods_from_saved_bases {G E I P : Type*} [AddCommGroup G]
    [AddCommGroup E] [Module ℝ E] {point : G →+ E} {rank : ℕ}
    (F : SourceStageTerminalFamily I point rank) (saved : P → SourceStageSavedMaskBase G)
    (hmasks : ∀ i f, f ∈ (F.chart i).masks → ∃ p : P, ∃ offset : Fin (saved p).coordinates → ℚ,
      ∀ x, f x (F.ownLabel i) (F.scaleLabel i) ↔ integralRationalVector ((saved p).base x + offset)) :
    F.HasPeriods (fun p => (saved p).period) := by
  intro i x y hxy f hf
  obtain ⟨p, offset, he⟩ := hmasks i f hf
  exact (he x).trans (((saved p).period_preserves offset (hxy p)).trans (he y).symm)

theorem sourceStageIndexCap_le_of_density {s d : ℕ} {density Y p : ℝ} (hs : s ≤ d)
    (hdensity : density ≤ Y ^ p) (hdensity0 : 0 ≤ density) :
    sourceStageIndexCap s density ≤ ((2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d) * Y ^ p := by
  unfold sourceStageIndexCap
  rw [← mul_assoc]
  apply mul_le_mul _ hdensity hdensity0 (by positivity)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have hbase : 2 + (s : ℝ) ≤ 2 + (d : ℝ) := by exact_mod_cast (Nat.add_le_add_left hs 2)
    exact (pow_le_pow_left₀ (by positivity) hbase s).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hs)
  · exact pow_le_pow_right₀ (by norm_num) hs


theorem sourceStageSavedTerminalProfile_card_bound {G E I₀ I₁ P R : Type*} [AddCommGroup G]
    [Module.Free ℤ G] [Module.Finite ℤ G] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype I₀] [Fintype I₁] [DecidableEq I₀] [DecidableEq I₁]
    [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] {point : G →+ E}
    (Z : SourceStageTerminalFamily I₀ point 0) (O : SourceStageTerminalFamily I₁ point 1)
    (saved : P → SourceStageSavedMaskBase G) [∀ j, Fintype (G ⧸ (saved j).period)] (key : O.Gate → R)
    (d entryCap gateCap maskCap steps maxSlots U : ℕ) {Y p density : ℝ}
    (hY : 1 ≤ Y) (hp : 0 ≤ p) (hdensity : 0 ≤ density) (hDensity : density ≤ Y ^ p)
    (hdE : Module.finrank ℝ E ≤ d) (hdG : Module.finrank ℤ G ≤ d)
    (hD : ∀ j, ((saved j).denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ E) density)
    (hP : Fintype.card P ≤ maskCap) (hR : Fintype.card R ≤ entryCap * gateCap)
    (hlabels : Fintype.card I₀ + Fintype.card I₁ ≤ (entryCap * 2 ^ (steps * maxSlots)) * U)
    (hZ : ∀ i, (Z.chart i).gates.length ≤ gateCap) (hO : ∀ i, (O.chart i).gates.length ≤ gateCap) :
    let T : ℕ := (entryCap * 2 ^ (steps * maxSlots)) * (gateCap + gateCap ^ 2)
    let K : ℕ := entryCap * gateCap
    let C : ℝ := (d + 2) * (2 * (T : ℝ) + 1) ^ (d + 1) * (8 * ((T : ℝ) + 2) ^ 2) ^ K
    let CD : ℝ := (2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d
    (Fintype.card (SourceStageTerminalProfile Z O (fun j => (saved j).period) key) : ℝ) ≤
      C * ((U : ℝ) + 1) ^ (d + 1 + 2 * K) * (CD * Y ^ p) ^ (d * maskCap) := by
  dsimp only
  let CD : ℝ := (2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d
  have hCD : 1 ≤ CD := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])) (one_le_pow₀ (by norm_num))
  have hDmax : 1 ≤ CD * Y ^ p := one_le_mul_of_one_le_of_one_le hCD (Real.one_le_rpow hY hp)
  let labelCoeff : ℕ := entryCap * 2 ^ (steps * maxSlots)
  obtain ⟨hRaw, hGate⟩ := sourceStageTerminalTest_label_budget Z O labelCoeff gateCap U hlabels hZ hO
  have hCoset (j : P) := (saved j).quotient_card_bound hdG hDmax
    ((hD j).trans (sourceStageIndexCap_le_of_density hdE hDensity hdensity))
  exact sourceStageTerminalProfile_short_label_bound Z O (fun j => (saved j).period) key
    d maskCap (entryCap * gateCap) (labelCoeff * (gateCap + gateCap ^ 2)) U hDmax hdE hP hR
    hCoset hRaw hGate

/-- This threshold is uniform in the multiplier and in the realized lists of offsets. -/
theorem eventually_sourceStageSavedTerminalProfile_power_bound
    (d entryCap gateCap maskCap steps maxSlots : ℕ) {Cshort shortPower p profileExponent : ℝ}
    (hShort : 0 ≤ Cshort) (hSlack : ((d * maskCap : ℕ) : ℝ) * p < profileExponent) :
    let T : ℕ := (entryCap * 2 ^ (steps * maxSlots)) * (gateCap + gateCap ^ 2)
    let K : ℕ := entryCap * gateCap
    let C : ℝ := (d + 2) * (2 * (T : ℝ) + 1) ^ (d + 1) * (8 * ((T : ℝ) + 2) ^ 2) ^ K
    let CD : ℝ := (2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d
    ∃ Cprofile : ℝ, 0 < Cprofile ∧ ∀ᶠ Y : ℝ in atTop, ∀ (N : ℝ) (U : ℕ),
      (U : ℝ) + 1 ≤ Cshort * (Real.log Y) ^ shortPower →
      N ≤ C * ((U : ℝ) + 1) ^ (d + 1 + 2 * K) * (CD * Y ^ p) ^ (d * maskCap) →
      N ≤ Cprofile * Y ^ profileExponent := by
  intro T K C CD
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCD : 0 ≤ CD := by dsimp [CD]; positivity
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_sourceStageTerminalProfile_absorb_short_labels (d + 1 + 2 * K)
    (d * maskCap) hC hShort hCD hSlack] with Y hY
  intro N U hU hN
  simpa only [one_mul] using hY N ((U : ℝ) + 1) (by positivity) hU hN

end Erdos269Proof

end

/- Inlined local module SourceForcingForecastCapacity. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]







/-! Capacity bounds determined by the main band count and the completed source initial segment. -/
namespace Erdos269Proof

open scoped BigOperators

def sourceForcingMainRowCap (r bands : ℕ) : ℕ :=
  (2 * r + 1) ^ (r * (bands + 1) + 1)

def sourceForcingMainClockCap (r bands : ℕ) : ℕ :=
  r * sourceForcingMainRowCap r bands

def sourceForcingRootCap (r bands : ℕ) : ℕ :=
  sourceForcingMainClockCap r bands * 2 ^ sourceForcingMainClockCap r bands

private theorem forcing_packet_terms_length {G : Type*} [AddCommGroup G] (word : List G) :
    (forcingPacketTerms word).length = 2 ^ word.length := by
  induction word with
  | nil => rfl
  | cons e tail ih =>
    simp only [forcingPacketTerms, List.length_append, List.length_map, List.length_cons, ih]
    rw [pow_succ]
    omega

/-- A common bound for all rows after expanding unused occurrences of the main word. -/
theorem sourceForcingMain_actual_labels_bound {r bands : ℕ} {Clock : Type*} {State : Fin r → Type*}
    (own : Fin r → Clock → ℤ) (word : List Clock) (terms : (i : Fin r) → List (MainRosterTerm Clock (State i)))
    (hword : word.length ≤ sourceForcingMainClockCap r bands)
    (hterms : ∀ i, (terms i).length ≤ sourceForcingMainRowCap r bands)
    (hpart : ∀ i, ∀ t ∈ terms i, t.outerWord.length ≤ word.length) :
    (∑ i, (forcingRosterActualTerms (own i) (terms i)).length) ≤ sourceForcingRootCap r bands := by
  classical
  have hrow (i : Fin r) :
      (forcingRosterActualTerms (own i) (terms i)).length ≤
        (terms i).length * 2 ^ sourceForcingMainClockCap r bands := by
    generalize heq : terms i = l
    have hbound : ∀ t ∈ l, t.outerWord.length ≤ sourceForcingMainClockCap r bands :=
      fun t ht => (hpart i t (heq ▸ ht)).trans hword
    clear hterms hpart heq
    induction l with
    | nil => simp [forcingRosterActualTerms]
    | cons t more ih =>
      simp only [forcingRosterActualTerms, List.flatMap_cons, List.length_append, List.length_map,
        forcing_packet_terms_length, List.length_cons, Nat.succ_mul] at *
      have ht : 2 ^ t.outerWord.length ≤ 2 ^ sourceForcingMainClockCap r bands :=
        Nat.pow_le_pow_right (by decide) (hbound t List.mem_cons_self)
      have hmore := ih (fun a ha => hbound a (List.mem_cons_of_mem t ha))
      omega
  calc
    _ ≤ ∑ _i : Fin r, sourceForcingMainRowCap r bands * 2 ^ sourceForcingMainClockCap r bands :=
      Finset.sum_le_sum fun i _ => (hrow i).trans (Nat.mul_le_mul_right _ (hterms i))
    _ = _ := by simp [sourceForcingRootCap, sourceForcingMainClockCap, Nat.mul_assoc]

/-- Once the width exponent is fixed, this grid is fixed before any current return. -/
noncomputable def sourceForcingWidthBands (L W η : ℝ) : ℕ :=
  ⌈(W - (-L - 2 * η)) / η⌉₊

theorem sourceForcingWidthBands_top {Y L W η : ℝ} (hY : 1 ≤ Y) (hη : 0 < η) :
    Y ^ W ≤ sourceStageWidth Y η (-L - 2 * η) (sourceForcingWidthBands L W η) := by
  unfold sourceForcingWidthBands sourceStageWidth
  have h := (div_le_iff₀ hη).mp (Nat.le_ceil ((W - (-L - 2 * η)) / η))
  exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)

theorem sourceForcingWidthBands_overshoot {L W η : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (hW : 0 ≤ W) :
    -L - 2 * η + η * (sourceForcingWidthBands L W η : ℝ) < W + η := by
  have hpos : 0 ≤ (W - (-L - 2 * η)) / η := div_nonneg (by linarith) hη.le
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hpos) hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h
  unfold sourceForcingWidthBands
  nlinarith only [h]

structure SourceForcingPrefixCapacity where
  occurrences : ℕ
  rows : ℕ
  frozen : ℕ
  maxSlots : ℕ
  maxArity : ℕ

namespace SourceForcingPrefixCapacity

/-- Reserve the original crossing rows, its coordinate clip, and the reduced box axes. -/
def root (r mainBands : ℕ) : SourceForcingPrefixCapacity :=
  ⟨sourceForcingRootCap r mainBands, 6 * r + 2, 0, 0, 1⟩

def bases (B : SourceForcingPrefixCapacity) : ℕ := 2 ^ B.rows

def guards (B : SourceForcingPrefixCapacity) : ℕ :=
  B.occurrences * (B.frozen + B.rows * (B.bases + 1))

def slots (B : SourceForcingPrefixCapacity) (r bands : ℕ) : ℕ :=
  B.occurrences * B.bases * (bands + 1) ^ r

def pieces (B : SourceForcingPrefixCapacity) (r bands : ℕ) : ℕ :=
  B.bases * 2 ^ (2 ^ B.slots r bands)

def arity (B : SourceForcingPrefixCapacity) (r bands : ℕ) : ℕ :=
  sourceStagePacketArity (B.pieces r bands) r (r * bands) (B.slots r bands)

def extend (B : SourceForcingPrefixCapacity) (r bands : ℕ) : SourceForcingPrefixCapacity :=
  ⟨B.occurrences * B.arity r bands,
    B.rows + r * (bands + 1) + 2 * r * 2 ^ B.slots r bands + 2 * r,
    B.frozen + B.rows, max B.maxSlots (B.slots r bands), max B.maxArity (B.arity r bands)⟩

def saved (B : SourceForcingPrefixCapacity) (r mainBands steps : ℕ) : ℕ :=
  (steps + 1) * (sourceForcingRootCap r mainBands * B.maxArity ^ steps)

def gateCap (B : SourceForcingPrefixCapacity) : ℕ := B.rows + B.frozen

def maskCap (B : SourceForcingPrefixCapacity) (r mainBands steps : ℕ) : ℕ :=
  sourceForcingRootCap r mainBands + B.saved r mainBands steps

def keyCap (B : SourceForcingPrefixCapacity) (r mainBands steps : ℕ) : ℕ :=
  B.saved r mainBands steps * B.gateCap

theorem slot_count {ι J : Type*} (B : SourceForcingPrefixCapacity) {r n bands : ℕ} (hn : n ≤ r)
    (slots : Finset ι) (candidates : Finset J) (assign : ι → J × (Fin n → Fin (bands + 1)))
    (hcap : candidates.card ≤ B.occurrences * B.bases)
    (hcone : ∀ a ∈ slots, (assign a).1 ∈ candidates) (hinj : Set.InjOn assign slots) :
    slots.card ≤ B.slots r bands :=
  (sourceStage_forecast_slot_count slots candidates n bands assign hcone hinj).trans
    (Nat.mul_le_mul hcap (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hn))

theorem saved_entry_count {J : Type*} (B : SourceForcingPrefixCapacity) (r mainBands steps : ℕ)
    (roster : ℕ → List J) (next : ℕ → J → List J) (entries : Finset J)
    (harity : 1 ≤ B.maxArity) (hroot : (roster 0).length ≤ sourceForcingRootCap r mainBands)
    (hnext : ∀ i < steps, roster (i + 1) = (roster i).flatMap (next i))
    (hchildren : ∀ i < steps, ∀ t ∈ roster i, (next i t).length ≤ B.maxArity)
    (hsaved : ∀ j ∈ entries, ∃ i ≤ steps, j ∈ roster i) :
    entries.card ≤ B.saved r mainBands steps :=
  (sourceStage_forecast_saved_entry_count roster next entries steps B.maxArity harity hnext hchildren hsaved).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hroot))

theorem terminal_labels_count {J ι : Type*} (B : SourceForcingPrefixCapacity) (r mainBands steps U : ℕ)
    (entries : Finset J) (depth : J → ℕ) (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (hentries : entries.card ≤ B.saved r mainBands steps) (hslots : ∀ i, (slots i).card ≤ B.maxSlots) :
    (sourceStageSavedTerminalLabels entries depth steps U slots clock amp).card ≤
      (B.saved r mainBands steps * 2 ^ (steps * B.maxSlots)) * U :=
  (sourceStageSavedTerminalLabels_card_le entries depth steps B.maxSlots U slots clock amp hslots).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hentries))

end SourceForcingPrefixCapacity

/-- At each depth only the earlier widths affect the available capacity. -/
noncomputable def sourceForcingPrefixCapacity (r mainBands : ℕ) (L W : List ℝ → ℝ) :
    List ℝ → List ℝ → SourceForcingPrefixCapacity → SourceForcingPrefixCapacity
  | _, [], B => B
  | history, η :: more, B =>
    sourceForcingPrefixCapacity r mainBands L W (history ++ [η]) more
      (B.extend r (sourceForcingWidthBands (L history) (W history) η))

noncomputable def sourceForcingCapacity (r mainBands : ℕ) (L W : List ℝ → ℝ)
    (history : List ℝ) : SourceForcingPrefixCapacity :=
  sourceForcingPrefixCapacity r mainBands L W [] history (.root r mainBands)

theorem sourceForcingPrefixCapacity_append (r mainBands : ℕ) (L W : List ℝ → ℝ)
    (history pre post : List ℝ) (B : SourceForcingPrefixCapacity) :
    sourceForcingPrefixCapacity r mainBands L W history (pre ++ post) B =
      sourceForcingPrefixCapacity r mainBands L W (history ++ pre) post
        (sourceForcingPrefixCapacity r mainBands L W history pre B) := by
  induction pre generalizing history B with
  | nil => simp [sourceForcingPrefixCapacity]
  | cons η more ih =>
    simp only [List.cons_append, sourceForcingPrefixCapacity, ih, List.append_assoc, List.nil_append]

theorem sourceForcingCapacity_extend (r mainBands : ℕ) (L W : List ℝ → ℝ)
    (history : List ℝ) (η : ℝ) :
    sourceForcingCapacity r mainBands L W (history ++ [η]) =
      (sourceForcingCapacity r mainBands L W history).extend r (sourceForcingWidthBands (L history) (W history) η) := by
  simp [sourceForcingCapacity, sourceForcingPrefixCapacity_append, sourceForcingPrefixCapacity]

end Erdos269Proof

end

/- Inlined local module SourcePolarityCandidatePacket. -/
section


/-! A finite roster of square active bases and the exact count with an explicit perturbation. -/
namespace Erdos269Proof

open scoped BigOperators

section ActiveBases

variable {R E : Type*} [Fintype R] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def sourceActiveRowBases (rows : R → E →L[ℝ] ℝ) : Finset (Finset R) := by
  classical
  exact (Finset.univ : Finset (Finset R)).filter fun I =>
    Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) I)

theorem mem_sourceActiveRowBases (rows : R → E →L[ℝ] ℝ) {I : Finset R} :
    I ∈ sourceActiveRowBases rows ↔
      Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) I) := by
  classical
  simp [sourceActiveRowBases]

theorem sourceActiveRowBases_card (rows : R → E →L[ℝ] ℝ) :
    (sourceActiveRowBases rows).card ≤ 2 ^ Fintype.card R := by
  classical
  unfold sourceActiveRowBases
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
  simp [Fintype.card_finset]

theorem sourceActiveRowBases_square (rows : R → E →L[ℝ] ℝ) {I : Finset R}
    (hI : I ∈ sourceActiveRowBases rows) : I.card = Module.finrank ℝ E := by
  classical
  let e := LinearEquiv.ofBijective _ ((mem_sourceActiveRowBases rows).mp hI)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using e.finrank_eq.symm

theorem sourceVertices_eq_active_filter (rows : R → E →L[ℝ] ℝ)
    (bound : R → ℝ) (present : Finset R → Prop) [DecidablePred present]
    (hpresent : ∀ I ∈ sourceActiveRowBases rows, present I ↔
      ∀ j ∉ I, 0 ≤ sourceSlack rows bound I j) :
    sourceVertices rows bound = (sourceActiveRowBases rows).filter present := by
  classical
  ext I
  rw [mem_sourceVertices, Finset.mem_filter, ← mem_sourceActiveRowBases rows]
  apply and_congr_right
  intro hI
  rw [hpresent I hI]
  have hb := (mem_sourceActiveRowBases rows).mp hI
  change (∀ j, rows j (sourceApex (fun i => (rows i).toLinearMap) bound I) ≤ bound j) ↔ _
  constructor
  · intro h j _
    exact sub_nonneg.mpr (h j)
  · intro h j
    by_cases hj : j ∈ I
    · exact le_of_eq (sourceApex_tight (fun i => (rows i).toLinearMap) bound I hb hj)
    · exact sub_nonneg.mp (h j hj)

theorem sourceVertices_apex_injOn (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (hsimple : sourceSimple rows bound) :
    Set.InjOn (sourceApex (fun i => (rows i).toLinearMap) bound)
      (sourceVertices rows bound : Set (Finset R)) := by
  classical
  intro I hI J hJ h
  calc
    I = sourceTight rows bound (sourceApex (fun i => (rows i).toLinearMap) bound I) :=
      (hsimple I hI).symm
    _ = sourceTight rows bound (sourceApex (fun i => (rows i).toLinearMap) bound J) :=
      congrArg (sourceTight rows bound) h
    _ = J := hsimple J hJ

end ActiveBases

theorem clipped_source_candidate_count
    {A G R E : Type*} [AddCommGroup G] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (tag : R → GateBoundary) (origin : G → E)
    (B : Finset G) (shifts : A → G) (packets : Finset (Finset A)) (S : Finset A)
    (hS : S ∈ packets) (mask : Prop) (raw shift : R → ℝ)
    (present : Finset R → Prop) [DecidablePred present]
    (height : E →L[ℝ] ℝ) (hheight : sourceHeightGeneric rows height)
    (hcompact : IsCompact (sourceRegion rows (raw + shift)))
    (hsimple : sourceSimple rows (raw + shift))
    (hpresent : ∀ I ∈ sourceActiveRowBases rows, present I ↔
      ∀ j ∉ I, 0 ≤ sourceSlack rows (raw + shift) I j)
    (hgate : ∀ z ∈ finiteAlignedClip B shifts S packets, ∀ j,
      upperCondition (tag j) (raw j) (rows j (origin z)) ↔
        rows j (origin z) ≤ (raw + shift) j)
    (hcap : ∀ z ∈ finiteAlignedClip B shifts S packets,
      (∀ j, upperCondition (tag j) (raw j) (rows j (origin z))) → z ∈ B) :
    predicateBit mask * (∑ z ∈ B, predicateBit (∀ j, upperCondition (tag j) (raw j)
      (rows j (origin z)))) =
      ∑ I ∈ sourceActiveRowBases rows, predicateBit (present I) * (predicateBit mask *
        (∑ z ∈ commonSourceClip B shifts packets,
          polarizedBasis I (fun j => 0 < height (sourceRay (fun i => (rows i).toLinearMap) I j))
            (fun j => upperCondition (tag j) (raw j)
              (rows j (origin (z + ∑ a ∈ S, shifts a)))))) := by
  classical
  let vertices := sourceVertices rows (raw + shift)
  let positive (I : Finset R) (j : R) := 0 < height (sourceRay (fun i => (rows i).toLinearMap) I j)
  let inside (z : G) (j : R) := upperCondition (tag j) (raw j) (rows j (origin z))
  have hpolar : ∀ z ∈ finiteAlignedClip B shifts S packets,
      polarizedSum vertices positive (inside z) = predicateBit (∀ j, inside z j) := by
    intro z hz
    have hpoly := source_polarized_indicator rows (raw + shift) hcompact hsimple height hheight (origin z)
    calc
      polarizedSum vertices positive (inside z) =
          polarizedSum vertices positive (fun j => rows j (origin z) ≤ (raw + shift) j) :=
        congrArg (polarizedSum vertices positive) (funext fun j => propext (hgate z hz j))
      _ = predicateBit (origin z ∈ sourceRegion rows (raw + shift)) := hpoly
      _ = predicateBit (∀ j, inside z j) :=
        congrArg predicateBit (propext (forall_congr' fun j => (hgate z hz j).symm))
  change _ = ∑ I ∈ sourceActiveRowBases rows, predicateBit (present I) * (predicateBit mask *
    ∑ z ∈ commonSourceClip B shifts packets, polarizedBasis I (positive I)
      (inside (z + ∑ a ∈ S, shifts a)))
  rw [finite_polarized_source_align B shifts packets S hS mask vertices positive inside hpolar hcap]
  dsimp only [vertices]
  rw [sourceVertices_eq_active_filter rows (raw + shift) present hpresent, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hI : present I <;> simp [predicateBit, hI]

end Erdos269Proof

end

/- Inlined local module SourceStageInheritedPeriods. -/
section


/-! One clock modulus preserves the exact inherited masks after graph restriction. -/

namespace Erdos269Proof

open scoped BigOperators

def SourceStageMasks.HasOwnPeriod {X : Type*} (masks : SourceStageMasks X) (Q : ℕ) : Prop :=
  ∀ f ∈ masks, ∀ x h m d, (Q : ℤ) ∣ d → (f x (h + d) m ↔ f x h m)

theorem SourceStageMasks.HasOwnPeriod.clock {X : Type*} {masks : SourceStageMasks X}
    {Q : ℕ} (hperiod : masks.HasOwnPeriod Q) {e : ℤ} (he : (Q : ℤ) ∣ e)
    (x : X) (h m : ℤ) : ∀ f ∈ masks, f x (h + m * e) m ↔ f x h m :=
  fun f hf => hperiod f hf x h m (m * e) (dvd_mul_of_dvd_right he _)

theorem SourceStageMasks.HasOwnPeriod.of_dvd {X : Type*} {masks : SourceStageMasks X}
    {Q P : ℕ} (hperiod : masks.HasOwnPeriod Q) (hdiv : Q ∣ P) : masks.HasOwnPeriod P := by
  intro f hf x h m d hd
  exact hperiod f hf x h m d ((by exact_mod_cast hdiv : (Q : ℤ) ∣ (P : ℤ)).trans hd)

theorem SourceStageMasks.HasOwnPeriod.translate {X : Type*} {masks : SourceStageMasks X}
    {Q : ℕ} (hperiod : masks.HasOwnPeriod Q) (e A : ℤ) :
    SourceStageMasks.HasOwnPeriod (masks.map (fun f x h m => f x (h + m * e) (A * m))) Q := by
  intro f hf x h m d hd
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  change g x (h + d + m * e) (A * m) ↔ g x (h + m * e) (A * m)
  rw [show h + d + m * e = h + m * e + d by ring]
  exact hperiod g hg x (h + m * e) (A * m) d hd

theorem SourceStageMasks.HasOwnPeriod.shift {X : Type*} {masks : SourceStageMasks X}
    {Q : ℕ} (hperiod : masks.HasOwnPeriod Q) (e : ℤ) :
    (sourceStageShiftMasks masks e).HasOwnPeriod Q := by
  simpa only [sourceStageShiftMasks, one_mul] using SourceStageMasks.HasOwnPeriod.translate hperiod e 1

theorem SourceStageMasks.HasOwnPeriod.cons_integral {X j : Type*} {masks : SourceStageMasks X}
    {Q P : ℕ} (hperiod : masks.HasOwnPeriod Q) (base : X → j → ℚ) (own scale : j → ℚ)
    (hden : ∀ i, (own i).den ∣ P) :
    SourceStageMasks.HasOwnPeriod
      ((fun x (h m : ℤ) => integralRationalVector (base x + h • own + m • scale)) :: masks) (Q * P) := by
  have hQ := hperiod.of_dvd (dvd_mul_right Q P)
  intro f hf x h m d hd
  rcases List.mem_cons.mp hf with rfl | hf
  · apply sourceStage_rational_mask_fixed_base base own scale (Q * P : ℕ) _ x h m d hd
    intro i
    exact_mod_cast (hden i).trans (dvd_mul_left P Q)
  · exact hQ f hf x h m d hd

noncomputable def SourceStageAffineFit.child {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) : SourceStageRawChart X fit.rank :=
  chart.quotient fit.quotientMap fit.sectionMap fit.sectionRight fit.basis fit.base fit.own fit.scale

theorem SourceStageAffineFit.child_own_period {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) {Q P : ℕ}
    (hperiod : chart.masks.HasOwnPeriod Q) (hden : ∀ j, (fit.own j).den ∣ P) :
    fit.child.masks.HasOwnPeriod (Q * P) :=
  SourceStageMasks.HasOwnPeriod.cons_integral hperiod fit.base fit.own fit.scale hden

theorem SourceStageAffineFit.child_count {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (x : X) (h m : ℤ) (hd : domain x h m) :
    fit.child.count x h m = chart.count x h m :=
  (chart.quotient_count_exact fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    fit.base fit.own fit.scale x h m (fit.exactGraph x h m hd)).symm

theorem sourceStage_joint_clock_period {X J : Type*} (entries : Finset J)
    (masks : J → SourceStageMasks X) (period : J → ℕ)
    (hp : ∀ j ∈ entries, 0 < period j ∧ (masks j).HasOwnPeriod (period j)) :
    let Q := ∏ j ∈ entries, period j
    0 < Q ∧ ∀ j ∈ entries, (masks j).HasOwnPeriod Q := by
  refine ⟨Finset.prod_pos (fun j hj => (hp j hj).1), ?_⟩
  intro j hj
  exact (hp j hj).2.of_dvd (Finset.dvd_prod_of_mem period hj)

end Erdos269Proof

end

/- Inlined local module SourceStageFrozenGuards. -/
section



/-! Frozen vertex tests retain their affine base evidence through the signed source roster. -/

namespace Erdos269Proof

structure SourceStageFrozenGuard (F : Type*) [AddCommGroup F] [Module ℝ F] where
  linear : F →ₗ[ℝ] ℝ
  offsetTerm : ℝ
  scale : ℝ
  boundary : GateBoundary

namespace SourceStageFrozenGuard

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

def holds (guard : SourceStageFrozenGuard F) (x : F) (m : ℤ) : Prop :=
  upperCondition guard.boundary 0 (guard.linear x + guard.offsetTerm + guard.scale * (m : ℝ))

def translate (guard : SourceStageFrozenGuard F) (amp : ℤ) : SourceStageFrozenGuard F :=
  { guard with scale := guard.scale * (amp : ℝ) }

theorem translate_holds (guard : SourceStageFrozenGuard F) (amp : ℤ) (x : F) (m : ℤ) :
    (guard.translate amp).holds x m ↔ guard.holds x (amp * m) := by
  simp only [holds, translate, Int.cast_mul, mul_assoc]

def toGate {X : Type*} {k : ℕ} (guard : SourceStageFrozenGuard F) (embed : X → F) :
    SourceStageGate X k := ⟨0, fun x => -(guard.linear (embed x) + guard.offsetTerm), 0, -guard.scale, guard.boundary⟩

theorem toGate_holds {X : Type*} {k : ℕ} (guard : SourceStageFrozenGuard F) (embed : X → F)
    (x : X) (z : Fin k → ℤ) (h m : ℤ) : (guard.toGate embed).holds x z h m ↔ guard.holds (embed x) m := by
  unfold SourceStageGate.holds sourceRowValue toGate holds
  simp only [LinearMap.zero_apply, zero_mul, sub_zero, neg_mul, sub_neg_eq_add, zero_add]

def ofChamberForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (form : SourceChamberForm P)
    (amp : ℕ) (boundary : GateBoundary) : SourceStageFrozenGuard F :=
  ⟨form.time • time + form.phase.toLinearMap.comp phase, -form.own, form.scale * (amp : ℝ), boundary⟩

theorem ofChamberForm_holds {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (form : SourceChamberForm P)
    (amp : ℕ) (boundary : GateBoundary) (x : F) (m : ℤ) :
    (ofChamberForm time phase form amp boundary).holds x m ↔
      upperCondition boundary 0 (form.value (time x) (phase x) (-1) ((amp : ℝ) * (m : ℝ))) := by
  unfold ofChamberForm holds SourceChamberForm.value SourceChamberForm.horizontal
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, mul_neg,
    mul_one, mul_assoc, ContinuousLinearMap.coe_coe]

end SourceStageFrozenGuard

def sourceStageSeparateMasks {X F : Type*} [AddCommGroup F] [Module ℝ F]
    (embed : X → F) (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard F)) :
    SourceStageMasks X :=
  integrality ++ frozen.map (fun guard x _ m => guard.holds (embed x) m)

theorem sourceStage_separate_masks_own_period {X F : Type*} [AddCommGroup F] [Module ℝ F]
    (embed : X → F) (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard F))
    {Q : ℕ} (hq : integrality.HasOwnPeriod Q) : (sourceStageSeparateMasks embed integrality frozen).HasOwnPeriod Q := by
  intro f hf x h m d hd
  rcases List.mem_append.mp hf with hi | hg
  · exact hq f hi x h m d hd
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hg
    rfl

theorem sourceStage_separate_masks_translate {X F : Type*} [AddCommGroup F] [Module ℝ F]
    (embed : X → F) (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard F))
    (step amp : ℤ) :
    (sourceStageSeparateMasks embed integrality frozen).map (fun f x h m => f x (h + m * step) (amp * m)) =
      sourceStageSeparateMasks embed
        (integrality.map (fun f x h m => f x (h + m * step) (amp * m))) (frozen.map (·.translate amp)) := by
  unfold sourceStageSeparateMasks
  simp only [List.map_append, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro guard _
  funext x h m
  exact propext (guard.translate_holds amp (embed x) m).symm

theorem sourceStage_quotient_retains_frozen_masks {X F : Type*} [AddCommGroup F] [Module ℝ F] {k l q : ℕ}
    (chart : SourceStageRawChart X k) (embed : X → F) (integrality : SourceStageMasks X)
    (frozen : List (SourceStageFrozenGuard F)) (hmasks : chart.masks = sourceStageSeparateMasks embed integrality frozen)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) :
    (chart.quotient Q sectionMap hsec basis L β θ).masks =
      sourceStageSeparateMasks embed
        ((fun x (h m : ℤ) => integralRationalVector (L x + h • β + m • θ)) :: integrality) frozen := by
  simp only [SourceStageRawChart.quotient, hmasks, sourceStageSeparateMasks, List.cons_append]

theorem sourceStage_count_move_frozen_guards {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (embed : X → F) (gates : List (SourceStageGate X k)) (integrality : SourceStageMasks X)
    (frozen : List (SourceStageFrozenGuard F)) (points : X → ℤ → ℤ → Finset (Fin k → ℤ))
    (x : X) (h m : ℤ) :
    SourceStageRawChart.count ⟨gates, sourceStageSeparateMasks embed integrality frozen, points⟩ x h m =
      SourceStageRawChart.count ⟨gates ++ frozen.map (·.toGate embed), integrality, points⟩ x h m := by
  unfold SourceStageRawChart.count sourceStageSeparateMasks sourceStageMaskValue
  let clear := predicateBit (∀ guard ∈ frozen, guard.holds (embed x) m)
  have hguard (z : Fin k → ℤ) :
      (List.map (fun gate : SourceStageGate X k => predicateBit (gate.holds x z h m))
        (frozen.map (·.toGate embed))).prod = clear := by
    simp only [sourceStageGate_product_eq, List.forall_mem_map, SourceStageFrozenGuard.toGate_holds, clear]
  simp only [List.forall_mem_append, List.forall_mem_map, ← predicateBit_and, List.map_append, List.prod_append, hguard]
  change _ * clear * (∑ z ∈ points x h m, _) = _ * ∑ z ∈ points x h m, _ * clear
  rw [← Finset.sum_mul]
  ring

end Erdos269Proof

end

/- Inlined local module SourcePolarityFrozenVertexGuards. -/
section



/-! Each square active basis carries the affine tests for its perturbed vertex to be present. -/
namespace Erdos269Proof

open scoped BigOperators

section FrozenVertex

variable {R E F P : Type*} [Fintype R] [DecidableEq R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private noncomputable def sourceFrozenVertexBoundary (shift : ℝ) : GateBoundary :=
  if 0 < shift then .weak else .strict

private noncomputable def sourceVertexFrozenGuard (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P)
    (form : SourceChamberForm P) (amp : ℕ) (shift : ℝ) : SourceStageFrozenGuard F :=
  let frozen := SourceStageFrozenGuard.ofChamberForm time phase form amp (sourceFrozenVertexBoundary shift)
  { frozen with linear := -frozen.linear, offsetTerm := -frozen.offsetTerm, scale := -frozen.scale }

private theorem sourceVertexFrozenGuard_holds (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P)
    (form : SourceChamberForm P) (amp : ℕ) (shift : ℝ) (x : F) (m : ℤ) :
    (sourceVertexFrozenGuard time phase form amp shift).holds x m ↔
      upperCondition (sourceFrozenVertexBoundary shift) (form.value (time x) (phase x) (-1)
        ((amp : ℝ) * (m : ℝ))) 0 := by
  let tag := sourceFrozenVertexBoundary shift
  let frozen := SourceStageFrozenGuard.ofChamberForm time phase form amp tag
  have hvalue : -frozen.linear x + -frozen.offsetTerm + -frozen.scale * (m : ℝ) =
      -(form.value (time x) (phase x) (-1) ((amp : ℝ) * (m : ℝ))) := by
    change -(form.time * time x + form.phase (phase x)) + -(-form.own) +
      -(form.scale * (amp : ℝ)) * (m : ℝ) = _
    unfold SourceChamberForm.value SourceChamberForm.horizontal
    ring
  change upperCondition (sourceFrozenVertexBoundary shift) 0
    ((-frozen.linear) x + -frozen.offsetTerm + -frozen.scale * (m : ℝ)) ↔ _
  rw [LinearMap.neg_apply, hvalue]
  cases sourceFrozenVertexBoundary shift <;> simp only [upperCondition] <;> constructor <;>
    intro h <;> linarith

private theorem source_unused_slack_frozen_condition {raw frozen shift gap : ℝ}
    (hgap : 0 < gap) (hsep : raw = 0 ∨ gap ≤ |raw|)
    (hclose : |shift| ≤ gap / 2) (hshift : shift ≠ 0) (hstable : sourceChamberAgrees raw frozen) :
    0 ≤ raw + shift ↔ upperCondition (sourceFrozenVertexBoundary shift) frozen 0 := by
  classical
  obtain ⟨hne, hsign⟩ := sourcePerturbation_unused_slack hgap hsep hclose hshift
  have hnonneg : 0 ≤ raw + shift ↔ 0 < raw + shift := ⟨fun h => lt_of_le_of_ne h hne.symm, le_of_lt⟩
  rw [hnonneg, hsign, ← sourceChamberAgrees.pure_gate (sourceFrozenVertexBoundary shift) hstable]
  by_cases hs : 0 < shift
  · simp only [sourceFrozenVertexBoundary, ite_eq_left hs, upperCondition]
    by_cases hr : raw = 0
    · simp [hr, hs]
    · rw [ite_eq_right hr]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (fun he => hr he.symm)⟩
  · simp only [sourceFrozenVertexBoundary, ite_eq_right hs, upperCondition]
    by_cases hr : raw = 0 <;> simp [hr, hs]

noncomputable def sourceFrozenVertexGuards (rows : R → E →L[ℝ] ℝ)
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (f : R → SourceChamberForm P)
    (amp : ℕ) (shift : R → ℝ) (I : Finset R) : List (SourceStageFrozenGuard F) := by
  classical
  exact ((Finset.univ \ I).toList.map fun j =>
    sourceVertexFrozenGuard time phase (sourceVertexGuard rows f I j) amp (sourceSlack rows shift I j))

theorem sourceFrozenVertexGuards_length (rows : R → E →L[ℝ] ℝ)
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (f : R → SourceChamberForm P)
    (amp : ℕ) (shift : R → ℝ) (I : Finset R) :
    (sourceFrozenVertexGuards rows time phase f amp shift I).length ≤ Fintype.card R := by
  classical
  simpa only [sourceFrozenVertexGuards, List.length_map, Finset.length_toList, Finset.card_univ] using
    (Finset.card_le_card (Finset.sdiff_subset : (Finset.univ \ I) ⊆ Finset.univ))

theorem sourceFrozenVertexGuards_iff (rows : R → E →L[ℝ] ℝ)
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (f : R → SourceChamberForm P)
    (amp : ℕ) (shift : R → ℝ) (I : Finset R) (hI : I ∈ sourceActiveRowBases rows)
    (x : F) (h m : ℤ) {gap : ℝ} (hgap : 0 < gap)
    (hsep : ∀ j ∉ I, sourceSlack rows (fun i => (f i).value (time x) (phase x) (h : ℝ)
        ((amp : ℝ) * (m : ℝ))) I j = 0 ∨
      gap ≤ |sourceSlack rows (fun i => (f i).value (time x) (phase x) (h : ℝ)
        ((amp : ℝ) * (m : ℝ))) I j|)
    (hshift : ∀ j ∉ I, 0 < |sourceSlack rows shift I j| ∧ |sourceSlack rows shift I j| ≤ gap / 2)
    (hstable : ∀ j ∉ I, sourceChamberAgrees
      ((sourceVertexGuard rows f I j).value (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ)))
      ((sourceVertexGuard rows f I j).value (time x) (phase x) (-1) ((amp : ℝ) * (m : ℝ)))) :
    (∀ g ∈ sourceFrozenVertexGuards rows time phase f amp shift I, g.holds x m) ↔
      ∀ j ∉ I, 0 ≤ sourceSlack rows
        ((fun i => (f i).value (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ))) + shift) I j := by
  classical
  have hbij := (mem_sourceActiveRowBases rows).mp hI
  simp only [sourceFrozenVertexGuards, List.forall_mem_map, Finset.mem_toList, Finset.mem_sdiff,
    Finset.mem_univ, true_and, sourceVertexFrozenGuard_holds]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [sourceSlack_add_bounds rows _ shift I hbij j]
  have hag := hstable j hj
  rw [← sourceVertexGuard_value rows f I j hbij (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ))] at hag
  exact (source_unused_slack_frozen_condition hgap (hsep j hj) (hshift j hj).2
    (abs_pos.mp (hshift j hj).1) hag).symm

end FrozenVertex

end Erdos269Proof

end

/- Inlined local module SourcePolarityFrozenPacket. -/
section


/-! The same finite candidate bases and frozen affine guards on every surviving packet corner. -/
namespace Erdos269Proof

open scoped BigOperators

section FrozenPacket

variable {L A G R E F P : Type*} [AddCommGroup G] [Fintype R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- At a packet corner, the surviving candidate bases are exactly the distinct perturbed vertices. -/
structure SourceFrozenChamberCorner [DecidableEq R] (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (x : F) (h m : ℤ) (amp : ℕ)
    (tag : R → GateBoundary) (origin : G → E) (B : Finset G) (shifts : A → G)
    (packets : Finset (Finset A)) (S : Finset A) (mask : Prop)
    (shift : R → ℝ) (height : E →L[ℝ] ℝ) : Prop where
  vertex_presence :
    let raw := fun i => (f i).value (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ))
    ∀ I, I ∈ sourceVertices rows (raw + shift) ↔
      I ∈ sourceActiveRowBases rows ∧
        ∀ g ∈ sourceFrozenVertexGuards rows time phase f amp shift I, g.holds x m
  apex_injective :
    let raw := fun i => (f i).value (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ))
    Set.InjOn (sourceApex (fun i => (rows i).toLinearMap) (raw + shift))
      (sourceVertices rows (raw + shift) : Set (Finset R))
  signed_count :
    let raw := fun i => (f i).value (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ))
    predicateBit mask * (∑ z ∈ B, predicateBit (∀ j, upperCondition (tag j) (raw j)
      (rows j (origin z)))) =
      ∑ I ∈ sourceActiveRowBases rows,
        predicateBit (∀ g ∈ sourceFrozenVertexGuards rows time phase f amp shift I, g.holds x m) *
          (predicateBit mask * (∑ z ∈ commonSourceClip B shifts packets,
            polarizedBasis I (fun j => 0 < height (sourceRay (fun i => (rows i).toLinearMap) I j))
              (fun j => upperCondition (tag j) (raw j)
                (rows j (origin (z + ∑ a ∈ S, shifts a))))))

theorem clipped_source_frozen_chamber_corner_of_perturbation [DecidableEq R]
    (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (guards : Finset (SourceChamberForm P)) (hincl : sourceVertexGuards rows f ⊆ guards)
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (x : F) (h m : ℤ)
    {T W V M : ℝ} {amp : ℕ} (hV : 1 ≤ V) (hM : 1 ≤ M) (hamp : 1 ≤ amp)
    (hTube : |time x| ≤ T ∧ ‖phase x‖ ≤ W)
    (hsuffix : 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ M)
    (hleft : -V ≤ (h : ℝ) ∧ (h : ℝ) ≤ -1)
    (hscale : ∀ g ∈ guards, g.own ≠ 0 → (amp : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (amp : ℝ) * |g.scale|)
    (hclear : ∀ g ∈ guards, g.clear T W V amp (time x) (phase x) (m : ℝ))
    (tag : R → GateBoundary) (origin : G → E) (B : Finset G) (shifts : A → G)
    (packets : Finset (Finset A)) (S : Finset A) (hS : S ∈ packets) (mask : Prop)
    {gap : ℝ} (hgap : 0 < gap) (shift : R → ℝ)
    (hshift : ∀ j, |shift j| ≤ gap / 2)
    (hsigned : ∀ j, match tag j with | .strict => shift j < 0 | .weak => 0 < shift j)
    (hslack : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, 0 < |sourceSlack rows shift I j| ∧ |sourceSlack rows shift I j| ≤ gap / 2)
    (height : E →L[ℝ] ℝ) (hheight : sourceHeightGeneric rows height) :
    let raw := fun i => (f i).value (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ))
    (∀ z ∈ finiteAlignedClip B shifts S packets, ∀ j,
      raw j - rows j (origin z) = 0 ∨ gap ≤ |raw j - rows j (origin z)|) →
    (∀ I j, sourceSlack rows raw I j = 0 ∨ gap ≤ |sourceSlack rows raw I j|) →
    IsCompact (sourceRegion rows (raw + shift)) →
    (∀ z ∈ finiteAlignedClip B shifts S packets,
      (∀ j, upperCondition (tag j) (raw j) (rows j (origin z))) → z ∈ B) →
    SourceFrozenChamberCorner rows f time phase x h m amp tag origin B shifts packets S mask shift height := by
  classical
  dsimp only
  intro hgate hvertex hcompact hcap
  let raw := fun i => (f i).value (time x) (phase x) (h : ℝ) ((amp : ℝ) * (m : ℝ))
  let present (I : Finset R) :=
    ∀ g ∈ sourceFrozenVertexGuards rows time phase f amp shift I, g.holds x m
  have hpresent : ∀ I ∈ sourceActiveRowBases rows, present I ↔
      ∀ j ∉ I, 0 ≤ sourceSlack rows (raw + shift) I j := by
    intro I hI
    apply sourceFrozenVertexGuards_iff rows time phase f amp shift I hI x h m hgap
    · exact fun j _ => hvertex I j
    · exact hslack I ((mem_sourceActiveRowBases rows).mp hI)
    · intro j hj
      let guard := sourceVertexGuard rows f I j
      have hg : guard ∈ guards := hincl
        (sourceVertexGuard_mem rows f I j ((mem_sourceActiveRowBases rows).mp hI) hj)
      exact guard.stable hV hM hamp hsuffix.1 hsuffix.2 hleft.1 hleft.2 hTube.1 hTube.2
        (hscale guard hg) (hclear guard hg)
  have hsimple : sourceSimple rows (raw + shift) := by
    apply sourceSimple_of_unused_slack
    intro I hI j hj
    rw [sourceSlack_add_bounds rows raw shift I hI j]
    obtain ⟨hn, hb⟩ := hslack I hI j hj
    exact (sourcePerturbation_unused_slack hgap (hvertex I j) hb (abs_pos.mp hn)).1
  refine ⟨?_, sourceVertices_apex_injOn rows (raw + shift) hsimple, ?_⟩
  · change ∀ I : Finset R,
      I ∈ sourceVertices rows (raw + shift) ↔ I ∈ sourceActiveRowBases rows ∧ present I
    intro I
    rw [sourceVertices_eq_active_filter rows (raw + shift) present hpresent, Finset.mem_filter]
  · exact clipped_source_candidate_count rows tag origin B shifts packets S hS mask raw shift present
      height hheight hcompact hsimple hpresent
      (fun z hz j => sourcePerturbation_exact_gate (tag j) hgap (hshift j) (hgate z hz j) (hsigned j)) hcap

theorem clipped_source_frozen_chamber_packet [DecidableEq R] [Nonempty R]
    (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (guards : Finset (SourceChamberForm P)) (hincl : sourceVertexGuards rows f ⊆ guards)
    (samples : Finset L) (packets : Finset (Finset A))
    (time : F →ₗ[ℝ] ℝ) (phase : F →ₗ[ℝ] P) (base : L → F)
    (m : L → ℤ) (h : L → Finset A → ℤ)
    {T W V M : ℝ} {amp : ℕ} (hV : 1 ≤ V) (hM : 1 ≤ M) (hamp : 1 ≤ amp)
    (hTube : ∀ l ∈ samples, |time (base l)| ≤ T ∧ ‖phase (base l)‖ ≤ W)
    (hsuffix : ∀ l ∈ samples, 1 ≤ (m l : ℝ) ∧ (m l : ℝ) ≤ M)
    (hleft : ∀ l ∈ samples, ∀ S ∈ packets, -V ≤ (h l S : ℝ) ∧ (h l S : ℝ) ≤ -1)
    (hscale : ∀ g ∈ guards, g.own ≠ 0 → (amp : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (amp : ℝ) * |g.scale|)
    (tag : R → GateBoundary) (origin : G → E) (B : L → Finset G) (shifts : L → A → G)
    (mask : L → Finset A → Prop)
    (hcompact : ∀ bound : R → ℝ, IsCompact (sourceRegion rows bound))
    (hcap : ∀ l ∈ samples, ∀ S ∈ packets, ∀ z ∈ finiteAlignedClip (B l) (shifts l) S packets,
      (∀ j, upperCondition (tag j)
        (sourceChamberPacketBounds f (time ∘ base) (phase ∘ base) m h amp l S j)
        (rows j (origin z))) → z ∈ B l) :
    ∃ (perturb : R → ℚ) (height : E →L[ℝ] ℝ), sourceHeightGeneric rows height ∧
      ∀ l ∈ sourceChamberSurvivors samples guards (time ∘ base) (phase ∘ base) m T W V amp,
        ∀ S ∈ packets,
        SourceFrozenChamberCorner rows f time phase (base l) (h l S) (m l) amp tag origin
          (B l) (shifts l) packets S (mask l S) (fun j => (perturb j : ℝ)) height := by
  classical
  let raw := sourceChamberPacketBounds f (time ∘ base) (phase ∘ base) m h amp
  obtain ⟨gap, hgap, hgate, hvertex⟩ :=
    clipped_source_has_uniform_finite_gap rows origin samples raw B shifts packets
  obtain ⟨perturb, hperturb, hsigned, hslack⟩ := sourcePerturbation_rational_grid rows tag hgap
  obtain ⟨height, hheight⟩ := sourceHeight_exists rows
  refine ⟨perturb, height, hheight, fun l hl S hS => ?_⟩
  obtain ⟨hl, hclear⟩ := (mem_sourceChamberSurvivors samples guards (time ∘ base) (phase ∘ base)
    m T W V amp l).mp hl
  exact clipped_source_frozen_chamber_corner_of_perturbation rows f guards hincl time phase
    (base l) (h l S) (m l) hV hM hamp (hTube l hl) (hsuffix l hl) (hleft l hl S hS) hscale
    hclear tag origin (B l) (shifts l) packets S hS (mask l S) hgap _ hperturb
    hsigned hslack height hheight (hgate l hl S hS) (hvertex l hl S hS) (hcompact _) (hcap l hl S hS)

end FrozenPacket

end Erdos269Proof

end

/- Inlined local module NormalizedIntegerLattice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The actual normalized image of the integer source lattice. -/

namespace Erdos269Proof

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable abbrev normalizedIntegerLattice (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E) :
    Submodule ℤ E :=
  ZLattice.comap ℝ (integerEuclideanLattice (Fin m)) D.symm.toLinearMap

theorem normalizedIntegerLattice_discrete (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E) :
    DiscreteTopology (normalizedIntegerLattice D) := by
  unfold normalizedIntegerLattice
  infer_instance

theorem normalizedIntegerLattice_full (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E) :
    IsZLattice ℝ (normalizedIntegerLattice D) := by
  unfold normalizedIntegerLattice
  infer_instance

theorem mem_normalizedIntegerLattice (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E) (x : E) :
    x ∈ normalizedIntegerLattice D ↔ ∃ z : Fin m → ℤ, x = D (integerEuclideanCast m z) := by
  change D.symm x ∈ integerEuclideanLattice (Fin m) ↔ _
  rw [mem_integerEuclideanLattice]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa only [ContinuousLinearEquiv.apply_symm_apply, integerEuclideanCast_apply] using congrArg D hz
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply, integerEuclideanCast_apply]

theorem normalized_integer_vector_mem (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (z : Fin m → ℤ) : D (integerEuclideanCast m z) ∈ normalizedIntegerLattice D :=
  (mem_normalizedIntegerLattice D _).mpr ⟨z, rfl⟩

theorem integerEuclideanCast_single (j : Fin m) :
    integerEuclideanCast m (Pi.single j (1 : ℤ)) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
  classical
  ext i
  simp [integerEuclideanCast_apply, Pi.single_apply]

end Erdos269Proof

end
