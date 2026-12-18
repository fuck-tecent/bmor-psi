import Conjectures.Erdos.P269.Part19
noncomputable section
/- Inlined local module ForcingLiteralCrossing. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Actual original crossings underlying the sparse-root support deletion. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

def literalAllKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ) :
    Finset (LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  events.sigma fun a =>
    (forcingPacketTerms (long.map (forcingOwnClock a.1))).toFinset ×ˢ
      (Finset.range (short a.1).natAbs ×ˢ (G.literalRootTerms a).toFinset)

theorem mem_literalAllKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (k : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    k ∈ G.literalAllKeys events long short ↔
      k.1 ∈ events ∧ k.2.1 ∈ forcingPacketTerms (long.map (forcingOwnClock k.1.1)) ∧
      k.2.2.1 < (short k.1.1).natAbs ∧ k.2.2.2 ∈ G.literalRootTerms k.1 := by
  simp only [literalAllKeys, Finset.mem_sigma, Finset.mem_product,
    Finset.mem_range, List.mem_toFinset]

def literalCrossingKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ) :
    Finset (LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  (G.literalAllKeys events long short).filter fun k => ¬mainRowTerminal k.2.2.2.2.1.band

theorem mem_literalCrossingKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (k : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    k ∈ G.literalCrossingKeys events long short ↔
      k.1 ∈ events ∧ k.2.1 ∈ forcingPacketTerms (long.map (forcingOwnClock k.1.1)) ∧
      k.2.2.1 < (short k.1.1).natAbs ∧
      k.2.2.2 ∈ G.literalRootTerms k.1 ∧ ¬mainRowTerminal k.2.2.2.2.1.band := by
  simp only [literalCrossingKeys, Finset.mem_filter, mem_literalAllKeys, and_assoc]

theorem literalArcKeys_subset_all (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ) :
    G.literalArcKeys events long short ⊆ G.literalAllKeys events long short := by
  intro k hk
  obtain ⟨ha,ht,hj,hs,_⟩ := (G.mem_literalArcKeys events long short k).mp hk
  exact (G.mem_literalAllKeys events long short k).mpr ⟨ha,ht,hj,hs⟩

theorem literalCrossingKeys_subset_all (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ) :
    G.literalCrossingKeys events long short ⊆ G.literalAllKeys events long short :=
  Finset.filter_subset _ _

theorem literalAllKeys_card (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (U : ℕ) (hU : ∀ a ∈ events, (short a.1).natAbs ≤ U) :
    (G.literalAllKeys events long short).card ≤
      events.card * (2 ^ long.length * U * (mainPrimeRosterBound r bands * 2 ^ G.clocks.length)) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  unfold literalAllKeys
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ a ∈ events,
        (2 ^ long.length * U * (mainPrimeRosterBound r bands * 2 ^ G.clocks.length)) := by
      apply Finset.sum_le_sum
      intro a ha
      simp only [Finset.card_product, Finset.card_range]
      have hlong := (List.toFinset_card_le (forcingPacketTerms (long.map (forcingOwnClock a.1)))).trans_eq
        (by rw [forcingPacketTerms_length, List.length_map])
      have ht := G.term_bounds (p.symm a.1)
      have hb := forcingRosterActualTerms_length_le (fun e : Fin r → ℤ => e (p.symm a.1))
        (G.terms (p.symm a.1)) G.clocks.length (fun x hx => (ht.2.2 x hx).1)
      exact (Nat.mul_le_mul hlong (Nat.mul_le_mul (hU a ha)
        ((List.toFinset_card_le _).trans (hb.trans (Nat.mul_le_mul_right _ ht.1))))).trans_eq
        (by ac_rfl)
    _ = _ := by simp

def literalOffset (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) : ℤ :=
  key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ) +
    m * (key.2.2.2.2.2 - G.literalReflection (p.symm key.1.1))

variable {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)

def literalCrossingSet (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (x : frame.lattice) : Set (MainComplement (Fin r) (p.symm key.1.1) → ℤ) :=
  let i := p.symm key.1.1
  let period := mainRowPeriods (fun k => (p k : ℕ))
  let s := key.2.2.2.2.1
  let ret := G.returns i s
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  mainCrossingSet (fun j : MainComplement (Fin r) i => period j) s.box (period i) 0
    ret.source (ret.clock i) m (frame.integralCoordinates x i + G.literalOffset m key)

def literalCrossingAt (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (x : frame.lattice) : ℤ :=
  let i := p.symm key.1.1
  let period := mainRowPeriods (fun k => (p k : ℕ))
  let s := key.2.2.2.2.1
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  mainRowCrossing (fun j : MainComplement (Fin r) i => period j) (period i) (fun e => e i)
    (G.returns i s) s m (frame.integralCoordinates x i + G.literalOffset m key)

theorem abs_literalCrossingAt (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (x : frame.lattice) :
    |(G.literalCrossingAt frame m key x : ℝ)| = (G.literalCrossingSet frame m key x).ncard := by
  unfold literalCrossingAt mainRowCrossing literalCrossingSet
  dsimp only
  split <;> simp

theorem literalCrossingAt_eq_zero_of_empty (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (x : frame.lattice) (h : G.literalCrossingSet frame m key x = ∅) :
    G.literalCrossingAt frame m key x = 0 := by
  have hz := G.abs_literalCrossingAt frame m key x
  rw [h, Set.ncard_empty, Nat.cast_zero, abs_eq_zero] at hz
  exact_mod_cast hz

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module LatticeAveraging. -/
section





/-! Averaging translates of a set over a lattice fundamental domain. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal

theorem lattice_translate_measure_bound {E : Type*}
    [AddCommGroup E] [MeasurableSpace E]
    (L : AddSubgroup E) [Countable L] [MeasurableVAdd L E]
    (μ : Measure E) [VAddInvariantMeasure L E μ]
    {F B : Set E} (hF : IsAddFundamentalDomain L F μ)
    (hB : MeasurableSet B) (N : ℕ)
    (hcount : ∀ x : E, ∀ S : Finset L,
      (∀ g ∈ S, x ∈ g +ᵥ B) → S.card ≤ N) :
    μ B ≤ (N : ℝ≥0∞) * μ F := by
  classical
  let f : L → E → ℝ≥0∞ := fun g => (g +ᵥ B).indicator (fun _ => 1)
  have hsum (x : E) : ∑' g, f g x ≤ N := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    let T := S.filter (fun g => x ∈ g +ᵥ B)
    have heq : ∑ g ∈ S, f g x = (T.card : ℝ≥0∞) := by
      simp [f, T, Set.indicator_apply, Finset.sum_boole]
    rw [heq]
    exact_mod_cast hcount x T (fun g hg => (Finset.mem_filter.mp hg).2)
  have hf (g : L) : Measurable (f g) :=
    measurable_const.indicator (hB.const_vadd g)
  calc
    μ B = ∑' g : L, μ ((g +ᵥ B) ∩ F) := hF.measure_eq_tsum B
    _ = ∑' g : L, ∫⁻ x in F, f g x ∂μ := by
      apply tsum_congr
      intro g
      rw [lintegral_indicator_const (hB.const_vadd g), one_mul,
        Measure.restrict_apply (hB.const_vadd g), Set.inter_comm]
    _ = ∫⁻ x in F, ∑' g : L, f g x ∂μ :=
      (lintegral_tsum (fun g => (hf g).aemeasurable)).symm
    _ ≤ ∫⁻ _x in F, (N : ℝ≥0∞) ∂μ := lintegral_mono hsum
    _ = (N : ℝ≥0∞) * μ F := by simp

theorem symmetric_lattice_volume_bound {E : Type*}
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (L : AddSubgroup E) [Countable L] [MeasurableVAdd L E]
    (μ : Measure E) [VAddInvariantMeasure L E μ]
    {F B : Set E} (hF : IsAddFundamentalDomain L F μ)
    (hB : MeasurableSet B) (hconv : Convex ℝ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (targets : Finset L)
    (htargets : ∀ z : L, (z : E) ∈ (2 : ℝ) • B → z ∈ targets) :
    μ B ≤ (targets.card : ℝ≥0∞) * μ F := by
  classical
  apply lattice_translate_measure_bound L μ hF hB targets.card
  intro x S hS
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hax := hS a ha
    obtain ⟨u, hu, hxu⟩ := hax
    apply Finset.card_le_card_of_injOn (fun g => g - a)
    · intro g hg
      apply htargets
      obtain ⟨v, hv, hxv⟩ := hS g hg
      have hdiff : ((g - a : L) : E) = u - v := by
        change (a : E) + u = x at hxu
        change (g : E) + v = x at hxv
        change (g : E) - a = u - v
        apply sub_eq_sub_iff_add_eq_add.mpr
        simpa only [add_comm u (a : E)] using hxv.trans hxu.symm
      rw [hdiff]
      have hhalf := centered_difference_mem hconv hsym hu hv
      refine ⟨(1 / 2 : ℝ) • (u - v), hhalf, ?_⟩
      change (2 : ℝ) • ((1 / 2 : ℝ) • (u - v)) = u - v
      simp only [smul_smul]
      norm_num
    · intro g hg h hh heq
      exact (sub_left_inj).mp heq
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end Erdos269Proof

end

/- Inlined local module SourceRootVolume. -/
section




/-! Ordinary projection and normalized-volume bounds for the enlarged lift. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal Pointwise

theorem sourceRoot_own_sections {r : ℕ} (own : Fin r)
    (ordinary zeroOwn : Finset (Fin r → ℤ)) (ownIndices : Finset ℤ)
    (hown : ∀ z ∈ ordinary, z own ∈ ownIndices)
    (hdiff : ∀ a ∈ ordinary, ∀ b ∈ ordinary, a own = b own → a - b ∈ zeroOwn) :
    ordinary.card ≤ ownIndices.card * zeroOwn.card := by
  classical
  let fiber := fun b => ordinary.filter fun z => z own = b
  have hcard (b : ℤ) : (fiber b).card ≤ zeroOwn.card := by
    by_cases hne : (fiber b).Nonempty
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨haOrd, haOwn⟩ := Finset.mem_filter.mp ha
      apply Finset.card_le_card_of_injOn (fun z => z - a)
      · intro z hz
        obtain ⟨hzOrd, hzOwn⟩ := Finset.mem_filter.mp hz
        exact hdiff z hzOrd a haOrd (hzOwn.trans haOwn.symm)
      · intro x _ y _ hxy
        exact sub_left_injective hxy
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  by_contra h
  obtain ⟨b, _, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hown (Nat.lt_of_not_ge h)
  exact (not_lt_of_ge (hcard b)) hlarge

theorem sourceRoot_normalized_average {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (M : Submodule ℤ F) [DiscreteTopology M] [IsZLattice ℝ M]
    {T : Set F} (hT : MeasurableSet T) (hconv : Convex ℝ T)
    (hsym : ∀ y ∈ T, -y ∈ T) (points : Finset M)
    (hpoints : ∀ y : M, (y : F) ∈ (2 : ℝ) • T → y ∈ points) :
    volume.real T / ZLattice.covolume M ≤ points.card := by
  classical
  let : Module.Free ℤ M := ZLattice.module_free ℝ M
  let : Module.Finite ℤ M := ZLattice.module_finite ℝ M
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ M)
  let b := Module.Free.chooseBasis ℤ M
  let bR := b.ofZLatticeBasis ℝ M
  let : Countable M.toAddSubgroup := Function.Injective.countable
    (f := fun y : M.toAddSubgroup => b.equivFun ⟨y, y.property⟩)
    (fun _ _ hy => Subtype.ext (congrArg Subtype.val (b.equivFun.injective hy)))
  have hfund : IsAddFundamentalDomain M.toAddSubgroup (ZSpan.fundamentalDomain bR)
      (volume : Measure F) := ZLattice.isAddFundamentalDomain b volume
  have h := symmetric_lattice_volume_bound M.toAddSubgroup volume hfund
    hT hconv hsym points hpoints
  have hfinite : volume (ZSpan.fundamentalDomain bR) ≠ ∞ :=
    (ZSpan.fundamentalDomain_isBounded bR).measure_lt_top.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfinite) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  change volume.real T ≤ (points.card : ℝ) * volume.real (ZSpan.fundamentalDomain bR) at hr
  rw [← ZLattice.covolume_eq_measure_fundamentalDomain M volume (ZLattice.isAddFundamentalDomain b volume)] at hr
  exact (div_le_iff₀ (ZLattice.covolume_pos M)).mpr hr

/-- Averaging, residue-class packing, and the own-index quantile bound in one comparison. -/
theorem sourceRoot_ordinary_normalized_volume {F : Type*} {r k : ℕ}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (M : Submodule ℤ F) [DiscreteTopology M] [IsZLattice ℝ M]
    {T : Set F} (hT : MeasurableSet T) (hconv : Convex ℝ T)
    (hsym : ∀ y ∈ T, -y ∈ T) (points : Finset M)
    (hpoints : ∀ y : M, (y : F) ∈ (2 : ℝ) • T → y ∈ points)
    (ordinaryMap : M → (Fin r → ℤ)) (hmap : Function.Injective ordinaryMap)
    {K : Set (Fin r → ℝ)} (hK : Convex ℝ K) (hKsym : ∀ y ∈ K, -y ∈ K)
    (hKzero : 0 ∈ K) {L : ℝ} (hL : 0 ≤ L) (hk : 0 < k) (hscale : 2 * L ≤ k)
    (ordinary zeroOwn : Finset (Fin r → ℤ)) (own : Fin r) (ownIndices : Finset ℤ)
    (hDilation : ∀ y ∈ points, ∃ u ∈ K, realVector (ordinaryMap y) = L • u)
    (hOrdinary : ∀ z : Fin r → ℤ, realVector z ∈ K → z ∈ ordinary)
    (hown : ∀ z ∈ ordinary, z own ∈ ownIndices)
    (hdiff : ∀ a ∈ ordinary, ∀ b ∈ ordinary, a own = b own → a - b ∈ zeroOwn) :
    volume.real T / ZLattice.covolume M ≤ (k : ℝ) ^ r * ownIndices.card * zeroOwn.card := by
  classical
  have hAvg := sourceRoot_normalized_average M hT hconv hsym points hpoints
  have hDil := integer_dilation_count hk hK hKsym hKzero hL hscale
    (points.image ordinaryMap) ordinary
    (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact hDilation y hy) hOrdinary
  rw [Finset.card_image_of_injective _ hmap] at hDil
  have hCount := hDil.trans (Nat.mul_le_mul_left (k ^ r)
    (sourceRoot_own_sections own ordinary zeroOwn ownIndices hown hdiff))
  rw [← mul_assoc] at hCount
  exact hAvg.trans (by exact_mod_cast hCount)

set_option maxHeartbeats 2000000 in
/-- Exact normalization before bounding the kernel covolume. -/
theorem sourceRoot_normalized_projection_comparison {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) {C O : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ z : E, volume {y : f.ker | z + y ∈ B} ≤ ENNReal.ofReal C)
    (hordinary : volume.real T / ZLattice.covolume M ≤ O) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (O * (C / ZLattice.covolume (L.comap (f.ker.subtype.restrictScalars ℤ)))) := by
  obtain ⟨_, _, h⟩ := lattice_projection_count L M f hmap hsurj hconvex hzero
    hsymmetric hbounded hB hspan points hpoints hT hTfinite hsupport hC
    (fun _ _ z => hfiber z)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right hordinary
    (div_nonneg hC (by unfold ZLattice.covolume; exact ENNReal.toReal_nonneg))

end Erdos269Proof

end

/- Inlined local module ProjectedPeriod. -/
section


/-! Exact projected-period divisibility used at a dense root lift. -/

namespace Erdos269Proof

theorem projected_period_divides {G : Type*} [AddCommGroup G]
    (H : Submodule ℤ (G × ℤ)) (q : ℤ)
    (hperiod : ∀ z : ℤ, (0, z) ∈ H ↔ q ∣ z)
    (x : G) (v : ℤ) (hxv : (x, v) ∈ H) :
    q ∣ (((H.comap (LinearMap.inl ℤ G ℤ)).toAddSubgroup.index : ℕ) : ℤ) * v := by
  let K := H.comap (LinearMap.inl ℤ G ℤ)
  let D := K.toAddSubgroup.index
  have hDx : D • x ∈ K := K.toAddSubgroup.nsmul_index_mem x
  have hzero : (D • x, (0 : ℤ)) ∈ H := hDx
  have hmultiple : D • (x, v) ∈ H := H.nsmul_mem hxv D
  have hsub := H.sub_mem hmultiple hzero
  have hv : (0, (D : ℤ) * v) ∈ H := by
    simpa only [Prod.smul_mk, nsmul_eq_mul, Prod.mk_sub_mk, sub_self, sub_zero] using hsub
  exact (hperiod _).mp hv

end Erdos269Proof

end

/- Inlined local module SourceRootLift. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The centered enlargement of an original signed crossing. -/

namespace Erdos269Proof

structure SourceRootBand where
  lowerBoundary : GateBoundary
  upperBoundary : GateBoundary
  lower : ℝ
  upper : ℝ

def SourceRootBand.Holds (b : SourceRootBand) (m t : ℝ) : Prop :=
  upperCondition b.lowerBoundary t (m * b.lower) ∧
    upperCondition b.upperBoundary (m * b.upper) t

theorem SourceRootBand.center_bound (b : SourceRootBand) {m t : ℝ}
    (h : b.Holds m t) :
    |t - m * ((b.lower + b.upper) / 2)| ≤ m * ((b.upper - b.lower) / 2) := by
  have hl : m * b.lower ≤ t := by
    have h₁ := h.1
    cases hh : b.lowerBoundary <;> simp only [hh, upperCondition] at h₁
    · exact h₁.le
    · exact h₁
  have hu : t ≤ m * b.upper := by
    have h₂ := h.2
    cases hh : b.upperBoundary <;> simp only [hh, upperCondition] at h₂
    · exact h₂.le
    · exact h₂
  rw [abs_le]
  constructor <;> linarith

section Body

variable {E ρ : Type*} [AddCommGroup E] [Module ℝ E]

/-- Each row can be an ordinary coordinate, log residual, pure time, phase,
or relative own-minus-reference time. -/
def sourceRootBody (row : ρ → E →ₗ[ℝ] ℝ) (radius : ρ → ℝ) : Set E :=
  {a | ∀ j, |row j a| ≤ radius j}

theorem sourceRootBody_convex (row : ρ → E →ₗ[ℝ] ℝ) (radius : ρ → ℝ) :
    Convex ℝ (sourceRootBody row radius) := by
  intro x hx y hy a b ha hb hab j
  simp only [map_add, map_smul, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    a * |row j x| + b * |row j y| ≤ a * radius j + b * radius j :=
      (add_le_add) (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = radius j := by rw [← add_mul, hab, one_mul]

theorem sourceRootBody_zero (row : ρ → E →ₗ[ℝ] ℝ) {radius : ρ → ℝ}
    (h : ∀ j, 0 ≤ radius j) : (0 : E) ∈ sourceRootBody row radius := by
  intro j
  simpa only [map_zero, abs_zero] using h j

theorem sourceRootBody_symmetric (row : ρ → E →ₗ[ℝ] ℝ) (radius : ρ → ℝ)
    {x : E} (hx : x ∈ sourceRootBody row radius) : -x ∈ sourceRootBody row radius := by
  intro j
  simpa only [map_neg, abs_neg] using hx j

theorem sourceRootBody_cross_scaled (row : ρ → E →ₗ[ℝ] ℝ)
    (origin capA capB capZ radius : ρ → ℝ)
    {a b z : E} {m m' : ℝ}
    (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (ha : ∀ j, |row j a - m * origin j| ≤ capA j)
    (hb : ∀ j, |row j b - m' * origin j| ≤ capB j)
    (hz : z ∈ sourceRootBody row capZ)
    (hcap : ∀ j, m' * capA j + m * capB j + capZ j ≤ radius j) :
    m' • a - m • b + z ∈ sourceRootBody row radius := by
  intro j
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  have heq : m' * row j a - m * row j b =
      m' * (row j a - m * origin j) - m * (row j b - m' * origin j) := by ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply le_trans _ (hcap j)
  apply add_le_add _ (hz j)
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hm', abs_of_nonneg hm]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha j) hm')
    (mul_le_mul_of_nonneg_left (hb j) hm)

theorem sourceRootBody_same_scale (row : ρ → E →ₗ[ℝ] ℝ)
    (origin capA capB capZ radius : ρ → ℝ)
    {a b z : E} {m : ℝ}
    (ha : ∀ j, |row j a - m * origin j| ≤ capA j)
    (hb : ∀ j, |row j b - m * origin j| ≤ capB j)
    (hz : z ∈ sourceRootBody row capZ)
    (hcap : ∀ j, capA j + capB j + capZ j ≤ radius j) :
    a - b + z ∈ sourceRootBody row radius := by
  intro j
  simp only [map_add, map_sub]
  rw [show row j a - row j b = (row j a - m * origin j) -
      (row j b - m * origin j) by ring]
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add (ha j) (hb j))) (hz j)).trans (hcap j))

theorem sourceRootBody_relative_bound {n x t logOwn h C δ : ℝ}
    (hn : n = x + h) (hlog : 0 ≤ logOwn) (hh : |h| ≤ C)
    (hx : |logOwn * x - t| ≤ δ) :
    |logOwn * n - t| ≤ logOwn * C + δ := by
  rw [show logOwn * n - t = logOwn * h + (logOwn * x - t) by rw [hn]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hlog]
  exact add_le_add (mul_le_mul_of_nonneg_left hh hlog) hx

end Body

section Span

variable {Z E : Type*} [AddCommGroup Z] [AddCommGroup E] [Module ℝ E]

def sourceRootWitnesses (j : Z →ₗ[ℤ] E) (B : Set E) : Set Z :=
  j ⁻¹' B

noncomputable def sourceRootSpan (j : Z →ₗ[ℤ] E) (B : Set E) : Submodule ℝ E :=
  Submodule.span ℝ (j '' sourceRootWitnesses j B)

theorem sourceRootSpan_mem (j : Z →ₗ[ℤ] E) {B : Set E} {a : Z}
    (ha : j a ∈ B) : j a ∈ sourceRootSpan j B :=
  Submodule.subset_span ⟨a, ha, rfl⟩

theorem sourceRootSpan_reference (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E)
    {a reference : Z} {m m' : ℤ} (hm' : m' ≠ 0)
    (hcross : j (m' • a - m • reference) ∈ V) :
    j a - ((m : ℝ) / (m' : ℝ)) • j reference ∈ V := by
  rw [map_sub, map_smul, map_smul, ← Int.cast_smul_eq_zsmul ℝ,
    ← Int.cast_smul_eq_zsmul ℝ] at hcross
  have h := V.smul_mem ((m' : ℝ)⁻¹) hcross
  have hne : (m' : ℝ) ≠ 0 := by exact_mod_cast hm'
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem sourceRootSpan_short_ratio (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E)
    {a b : Z} {A μ μ' : ℤ} (hA : A ≠ 0)
    (hcross : j ((A * μ') • a - (A * μ) • b) ∈ V) :
    j (μ' • a - μ • b) ∈ V := by
  rw [mul_smul, mul_smul, ← smul_sub, map_smul, ← Int.cast_smul_eq_zsmul ℝ] at hcross
  have h := V.smul_mem ((A : ℝ)⁻¹) hcross
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hA : (A : ℝ) ≠ 0), one_smul] at h

omit [Module ℝ E] in
/-- Distinct pure bases remain distinct after adding all protected zero-own
ordinary translates. -/
theorem sourceRoot_protected_count {X S : Type*} [AddCommGroup X] [DecidableEq Z]
    (j : Z →ₗ[ℤ] E) (B : Set E) (pure : Z →+ X)
    (bases : Finset X) (zeroOwn : Finset S) (lift : X → Z) (protect : S → Z)
    (anchor : Z)
    (hlift : ∀ x ∈ bases, pure (lift x) = x)
    (hzero : ∀ p ∈ zeroOwn, pure (protect p) = 0)
    (hprotect : Function.Injective protect)
    (hin : ∀ x ∈ bases, ∀ p ∈ zeroOwn, j (lift x - anchor + protect p) ∈ B) :
    ∃ points : Finset Z, points.card = bases.card * zeroOwn.card ∧
      ∀ a ∈ points, j a ∈ B := by
  classical
  let addProtected : X × S → Z := fun p => lift p.1 - anchor + protect p.2
  have hInjective : Set.InjOn addProtected (↑(bases ×ˢ zeroOwn) : Set (X × S)) := by
    rintro ⟨x, p⟩ hx ⟨y, q⟩ hy heq
    obtain ⟨hxBase, hp⟩ := Finset.mem_product.mp hx
    obtain ⟨hyBase, hq⟩ := Finset.mem_product.mp hy
    have hPure := congrArg pure heq
    simp only [addProtected, map_add, map_sub, hlift x hxBase, hlift y hyBase,
      hzero p hp, hzero q hq, add_zero, sub_left_inj] at hPure
    subst y
    have hpq : protect p = protect q := by simpa only [addProtected, add_right_inj] using heq
    exact Prod.ext rfl (hprotect hpq)
  refine ⟨(bases ×ˢ zeroOwn).image addProtected, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hInjective, Finset.card_product]
  · intro a ha
    obtain ⟨⟨x, p⟩, hp, rfl⟩ := Finset.mem_image.mp ha
    exact hin x (Finset.mem_product.mp hp).1 p (Finset.mem_product.mp hp).2

end Span

end Erdos269Proof

end

/- Inlined local module MainFilterRootProjection. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Signed ordinary vectors and the finite quantile projection at an actual root. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def mainSignedOrdinaryLift {ι : Type*} (i : ι)
    (z : MainComplement ι i → ℤ) (n : ℤ) (k : ι) : ℤ :=
  if h : k ≠ i then z ⟨k,h⟩ else -n

theorem main_signed_ordinary_lift_own {ι : Type*} (i : ι)
    (z : MainComplement ι i → ℤ) (n : ℤ) : mainSignedOrdinaryLift i z n i = -n := by
  simp [mainSignedOrdinaryLift]

theorem main_signed_ordinary_lift_source {ι : Type*} (i : ι)
    (z : MainComplement ι i → ℤ) (n : ℤ) (j : MainComplement ι i) :
    mainSignedOrdinaryLift i z n j = z j := by
  simp [mainSignedOrdinaryLift, j.property]

theorem main_signed_ordinary_lift_injective {ι : Type*} (i : ι) :
    Function.Injective (fun x : (MainComplement ι i → ℤ) × ℤ =>
      mainSignedOrdinaryLift i x.1 x.2) := by
  intro x y h
  apply Prod.ext
  · funext j
    have he := congrFun h (j : ι)
    simpa only [main_signed_ordinary_lift_source i _ _ j] using he
  · have he := congrFun h i
    simpa only [main_signed_ordinary_lift_own, neg_inj] using he

theorem main_signed_ordinary_lift_log {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    (z : MainComplement ι i → ℤ) (n : ℤ) :
    mainLogRow period (mainSignedOrdinaryLift i z n) =
      mainLogRow (fun j : MainComplement ι i => period j) z - period i * n := by
  let full := mainSignedOrdinaryLift i z n
  have h := main_signed_source_clock_residual period full (fun _ => -n) i
    (main_signed_ordinary_lift_own i z n)
  have he : (fun j : MainComplement ι i => -full j) = -z := by
    funext j
    simp [full, main_signed_ordinary_lift_source i _ _ j]
  rw [he, map_neg, sub_neg_eq_add] at h
  push_cast at h
  exact h.symm.trans (by ring)

noncomputable def mainFundedOrdinary {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) :
    Finset (ι → ℤ) :=
  (mainFundedRowSlab i s).filter (fun z => |mainLogRow period z| ≤ width)

noncomputable def mainFundedOwnIndices {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) :
    Finset ℤ :=
  mainProjected (mainFundedRowSlab i s) (mainOwnIndexHom i) (fun z => |mainLogRow period z|) width

noncomputable def mainFundedZeroOwn {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) :
    Finset (ι → ℤ) :=
  (mainCenteredBox (fun j => 2 * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j))).filter
    (fun z => z i = 0 ∧ |mainLogRow period z| ≤ 2 * width)

theorem main_funded_ordinary_mem {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) (z : ι → ℤ) :
    z ∈ mainFundedOrdinary period i s width ↔
      (∀ j, |z j| ≤ mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j)) ∧
        |mainLogRow period z| ≤ width := by
  simp only [mainFundedOrdinary, mainFundedRowSlab, Finset.mem_filter, main_centered_box_mem]

theorem main_funded_zero_own_mem {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) (z : ι → ℤ) :
    z ∈ mainFundedZeroOwn period i s width ↔
      (∀ j, |z j| ≤ 2 * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j)) ∧
        z i = 0 ∧ |mainLogRow period z| ≤ 2 * width := by
  simp only [mainFundedZeroOwn, Finset.mem_filter, main_centered_box_mem]

theorem main_funded_ordinary_own_mem {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ)
    (z : ι → ℤ) (hz : z ∈ mainFundedOrdinary period i s width) :
    z i ∈ mainFundedOwnIndices period i s width := by
  obtain ⟨hslab,hlog⟩ := Finset.mem_filter.mp hz
  exact main_mem_projected.mpr ⟨z,hslab,rfl,hlog⟩

theorem main_funded_ordinary_zero_own_diff {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ)
    (x y : ι → ℤ) (hx : x ∈ mainFundedOrdinary period i s width)
    (hy : y ∈ mainFundedOrdinary period i s width) (hown : x i = y i) :
    x - y ∈ mainFundedZeroOwn period i s width := by
  obtain ⟨hxs,hxl⟩ := (main_funded_ordinary_mem period i s width x).mp hx
  obtain ⟨hys,hyl⟩ := (main_funded_ordinary_mem period i s width y).mp hy
  refine (main_funded_zero_own_mem period i s width _).mpr ⟨?_,?_,?_⟩
  · intro j
    simpa only [Pi.sub_apply, two_mul] using
      (abs_sub (x j) (y j)).trans (add_le_add (hxs j) (hys j))
  · simp [Pi.sub_apply, hown]
  · rw [map_sub]
    exact (abs_sub _ _).trans ((add_le_add hxl hyl).trans_eq (by ring))

theorem main_funded_own_indices_card {ι : Type*} [Fintype ι] (period : ι → ℝ) (i : ι)
    {A Y γ ε ν width : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (hw : mainFundedQuantileWidth period i s ν width) :
    (mainFundedOwnIndices period i s width).card ≤ mainFundedThreshold Y ν + 1 :=
  hw.2.2.1

noncomputable section
theorem main_funded_ordinary_count {r : ℕ} (period : Fin r → ℝ) (i : Fin r)
    {A Y γ ε ν width : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (hw : mainFundedQuantileWidth period i s ν width) :
    (mainFundedOrdinary period i s width).card ≤
      (mainFundedThreshold Y ν + 1) * (mainFundedZeroOwn period i s width).card := by
  have h := sourceRoot_own_sections i (mainFundedOrdinary period i s width)
    (mainFundedZeroOwn period i s width) (mainFundedOwnIndices period i s width)
    (main_funded_ordinary_own_mem period i s width)
    (fun a ha b hb h => main_funded_ordinary_zero_own_diff period i s width a b ha hb h)
  exact h.trans (Nat.mul_le_mul_right _ (main_funded_own_indices_card period i s hw))

private noncomputable def mainRootBodyForms {r : ℕ} (period : Fin r → ℝ) :
    Option (Fin r) → ((Fin r → ℝ) →ₗ[ℝ] ℝ) :=
  fun j => j.elim (∑ k, period k • LinearMap.proj k) LinearMap.proj

private def mainRootBodyCap {r : ℕ} (i : Fin r)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) :
    Option (Fin r) → ℝ :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  fun j => j.elim width (fun k => (mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band k) : ℝ))

def mainFundedOrdinaryBody {r : ℕ} (period : Fin r → ℝ) (i : Fin r)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) :
    Set (Fin r → ℝ) :=
  sourceRootBody (mainRootBodyForms period) (mainRootBodyCap i s width)

theorem main_funded_ordinary_body_mem {r : ℕ} (period : Fin r → ℝ) (i : Fin r)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) (x : Fin r → ℝ) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    x ∈ mainFundedOrdinaryBody period i s width ↔
      (∀ k, |x k| ≤ mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band k)) ∧
        |∑ k, x k * period k| ≤ width := by
  constructor
  · intro h
    refine ⟨fun k => h (some k),?_⟩
    simpa [mainRootBodyForms, mainRootBodyCap, LinearMap.sum_apply, mul_comm] using h none
  · rintro ⟨hcoord,hlog⟩ j
    cases j with
    | some k => exact hcoord k
    | none => simpa [mainRootBodyForms, mainRootBodyCap, LinearMap.sum_apply, mul_comm] using hlog

theorem main_funded_ordinary_body_integer_mem {r : ℕ} (period : Fin r → ℝ) (i : Fin r)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands) (width : ℝ) (z : Fin r → ℤ) :
    realVector z ∈ mainFundedOrdinaryBody period i s width ↔
      z ∈ mainFundedOrdinary period i s width := by
  rw [main_funded_ordinary_body_mem, main_funded_ordinary_mem]
  change ((∀ k, |(z k : ℝ)| ≤ _) ∧ |mainLogRow period z| ≤ width) ↔ _
  constructor
  · rintro ⟨hcoord,hlog⟩
    exact ⟨fun k => by exact_mod_cast hcoord k, hlog⟩
  · rintro ⟨hcoord,hlog⟩
    exact ⟨fun k => by exact_mod_cast hcoord k, hlog⟩

theorem main_funded_ordinary_body_geometry {r : ℕ} (period : Fin r → ℝ) (i : Fin r)
    {A Y γ ε width : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hw : 0 ≤ width) :
    let K := mainFundedOrdinaryBody period i s width
    Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧ (0 : Fin r → ℝ) ∈ K := by
  refine ⟨sourceRootBody_convex _ _, fun x hx => sourceRootBody_symmetric _ _ hx,
    sourceRootBody_zero _ ?_⟩
  intro j
  cases j with
  | none => exact hw
  | some k =>
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    change (0 : ℝ) ≤ (mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band k) : ℝ)
    exact_mod_cast main_funded_slab_nonneg (γ := γ) (ε := ε) hA hY (mainRowFullBand i s.band k)

end
end Erdos269Proof

end

/- Inlined local module SourceRootEnlargement. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! One enlargement covers all still-permitted root multipliers. -/

namespace Erdos269Proof

theorem sourceRoot_uniform_enlargement {E ρ : Type*} [AddCommGroup E] [Module ℝ E]
    (row : ρ → E →ₗ[ℝ] ℝ) (origin scaled physical zeroOwn : ρ → ℝ)
    (hscaled : ∀ j, 0 ≤ scaled j) (hphysical : ∀ j, 0 ≤ physical j)
    {cap m m' : ℝ} (hcap : 1 ≤ cap) (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hmcap : m ≤ cap) (hm'cap : m' ≤ cap)
    {a b q : E}
    (ha : ∀ j, |row j a - m * origin j| ≤ m * scaled j + physical j)
    (hb : ∀ j, |row j b - m' * origin j| ≤ m' * scaled j + physical j)
    (hq : q ∈ sourceRootBody row zeroOwn) :
    let R := fun j => 2 * cap ^ 2 * scaled j + 2 * cap * physical j + zeroOwn j
    (m' • a - m • b + q ∈ sourceRootBody row R) ∧
      (m = m' → a - b + q ∈ sourceRootBody row R) := by
  dsimp only
  have hcap0 : 0 ≤ cap := by linarith
  have hcapSq : cap ≤ cap ^ 2 := by
    nlinarith [mul_nonneg hcap0 (sub_nonneg.mpr hcap)]
  have hphys (j : ρ) : physical j ≤ cap * physical j := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap (hphysical j)
  have hscaledCap (j : ρ) : m * scaled j ≤ cap * scaled j :=
    mul_le_mul_of_nonneg_right hmcap (hscaled j)
  have hscaledCap' (j : ρ) : m' * scaled j ≤ cap * scaled j :=
    mul_le_mul_of_nonneg_right hm'cap (hscaled j)
  constructor
  · apply sourceRootBody_cross_scaled row origin
      (fun j => m * scaled j + physical j) (fun j => m' * scaled j + physical j) zeroOwn
      _ hm hm' ha hb hq
    intro j
    have h0 := add_nonneg (mul_nonneg hm (hscaled j)) (hphysical j)
    have h0' := add_nonneg (mul_nonneg hm' (hscaled j)) (hphysical j)
    have h₁ : m' * (m * scaled j + physical j) ≤ cap * (cap * scaled j + physical j) :=
      mul_le_mul hm'cap (by linarith [hscaledCap j]) h0 hcap0
    have h₂ : m * (m' * scaled j + physical j) ≤ cap * (cap * scaled j + physical j) :=
      mul_le_mul hmcap (by linarith [hscaledCap' j]) h0' hcap0
    nlinarith
  · intro heq
    apply sourceRootBody_same_scale row origin
      (fun j => m * scaled j + physical j) (fun j => m' * scaled j + physical j) zeroOwn
      _ ha (by simpa only [heq] using hb) hq
    intro j
    have hs := mul_le_mul_of_nonneg_right hcapSq (hscaled j)
    linarith [hscaledCap j, hscaledCap' j, hphys j]

theorem sourceRootBody_closed {E ρ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (row : ρ → E →ₗ[ℝ] ℝ) (radius : ρ → ℝ) :
    IsClosed (sourceRootBody row radius) := by
  rw [show sourceRootBody row radius = ⋂ j, {a : E | |row j a| ≤ radius j} by
    ext x
    simp only [sourceRootBody, Set.mem_setOf_eq, Set.mem_iInter]]
  exact isClosed_iInter (fun j => isClosed_le (row j).continuous_of_finiteDimensional.abs
    continuous_const)

theorem sourceRoot_body_spans_integer_witness_space {n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    let V := integerWitnessSpace ((integerEuclideanCast n) ⁻¹' B)
    let L := witnessIntegerLattice V
    Submodule.span ℝ (V.subtype ⁻¹' B ∩ (L : Set V)) = ⊤ := by
  dsimp only
  let V := integerWitnessSpace ((integerEuclideanCast n) ⁻¹' B)
  let L := witnessIntegerLattice V
  change Submodule.span ℝ (V.subtype ⁻¹' B ∩ (L : Set V)) = ⊤
  apply (Submodule.map_injective_of_injective V.injective_subtype).eq_iff.mp
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · change Submodule.span ℝ
      (integerEuclideanCast n '' ((integerEuclideanCast n) ⁻¹' B)) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    have hv : integerEuclideanCast n z ∈ V := Submodule.subset_span ⟨z, hz, rfl⟩
    let v : V := ⟨integerEuclideanCast n z, hv⟩
    have hL : v ∈ L := by
      change integerEuclideanCast n z ∈ integerEuclideanLattice (Fin n)
      exact (mem_integerEuclideanLattice _).mpr ⟨z, rfl⟩
    exact Submodule.subset_span ⟨v, ⟨hz, hL⟩, rfl⟩

end Erdos269Proof

end

/- Inlined local module SourceRootIntegralLift. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The root lattice uses the signed ordinary coordinates and the true pure lattice. -/
namespace Erdos269Proof

open scoped Classical




noncomputable def sourceRootSignedOrdinary {r : ℕ} (i : Fin r) :
    ((MainComplement (Fin r) i → ℤ) × ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun x := mainSignedOrdinaryLift i x.1 x.2
  map_add' x y := by
    funext k
    by_cases hk : k = i
    · subst k
      simpa only [Prod.fst_add, Prod.snd_add, Pi.add_apply, main_signed_ordinary_lift_own] using
        neg_add x.2 y.2
    · let k' : MainComplement (Fin r) i := ⟨k, hk⟩
      change mainSignedOrdinaryLift i (x.1 + y.1) (x.2 + y.2) k' =
        mainSignedOrdinaryLift i x.1 x.2 k' + mainSignedOrdinaryLift i y.1 y.2 k'
      simp only [main_signed_ordinary_lift_source, Pi.add_apply]
  map_smul' n x := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, main_signed_ordinary_lift_own, RingHom.id_apply]
      exact smul_neg n x.2 |>.symm
    · let k' : MainComplement (Fin r) i := ⟨k, hk⟩
      change mainSignedOrdinaryLift i (n • x.1) (n • x.2) k' =
        n • mainSignedOrdinaryLift i x.1 x.2 k'
      simp only [main_signed_ordinary_lift_source, Pi.smul_apply]

noncomputable def sourceRootSignedLift {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    (((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) →ₗ[ℤ]
      WithLp 2 (EuclideanSpace ℝ (Fin r) × W) :=
  ((WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin r) × W)).symm.toLinearMap.restrictScalars ℤ).comp
    (((integerEuclideanCast r).comp ((sourceRootSignedOrdinary i).comp (LinearMap.fst ℤ _ _))).prod
      ((witnessIntegerLattice W).subtype.comp (LinearMap.snd ℤ _ _)))

theorem sourceRootSignedLift_apply {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (z : MainComplement (Fin r) i → ℤ) (n : ℤ) (x : witnessIntegerLattice W) :
    sourceRootSignedLift i W ((z, n), x) =
      WithLp.toLp 2 (integerEuclideanCast r (mainSignedOrdinaryLift i z n), (x : W)) := rfl

theorem sourceRootSignedLift_injective {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) : Function.Injective (sourceRootSignedLift i W) := by
  rintro ⟨⟨z, n⟩, x⟩ ⟨⟨z', n'⟩, x'⟩ h
  apply Prod.ext
  · apply main_signed_ordinary_lift_injective i
    exact integerEuclideanCast_injective r (congrArg WithLp.fst h)
  · exact Subtype.ext (congrArg WithLp.snd h)

noncomputable def sourceRootProtect {r : ℕ} (i : Fin r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (z : Fin r → ℤ) : ((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W :=
  (((fun j => z j), -z i), 0)

theorem sourceRoot_protect_signed {r : ℕ} (i : Fin r) (z : Fin r → ℤ) :
    mainSignedOrdinaryLift i (fun j => z j) (-z i) = z := by
  funext j
  by_cases h : j = i
  · subst j
    rw [main_signed_ordinary_lift_own, neg_neg]
  · exact main_signed_ordinary_lift_source i _ _ ⟨j, h⟩

theorem sourceRootProtect_injective {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) : Function.Injective (sourceRootProtect i W) := by
  intro a b h
  have h' := congrArg (fun x => mainSignedOrdinaryLift i x.1.1 x.1.2) h
  simpa only [sourceRootProtect, sourceRoot_protect_signed] using h'

theorem sourceRootSignedLift_protect {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (z : Fin r → ℤ) :
    sourceRootSignedLift i W (sourceRootProtect i W z) =
      WithLp.toLp 2 (integerEuclideanCast r z, 0) := by
  rw [sourceRootProtect, sourceRootSignedLift_apply, sourceRoot_protect_signed]
  rfl

noncomputable def sourceRootIntegralEmbedding {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    WithLp 2 (EuclideanSpace ℝ (Fin r) × W) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
  ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin r ⊕ Fin r => ℝ)).symm.toLinearIsometry).comp
    ((LinearIsometryEquiv.refl ℝ _).toLinearIsometry.withLpProdMap 2 W.subtypeₗᵢ)

theorem sourceRoot_signed_lift_integral {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (z : MainComplement (Fin r) i → ℤ) (n : ℤ) (x : witnessIntegerLattice W) :
    sourceRootIntegralEmbedding W (sourceRootSignedLift i W ((z, n), x)) ∈
      integerEuclideanLattice (Fin r ⊕ Fin r) := by
  obtain ⟨p, hp⟩ := (mem_integerEuclideanLattice _).mp x.property
  refine (mem_integerEuclideanLattice _).mpr ⟨Sum.elim (mainSignedOrdinaryLift i z n) p, ?_⟩
  ext k
  cases k with
  | inl k => rfl
  | inr k => exact congrArg (fun a : EuclideanSpace ℝ (Fin r) => a k) hp

noncomputable def sourceRootIntegralLattice {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) : Submodule ℤ V :=
  (integerEuclideanLattice (Fin r ⊕ Fin r)).comap
    (((sourceRootIntegralEmbedding W).comp V.subtypeₗᵢ).toLinearMap.restrictScalars ℤ)

theorem sourceRootIntegralLattice_discrete {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) :
    DiscreteTopology (sourceRootIntegralLattice W V) := by
  let e := (sourceRootIntegralEmbedding W).comp V.subtypeₗᵢ
  let : DiscreteTopology (integerEuclideanLattice (Fin r ⊕ Fin r) :
      Set (EuclideanSpace ℝ (Fin r ⊕ Fin r))) := integerEuclideanLattice_discrete _
  exact DiscreteTopology.preimage_of_continuous_injective
    (integerEuclideanLattice (Fin r ⊕ Fin r) : Set (EuclideanSpace ℝ (Fin r ⊕ Fin r)))
    (f := e) e.continuous e.injective

theorem sourceRootIntegralLattice_integral {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) (x : sourceRootIntegralLattice W V) :
    ∃ z : Fin r ⊕ Fin r → ℤ, ((sourceRootIntegralEmbedding W).comp V.subtypeₗᵢ) (x : V) =
      WithLp.toLp 2 (fun i => (z i : ℝ)) :=
  (mem_integerEuclideanLattice _).mp x.property

theorem sourceRootIntegralLattice_ordinary {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) (x : V)
    (hx : x ∈ sourceRootIntegralLattice W V) :
    horizontalProjection V x ∈ integerEuclideanLattice (Fin r) := by
  obtain ⟨z, hz⟩ := sourceRootIntegralLattice_integral W V ⟨x, hx⟩
  refine (mem_integerEuclideanLattice _).mpr ⟨fun i => z (Sum.inl i), ?_⟩
  ext i
  exact congrArg (fun a : EuclideanSpace ℝ (Fin r ⊕ Fin r) => a (Sum.inl i)) hz

theorem sourceRootIntegralLattice_pure {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) (x : V)
    (hx : x ∈ sourceRootIntegralLattice W V) :
    ∃ z : Fin r → ℤ, ∀ i, ((verticalProjection V x : W) : EuclideanSpace ℝ (Fin r)) i = z i := by
  obtain ⟨z, hz⟩ := sourceRootIntegralLattice_integral W V ⟨x, hx⟩
  exact ⟨fun i => z (Sum.inr i), fun i => congrArg (fun a : EuclideanSpace ℝ (Fin r ⊕ Fin r) => a (Sum.inr i)) hz⟩

theorem sourceRoot_integral_lift_span {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (B : Set (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) :
    let j := sourceRootSignedLift i W
    let V := sourceRootSpan j B
    let L := sourceRootIntegralLattice W V
    Submodule.span ℝ (V.subtype ⁻¹' B ∩ (L : Set V)) = ⊤ := by
  dsimp only
  let j := sourceRootSignedLift i W
  let V := sourceRootSpan j B
  let L := sourceRootIntegralLattice W V
  apply (Submodule.map_injective_of_injective V.injective_subtype).eq_iff.mp
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨z, n⟩, x⟩, hx, rfl⟩
    let v : V := ⟨j ((z, n), x), sourceRootSpan_mem j hx⟩
    have hL : v ∈ L := sourceRoot_signed_lift_integral i W z n x
    exact Submodule.subset_span ⟨v, ⟨hx, hL⟩, rfl⟩

end Erdos269Proof

end

/- Inlined local module SourceRootChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Integral charts of the augmented affine extension of a root witness span. -/

namespace Erdos269Proof

variable {Z X E : Type*} [AddCommGroup Z] [AddCommGroup X]
  [AddCommGroup E] [Module ℝ E]

noncomputable def sourceRootAffineLattice (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E)
    (reference : E) : Submodule ℤ (Z × ℤ) :=
  (V.restrictScalars ℤ).comap
    (((j.comp (LinearMap.fst ℤ Z ℤ)) -
      ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight reference).comp (LinearMap.snd ℤ Z ℤ)))

theorem sourceRootAffineLattice_mem (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E)
    (reference : E) (z : Z) (m : ℤ) :
    (z, m) ∈ sourceRootAffineLattice V j reference ↔ j z - m • reference ∈ V := by
  rfl

theorem sourceRootAffineLattice_of_cross (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E)
    {a reference : Z} {m m' : ℤ} (hm' : m' ≠ 0)
    (hcross : j (m' • a - m • reference) ∈ V) :
    (a, m) ∈ sourceRootAffineLattice V j ((m' : ℝ)⁻¹ • j reference) := by
  rw [sourceRootAffineLattice_mem, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← div_eq_mul_inv]
  exact sourceRootSpan_reference V j hm' hcross

noncomputable def sourceRootAugmentProjection (L : Submodule ℤ (Z × ℤ))
    (pureOwn : Z →ₗ[ℤ] (X × ℤ)) : L →ₗ[ℤ] ((X × ℤ) × ℤ) :=
  ((pureOwn.comp (LinearMap.fst ℤ Z ℤ)).prod (LinearMap.snd ℤ Z ℤ)).comp L.subtype

theorem sourceRootAugmentProjection_apply (L : Submodule ℤ (Z × ℤ))
    (pureOwn : Z →ₗ[ℤ] (X × ℤ)) (a : L) :
    sourceRootAugmentProjection L pureOwn a = (pureOwn (a : Z × ℤ).1, (a : Z × ℤ).2) :=
  rfl

theorem sourceRootMask_periodic (L : Submodule ℤ (Z × ℤ))
    (pureOwn : Z →ₗ[ℤ] (X × ℤ)) {q e : ℤ}
    (hq : ((0, q), (0 : ℤ)) ∈ (sourceRootAugmentProjection L pureOwn).range)
    (he : q ∣ e) (x : X) (h m : ℤ) :
    ((x, h + m * e), m) ∈ (sourceRootAugmentProjection L pureOwn).range ↔
      ((x, h), m) ∈ (sourceRootAugmentProjection L pureOwn).range := by
  obtain ⟨u, rfl⟩ := he
  let H := (sourceRootAugmentProjection L pureOwn).range
  have hm : ((0, m * (q * u)), (0 : ℤ)) ∈ H := by
    have hp := H.smul_mem (m * u) hq
    change ((m * u) • ((0, q), (0 : ℤ))) ∈ H at hp
    simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_id, mul_comm, mul_left_comm,
      mul_assoc] using hp
  have heq : ((x, h + m * (q * u)), m) =
      ((x, h), m) + ((0, m * (q * u)), (0 : ℤ)) := by
    simp only [Prod.mk_add_mk, add_zero]
  rw [heq]
  exact ⟨fun hsum => (H.add_mem_iff_left hm).mp hsum, fun hbase => H.add_mem hbase hm⟩

theorem sourceRootMask_period_from_vertical (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E)
    (reference : E) (pureOwn : Z →ₗ[ℤ] (X × ℤ)) {q : ℤ}
    (hq : (0, q) ∈ ((V.restrictScalars ℤ).comap j).map pureOwn) :
    ((0, q), (0 : ℤ)) ∈
      (sourceRootAugmentProjection (sourceRootAffineLattice V j reference) pureOwn).range := by
  obtain ⟨z, hz, hq⟩ := hq
  have hz' : (z, (0 : ℤ)) ∈ sourceRootAffineLattice V j reference := by
    rw [sourceRootAffineLattice_mem, zero_smul, sub_zero]
    exact hz
  exact ⟨⟨(z, 0), hz'⟩, by simp only [sourceRootAugmentProjection_apply, hq]⟩

/-- The same raw gates, evaluated on the exact integer section and kernel coordinates. -/
theorem sourceRoot_chart_gate_count {L : Submodule ℤ (Z × ℤ)}
    [DecidableEq L] [DecidableEq X]
    (pureOwn : Z →ₗ[ℤ] (X × ℤ))
    (sectionMap :
      (sourceRootAugmentProjection L pureOwn).range →ₗ[ℤ] L)
    (hsection : (sourceRootAugmentProjection L pureOwn).rangeRestrict.comp sectionMap =
      LinearMap.id)
    {κ ρ : Type*} [Fintype κ]
    (basis : Module.Basis κ ℤ (sourceRootAugmentProjection L pureOwn).rangeRestrict.ker)
    (points : Finset L) (labels : List ρ) (boundary : ρ → GateBoundary)
    (raw : ρ → (Z × ℤ) →ₗ[ℤ] ℝ) (parameter : (sourceRootAugmentProjection L pureOwn).range) :
    (∑ a ∈ points with (sourceRootAugmentProjection L pureOwn).rangeRestrict a = parameter,
      (labels.map fun l => upperGate (boundary l) 0 (raw l (a : Z × ℤ))).prod) =
    ∑ c ∈ (points.subtype (fun a => (sourceRootAugmentProjection L pureOwn).rangeRestrict a =
          parameter)).map
        (integerFiberCoordinates (sourceRootAugmentProjection L pureOwn).rangeRestrict
          sectionMap hsection parameter basis).toEmbedding,
      (labels.map fun l => upperGate (boundary l) 0
        (raw l (sectionMap parameter : Z × ℤ) +
          ∑ i, (c i : ℝ) * raw l ((basis i : L) : Z × ℤ))).prod := by
  classical
  let q := (sourceRootAugmentProjection L pureOwn).rangeRestrict
  have hsum := finite_integer_fiber_sum q sectionMap hsection parameter basis points
    (fun a => (labels.map fun l => upperGate (boundary l) 0 (raw l (a : Z × ℤ))).prod)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro c _
  have hrow (l : ρ) : raw l (sectionMap parameter : Z × ℤ) +
      ∑ i, (c i : ℝ) * raw l ((basis i : L) : Z × ℤ) =
      raw l ((sectionMap parameter + ∑ i, c i • (basis i : L) : L) : Z × ℤ) := by
    let row := (raw l).comp L.subtype
    change row (sectionMap parameter) + ∑ i, (c i : ℝ) * row (basis i : L) =
      row (sectionMap parameter + ∑ i, c i • (basis i : L))
    simp only [map_add, map_sum, map_zsmul, zsmul_eq_mul]
  simp only [hrow]

end Erdos269Proof

end

/- Inlined local module SourceRootStage. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A retained root supplies the actual raw chart used by source recursion. -/

namespace Erdos269Proof

variable {Z X : Type*} [AddCommGroup Z] [AddCommGroup X]

noncomputable def sourceRootSectionRow {L : Submodule ℤ (Z × ℤ)}
    {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L) (raw : (Z × ℤ) →ₗ[ℤ] ℝ)
    (D : ℤ) (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range) :
    ((X × ℤ) × ℤ) →ₗ[ℤ] ℝ :=
  (D : ℝ)⁻¹ • (raw.comp (L.subtype.comp
    (sectionMap.comp ((D • LinearMap.id).codRestrict p.range hD))))

theorem sourceRootSectionRow_exact {L : Submodule ℤ (Z × ℤ)}
    {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L) (raw : (Z × ℤ) →ₗ[ℤ] ℝ)
    {D : ℤ} (hD0 : D ≠ 0) (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    (parameter : p.range) :
    sourceRootSectionRow sectionMap raw D hD (parameter : (X × ℤ) × ℤ) =
      raw (sectionMap parameter : Z × ℤ) := by
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
  change (D : ℝ)⁻¹ * raw (sectionMap ⟨D • (parameter : (X × ℤ) × ℤ), hD parameter⟩ :
    Z × ℤ) = _
  rw [show (⟨D • (parameter : (X × ℤ) × ℤ), hD parameter⟩ : p.range) = D • parameter by rfl,
    map_zsmul, Submodule.coe_smul, map_zsmul, zsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hDreal, one_mul]

noncomputable def sourceRootStageGate {L : Submodule ℤ (Z × ℤ)} {k : ℕ}
    {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L)
    (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : (Z × ℤ) →ₗ[ℤ] ℝ) (D : ℤ) (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    (boundary : GateBoundary) : SourceStageGate X k :=
  let fit := sourceRootSectionRow sectionMap raw D hD
  ⟨∑ i, raw ((basis i : L) : Z × ℤ) • LinearMap.proj i,
    fun x => -fit ((x, 0), 0),
    -fit ((0, 1), 0),
    -fit ((0, 0), 1),
    boundary⟩

theorem sourceRootStageGate_holds {L : Submodule ℤ (Z × ℤ)} {k : ℕ}
    {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L)
    (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : (Z × ℤ) →ₗ[ℤ] ℝ) {D : ℤ} (hD0 : D ≠ 0)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    (boundary : GateBoundary) (x : X) (h m : ℤ) (c : Fin k → ℤ)
    (hm : ((x, h), m) ∈ p.range) :
    (sourceRootStageGate sectionMap basis raw D hD boundary).holds x c h m ↔
      upperCondition boundary 0
        (raw (sectionMap ⟨((x, h), m), hm⟩ : Z × ℤ) +
          ∑ i, (c i : ℝ) * raw ((basis i : L) : Z × ℤ)) := by
  let fit := sourceRootSectionRow sectionMap raw D hD
  have heq : ((x, h), m) =
      ((x, 0), 0) + h • ((0, 1), (0 : ℤ)) + m • ((0, 0), (1 : ℤ)) := by
    simp [Prod.smul_mk]
  have hfit := congrArg fit heq
  rw [map_add, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at hfit
  have hsection := sourceRootSectionRow_exact sectionMap raw hD0 hD ⟨((x, h), m), hm⟩
  change fit ((x, h), m) = _ at hsection
  unfold SourceStageGate.holds sourceRootStageGate sourceRowValue
  apply Eq.to_iff
  apply congrArg (upperCondition boundary 0)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  change _ - -fit ((x, 0), 0) - -fit ((0, 1), 0) * (h : ℝ) -
    -fit ((0, 0), 1) * (m : ℝ) = _
  rw [← hsection, hfit]
  simp only [mul_comm (raw _)]
  ring

noncomputable def sourceRootStageChart {L : Submodule ℤ (Z × ℤ)} {ρ : Type*}
    {rank : ℕ} (p : L →ₗ[ℤ] ((X × ℤ) × ℤ))
    (sectionMap : p.range →ₗ[ℤ] L)
    (hsection : p.rangeRestrict.comp sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin rank) ℤ p.rangeRestrict.ker)
    (raw : ρ → (Z × ℤ) →ₗ[ℤ] ℝ) (boundary : ρ → GateBoundary)
    (labels : List ρ) (clip : Finset L) (D : ℤ)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range) : SourceStageRawChart X rank := by
  classical
  exact {
    gates := labels.map fun l => sourceRootStageGate sectionMap basis (raw l) D hD (boundary l)
    masks := [fun x h m => ((x, h), m) ∈ p.range]
    points := fun x h m =>
      if hm : ((x, h), m) ∈ p.range then
        (clip.subtype (fun a => p.rangeRestrict a = ⟨((x, h), m), hm⟩)).map
          (integerFiberCoordinates p.rangeRestrict sectionMap hsection
            ⟨((x, h), m), hm⟩ basis).toEmbedding
      else ∅ }

theorem sourceRootStageChart_count {L : Submodule ℤ (Z × ℤ)} {ρ : Type*}
    [DecidableEq X] {rank : ℕ} (p : L →ₗ[ℤ] ((X × ℤ) × ℤ))
    (sectionMap : p.range →ₗ[ℤ] L)
    (hsection : p.rangeRestrict.comp sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin rank) ℤ p.rangeRestrict.ker)
    (raw : ρ → (Z × ℤ) →ₗ[ℤ] ℝ) (boundary : ρ → GateBoundary)
    (labels : List ρ) (clip : Finset L) {D : ℤ} (hD0 : D ≠ 0)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range) (x : X) (h m : ℤ) :
    (sourceRootStageChart p sectionMap hsection basis raw boundary labels clip D hD).count x h m =
      ∑ a ∈ clip with p a = ((x, h), m),
        (labels.map (fun l => upperGate (boundary l) 0 (raw l (a : Z × ℤ)))).prod := by
  classical
  by_cases hm : ((x, h), m) ∈ p.range
  · let v : p.range := ⟨((x, h), m), hm⟩
    have hfilter : (clip.filter (fun a => p.rangeRestrict a = v)) =
        clip.filter (fun a => p a = ((x, h), m)) := by
      ext a
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => Subtype.ext_iff)
    rw [← hfilter, finite_integer_fiber_sum p.rangeRestrict sectionMap hsection v basis clip]
    simp only [SourceStageRawChart.count, sourceRootStageChart, sourceStageMaskValue,
      List.mem_singleton, forall_eq, hm, predicateBit, ite_true, one_mul, dite_true]
    apply Finset.sum_congr
    · ext c
      simp only [Finset.mem_map, Finset.mem_subtype, v]
    intro c _
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro l _
    change (if (sourceRootStageGate sectionMap basis (raw l) D hD (boundary l)).holds x c h m
      then 1 else 0) = upperGate (boundary l) 0
        (raw l ((sectionMap v + ∑ i, c i • (basis i : L) : L) : Z × ℤ))
    rw [sourceRootStageGate_holds sectionMap basis (raw l) hD0 hD (boundary l) x h m c hm]
    have hrow : raw l ((sectionMap v + ∑ i, c i • (basis i : L) : L) : Z × ℤ) =
        raw l (sectionMap v : Z × ℤ) + ∑ i, (c i : ℝ) * raw l ((basis i : L) : Z × ℤ) := by
      let row := (raw l).comp L.subtype
      change row (sectionMap v + ∑ i, c i • (basis i : L)) =
        row (sectionMap v) + ∑ i, (c i : ℝ) * row (basis i : L)
      simp only [map_add, map_sum, map_zsmul, zsmul_eq_mul]
    rw [hrow]
    rfl
  · have hempty : (clip.filter (fun a => p a = ((x, h), m))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hm ⟨a, (Finset.mem_filter.mp ha).2⟩
    rw [hempty, Finset.sum_empty]
    simp only [SourceStageRawChart.count, sourceRootStageChart, sourceStageMaskValue,
      List.mem_singleton, forall_eq, hm, predicateBit, ite_false, zero_mul]

end Erdos269Proof

end

/- Inlined local module SourceRootOriginal. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Original crossing rows, including every free and capped axis. -/

namespace Erdos269Proof

inductive SourceRootCrossingRow (ι : Type*)
  | axisLower (i : ι)
  | axisUpper (i : ι)
  | logLower
  | logUpper

def sourceRootCrossingBoundary {ι : Type*} (box : ι → MainFilterAxis) :
    SourceRootCrossingRow ι → GateBoundary
  | .axisLower _ => .weak
  | .axisUpper i => if (box i).upper.isSome then .strict else .weak
  | .logLower => .weak
  | .logUpper => .strict

noncomputable def sourceRootCrossingRaw {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e : ℤ) (X : Type*) [AddCommGroup X] :
    SourceRootCrossingRow ι → ((((ι → ℤ) × ℤ) × X) × ℤ) →ₗ[ℤ] ℝ := by
  let Z := (ι → ℤ) × ℤ
  let castScale (c : ℝ) : ((((ι → ℤ) × ℤ) × X) × ℤ) →ₗ[ℤ] ℝ :=
    ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight c).comp (LinearMap.snd ℤ (Z × X) ℤ)
  let ordinary : ((Z × X) × ℤ) →ₗ[ℤ] Z :=
    (LinearMap.fst ℤ Z X).comp (LinearMap.fst ℤ (Z × X) ℤ)
  let z := (LinearMap.fst ℤ (ι → ℤ) ℤ).comp ordinary
  let n := (LinearMap.snd ℤ (ι → ℤ) ℤ).comp ordinary
  let coord (i : ι) := ((LinearMap.proj i : (ι → ℤ) →ₗ[ℤ] ℤ).smulRight (1 : ℝ)).comp z
  let res := (mainLogRow period).toIntLinearMap.comp z - n.smulRight ownPeriod
  intro row
  exact match row with
  | .axisLower i => castScale (box i).lower - coord i
  | .axisUpper i => match (box i).upper with
    | some r => coord i - castScale r
    | none => 0
  | .logLower => castScale (min (θ + mainLogRow period d) (θ + ownPeriod * e)) - res
  | .logUpper => res - castScale (max (θ + mainLogRow period d) (θ + ownPeriod * e))

theorem sourceRootCrossing_raw_iff {ι X : Type*} [Fintype ι] [AddCommGroup X]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e m n : ℤ) (z : ι → ℤ) (x : X) :
    z ∈ mainCrossingSet period box ownPeriod θ d e m n ↔
      ∀ row, upperCondition (sourceRootCrossingBoundary box row) 0
        (sourceRootCrossingRaw period box ownPeriod θ d e X row (((z, n), x), m)) := by
  have lower (i : ι) :
      upperCondition (sourceRootCrossingBoundary box (.axisLower i)) 0
        (sourceRootCrossingRaw period box ownPeriod θ d e X (.axisLower i)
          (((z, n), x), m)) ↔ m * (box i).lower ≤ z i := by
    simp only [sourceRootCrossingBoundary, upperCondition, sourceRootCrossingRaw,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_coe,
      id_eq, LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.proj_apply, zsmul_eq_mul,
      mul_one, sub_nonpos]
    exact_mod_cast (Iff.rfl : (m * (box i).lower ≤ z i) ↔ _)
  have upper (i : ι) :
      upperCondition (sourceRootCrossingBoundary box (.axisUpper i)) 0
        (sourceRootCrossingRaw period box ownPeriod θ d e X (.axisUpper i)
          (((z, n), x), m)) ↔ ∀ b ∈ (box i).upper, z i < m * b := by
    cases he : (box i).upper with
    | none => simp [sourceRootCrossingBoundary, upperCondition, sourceRootCrossingRaw, he]
    | some b =>
      simp only [sourceRootCrossingBoundary, upperCondition, sourceRootCrossingRaw, he,
        Option.isSome_some, ite_true, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, LinearMap.snd_apply,
        LinearMap.fst_apply, LinearMap.proj_apply, zsmul_eq_mul, mul_one, sub_neg,
        Option.mem_some_iff, forall_eq']
      exact_mod_cast (Iff.rfl : (z i < m * b) ↔ _)
  have lowerLog :
      upperCondition (sourceRootCrossingBoundary box (.logLower : SourceRootCrossingRow ι)) 0
        (sourceRootCrossingRaw period box ownPeriod θ d e X .logLower (((z, n), x), m)) ↔
        (m : ℝ) * min (θ + mainLogRow period d) (θ + ownPeriod * e) ≤
          mainLogRow period z - ownPeriod * n := by
    simp [sourceRootCrossingBoundary, upperCondition, sourceRootCrossingRaw, zsmul_eq_mul,
      mul_comm ownPeriod]
  have upperLog :
      upperCondition (sourceRootCrossingBoundary box (.logUpper : SourceRootCrossingRow ι)) 0
        (sourceRootCrossingRaw period box ownPeriod θ d e X .logUpper (((z, n), x), m)) ↔
        mainLogRow period z - ownPeriod * n <
          (m : ℝ) * max (θ + mainLogRow period d) (θ + ownPeriod * e) := by
    simp [sourceRootCrossingBoundary, upperCondition, sourceRootCrossingRaw, zsmul_eq_mul,
      sub_neg, mul_comm ownPeriod]
  constructor
  · intro hz row
    cases row with
    | axisLower i => exact (lower i).mpr (hz.1 i).1
    | axisUpper i => exact (upper i).mpr (hz.1 i).2
    | logLower => exact lowerLog.mpr hz.2.1
    | logUpper => exact upperLog.mpr hz.2.2
  · intro h
    exact ⟨fun i => ⟨(lower i).mp (h (.axisLower i)), (upper i).mp (h (.axisUpper i))⟩,
      lowerLog.mp (h .logLower), upperLog.mp (h .logUpper)⟩

/-- The exact original set at each actual label haves the affine restriction
constructed from cross-scaled differences, with all its raw gates retained. -/
theorem sourceRoot_original_affine_chart {ι X E : Type*} [Fintype ι] [AddCommGroup X]
    [AddCommGroup E] [Module ℝ E]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e m n : ℤ) (x : X) (V : Submodule ℝ E)
    (j : (((ι → ℤ) × ℤ) × X) →ₗ[ℤ] E)
    (witness : ((ι → ℤ) × ℤ) × X) {m' : ℤ} (hm' : m' ≠ 0)
    (hcross : ∀ z ∈ mainCrossingSet period box ownPeriod θ d e m n,
      j (m' • ((z, n), x) - m • witness) ∈ V) :
    mainCrossingSet period box ownPeriod θ d e m n = {z |
      (((z, n), x), m) ∈ sourceRootAffineLattice V j ((m' : ℝ)⁻¹ • j witness) ∧
      ∀ row, upperCondition (sourceRootCrossingBoundary box row) 0
        (sourceRootCrossingRaw period box ownPeriod θ d e X row (((z, n), x), m))} := by
  ext z
  exact ⟨fun hz => ⟨sourceRootAffineLattice_of_cross V j hm' (hcross z hz),
      (sourceRootCrossing_raw_iff period box ownPeriod θ d e m n z x).mp hz⟩,
    fun hz => (sourceRootCrossing_raw_iff period box ownPeriod θ d e m n z x).mpr hz.2⟩

end Erdos269Proof

end

/- Inlined local module SourceRootCount. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The staged integer count equals the original complementary crossing count. -/

namespace Erdos269Proof

noncomputable def sourceRootOwnProjection {ι X : Type*} [AddCommGroup X]
    (own : X →ₗ[ℤ] ℤ) : (((ι → ℤ) × ℤ) × X) →ₗ[ℤ] (X × ℤ) :=
  let pure := LinearMap.snd ℤ ((ι → ℤ) × ℤ) X
  let ownIndex := (LinearMap.snd ℤ (ι → ℤ) ℤ).comp (LinearMap.fst ℤ ((ι → ℤ) × ℤ) X)
  pure.prod (ownIndex - own.comp pure)

theorem sourceRootOwnProjection_apply {ι X : Type*} [AddCommGroup X]
    (own : X →ₗ[ℤ] ℤ) (z : ι → ℤ) (n : ℤ) (x : X) :
    sourceRootOwnProjection own ((z, n), x) = (x, n - own x) :=
  rfl

theorem sourceRoot_staged_crossing_count {ι X : Type*} [Fintype ι]
    [AddCommGroup X] [DecidableEq X] {L : Submodule ℤ ((((ι → ℤ) × ℤ) × X) × ℤ)}
    {rank : ℕ} (own : X →ₗ[ℤ] ℤ)
    (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (hsection : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).rangeRestrict.comp
      sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin rank) ℤ
      (sourceRootAugmentProjection L (sourceRootOwnProjection own)).rangeRestrict.ker)
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e : ℤ) (labels : List (SourceRootCrossingRow ι))
    (hlabels : ∀ l, l ∈ labels) (clip : Finset L)
    {D : ℤ} (hD0 : D ≠ 0)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈
      (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
    (x : X) (h m : ℤ)
    (hclip : ∀ z ∈ mainCrossingSet period box ownPeriod θ d e m (own x + h),
      ∃ a ∈ clip, (a : ((((ι → ℤ) × ℤ) × X) × ℤ)) = (((z, own x + h), x), m)) :
    (sourceRootStageChart (sourceRootAugmentProjection L (sourceRootOwnProjection own))
        sectionMap hsection basis (sourceRootCrossingRaw period box ownPeriod θ d e X)
        (sourceRootCrossingBoundary box) labels clip D hD).count x h m =
      ((mainCrossingSet period box ownPeriod θ d e m (own x + h)).ncard : ℤ) := by
  classical
  let p := sourceRootAugmentProjection L (sourceRootOwnProjection own)
  let raw := sourceRootCrossingRaw period box ownPeriod θ d e X
  let boundary := sourceRootCrossingBoundary box
  let choosePure := clip.filter (fun a => p a = ((x, h), m))
  let accepts (l : SourceRootCrossingRow ι) (a : L) :=
    upperCondition (boundary l) 0 (raw l (a : ((((ι → ℤ) × ℤ) × X) × ℤ)))
  let supported := choosePure.filter (fun a => ∀ l, accepts l a)
  have hRawCount : (∑ a ∈ choosePure, (labels.map
      (fun l => upperGate (boundary l) 0 (raw l (a : ((((ι → ℤ) × ℤ) × X) × ℤ))))).prod) =
      (supported.card : ℤ) := by
    have h := finite_source_count_eq_card choosePure (labels.map accepts)
    have hfilter : choosePure.filter (fun a => ∀ row ∈ labels.map accepts, row a) =
        supported := by
      ext a
      simp only [supported, Finset.mem_filter, List.mem_map]
      constructor
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun l => hall (accepts l) ⟨l, hlabels l, rfl⟩⟩
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun _ ⟨l, _, hEq⟩ => hEq ▸ hall l⟩
    rw [hfilter] at h
    simpa only [List.map_map, Function.comp_def, accepts, upperGate] using h
  let coords (a : L) : ι → ℤ := ((a : ((((ι → ℤ) × ℤ) × X) × ℤ)).1.1.1)
  have hTuple {a : L} (ha : p a = ((x, h), m)) :
      (a : ((((ι → ℤ) × ℤ) × X) × ℤ)) = (((coords a, own x + h), x), m) := by
    rcases a with ⟨⟨⟨⟨z, n⟩, y⟩, m'⟩, _⟩
    change ((y, n - own y), m') = ((x, h), m) at ha
    have hy : y = x := congrArg (fun v : (X × ℤ) × ℤ => v.1.1) ha
    have hn : n = own x + h := by
      have heq := congrArg (fun v : (X × ℤ) × ℤ => v.1.2) ha
      change n - own y = h at heq
      rw [hy] at heq
      omega
    have hm' : m' = m := congrArg Prod.snd ha
    change (((z, n), y), m') = (((z, own x + h), x), m)
    rw [hy, hn, hm']
  have hSet : (supported.image coords : Set (ι → ℤ)) =
      mainCrossingSet period box ownPeriod θ d e m (own x + h) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hP, hAccept⟩ := Finset.mem_filter.mp ha
      have haCoord := hTuple (Finset.mem_filter.mp hP).2
      apply (sourceRootCrossing_raw_iff period box ownPeriod θ d e m
        (own x + h) (coords a) x).mpr
      intro l
      have h := hAccept l
      unfold accepts at h
      rwa [haCoord] at h
    · intro hz
      obtain ⟨a, ha, hEq⟩ := hclip z hz
      have haPure : p a = ((x, h), m) := by
        simp only [p, sourceRootAugmentProjection_apply, hEq,
          sourceRootOwnProjection_apply, add_sub_cancel_left]
      have haRaw : ∀ l, accepts l a := by
        intro l
        unfold accepts
        rw [hEq]
        exact (sourceRootCrossing_raw_iff period box ownPeriod θ d e m
          (own x + h) z x).mp hz l
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨ha, haPure⟩, haRaw⟩, congrArg (fun z => z.1.1.1) hEq⟩
  have hInj : Set.InjOn coords (supported : Set L) := by
    intro a ha b hb hEq
    apply Subtype.ext
    rw [hTuple (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2,
      hTuple (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2, hEq]
  rw [sourceRootStageChart_count _ sectionMap hsection basis _ _ labels clip hD0 hD,
    ← hSet, Set.ncard_coe_finset, Finset.card_image_of_injOn hInj]
  exact hRawCount

end Erdos269Proof

end

/- Inlined local module SourceRootOwnReal. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Real pure and own projections agree with the integral crossing tuples. -/
namespace Erdos269Proof

namespace SourceRootOwnReal

variable {r : ℕ} (i : Fin r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))

noncomputable def integerOwn : witnessIntegerLattice W →ₗ[ℤ] ℤ where
  toFun x := Classical.choose ((mem_integerEuclideanLattice _).mp x.property) i
  map_add' x y := by
    apply (Int.cast_injective : Function.Injective (fun n : ℤ => (n : ℝ)))
    rw [Int.cast_add]
    have h (z : witnessIntegerLattice W) :
        (↑(Classical.choose ((mem_integerEuclideanLattice _).mp z.property) i) : ℝ) =
          ((z : W) : EuclideanSpace ℝ (Fin r)) i :=
      (congrArg (fun a : EuclideanSpace ℝ (Fin r) => a i)
        (Classical.choose_spec ((mem_integerEuclideanLattice _).mp z.property))).symm
    simp only [h]
    rfl
  map_smul' m x := by
    apply (Int.cast_injective : Function.Injective (fun n : ℤ => (n : ℝ)))
    simp only [RingHom.id_apply, zsmul_eq_mul, Int.cast_mul]
    have h (z : witnessIntegerLattice W) :
        (↑(Classical.choose ((mem_integerEuclideanLattice _).mp z.property) i) : ℝ) =
          ((z : W) : EuclideanSpace ℝ (Fin r)) i :=
      (congrArg (fun a : EuclideanSpace ℝ (Fin r) => a i)
        (Classical.choose_spec ((mem_integerEuclideanLattice _).mp z.property))).symm
    simp only [h]
    change (m • ((x : W) : EuclideanSpace ℝ (Fin r))) i =
      (m : ℝ) * ((x : W) : EuclideanSpace ℝ (Fin r)) i
    rw [← Int.cast_smul_eq_zsmul ℝ]
    rfl

theorem integerOwn_cast (x : witnessIntegerLattice W) :
    (integerOwn i W x : ℝ) = ((x : W) : EuclideanSpace ℝ (Fin r)) i :=
  (congrArg (fun a : EuclideanSpace ℝ (Fin r) => a i)
    (Classical.choose_spec ((mem_integerEuclideanLattice _).mp x.property))).symm

noncomputable def ordinaryTime (period : ℝ) : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ :=
  -period • (EuclideanSpace.proj i).toLinearMap

noncomputable def projection (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) :
    V →ₗ[ℝ] (W × ℝ) :=
  let pure := verticalProjection V
  let pureIndex := (EuclideanSpace.proj i).toLinearMap.comp W.subtype
  pure.prod ((ordinaryTime i 1).comp (horizontalProjection V) - pureIndex.comp pure)

theorem projection_compatible (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))
    (z : MainComplement (Fin r) i → ℤ) (n : ℤ) (x : witnessIntegerLattice W)
    (h : sourceRootSignedLift i W ((z, n), x) ∈ V) :
    projection i W V ⟨sourceRootSignedLift i W ((z, n), x), h⟩ =
      ((x : W), ((sourceRootOwnProjection (integerOwn i W) ((z, n), x)).2 : ℝ)) := by
  apply Prod.ext
  · rfl
  · rw [sourceRootOwnProjection_apply, Int.cast_sub, integerOwn_cast]
    change -1 * (mainSignedOrdinaryLift i z n i : ℝ) -
      ((x : W) : EuclideanSpace ℝ (Fin r)) i = _
    rw [main_signed_ordinary_lift_own, Int.cast_neg]
    ring

theorem protect_projection (z : Fin r → ℤ) (hz : z i = 0) :
    sourceRootOwnProjection (integerOwn i W) (sourceRootProtect i W z) = 0 := by
  rw [sourceRootProtect, sourceRootOwnProjection_apply, hz, neg_zero, map_zero, sub_zero]
  rfl

end SourceRootOwnReal

end Erdos269Proof

end

/- Inlined local module MainFilterInitialTerms. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The original multirow list with fixed main shifts in the homogeneous intercept. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

abbrev InitialTerm (i : Fin r) := ℤ × MainFundedChart i A Y γ ε bands × ℤ

def initialTerms (i : Fin r) : List (InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) :=
  forcingRosterActualTerms (fun e : Fin r → ℤ => e i) (G.terms i)

def initialTermLogOffset (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) : ℤ :=
  a.2.2 - G.literalReflection i

def initialTermCrossing (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (m n : ℤ) : Set (MainComplement (Fin r) i → ℤ) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let period := mainRowPeriods (fun k => (p k : ℕ))
  let step := G.returns i a.2.1
  mainCrossingSet (fun j : MainComplement (Fin r) i => period j) a.2.1.box (period i)
    (period i * G.initialTermLogOffset i a) step.source (step.clock i) m n

def initialTermSign (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) : ℤ :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let period := mainRowPeriods (fun k => (p k : ℕ))
  let step := G.returns i a.2.1
  if mainLogRow (fun j : MainComplement (Fin r) i => period j) step.source ≤
    period i * step.clock i then 1 else -1

theorem initialTermCrossing_translate (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) (m n : ℤ) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let step := G.returns i a.2.1
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    mainCrossingSet (fun j : MainComplement (Fin r) i => period j) a.2.1.box (period i)
      0 step.source (step.clock i) m (n + m * G.initialTermLogOffset i a) =
        G.initialTermCrossing i a m n := by
  dsimp only
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  rw [main_crossing_translate_origin]
  simp only [initialTermCrossing, zero_add]

theorem initialTermCrossing_signed (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) (m n : ℤ) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let step := G.returns i a.2.1
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    mainRowCrossing (fun j : MainComplement (Fin r) i => period j) (period i)
      (fun e => e i) step a.2.1 m (n + m * G.initialTermLogOffset i a) =
        G.initialTermSign i a * (G.initialTermCrossing i a m n).ncard := by
  dsimp only
  unfold mainRowCrossing initialTermSign
  rw [G.initialTermCrossing_translate i a m n]

def initialTermResidual (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (m n : ℤ) : ℤ :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let s := a.2.1
  let step := G.returns i s
  let period := mainRowPeriods (fun k => (p k : ℕ))
  if mainRowTerminal s.band then
    mainRowTerminalArc (fun j : MainComplement (Fin r) i => period j) (period i)
      (fun e => e i) step s.box (G.literalArcFree i s) m (n + m * G.initialTermLogOffset i a)
  else G.initialTermSign i a * (G.initialTermCrossing i a m n).ncard

def initialRowDrift (i : Fin r) (s : MainFundedChart i A Y γ ε bands) (m : ℤ) : ℤ :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  if mainRowTerminal s.band then mainRowTerminalDrift s.box (G.literalArcFree i s) (G.returns i s) m
  else mainRowEarlyDrift (G.returns i s) s m

theorem initialTermError_exact (hP : ∀ q ∈ P, q.Prime) (hA : 0 ≤ A) (hY : 0 < Y) (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (m n : ℤ) (hm : 0 ≤ m) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let step := G.returns i a.2.1
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j) (period i)
      bands (mainFundedBandCap A Y γ ε bands) (step.clock i) m (n + m * G.initialTermLogOffset i a) →
    (mainRowTerminal a.2.1.band →
      (m : ℝ) * (4 * Y ^ (-b)) / period (G.literalArcFree i a.2.1) < 1) →
    mainPrimeRowError (fun k => (p k : ℕ)) G.returns i a.2.1 m (n + m * G.initialTermLogOffset i a) =
      G.initialRowDrift i a.2.1 m + G.initialTermResidual i a m n := by
  dsimp only
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  intro hcut hsmall
  let s := a.2.1
  let step := G.returns i s
  let period := mainRowPeriods (fun k => (p k : ℕ))
  have hperiod (j : Fin r) : 0 < period j :=
    Real.log_pos (by exact_mod_cast (hP (p j) (p j).property).one_lt)
  have he := main_funded_return_error_on_cutoff period hperiod ref i hA hY bands s step
    (G.returns_valid i s).1 m (n + m * G.initialTermLogOffset i a) hm hcut
  by_cases ht : mainRowTerminal a.2.1.band
  · obtain ⟨hfree,hbot,hw,_,hsupp⟩ := G.literalArcFree_spec i s ht
    have hs := hsmall ht
    rw [← hw] at hs
    have h := he.2 _ hfree hbot hsupp hs
    simpa only [initialTermResidual, initialRowDrift, ite_eq_left ht, mainFundedTerminalError,
      mainPrimeRowError, period, s, step] using h
  · have h := he.1 ht
    simpa only [initialTermResidual, initialRowDrift, ite_eq_right ht, mainPrimeRowError,
      period, s, step, G.initialTermCrossing_signed i a m n] using h

theorem initialTermCrossing_literal {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
    (m : ℤ) (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (x : frame.lattice) :
    let i := p.symm key.1.1
    G.literalCrossingSet frame m key x = G.initialTermCrossing i key.2.2.2 m
      (frame.integralCoordinates x i + (key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ))) := by
  dsimp only
  unfold literalCrossingSet literalOffset
  simpa only [initialTermLogOffset, add_assoc] using
    G.initialTermCrossing_translate (p.symm key.1.1) key.2.2.2 m
      (frame.integralCoordinates x (p.symm key.1.1) + (key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ)))

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module RationalRowClearing. -/
section



/-! Polynomial height bounds when clearing a finite family of rational rows. -/

namespace Erdos269Proof

theorem rational_family_integer_multiple {J : Type*} [Fintype J]
    (values : J → ℚ) {B : ℝ} (hB : 0 ≤ B)
    (hdenominator : ∀ j, ((values j).den : ℝ) ≤ B)
    (hvalues : ∀ j, |(values j : ℝ)| ≤ B) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ Fintype.card J ∧
      ∃ numerators : J → ℤ,
        (∀ j, (numerators j : ℝ) = (D : ℝ) * (values j : ℝ)) ∧
        (∀ j, |(numerators j : ℝ)| ≤ B ^ (Fintype.card J + 1)) := by
  classical
  let D : ℕ := ∏ j, (values j).den
  have hD : 0 < D := Finset.prod_pos (fun j _ => (values j).den_pos)
  have hDreal : (D : ℝ) ≤ B ^ Fintype.card J := by
    dsimp [D]
    push_cast
    calc
      (∏ j, ((values j).den : ℝ)) ≤ ∏ _j : J, B := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact Nat.cast_nonneg _
        · intro j hj
          exact hdenominator j
      _ = _ := by simp
  have hmultiple (j : J) : ∃ z : ℤ, ((D : ℤ) : ℚ) * values j = z := by
    apply rational_denominator_clears
    have hdiv : (values j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact_mod_cast hdiv
  choose numerators hnumerators using hmultiple
  have hreal (j : J) : (numerators j : ℝ) = (D : ℝ) * (values j : ℝ) := by
    exact_mod_cast (hnumerators j).symm
  refine ⟨D, hD, hDreal, numerators, hreal, ?_⟩
  intro j
  rw [hreal, abs_mul, abs_of_nonneg (Nat.cast_nonneg D), pow_succ]
  exact mul_le_mul hDreal (hvalues j) (abs_nonneg _) (pow_nonneg hB _)

noncomputable def rationalLogRowMatrix {ι P : Type*} [Fintype P] [DecidableEq ι]
    (rows : Matrix ι ι ℚ) (selected : ι) (logs : P → ℝ) (coefficients : P → ι → ℚ) :
    Matrix ι ι ℝ :=
  (rows.map (Rat.castHom ℝ)).updateRow selected
    (fun i => ∑ p, (coefficients p i : ℝ) * logs p)

theorem rationalLogRowMatrix_integer_scaling {ι P : Type*}
    [Fintype P] [DecidableEq ι]
    (rows : Matrix ι ι ℚ) (integerRows : Matrix ι ι ℤ) (selected : ι)
    (logs : P → ℝ) (coefficients : P → ι → ℚ) (integerCoefficients : P → ι → ℤ)
    (D : ℕ)
    (hrows : ∀ i j, (integerRows i j : ℝ) = (D : ℝ) * (rows i j : ℝ))
    (hcoefficients : ∀ p i, (integerCoefficients p i : ℝ) =
      (D : ℝ) * (coefficients p i : ℝ)) :
    (D : ℝ) • rationalLogRowMatrix rows selected logs coefficients =
      oneLogRowMatrix integerRows selected logs integerCoefficients := by
  ext i j
  by_cases hi : i = selected
  · subst i
    simp only [rationalLogRowMatrix, oneLogRowMatrix, Matrix.smul_apply,
      Matrix.updateRow_self, smul_eq_mul, logRow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hcoefficients]
    ring
  · simp only [rationalLogRowMatrix, oneLogRowMatrix, Matrix.smul_apply,
      Matrix.updateRow_apply, ite_eq_right hi, smul_eq_mul]
    change (D : ℝ) * (rows i j : ℝ) = (integerRows i j : ℝ)
    exact (hrows i j).symm

theorem rationalLogRowMatrix_eq_scaled_integer {ι P : Type*}
    [Fintype P] [DecidableEq ι]
    (rows : Matrix ι ι ℚ) (integerRows : Matrix ι ι ℤ) (selected : ι)
    (logs : P → ℝ) (coefficients : P → ι → ℚ) (integerCoefficients : P → ι → ℤ)
    (D : ℕ) (hD : 0 < D)
    (hrows : ∀ i j, (integerRows i j : ℝ) = (D : ℝ) * (rows i j : ℝ))
    (hcoefficients : ∀ p i, (integerCoefficients p i : ℝ) =
      (D : ℝ) * (coefficients p i : ℝ)) :
    rationalLogRowMatrix rows selected logs coefficients =
      (D : ℝ)⁻¹ • oneLogRowMatrix integerRows selected logs integerCoefficients := by
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [← rationalLogRowMatrix_integer_scaling rows integerRows selected logs coefficients
    integerCoefficients D hrows hcoefficients, inv_smul_smul₀ hDreal]

end Erdos269Proof

end

/- Inlined local module LogDeterminantBounds. -/
section



/-! Passing an ordinary logarithmic-form bound to the active source matrix. -/

namespace Erdos269Proof

open Matrix

theorem oneLogRowMatrix_lower_bound_from_forms {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P]
    (rows : Matrix ι ι ℤ) (selected : ι) (logs : P → ℝ) (coefficients : P → ι → ℤ)
    {B lower : ℝ} (hrows : ∀ i j, |(rows i j : ℝ)| ≤ B)
    (hcoeff : ∀ p i, |(coefficients p i : ℝ)| ≤ B)
    (hseparation : ∀ c : P → ℤ, (∃ p, c p ≠ 0) →
      (∀ p, |(c p : ℝ)| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι) →
      lower ≤ |∑ p, (c p : ℝ) * logs p|)
    (hnonzero : (oneLogRowMatrix rows selected logs coefficients).det ≠ 0) :
    lower ≤ |(oneLogRowMatrix rows selected logs coefficients).det| := by
  have hnonzeroCoeff : ∃ p, (rows.updateRow selected (coefficients p)).det ≠ 0 := by
    by_contra h
    push Not at h
    apply hnonzero
    rw [oneLogRowMatrix_det]
    simp [h]
  rw [oneLogRowMatrix_det]
  exact hseparation (fun p => (rows.updateRow selected (coefficients p)).det) hnonzeroCoeff
    (one_log_coefficient_bound rows selected coefficients hrows hcoeff)

theorem scaled_oneLogRowMatrix_lower_bound {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P]
    (rows : Matrix ι ι ℤ) (selected : ι) (logs : P → ℝ) (coefficients : P → ι → ℤ)
    {D lower : ℝ} (hD : 0 < D)
    (hbase : lower ≤ |(oneLogRowMatrix rows selected logs coefficients).det|) :
    lower / D ^ Fintype.card ι ≤
      |(D⁻¹ • oneLogRowMatrix rows selected logs coefficients).det| := by
  rw [Matrix.det_smul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hD.le) _)]
  calc
    lower / D ^ Fintype.card ι = D⁻¹ ^ Fintype.card ι * lower := by
      rw [div_eq_mul_inv, inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (pow_nonneg (inv_nonneg.mpr hD.le) _)

theorem one_log_source_coordinate_bound {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P]
    (rows : Matrix ι ι ℤ) (selected : ι) (logs : P → ℝ) (coefficients : P → ι → ℤ)
    (b x : ι → ℝ) {D B H lower : ℝ} (hD : 0 < D) (hlower : 0 < lower)
    (hrows : ∀ i j, |(rows i j : ℝ)| ≤ B)
    (hcoeff : ∀ p i, |(coefficients p i : ℝ)| ≤ B)
    (hseparation : ∀ c : P → ℤ, (∃ p, c p ≠ 0) →
      (∀ p, |(c p : ℝ)| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι) →
      lower ≤ |∑ p, (c p : ℝ) * logs p|)
    (hnonzero : (oneLogRowMatrix rows selected logs coefficients).det ≠ 0)
    (hsolve : (D⁻¹ • oneLogRowMatrix rows selected logs coefficients) *ᵥ x = b)
    (hA : ∀ i j, |(D⁻¹ • oneLogRowMatrix rows selected logs coefficients) i j| ≤ H)
    (hb : ∀ i, |b i| ≤ H) (i : ι) :
    |x i| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι *
      D ^ Fintype.card ι / lower := by
  have hbase := oneLogRowMatrix_lower_bound_from_forms rows selected logs coefficients
    hrows hcoeff hseparation hnonzero
  have hscaled := scaled_oneLogRowMatrix_lower_bound rows selected logs coefficients hD hbase
  have hbound := source_cramer_coordinate_bound
    (D⁻¹ • oneLogRowMatrix rows selected logs coefficients) b x hsolve
    (div_pos hlower (pow_pos hD _)) hscaled hA hb i
  simpa only [div_div_eq_mul_div] using hbound

end Erdos269Proof

end

/- Inlined local module PrimeLogUniformRationalization. -/
section





/-! One bounded-denominator approximation for every bounded logarithmic test. -/

namespace Erdos269Proof

open scoped BigOperators

def PrimeLogSignAgreement {P : Type*} [Fintype P] (primes : P → ℕ)
    (approximation : P → ℚ) (B gap : ℝ) : Prop :=
  ∀ z : P → ℤ, (∀ p, |(z p : ℝ)| ≤ B) →
    let original := primeLogForm primes z
    let rounded := ∑ p, (z p : ℝ) * (approximation p : ℝ)
    (original = 0 ↔ rounded = 0) ∧ (0 < original ↔ 0 < rounded) ∧
    (original ≠ 0 → gap / 2 ≤ |rounded|)

theorem PrimeLogSeparation.exists_uniform_rationalization {P : Type*} [Fintype P]
    {primes : P → ℕ} {c κ B tolerance : ℝ} (hsep : PrimeLogSeparation primes c κ)
    (hc : 0 < c) (hB : 1 ≤ B) (htolerance : 0 < tolerance) :
    let gap := c * B ^ (-κ)
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ 1 + max 1 (max tolerance⁻¹ (2 * Fintype.card P * B / gap)) ∧
      ∃ numerator : P → ℤ,
        let approximation := fun p => (numerator p : ℚ) / (D : ℚ)
        (∀ p, |Real.log (primes p) - (approximation p : ℝ)| ≤ tolerance) ∧
        PrimeLogSignAgreement primes approximation B gap := by
  let gap := c * B ^ (-κ)
  have hgap : 0 < gap := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  let A : ℝ := Fintype.card P * B
  let M := max 1 (max tolerance⁻¹ (2 * A / gap))
  let D := ⌈M⌉₊
  let numerator : P → ℤ := fun p => ⌊(D : ℝ) * Real.log (primes p)⌋
  let approximation : P → ℚ := fun p => (numerator p : ℚ) / (D : ℚ)
  have hM : 1 ≤ M := le_max_left _ _
  have hMD : M ≤ (D : ℝ) := Nat.le_ceil _
  have hDreal : 0 < (D : ℝ) := zero_lt_one.trans_le (hM.trans hMD)
  have hD : 0 < D := by exact_mod_cast hDreal
  have happrox (p : P) : |Real.log (primes p) - (approximation p : ℝ)| ≤ (D : ℝ)⁻¹ := by
    dsimp [approximation]
    push_cast
    rw [abs_le]
    have hlo := Int.floor_le ((D : ℝ) * Real.log (primes p))
    have hhi := (Int.lt_floor_add_one ((D : ℝ) * Real.log (primes p))).le
    have hlo' : (numerator p : ℝ) / (D : ℝ) ≤ Real.log (primes p) :=
      (div_le_iff₀ hDreal).mpr (by simpa [numerator, mul_comm] using hlo)
    have hhi' : Real.log (primes p) ≤ ((numerator p : ℝ) + 1) / (D : ℝ) :=
      (le_div_iff₀ hDreal).mpr (by simpa [numerator, mul_comm] using hhi)
    rw [add_div, one_div] at hhi'
    exact ⟨by linarith [inv_nonneg.mpr hDreal.le], by linarith⟩
  have hDtol : tolerance⁻¹ ≤ (D : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hMD)
  have htol : (D : ℝ)⁻¹ ≤ tolerance :=
    (inv_le_comm₀ hDreal htolerance).mpr hDtol
  have hDgap : 2 * A / gap ≤ (D : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hMD)
  have hbudget : A * (D : ℝ)⁻¹ ≤ gap / 2 := by
    have hmul := (div_le_iff₀ hgap).mp hDgap
    rw [← div_eq_mul_inv, div_le_iff₀ hDreal]
    linarith only [hmul]
  have hDupper : (D : ℝ) ≤ M + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hM)).le
  refine ⟨D, hD, ?_, numerator, fun p => (happrox p).trans htol, ?_⟩
  · simpa only [M, A, mul_assoc, add_comm] using hDupper
  intro z hz
  let original := primeLogForm primes z
  let rounded := ∑ p, (z p : ℝ) * (approximation p : ℝ)
  have hdiff : |rounded - original| ≤ gap / 2 := by
    apply le_trans _ hbudget
    change |(∑ p, (z p : ℝ) * (approximation p : ℝ)) -
      (∑ p, (z p : ℝ) * Real.log (primes p))| ≤ A * (D : ℝ)⁻¹
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    calc
      _ ≤ ∑ p, |(z p : ℝ) * ((approximation p : ℝ) - Real.log (primes p))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : P, B * (D : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul (hz p) (happrox p) (abs_nonneg _) (by linarith)
      _ = _ := by simp [A, mul_assoc]
  change (original = 0 ↔ rounded = 0) ∧ (0 < original ↔ 0 < rounded) ∧
    (original ≠ 0 → gap / 2 ≤ |rounded|)
  by_cases hnonzero : ∃ p, z p ≠ 0
  · have hlower : gap ≤ |original| := hsep B hB z hz hnonzero
    have hsign := (perturbation_preserves_nonzero_sign hgap hlower hdiff).1
    have hsum : original + (rounded - original) = rounded := by ring
    rw [hsum] at hsign
    have htriangle : |original| ≤ |rounded| + |rounded - original| := by
      simpa only [sub_zero, add_comm, abs_sub_comm original rounded] using abs_sub_le original rounded 0
    have hrounded : gap / 2 ≤ |rounded| := by linarith
    have hzero : original ≠ 0 := abs_pos.mp (hgap.trans_le hlower)
    have hzero' : rounded ≠ 0 := abs_pos.mp ((half_pos hgap).trans_le hrounded)
    exact ⟨⟨fun h => (hzero h).elim, fun h => (hzero' h).elim⟩, hsign.symm, fun _ => hrounded⟩
  · push Not at hnonzero
    simp [original, rounded, primeLogForm, hnonzero]

theorem exists_primeLog_uniform_rationalization {P : Type*} [Fintype P] {primes : P → ℕ}
    (hp : ∀ p, (primes p).Prime) (hinj : Function.Injective primes) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ B ≥ 1, ∀ tolerance > 0,
      let gap := c * B ^ (-κ)
      ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ 1 + max 1 (max tolerance⁻¹ (2 * Fintype.card P * B / gap)) ∧
        ∃ numerator : P → ℤ,
          let approximation := fun p => (numerator p : ℚ) / (D : ℚ)
          (∀ p, |Real.log (primes p) - (approximation p : ℝ)| ≤ tolerance) ∧
          PrimeLogSignAgreement primes approximation B gap := by
  obtain ⟨c, κ, hc, hκ, hsep⟩ := exists_primeLogSeparation hp hinj
  exact ⟨c, κ, hc, hκ, fun _ hB _ ht => hsep.exists_uniform_rationalization hc hB ht⟩

theorem PrimeLogSignAgreement.one_log_det {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P] {primes : P → ℕ} {approximation : P → ℚ}
    {B gap H : ℝ} (hagree : PrimeLogSignAgreement primes approximation B gap)
    (rows : Matrix ι ι ℤ) (selected : ι) (coefficients : P → ι → ℤ)
    (hrows : ∀ i j, |(rows i j : ℝ)| ≤ H) (hcoefficients : ∀ p i, |(coefficients p i : ℝ)| ≤ H)
    (hheight : (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι ≤ B) :
    let original := (oneLogRowMatrix rows selected (fun p => Real.log (primes p)) coefficients).det
    let rounded := (oneLogRowMatrix rows selected (fun p => (approximation p : ℝ)) coefficients).det
    (original = 0 ↔ rounded = 0) ∧ (0 < original ↔ 0 < rounded) ∧
    (original ≠ 0 → gap / 2 ≤ |rounded|) := by
  simpa only [oneLogRowMatrix_det, primeLogForm] using
    hagree (fun p => (rows.updateRow selected (coefficients p)).det)
      (fun p => (one_log_coefficient_bound rows selected coefficients hrows hcoefficients p).trans hheight)




end Erdos269Proof

end

/- Inlined local module PrimeLogMainCrossing. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bounded integer coefficients for homogeneous source crossings. -/
namespace Erdos269Proof

open scoped BigOperators

noncomputable def mainLogCoefficients {ι P : Type*} [Fintype ι] [DecidableEq P]
    (embed : ι → P) (z : ι → ℤ) : P → ℤ :=
  ∑ i, Pi.single (embed i) (z i)

theorem mainLogRow_single {P : Type*} [Fintype P] [DecidableEq P]
    (logs : P → ℝ) (own : P) (n : ℤ) :
    mainLogRow logs (Pi.single own n) = (n : ℝ) * logs own := by
  change (∑ p, (((Pi.single own n : P → ℤ) p) : ℝ) * logs p) = _
  calc
    _ = ∑ p : P, if p = own then (n : ℝ) * logs p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p = own <;> simp [h]
    _ = _ := by simp

theorem mainLogRow_coefficients {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq P]
    (logs : P → ℝ) (embed : ι → P) (z : ι → ℤ) :
    mainLogRow logs (mainLogCoefficients embed z) = mainLogRow (logs ∘ embed) z := by
  rw [mainLogCoefficients, map_sum]
  change (∑ i, mainLogRow logs (Pi.single (embed i) (z i))) = ∑ i, (z i : ℝ) * logs (embed i)
  simp only [mainLogRow_single]

private theorem mainLogRow_zsmul {P : Type*} [Fintype P] (logs : P → ℝ)
    (m : ℤ) (a : P → ℤ) : mainLogRow logs (m • a) = (m : ℝ) * mainLogRow logs a := by
  rw [map_zsmul, zsmul_eq_mul]

theorem mainLogCoefficients_abs_le {ι P : Type*} [Fintype ι] [DecidableEq P]
    (embed : ι → P) (z : ι → ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ i, |(z i : ℝ)| ≤ H) (p : P) :
    |(mainLogCoefficients embed z p : ℝ)| ≤ Fintype.card ι * H := by
  simp only [mainLogCoefficients, Finset.sum_apply, Int.cast_sum]
  calc
    _ ≤ ∑ i, |(((Pi.single (embed i) (z i) : P → ℤ) p) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, H := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : p = embed i
      · simpa [Pi.single_apply, hi] using hz i
      · simpa [Pi.single_apply, hi] using hH
    _ = _ := by simp

noncomputable def mainCrossingLogCoefficients {ι P : Type*} [Fintype ι] [DecidableEq P]
    (embed : ι → P) (own : P) (offset : P → ℤ)
    (d : ι → ℤ) (e m n : ℤ) (z : ι → ℤ) : (P → ℤ) × (P → ℤ) :=
  let residual := mainLogCoefficients embed z - Pi.single own n
  (residual - m • (offset + mainLogCoefficients embed d), residual - m • (offset + Pi.single own e))

theorem main_crossing_translate_log_offset {ι P : Type*}
    [Fintype ι] [DecidableEq P] (embed : ι → P) (own : P)
    (offset : P → ℤ) (d : ι → ℤ) (e f m n : ℤ) (z : ι → ℤ) :
    mainCrossingLogCoefficients embed own offset d e m (n + m * f) z =
      mainCrossingLogCoefficients embed own (offset + Pi.single own f) d e m n z := by
  apply Prod.ext
  all_goals
    funext p
    simp only [mainCrossingLogCoefficients, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : p = own
    · simp [h]
      ring
    · simp [h]

theorem mainCrossingLogCoefficients_height {ι P : Type*} [Fintype ι] [DecidableEq P]
    (embed : ι → P) (own : P) (offset : P → ℤ) (d : ι → ℤ) (e m n : ℤ) (z : ι → ℤ)
    {H : ℝ} (hH : 0 ≤ H) (hoffset : ∀ p, |(offset p : ℝ)| ≤ H)
    (hd : ∀ i, |(d i : ℝ)| ≤ H) (he : |(e : ℝ)| ≤ H) (hm : |(m : ℝ)| ≤ H)
    (hn : |(n : ℝ)| ≤ H) (hz : ∀ i, |(z i : ℝ)| ≤ H) (p : P) :
    let T : ℝ := Fintype.card ι * H
    let B := T + H + H * (H + max T H)
    let endpoints := mainCrossingLogCoefficients embed own offset d e m n z
    |(endpoints.1 p : ℝ)| ≤ B ∧ |(endpoints.2 p : ℝ)| ≤ B := by
  let T : ℝ := Fintype.card ι * H
  have hsingle (a : ℤ) (ha : |(a : ℝ)| ≤ H) : |(((Pi.single own a : P → ℤ) p) : ℝ)| ≤ H := by
    by_cases h : p = own
    · simpa [Pi.single_apply, h] using ha
    · simpa [Pi.single_apply, h] using hH
  have hres := (abs_sub (mainLogCoefficients embed z p : ℝ) (((Pi.single own n : P → ℤ) p) : ℝ)).trans
    (add_le_add (mainLogCoefficients_abs_le embed z hH hz p) (hsingle n hn))
  have hval (v : P → ℤ) (hv : |(v p : ℝ)| ≤ max T H) :
      |((((mainLogCoefficients embed z - Pi.single own n) - m • (offset + v) : P → ℤ) p) : ℝ)| ≤
        T + H + H * (H + max T H) := by
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, Int.cast_add]
    apply (abs_sub _ _).trans (add_le_add hres _)
    rw [abs_mul]
    exact mul_le_mul hm ((abs_add_le _ _).trans (add_le_add (hoffset p) hv)) (abs_nonneg _) hH
  exact ⟨hval _ ((mainLogCoefficients_abs_le embed d hH hd p).trans (le_max_left _ _)),
    hval _ ((hsingle e he).trans (le_max_right _ _))⟩

private theorem mainCrossingSet_iff_log_tests {ι P : Type*}
    [Fintype ι] [Fintype P] [DecidableEq P] (logs : P → ℝ) (embed : ι → P) (own : P)
    (offset : P → ℤ) (box : ι → MainFilterAxis) (d : ι → ℤ) (e m n : ℤ) (z : ι → ℤ)
    (hm : 0 ≤ m) :
    z ∈ mainCrossingSet (logs ∘ embed) box (logs own) (mainLogRow logs offset) d e m n ↔
      let endpoints := mainCrossingLogCoefficients embed own offset d e m n z
      (∀ j, (box j).Allows m (z j)) ∧
      (0 ≤ mainLogRow logs endpoints.1 ∨ 0 ≤ mainLogRow logs endpoints.2) ∧
      (mainLogRow logs endpoints.1 < 0 ∨ mainLogRow logs endpoints.2 < 0) := by
  have hmreal : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  unfold mainCrossingSet mainCrossingLogCoefficients
  simp only [Set.mem_ofPred_eq, map_sub, map_add, mainLogRow_zsmul, mainLogRow_coefficients,
    mainLogRow_single, mul_min_of_nonneg _ _ hmreal, mul_max_of_nonneg _ _ hmreal,
    min_le_iff, lt_max_iff, sub_nonneg, sub_neg, mul_comm (logs own)]

theorem PrimeLogSignAgreement.main_crossing_mem {ι P : Type*}
    [Fintype ι] [Fintype P] [DecidableEq P] {primes : P → ℕ} {approximation : P → ℚ}
    {B gap : ℝ} (hagree : PrimeLogSignAgreement primes approximation B gap)
    (embed : ι → P) (own : P) (offset : P → ℤ) (box : ι → MainFilterAxis)
    (d : ι → ℤ) (e m n : ℤ) (z : ι → ℤ) (hm : 0 ≤ m)
    (h₁ : ∀ p, |((mainCrossingLogCoefficients embed own offset d e m n z).1 p : ℝ)| ≤ B)
    (h₂ : ∀ p, |((mainCrossingLogCoefficients embed own offset d e m n z).2 p : ℝ)| ≤ B) :
    let original := fun p => Real.log (primes p)
    let rounded := fun p => (approximation p : ℝ)
    z ∈ mainCrossingSet (original ∘ embed) box (original own) (mainLogRow original offset) d e m n ↔
      z ∈ mainCrossingSet (rounded ∘ embed) box (rounded own) (mainLogRow rounded offset) d e m n := by
  let original := fun p => Real.log (primes p)
  let rounded := fun p => (approximation p : ℝ)
  have htests (a : P → ℤ) (ha : ∀ p, |(a p : ℝ)| ≤ B) :
      (0 ≤ mainLogRow original a ↔ 0 ≤ mainLogRow rounded a) ∧
      (mainLogRow original a < 0 ↔ mainLogRow rounded a < 0) := by
    obtain ⟨hzero, hpos, _⟩ := hagree a ha
    change (mainLogRow original a = 0 ↔ mainLogRow rounded a = 0) at hzero
    change (0 < mainLogRow original a ↔ 0 < mainLogRow rounded a) at hpos
    have hle : 0 ≤ mainLogRow original a ↔ 0 ≤ mainLogRow rounded a := by
      simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), hzero, hpos]
    exact ⟨hle, by simpa only [not_le] using not_congr hle⟩
  have ha := htests _ h₁
  have hb := htests _ h₂
  dsimp only
  rw [mainCrossingSet_iff_log_tests _ _ _ _ _ _ _ _ _ _ hm,
    mainCrossingSet_iff_log_tests _ _ _ _ _ _ _ _ _ _ hm]
  exact and_congr_right (fun _ => and_congr (or_congr ha.1 hb.1) (or_congr ha.2 hb.2))

theorem PrimeLogSignAgreement.main_crossing_endpoint_order {ι P : Type*}
    [Fintype ι] [Fintype P] [DecidableEq P] {primes : P → ℕ} {approximation : P → ℚ}
    {B gap : ℝ} (hagree : PrimeLogSignAgreement primes approximation B gap)
    (embed : ι → P) (own : P) (d : ι → ℤ) (e : ℤ)
    (hheight : ∀ p, |(((mainLogCoefficients embed d - Pi.single own e : P → ℤ) p) : ℝ)| ≤ B) :
    let original := fun p => Real.log (primes p)
    let rounded := fun p => (approximation p : ℝ)
    (mainLogRow (original ∘ embed) d ≤ (e : ℝ) * original own) ↔
      (mainLogRow (rounded ∘ embed) d ≤ (e : ℝ) * rounded own) := by
  let original := fun p => Real.log (primes p)
  let rounded := fun p => (approximation p : ℝ)
  let a : P → ℤ := mainLogCoefficients embed d - Pi.single own e
  have hread (logs : P → ℝ) : mainLogRow logs a = mainLogRow (logs ∘ embed) d - (e : ℝ) * logs own := by
    simp only [a, map_sub, mainLogRow_coefficients, mainLogRow_single]
  obtain ⟨_, hpos, _⟩ := hagree a hheight
  change (0 < mainLogRow original a ↔ 0 < mainLogRow rounded a) at hpos
  simp only [hread, sub_pos] at hpos
  simpa only [not_lt] using not_congr hpos

theorem sourceRootCrossingRaw_log_forms {ι P X : Type*}
    [Fintype ι] [Fintype P] [DecidableEq P] [AddCommGroup X]
    (logs : P → ℝ) (embed : ι → P) (own : P) (offset : P → ℤ) (box : ι → MainFilterAxis)
    (d : ι → ℤ) (e m n : ℤ) (z : ι → ℤ) (x : X) :
    let endpoints := mainCrossingLogCoefficients embed own offset d e m n z
    let ordered := mainLogRow (logs ∘ embed) d ≤ logs own * (e : ℝ)
    let raw := sourceRootCrossingRaw (logs ∘ embed) box (logs own) (mainLogRow logs offset) d e X
    raw .logLower (((z, n), x), m) = mainLogRow logs (if ordered then -endpoints.1 else -endpoints.2) ∧
    raw .logUpper (((z, n), x), m) = mainLogRow logs (if ordered then endpoints.2 else endpoints.1) := by
  let θ := mainLogRow logs offset
  let lo := θ + mainLogRow (logs ∘ embed) d
  let hi := θ + logs own * (e : ℝ)
  let residual := mainLogRow (logs ∘ embed) z - logs own * (n : ℝ)
  let endpoints := mainCrossingLogCoefficients embed own offset d e m n z
  let raw := sourceRootCrossingRaw (logs ∘ embed) box (logs own) θ d e X
  have hleft : raw .logLower (((z, n), x), m) = (m : ℝ) * min lo hi - residual := by
    simp [raw, sourceRootCrossingRaw, zsmul_eq_mul, lo, hi, residual, mul_comm (logs own)]
  have hright : raw .logUpper (((z, n), x), m) = residual - (m : ℝ) * max lo hi := by
    simp [raw, sourceRootCrossingRaw, zsmul_eq_mul, lo, hi, residual, mul_comm (logs own)]
  have hfirst : mainLogRow logs endpoints.1 = residual - (m : ℝ) * lo := by
    simp only [endpoints, mainCrossingLogCoefficients, lo, residual, θ, map_sub, map_add, mainLogRow_zsmul,
      mainLogRow_coefficients, mainLogRow_single, mul_comm (logs own)]
  have hsecond : mainLogRow logs endpoints.2 = residual - (m : ℝ) * hi := by
    simp only [endpoints, mainCrossingLogCoefficients, hi, residual, θ, map_sub, map_add, mainLogRow_zsmul,
      mainLogRow_coefficients, mainLogRow_single, mul_comm (logs own)]
  change raw .logLower _ = _ ∧ raw .logUpper _ = _
  rw [hleft, hright]
  split_ifs with h
  · have hh : lo ≤ hi := add_le_add le_rfl h
    rw [min_eq_left hh, max_eq_right hh, map_neg, hfirst, hsecond, neg_sub]
    exact ⟨rfl, rfl⟩
  · have hh : hi ≤ lo := add_le_add le_rfl (le_of_not_ge h)
    rw [min_eq_right hh, max_eq_left hh, map_neg, hfirst, hsecond, neg_sub]
    exact ⟨rfl, rfl⟩





end Erdos269Proof

end

/- Inlined local module LogFeasibility. -/
section



/-! Feasibility numerators for source systems with one logarithmic normal. -/

namespace Erdos269Proof

open Matrix

noncomputable def augmentedSourceMatrix {ι : Type*}
    (A : Matrix ι ι ℝ) (b row : ι → ℝ) (rhs : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.of fun i _ => b i)
    (Matrix.of fun _ j => row j) (Matrix.of fun _ _ => rhs)

theorem augmented_source_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b row x : ι → ℝ) (rhs : ℝ)
    (hdet : A.det ≠ 0) (hsolve : A *ᵥ x = b) :
    (augmentedSourceMatrix A b row rhs).det =
      A.det * (rhs - ∑ j, row j * x j) := by
  let : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  have hinv : ⅟ A *ᵥ b = x := by
    rw [← hsolve, Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
  have hcolumn : ⅟ A * (Matrix.of fun i (_ : Unit) => b i) =
      (Matrix.of fun i (_ : Unit) => x i) := by
    ext i u
    exact congrFun hinv i
  rw [augmentedSourceMatrix, Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique]
  rw [Matrix.mul_assoc, hcolumn]
  rfl

theorem one_log_feasibility_numerator {ι P : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype P]
    (rows : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ) (selected : ι ⊕ Unit)
    (logs : P → ℝ) (coefficients : P → (ι ⊕ Unit) → ℤ) (x : ι → ℝ)
    (hdet : ((oneLogRowMatrix rows selected logs coefficients).submatrix
      Sum.inl Sum.inl).det ≠ 0)
    (hsolve : ((oneLogRowMatrix rows selected logs coefficients).submatrix
      Sum.inl Sum.inl) *ᵥ x =
        fun i => oneLogRowMatrix rows selected logs coefficients (Sum.inl i) (Sum.inr ())) :
    ((oneLogRowMatrix rows selected logs coefficients).submatrix Sum.inl Sum.inl).det *
      (oneLogRowMatrix rows selected logs coefficients (Sum.inr ()) (Sum.inr ()) -
        ∑ j, oneLogRowMatrix rows selected logs coefficients (Sum.inr ()) (Sum.inl j) * x j) =
      ∑ p, (((rows.updateRow selected (coefficients p)).det : ℤ) : ℝ) * logs p := by
  let M := oneLogRowMatrix rows selected logs coefficients
  have hreconstruct : augmentedSourceMatrix (M.submatrix Sum.inl Sum.inl)
      (fun i => M (Sum.inl i) (Sum.inr ()))
      (fun j => M (Sum.inr ()) (Sum.inl j)) (M (Sum.inr ()) (Sum.inr ())) = M := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i => cases i; cases j with
      | inl j => rfl
      | inr j => cases j; rfl
  have h := augmented_source_det (M.submatrix Sum.inl Sum.inl)
    (fun i => M (Sum.inl i) (Sum.inr ()))
    (fun j => M (Sum.inr ()) (Sum.inl j)) x (M (Sum.inr ()) (Sum.inr ())) hdet hsolve
  rw [hreconstruct] at h
  exact h.symm.trans (oneLogRowMatrix_det rows selected logs coefficients)

theorem parallel_row_feasibility {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (b row x : ι → ℝ) (rhs ratio : ℝ) (selected : ι)
    (hsolve : A *ᵥ x = b) (hrow : row = ratio • A selected) :
    rhs - ∑ j, row j * x j = rhs - ratio * b selected := by
  have hselected := congrFun hsolve selected
  change (∑ j, A selected j * x j) = b selected at hselected
  rw [hrow]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hselected]

theorem parallel_log_feasibility_numerator {ι P : Type*} [Fintype ι] [Fintype P]
    (A : Matrix ι ι ℝ) (b row x : ι → ℝ) (selected : ι)
    (logs : P → ℝ) (active unused : P → ℤ) (numerator denominator : ℤ)
    (hdenominator : denominator ≠ 0) (hsolve : A *ᵥ x = b)
    (hrow : row = ((numerator : ℝ) / denominator) • A selected)
    (hactive : b selected = ∑ p, (active p : ℝ) * logs p) :
    (denominator : ℝ) *
        ((∑ p, (unused p : ℝ) * logs p) - ∑ j, row j * x j) =
      ∑ p, ((denominator * unused p - numerator * active p : ℤ) : ℝ) * logs p := by
  rw [parallel_row_feasibility A b row x _ _ selected hsolve hrow, hactive]
  have hden : (denominator : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdenominator
  simp only [Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib,
    mul_sub, ← Finset.mul_sum, mul_assoc]
  field_simp

end Erdos269Proof

end

/- Inlined local module ShortSourceHeight. -/
section



/-! Height control and the lower-width obstruction for a full short source basis. -/

namespace Erdos269Proof

open Matrix Filter

theorem eventually_uniform_short_source_height (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ H D W η : ℝ,
      ∀ (A : Matrix (Fin m) (Fin m) ℝ) (width : Fin m → ℝ) (z : Fin m → ℤ),
      Y ^ (-D) ≤ |A.det| →
      (∀ i j, |A i j| ≤ Y ^ H) →
      (∀ i, width i ≤ Y ^ W) →
      (∀ i, |(A *ᵥ integerVectorCast (Fin m) z) i| ≤ width i * Y ^ η) →
      ∀ i, |(z i : ℝ)| ≤ Y ^ (max H (W + η) * m + D + ε) := by
  filter_upwards [eventually_uniform_source_cramer_height (ι := Fin m) hε,
    eventually_ge_atTop (1 : ℝ)] with Y hY hlarge
  intro H D W η A width z hdet hA hwidth hshort
  have hpositive : 0 < Y := lt_of_lt_of_le zero_lt_one hlarge
  have hentries : ∀ i j, |A i j| ≤ Y ^ (max H (W + η)) := fun i j =>
    (hA i j).trans (Real.rpow_le_rpow_of_exponent_le hlarge (le_max_left _ _))
  have hvalues : ∀ i, |(A *ᵥ integerVectorCast (Fin m) z) i| ≤
      Y ^ (max H (W + η)) := by
    intro i
    calc
      _ ≤ width i * Y ^ η := hshort i
      _ ≤ Y ^ W * Y ^ η :=
        mul_le_mul_of_nonneg_right (hwidth i) (Real.rpow_nonneg hpositive.le _)
      _ = Y ^ (W + η) := (Real.rpow_add hpositive _ _).symm
      _ ≤ Y ^ (max H (W + η)) :=
        Real.rpow_le_rpow_of_exponent_le hlarge (le_max_right _ _)
  simpa only [Fintype.card_fin, integerVectorCast_apply] using
    hY (max H (W + η)) D A (A *ᵥ integerVectorCast (Fin m) z)
      (integerVectorCast (Fin m) z) rfl hdet hentries hvalues

theorem exists_nonzero_basis_row {κ V : Type*} [Fintype κ]
    [AddCommGroup V] [Module ℝ V] (basis : Module.Basis κ ℝ V)
    (row : V →ₗ[ℝ] ℝ) (hrow : row ≠ 0) :
    ∃ j, row (basis j) ≠ 0 := by
  by_contra h
  push Not at h
  apply hrow
  exact basis.ext (fun j => by simpa only [LinearMap.zero_apply] using h j)

theorem short_integer_basis_row_lower_bound {m : ℕ}
    (vectors : Fin m → (Fin m → ℤ)) (basis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (hbasis : ∀ j, basis j = integerVectorCast (Fin m) (vectors j))
    (row : (Fin m → ℝ) →ₗ[ℝ] ℝ) (hrow : row ≠ 0) {height lower width radius : ℝ}
    (hheight : ∀ j i, |(vectors j i : ℝ)| ≤ height)
    (hseparation : ∀ z : Fin m → ℤ, (∀ i, |(z i : ℝ)| ≤ height) →
      row (integerVectorCast (Fin m) z) ≠ 0 → lower ≤ |row (integerVectorCast (Fin m) z)|)
    (hshort : ∀ j, |row (basis j)| ≤ width * radius) :
    lower ≤ width * radius := by
  obtain ⟨j, hj⟩ := exists_nonzero_basis_row basis row hrow
  have hj' : row (integerVectorCast (Fin m) (vectors j)) ≠ 0 := by
    simpa only [hbasis j] using hj
  have hlow := hseparation (vectors j) (hheight j) hj'
  rw [← hbasis j] at hlow
  exact hlow.trans (hshort j)

end Erdos269Proof

end

/- Inlined local module SourceBottomBand. -/
section


/-! The bottom width band excludes a full short basis under the stated log-form bound. -/

namespace Erdos269Proof

open Matrix Filter

noncomputable def sourceActiveMatrix {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (active : Fin m → Fin n) :
    Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix' (LinearMap.pi (fun i => rows (active i)))

theorem sourceActiveMatrix_mulVec {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (active : Fin m → Fin n)
    (x : Fin m → ℝ) :
    sourceActiveMatrix rows active *ᵥ x = fun i => rows (active i) x := by
  exact LinearMap.toMatrix'_mulVec _ _

theorem eventually_source_bottom_excludes_short_basis (m n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ H D W η L : ℝ,
      ∀ (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
        (active : Fin m → Fin n) (selected : Fin n),
      Y ^ (-D) ≤ |(sourceActiveMatrix rows active).det| →
      (∀ i j, |sourceActiveMatrix rows active i j| ≤ Y ^ H) →
      (∀ i, width (active i) ≤ Y ^ W) → rows selected ≠ 0 →
      (∀ z : Fin m → ℤ,
        (∀ i, |(z i : ℝ)| ≤ Y ^ (max H (W + η) * m + D + ε)) →
        rows selected (integerVectorCast (Fin m) z) ≠ 0 →
        Y ^ (-L) ≤ |rows selected (integerVectorCast (Fin m) z)|) →
      width selected * Y ^ η < Y ^ (-L) →
      ¬ ∃ vectors : Fin m → (Fin m → ℤ), ∃ basis : Module.Basis (Fin m) ℝ (Fin m → ℝ),
        (∀ j, basis j = integerVectorCast (Fin m) (vectors j)) ∧
        ∀ i j, |rows i (basis j)| ≤ width i * Y ^ η := by
  filter_upwards [eventually_uniform_short_source_height m hε] with Y hY
  intro H D W η L rows width active selected hdet hA hwidth hselected hseparation hsmall
  rintro ⟨vectors, basis, hbasis, hshort⟩
  have hheight : ∀ j i, |(vectors j i : ℝ)| ≤
      Y ^ (max H (W + η) * m + D + ε) := by
    intro j
    apply hY H D W η (sourceActiveMatrix rows active) (fun i => width (active i))
      (vectors j) hdet hA hwidth
    intro i
    rw [sourceActiveMatrix_mulVec]
    simpa only [← hbasis j] using hshort (active i) j
  have hlower := short_integer_basis_row_lower_bound vectors basis hbasis (rows selected)
    hselected hheight hseparation (fun j => hshort selected j)
  exact (not_le_of_gt hsmall) hlower

end Erdos269Proof

end
