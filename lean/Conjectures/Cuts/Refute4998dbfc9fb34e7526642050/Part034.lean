import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part033

open IntermediateField
open Matrix
open MvPolynomial

namespace Port322
section Source536
section
noncomputable section
open Topology TopologicalSpace Set Filter
namespace OAI.NumberTheory.Transcendence.Spectral
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsLimit (u : Ultrafilter X) (x : X) : Prop :=
  ∀ ⦃s : Set X⦄, IsOpen s → IsCompact s → (x ∈ s ↔ s ∈ u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isLimit_iff {u : Ultrafilter X} {x : X} :
    IsLimit u x ↔ (u : Filter X) ≤ @nhds X (constructibleTopology X) x := by
  rw [constructibleTopology, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff, Ultrafilter.mem_coe]
  constructor
  · rintro h s ⟨hx, (⟨ho, hc⟩|⟨ho, hc⟩)⟩
    · exact (h ho hc).1 hx
    · simpa using Ultrafilter.compl_mem_iff_notMem.mpr ((h ho.isOpen_compl hc).not.mp (not_not.mpr hx))
  · intro h s ho hc
    refine ⟨fun hx => h s ⟨hx, .inl ⟨ho, hc⟩⟩, not_imp_not.mp fun hx => ?_⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (h _ ⟨hx, .inr ⟨ho.isClosed_compl, by rwa [compl_compl]⟩⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsLimit.le_nhds [PrespectralSpace X] {u : Ultrafilter X} {x : X}
    (h : IsLimit u x) : (u : Filter X) ≤ 𝓝 x :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => (h ho hc).mp hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsLimit.specializes [PrespectralSpace X] {u : Ultrafilter X} {x y : X}
    (h : IsLimit u x) (hy : (u : Filter X) ≤ 𝓝 y) : x ⤳ y :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => ho.mem_nhds ((h ho hc).mpr (hy (ho.mem_nhds hx)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsLimit.unique [PrespectralSpace X] [T0Space X] {u : Ultrafilter X} {x y : X}
    (hx : IsLimit u x) (hy : IsLimit u y) : x = y :=
  ((hx.specializes hy.le_nhds).antisymm (hy.specializes hx.le_nhds)).eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsLimit.map {u : Ultrafilter X} {x : X} (h : IsLimit u x) {f : X → Y}
    (hf : IsSpectralMap f) : IsLimit (u.map f) (f x) :=
  fun _ ho hc => h (ho.preimage hf.continuous) (hf.isCompact_preimage_of_isOpen ho hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isLimit_lim [SpectralSpace X] (u : Ultrafilter X) : IsLimit u (lim u) :=
  isLimit_iff.mpr (@Ultrafilter.le_nhds_lim _ (constructibleTopology X) compactSpace_constructibleTopology u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lim_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) (u : Ultrafilter X) : lim (u.map f) = f (lim u) :=
  (isLimit_lim _).unique ((isLimit_lim _).map hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem irreducible_ultrafilter {S : Set X} (h : IsIrreducible S) :
    ∃ u : Ultrafilter X, S ∈ u ∧ ∀ x ∈ S, (u : Filter X) ≤ 𝓝 x := by
  have hn : (S ∩ univ).Nonempty := by simpa using h.1
  let F : Filter X :=
    { sets := {s | ∃ V, IsOpen V ∧ (S ∩ V).Nonempty ∧ S ∩ V ⊆ s}
      univ_sets := ⟨_, isOpen_univ, hn, subset_univ _⟩
      sets_of_superset := fun ⟨_, ho, hV, hsub⟩ hh => ⟨_, ho, hV, hsub.trans hh⟩
      inter_sets := fun ⟨_, ho, hV, hs⟩ ⟨_, ho', hV', hs'⟩ =>
        ⟨_, ho.inter ho', h.2 _ _ ho ho' hV hV', fun _ ⟨hx, hx₁, hx₂⟩ =>
          ⟨hs ⟨hx, hx₁⟩, hs' ⟨hx, hx₂⟩⟩⟩ }
  have : F.NeBot := ⟨fun h => by
    obtain ⟨_, _, ⟨_, hx⟩, hsub⟩ := empty_mem_iff_bot.mpr h
    exact hsub hx⟩
  refine ⟨Ultrafilter.of F, Ultrafilter.of_le F ⟨_, isOpen_univ, hn, inter_subset_left⟩,
    fun x hx _ hs => ?_⟩
  obtain ⟨t, ht, ho, hxt⟩ := mem_nhds_iff.mp hs
  exact Ultrafilter.of_le F ⟨_, ho, ⟨_, hx, hxt⟩, inter_subset_right.trans ht⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectralSpace_of_prespectral [T0Space X] [PrespectralSpace X]
    (h : ∀ u : Ultrafilter X, ∃ x, IsLimit u x) : SpectralSpace X where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr fun u _ =>
    let ⟨x, hx⟩ := h u
    ⟨x, trivial, hx.le_nhds⟩
  inter_isCompact _ _ hU hc hV hc' :=
    isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
      let ⟨x, hx⟩ := h u
      let ⟨h₁, h₂⟩ := inter_mem_iff.mp (le_principal_iff.mp hu)
      ⟨x, ⟨(hx hU hc).mpr h₁, (hx hV hc').mpr h₂⟩, hx.le_nhds⟩
  sober hw hc := by
    obtain ⟨u, hu, hwu⟩ := irreducible_ultrafilter hw
    obtain ⟨x, hx⟩ := h u
    have hmem := isClosed_iff_ultrafilter.mp hc x u hx.le_nhds hu
    exact ⟨x, isGenericPoint_iff_specializes.mpr fun y =>
      ⟨fun hs => hs.mem_closed hc hmem, fun hy => hx.specializes (hwu _ hy)⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isLimit_of_generic {u : Ultrafilter X} {x : X}
    (h : (u : Filter X) ≤ 𝓝 x) (h' : ∀ y, (u : Filter X) ≤ 𝓝 y → x ⤳ y) :
    IsLimit u x := by
  intro s ho hc
  refine ⟨fun hx => h (ho.mem_nhds hx), fun hs => ?_⟩
  obtain ⟨y, hy, hh⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc u (le_principal_iff.mpr hs)
  exact (h' y hh).mem_open ho hy
section subbasis
variable {B : Set (Set X)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_nhds_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x : X} {F : Filter X} :
    F ≤ 𝓝 x ↔ ∀ s ∈ B, x ∈ s → s ∈ F := by
  rw [hB, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff]
  exact ⟨fun h s hs hx => h s ⟨hx, hs⟩, fun h s ⟨hx, hs⟩ => h s hs hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem specializes_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x y : X} :
    x ⤳ y ↔ ∀ s ∈ B, y ∈ s → x ∈ s :=
  ⟨fun h s hs => h.mem_open (by rw [hB]; exact isOpen_generateFrom_of_mem hs),
   fun h => (le_nhds_iff_subbasis hB).mpr fun s hs hy =>
    (le_nhds_iff_subbasis hB).mp le_rfl s hs (h s hs hy)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isLimit_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {u : Ultrafilter X} {x : X} (h : ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    IsLimit u x :=
  isLimit_of_generic ((le_nhds_iff_subbasis hB).mpr fun s hs => (h s hs).mp)
    fun _ hy => (specializes_iff_subbasis hB).mpr fun s hs hym =>
      (h s hs).mpr ((le_nhds_iff_subbasis hB).mp hy s hs hym)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCompact_sInter_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {f : Set (Set X)} (hf : f ⊆ B) : IsCompact (⋂₀ f) :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    let ⟨x, hx⟩ := h u
    ⟨x, mem_sInter.mpr fun s hs => (hx s (hf hs)).mpr
      (mem_of_superset (le_principal_iff.mp hu) (sInter_subset_of_mem hs)),
      (le_nhds_iff_subbasis hB).mpr fun s hs => (hx s hs).mp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCompact_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {s : Set X} (hs : s ∈ B) : IsCompact s := by
  simpa using isCompact_sInter_of_subbasis hB h (singleton_subset_iff.mpr hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectralSpace_of_subbasis [T0Space X]
    (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    SpectralSpace X := by
  have : PrespectralSpace X :=
    .of_isTopologicalBasis (isTopologicalBasis_of_subbasis hB) (by
      rintro _ ⟨_, ⟨-, hf⟩, rfl⟩
      exact isCompact_sInter_of_subbasis hB h hf)
  exact spectralSpace_of_prespectral fun u =>
    let ⟨x, hx⟩ := h u
    ⟨x, isLimit_of_subbasis hB hx⟩
end subbasis
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSpectralMap_of_basis {f : X → Y} {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f :=
  ⟨hB.continuous_iff.mpr fun s hs => (h s hs).1, fun t ho hc => by
    obtain ⟨F, hF, rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (Subtype.val : B → Set Y) (by simpa) t hc ho
    rw [preimage_iUnion₂]
    exact hF.isCompact_biUnion fun s _ => (h _ s.2).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSpectralMap_of_subbasis [CompactSpace X] [QuasiSeparatedSpace X]
    {f : X → Y} {B : Set (Set Y)} (hB : ‹TopologicalSpace Y› = generateFrom B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f := by
  refine isSpectralMap_of_basis (isTopologicalBasis_of_subbasis hB) ?_
  rintro _ ⟨F, ⟨hf, hF⟩, rfl⟩
  change IsOpen (f ⁻¹' ⋂₀ F) ∧ _
  rw [preimage_sInter]
  refine ⟨hf.isOpen_biInter fun s hs => (h _ (hF hs)).1, ?_⟩
  rw [← sInter_image]
  apply QuasiSeparatedSpace.isCompact_sInter (hf.image _)
  · rintro _ ⟨_, hs, rfl⟩; exact .inl (h _ (hF hs)).1
  · rintro _ ⟨_, hs, rfl⟩; exact (h _ (hF hs)).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSpectralMap_of_comp [PrespectralSpace Z] {f : X → Y} {g : Y → Z}
    (hg : IsInducing g) (h : IsSpectralMap (g ∘ f)) : IsSpectralMap f := by
  refine isSpectralMap_of_basis (hg.isTopologicalBasis PrespectralSpace.isTopologicalBasis) ?_
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  exact ⟨ho.preimage h.continuous, h.isCompact_preimage_of_isOpen ho hc⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_iff {s : Set X} :
    IsPatchClosed s ↔ ∀ (x : X) (u : Ultrafilter X), IsLimit u x → s ∈ u → x ∈ s := by
  simp only [isLimit_iff]
  exact @isClosed_iff_ultrafilter _ _ (constructibleTopology X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_iff_lim [SpectralSpace X] {s : Set X} :
    IsPatchClosed s ↔ ∀ u : Ultrafilter X, s ∈ u → lim u ∈ s := by
  rw [isPatchClosed_iff]
  exact ⟨fun h u => h _ _ (isLimit_lim u),
    fun h x u hx => hx.unique (isLimit_lim u) ▸ h u⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_of_isClosed [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsPatchClosed s :=
  isPatchClosed_iff.mpr fun x u hx => isClosed_iff_ultrafilter.mp hs x u hx.le_nhds
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_of_isOpen {s : Set X} (ho : IsOpen s) (hc : IsCompact s) :
    IsPatchClosed s := isPatchClosed_iff.mpr fun _ _ hx => (hx ho hc).mpr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_univ : IsPatchClosed (univ : Set X) :=
  @isClosed_univ _ (constructibleTopology X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_empty : IsPatchClosed (∅ : Set X) :=
  @isClosed_empty _ (constructibleTopology X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, IsPatchClosed (s i)) :
    IsPatchClosed (⋂ i, s i) :=
  @isClosed_iInter _ _ (constructibleTopology X) _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.inter {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∩ t) :=
  @IsClosed.inter _ _ _ (constructibleTopology X) hs ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.union {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∪ t) :=
  @IsClosed.union _ _ _ (constructibleTopology X) hs ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.preimage {s : Set Y} (hs : IsPatchClosed s) {f : X → Y}
    (hf : IsSpectralMap f) : IsPatchClosed (f ⁻¹' s) :=
  isPatchClosed_iff.mpr fun _ _ hx hu => isPatchClosed_iff.mp hs _ _ (hx.map hf) hu
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.isCompact [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsCompact s :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    ⟨lim u, isPatchClosed_iff_lim.mp hs u (le_principal_iff.mp hu), (isLimit_lim u).le_nhds⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem t2Space_constructibleTopology [PrespectralSpace X] [T0Space X] :
    @T2Space X (constructibleTopology X) := by
  apply (@t2Space_iff_disjoint_nhds X (constructibleTopology X)).mpr
  intro x y h F hx hy
  by_cases hb : F = ⊥
  · exact le_of_eq hb
  · have : F.NeBot := ⟨hb⟩
    have hu := Ultrafilter.of_le F
    exact (h ((isLimit_iff.mpr (hu.trans hx)).unique
      (isLimit_iff.mpr (hu.trans hy)))).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_patch {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  (@continuous_iff_isClosed _ _ (constructibleTopology X) (constructibleTopology Y) _).mpr
    fun _ h => IsPatchClosed.preimage h hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.isCompact_patch [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    @IsCompact X (constructibleTopology X) s :=
  @IsClosed.isCompact _ (constructibleTopology X) _ compactSpace_constructibleTopology hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.image [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {s : Set X} (hs : IsPatchClosed s) {f : X → Y} (hf : IsSpectralMap f) :
    IsPatchClosed (f '' s) :=
  @IsCompact.isClosed _ (constructibleTopology Y) t2Space_constructibleTopology _ <|
    @IsCompact.image _ _ (constructibleTopology X) (constructibleTopology Y) _ _
      hs.isCompact_patch (continuous_patch hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_range [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {f : X → Y} (hf : IsSpectralMap f) : IsPatchClosed (range f) :=
  image_univ ▸ isPatchClosed_univ.image hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_eq [PrespectralSpace Y] [T0Space Y] {f g : X → Y}
    (hf : IsSpectralMap f) (hg : IsSpectralMap g) :
    IsPatchClosed {x | f x = g x} :=
  @isClosed_eq _ _ (constructibleTopology Y) (constructibleTopology X)
    t2Space_constructibleTopology _ _ (continuous_patch hf) (continuous_patch hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSpectralMap_of_isInducing [SpectralSpace Y] {f : X → Y}
    (hf : IsInducing f) (hr : IsPatchClosed (range f)) : IsSpectralMap f :=
  ⟨hf.continuous, fun _ ho hc => by
    rw [hf.isCompact_iff, image_preimage_eq_inter_range]
    exact ((isPatchClosed_of_isOpen ho hc).inter hr).isCompact⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectralSpace_of_isEmbedding [SpectralSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (hr : IsPatchClosed (range f)) : SpectralSpace X := by
  have := hf.t0Space
  refine spectralSpace_of_subbasis
    (hf.isInducing.isTopologicalBasis PrespectralSpace.isTopologicalBasis).eq_generateFrom fun u => ?_
  obtain ⟨x, hx⟩ := isPatchClosed_iff_lim.mp hr (u.map f) range_mem_map
  refine ⟨x, ?_⟩
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  change f x ∈ s ↔ s ∈ u.map f
  rw [hx]
  exact isLimit_lim _ ho hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.isSpectralMap [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsSpectralMap (Subtype.val : s → X) :=
  isSpectralMap_of_isInducing .subtypeVal (by rwa [Subtype.range_val])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.spectralSpace [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    SpectralSpace s :=
  spectralSpace_of_isEmbedding .subtypeVal (by rwa [Subtype.range_val])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPatchClosed.isClosed [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    (hh : StableUnderSpecialization s) : IsClosed s := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨_, hy, h⟩ := hs.mem_closure_iff.mp hx
  exact hh h hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_of_isCompact [PrespectralSpace X] {s : Set X} (hs : IsCompact s)
    (hh : StableUnderGeneralization s) : IsPatchClosed s := by
  refine isPatchClosed_iff.mpr fun x u hx hu => ?_
  obtain ⟨y, hy, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs u (le_principal_iff.mpr hu)
  exact hh (hx.specializes h) hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_generalizations [PrespectralSpace X] (x : X) :
    IsPatchClosed {y | y ⤳ x} :=
  isPatchClosed_iff.mpr fun _ _ hy h => hy.specializes fun _ hs =>
    mem_of_superset h fun _ hz => mem_of_mem_nhds (hz hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isEmbedding_of_specializes [SpectralSpace X] [PrespectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) (h : ∀ x y, f x ⤳ f y → x ⤳ y) :
    IsEmbedding f := by
  refine (isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp (hf.continuous.tendsto x))
    (le_iff_ultrafilter.mpr fun u hu => ?_)).isEmbedding
  exact (isLimit_lim u).le_nhds.trans (h _ _ (((isLimit_lim u).map hf).specializes
    (map_le_iff_le_comap.mpr hu)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subbasis_of_specializes [SpectralSpace X] {B : Set (Set X)}
    (hB : ∀ s ∈ B, IsOpen s ∧ IsCompact s)
    (h : ∀ x y, (∀ s ∈ B, y ∈ s → x ∈ s) → x ⤳ y) :
    ‹TopologicalSpace X› = generateFrom B := by
  refine ext_nhds fun x => ?_
  rw [nhds_generateFrom]
  refine le_antisymm (le_iInf₂ fun s ⟨hx, hs⟩ => le_principal_iff.mpr ((hB s hs).1.mem_nhds hx))
    (le_iff_ultrafilter.mpr fun u hu => (isLimit_lim u).le_nhds.trans (h _ _ fun s hs hx => ?_))
  exact (isLimit_lim u (hB s hs).1 (hB s hs).2).mpr
    (le_principal_iff.mp ((le_iInf₂_iff.mp hu) s ⟨hx, hs⟩))
end OAI.NumberTheory.Transcendence.Spectral
end
end
end Source536
section Source537
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Set Filter Topology TopologicalSpace Spectral
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure RZ (K : Type*) [Field K] where
  ring : ValuationSubring K
namespace RZ
variable {K L M : Type*} [Field K] [Field L] [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equiv : RZ K ≃ ValuationSubring K := ⟨ring, mk, fun _ => rfl, fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def basic (x : K) : Set (RZ K) := {v | x ∈ v.1}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev rzTopology : TopologicalSpace (RZ K) := generateFrom (range basic)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_basic {v : RZ K} {x : K} : v ∈ basic x ↔ x ∈ v.1 := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isOpen_basic (x : K) :
    let _rK := rzTopology (K := K)
    IsOpen (basic x) :=
  let _rK := rzTopology (K := K)
  isOpen_generateFrom_of_mem (mem_range_self _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def overField (S : Set K) : Set (RZ K) := {v | S ⊆ v.1}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_over {S : Set K} {v : RZ K} : v ∈ overField S ↔ S ⊆ v.1 := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subbasis :
    rzTopology (K := K) = generateFrom (range basic) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RZ K} :
    let _rK := rzTopology (K := K)
    Continuous f ↔ ∀ x, IsOpen (f ⁻¹' basic x) := by
  intro _rK
  unfold _rK rzTopology
  rw [continuous_generateFrom_iff, forall_mem_range]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem specializes_iff {v w : RZ K} :
    let _rK := rzTopology (K := K)
    v ⤳ w ↔ w.1 ≤ v.1 := by
  intro _rK
  rw [specializes_iff_subbasis subbasis, forall_mem_range]
  exact ⟨fun h x hx => h x hx, fun h _ hx => h hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rzT0 :
    let _rK := rzTopology (K := K)
    T0Space (RZ K) :=
  let _rK := rzTopology (K := K)
  (t0Space_iff_inseparable _).mpr fun _ _ h =>
  equiv.injective (le_antisymm (specializes_iff.mp h.symm.specializes)
    (specializes_iff.mp h.specializes))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basic_union_inv (x : K) : basic x ∪ basic (x⁻¹) = univ :=
  eq_univ_of_forall fun v => v.1.mem_or_inv_mem x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ufp (u : Ultrafilter (RZ K)) :
    ∃ v, ∀ s ∈ range basic, v ∈ s ↔ s ∈ u := by
  let V : ValuationSubring K :=
    { carrier := {x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}
      zero_mem' := show ∀ᶠ (v : RZ K) in u, (0 : K) ∈ v.1 from .of_forall fun v => v.1.zero_mem
      one_mem' := show ∀ᶠ (v : RZ K) in u, (1 : K) ∈ v.1 from .of_forall fun v => v.1.one_mem
      , add_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.add_mem x y h.1 h.2
      mul_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.mul_mem x y h.1 h.2
      neg_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x} hx => hx.mono fun v h => v.1.neg_mem x h
      mem_or_inv_mem' := fun x => show basic x ∈ u ∨ basic x⁻¹ ∈ u from Ultrafilter.union_mem_iff.mp <| by
        rw [basic_union_inv]
        exact Filter.univ_mem }
  refine ⟨⟨V⟩, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rzSpectral :
    let _rK := rzTopology (K := K)
    SpectralSpace (RZ K) :=
  let _rK := rzTopology (K := K)
  let _aux0 := rzT0 (K := K)
  spectralSpace_of_subbasis subbasis ufp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCompact_basic (x : K) :
    let _rK := rzTopology (K := K)
    IsCompact (basic x) :=
  let _rK := rzTopology (K := K)
  isCompact_of_subbasis subbasis ufp (mem_range_self x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_basic (x : K) :
    let _rK := rzTopology (K := K)
    IsPatchClosed (basic x) :=
  let _rK := rzTopology (K := K)
  isPatchClosed_of_isOpen (isOpen_basic x) (isCompact_basic x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSpectralMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {f : X → RZ K} :
    let _rK := rzTopology (K := K)
    IsSpectralMap f ↔ ∀ x, IsOpen (f ⁻¹' basic x) ∧ IsCompact (f ⁻¹' basic x) :=
  let _rK := rzTopology (K := K)
  ⟨fun h x => ⟨(isOpen_basic x).preimage h.continuous,
      h.isCompact_preimage_of_isOpen (isOpen_basic x) (isCompact_basic x)⟩,
    fun h => isSpectralMap_of_subbasis subbasis (forall_mem_range.mpr h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_eq (S : Set K) : overField S = ⋂ x ∈ S, basic x :=
  ext fun _ => by rw [mem_iInter₂]; exact Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPatchClosed_over (S : Set K) :
    let _rK := rzTopology (K := K)
    IsPatchClosed (overField S) := by
  intro _rK
  rw [over_eq]
  exact isPatchClosed_iInter fun x => isPatchClosed_iInter fun _ => isPatchClosed_basic x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem overSpectral (S : Set K) :
    let _rK := rzTopology (K := K)
    SpectralSpace (overField S) :=
  let _rK := rzTopology (K := K)
  let _aux0 := rzSpectral (K := K)
  (isPatchClosed_over S).spectralSpace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCompact_over (S : Set K) :
    let _rK := rzTopology (K := K)
    IsCompact (overField S) :=
  let _rK := rzTopology (K := K)
  let _aux0 := rzSpectral (K := K)
  (isPatchClosed_over S).isCompact
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isOpen_over {S : Set K} (hS : S.Finite) :
    let _rK := rzTopology (K := K)
    IsOpen (overField S) := by
  intro _rK
  rw [over_eq]
  exact hS.isOpen_biInter fun x _ => isOpen_basic x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_empty : overField (∅ : Set K) = univ :=
  ext fun _ => iff_of_true (empty_subset _) trivial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_singleton (x : K) : overField {x} = basic x :=
  ext fun _ => singleton_subset_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_union (S T : Set K) : overField (S ∪ T) = overField S ∩ overField T :=
  ext fun _ => union_subset_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_insert (x : K) (S : Set K) : overField (insert x S) = basic x ∩ overField S :=
  ext fun _ => insert_subset_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_anti : Antitone (overField (K := K)) :=
  fun _ _ h _ hv => subset_trans h hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_stableUnderGeneralization (S : Set K) :
    let _rK := rzTopology (K := K)
    StableUnderGeneralization (overField S) :=
  let _rK := rzTopology (K := K)
  fun _ _ h hv _ hx => specializes_iff.mp h (hv hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basis :
    let _rK := rzTopology (K := K)
    IsTopologicalBasis (overField '' {S : Set K | S.Finite}) := by
  intro _rK
  refine (isTopologicalBasis_of_subbasis (subbasis (K := K))).of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨_, h, rfl⟩; exact isOpen_over h
  · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    rw [← image_univ] at hf'
    obtain ⟨S, -, hS, rfl⟩ := hf.exists_subset_finite_image_eq hf'
    exact ⟨S, hS, (over_eq S).trans (sInter_image _ _).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasBasis_nhds (v : RZ K) :
    let _rK := rzTopology (K := K)
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v ∈ overField S) overField := by
  intro _rK
  refine hasBasis_iff.mpr fun t => ?_
  rw [basis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hv, h⟩; exact ⟨S, ⟨hS, hv⟩, h⟩
  · rintro ⟨S, ⟨hS, hv⟩, h⟩; exact ⟨_, ⟨S, hS, rfl⟩, hv, h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasBasis_nhds_sub {U : Set (RZ K)} (v : U) :
    let _rK := rzTopology (K := K)
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v.1 ∈ overField S) (fun S => Subtype.val ⁻¹' overField S) := by
  intro _rK
  rw [nhds_subtype]
  exact (hasBasis_nhds _).comap _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def generic : RZ K := ⟨⊤⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generic_spec (v : RZ K) :
    let _rK := rzTopology (K := K)
    generic ⤳ v :=
  let _rK := rzTopology (K := K)
  specializes_iff.mpr (show _ ≤ ⊤ from le_top)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rzIrreducible :
    let _rK := rzTopology (K := K)
    IrreducibleSpace (RZ K) :=
  let _rK := rzTopology (K := K)
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (generic_spec v) (mem_univ v)).isIrreducible
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def genericOver (S : Set K) : overField S := ⟨generic, fun _ _ => trivial⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem genericOver_spec {S : Set K} (v : overField S) :
    let _rK := rzTopology (K := K)
    genericOver S ⤳ v :=
  let _rK := rzTopology (K := K)
  IsInducing.subtypeVal.specializes_iff.mp (generic_spec v.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem overIrreducible (S : Set K) :
    let _rK := rzTopology (K := K)
    IrreducibleSpace (overField S) :=
  let _rK := rzTopology (K := K)
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (genericOver_spec v) (mem_univ v)).isIrreducible
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def restrict (f : K →+* L) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    C(RZ L, RZ K) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  { toFun v := ⟨v.1.comap f⟩
    continuous_toFun := continuous_iff.mpr (fun x => isOpen_basic (f x)) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_ring (f : K →+* L) (v : RZ L) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    (restrict f v).1 = v.1.comap f :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_id :
    let _rK := rzTopology (K := K)
    restrict (RingHom.id K) = ContinuousMap.id (RZ K) :=
  let _rK := rzTopology (K := K)
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_comp (f : K →+* L) (g : L →+* M) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    let _rM := rzTopology (K := M)
    restrict (g.comp f) = (restrict f).comp (restrict g) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  let _rM := rzTopology (K := M)
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_preimage_basic (f : K →+* L) (x : K) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    restrict f ⁻¹' basic x = basic (f x) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_preimage_over (f : K →+* L) (S : Set K) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    restrict f ⁻¹' overField S = overField (f '' S) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  Set.ext fun _ => by
    rw [mem_preimage, mem_over, mem_over, image_subset_iff]
    exact Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSpectralMap_restrict (f : K →+* L) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    IsSpectralMap (restrict f) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  let _aux0 := rzSpectral (K := L)
  isSpectralMap_iff.mpr fun x => ⟨isOpen_basic (f x), isCompact_basic (f x)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    C(overField T, overField S) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  { toFun v := ⟨restrict f v.1, fun _ hx => v.2 (h hx)⟩
    continuous_toFun := ((restrict f).continuous.comp continuous_subtype_val).subtype_mk _ }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_val {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T)
    (v : overField T) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    (map f h v).1 = restrict f v.1 :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSpectralMap_map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    IsSpectralMap (map f h) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  let _aux0 := rzSpectral (K := K)
  let _aux1 := rzSpectral (K := L)
  isSpectralMap_of_comp .subtypeVal
    ((isSpectralMap_restrict f).comp (isPatchClosed_over T).isSpectralMap)
section
open ValuationSubring
variable {A : ValuationSubring K} {B : ValuationSubring L}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 1 4
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valuationMapLocal (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_surjective (f : K →+* L) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    Function.Surjective (restrict f) :=
  let _rK := rzTopology (K := K)
  let _rL := rzTopology (K := L)
  fun v =>
  let ⟨W, h⟩ := exists_extension f v.1
  ⟨⟨W⟩, equiv.injective h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_surjective (f : K →+* L) (S : Set K) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    Function.Surjective (map f (mapsTo_image f S)) := by
  intro _rK _rL
  intro v
  obtain ⟨w, hw⟩ := restrict_surjective f v.1
  have : w ∈ overField (f '' S) := by
    rw [← restrict_preimage_over, mem_preimage, hw]
    exact v.2
  exact ⟨⟨w, this⟩, Subtype.ext hw⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def regular (U : Set (RZ K)) : Subring K := {
  carrier := {x | ∀ v ∈ U, x ∈ v.1}
  zero_mem' v _ := v.1.zero_mem
  one_mem' v _ := v.1.one_mem
  , add_mem' ha hb v hv := v.1.add_mem _ _ (ha v hv) (hb v hv)
  neg_mem' ha v hv := v.1.neg_mem _ (ha v hv)
  mul_mem' ha hb v hv := v.1.mul_mem _ _ (ha v hv) (hb v hv) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_regular {U : Set (RZ K)} {x : K} :
    x ∈ regular U ↔ ∀ v ∈ U, x ∈ v.1 := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_anti : Antitone (regular (K := K)) :=
  fun _ _ h _ hx v hv => hx v (h hv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_regular {U : Set (RZ K)} {S : Set K} :
    U ⊆ overField S ↔ S ⊆ regular U :=
  ⟨fun h _ hx _ hv => h hv hx, fun h _ hv _ hx => h hx _ hv⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_regular_over (S : Set K) : S ⊆ regular (overField S) :=
  over_regular.mp subset_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_regular_over (S : Set K) : overField (regular (overField S) : Set K) = overField S :=
  (over_anti (subset_regular_over S)).antisymm (over_regular.mpr subset_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem over_closure (S : Set K) :
    overField (Subring.closure S : Set K) = overField S :=
  Set.ext fun v => Subring.closure_le (t := v.1.toSubring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_over_eq (S : Set K) :
    regular (overField S) = (integralClosure (Subring.closure S) K).toSubring := by
  rw [← iInf_valuationSubring_superset]
  refine SetLike.ext fun x => ?_
  rw [mem_regular, Subring.mem_iInf]
  exact ⟨fun h v => h ⟨v.1⟩ v.2, fun h v hv => h ⟨v.1, hv⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_regular_over {S : Set K} {x : K} :
    x ∈ regular (overField S) ↔ IsIntegral (Subring.closure S) x := by
  rw [regular_over_eq]
  exact mem_integralClosure_iff _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_regular_over_subring {S : Subring K} {x : K} :
    x ∈ regular (overField (S : Set K)) ↔ IsIntegral S x := by
  rw [mem_regular_over, Subring.closure_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_over_valuation (V : ValuationSubring K) :
    regular (overField (V : Set K)) = V.toSubring :=
  le_antisymm (fun _ hx => hx ⟨V⟩ (fun _ h => h)) (subset_regular_over (V : Set K))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_restrict (f : K →+* L) (U : Set (RZ L)) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    regular (restrict f '' U) = (regular U).comap f := by
  intro _rK _rL
  refine SetLike.ext fun x => ?_
  rw [mem_regular, forall_mem_image]
  exact Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_restrict_over (f : K →+* L) (S : Set K) :
    let _rK := rzTopology (K := K)
    let _rL := rzTopology (K := L)
    regular (overField S) = (regular (overField (f '' S))).comap f := by
  intro _rK _rL
  rw [← regular_restrict, ← restrict_preimage_over,
    image_preimage_eq _ (restrict_surjective f)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext {v w : RZ K} (h : v.ring = w.ring) : v = w :=
  equiv.injective h
end RZ
end OAI.NumberTheory.Transcendence
end
end
end Source537
end Port322
namespace Port322
section Source513
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Coord (ι ν : Type*) := (ι × ι) ⊕ ν
variable {ι ν : Type*}
section Coordinates
variable {R : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def block (x : Coord ι ν → R) : Matrix ι ι R :=
  .of fun i j => x (.inl (i, j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def glueCoords (m : Matrix ι ι R) (z : ν → R) : Coord ι ν → R :=
  Sum.elim (fun ij => m ij.1 ij.2) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_glueCoords (m : Matrix ι ι R) (z : ν → R) :
    block (glueCoords m z) = m := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem glueCoords_inl (m : Matrix ι ι R) (z : ν → R) (ij : ι × ι) :
    glueCoords m z (.inl ij) = m ij.1 ij.2 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem glueCoords_inr (m : Matrix ι ι R) (z : ν → R) (j : ν) :
    glueCoords m z (.inr j) = z j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_ext {x y : Coord ι ν → R}
    (h : block x = block y) (h' : ∀ j, x (.inr j) = y (.inr j)) : x = y := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · exact congrArg (fun m => m i j) h
  · exact h' j
variable [CommRing R] [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def translate (x : Coord ι ν → R) (g : Matrix ι ι R) : Coord ι ν → R :=
  glueCoords (block x * g) (x ∘ Sum.inr)
variable (x : Coord ι ν → R) (g : Matrix ι ι R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_translate : block (translate x g) = block x * g := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_inr (j : ν) : translate x g (.inr j) = x (.inr j) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_inl (i j : ι) :
    translate x g (.inl (i,j)) = ∑ k, x (.inl (i,k)) * g k j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_mul (g' : Matrix ι ι R) :
    translate x (g * g') = translate (translate x g) g' := by
  apply coord_ext
  · rw [block_translate, block_translate, block_translate, Matrix.mul_assoc]
  · exact fun _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_one [DecidableEq ι] : translate x 1 = x := by
  apply coord_ext
  · rw [block_translate, mul_one]
  · exact fun _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_translate {R' F : Type*} [CommRing R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) :
    f ∘ translate x g = translate (f ∘ x) (g.map f) := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · simp only [Function.comp_apply, translate_inl, map_sum, map_mul, Matrix.map_apply]
  · rfl
end Coordinates
section Frame
variable {R : Type*} [CommRing R] {e : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bFrame (i₀ : Fin e) (c : Matrix (Fin e) (Fin e) R) :
    Matrix (Fin e ⊕ Fin e) (Fin (2 * e)) R :=
  Matrix.of fun i a =>
    Sum.elim (fun j => (c ^ a.val) j i₀)
      (fun j => -(a.val : R) * (c ^ a.val) j i₀) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bFrame_map {R' : Type*} [CommRing R'] (i₀ : Fin e)
    (c : Matrix (Fin e) (Fin e) R) (f : R →+* R') :
    bFrame i₀ (c.map f) = (bFrame i₀ c).map f := by
  ext (i|i) a <;> simp [bFrame, ← Matrix.map_pow]
end Frame
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev argField (x : Coord ι ν → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Witness {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
    (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  w : ℂ
  e : ℕ
  d : MvPolynomial (Coord ι ν) ℤ
  u : Fin e → MvPolynomial (Coord ι ν) ℤ
  c : Matrix (Fin e) (Fin e) (MvPolynomial (Coord ι ν) ℤ)
  indep : AlgebraicIndependent ℚ x
  y_ne : y ≠ 0
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w_eq : w = D y / y
  e_pos : 0 < e
  d_ne : aeval x d ≠ 0
  linearIndependent : LinearIndependent (argField x) (fun i : Fin e => w ^ i.val)
  w_pow : aeval x d * w ^ e = ∑ i, aeval x (u i) * w ^ i.val
  y_mul (j : Fin e) :
    aeval x d * y * w ^ j.val = ∑ i, aeval x (c i j) * w ^ i.val
  moves : ∃ i, ∃ g ∈ G,
    aeval x (u i) * aeval (translate x g.val) d ≠
    aeval (translate x g.val) (u i) * aeval x d
  det_ne : c.det ≠ 0
  frame : Function.Bijective (bFrame ⟨0, e_pos⟩ (c.map (aeval x))).mulVec
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
end Source513
section Source514
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix
variable {ι ν : Type} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def act {R : Type} [CommRing R] (a x : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block a * block x)
    (fun j => a (.inr j) * x (.inr j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem act_inl {R : Type} [CommRing R] (a x : Coord ι ν → R) (i j : ι) :
    act a x (.inl (i,j)) = ∑ k, a (.inl (i,k)) * x (.inl (k,j)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem act_inr {R : Type} [CommRing R] (a x : Coord ι ν → R) (j : ν) :
    act a x (.inr j) = a (.inr j) * x (.inr j) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem act_equivariance {R : Type} [CommRing R] (a x : Coord ι ν → R) (g : Matrix ι ι R) :
    act a (translate x g) = translate (act a x) g := by
  apply coord_ext
  · exact (Matrix.mul_assoc _ _ _).symm
  · exact fun _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem act_add {R : Type} [CommRing R] (a b x : Coord ι ν → R) :
    act (a+b) x = act a x + act b x := by
  apply coord_ext
  · exact Matrix.add_mul (block a) (block b) (block x)
  · intro j
    exact add_mul _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem act_smul {R : Type} [CommRing R] (t : R) (a x : Coord ι ν → R) :
    act (t • a) x = t • act a x := by
  apply coord_ext
  · exact Matrix.smul_mul t (block a) (block x)
  · intro j
    exact mul_assoc _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def actMatrix [DecidableEq ι] [DecidableEq ν] (a : Coord ι ν → ℤ) :
    Matrix (Coord ι ν) (Coord ι ν) ℤ :=
  .of fun
    | .inl (i,j), .inl (k,l) => if j = l then a (.inl (i,k)) else 0
    | .inr j, .inr l => if j = l then a (.inr j) else 0
    | _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem actMatrix_mul [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {R : Type} [CommRing R] (a : Coord ι ν → ℤ) (x : Coord ι ν → R) :
    ((actMatrix a).map (Int.castRingHom R)).mulVec x = act (fun i => ↑(a i)) x := by
  funext i
  rcases i with (⟨i,j⟩ | i)
  · simp [act_inl, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [act_inr, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      apply_ite, ite_mul]
variable (x : Coord ι ν → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def good : AddSubmonoid (Derivation ℚ ℂ ℂ) := {
  carrier := {D | ∃ a : Coord ι ν → ℤ, ∀ i, D (x i) = act (fun k => ↑(a k)) x i}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rintro (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
  , add_mem' := by
    rintro D E ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun i => ?_⟩
    rw [Derivation.add_apply, ha, hb, ← Pi.add_apply, ← act_add]
    simp only [Pi.add_apply, Int.cast_add, Pi.add_def] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem act_zero {R : Type} [CommRing R] (x : Coord ι ν → R) : act 0 x = 0 := by
  funext i
  rcases i with (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
variable {x}
variable [DecidableEq ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem act_surj (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (z : Coord ι ν → ℂ) :
    ∃ a, act a x = z := by
  refine ⟨glueCoords (block z * (hx'.unit⁻¹).val)
    (fun j => z (.inr j) / x (.inr j)), ?_⟩
  apply coord_ext
  · change block z * (hx'.unit⁻¹).val * hx'.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  · intro j
    exact div_mul_cancel₀ _ (hx.ne_zero _)
variable [Fintype ν]
open FieldDerivation in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_good (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {t : ℂ} (ht : t ∉ qbar) :
    ∃ D ∈ good x, D t ≠ 0 := by
  classical
  by_contra! h
  have span (a : Coord ι ν → ℂ) :
      ∃ D : Derivation ℚ ℂ ℂ, (∀ i, D (x i) = act a x i) ∧ D t = 0 := by
    induction a using Pi.single_induction with
    | zero => exact ⟨0, by simp [act_zero], rfl⟩
    | add a b ha hb =>
      obtain ⟨D, hD, hDt⟩ := ha
      obtain ⟨E, hE, hEt⟩ := hb
      exact ⟨D + E, by simp [hD, hE, act_add], by simp [hDt, hEt]⟩
    | single i m =>
      let b : Coord ι ν → ℤ := Pi.single i 1
      let c : Coord ι ν → ℂ := fun k => ↑(b k)
      obtain ⟨D, hD⟩ := derivation_of_independent hx (act c x)
      have hz := h D ⟨b, hD⟩
      rw [show Pi.single i m = m • c by
        funext j
        by_cases i = j
        · subst j; simp [c, b]
        · simp [c, b, Ne.symm ‹i ≠ j›]]
      rw [act_smul]
      exact ⟨m • D, by simp [hD], by simp [hz]⟩
  apply ht
  rw [mem_algebraicClosure_iff]
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  obtain ⟨a, ha⟩ := act_surj hx hx' (D ∘ x)
  obtain ⟨E, hE, hEt⟩ := span a
  have hgood : D - E ∈ good x := by
    refine ⟨0, fun i => ?_⟩
    rw [Derivation.sub_apply, hE, ha]
    simp
    exact congrFun (act_zero x).symm i
  simpa [hEt] using h _ hgood
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_good_fin (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ t ∈ s, t ∉ qbar) :
    ∃ D ∈ good x, ∀ t ∈ s, D t ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert t s _ hs ih =>
    obtain ⟨D, hD, hDs⟩ := ih fun z hz => hs' z (.inr hz)
    by_cases h : D t = 0
    · obtain ⟨E, hE, hEt⟩ := exists_good hx hx' (hs' t (.inl rfl))
      obtain ⟨n, hn⟩ :=
        ((hs.image (fun z => -E z / D z)).preimage Nat.cast_injective.injOn).exists_notMem
      refine ⟨n • D + E, add_mem ((good x).nsmul_mem hD n) hE, ?_⟩
      rintro z (rfl | hz)
      · simpa [h] using hEt
      · rw [Derivation.add_apply, Derivation.smul_apply, nsmul_eq_mul]
        intro he
        apply hn
        exact ⟨z, hz, (div_eq_iff (hDs z hz)).mpr (eq_neg_of_add_eq_zero_left he).symm⟩
    · exact ⟨D, hD, Set.forall_mem_insert.mpr ⟨h, hDs⟩⟩
omit [Fintype ν] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem algEquiv_act (a : Coord ι ν → ℤ) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    τ ∘ act (fun k => ↑(a k)) x = act (fun k => ↑(a k)) (τ ∘ x) := by
  funext k
  rcases k with (⟨i,j⟩ | j) <;> simp [act_inl, act_inr]
omit [Fintype ν] [DecidableEq ι] in
open FieldDerivation in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem good_intertwine {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {g : Matrix ι ι ℂ}
    (hg : ∀ i j, g i j ∈ qbar) (hτ : τ ∘ x = translate x g)
    {t : ℂ} (ht : IsAlgebraic (argField x) t) :
    τ (D t) = D (τ t) := by
  obtain ⟨a, ha⟩ := hD
  apply deriv_intertwine_of_isAlgebraic_adjoin τ ht
  rintro _ ⟨k, rfl⟩
  rw [ha, ← Function.comp_apply (f := τ), ← Function.comp_apply (f := τ),
    algEquiv_act, hτ, act_equivariance]
  have hgd (i j) := deriv_zero_of_isAlgebraic D (mem_algebraicClosure_iff.mp (hg i j))
  rcases k with (⟨i,j⟩ | j)
  · simp only [translate_inl, map_sum, D.leibniz, hgd, mul_zero, zero_add, smul_eq_mul, ha]
    simp [mul_comm]
  · rw [translate_inr, translate_inr, ha]
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SameLine (a b : ℂ) : Prop :=
  ∃ c ∈ qbar, c ≠ 0 ∧ a = c * b
namespace SameLine
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl (a : ℂ) : SameLine a a :=
  ⟨1, one_mem _, one_ne_zero, (one_mul _).symm⟩
variable {a b d : ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm (h : SameLine a b) : SameLine b a := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  exact ⟨c⁻¹, inv_mem hc, inv_ne_zero hc', (inv_mul_cancel_left₀ hc' _).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans (h : SameLine a b) (h' : SameLine b d) : SameLine a d := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', (mul_assoc ..).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ne (h : SameLine a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨c, _, hc, rfl⟩ := h
  exact mul_ne_zero hc hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem div_mem (h : SameLine a b) : a / b ∈ qbar := by
  obtain ⟨c, hc, _, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  rwa [mul_div_cancel_right₀ _ hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_div_mem (ha : a ≠ 0) (hb : b ≠ 0) (h : a / b ∈ qbar) : SameLine a b :=
  ⟨_, h, div_ne_zero ha hb, (div_mul_cancel₀ _ hb).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map (h : SameLine a b)
    {K : Type*} [Field K] [Algebra K ℂ] (τ : ℂ ≃ₐ[K] ℂ) :
    SameLine (τ a) (τ b) := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  refine ⟨τ c, ?_, (map_ne_zero τ).mpr hc', map_mul τ c b⟩
  rw [mem_algebraicClosure_iff] at hc ⊢
  exact hc.algHom (⟨τ.toRingEquiv.toRingHom, RingHom.map_rat_algebraMap _⟩ : ℂ →ₐ[ℚ] ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_pow {n : ℕ} (hn : 0 < n) (h : SameLine (a ^ n) (b ^ n)) :
    SameLine a b := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      by_contra hne
      exact h.symm.ne (pow_ne_zero _ hne) (by rw [hb, zero_pow hn.ne'])
    rw [ha, hb]
    exact refl _
  have ha : a ≠ 0 := fun e => h.ne (pow_ne_zero _ hb) (by rw [e, zero_pow hn.ne'])
  apply of_div_mem ha hb
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow hn
  rw [div_pow]
  exact mem_algebraicClosure_iff.mp h.div_mem
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul {a' b' : ℂ} (h : SameLine a b) (h' : SameLine a' b') :
    SameLine (a * a') (b * b') := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', mul_mul_mul_comm ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, SameLine (f i) (g i)) :
    SameLine (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_of_add_one (τ : ℂ ≃ₐ[qbar] ℂ) (h : SameLine (τ a) a)
    (h' : SameLine (τ (a+1)) (a+1)) : τ a = a := by
  obtain ⟨c, hc, _, hc'⟩ := h
  obtain ⟨e, he, _, he'⟩ := h'
  rw [map_add, map_one, hc', mul_add, mul_one] at he'
  by_cases hce : c = e
  · subst e
    rw [hc', ← add_left_cancel he', one_mul]
  have ha : a = (e-1) / (c-e) := by
    apply (eq_div_iff (sub_ne_zero.mpr hce)).mpr
    linear_combination he'
  have hqa : a ∈ qbar := ha.symm ▸ qbar.div_mem (sub_mem he (one_mem _)) (sub_mem hc he)
  exact τ.commutes ⟨a, hqa⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_apply {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    (h : SameLine (τ a) a) (n : ℕ) :
    SameLine ((τ ^ n) a) a := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact refl _
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact (ih.map τ).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_apply_of_dvd {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    {n m : ℕ} (h : SameLine ((τ ^ n) a) a) (hn : n ∣ m) :
    SameLine ((τ ^ m) a) a := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul]
  exact h.pow_apply _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_apply_of_representatives {K : Type*} [Field K] [Algebra K ℂ]
    (τ : ℂ ≃ₐ[K] ℂ) {e : ℕ} (z : Fin e → ℂ)
    (h : ∀ i : ℕ, ∃ j, SameLine ((τ ^ i) a) (z j)) :
    SameLine ((τ ^ e.factorial) a) a := by
  have h' : ∀ i : Fin (e+1), ∃ j, SameLine ((τ ^ i.val) a) (z j) := fun i => h _
  choose f hf using h'
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (e+1), i.val < j.val ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hlt, he.symm⟩
  have hi := hf i
  rw [he] at hi
  have hji := (hf j).trans hi.symm
  have hpow : τ ^ j.val = τ ^ i.val * τ ^ (j.val - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [hpow, AlgEquiv.mul_apply] at hji
  have hd := hji.map (τ ^ i.val).symm
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd
  exact hd.pow_apply_of_dvd (Nat.dvd_factorial (by omega) (by omega))
end SameLine
variable {K : Type*} [Field K] [Algebra K ℂ] {y : ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_orbit (hy : IsAlgebraic K y) :
    (Set.range fun τ : ℂ ≃ₐ[K] ℂ => τ y).Finite := by
  obtain ⟨p, hp, hp'⟩ := hy
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨τ, rfl⟩
  rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, hp', map_zero]
  exact ⟨hp, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem enum_orbit (hy : IsAlgebraic K y) :
    ∃ (e : ℕ), 0 < e ∧ ∃ z : Fin e → ℂ, Function.Injective z ∧
        Set.range z = Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y) := by
  let s := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let : Fintype s := (finite_orbit hy).fintype
  have : Nonempty s := ⟨⟨y, 1, rfl⟩⟩
  let r := (Fintype.equivFin s).symm
  exact ⟨_, Fintype.card_pos, Subtype.val ∘ r, Subtype.val_injective.comp r.injective,
    show Set.range (Subtype.val ∘ r) = s by
      rw [Set.range_comp, r.surjective.range_eq, Set.image_univ, Subtype.range_val]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem SameLine.transfer {a : ℂ} {n : ℕ} (h : SameLine a (y ^ n)) (hn : 0 < n)
    (τ : ℂ ≃ₐ[K] ℂ) (hτ : SameLine (τ a) a) : SameLine (τ y) y := by
  apply of_pow hn
  rw [← map_pow]
  exact (h.symm.map τ).trans (hτ.trans h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_normalized (hy : IsAlgebraic K y) :
    ∃ a : ℂ, IsAlgebraic K a ∧ (∃ n : ℕ, 0 < n ∧ SameLine a (y ^ n)) ∧
      ∀ τ σ : ℂ ≃ₐ[K] ℂ, SameLine (τ a) (σ a) → τ a = σ a := by
  let r := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let H : {t ∈ r | SameLine t y}.Finite :=
    (finite_orbit hy).subset (fun _ ht => ht.1)
  let s := H.toFinset
  let a := ∏ t ∈ s, t
  have mem (t : ℂ) : t ∈ s ↔ t ∈ r ∧ SameLine t y := H.mem_toFinset
  have pos : 0 < s.card := Finset.card_pos.mpr
    ⟨y, (mem y).mpr ⟨⟨1, rfl⟩, .refl _⟩⟩
  have line : SameLine a (y ^ s.card) := by
    rw [← Finset.prod_const]
    exact .prod fun t ht => ((mem t).mp ht).2
  refine ⟨a, ?_, ⟨_, pos, line⟩, ?_⟩
  · rw [← mem_algebraicClosure_iff]
    apply prod_mem
    intro t ht
    obtain ⟨τ, rfl⟩ := ((mem t).mp ht).1
    exact mem_algebraicClosure_iff.mpr (hy.algHom τ.toAlgHom)
  · have perm (ρ : ℂ ≃ₐ[K] ℂ) (h : SameLine (ρ y) y) (t : ℂ) (ht : t ∈ s) :
        ρ t ∈ s := by
      obtain ⟨⟨σ, rfl⟩, ht'⟩ := (mem t).mp ht
      exact (mem _).mpr ⟨⟨ρ * σ, rfl⟩, (ht'.map ρ).trans h⟩
    intro τ σ h
    let ρ := σ.symm * τ
    have hρ : SameLine (ρ y) y := line.transfer pos ρ <| by
      have h' := h.map σ.symm
      rw [AlgEquiv.symm_apply_apply] at h'
      exact h'
    have hρ' := hρ.symm.map ρ.symm
    rw [AlgEquiv.symm_apply_apply] at hρ'
    apply σ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change ρ a = a
    unfold a
    rw [map_prod]
    exact Finset.prod_bij' (fun t _ => ρ t) (fun t _ => ρ.symm t)
      (perm ρ hρ) (perm ρ.symm hρ')
      (fun _ _ => ρ.symm_apply_apply _) (fun _ _ => ρ.apply_symm_apply _) (fun _ _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Seed (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w : ℂ
  w_eq : w = D y / y
  e : ℕ
  pos : 0 < e
  Y : Fin e → ℂ
  W : Fin e → ℂ
  injY : Function.Injective Y
  injW : Function.Injective W
  orbit : Set.range (fun i => (Y i, W i)) =
    Set.range (fun τ : ℂ ≃ₐ[argField x] ℂ => (τ y, τ w))
  moving : ∃ g ∈ G, ∃ σ : ℂ ≃ₐ[qbar] ℂ,
    σ ∘ x = translate x g.val ∧ σ w ∉ Set.range W
end
variable {G : Subgroup (GL ι ℂ)} {y : ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_good_log (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ a ∈ s, a ≠ 0) :
    ∃ D ∈ good x, ∀ a ∈ s, ∀ b ∈ s, D a / a = D b / b → SameLine a b := by
  let rs := Set.image2 (· / ·) s s \ (qbar : Set ℂ)
  have hrs : rs.Finite := (hs.image2 _ hs).sdiff
  obtain ⟨D, hD, hd⟩ := exists_good_fin hx hx' hrs fun _ ht => ht.2
  refine ⟨D, hD, fun a ha b hb h => ?_⟩
  have hz : D (a / b) = 0 := by
    have hcross := (div_eq_div_iff (hs' a ha) (hs' b hb)).mp h
    rw [D.leibniz_div, smul_eq_mul b, mul_comm b, hcross,
      smul_eq_mul a, mul_comm a, sub_self, smul_zero]
  apply SameLine.of_div_mem (hs' a ha) (hs' b hb)
  exact not_not.mp fun hno => hd _ ⟨⟨a, ha, b, hb, rfl⟩, hno⟩ hz
omit [Fintype ν] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem good_intertwine_orbit {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    (hy : IsAlgebraic (argField x) y) (τ : ℂ ≃ₐ[argField x] ℂ) :
    τ (D y / y) = D (τ y) / τ y := by
  rw [map_div₀]
  congr 1
  refine good_intertwine hD (τ := τ.restrictScalars ℚ) (g := 1) ?_ ?_ hy
  · intro i j; rw [Matrix.one_apply]; split <;> simp
  · rw [translate_one]
    funext k
    exact τ.commutes ⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem seed_of_line_motion (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y) (hy0 : y ≠ 0)
    (hsep : ∀ τ σ : ℂ ≃ₐ[argField x] ℂ, SameLine (τ y) (σ y) → τ y = σ y)
    (g : GL ι ℂ) (hg : g ∈ G) (hg' : ∀ i j, g i j ∈ qbar)
    (σ : ℂ ≃ₐ[qbar] ℂ) (hσ : σ ∘ x = translate x g.val)
    (hmove : ∀ τ : ℂ ≃ₐ[argField x] ℂ, ¬ SameLine (σ y) (τ y)) :
    Nonempty (Seed G x y) := by
  classical
  let s := insert (σ y) (Set.range fun τ : ℂ ≃ₐ[argField x] ℂ => τ y)
  have hs0 : ∀ a ∈ s, a ≠ 0 := by
    rintro _ (rfl | ⟨τ, rfl⟩) <;> exact (map_ne_zero _).mpr hy0
  obtain ⟨D, hD, hd⟩ := exists_good_log hx hx' ((finite_orbit hy).insert _) hs0
  obtain ⟨e, he, Y, hY, horbit⟩ := enum_orbit hy
  have witness (i) : ∃ τ : ℂ ≃ₐ[argField x] ℂ, τ y = Y i :=
    horbit.subset (Set.mem_range_self i)
  obtain ⟨a, ha⟩ := hD
  have hD : D ∈ good x := ⟨a, ha⟩
  refine ⟨{
    D := D, L := actMatrix a,
    D_x := by rw [actMatrix_mul]; exact funext ha,
    equivariance := by
      intro R _ x' g'
      rw [actMatrix_mul, actMatrix_mul, act_equivariance],
    w := D y / y, w_eq := rfl, e := e, pos := he, Y := Y, W := fun i => D (Y i) / Y i,
    injY := hY, injW := ?_, orbit := ?_, moving := ⟨g, hg, σ, hσ, ?_⟩ }⟩
  · intro i j h
    apply hY
    obtain ⟨τ, ht⟩ := witness i
    obtain ⟨ρ, hr⟩ := witness j
    change D (Y i) / Y i = D (Y j) / Y j at h
    rw [← ht, ← hr] at h ⊢
    exact hsep τ ρ <| hd _ (.inr ⟨τ, rfl⟩) _ (.inr ⟨ρ, rfl⟩) h
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      obtain ⟨τ, ht⟩ := witness i
      exact ⟨τ, by dsimp only; rw [good_intertwine_orbit hD hy, ht]⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨i, hi⟩ := show τ y ∈ Set.range Y from horbit.symm ▸ Set.mem_range_self τ
      exact ⟨i, by dsimp only; rw [good_intertwine_orbit hD hy, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨τ, ht⟩ := witness i
    apply hmove τ
    apply hd _ (.inl rfl) _ (.inr ⟨τ, rfl⟩)
    have hint : σ (D y) = D (σ y) :=
      good_intertwine hD (τ := σ.restrictScalars ℚ) hg' hσ hy
    dsimp only at hi ⊢
    rw [ht, hi, map_div₀, hint]
omit [Fintype ν] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_translate
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ qbar)
    {σ : ℂ ≃ₐ[qbar] ℂ} (hσ : σ ∘ x = translate x g.val)
    (k : ℕ) :
    (σ ^ k) ∘ x = translate x (g ^ k).val ∧ ∀ i j, (g ^ k) i j ∈ qbar := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one, translate_one]
    refine ⟨rfl, fun i j => ?_⟩
    change (1 : Matrix ι ι ℂ) i j ∈ qbar
    rw [Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, translate_mul]
    constructor
    · change (σ ^ k) ∘ σ ∘ x = _
      have hm : g.val.map (σ ^ k) = g.val :=
        Matrix.ext fun i j => (σ ^ k).commutes ⟨_, hg i j⟩
      rw [hσ, map_translate, ih.1, hm]
    · intro i j
      exact sum_mem fun a _ => mul_mem (ih.2 i a) (hg a j)
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem period_of_no_seed (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y)
    (h : ∀ (m : ℕ), 0 < m → ∀ a : ℂ, a ≠ 0 → SameLine a (y ^ m) → Seed G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∀ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x g.val → SameLine ((σ ^ n) y) y := by
  by_cases hy0 : y = 0
  · subst y
    refine ⟨1, by decide, fun _ _ _ _ _ => ?_⟩
    rw [map_zero]
    exact .refl _
  obtain ⟨a, ha, ⟨m, hm, hm'⟩, hsep⟩ := exists_normalized hy
  have ha0 := hm'.ne (pow_ne_zero _ hy0)
  obtain ⟨e, _, Y, _, hY⟩ := enum_orbit ha
  refine ⟨e.factorial, Nat.factorial_pos _, fun g hg hg' σ hσ => ?_⟩
  apply hm'.transfer hm
  apply SameLine.pow_apply_of_representatives σ Y
  intro k
  obtain ⟨hσk, hgk⟩ := pow_translate hg' hσ k
  by_contra! hk
  have hs : Nonempty (Seed G x a) := by
    apply seed_of_line_motion hx hx' ha ha0 hsep (g ^ k) (G.pow_mem hg k) hgk (σ ^ k) hσk
    intro τ
    obtain ⟨i, hi⟩ := show τ a ∈ Set.range Y from hY.symm ▸ Set.mem_range_self τ
    rw [← hi]
    exact hk i
  exact h m hm a ha0 hm' hs.some
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end Source514
section Source516
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def matrixField (p : GL n Ω) : IntermediateField K Ω :=
  IntermediateField.adjoin K (Set.range (fun ij : n × n => p ij.1 ij.2))
variable {K} {p q : GL n Ω} {F : IntermediateField K Ω}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrixField_le_iff : matrixField K p ≤ F ↔ ∀ i j, p i j ∈ F := by
  simp [matrixField, IntermediateField.adjoin_le_iff, Set.range_subset_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrixField_mem (K : Type*) [Field K] [Algebra K Ω] (p : GL n Ω) (i j : n) :
    p i j ∈ matrixField K p :=
  matrixField_le_iff.mp le_rfl i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrixField_le_iff_mem_range : matrixField K p ≤ F ↔
    p ∈ (GeneralLinearGroup.map F.val.toRingHom).range := by
  rw [matrixField_le_iff]
  constructor
  · intro hp
    let u : Matrix n n F := of (fun i j => ⟨p i j, hp i j⟩)
    have iu : IsUnit u := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      suffices F.val.toRingHom u.det ≠ 0 from ne_zero_of_map this
      rw [RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit).ne_zero
    exact ⟨iu.unit, Units.ext rfl⟩
  · rintro ⟨u, rfl⟩ i j
    exact (u i j).prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrixField_mul_le (hp : matrixField K p ≤ F) (hq : matrixField K q ≤ F) :
    matrixField K (p*q) ≤ F := by
  rw [matrixField_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrixField_inv :
    matrixField K p⁻¹ = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [matrixField_le_iff_mem_range, matrixField_le_iff_mem_range]
  exact Subgroup.inv_mem_iff _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrixField_map {Ω' : Type*} [Field Ω'] [Algebra K Ω']
    (f : Ω →ₐ[K] Ω') (p : GL n Ω) :
    matrixField K (GeneralLinearGroup.map f.toRingHom p) = (matrixField K p).map f := by
  unfold matrixField
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rfl
end OAI.NumberTheory.Transcendence.Groups
end
end Source516
section Source517
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Function
section confluent
open Polynomial
variable {e : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem double_root_vanish {p : ℂ[X]} {y : Fin e → ℂ}
    (inj : Injective y) (deg : p.degree < (↑(2 * e : ℕ) : WithBot ℕ))
    (root : ∀ i, p.IsRoot (y i) ∧ (derivative p).IsRoot (y i)) :
    p = 0 := by
  classical
  by_contra hp
  have hd : p.roots.card < 2 * e := WithBot.coe_lt_coe.mp ((card_roots hp).trans_lt deg)
  let s := Finset.univ.map (⟨y, inj⟩ : Fin e ↪ ℂ)
  apply hd.not_ge
  calc
    _ = ∑ _x ∈ s, 2 := by simp [s, Nat.mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (root i)
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := Multiset.sum_count_eq_card (fun _ h =>
      Finset.subset_union_right (Multiset.mem_toFinset.mpr h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem confluent_vanish {v : Fin (2 * e) → ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0)
    (h : ∀ i, ∑ a, v a * y i ^ a.val = 0)
    (h' : ∀ i, ∑ a, v a * (-(a.val : ℂ)) * y i ^ a.val = 0) :
    v = 0 := by
  let p := ∑ a, Polynomial.monomial a.val (v a)
  have hp : p = 0 := by
    apply double_root_vanish inj
    · simpa only [p, Polynomial.C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v
    intro i
    unfold p Polynomial.IsRoot
    simp only [eval_finsetSum, map_sum, derivative_monomial, Polynomial.eval_monomial]
    refine ⟨h i, ?_⟩
    apply mul_right_cancel₀ (neg_ne_zero.mpr (ne i))
    rw [zero_mul, Finset.sum_mul, ← h' i]
    apply Finset.sum_congr rfl
    intro a _
    cases a.val with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_neg, neg_mul]
  funext i
  have hc := congrArg (fun q : ℂ[X] => q.coeff i.val) hp
  simpa [p, finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj] using hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem frame_bijective
    {i₀ : Fin e} {c v : Matrix (Fin e) (Fin e) ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0) (hv : ∀ i, v i i₀ = 1)
    (hc : SemiconjBy v c (diagonal y)) :
    Bijective (bFrame i₀ c).mulVec := by
  suffices h : Injective (bFrame i₀ c).mulVecLin by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    simp [two_mul]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have eigen (i k) : y i ^ k = ∑ j, v i j * (c ^ k) j i₀ := by
    rw [← Matrix.mul_apply, (hc.pow_right k).eq, diagonal_pow, diagonal_mul, hv,
      mul_one, Pi.pow_apply]
  have reduce (z : Fin (2 * e) → ℂ)
      (hz : ∀ j, ∑ a, z a * (c ^ a.val) j i₀ = 0) (i) :
      ∑ a, z a * y i ^ a.val = 0 := by
    simp_rw [eigen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_left_comm _ (v i j), ← Finset.mul_sum, hz, mul_zero]
  apply confluent_vanish inj ne (reduce u ?_) (reduce _ ?_)
  · intro j
    convert! congrFun hu (.inl j) using 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    convert! congrFun hu (.inr j) using 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)
end confluent
open MvPolynomial
section denominators
section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]
variable {ν : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clear_of_adjoin {K : Type*} [Field K] [Algebra K E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ d : MvPolynomial ν K, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν K, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun _ => id)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)
end
end denominators
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
namespace Seed
variable (s : Seed G x y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem to_auto (i : Fin s.e) :
    ∃ τ : ℂ ≃ₐ[(argField x)] ℂ, τ y = s.Y i ∧ τ s.w = s.W i := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.subset (Set.mem_range_self i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem from_auto (τ : ℂ ≃ₐ[(argField x)] ℂ) :
    ∃ i, s.Y i = τ y ∧ s.W i = τ s.w := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.symm.subset (Set.mem_range_self τ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem base : ∃ i, s.Y i = y ∧ s.W i = s.w := s.from_auto 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem vdet : (vandermonde s.W).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr s.injW
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem vunit : IsUnit (vandermonde s.W) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.vdet)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem linearIndependent :
    LinearIndependent (argField x) (fun i : Fin s.e => s.w ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices h : (fun j => (g j : ℂ)) = 0 from Subtype.ext (congrFun h i)
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [mulVec_zero]
  ext k
  change ∑ j, s.W k ^ j.val * (g j : ℂ) = 0
  obtain ⟨τ, -, hk⟩ := s.to_auto k
  have h := congrArg τ hg
  simp only [map_sum, map_mul, AlgEquiv.commutes, map_pow, map_zero, hk, Algebra.smul_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem interpolate
    (f : ℂ → ℂ → ℂ) (hf : ∀ a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f a b) = f (τ a) (τ b)) :
    ∃ v : Fin s.e → ℂ, (∀ i, v i ∈ (argField x)) ∧
      ∀ k, f (s.Y k) (s.W k) = ∑ i, v i * s.W k ^ i.val := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr s.vunit (fun k => f (s.Y k) (s.W k))
  have hv' (k) : ∑ i, s.W k ^ i.val * v i = f (s.Y k) (s.W k) := congrFun hv k
  refine ⟨v, ?_, fun k => by rw [← hv']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  intro i
  apply (Fields.fixed_iff_mem (argField x) _).mp
  intro τ
  suffices τ ∘ v = v from congrFun this i
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [hv]
  funext k
  obtain ⟨σ, hy, hw⟩ := s.to_auto k
  obtain ⟨j, hy', hw'⟩ := s.from_auto (τ.symm * σ)
  have h := congrArg τ (hv' j)
  simp only [map_sum, map_mul, map_pow, hf, hy', hw', AlgEquiv.mul_apply,
    AlgEquiv.apply_symm_apply, hy, hw] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem interpolate_clear {κ : Type} [Finite κ]
    (f : κ → ℂ → ℂ → ℂ)
    (hf : ∀ j a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f j a b) = f j (τ a) (τ b)) :
    ∃ d : MvPolynomial (Coord ι ν) ℤ, aeval x d ≠ 0 ∧
      ∃ u : κ → Fin s.e → MvPolynomial (Coord ι ν) ℤ,
      ∀ j k, aeval x d * f j (s.Y k) (s.W k) =
        ∑ i, aeval x (u j i) * s.W k ^ i.val := by
  choose v hv hv' using fun j => s.interpolate (f j) (hf j)
  obtain ⟨d, hd, u, hu⟩ := clear_of_rat_adjoin (z := uncurry v)
    (x := x) (fun ji => hv ji.1 ji.2)
  refine ⟨d, hd, curry u, fun j k => ?_⟩
  rw [hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curry_apply, ← hu, mul_assoc]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem no_extra {d : ℂ} {u : Fin s.e → ℂ}
    (hd : d ≠ 0)
    (hu : ∀ k, d * s.W k ^ s.e = ∑ i, u i * s.W k ^ i.val)
    {w : ℂ} (nw : w ∉ Set.range s.W) :
    d * w ^ s.e ≠ ∑ i, u i * w ^ i.val := by
  intro hw
  have inj := Fin.snoc_injective_iff.mpr ⟨s.injW, nw⟩
  have eq : (Fin.snoc u (-d) : Fin _ → ℂ) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    rw [Fin.sum_univ_castSucc]
    induction j using Fin.lastCases <;> simp [← hu, ← hw]
  exact hd (by simpa using congrFun eq (Fin.last _))
variable {d : MvPolynomial (Coord ι ν) ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem moves
    {u : Fin s.e → MvPolynomial (Coord ι ν) ℤ}
    (hd : aeval x d ≠ 0)
    (hu : ∀ k, aeval x d * s.W k ^ s.e = ∑ i, aeval x (u i) * s.W k ^ i.val) :
    ∃ i, ∃ g ∈ G,
      aeval x (u i) * aeval (translate x g.val) d ≠
      aeval (translate x g.val) (u i) * aeval x d := by
  obtain ⟨g, hg, σ, hσ, nw⟩ := s.moving
  by_contra! h
  have hmap (p : MvPolynomial (Coord ι ν) ℤ) :
      aeval (translate x g.val) p = σ (aeval x p) := by
    rw [← hσ]
    exact (DFunLike.congr_fun (comp_aeval x (σ.restrictScalars ℤ).toAlgHom) p).symm
  apply s.no_extra (u := fun i => aeval x (u i)) hd hu nw
  obtain ⟨k, -, hk⟩ := s.base
  have eq := congrArg σ (hu k)
  simp only [hk, map_mul, map_pow, map_sum] at eq
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hd)
  rw [mul_left_comm, eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i g hg
  simp only [hmap] at hi
  rw [← mul_assoc, ← mul_assoc, mul_comm (aeval x d), ← hi,
    mul_comm (aeval x (u i))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem det_frame (hy : y ≠ 0)
    {c : Matrix (Fin s.e) (Fin s.e) (MvPolynomial (Coord ι ν) ℤ)}
    (hd : aeval x d ≠ 0)
    (hc : ∀ k j, aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val) :
    c.det ≠ 0 ∧ Bijective (bFrame ⟨0, s.pos⟩ (c.map (aeval x))).mulVec := by
  let f := fun k => aeval x d * s.Y k
  have ne (k) : f k ≠ 0 := by
    obtain ⟨τ, hk, -⟩ := s.to_auto k
    unfold f
    rw [← hk]
    exact mul_ne_zero hd ((map_ne_zero τ).mpr hy)
  have h : vandermonde s.W * c.map (aeval x) = diagonal f * vandermonde s.W := by
    ext k j
    rw [diagonal_mul, vandermonde_apply]
    unfold f
    rw [hc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · have hdet := congrArg det h
    have hmap : aeval x c.det = (c.map (aeval x)).det := (aeval x).map_det c
    intro hz
    rw [det_mul, det_mul, ← hmap, hz, map_zero, mul_zero, det_diagonal] at hdet
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) s.vdet hdet.symm
  · refine frame_bijective ?_ ne ?_ h
    · exact fun _ _ e => s.injY (mul_left_cancel₀ hd e)
    · exact fun _ => pow_zero _
include s in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem witness (hx : AlgebraicIndependent ℚ x) (hy : y ≠ 0) :
    Nonempty (Witness G x y) := by
  let f (j : Option (Fin s.e)) (y w : ℂ) : ℂ :=
    j.elim (w ^ s.e) fun i => y * w ^ i.val
  obtain ⟨d, hd, u, hu⟩ := s.interpolate_clear f (by
    rintro (_|i) a b τ <;> simp [f])
  let c := Matrix.of fun i j => u (some j) i
  have hc (k j) : aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val := by
    rw [mul_assoc]
    exact hu (some j) k
  obtain ⟨det_ne, frame⟩ := s.det_frame (c := c) hy hd hc
  obtain ⟨k, hyk, hwk⟩ := s.base
  exact ⟨{
    D := s.D
    L := s.L
    w := s.w
    e := s.e
    d := d
    u := u none
    c := c
    indep := hx
    y_ne := hy
    D_x := s.D_x
    equivariance := s.equivariance
    w_eq := s.w_eq
    e_pos := s.pos
    d_ne := hd
    linearIndependent := s.linearIndependent
    w_pow := by rw [← hwk]; exact hu none k
    y_mul := by
      intro j
      have h := hc k j
      rw [hyk, hwk] at h
      exact h
    moves := s.moves hd (hu none)
    det_ne := det_ne
    frame := frame
  }⟩
end Seed
section
open Groups IntermediateField Port322.IntermediateField
variable {K : IntermediateField ℚ ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_qbar_iff {I : Type} {a : I → ℂ} :
    AlgebraicIndependent qbar a ↔ AlgebraicIndependent ℚ a := by
  rw [qbar, ← acl_bot, ai_acl_iff, ai_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_indep (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    AlgebraicIndependent K (translate x g.val) := by
  let z := translate x g.val
  let L := (Port322.IntermediateField.adjoinSet K) (Set.range z)
  have hK : K ≤ L := le_adjoinSet ..
  have hz (c) : z c ∈ L := subset_adjoinSet _ _ (Set.mem_range_self c)
  have hg' : ∀ i j, (g⁻¹) i j ∈ K := by
    rwa [← matrixField_le_iff, matrixField_inv, matrixField_le_iff]
  have he : translate z (g⁻¹).val = x := by
    rw [show z = translate x g.val from rfl, ← translate_mul, Units.mul_inv, translate_one]
  apply Port322.IntermediateField.ai_replace_finite hx
  intro c
  suffices h : x c ∈ L from mem_acl.mp (le_acl _ h)
  rw [← he]
  rcases c with (⟨i,j⟩|c)
  · rw [translate_inl]
    exact sum_mem fun _ _ => mul_mem (hz _) (hK (hg' _ _))
  · exact hz (.inr c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_translate_auto (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = translate x g.val := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hx (translate_indep hx hg)
  exact ⟨σ, funext hσ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_of_no_witness (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ y ∈ s, IsAlgebraic (argField x) y)
    (h : ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) → Witness G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x (g ^ n).val ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  let := hs.fintype
  choose n hn hp using fun y : s =>
    period_of_no_seed (G := G) hx hx' (hs' y y.prop) (fun m hm a ha hl seed =>
      h y y.prop m hm a hl (seed.witness hx ha).some)
  refine ⟨∏ y, n y, Finset.prod_pos fun i _ => hn i, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate_auto (ai_qbar_iff.mpr hx) hg'
  refine ⟨_, (pow_translate hg' hσ _).1, fun y hy => ?_⟩
  exact (hp ⟨y,hy⟩ g hg hg' σ hσ).pow_apply_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
open Cardinal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    {s : Set ℂ} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    (I : Type) [Countable I] {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ a : I → ℂ, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) ℂ).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < (Cardinal.mk t) := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show (Cardinal.mk I) ≤ (Cardinal.mk t) from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isUnit_of_indep {F : Type*} [Field F] [Algebra F ℂ] {a : Matrix ι ι ℂ}
    (ha : AlgebraicIndependent F (fun ij : ι × ι => a ij.1 ij.2)) :
    IsUnit a := by
  let m : Matrix ι ι (MvPolynomial (ι × ι) F) := .of (fun i j => X (i,j))
  have eval (b : Matrix ι ι ℂ) :
      aeval (fun ij : ι × ι => b ij.1 ij.2) m.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    exact Matrix.ext fun i j => aeval_X _ (i,j)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hm : m.det = 0 := ha (by rw [eval, h, map_zero])
  simpa [hm] using eval 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev entries (p : GL ι ℂ) (ij : ι × ι) : ℂ := p ij.1 ij.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_pad (p : GL ι ℂ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ M : GL ι ℂ, (∀ i j, M i j ∈ s) ∧ AlgebraicIndependent ℚ (entries (M*p)) := by
  have : Countable (matrixField ℚ p) :=
    countable_field_adjoin ℚ (Set.countable_range _)
  obtain ⟨a, mem, ha⟩ := exists_indep_in (matrixField ℚ p) (Coord ι Empty) hs
  have u : IsUnit (block a) := isUnit_of_indep (ha.comp Sum.inl Sum.inl_injective)
  refine ⟨u.unit, fun i j => mem (.inl (i,j)), ?_⟩
  exact ai_bot.mp (Port322.IntermediateField.ai_mono_base ((translate_indep ha (matrixField_mem ℚ p)).comp
    Sum.inl Sum.inl_injective) bot_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem finite_basis_for
    (K : IntermediateField ℚ ℂ) (S : Set ℂ) {s : Set ℂ}
    (fin : s.Finite) (span : s ⊆ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) S))) :
    ∃ t ⊆ S, t.Finite ∧ AlgebraicIndependent K ((↑) : t → ℂ) ∧
      s ⊆ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) t)) := by
  obtain ⟨b, sub, ind, basis⟩ := Port322.IntermediateField.exists_basis_subset' K S
  have e : (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) S)) ≤ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) b)) :=
    acl_le_acl.mpr (adjoinSet_le_iff.mpr
      ⟨(le_adjoinSet _ _).trans (le_acl _), basis⟩)
  have h (z) (hz : z ∈ s) : z ∈ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) (Set.range ((↑) : b → ℂ)))) := by
    rw [Subtype.range_coe]
    exact e (span hz)
  choose f hf using fun z : s => mem_acl_adjoinSet_range.mp (h z z.prop)
  let t := ⋃ z, Subtype.val '' (f z : Set b)
  have ht : t ⊆ b := by
    apply Set.iUnion_subset
    rintro z _ ⟨a, -, rfl⟩
    exact a.prop
  have := fin.to_subtype
  refine ⟨t, ht.trans sub, Set.finite_iUnion (fun z => (f z).finite_toSet.image _),
    ind.mono ht, fun z hz => ?_⟩
  let i : s := ⟨z,hz⟩
  have sub' : Subtype.val '' (f i : Set b) ⊆ t :=
    Set.subset_iUnion (fun j => Subtype.val '' (f j : Set b)) i
  exact acl_mono (adjoinSet_mono (K := K) le_rfl sub') (hf i)
variable {S : IntermediateField qbar ℂ} {M p : GL ι ℂ} {s : Set ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem field_le_padded (hm : ∀ i j, M i j ∈ S) :
    (S ⊔ matrixField qbar p).restrictScalars ℚ ≤
      (Port322.IntermediateField.adjoinSet (matrixField ℚ (M*p))) S := by
  rw [← restrictScalars_sup, sup_le_iff]
  refine ⟨fun _ h => subset_adjoinSet _ _ h, ?_⟩
  have hp : matrixField ℚ p ≤ (Port322.IntermediateField.adjoinSet (matrixField ℚ (M*p))) S := by
    nth_rw 1 [← inv_mul_cancel_left M p]
    refine matrixField_mul_le ?_ (le_adjoinSet _ _)
    rw [matrixField_inv]
    exact matrixField_le_iff.mpr fun i j => subset_adjoinSet _ _ (hm i j)
  refine (restrictScalars_adjoin ℚ qbar (Set.range (entries p))).le.trans (adjoin_le_iff.mpr ?_)
  exact Set.union_subset (fun a ha => subset_adjoinSet _ _ (S.algebraMap_mem ⟨a,ha⟩))
    (adjoin_le_iff.mp hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem lift_indep_block {s : Set ℂ} (ind : AlgebraicIndependent ℚ (entries p))
    (fin : s.Finite) (alg : s ⊆ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet (matrixField ℚ p)) S)))
    (h : ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) →
      Witness G (glueCoords p.val z) a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  obtain ⟨t, sub, ft, it, span⟩ := finite_basis_for (matrixField ℚ p) S fin alg
  let := ft.fintype
  let z : t → ℂ := Subtype.val
  let x := glueCoords p.val z
  have ix : AlgebraicIndependent ℚ x :=
    ai_sum_iff.mpr ⟨ind, it⟩
  have le : (Port322.IntermediateField.adjoinSet (matrixField ℚ p)) t ≤ argField x := by
    rw [adjoinSet_le_iff, matrixField_le_iff]
    exact ⟨fun i j => subset_adjoin _ _ ⟨Sum.inl (i,j), rfl⟩,
      fun a ha => subset_adjoin _ _ ⟨Sum.inr ⟨a,ha⟩, rfl⟩⟩
  obtain ⟨n, hn, lift⟩ := lift_of_no_witness (G := G) ix p.isUnit fin
    (fun _ hy => mem_acl.mp (acl_mono le (span hy))) (h z fun i => sub i.prop)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ, lines⟩ := lift g hg hg'
  exact ⟨σ, Units.ext (congrArg block hσ), lines⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_matrix_of_no_witness
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(S ⊔ matrixField qbar p) y)
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ, Witness G (glueCoords (M*p).val z) (c * y ^ m) → False)
    (fin : s.Finite) (small : s ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        SameLine (σ y) y ∧ ∀ a ∈ s, σ a = a := by
  obtain ⟨M, hm, ind⟩ := exists_pad p hS
  let t := s ∪ Set.range (entries M)
  let u := t ∪ (· + 1) '' t
  have ft := fin.union (Set.finite_range (entries M))
  have fu : (insert y u).Finite := (ft.union (ft.image _)).insert _
  have st : t ⊆ S := Set.union_subset small (Set.range_subset_iff.mpr fun i => hm i.1 i.2)
  have su : u ⊆ S := Set.union_subset st (Set.image_subset_iff.mpr
    fun _ ha => add_mem (st ha) (one_mem _))
  have alg : insert y u ⊆ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet (matrixField ℚ (M*p))) S)) := by
    rintro _ (rfl|ha)
    · exact acl_mono (field_le_padded hm) (mem_acl.mpr hy)
    · exact le_acl _ (subset_adjoinSet _ _ (su ha))
  obtain ⟨n, hn, lift⟩ := lift_indep_block (G := G) ind fu alg (by
    intro ν _ z hz b hb m _ a ha
    obtain ⟨c, hc, -, rfl⟩ := ha
    have cs : c ∈ S := S.algebraMap_mem ⟨c,hc⟩
    rcases hb with (rfl|hb)
    · exact h M hm z hz c cs m
    · simpa only [pow_zero, mul_one] using
        h M hm z hz _ (mul_mem cs (pow_mem (su hb) m)) 0)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hp, lines⟩ := lift g hg hg'
  have fixed (a) (ha : a ∈ t) : σ a = a :=
    SameLine.eq_of_add_one σ (lines _ (.inr (.inl ha)))
      (lines _ (.inr (.inr ⟨_,ha,rfl⟩)))
  refine ⟨σ, ?_, lines _ (.inl rfl), fun a ha => fixed a (.inl ha)⟩
  have hM : GeneralLinearGroup.map σ.toAlgHom.toRingHom M = M :=
    Units.ext (Matrix.ext fun i j => fixed (M i j) (.inr ⟨(i,j), rfl⟩))
  rwa [map_mul, hM, mul_assoc, mul_right_inj] at hp
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end Source517
end Port322
namespace Port322
section Source388
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Function Filter Topology
open scoped Classical
variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩
variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
include splitter dsymm in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]
include dself in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])
include dself in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1
include splitter dself in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]
include splitter dself dsymm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end Source388
section Source389
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let _leg := @Layout.legNonempty
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_log_card_leg {S X : Type} [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr h =>
    let _leg := @Layout.legNonempty
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_const {S I X : Type} (L : Layout S X) (a : I) :
    L.map (fun _ => a) = atom a X := by
  apply Layout.ext
  intro b x y
  exact ⟨fun h e => L.separate fun s => h s e.symm,
    fun h j e => by rw [h e.symm]; exact L.refl j y⟩
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)
variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [tmul_apply, wire])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
section general
variable [DecidableEq S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    exact Layout.ext fun _ _ _ => and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)
end general
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) (T : X → K) :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun f => p.move L T f g) ?_
  simp only [Flat.Cap.width_pair]
  have h : Continuous fun f : I → Plane =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
    fun_prop
  simpa using h.tendsto g
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end Source389

end Port322
