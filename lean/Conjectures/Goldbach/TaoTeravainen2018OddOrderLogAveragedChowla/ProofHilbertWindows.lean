import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCocompactMulticharacterRadical
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.OpenSubgroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactLatticeWitness
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib

section

namespace OddLogChowla

open Function Set Filter Topology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {m : ℕ}

/-- The elements on which every one-slot specialization vanishes. -/
def multicharacterRadical (φ : (Fin (m+1) → G) → Fin (m+1) → G →* Circle) : Subgroup G :=
  ⨅ f, ⨅ i, (φ f i).ker

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_multicharacterRadical (φ : (Fin (m+1) → G) → Fin (m+1) → G →* Circle) (g : G) :
    g ∈ multicharacterRadical φ ↔ ∀ f i, φ f i g = 1 := by
  simp only [multicharacterRadical,Subgroup.mem_iInf,MonoidHom.mem_ker]

/-- Inside a closed cocompact subgroup on whose full rectangle a continuous
multicharacter vanishes, the all-slot radical contains an identity neighborhood. -/
theorem isOpen_relative_multicharacterRadical (P : Subgroup G) (K : Set G) (hK : IsCompact K)
    (hr : ∀ g : G, ∃ k ∈ K, k⁻¹*g ∈ P) (C L : Set G) (hC : IsCompact C) (hL : IsCompact L)
    (hgen : (Subgroup.closure C).topologicalClosure = ⊤)
    (hLgen : P ≤ (Subgroup.closure L).topologicalClosure) (hLP : L ⊆ P)
    (w : (Fin (m+1) → G) → Circle) (hw : Continuous w)
    (φ : (Fin (m+1) → G) → Fin (m+1) → G →* Circle) (hφ : ∀ f i g, φ f i g = w (update f i g))
    (hP : ∀ f, (∀ i, f i ∈ P) → w f = 1) : IsOpen ((multicharacterRadical φ).subgroupOf P : Set P) := by
  have hslot (i : Fin (m+1)) : ∀ᶠ v : P in 𝓝 1, ∀ f : Fin m → G, w (i.insertNth v.val f) = 1 := by
    let W (v : P) (f : Fin m → G) := w (i.insertNth v.val f)
    let Φ (v : P) (f : Fin m → G) (j : Fin m) := φ (i.insertNth v.val f) (i.succAbove j)
    apply eventually_trivial_cocompact_multicharacters P K hK hr C L hC hL hgen hLgen hLP W Φ
    · intro v f j g
      simpa only [W,Φ,Fin.insertNth_update] using hφ (i.insertNth v.val f) (i.succAbove j) g
    · exact hw.comp (Continuous.finInsertNth (A := fun _ => G) i
        (continuous_subtype_val.comp continuous_fst) continuous_snd)
    · intro f
      change w (i.insertNth (1:G) f) = 1
      have he := (hφ (i.insertNth (1:G) f) i 1).symm.trans ((φ (i.insertNth (1:G) f) i).map_one)
      simpa only [Fin.update_insertNth] using he
    · refine Eventually.of_forall fun v f hf => hP _ ?_
      intro j
      rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k,rfl⟩
      · simpa only [Fin.insertNth_apply_same] using v.property
      · simpa only [Fin.insertNth_apply_succAbove] using hf k
  apply Subgroup.isOpen_of_mem_nhds (g := (1:P))
  filter_upwards [eventually_all.2 hslot] with v hv
  apply (mem_multicharacterRadical φ v.val).mpr
  intro f i
  rw [hφ,←Fin.insertNth_removeNth]
  exact hv i (i.removeNth f)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The kernel of the compact abelian rotation obtained from the actual stabilizer. -/
abbrev horizontalStabilizerClosure (Λ : Subgroup G) := (commutator G ⊔ Λ).topologicalClosure

/-- A terminal scalar multicharacter which vanishes on lattice tuples has a
common all-slot radical open inside the full closed horizontal stabilizer. -/
theorem open_horizontal_lattice_radical [WeaklyLocallyCompactSpace G]
    (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)] (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (m : ℕ)
    (w : (Fin (m+1) → G) → Circle) (hw : Continuous w)
    (φ : (Fin (m+1) → G) → Fin (m+1) → G →* Circle) (hφ : ∀ f i g, φ f i g = w (update f i g))
    (hΛ : ∀ f, (∀ i, f i ∈ Λ) → w f = 1) :
    IsOpen ((multicharacterRadical φ).subgroupOf (horizontalStabilizerClosure Λ) : Set (horizontalStabilizerClosure Λ)) := by
  let P := horizontalStabilizerClosure Λ
  have hΛP : Λ ≤ P := le_sup_right.trans (commutator G ⊔ Λ).le_topologicalClosure
  obtain ⟨C,hC,hCG⟩ := compact_generators_of_component_and_time a hg
  obtain ⟨K,hK,hcov⟩ := compact_lifts_of_open_surjection (QuotientGroup.mk : G → G ⧸ Λ)
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
  have hKp (g : G) : ∃ k ∈ K, k⁻¹*g ∈ P := by
    obtain ⟨k,hk,he⟩ := hcov (QuotientGroup.mk g)
    exact ⟨k,hk,hΛP (QuotientGroup.eq.mp he)⟩
  let : CompactSpace (G ⧸ P) := compact_quotient_of_representatives P K hK hKp
  obtain ⟨F,hF,hFg⟩ := compact_generators_of_cocompact_subgroup P
    (commutator G ⊔ Λ).isClosed_topologicalClosure C hC hCG
  let L := P.subtype '' F
  have hL : Subgroup.closure L = P := by
    change Subgroup.closure (P.subtype '' F) = P
    rw [←MonoidHom.map_closure,hFg,Subgroup.map_top,P.subtype_range]
  apply isOpen_relative_multicharacterRadical P K hK hKp C L hC (hF.image continuous_subtype_val)
    (top_unique (hCG ▸ (Subgroup.closure C).le_topologicalClosure)) (hL ▸ (Subgroup.closure L).le_topologicalClosure)
    (fun _ ⟨v,_,he⟩ => he ▸ v.property) w hw φ hφ
  let B := (commutator G : Set G) ∪ (Λ : Set G)
  have hB : Subgroup.closure B = commutator G ⊔ Λ := by
    rw [show B = (commutator G : Set G) ∪ (Λ : Set G) from rfl,Subgroup.closure_union,Subgroup.closure_eq,Subgroup.closure_eq]
  apply multicharacter_trivial_on_generators w hw φ hφ (fun _ => P) (fun _ => B) (fun _ => hB ▸ le_rfl)
  intro f hf
  by_cases h : ∃ i, f i ∈ commutator G
  · obtain ⟨i,hi⟩ := h
    have hker := Group.Abelianization.commutator_le_ker (φ f i) hi
    change φ f i (f i) = 1 at hker
    simpa only [hφ,update_eq_self] using hker
  · exact hΛ f (fun i => (hf i).resolve_left fun hi => h ⟨i,hi⟩)

variable {Q B : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group B]

omit [IsTopologicalGroup G] in
/-- Dividing by a relatively open part of the horizontal stabilizer leaves
a discrete kernel above the compact horizontal rotation. -/
theorem discrete_horizontal_kernel_of_relative_open (q : G →* Q) (hq : IsOpenQuotientMap q) (k : Q →* B)
    (ho : IsOpen (q.ker.subgroupOf (k.comp q).ker : Set (k.comp q).ker)) : DiscreteTopology k.ker := by
  let P := (k.comp q).ker
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp ho
  have hU₁ : (1:G) ∈ U := (Set.ext_iff.mp he (1:P)).mpr (q.ker.subgroupOf P).one_mem
  have hopen := (hq.isOpenMap U hU).preimage (continuous_subtype_val (p := fun y : Q => y ∈ k.ker))
  apply discreteTopology_of_isOpen_singleton_one
  convert hopen using 1
  ext y
  constructor
  · intro hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨1,hU₁,map_one q⟩
  · rintro ⟨g,hg,hgy⟩
    have gp : g ∈ P := by change k (q g) = 1; rw [hgy]; exact y.property
    have hr := (Set.ext_iff.mp he (⟨g,gp⟩ : P)).mp hg
    exact mem_singleton_iff.mpr (Subtype.ext (hgy.symm.trans hr))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology

variable {B E D : Type*} [Group B] [TopologicalSpace B] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group D] [TopologicalSpace D]

omit [TopologicalSpace D] in
/-- A discrete kernel gives local uniqueness of lifts, including when
neither the source nor its identity component is open in a larger group. -/
theorem injOn_nhds_one_of_discrete_kernel (p : E →* D) [DiscreteTopology p.ker] :
    ∃ W : Set E, W ∈ 𝓝 (1 : E) ∧ InjOn p W := by
  obtain ⟨O,hO,hker⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set p.ker))
  have h1 : (1:E) ∈ O := (Set.ext_iff.mp hker 1).mpr (mem_singleton _)
  obtain ⟨V,hV,hVV⟩ := exists_nhds_one_split (hO.mem_nhds h1)
  have hVi : (fun g : E => g⁻¹) ⁻¹' V ∈ 𝓝 (1:E) := continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hV)
  refine ⟨V ∩ (fun g : E => g⁻¹) ⁻¹' V,inter_mem hV hVi,?_⟩
  intro g hg h hh he
  have hk : g⁻¹*h ∈ p.ker := by change p (g⁻¹*h) = 1; rw [map_mul,map_inv,he,inv_mul_cancel]
  have hm := (Set.ext_iff.mp hker ⟨g⁻¹*h,hk⟩).mp (hVV _ hg.2 _ hh.1)
  exact inv_mul_eq_one.mp (congrArg Subtype.val (mem_singleton_iff.mp hm))

/-- A composite with open image on neighborhoods lifts to an open
subgroup through a homomorphism injective near the identity. -/
theorem isOpen_range_of_local_injective_composite (f : B →* E) (hf : Continuous f)
    (p : E →* D) (hp : Continuous p) (hop : IsOpenMap (p.comp f))
    (hi : ∃ W : Set E, W ∈ 𝓝 (1:E) ∧ InjOn p W) : IsOpen (f.range : Set E) := by
  obtain ⟨W,hW,hinj⟩ := hi
  have hV : f ⁻¹' W ∈ 𝓝 (1:B) := hf.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hW)
  have hN : (p.comp f) '' (f ⁻¹' W) ∈ 𝓝 (1:D) := by
    simpa only [map_one] using hop.image_mem_nhds hV
  have hP : p ⁻¹' ((p.comp f) '' (f ⁻¹' W)) ∈ 𝓝 (1:E) :=
    hp.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hN)
  apply f.range.isOpen_of_mem_nhds (g := (1:E))
  filter_upwards [hW,hP] with x hx hy
  obtain ⟨b,hb,he⟩ := hy
  exact ⟨b,hinj hb hx he⟩

/-- Open image theorem through a discrete horizontal lattice. The domain
is sigma compact and the target is Baire, so no openness of the domain's
identity component or differentiable manifold structure is required. -/
theorem isOpen_range_of_surjective_discrete_composite [IsTopologicalGroup B] [SigmaCompactSpace B]
    [BaireSpace D] [T2Space D] [ContinuousMul D] (f : B →* E) (hf : Continuous f) (p : E →* D)
    (hp : Continuous p) [DiscreteTopology p.ker] (hs : Surjective (p.comp f)) : IsOpen (f.range : Set E) :=
  isOpen_range_of_local_injective_composite f hf p hp ((p.comp f).isOpenMap_of_sigmaCompact hs (hp.comp hf))
    (injOn_nhds_one_of_discrete_kernel p)

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology

noncomputable section

variable {N Q K : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

/-- Surjectivity of the actual stabilizer's projected horizontal image
on the compact quotient gives lifts in the full abelian group, through a
discrete lattice. The identity component and the time generator account
for all components simultaneously. -/
theorem powered_horizontal_lifts_of_compact_image (r : N →* Q) (hr : Continuous r)
    (k : Q →* K) (hk : Continuous k) [DiscreteTopology k.ker] (S : Subgroup (N × N)) [SigmaCompactSpace S]
    (p q : ℕ) (a : N) (hgen : Subgroup.closure (insert a (connectedComponent (1 : N))) = ⊤)
    (hat : (a^p,a^q) ∈ S)
    (hfull : S.map ((k.comp r).prodMap (k.comp r)) = ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range) :
    ∀ x : N, ∃ z ∈ S, r z.1 = r (x^p) ∧ r z.2 = r (x^q) := by
  let d := (powMonoidHom p : K →* K).prod (powMonoidHom q)
  let D := d.range
  let L := k.prodMap k
  let E := D.comap L
  let R := r.prodMap r
  let φ : E →* D := (L.comp E.subtype).codRestrict D (fun z => z.property)
  let ψ : S →* E := (R.comp S.subtype).codRestrict E (fun z => by
    change ((k.comp r).prodMap (k.comp r)) z.val ∈ D
    rw [←show S.map ((k.comp r).prodMap (k.comp r)) = D from hfull]
    exact ⟨z.val,z.property,rfl⟩)
  have hD : IsCompact (D : Set (K × K)) := isCompact_range ((continuous_id.pow p).prodMk (continuous_id.pow q))
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hφ : Continuous φ := (((hk.comp continuous_fst).prodMk (hk.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _
  have hψ : Continuous ψ := (((hr.comp continuous_fst).prodMk (hr.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _
  have hsur : Surjective (φ.comp ψ) := by
    intro y
    have hy : y.val ∈ S.map ((k.comp r).prodMap (k.comp r)) := hfull.symm ▸ y.property
    obtain ⟨z,hz,he⟩ := hy
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  obtain ⟨W,hW,hI⟩ := injOn_nhds_one_of_discrete_kernel k
  let V : Set E := Subtype.val ⁻¹' (W ×ˢ W)
  have hV : V ∈ 𝓝 (1:E) := continuous_subtype_val.continuousAt.preimage_mem_nhds (prod_mem_nhds hW hW)
  have hi : InjOn φ V := by
    intro x hx y hy he
    have hh := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext (hI hx.1 hy.1 (congrArg Prod.fst hh)) (hI hx.2 hy.2 (congrArg Prod.snd hh)))
  have hop := isOpen_range_of_local_injective_composite ψ hψ φ hφ
    ((φ.comp ψ).isOpenMap_of_sigmaCompact hsur (hφ.comp hψ)) ⟨V,hV,hi⟩
  let Δ := ((powMonoidHom p : Q →* Q).prod (powMonoidHom q)).comp r
  let δ : N →* E := Δ.codRestrict E (fun x => by
    refine ⟨k (r x),Prod.ext ?_ ?_⟩ <;> exact (map_pow k _ _).symm)
  have hδ : Continuous δ := ((hr.pow p).prodMk (hr.pow q)).subtype_mk _
  let C := ψ.range.comap δ
  have ho : IsOpen (C : Set N) := hop.preimage hδ
  have hcc : connectedComponent (1:N) ⊆ C :=
    (show IsClopen (C : Set N) from ⟨C.isClosed_of_isOpen ho,ho⟩).connectedComponent_subset C.one_mem
  have hCa : a ∈ C := ⟨⟨(a^p,a^q),hat⟩,Subtype.ext (Prod.ext (map_pow r _ _) (map_pow r _ _))⟩
  have htop : ⊤ ≤ C := hgen ▸ (Subgroup.closure_le C).mpr (insert_subset hCa hcc)
  intro x
  obtain ⟨z,hz⟩ := htop (Subgroup.mem_top x)
  have eq := congrArg Subtype.val hz
  exact ⟨z.val,z.property,(congrArg Prod.fst eq).trans (map_pow r _ _).symm,
    (congrArg Prod.snd eq).trans (map_pow r _ _).symm⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function
open scoped IsMulCommutative

noncomputable section

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

theorem powered_pair_lifts_mod_periods (b : G →* K) (hb : Continuous b) (S : Subgroup (G × G))
    [SigmaCompactSpace S] (p q : ℕ) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (hat : (a^p,a^q) ∈ S)
    (him : S.map (b.prodMap b) = ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range)
    (L M : Subgroup G) (hL : commutator G ≤ L) (hM : commutator G ≤ M)
    (hoL : IsOpen (L.subgroupOf b.ker : Set b.ker)) (hoM : IsOpen (M.subgroupOf b.ker : Set b.ker)) :
    ∀ x : G, ∃ z ∈ S, z.1 / x^p ∈ L ∧ z.2 / x^q ∈ M := by
  let R := b.ker ⊓ (L ⊓ M)
  have hD : commutator G ≤ R := le_inf (Group.Abelianization.commutator_le_ker b) (le_inf hL hM)
  let : R.Normal := Subgroup.Normal.of_commutator_le G hD
  let : IsMulCommutative (G ⧸ R) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hD
  let : CommGroup (G ⧸ R) := inferInstance
  let r := QuotientGroup.mk' R
  let k := QuotientGroup.lift R b (show R ≤ b.ker from inf_le_left)
  have hkr : k.comp r = b := MonoidHom.ext fun _ => rfl
  have hk : Continuous k := (QuotientGroup.isQuotientMap_mk R).continuous_iff.mpr hb
  have hopen : IsOpen (R.subgroupOf b.ker : Set b.ker) := by
    convert hoL.inter hoM using 1
    ext x
    change (x.val ∈ b.ker ∧ x.val ∈ L ∧ x.val ∈ M) ↔ (x.val ∈ L ∧ x.val ∈ M)
    exact ⟨And.right,fun h => ⟨x.property,h⟩⟩
  let : DiscreteTopology k.ker := discrete_horizontal_kernel_of_relative_open r QuotientGroup.isOpenQuotientMap_mk k (by
    rw [hkr,show r.ker = R from QuotientGroup.ker_mk' R]
    exact hopen)
  intro x
  obtain ⟨z,hz,h₁,h₂⟩ := powered_horizontal_lifts_of_compact_image r QuotientGroup.continuous_mk k hk S p q a hg hat
    (by rw [hkr]; exact him) x
  have e₁ : z.1 / x^p ∈ R := QuotientGroup.eq_iff_div_mem.mp h₁
  have e₂ : z.2 / x^q ∈ R := QuotientGroup.eq_iff_div_mem.mp h₂
  exact ⟨z,hz,e₁.2.1,e₂.2.2⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function

noncomputable section

variable {G : Type*} [Group G]

/-- A last-layer word taking values in the actual algebraic central layer. -/
def terminalLayerWord (n : ℕ) (f : Fin (n+1) → G) : (⊤ : Subgroup G).lowerCentralSeries n :=
  ⟨lowerBracketWord n f,lowerBracketWord_mem ⊤ n f (fun _ => Subgroup.mem_top _)⟩

/-- One-coordinate character obtained by evaluating a terminal group word. -/
def terminalSlotCharacter (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (ψ : (⊤ : Subgroup G).lowerCentralSeries n →* Circle) (f : Fin (n+1) → G) (i : Fin (n+1)) : G →* Circle :=
  ψ.comp ((lowerBracketCoordinate n hn f i).codRestrict _ (fun g => (terminalLayerWord n (update f i g)).property))

theorem commutator_le_multicharacterRadical {n : ℕ} (φ : (Fin (n+1) → G) → Fin (n+1) → G →* Circle) :
    commutator G ≤ multicharacterRadical φ := by
  intro g hg
  exact (mem_multicharacterRadical φ g).mpr (fun f i => Group.Abelianization.commutator_le_ker (φ f i) hg)

/-- Agreement in every slot modulo the common radical gives equal scalar values. -/
theorem multicharacter_eq_of_slot_div {n : ℕ} (w : (Fin (n+1) → G) → Circle)
    (φ : (Fin (n+1) → G) → Fin (n+1) → G →* Circle) (hφ : ∀ f i x, φ f i x = w (update f i x))
    (f g : Fin (n+1) → G) (h : ∀ i, f i / g i ∈ multicharacterRadical φ) : w f = w g := by
  classical
  let v (s : Finset (Fin (n+1))) (i : Fin (n+1)) := if i ∈ s then f i else g i
  have hv (s : Finset (Fin (n+1))) : w (v s) = w g := by
    induction s using Finset.induction_on with
    | empty => simp only [v,Finset.notMem_empty,ite_false]
    | @insert i s hi ih =>
      have hd := (mem_multicharacterRadical φ _).mp (h i) (v s) i
      rw [map_div,div_eq_one] at hd
      have he : update (v s) i (f i) = v (insert i s) := by
        funext j
        by_cases hh : j = i
        · subst j; simp [v]
        · simp [v,hh]
      have he' : update (v s) i (g i) = v s := by
        rw [show g i = v s i from by simp [v,hi],update_eq_self]
      rw [hφ,hφ,he,he'] at hd
      exact hd.trans ih
  simpa only [v,Finset.mem_univ,ite_true] using hv Finset.univ

theorem terminal_character_radical_open [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)] (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (ψ : (⊤ : Subgroup G).lowerCentralSeries n →* Circle) (hψ : Continuous ψ)
    (hv : ∀ d : (⊤ : Subgroup G).lowerCentralSeries n, d.val ∈ Λ → ψ d = 1) :
    IsOpen ((multicharacterRadical (terminalSlotCharacter n hn ψ)).subgroupOf (horizontalStabilizerClosure Λ) :
      Set (horizontalStabilizerClosure Λ)) := by
  apply open_horizontal_lattice_radical Λ a hg n (fun f => ψ (terminalLayerWord n f))
    (hψ.comp ((continuous_lowerBracketWord n _ continuous_apply).subtype_mk _))
    (terminalSlotCharacter n hn ψ) (fun _ _ _ => rfl)
  intro f hf
  exact hv _ (Λ.lowerCentralSeries_le_self n (lowerBracketWord_mem Λ n f hf))

theorem terminalLayerWord_const_powers (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (f : Fin (n+1) → G) (k : ℕ) : terminalLayerWord n (fun i => f i^k) = (terminalLayerWord n f)^(k^(n+1)) := by
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  change lowerBracketWord n (fun i => f i^k) = (lowerBracketWord n f)^(k^(n+1))
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using lowerBracketWord_powers n hn f (fun _ => k)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function

noncomputable section

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

/-- Any relation between two terminal characters on a powered pair orbit
also holds on the two weighted images of every terminal translation. -/
theorem terminal_character_relation_of_horizontal_image (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)]
    (b : G →* K) (hb : Continuous b) (hker : b.ker = horizontalStabilizerClosure Λ)
    (S : Subgroup (G × G)) [SigmaCompactSpace S] (p q : ℕ) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (hat : (a^p,a^q) ∈ S)
    (him : S.map (b.prodMap b) = ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (ψ ξ : (⊤ : Subgroup G).lowerCentralSeries n →* Circle) (hψ : Continuous ψ) (hξ : Continuous ξ)
    (hΛψ : ∀ d : (⊤ : Subgroup G).lowerCentralSeries n, d.val ∈ Λ → ψ d = 1)
    (hΛξ : ∀ d : (⊤ : Subgroup G).lowerCentralSeries n, d.val ∈ Λ → ξ d = 1)
    (hrel : ∀ d e : (⊤ : Subgroup G).lowerCentralSeries n, (d.val,e.val) ∈ S → ψ d * ξ e = 1)
    (v : (⊤ : Subgroup G).lowerCentralSeries n) : (ψ v)^(p^(n+1)) * (ξ v)^(q^(n+1)) = 1 := by
  classical
  let D := (⊤ : Subgroup G).lowerCentralSeries n
  let φ := terminalSlotCharacter n hn ψ
  let φ' := terminalSlotCharacter n hn ξ
  let L := multicharacterRadical φ
  let M := multicharacterRadical φ'
  have hlift := powered_pair_lifts_mod_periods b hb S p q a hg hat him L M
    (commutator_le_multicharacterRadical φ) (commutator_le_multicharacterRadical φ')
    (by rw [hker]; exact terminal_character_radical_open Λ a hg n hn ψ hψ hΛψ)
    (by rw [hker]; exact terminal_character_radical_open Λ a hg n hn ξ hξ hΛξ)
  let F : D →* Circle := ((powMonoidHom (p^(n+1))).comp ψ) * ((powMonoidHom (q^(n+1))).comp ξ)
  have hw (f : Fin (n+1) → G) : F (terminalLayerWord n f) = 1 := by
    choose z hz h₁ h₂ using fun i => hlift (f i)
    let l := Prod.fst ∘ z
    let r := Prod.snd ∘ z
    have hl := multicharacter_eq_of_slot_div (fun t => ψ (terminalLayerWord n t)) φ (fun _ _ _ => rfl)
      l (fun i => f i ^ p) h₁
    have hr := multicharacter_eq_of_slot_div (fun t => ξ (terminalLayerWord n t)) φ' (fun _ _ _ => rfl)
      r (fun i => f i ^ q) h₂
    rw [terminalLayerWord_const_powers n hn,map_pow] at hl hr
    have hzmem := S.lowerCentralSeries_le_self n (lowerBracketWord_mem S n z hz)
    have hpair : ((terminalLayerWord n l).val,(terminalLayerWord n r).val) ∈ S := by
      have e₁ := map_lowerBracketWord (MonoidHom.fst G G) n z
      have e₂ := map_lowerBracketWord (MonoidHom.snd G G) n z
      change (lowerBracketWord n l,lowerBracketWord n r) ∈ S
      rw [←show (lowerBracketWord n z).1 = lowerBracketWord n l from e₁,
        ←show (lowerBracketWord n z).2 = lowerBracketWord n r from e₂]
      exact hzmem
    exact (hl ▸ hr ▸ hrel (terminalLayerWord n l) (terminalLayerWord n r) hpair :
      (ψ (terminalLayerWord n f))^(p^(n+1)) * (ξ (terminalLayerWord n f))^(q^(n+1)) = 1)
  have hD : D ≤ F.ker.map D.subtype := by
    apply (terminal_lowerCentral_generated_by_words n id (by simp) hn).le.trans
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨f,rfl⟩
    exact ⟨terminalLayerWord n f,hw f,rfl⟩
  obtain ⟨y,hy,he⟩ := hD v.property
  exact (Subtype.ext he : y = v) ▸ hy

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset
open scoped RealInnerProductSpace

noncomputable section

/-- The mean over offsets 0 through N-1, also used for Hilbert-space vectors. -/
def windowMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) (u : ℕ → E) : E :=
  (N : ℝ)⁻¹ • ∑ i ∈ range N, u i

theorem windowMean_real (N : ℕ) (u : ℕ → ℝ) : windowMean N u = (∑ n ∈ range N, u n)/(N : ℝ) := by
  simp only [windowMean,smul_eq_mul,div_eq_inv_mul]

theorem windowMean_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 0 < N) (b : E) : windowMean N (fun _ => b) = b := by
  simp [windowMean,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,hN.ne']

theorem windowMean_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (u v : ℕ → E) : windowMean N (fun n => u n-v n) = windowMean N u-windowMean N v := by
  simp only [windowMean,sum_sub_distrib,smul_sub]

theorem windowMean_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H N : ℕ) (u : ℕ → ℕ → E) : windowMean H (fun h => windowMean N (u h)) =
      windowMean N (fun n => windowMean H (fun h => u h n)) := by
  simp only [windowMean,←smul_sum,smul_smul]
  rw [sum_comm,mul_comm]

theorem windowMean_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (u : ℕ → E) : ‖windowMean N u‖ ≤ windowMean N (fun n => ‖u n‖) := by
  simp only [windowMean,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)

theorem windowMean_le_const {N : ℕ} (hN : 0 < N) {f : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n < N, f n ≤ B) : windowMean N f ≤ B := by
  rw [←windowMean_const hN B,windowMean_real,windowMean_real]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact sum_le_sum fun n hn => hf n (mem_range.mp hn)

theorem windowMean_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 0 < N) (u : ℕ → E) :
    ‖windowMean N u‖^2 ≤ windowMean N (fun n => ‖u n‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (windowMean_norm_le N u) 2).trans
  rw [windowMean_real,windowMean_real,div_pow]
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun n => ‖u n‖)
  rw [card_range] at h
  apply (div_le_div_of_nonneg_right h (sq_nonneg (N:ℝ))).trans_eq
  field_simp

/-- Translation of a finite bounded sequence costs at most two endpoints per displaced index. -/
theorem windowMean_shift_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1) (N h : ℕ) :
    ‖windowMean N (fun n => u (n+h))-windowMean N u‖ ≤ 2*h/(N:ℝ) := by
  have he : (∑ n ∈ range N, u (n+h))-(∑ n ∈ range N, u n) =
      (∑ i ∈ range h, u (i+N))-(∑ i ∈ range h, u i) := by
    have ha : (∑ i ∈ range N, u (i+h)) = ∑ i ∈ range N, u (h+i) :=
      sum_congr rfl fun i _ => congrArg u (Nat.add_comm i h)
    have hb : (∑ i ∈ range h, u (i+N)) = ∑ i ∈ range h, u (N+i) :=
      sum_congr rfl fun i _ => congrArg u (Nat.add_comm i N)
    rw [ha,hb]
    apply sub_eq_sub_iff_add_eq_add.mpr
    calc
      _ = ∑ i ∈ range (h+N), u i := by rw [sum_range_add]; exact add_comm _ _
      _ = _ := by rw [Nat.add_comm h N,sum_range_add]; exact add_comm _ _
  have bound (s : ℕ) : ‖∑ i ∈ range h, u (i+s)‖ ≤ h := (norm_sum_le ..).trans (by
    simpa using (sum_le_sum (s := range h) (fun i _ => hu (i+s))))
  have bound₀ : ‖∑ i ∈ range h, u i‖ ≤ h := by simpa using bound 0
  simp only [windowMean,←smul_sub,he,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add (bound N) bound₀).trans_eq (two_mul (h:ℝ)).symm)

theorem inner_windowMean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H K : ℕ) (u v : ℕ → E) : inner ℝ (windowMean H u) (windowMean K v) =
      windowMean H (fun i => windowMean K (fun j => inner ℝ (u i) (v j))) := by
  simp only [windowMean,real_inner_smul_left,real_inner_smul_right,sum_inner,inner_sum,
    smul_eq_mul,←mul_sum]
  rw [sum_comm,mul_left_comm]

/-- Finite Hilbert-space van der Corput with independent time cutoff and smoothing
width. It requires no correlation limits. The boundary cost is uniform in any
translate of the input sequence. -/
theorem windowMean_vanDerCorput {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1) {N H : ℕ} (hN : 0 < N) (hH : 0 < H) :
    ‖windowMean N u‖ ≤ 2*H/(N:ℝ) +
      Real.sqrt (windowMean H (fun i => windowMean H (fun j =>
        windowMean N (fun n => inner ℝ (u (n+i)) (u (n+j)))))) := by
  let Y (n : ℕ) := windowMean H (fun i => u (n+i))
  have he : windowMean N Y = windowMean H (fun i => windowMean N (fun n => u (n+i))) :=
    windowMean_comm N H _
  have hs : ‖windowMean N Y-windowMean N u‖ ≤ 2*H/(N:ℝ) := by
    rw [he,←windowMean_const hH (windowMean N u),←windowMean_sub]
    apply (windowMean_norm_le _ _).trans
    apply windowMean_le_const hH
    intro i hi
    exact (windowMean_shift_error u hu N i).trans (by gcongr)
  have hy := windowMean_norm_sq_le hN Y
  have hinner (n : ℕ) : ‖Y n‖^2 =
      windowMean H (fun i => windowMean H (fun j => inner ℝ (u (n+i)) (u (n+j)))) := by
    rw [←real_inner_self_eq_norm_sq]
    exact inner_windowMean H H _ _
  simp_rw [hinner] at hy
  have horder : windowMean N (fun n => windowMean H (fun i => windowMean H
      (fun j => inner ℝ (u (n+i)) (u (n+j)))) ) = windowMean H (fun i => windowMean H
      (fun j => windowMean N (fun n => inner ℝ (u (n+i)) (u (n+j))))) := by
    calc
      _ = windowMean H (fun i => windowMean N (fun n => windowMean H
        (fun j => inner ℝ (u (n+i)) (u (n+j))))) := windowMean_comm N H _
      _ = _ := congrArg (windowMean H) (funext fun _ => windowMean_comm N H _)
  calc
    ‖windowMean N u‖ ≤ ‖windowMean N u-windowMean N Y‖ + ‖windowMean N Y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (windowMean N u-windowMean N Y) (windowMean N Y)
    _ ≤ _ := add_le_add (by simpa only [norm_sub_rev] using hs) (Real.le_sqrt_of_sq_le (hy.trans_eq horder))

end

end OddLogChowla

end
