import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStrictFactorCocycles
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSpatialHaarHomogeneousModel
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.BigOperators.Pi
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.Normed.Module.FiniteDimension

section

namespace OddLogChowla

open Function Set Topology MulAction MeasureTheory

noncomputable section

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SigmaCompactSpace H]
  [TopologicalSpace K] [T2Space K] [BaireSpace K] [MulAction H K] [ContinuousSMul H K]

/-- A sigma-compact group acting transitively on a compact Hausdorff
model gives the true topological quotient by its actual stabilizer. -/
def compactStabilizerCosetHomeomorph (k : K) (ht : ∀ x y : K, ∃ h : H, h • x = y) :
    (H ⧸ stabilizer H k) ≃ₜ K := by
  let _ : IsPretransitive H K := ⟨ht⟩
  let f := ofQuotientStabilizer H k
  let q : H → H ⧸ stabilizer H k := QuotientGroup.mk
  have hs : Surjective f := fun z => by
    obtain ⟨g,hg⟩ := ht k z
    exact ⟨q g,hg⟩
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_id.smul continuous_const)
  have ho : IsOpenMap f := by
    intro V hV
    have he : f '' V = (fun g : H => g • k) '' (q ⁻¹' V) := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective v
        exact ⟨g,hv,rfl⟩
      · rintro ⟨g,hg,rfl⟩
        exact ⟨q g,hg,rfl⟩
    rw [he]
    exact isOpenMap_smul_of_sigmaCompact _ _ (hV.preimage QuotientGroup.continuous_mk)
  exact (Equiv.ofBijective f ⟨injective_ofQuotientStabilizer H k,hs⟩).toHomeomorphOfContinuousOpen hf ho

theorem compactStabilizerCosetHomeomorph_smul (k : K) (ht : ∀ x y : K, ∃ h : H, h • x = y)
    (h : H) (z : H ⧸ stabilizer H k) :
    compactStabilizerCosetHomeomorph k ht (h • z) = h • compactStabilizerCosetHomeomorph k ht z :=
  ofQuotientStabilizer_smul H k h z

variable {G Y U : Type*} [Group G] [Group U] [TopologicalSpace G] [MulAction G Y]

omit [SigmaCompactSpace H] [BaireSpace K] [T2Space K] [ContinuousSMul H K] [TopologicalSpace K] in
/-- Freeness of the open central fiber in the kernel and discreteness
of the downstairs stabilizer imply discreteness of the actual upstairs
point stabilizer. Discrete components of the full kernel are allowed. -/
theorem discrete_stabilizer_of_open_free_fiber (p : H →* G) (hp : Continuous p)
    (i : U →* p.ker) (ho : IsOpen (i.range : Set p.ker)) (π : K → Y)
    (hπ : ∀ (h : H) k, π (h • k) = p h • π k) (k₀ : K) [DiscreteTopology (stabilizer G (π k₀))]
    (hfree : ∀ u : U, (i u).val • k₀ = k₀ → u = 1) :
    DiscreteTopology (stabilizer H k₀) := by
  refine discrete_lift_stabilizer p hp (stabilizer G (π k₀)) (stabilizer H k₀) ?_ i.range ho ?_
  · intro h hh
    exact (hπ h k₀).symm.trans (congrArg π (mem_stabilizer_iff.mp hh))
  · rintro _ ⟨u,rfl⟩ hu
    rw [hfree u (mem_stabilizer_iff.mp hu),map_one]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set AddCircle

noncomputable section

/-- A continuous scalar character of the circle has an integer frequency.
A nonzero Fourier coefficient forces its translated coefficient to have
exactly that character. -/
theorem circle_character_zpow (χ : ContinuousMonoidHom Circle Circle) :
    ∃ k : ℤ, ∀ z : Circle, χ z = z^k := by
  let T := AddCircle (1:ℝ)
  let e : T → Circle := AddCircle.toCircle
  have he : Continuous e := AddCircle.continuous_toCircle
  let g : C(T,ℂ) := ⟨fun x => (χ (e x):ℂ),continuous_subtype_val.comp (χ.continuous.comp he)⟩
  have hcoeff : ∃ k : ℤ, fourierCoeff g k ≠ 0 := by
    by_contra! h
    have hzero : fourierCoeff g = 0 := funext h
    have hs : Summable (fourierCoeff g) := hzero ▸ summable_zero
    have hv := has_pointwise_sum_fourier_series_of_summable hs (0:T)
    simp only [h,zero_smul] at hv
    have hz : g 0 = 0 := hv.unique hasSum_zero
    change (χ (AddCircle.toCircle (0:T)) : ℂ) = 0 at hz
    simp at hz
  obtain ⟨k,hk⟩ := hcoeff
  let d (x : T) := (e x)^(-k)*χ (e x)
  have headd (x y : T) : e (x+y) = e x*e y := AddCircle.toCircle_add x y
  have hm (x y : T) : d (x+y) = d x*d y := by
    simp only [d,headd,mul_zpow,map_mul]
    ac_rfl
  have hI : (∫ x : T, (d x:ℂ) ∂haarAddCircle) ≠ 0 := by
    convert hk using 1
    change (∫ x : T, (d x:ℂ) ∂haarAddCircle) = ∫ x : T, (fourier (-k) x) • g x ∂haarAddCircle
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [d,Circle.coe_mul,fourier_apply,toCircle_zsmul,smul_eq_mul]; rfl
  have hd (s : T) : d s = 1 := by
    let I := ∫ x : T, (d x:ℂ) ∂haarAddCircle
    have h : I = (d s:ℂ)*I := calc
      _ = ∫ x : T, (d (s+x):ℂ) ∂haarAddCircle := (integral_add_left_eq_self (fun x : T => (d x:ℂ)) s).symm
      _ = (d s:ℂ)*I := by simp_rw [hm,Circle.coe_mul]; exact integral_const_mul _ _
    exact Circle.ext (mul_right_cancel₀ hI (h.symm.trans (one_mul _).symm))
  refine ⟨k,fun z => ?_⟩
  obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective z
  rw [AddCircle.homeomorphCircle_apply] at hx
  have hz := hd x
  change AddCircle.toCircle x ^ (-k) * χ (AddCircle.toCircle x) = 1 at hz
  rw [hx,zpow_neg] at hz
  exact (inv_mul_eq_one.mp hz).symm

/-- A continuous character on a finite product is a single integer
monomial in its coordinates. -/
theorem torus_character_powers {ι : Type*} [Fintype ι] (χ : ContinuousMonoidHom (ι → Circle) Circle) :
    ∃ k : ι → ℤ, ∀ z, χ z = ∏ i, z i ^ k i := by
  classical
  let e (i : ι) : ContinuousMonoidHom Circle (ι → Circle) := ⟨MonoidHom.mulSingle (fun _ : ι => Circle) i,by
    exact continuous_mulSingle (A := fun _ : ι => Circle) i⟩
  choose k hk using fun i => circle_character_zpow (χ.comp (e i))
  refine ⟨k,fun z => ?_⟩
  calc
    χ z = χ (∏ i, Pi.mulSingle i (z i)) := congrArg χ (Finset.univ_prod_mulSingle z).symm
    _ = ∏ i, χ (Pi.mulSingle i (z i)) := map_prod χ _ _
    _ = _ := Finset.prod_congr rfl fun i _ => hk i (z i)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

noncomputable section

variable {G ι : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [Fintype ι]

/-- Independent scalar coordinates give the entire torus. A missing point
would be detected by a character on the compact quotient, whose pullback
to the ambient torus is an integer relation on the image. -/
theorem torus_surjective_of_no_integer_relation (p : ContinuousMonoidHom G (ι → Circle))
    (hi : ∀ k : ι → ℤ, (∀ g, ∏ i, p g i ^ k i = 1) → ∀ i, k i = 0) : Surjective p := by
  classical
  let R := p.toMonoidHom.range
  let : IsClosed (R : Set (ι → Circle)) := (isCompact_range p.continuous).isClosed
  let Q := (ι → Circle) ⧸ R
  let : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric _
  let q : ContinuousMonoidHom (ι → Circle) Q := ⟨QuotientGroup.mk' R,QuotientGroup.continuous_mk⟩
  intro y
  by_contra hy
  have hq : q y ≠ 1 := fun h => hy ((QuotientGroup.eq_one_iff y).mp h)
  obtain ⟨χ,hχ⟩ := compact_character_separates hq
  obtain ⟨k,hk⟩ := torus_character_powers (χ.comp q)
  have hr (g : G) : q (p g) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  have hz := hi k (fun g => by rw [←hk]; change χ (q (p g)) = 1; rw [hr,map_one])
  apply hχ
  change (χ.comp q) y = 1
  simp only [hk,hz,zpow_zero,Finset.prod_const_one]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Submodule

noncomputable section

variable {d : Type*} [Fintype d]

/-- Integer frequencies annihilating the specified subset of a finite torus. -/
def torusAnnihilator (U : Set (d → Circle)) : Submodule ℤ (d → ℤ) := {
  carrier := {k | ∀ z ∈ U, ∏ i, z i ^ k i = 1}, add_mem' := fun {k l} hk hl z hz => by simp only [Pi.add_apply,zpow_add,Finset.prod_mul_distrib,hk z hz,hl z hz,one_mul]
  zero_mem' := fun z _ => by simp
  smul_mem' := fun t k hk z hz => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_comm t,zpow_mul,Finset.prod_zpow,hk z hz,one_zpow] }

/-- A closed subgroup of a finite torus is cut out by finitely many
integer monomials. Separation is on the compact quotient and finite
generation is in the integer frequency lattice. -/
theorem closed_torus_finite_equations (U : Subgroup (d → Circle)) (hU : IsClosed (U : Set (d → Circle))) :
    ∃ K : Finset (d → ℤ), ∀ z, z ∈ U ↔ ∀ k ∈ K, ∏ i, z i ^ k i = 1 := by
  classical
  let A := torusAnnihilator (U : Set (d → Circle))
  obtain ⟨K,hK⟩ := IsNoetherian.noetherian A
  refine ⟨K,fun z => ⟨fun hz k hk => ?_,fun h => ?_⟩⟩
  · have hkA : k ∈ A := hK ▸ Submodule.subset_span (R := ℤ) hk
    exact hkA z hz
  · by_contra hz
    let : IsClosed (U : Set (d → Circle)) := hU
    let : MetricSpace ((d → Circle) ⧸ U) := TopologicalSpace.metrizableSpaceMetric _
    let q : ContinuousMonoidHom (d → Circle) ((d → Circle) ⧸ U) := ⟨QuotientGroup.mk' U,QuotientGroup.continuous_mk⟩
    have hq : q z ≠ 1 := fun eq => hz ((QuotientGroup.eq_one_iff _).mp eq)
    obtain ⟨χ,hχ⟩ := compact_character_separates hq
    obtain ⟨k,hk⟩ := torus_character_powers (χ.comp q)
    have hkA : k ∈ A := by
      intro t ht
      rw [←hk t]
      change χ (q t) = 1
      rw [show q t = 1 from (QuotientGroup.eq_one_iff _).mpr ht,map_one]
    have hin : A ≤ torusAnnihilator {z} := by
      rw [←hK,Submodule.span_le]
      intro l hl y hy
      exact (mem_singleton_iff.mp hy).symm ▸ h l hl
    apply hχ
    change (χ.comp q) z = 1
    rw [hk]
    exact (hin hkA) z (mem_singleton _)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

variable {H B V : Type*} [Group H] [Group B] [Group V] (p : H →* B) (e : p.ker →* V)
  (z : V →* p.ker) (hz : LeftInverse e z)

abbrev liftOriginLattice : Subgroup H := e.ker.map p.ker.subtype

/-- Inversion identifies the right-motion orbit with genuine left cosets;
right multiplication by time then becomes left translation by its inverse. -/
def liftOrbitPoint (g : H) : H ⧸ liftOriginLattice p e := QuotientGroup.mk g⁻¹

theorem liftOrbitPoint_eq (g h : H) :
    liftOrbitPoint p e g = liftOrbitPoint p e h ↔ ∃ k : p.ker, e k = 1 ∧ g = k.val*h := by
  change (QuotientGroup.mk g⁻¹ : H ⧸ liftOriginLattice p e) = QuotientGroup.mk h⁻¹ ↔ _
  rw [QuotientGroup.eq,inv_inv]
  constructor
  · rintro ⟨k,hk,he⟩
    exact ⟨k,hk,by change k.val = g*h⁻¹ at he; rw [he,inv_mul_cancel_right]⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k,hk,(mul_inv_cancel_right _ _).symm⟩

include hz in
/-- A base-kernel displacement can be replaced by its evaluated vertical
translation at the quotient level. -/
theorem liftOrbitPoint_kernel (k : p.ker) (g : H) :
    liftOrbitPoint p e (k.val*g) = liftOrbitPoint p e ((z (e k)).val*g) := by
  apply (liftOrbitPoint_eq p e _ _).mpr
  refine ⟨k*(z (e k))⁻¹,by rw [map_mul,map_inv,hz,mul_inv_cancel],?_⟩
  change k.val * g = (k.val * (z (e k)).val⁻¹)*((z (e k)).val*g)
  group

def liftCosetCoordinates (j : B → H) (w : B × V) : H ⧸ liftOriginLattice p e :=
  liftOrbitPoint p e ((z w.2).val * j w.1)

include hz in
theorem liftCosetCoordinates_bijective (j : B → H) (hj : RightInverse j p) : Bijective (liftCosetCoordinates p e z j) := by
  have hpk (k : p.ker) : p k.val = 1 := k.property
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ he
    obtain ⟨k,hk,h⟩ := (liftOrbitPoint_eq p e _ _).mp he
    change (z u).val*j x = k.val*((z v).val*j y) at h
    have hxy := congrArg p h
    change p ((z u).val*j x) = p (k.val*((z v).val*j y)) at hxy
    simp only [map_mul,hpk,one_mul] at hxy
    rw [hj x,hj y] at hxy
    subst y
    have hkv : z u = k*z v := Subtype.ext (mul_right_cancel (h.trans (mul_assoc _ _ _).symm))
    have huv := congrArg e hkv
    rw [map_mul,hz,hz,hk,one_mul] at huv
    rw [huv]
  · intro q
    induction q using Quotient.inductionOn' with
    | _ h =>
      let g := h⁻¹
      let x := p g
      let k : p.ker := ⟨g*(j x)⁻¹,by change p (g*(j x)⁻¹) = 1; rw [map_mul,map_inv p (j x),hj x]; exact mul_inv_cancel _⟩
      refine ⟨(x,e k),?_⟩
      change liftOrbitPoint p e ((z (e k)).val*j x) = _
      rw [←liftOrbitPoint_kernel p e z hz k]
      change QuotientGroup.mk ((g*(j x)⁻¹)*j x)⁻¹ = _
      rw [inv_mul_cancel_right]
      change QuotientGroup.mk h⁻¹⁻¹ = _
      rw [inv_inv]

/-- The section increment is the explicit skew multiplier for *any*
group element acting by left translation on the coset space. -/
def liftCosetIncrement (j : B → H) (hj : RightInverse j p) (g : H) (x : B) : p.ker :=
  ⟨j x*g*(j (x*p g))⁻¹,by change p (j x*g*(j (x*p g))⁻¹) = 1; rw [map_mul,map_mul,map_inv,hj,hj,mul_inv_cancel]⟩

include hz in
theorem liftCosetCoordinates_translation (j : B → H) (hj : RightInverse j p) (g : H) (x : B) (v : V) :
    g⁻¹ • liftCosetCoordinates p e z j (x,v) =
      liftCosetCoordinates p e z j (x*p g,v*e (liftCosetIncrement p j hj g x)) := by
  let k := liftCosetIncrement p j hj g x
  have h : (z v*k).val*j (x*p g) = ((z v).val*j x)*g := by
    change ((z v).val*(j x*g*(j (x*p g))⁻¹))*j (x*p g) = _
    group
  calc
    _ = liftOrbitPoint p e (((z v).val*j x)*g) := by rw [liftOrbitPoint,mul_inv_rev]; rfl
    _ = liftOrbitPoint p e ((z v*k).val*j (x*p g)) := congrArg _ h.symm
    _ = liftOrbitPoint p e ((z (e (z v*k))).val*j (x*p g)) := liftOrbitPoint_kernel p e z hz _ _
    _ = _ := by rw [map_mul,hz]; rfl

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

noncomputable section

variable {H B V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [CompactSpace B]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
  (p : H →* B) (e : p.ker →* V)

omit [IsTopologicalGroup H] [IsTopologicalGroup B] [CompactSpace B] [IsTopologicalGroup V] in
theorem liftOriginLattice_closed (hp : Continuous p) (he : Continuous e) :
    IsClosed (liftOriginLattice p e : Set H) :=
  (isClosed_singleton.preimage hp).isClosedMap_subtype_val _ (isClosed_singleton.preimage he)

omit [IsTopologicalGroup H] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [CompactSpace B]
    [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V] in
theorem liftOriginLattice_discrete [DiscreteTopology e.ker] : DiscreteTopology (liftOriginLattice p e) := by
  apply isDiscrete_iff_discreteTopology.mp
  exact (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology e.ker)).image
    (IsEmbedding.subtypeVal (p := fun g : H => g ∈ p.ker)).isInducing

omit [T2Space B] in
/-- A surjective open group projection to a compact base has a compact
set of lifts when the source is locally compact. -/
theorem compact_group_lifts [LocallyCompactSpace H] (hs : Surjective p) (ho : IsOpenMap p) :
    ∃ K : Set H, IsCompact K ∧ ∀ y : B, ∃ g ∈ K, p g = y := by
  classical
  obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : H)
  let W := p '' interior K
  have hW : IsOpen W := ho _ isOpen_interior
  have hW1 : 1 ∈ W := ⟨1,mem_interior_iff_mem_nhds.mpr h1,map_one _⟩
  let U (s : B) := (fun y : B => s⁻¹*y) ⁻¹' W
  have hU (s : B) : IsOpen (U s) := hW.preimage (continuous_const.mul continuous_id)
  have hc : (univ : Set B) ⊆ ⋃ s, U s := fun y _ => mem_iUnion.mpr ⟨y,by change y⁻¹*y ∈ W; rwa [inv_mul_cancel]⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hU hc
  choose b hb using hs
  let C := ⋃ t ∈ F, (fun k => b t*k) '' K
  have hC : IsCompact C := F.finite_toSet.isCompact_biUnion (fun t _ => hK.image (continuous_const.mul continuous_id))
  refine ⟨C,hC,fun y => ?_⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hF (mem_univ y))
  obtain ⟨htF,hty⟩ := mem_iUnion.mp ht
  obtain ⟨k,hk,hp⟩ := hty
  refine ⟨b t*k,mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨htF,⟨k,interior_subset hk,rfl⟩⟩⟩,?_⟩
  rw [map_mul,hb,hp,mul_inv_cancel_left]

omit [IsTopologicalGroup V] [T2Space V] [T2Space B] in
/-- The non-normal origin lattice is cocompact. A compact set of lifts
times the full compact fiber projects onto the entire coset space. -/
theorem liftCoset_compact [CompactSpace V] [LocallyCompactSpace H] (z : V →* p.ker) (hz : LeftInverse e z)
    (hzc : Continuous z) (hs : Surjective p) (ho : IsOpenMap p) : CompactSpace (H ⧸ liftOriginLattice p e) := by
  obtain ⟨K,hK,hcover⟩ := compact_group_lifts p hs ho
  let w (v : V × H) := liftOrbitPoint p e ((z v.1).val*v.2)
  have hw : Continuous w := QuotientGroup.continuous_mk.comp (((continuous_subtype_val.comp
    (hzc.comp continuous_fst)).mul continuous_snd).inv)
  apply isCompact_univ_iff.mp
  apply ((isCompact_univ.prod hK).image hw).of_isClosed_subset isClosed_univ
  rintro q _
  induction q using Quotient.inductionOn' with
  | _ g =>
    obtain ⟨s,hsK,hps⟩ := hcover (p g⁻¹)
    let n : p.ker := ⟨g⁻¹*s⁻¹,by change p (g⁻¹*s⁻¹) = 1; rw [map_mul,map_inv p s,hps,mul_inv_cancel]⟩
    refine ⟨(e n,s),⟨mem_univ _,hsK⟩,?_⟩
    change liftOrbitPoint p e ((z (e n)).val*s) = _
    rw [←liftOrbitPoint_kernel p e z hz n]
    change QuotientGroup.mk ((g⁻¹*s⁻¹)*s)⁻¹ = _
    rw [inv_mul_cancel_right,inv_inv]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Filter Function Topology

noncomputable section

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- A continuous right section near the identity with normalized value. -/
def HasLocalGroupSection (p : G →* B) : Prop :=
  ∃ (U : Set B) (hU : U ∈ 𝓝 1) (s : U → G), Continuous s ∧
    s ⟨1,mem_of_mem_nhds hU⟩ = 1 ∧ ∀ y : U, p (s y) = y.val

/-- Integer translates of one compact piece of a local section cover
a compact monothetic base. The lifting group need not first be shown
open or locally compact. -/
theorem compact_lifts_from_cyclic_section [CompactSpace B] [T2Space B] (p : G →* B) (τ : G)
    (hd : DenseRange (fun k : ℤ => (p τ)^k)) (hs : HasLocalGroupSection p) :
    ∃ L : Set G, IsCompact L ∧ ∀ b : B, ∃ g ∈ L, p g = b := by
  classical
  obtain ⟨U,hU,s,hs,_,hr⟩ := hs
  obtain ⟨Z,hZn,hZU,hZ⟩ := local_compact_nhds hU
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let k (y : Z) := s ⟨y.val,hZU y.property⟩
  let L₀ := range k
  have hL₀ : IsCompact L₀ := isCompact_range (hs.comp (continuous_subtype_val.subtype_mk _))
  have h1 : 1 ∈ interior Z := mem_interior_iff_mem_nhds.mpr hZn
  let W (n : ℤ) := (fun b : B => ((p τ)^n)⁻¹*b) ⁻¹' interior Z
  have hW (n : ℤ) : IsOpen (W n) := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hcover : (univ : Set B) ⊆ ⋃ n, W n := by
    intro b _
    let V := (fun y : B => y⁻¹*b) ⁻¹' interior Z
    have hV : IsOpen V := isOpen_interior.preimage (continuous_inv.mul continuous_const)
    have hb : b ∈ V := by change b⁻¹*b ∈ interior Z; rwa [inv_mul_cancel]
    obtain ⟨n,hn⟩ := hd.exists_mem_open hV ⟨b,hb⟩
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover W hW hcover
  let L := ⋃ n ∈ I, (fun g : G => τ^n*g) '' L₀
  refine ⟨L,I.finite_toSet.isCompact_biUnion (fun _ _ => hL₀.image (continuous_const.mul continuous_id)),?_⟩
  intro b
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hI (mem_univ b))
  obtain ⟨hnI,hn'⟩ := mem_iUnion.mp hn
  let y : Z := ⟨((p τ)^n)⁻¹*b,interior_subset hn'⟩
  refine ⟨τ^n*k y,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hnI,⟨k y,mem_range_self y,rfl⟩⟩⟩,?_⟩
  rw [map_mul,map_zpow,show p (k y) = y.val from hr _]
  exact mul_inv_cancel_left _ _

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology Real
open scoped BigOperators

noncomputable section

variable {d k : Type} [Fintype d] [Fintype k]

/-- The homomorphism cut out by the specified finite matrix of frequencies. -/
def torusFrequencyMap (a : k → d → ℤ) : ContinuousMonoidHom (d → Circle) (k → Circle) where
  toFun z j := ∏ i, z i ^ a j i
  map_one' := funext (fun _ => by simp)
  map_mul' x y := funext (fun _ => by simp [mul_zpow,Finset.prod_mul_distrib])
  continuous_toFun := continuous_pi (fun j => continuous_finsetProd _ (fun i _ => (continuous_apply i).zpow _))

private def angleMatrix (a : k → d → ℤ) : (d → ℝ) →ₗ[ℝ] (k → ℝ) where
  toFun x j := ∑ i, (a j i : ℝ)*x i
  map_add' x y := funext (fun j => by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib])
  map_smul' c x := funext (fun j => by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring))

private def expCoord {α : Type*} (x : α → ℝ) : α → Circle := fun i => Circle.exp (x i)
private def argCoord {α : Type*} (z : α → Circle) : α → ℝ := fun i => Complex.arg (z i)

omit [Fintype k] in
private theorem frequency_exp (a : k → d → ℤ) (x : d → ℝ) :
    torusFrequencyMap a (expCoord x) = expCoord (angleMatrix a x) := by
  funext j
  have h := congrArg Additive.toMul (map_sum Circle.expHom (fun i => (a j i : ℝ)*x i) Finset.univ)
  rw [toMul_sum] at h
  change Circle.exp (∑ i, (a j i : ℝ)*x i) = ∏ i, Circle.exp ((a j i : ℝ)*x i) at h
  change (∏ i, Circle.exp (x i) ^ a j i) = Circle.exp (∑ i, (a j i : ℝ)*x i)
  simpa only [Circle.exp_intCast_mul] using h.symm

private theorem argCoord_continuousAt {α : Type*} (z : α → Circle) (h : ∀ i, (z i : ℂ) ∈ Complex.slitPlane) :
    ContinuousAt argCoord z := by
  apply continuousAt_pi.mpr
  intro i
  have hc : Continuous (fun y : α → Circle => (y i : ℂ)) := continuous_subtype_val.comp (continuous_apply i)
  exact ContinuousAt.comp (f := fun y : α → Circle => (y i : ℂ)) (x := z) (Complex.continuousAt_arg (h i)) hc.continuousAt

/-- A finite matrix of integer characters has a continuous local section
onto its actual image, including when its real derivative has deficient
rank. Small principal arguments in the image lie in the exact linear range. -/
theorem torus_frequency_local_section (a : k → d → ℤ) :
    HasLocalGroupSection (torusFrequencyMap a).toMonoidHom.rangeRestrict := by
  classical
  let p := (torusFrequencyMap a).toMonoidHom.rangeRestrict
  let A := angleMatrix a
  have hp : Continuous p := (torusFrequencyMap a).continuous.subtype_mk _
  let _ : CompactSpace (torusFrequencyMap a).toMonoidHom.range := isCompact_iff_compactSpace.mp (isCompact_range (torusFrequencyMap a).continuous)
  have hop : IsOpenMap p := p.isOpenMap_of_sigmaCompact (torusFrequencyMap a).toMonoidHom.rangeRestrict_surjective hp
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let R := A.range.subtype.leftInverse
  let B := S.comp R
  have hB (x : d → ℝ) : A (B (A x)) = A x := by
    have hr := A.range.subtype.leftInverse_apply_of_inj A.range.ker_subtype (A.rangeRestrict x)
    have hs := LinearMap.congr_fun hS (A.rangeRestrict x)
    exact congrArg Subtype.val ((congrArg (fun v => A.rangeRestrict (S v)) hr).trans hs)
  let s (y : (torusFrequencyMap a).toMonoidHom.range) := expCoord (B (argCoord y.val))
  have h1 : s 1 = 1 := by
    have hl : argCoord ((1 : (torusFrequencyMap a).toMonoidHom.range).val) = 0 := funext (fun _ => Complex.arg_one)
    simp only [s,hl,map_zero]
    exact funext (fun _ => Circle.exp_zero)
  have hsl : ∀ᶠ y : (torusFrequencyMap a).toMonoidHom.range in 𝓝 1, ∀ i, (y.val i : ℂ) ∈ Complex.slitPlane := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hα := argCoord_continuousAt (1 : d → Circle) (fun _ => Complex.one_mem_slitPlane)
  have hα₁ : argCoord (1 : d → Circle) = 0 := funext (fun _ => Complex.arg_one)
  have hbox : ∀ᶠ z : d → Circle in 𝓝 1, ∀ i, A (argCoord z) i ∈ Ioo (-π) π := by
    apply Filter.eventually_all.mpr
    intro i
    have h₀ : A (argCoord (1 : d → Circle)) i = 0 := by rw [hα₁,map_zero]; rfl
    apply (((continuous_apply i).comp A.continuous_of_finiteDimensional).continuousAt.comp hα).preimage_mem_nhds
    change Ioo (-π) π ∈ 𝓝 (A (argCoord (1 : d → Circle)) i)
    rw [h₀]
    exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  have hright : ∀ᶠ y in 𝓝 1, p (s y) = y := by
    rw [←map_one p,←hop.map_nhds_eq hp.continuousAt]
    change ∀ᶠ z in 𝓝 1, p (s (p z)) = p z
    filter_upwards [hbox] with z hz
    have hze : expCoord (argCoord z) = z := funext (fun i => Circle.exp_arg (z i))
    have hpz : (p z).val = expCoord (A (argCoord z)) :=
      (congrArg (torusFrequencyMap a) hze.symm).trans (frequency_exp a (argCoord z))
    have hlog : argCoord (p z).val = A (argCoord z) := by
      rw [hpz]
      exact funext (fun i => Circle.arg_exp (hz i).1 (hz i).2.le)
    apply Subtype.ext
    exact (frequency_exp a _).trans ((congrArg expCoord ((congrArg (fun v => A (B v)) hlog).trans (hB _))).trans hpz.symm)
  let U := {y : (torusFrequencyMap a).toMonoidHom.range | (∀ i, (y.val i : ℂ) ∈ Complex.slitPlane) ∧ p (s y) = y}
  have hU : U ∈ 𝓝 1 := hsl.and hright
  refine ⟨U,hU,fun y => s y.val,?_,h1,fun y => y.property.2⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  have hsub : Continuous (fun t : U => t.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have ht := ContinuousAt.comp (f := fun t : U => t.val.val) (x := y)
    (argCoord_continuousAt y.val.val y.property.1) hsub.continuousAt
  have he : Continuous (expCoord (α := d)) := continuous_pi (fun i => Circle.exp.continuous.comp (continuous_apply i))
  exact he.continuousAt.comp (B.continuous_of_finiteDimensional.continuousAt.comp ht)

end

end OddLogChowla

end
