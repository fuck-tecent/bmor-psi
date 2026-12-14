import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactLatticeWitness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

section

namespace OddLogChowla

open Set Function
open scoped Pointwise

variable {H A : Type*} [Group H] [CommGroup A]

/-- Ordered lifts of a finite family, allowing a noncommutative group
upstairs even though its graded quotient is abelian. -/
def orderedGroupProduct : {n : ℕ} → (Fin n → H) → H
  | 0, _ => 1
  | _n+1, f => f 0 * orderedGroupProduct (fun i => f i.succ)

theorem map_orderedGroupProduct (p : H →* A) {n : ℕ} (f : Fin n → H) :
    p (orderedGroupProduct f) = ∏ i, p (f i) := by
  induction n with
  | zero => simp [orderedGroupProduct]
  | succ n ih => rw [orderedGroupProduct,map_mul,ih,Fin.prod_univ_succ]

theorem orderedGroupProduct_mem (Λ : Subgroup H) {n : ℕ} (f : Fin n → H) (hf : ∀ i, f i ∈ Λ) :
    orderedGroupProduct f ∈ Λ := by
  induction n with
  | zero => exact Λ.one_mem
  | succ n ih => exact Λ.mul_mem (hf 0) (ih _ (fun i => hf i.succ))

variable [TopologicalSpace H] [IsTopologicalGroup H]

theorem continuous_orderedGroupProduct {X : Type*} [TopologicalSpace X] {n : ℕ} (f : Fin n → X → H)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => orderedGroupProduct (fun i => f i x)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (hf 0).mul (ih (fun i => f i.succ) (fun i => hf i.succ))

/-- Lift compact representatives by adjoining a finite box of real
commutator curves with lattice endpoints. Only the images of the curves
in the graded quotient have to be one-parameter homomorphisms. -/
theorem compact_lattice_box_step (Λ : Subgroup H) (p : H →* A) (m : ℕ) (c : Fin m → ℝ → H)
    (hc : ∀ i, Continuous (c i)) (hend : ∀ i, c i 1 ∈ Λ) (α : Fin m → Multiplicative ℝ →* A)
    (hα : ∀ i t, p (c i t) = α i (Multiplicative.ofAdd t))
    (hgen : ∀ x : H, ∃ t : Fin m → ℝ, p x = ∏ i, α i (Multiplicative.ofAdd (t i)))
    (K : Set H) (hK : IsCompact K) (hker : ∀ x ∈ p.ker, ∃ k ∈ K, k⁻¹*x ∈ Λ) :
    ∃ L : Set H, IsCompact L ∧ ∀ x : H, ∃ k ∈ L, k⁻¹*x ∈ Λ := by
  let B := pi (univ : Set (Fin m)) (fun _ => Icc (0:ℝ) 1)
  let F (t : Fin m → ℝ) := orderedGroupProduct (fun i => c i (t i))
  have hF : Continuous F := continuous_orderedGroupProduct _ (fun i => (hc i).comp (continuous_apply i))
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine ⟨(F '' B)*K,(hB.image hF).mul hK,?_⟩
  intro x
  obtain ⟨t,ht⟩ := hgen x
  let r (i : Fin m) := Int.fract (t i)
  let z (i : Fin m) := ⌊t i⌋
  let l := orderedGroupProduct (fun i => (c i 1)^z i)
  have hl : l ∈ Λ := orderedGroupProduct_mem Λ _ (fun i => Λ.zpow_mem (hend i) _)
  have hpow (i : Fin m) (k : ℤ) : α i (Multiplicative.ofAdd (k:ℝ)) = (p (c i 1))^k := by
    rw [hα,← map_zpow,← ofAdd_zsmul,zsmul_eq_mul,mul_one]
  have hr (i : Fin m) : α i (Multiplicative.ofAdd (t i)) = p (c i (r i))*p ((c i 1)^z i) := by
    rw [hα,map_zpow,←hpow,←map_mul,← ofAdd_add]
    exact congrArg (fun v : ℝ => α i (Multiplicative.ofAdd v)) (Int.fract_add_floor (t i)).symm
  have hp : p x = p (F r)*p l := by
    change p x = p (orderedGroupProduct _)*p (orderedGroupProduct _)
    rw [ht,map_orderedGroupProduct,map_orderedGroupProduct,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hr i)
  have hv : (F r)⁻¹*x*l⁻¹ ∈ p.ker := by
    change p ((F r)⁻¹*x*l⁻¹) = 1
    rw [map_mul,map_mul,map_inv,map_inv,hp,inv_mul_cancel_left,mul_inv_cancel]
  obtain ⟨k,hk,hv'⟩ := hker _ hv
  have hrB : r ∈ B := fun i _ => ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  refine ⟨F r*k,Set.mul_mem_mul (mem_image_of_mem F hrB) hk,?_⟩
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] using Λ.mul_mem hv' hl

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

variable {G M A : Type*} [Group G] [Group M] [CommGroup A] {ι : Type*} [Fintype ι]

/-- The ordered product of a finite commuting family of homomorphisms
is itself a homomorphism on the product of the parameter groups. -/
noncomputable def finiteFlowProduct (h : ι → M →* A) : (ι → M) →* A where
  toFun t := ∏ i, h i (t i)
  map_one' := by simp
  map_mul' := by intro x y; simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib]

theorem finiteFlowProduct_single [DecidableEq ι] (h : ι → M →* A) (i : ι) (x : M) :
    finiteFlowProduct h (Pi.mulSingle i x) = h i x := by
  change (∏ j, h j ((Pi.mulSingle i x : ι → M) j)) = h i x
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji,map_one]
  · simp

/-- If a finite family of real flows generates an actual central
subgroup, all its elements are finite products in a single fixed order.
This statement also applies to finite and torsion central quotients. -/
theorem central_flow_product_surjective (C : Subgroup G) (hC : C ≤ Subgroup.center G) (h : ι → M →* G)
    (hm : ∀ i t, h i t ∈ C) (hgen : C ≤ Subgroup.closure (range (fun z : ι × M => h z.1 z.2))) :
    letI : CommGroup C := { (inferInstance : Group C) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hC y.property) x.val) }
    Surjective (finiteFlowProduct (fun i => (h i).codRestrict C (hm i))) := by
  classical
  let _ : CommGroup C := { (inferInstance : Group C) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hC y.property) x.val) }
  let g := fun i => (h i).codRestrict C (hm i)
  let F := finiteFlowProduct g
  have hs : C ≤ (C.subtype.comp F).range := by
    refine hgen.trans ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨⟨i,x⟩,rfl⟩
    exact ⟨Pi.mulSingle i x,congrArg Subtype.val (finiteFlowProduct_single g i x)⟩
  intro c
  obtain ⟨t,ht⟩ := hs c.property
  exact ⟨t,Subtype.ext ht⟩

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology
open scoped Pointwise

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- The closed lower central layers, their closed lattice saturations
and compact representatives in the original layers. This formulation
can also be applied to the image lattice after passing to a quotient. -/
structure RationalLowerCentralSeries (Λ : Subgroup G) : Prop where
  layer_closed : ∀ n, IsClosed (((⊤ : Subgroup G).lowerCentralSeries n) : Set G)
  saturation_closed : ∀ n, IsClosed ((((⊤ : Subgroup G).lowerCentralSeries n) ⊔ Λ : Subgroup G) : Set G)
  representatives : ∀ n, ∃ K : Set ((⊤ : Subgroup G).lowerCentralSeries n), IsCompact K ∧
    ∀ x : (⊤ : Subgroup G).lowerCentralSeries n, ∃ k ∈ K, k.val⁻¹*x.val ∈ Λ

namespace RationalLowerCentralSeries

variable {Λ : Subgroup G}

theorem of_discrete_representatives [T2Space G] [DiscreteTopology Λ]
    (hr : ∀ n, ∃ K : Set ((⊤ : Subgroup G).lowerCentralSeries n), IsCompact K ∧
      ∀ x : (⊤ : Subgroup G).lowerCentralSeries n, ∃ k ∈ K, k.val⁻¹*x.val ∈ Λ) : RationalLowerCentralSeries Λ := by
  have h (n : ℕ) : IsClosed (((⊤ : Subgroup G).lowerCentralSeries n) : Set G) ∧
      IsClosed ((((⊤ : Subgroup G).lowerCentralSeries n) : Set G)*(Λ : Set G)) := by
    obtain ⟨K,hK,hcover⟩ := hr n
    have e := closed_and_cocompact_of_lattice_representatives Λ ((⊤ : Subgroup G).lowerCentralSeries n) K hK hcover
    exact ⟨e.1,e.2.1⟩
  refine ⟨fun n => (h n).1,fun n => ?_,hr⟩
  let C := (⊤ : Subgroup G).lowerCentralSeries n
  have he : ((C ⊔ Λ : Subgroup G) : Set G) = (C : Set G)*(Λ : Set G) := Set.ext fun _ => Subgroup.mem_sup_of_normal_left
  exact he ▸ (h n).2

omit [IsTopologicalGroup G] in
theorem compact_vertical (h : RationalLowerCentralSeries Λ) (n : ℕ) :
    CompactSpace (((⊤ : Subgroup G).lowerCentralSeries n) ⧸ Λ.subgroupOf ((⊤ : Subgroup G).lowerCentralSeries n)) := by
  obtain ⟨K,hK,hr⟩ := h.representatives n
  exact compact_quotient_of_representatives _ K hK hr

omit [IsTopologicalGroup G] in
theorem compact_coset (h : RationalLowerCentralSeries Λ) : CompactSpace (G ⧸ Λ) := by
  obtain ⟨K,hK,hr⟩ := h.representatives 0
  apply compact_quotient_of_representatives Λ (Subtype.val '' K) (hK.image continuous_subtype_val)
  intro x
  obtain ⟨k,hk,hx⟩ := hr ⟨x,Subgroup.mem_top x⟩
  exact ⟨k.val,mem_image_of_mem _ hk,hx⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- Quotienting by any one algebraic lower central layer preserves all
three rationality properties. The actual compact sets are mapped to
the appropriate subgroups, including above a disconnected quotient. -/
theorem map_layer (h : RationalLowerCentralSeries Λ) (p : G →* Q) (hp : IsQuotientMap p)
    (k : ℕ) (hker : p.ker = (⊤ : Subgroup G).lowerCentralSeries k) : RationalLowerCentralSeries (Λ.map p) := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  let M := (⊤ : Subgroup Q).lowerCentralSeries
  have hmap (n : ℕ) : (L n).map p = M n := by
    change ((⊤ : Subgroup G).lowerCentralSeries n).map p = _
    rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr hp.surjective]
  have hs (n : ℕ) : L n ⊔ L k = L (min n k) := by
    rcases le_total n k with hk | hn
    · rw [min_eq_left hk,sup_eq_left.mpr ((⊤ : Subgroup G).lowerCentralSeries_antitone hk)]
    · rw [min_eq_right hn,sup_eq_right.mpr ((⊤ : Subgroup G).lowerCentralSeries_antitone hn)]
  constructor
  · intro n
    apply hp.isClosed_preimage.mp
    change IsClosed (((M n).comap p) : Set G)
    rw [←hmap,Subgroup.comap_map_eq,hker,show (⊤ : Subgroup G).lowerCentralSeries k = L k from rfl,hs]
    exact h.layer_closed _
  · intro n
    apply hp.isClosed_preimage.mp
    change IsClosed ((((M n) ⊔ Λ.map p).comap p) : Set G)
    rw [←hmap,←Subgroup.map_sup,Subgroup.comap_map_eq,hker,show (⊤ : Subgroup G).lowerCentralSeries k = L k from rfl,
      sup_right_comm,hs]
    exact h.saturation_closed _
  · intro n
    obtain ⟨K,hK,hr⟩ := h.representatives n
    let v (x : L n) : M n := ⟨p x.val,hmap n ▸ ⟨x.val,x.property,rfl⟩⟩
    have hv : Continuous v := (hp.continuous.comp continuous_subtype_val).subtype_mk _
    refine ⟨v '' K,hK.image hv,?_⟩
    intro x
    obtain ⟨w,hw,he⟩ := (show x.val ∈ (L n).map p from (hmap n).symm ▸ x.property)
    obtain ⟨z,hz,hzw⟩ := hr ⟨w,hw⟩
    exact ⟨v z,mem_image_of_mem _ hz,⟨z.val⁻¹*w,hzw,by simp only [map_mul,map_inv,he]; rfl⟩⟩

end RationalLowerCentralSeries

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology

variable {G Q : Type*} [Group G] [Group Q] {d : ℕ}

theorem map_latticeWord_generators (p : G →* Q) (hs : Surjective p) (a : G) (u : Fin d → Multiplicative ℝ →* G)
    (hf : Subgroup.closure (range (fun z : Option (Fin d) × ℝ => latticeWordLetter a u z.1 z.2)) = ⊤) :
    Subgroup.closure (range (fun z : Option (Fin d) × ℝ => latticeWordLetter (p a) (fun i => p.comp (u i)) z.1 z.2)) = ⊤ := by
  let f := fun z : Option (Fin d) × ℝ => latticeWordLetter a u z.1 z.2
  have he : (fun z : Option (Fin d) × ℝ => latticeWordLetter (p a) (fun i => p.comp (u i)) z.1 z.2) = p ∘ f := by
    funext ⟨j,x⟩
    cases j <;> rfl
  rw [he,range_comp,←MonoidHom.map_closure,show Subgroup.closure (range f) = ⊤ from hf,Subgroup.map_top,
    MonoidHom.range_eq_top.mpr hs]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- One descending step of lattice rationality. The quotient is taken
by the next, already closed layer. The compact representatives in
this layer are obtained from the finite collection of commutator curves
with endpoints in the lattice. -/
theorem compact_lowerCentral_step_of_flows (n : ℕ) (a : G) (u : Fin d → Multiplicative ℝ →* G)
    (hu : ∀ k, Continuous (u k))
    (hgen : Subgroup.closure (range (fun z : Option (Fin d) × ℝ => latticeWordLetter a u z.1 z.2)) = ⊤)
    (Λ : Subgroup G) (ha : a ∈ Λ) (he : ∀ k, u k (Multiplicative.ofAdd 1) ∈ Λ)
    (hclosed : IsClosed (((⊤ : Subgroup G).lowerCentralSeries (n+2)) : Set G))
    (K : Set ((⊤ : Subgroup G).lowerCentralSeries (n+2))) (hK : IsCompact K)
    (hrep : ∀ x : (⊤ : Subgroup G).lowerCentralSeries (n+2), ∃ k ∈ K, k.val⁻¹*x.val ∈ Λ) :
    ∃ B : Set ((⊤ : Subgroup G).lowerCentralSeries (n+1)), IsCompact B ∧
      ∀ x : (⊤ : Subgroup G).lowerCentralSeries (n+1), ∃ k ∈ B, k.val⁻¹*x.val ∈ Λ := by
  classical
  let C := (⊤ : Subgroup G).lowerCentralSeries (n+2)
  let H := (⊤ : Subgroup G).lowerCentralSeries (n+1)
  let Q := G ⧸ C
  let p := QuotientGroup.mk' C
  let D := (⊤ : Subgroup Q).lowerCentralSeries (n+1)
  have hs := QuotientGroup.mk'_surjective C
  have hp : Continuous p := QuotientGroup.continuous_mk
  let _ : IsClosed (C : Set G) := hclosed
  have hmap (r : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries r).map p = (⊤ : Subgroup Q).lowerCentralSeries r := by
    rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr hs]
  have hnil : (⊤ : Subgroup Q).lowerCentralSeries (n+2) = ⊥ := by
    rw [←hmap,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  have hD : D ≤ Subgroup.center Q := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hnil
  let _ : CommGroup D := { (inferInstance : Group D) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hD y.property) x.val) }
  let U := fun i => p.comp (u i)
  have hU (i : Fin d) : Continuous (U i) := hp.comp (hu i)
  let I := (Fin (n+2) → Option (Fin d)) × Fin (n+2)
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let b (j : Fin m) (t : ℝ) : H := ⟨latticeWordAxis (n+1) a u (e j).1 (e j).2 t,latticeWordAxis_mem _ _ _ _ _ _⟩
  have hb (j : Fin m) : Continuous (b j) := (continuous_latticeWordAxis a u hu _ _ _).subtype_mk _
  have hb1 (j : Fin m) : b j 1 ∈ Λ.subgroupOf H := latticeWordAxis_endpoint Λ _ a ha u he _ _
  choose α hα using fun j : Fin m => latticeWordAxis_hom (p a) U hU (n+1) hnil (e j).1 (e j).2
  have hαD (j : Fin m) (t : Multiplicative ℝ) : α j t ∈ D := by
    exact (hα j (Multiplicative.toAdd t)) ▸ latticeWordAxis_mem (n+1) (p a) U (e j).1 (e j).2 _
  let w : H →* D := (p.comp H.subtype).codRestrict D (fun x => (hmap (n+1)).le ⟨x.val,x.property,rfl⟩)
  let β := fun j => (α j).codRestrict D (hαD j)
  have hw (j : Fin m) (t : ℝ) : w (b j t) = β j (Multiplicative.ofAdd t) :=
    Subtype.ext ((map_latticeWordAxis p _ a u _ _ t).trans (hα j t))
  have hall : D ≤ Subgroup.closure (range (fun z : Fin m × Multiplicative ℝ => α z.1 z.2)) := by
    refine (terminal_layer_flow_axes (p a) U hU n hnil (map_latticeWord_generators p hs a u hgen)).trans (Subgroup.closure_mono ?_)
    rintro _ ⟨⟨k,t⟩,rfl⟩
    refine ⟨(e.symm k,Multiplicative.ofAdd t),?_⟩
    change α (e.symm k) (Multiplicative.ofAdd t) = latticeWordAxis (n+1) (p a) U k.1 k.2 t
    rw [← hα,e.apply_symm_apply]
  have hsur := central_flow_product_surjective D hD α hαD hall
  have hprod (x : H) : ∃ t : Fin m → ℝ, w x = ∏ j, β j (Multiplicative.ofAdd (t j)) := by
    obtain ⟨v,hv⟩ := hsur (w x)
    exact ⟨fun j => Multiplicative.toAdd (v j),hv.symm⟩
  have hCH : C ≤ H := (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ (n+1))
  let inc : C → H := Subgroup.inclusion hCH
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  apply compact_lattice_box_step (Λ.subgroupOf H) w m b hb hb1 β hw hprod (inc '' K) (hK.image hinc)
  intro x hx
  have hpx : p x.val = 1 := congrArg Subtype.val (show w x = 1 from hx)
  have hmem : x.val ∈ C := (QuotientGroup.eq_one_iff x.val).mp hpx
  obtain ⟨k,hk,hkx⟩ := hrep ⟨x.val,hmem⟩
  exact ⟨inc k,mem_image_of_mem inc hk,hkx⟩

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- Compact representatives in the subgroup's own topology, with the
remaining factor in the original lattice. -/
def HasCompactLatticeRepresentatives (Λ H : Subgroup G) : Prop :=
  ∃ K : Set H, IsCompact K ∧ ∀ x : H, ∃ k ∈ K, k.val⁻¹*x.val ∈ Λ

omit [IsTopologicalGroup G] [T2Space G] in
theorem compact_lattice_representatives_bot (Λ : Subgroup G) : HasCompactLatticeRepresentatives Λ ⊥ := by
  refine ⟨{1},isCompact_singleton,fun x => ⟨1,rfl,?_⟩⟩
  have hx : x.val = 1 := x.property
  simpa only [hx,Subgroup.coe_one,inv_one,one_mul] using Λ.one_mem

/-- Compact lifts for an open surjection from a locally compact space.
No local or global section is required. -/
theorem compact_lifts_of_open_surjection {X Y : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X → Y) (ho : IsOpenMap p) (hs : Surjective p) :
    ∃ K : Set X, IsCompact K ∧ ∀ y, ∃ x ∈ K, p x = y := by
  classical
  choose K hK hnb using fun x : X => exists_compact_mem_nhds x
  let V (x : X) := p '' interior (K x)
  have hc : (univ : Set Y) ⊆ ⋃ x, V x := by
    intro y _
    obtain ⟨x,rfl⟩ := hs y
    exact mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hnb x),rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V (fun x => ho _ isOpen_interior) hc
  refine ⟨⋃ x ∈ F, K x,F.isCompact_biUnion (fun x _ => hK x),fun y => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hF (mem_univ y))
  obtain ⟨hxF,w,hw,hy⟩ := mem_iUnion.mp hx
  exact ⟨w,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxF,interior_subset hw⟩⟩,hy⟩

omit [T2Space G] in
theorem compact_lattice_representatives_top [WeaklyLocallyCompactSpace G] (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)] :
    HasCompactLatticeRepresentatives Λ ⊤ := by
  obtain ⟨K,hK,hcover⟩ := compact_lifts_of_open_surjection (QuotientGroup.mk : G → G ⧸ Λ)
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap QuotientGroup.mk_surjective
  let inc (g : G) : (⊤ : Subgroup G) := ⟨g,Subgroup.mem_top g⟩
  have hc : Continuous inc := continuous_id.subtype_mk _
  refine ⟨inc '' K,hK.image hc,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := hcover (QuotientGroup.mk x.val)
  exact ⟨inc y,mem_image_of_mem inc hy,QuotientGroup.eq.mp he⟩

/-- Simultaneous descending induction constructs compact representatives
for each higher layer, using just lattice endpoints, discreteness, and
the algebraic termination of the lower central series. -/
theorem higher_compact_representatives_of_lattice_flows {d : ℕ} (s : ℕ)
    (hn : (⊤ : Subgroup G).lowerCentralSeries s = ⊥) (Λ : Subgroup G) [DiscreteTopology Λ]
    (a : G) (ha : a ∈ Λ) (u : Fin d → Multiplicative ℝ →* G) (hu : ∀ k, Continuous (u k))
    (he : ∀ k, u k (Multiplicative.ofAdd 1) ∈ Λ)
    (hg : Subgroup.closure (range (fun z : Option (Fin d) × ℝ => latticeWordLetter a u z.1 z.2)) = ⊤) (n : ℕ) :
    HasCompactLatticeRepresentatives Λ ((⊤ : Subgroup G).lowerCentralSeries (n+1)) := by
  let L := (⊤ : Subgroup G).lowerCentralSeries
  have desc (t : ℕ) : ∀ j, L (j+1+t) = ⊥ → HasCompactLatticeRepresentatives Λ (L (j+1)) := by
    induction t with
    | zero => intro j h; rw [Nat.add_zero] at h; rw [h]; exact compact_lattice_representatives_bot Λ
    | succ t ih =>
      intro j h
      obtain ⟨K,hK,hrep⟩ := ih (j+1) (by simpa only [Nat.add_succ,Nat.succ_add] using h)
      have hc := (closed_and_cocompact_of_lattice_representatives Λ (L (j+2)) K hK hrep).1
      exact compact_lowerCentral_step_of_flows j a u hu hg Λ ha he hc K hK hrep
  apply desc s n
  exact le_antisymm (((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_add_left s (n+1))).trans hn.le) bot_le

/-- For an ambient lattice letter, the finite flow hypothesis gives the
entire rational lower central series, including all closed saturations. -/
theorem rational_lowerCentral_of_lattice_flows [WeaklyLocallyCompactSpace G] {d : ℕ} (s : ℕ)
    (hn : (⊤ : Subgroup G).lowerCentralSeries s = ⊥) (Λ : Subgroup G) [DiscreteTopology Λ] [CompactSpace (G ⧸ Λ)]
    (a : G) (ha : a ∈ Λ) (u : Fin d → Multiplicative ℝ →* G) (hu : ∀ k, Continuous (u k))
    (he : ∀ k, u k (Multiplicative.ofAdd 1) ∈ Λ)
    (hg : Subgroup.closure (range (fun z : Option (Fin d) × ℝ => latticeWordLetter a u z.1 z.2)) = ⊤) :
    RationalLowerCentralSeries Λ := by
  apply RationalLowerCentralSeries.of_discrete_representatives
  intro n
  cases n with
  | zero => exact compact_lattice_representatives_top Λ
  | succ n => exact higher_compact_representatives_of_lattice_flows s hn Λ a ha u hu he hg n

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]

/-- A time and the identity component in a locally compact group have compact algebraic generators. -/
theorem compact_generators_of_component_and_time (a : G)
    (h : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) :
    ∃ C : Set G, IsCompact C ∧ Subgroup.closure C = ⊤ := by
  obtain ⟨K,hK,hn⟩ := exists_compact_mem_nhds (1:G)
  let C := insert a K
  let P := Subgroup.closure C
  have ho : IsOpen (P : Set G) := P.isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset hn (fun _ hx => Subgroup.subset_closure (mem_insert_of_mem _ hx)))
  have hcc := (show IsClopen (P : Set G) from ⟨P.isClosed_of_isOpen ho,ho⟩).connectedComponent_subset P.one_mem
  refine ⟨C,hK.insert _,top_unique ?_⟩
  rw [←h]
  exact (Subgroup.closure_le P).mpr (insert_subset (Subgroup.subset_closure (mem_insert _ _)) hcc)

/-- A closed cocompact subgroup of a compactly generated locally compact group
is compactly generated. The generators come from a bounded set of coset returns. -/
theorem compact_generators_of_cocompact_subgroup (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)]
    (hΛ : IsClosed (Λ : Set G)) (C : Set G) (hC : IsCompact C) (hg : Subgroup.closure C = ⊤) :
    ∃ F : Set Λ, IsCompact F ∧ Subgroup.closure F = ⊤ := by
  obtain ⟨R,hR,hr⟩ := compact_lifts_of_open_surjection (QuotientGroup.mk : G → G ⧸ Λ)
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
  let K := insert 1 R
  let A := insert 1 (C ∪ C⁻¹)
  have hK : IsCompact K := hR.insert _
  have hA : IsCompact A := (hC.union hC.inv).insert _
  have hK₁ : (1:G) ∈ K := mem_insert _ _
  have hA₁ : (1:G) ∈ A := mem_insert _ _
  let F : Set Λ := Subtype.val ⁻¹' (K⁻¹*(A*K))
  let L := Subgroup.closure F
  have hF : IsCompact F := hΛ.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.inv.mul (hA.mul hK))
  let covered (g : G) := ∃ (k : G) (_ : k ∈ K) (l : Λ), l ∈ L ∧ g = k*l.val
  have step (a : G) (ha : a ∈ A) (g : G) (h : covered g) : covered (a*g) := by
    obtain ⟨k,hk,l,hl,rfl⟩ := h
    obtain ⟨v,hv,he⟩ := hr (QuotientGroup.mk (a*k))
    have hvK : v ∈ K := mem_insert_of_mem _ hv
    let b : Λ := ⟨v⁻¹*(a*k),QuotientGroup.eq.mp he⟩
    have hb : b ∈ L := Subgroup.subset_closure (Set.mul_mem_mul (show v⁻¹ ∈ K⁻¹ by simpa only [Set.mem_inv,inv_inv] using hvK) (Set.mul_mem_mul ha hk))
    refine ⟨v,hvK,b*l,L.mul_mem hb hl,?_⟩
    change a*(k*l.val) = v*((v⁻¹*(a*k))*l.val)
    rw [←mul_assoc v,mul_inv_cancel_left,mul_assoc]
  have hall (g : G) : covered g := by
    refine Subgroup.closure_induction_left (s := C) (p := fun g _ => covered g)
      ⟨1,hK₁,1,L.one_mem,(one_mul _).symm⟩ ?_ ?_ (hg ▸ Subgroup.mem_top g)
    · exact fun a ha g _ h => step a (mem_insert_of_mem _ (Or.inl ha)) g h
    · exact fun a ha g _ h => step a⁻¹ (mem_insert_of_mem _ (Or.inr (by simpa only [Set.mem_inv,inv_inv] using ha))) g h
  refine ⟨F,hF,top_unique ?_⟩
  intro g _
  obtain ⟨k,hk,l,hl,he⟩ := hall g.val
  have hkl : k ∈ Λ := by
    have h := Λ.mul_mem g.property (Λ.inv_mem l.property)
    rwa [he,mul_inv_cancel_right] at h
  let b : Λ := ⟨k,hkl⟩
  have hb : b ∈ L := by
    apply Subgroup.subset_closure
    change k ∈ K⁻¹*(A*K)
    have h := Set.mul_mem_mul (show (1:G)⁻¹ ∈ K⁻¹ by simpa only [Set.mem_inv,inv_inv] using hK₁) (Set.mul_mem_mul hA₁ hk)
    simpa only [inv_one,one_mul] using h
  exact (show g = b*l from Subtype.ext he) ▸ L.mul_mem hb hl

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology

noncomputable section

/-- Uniformly over compact auxiliary parameters, a continuous family of characters
which kills a cocompact subgroup stays trivial near a trivial parameter. -/
theorem eventually_trivial_relative_character_family {V A G : Type*} [TopologicalSpace V] [TopologicalSpace A]
    [Group G] [TopologicalSpace G] (P : Subgroup G) (K : Set G) (hK : IsCompact K)
    (hr : ∀ g : G, ∃ k ∈ K, k⁻¹*g ∈ P) (T : Set A) (hT : IsCompact T)
    (φ : V → A → G →* Circle) (v₀ : V)
    (hc : Continuous (fun z : V × (A × G) => φ z.1 z.2.1 z.2.2))
    (h₀ : ∀ t ∈ T, ∀ k ∈ K, φ v₀ t k = 1)
    (hvan : ∀ᶠ v in 𝓝 v₀, ∀ t ∈ T, P ≤ (φ v t).ker) :
    ∀ᶠ v in 𝓝 v₀, ∀ t ∈ T, ∀ g : G, φ v t g = 1 := by
  let Arc := Circle.centeredArc (Real.pi/2)
  have h1 : (1 : Circle) ∈ Arc := by
    apply mem_of_mem_nhds
    simpa only [Nat.zero_add,pow_one] using (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial)
  obtain ⟨U,W,hU,_,hU₀,hW,hUW⟩ := generalized_tube_lemma (isCompact_singleton (x := v₀)) (hT.prod hK)
    ((Circle.isOpen_centeredArc _).preimage hc) (fun z hz => by
      obtain ⟨hv,ht,hk⟩ := hz
      change φ z.1 z.2.1 z.2.2 ∈ Arc
      rw [mem_singleton_iff.mp hv,h₀ _ ht _ hk]
      exact h1)
  filter_upwards [hU.mem_nhds (hU₀ (mem_singleton _)),hvan] with v hv hk
  intro t ht g
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  obtain ⟨r,hr',hd⟩ := hr (g^n)
  have hker := hk t ht hd
  have he : φ v t (g^n) = φ v t r := by
    change φ v t (r⁻¹*g^n) = 1 at hker
    rw [map_mul,map_inv,inv_mul_eq_one] at hker
    exact hker.symm
  rw [←map_pow,he]
  exact hUW (show (v,(t,r)) ∈ U ×ˢ W from ⟨hv,hW ⟨ht,hr'⟩⟩)

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous circle-valued map which is a homomorphism in each slot is
determined on subgroup rectangles by any topologically generating coordinate sets. -/
theorem multicharacter_trivial_on_generators (w : (ι → G) → Circle) (hw : Continuous w)
    (φ : (ι → G) → ι → G →* Circle) (hφ : ∀ f i x, φ f i x = w (update f i x))
    (H : ι → Subgroup G) (B : ι → Set G)
    (hgen : ∀ i, H i ≤ (Subgroup.closure (B i)).topologicalClosure)
    (hseed : ∀ f, (∀ i, f i ∈ B i) → w f = 1) :
    ∀ f, (∀ i, f i ∈ H i) → w f = 1 := by
  have step (s : Finset ι) : ∀ f, (∀ i ∈ s, f i ∈ H i) → (∀ i ∉ s, f i ∈ B i) → w f = 1 := by
    induction s using Finset.induction_on with
    | empty => exact fun f _ h => hseed f (fun i => h i (Finset.notMem_empty i))
    | @insert i s hi ih =>
      intro f hH hB
      have hc : Continuous (φ f i) := by
        change Continuous (fun x => φ f i x)
        simp_rw [hφ]
        exact hw.comp (continuous_const.update i continuous_id)
      have hker : B i ⊆ (φ f i).ker := by
        intro v hv
        change φ f i v = 1
        rw [hφ]
        refine ih (update f i v) (fun j hj => ?_) (fun j hj => ?_)
        · have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [update_of_ne hji]
          exact hH _ (Finset.mem_insert_of_mem hj)
        · by_cases hji : j = i
          · subst j
            simpa only [update_self] using hv
          · rw [update_of_ne hji]
            exact hB _ (fun h => (Finset.mem_insert.mp h).elim hji hj)
      have hall := (Subgroup.closure (B i)).topologicalClosure_minimal
        ((Subgroup.closure_le (φ f i).ker).mpr hker) (isClosed_eq hc continuous_const)
      have hf := hall (hgen i (hH i (Finset.mem_insert_self _ _)))
      change φ f i (f i) = 1 at hf
      simpa only [hφ,update_eq_self] using hf
  exact fun f hf => step Finset.univ f (fun i _ => hf i) (fun i hi => (hi (Finset.mem_univ i)).elim)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology

noncomputable section

variable {ι G V : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace V]

/-- A family of continuous multicharacters trivial on a cocompact subgroup rectangle
is trivial on the whole product near a trivial parameter. Both the group and the
subgroup are generated topologically by compact sets. -/
theorem eventually_trivial_cocompact_multicharacters (P : Subgroup G) (K : Set G) (hK : IsCompact K)
    (hr : ∀ g : G, ∃ k ∈ K, k⁻¹*g ∈ P) (C L : Set G) (hC : IsCompact C) (hL : IsCompact L)
    (hgen : (Subgroup.closure C).topologicalClosure = ⊤)
    (hLgen : P ≤ (Subgroup.closure L).topologicalClosure) (hLP : L ⊆ P)
    (w : V → (ι → G) → Circle) (φ : V → (ι → G) → ι → G →* Circle)
    (hφ : ∀ v f i g, φ v f i g = w v (update f i g))
    (hc : Continuous (fun z : V × (ι → G) => w z.1 z.2)) (v₀ : V) (h₀ : ∀ f, w v₀ f = 1)
    (hP : ∀ᶠ v in 𝓝 v₀, ∀ f, (∀ i, f i ∈ P) → w v f = 1) :
    ∀ᶠ v in 𝓝 v₀, ∀ f, w v f = 1 := by
  have step (s : Finset ι) : ∀ᶠ v in 𝓝 v₀, ∀ f, (∀ j ∉ s, f j ∈ P) → w v f = 1 := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [hP] with v hv
      exact fun f hf => hv f (fun i => hf i (Finset.notMem_empty i))
    | @insert i s _ ih =>
      let B (j : ι) := if j ∈ insert i s then C else L
      let H (j : ι) : Subgroup G := if j ∈ insert i s then ⊤ else P
      let T := Set.pi univ B
      have hT : IsCompact T := isCompact_univ_pi (fun j => by
        by_cases hj : j ∈ insert i s
        · simpa only [B,ite_eq_left hj] using hC
        · simpa only [B,ite_eq_right hj] using hL)
      have hB (f : ι → G) (hf : f ∈ T) {j : ι} (hj : j ∉ insert i s) : f j ∈ P := by
        apply hLP
        simpa only [B,ite_eq_right hj] using hf j (mem_univ j)
      have he := eventually_trivial_relative_character_family P K hK hr T hT (fun v f => φ v f i)
        v₀ (by
          simp_rw [hφ]
          exact hc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).update i
            (continuous_snd.comp continuous_snd))))
        (fun f _ g _ => (hφ v₀ f i g).trans (h₀ _)) (by
          filter_upwards [ih] with v hv
          intro f hf g hg
          change φ v f i g = 1
          rw [hφ]
          apply hv
          intro j hj
          by_cases hji : j = i
          · subst j
            simpa only [update_self] using hg
          · rw [update_of_ne hji]
            exact hB f hf (fun h => (Finset.mem_insert.mp h).elim hji hj))
      filter_upwards [he] with v hv
      have hall := multicharacter_trivial_on_generators (w v)
        (hc.comp (continuous_const.prodMk continuous_id)) (φ v) (hφ v) H B (fun j => by
          by_cases hj : j ∈ insert i s
          · simp only [B,H,ite_eq_left hj,hgen,le_refl]
          · simpa only [B,H,ite_eq_right hj] using hLgen) (fun f hfb => by
            have h := hv f (fun j _ => hfb j) (f i)
            simpa only [hφ,update_eq_self] using h)
      intro f hf
      apply hall f
      intro j
      by_cases hj : j ∈ insert i s
      · simp only [H,ite_eq_left hj,Subgroup.mem_top]
      · simpa only [H,ite_eq_right hj] using hf j hj
  filter_upwards [step Finset.univ] with v hv
  exact fun f => hv f (fun j hj => (hj (Finset.mem_univ j)).elim)

end

end OddLogChowla

end
