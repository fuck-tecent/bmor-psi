import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Mathlib.LinearAlgebra.Prod
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactLatticeWitness
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Connected.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocalAtTarget
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Group.Measure

section

namespace OddLogChowla

open Function Set MulAction
open scoped Pointwise

noncomputable section

variable {J U X Y : Type*} [Group J] [Group U] [MulAction J X] [MulAction U X] [SMulCommClass J U X]

/-- Translating a homogeneous subspace vertically translates its basepoint. -/
theorem smul_homogeneous_orbit (u : U) (x : X) : u • orbit J x = orbit J (u • x) := by
  ext y
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,smul_comm g u x⟩
  · rintro ⟨g,rfl⟩
    exact ⟨g • x,⟨g,rfl⟩,(smul_comm g u x).symm⟩

/-- The actual subgroup of vertical moves returning to the smaller
orbit is its setwise stabilizer, including all disconnected components. -/
theorem mem_vertical_orbit_stabilizer (u : U) (x : X) :
    u ∈ stabilizer U (orbit J x) ↔ u • x ∈ orbit J x := by
  rw [mem_stabilizer_iff,smul_homogeneous_orbit,orbit_eq_iff]

/-- Two vertical translates of a homogeneous subspace agree or are disjoint. -/
theorem homogeneous_vertical_translate_eq_of_inter (u : U) (x : X) {z : X}
    (hz : z ∈ u • orbit J x) (hx : z ∈ orbit J x) : u • orbit J x = orbit J x := by
  rw [smul_homogeneous_orbit] at hz ⊢
  exact (orbit_eq_iff.mpr hz).symm.trans (orbit_eq_iff.mpr hx)

variable [TopologicalSpace X] [ContinuousConstSMul U X]

/-- A closed homogeneous suborbit with finite-index vertical stabilizer
is open in an open saturated region. The proof uses its finite partition
by genuinely disjoint closed translates. -/
theorem isOpen_of_finite_vertical_translates (x : X) (hZ : IsClosed (orbit J x))
    [Finite (U ⧸ stabilizer U (orbit J x))] (ho : IsOpen (⋃ u : U, u • orbit J x)) : IsOpen (orbit J x) := by
  let Z := orbit J x
  let Q := U ⧸ stabilizer U Z
  let V := ofQuotientStabilizer U Z
  let q : U → Q := QuotientGroup.mk
  have h1 : V (q 1) = Z := one_smul U Z
  have hc (k : Q) : IsClosed (V k) := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective k
    exact hZ.smul u
  let W := ⋃ k : {k : Q // k ≠ q 1}, V k.val
  have hW : IsClosed W := isClosed_iUnion_of_finite (fun k => hc k.val)
  have he : Z = (⋃ u : U, u • Z) \ W := by
    ext z
    constructor
    · intro hz
      refine ⟨mem_iUnion.mpr ⟨1,(one_smul U Z).symm ▸ hz⟩,?_⟩
      intro hw
      obtain ⟨⟨k,hk⟩,hzk⟩ := mem_iUnion.mp hw
      obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective k
      exact hk (injective_ofQuotientStabilizer U Z ((homogeneous_vertical_translate_eq_of_inter u x hzk hz).trans h1.symm))
    · rintro ⟨hs,hw⟩
      obtain ⟨u,hu⟩ := mem_iUnion.mp hs
      by_cases h : q u = q 1
      · exact ((congrArg V h).trans h1) ▸ hu
      · exact False.elim (hw (mem_iUnion.mpr ⟨⟨q u,h⟩,hu⟩))
  rw [show orbit J x = Z from rfl,he]
  exact ho.sdiff hW

/-- One step of the central tower: openness of the projected suborbit
lifts to openness of this suborbit when the vertical index is finite. -/
theorem isOpen_homogeneous_suborbit_of_open_projection [TopologicalSpace Y]
    (p : X → Y) (hp : Continuous p) (hfix : ∀ (u : U) x, p (u • x) = p x)
    (hf : ∀ x z, p x = p z → ∃ u : U, u • x = z) (x : X)
    (hc : IsClosed (orbit J x)) [Finite (U ⧸ stabilizer U (orbit J x))]
    (ho : IsOpen (p '' orbit J x)) : IsOpen (orbit J x) := by
  apply isOpen_of_finite_vertical_translates (U := U) x hc
  have he : (⋃ u : U, u • orbit J x) = p ⁻¹' (p '' orbit J x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,y,hy,rfl⟩ := mem_iUnion.mp hz
      exact ⟨y,hy,(hfix u y).symm⟩
    · rintro ⟨y,hy,he⟩
      obtain ⟨u,rfl⟩ := hf y z he
      exact mem_iUnion.mpr ⟨u,y,hy,rfl⟩
  rw [he]
  exact ho.preimage hp

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Integer monomials already detect membership in every closed
subgroup of a finite torus, including the finite components. -/
theorem mem_iff_torus_relations (C : Subgroup (ι → Circle)) (hC : IsClosed (C : Set (ι → Circle))) (z : ι → Circle) :
    z ∈ C ↔ ∀ k ∈ torusAnnihilator (C : Set (ι → Circle)), ∏ i, z i ^ k i = 1 := by
  refine ⟨fun hz _ hk => hk z hz,?_⟩
  intro h
  obtain ⟨F,hF⟩ := closed_torus_finite_equations C hC
  exact (hF z).mpr (fun k hk => h k (fun w hw => (hF w).mp hw k hk))

/-- Reversing a strict inclusion of closed torus subgroups produces a
strict inclusion of their actual integer relation lattices. -/
theorem torusAnnihilator_strict {B C : Subgroup (ι → Circle)} (hC : IsClosed (C : Set (ι → Circle)))
    (h : C < B) : torusAnnihilator (B : Set (ι → Circle)) < torusAnnihilator (C : Set (ι → Circle)) := by
  refine lt_of_le_of_ne (fun k hk z hz => hk z (h.le hz)) ?_
  intro he
  apply h.not_ge
  intro z hz
  apply (mem_iff_torus_relations C hC z).mpr
  intro k hk
  exact (show k ∈ torusAnnihilator (B : Set (ι → Circle)) from he.symm ▸ hk) z hz

/-- Closed subgroups of any fixed finite-dimensional torus satisfy the
descending chain condition. Strict shrinkage is enough for induction,
even if it changes only a finite component. -/
theorem wellFounded_closed_torus_subgroups :
    WellFounded (fun C B : {S : Subgroup (ι → Circle) // IsClosed (S : Set (ι → Circle))} => C.val < B.val) :=
  Subrelation.wf (fun {C _B} h => torusAnnihilator_strict C.property h)
    (InvImage.wf (fun C : {S : Subgroup (ι → Circle) // IsClosed (S : Set (ι → Circle))} => torusAnnihilator (C.val : Set (ι → Circle)))
      (wellFounded_gt (α := Submodule ℤ (ι → ℤ))))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MulAction
open scoped Pointwise

noncomputable section

variable {G X Y U : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- A module of integer relations for closed homogeneous subspaces
through a fixed point. Along a central torus tower one appends the
relations on each actual vertical subgroup. -/
structure HomogeneousOrbitRelations (G : Type) [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] (x : X) where
  Coeff : Type
  [addGroup : AddCommGroup Coeff]
  [module : Module ℤ Coeff]
  [noetherian : IsNoetherian ℤ Coeff]
  relations : Subgroup G → Submodule ℤ Coeff
  antitone : ∀ J H : Subgroup G, orbit J x ⊆ orbit H x → relations H ≤ relations J
  reflect : ∀ J H : Subgroup G, IsCompact (orbit J x) → orbit J x ⊆ orbit H x →
    relations J = relations H → orbit J x = orbit H x

instance HomogeneousOrbitRelations.addGroupInstance :
    {G : Type} → [_inst : Group G] → {X : Type} → [_inst_1 : TopologicalSpace X] → [_inst_2 : MulAction G X] → {x : X} → (self : HomogeneousOrbitRelations G x) → AddCommGroup self.Coeff := @HomogeneousOrbitRelations.addGroup
instance HomogeneousOrbitRelations.moduleInstance :
    {G : Type} → [_inst : Group G] → {X : Type} → [_inst_1 : TopologicalSpace X] → [_inst_2 : MulAction G X] → {x : X} → (self : HomogeneousOrbitRelations G x) → Module ℤ self.Coeff := @HomogeneousOrbitRelations.module
instance HomogeneousOrbitRelations.noetherianInstance :
    ∀ {G : Type} [_inst : Group G] {X : Type} [_inst_1 : TopologicalSpace X] [_inst_2 : MulAction G X] {x : X} (self : HomogeneousOrbitRelations G x), IsNoetherian ℤ self.Coeff := @HomogeneousOrbitRelations.noetherian

/-- The point base of a finite tower has no nontrivial orbit inclusion. -/
def HomogeneousOrbitRelations.point [Subsingleton X] (x : X) : HomogeneousOrbitRelations G x where
  Coeff := Fin 0 → ℤ
  relations _ := ⊥
  antitone := fun _ _ _ => le_rfl
  reflect J H _ _ _ := by
    have hs (L : Subgroup G) : orbit L x = univ := eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ mem_orbit_self x)
    rw [hs J,hs H]

/-- Product relation modules remember each of their two factors. -/
private theorem factors_of_submodule_prod_eq {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℤ E] [Module ℤ F] {A B : Submodule ℤ E} {C D : Submodule ℤ F}
    (h : A.prod C = B.prod D) : A = B ∧ C = D := by
  constructor
  · ext z
    have he := SetLike.ext_iff.mp h (z,0)
    simpa only [Submodule.mem_prod,Submodule.zero_mem,and_true] using he
  · ext z
    have he := SetLike.ext_iff.mp h (0,z)
    simpa only [Submodule.mem_prod,Submodule.zero_mem,true_and] using he

/-- Proper inclusion of compact homogeneous subspaces is well-founded
when integer relations distinguish nested subspaces in a Noetherian module. -/
theorem HomogeneousOrbitRelations.wellFounded {x : X} (R : HomogeneousOrbitRelations G x) :
    WellFounded (fun J H : {J : Subgroup G // IsCompact (orbit J x)} => orbit J.val x ⊂ orbit H.val x) := by
  apply Subrelation.wf (r := InvImage (· > ·) (fun J : {J : Subgroup G // IsCompact (orbit J x)} => R.relations J.val)) ?_
    (InvImage.wf _ (wellFounded_gt (α := Submodule ℤ R.Coeff)))
  intro J H h
  exact lt_of_le_of_ne (R.antitone _ _ h.le) (fun he => h.ne (R.reflect _ _ J.property h.le he.symm))

variable [TopologicalSpace Y] [MulAction G Y] [Group U] [TopologicalSpace U] [CompactSpace U]
  [MulAction U X] [ContinuousSMul U X] [SMulCommClass G U X] [T2Space X]

/-- Extend the relation module by one central fiber embedded in a fixed
finite torus. Equality of both relation modules lifts equality of the
projected suborbits to equality upstairs, including disconnected fibers. -/
def HomogeneousOrbitRelations.extend {ι : Type} [Fintype ι] (x : X) (p : X → Y) (hp : Continuous p)
    (hpg : ∀ (g : G) z, p (g • z) = g • p z) (hf : ∀ z w, p z = p w → ∃ u : U, u • z = w)
    (i : U →* (ι → Circle)) (hi : Continuous i) (hinj : Injective i)
    (R : HomogeneousOrbitRelations G (p x)) : HomogeneousOrbitRelations G x := by
  let S (J : Subgroup G) := stabilizer U (orbit J x)
  let C (J : Subgroup G) := (S J).map i
  have hproj (J : Subgroup G) : p '' orbit J x = orbit J (p x) := by
    ext y
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,(hpg g.val x).symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g • x,⟨g,rfl⟩,hpg g.val x⟩
  have hS {J H : Subgroup G} (h : orbit J x ⊆ orbit H x) : S J ≤ S H :=
    fun u hu => (mem_vertical_orbit_stabilizer (J := H) u x).mpr (h ((mem_vertical_orbit_stabilizer (J := J) u x).mp hu))
  have hB {J H : Subgroup G} (h : orbit J x ⊆ orbit H x) : orbit J (p x) ⊆ orbit H (p x) := by
    rw [←hproj J,←hproj H]
    exact image_mono h
  have hclosed (J : Subgroup G) (hJ : IsCompact (orbit J x)) : IsClosed (C J : Set (ι → Circle)) := by
    have he : (S J : Set U) = (fun u : U => u • x) ⁻¹' orbit J x := Set.ext (fun u => mem_vertical_orbit_stabilizer u x)
    have hc : IsClosed (S J : Set U) := he ▸ hJ.isClosed.preimage (continuous_id.smul continuous_const)
    exact (hc.isCompact.image hi).isClosed
  refine {
    Coeff := R.Coeff × (ι → ℤ)
    module := Prod.instModule
    relations := fun J => (R.relations J).prod (torusAnnihilator (C J : Set (ι → Circle)))
    antitone := ?_
    reflect := ?_ }
  · intro J H h v hv
    exact ⟨R.antitone _ _ (hB h) hv.1,fun z hz => hv.2 z (Subgroup.map_mono (hS h) hz)⟩
  · intro J H hJ h he
    obtain ⟨heB,heC⟩ := factors_of_submodule_prod_eq he
    have heq := R.reflect _ _ (hproj J ▸ hJ.image hp) (hB h) heB
    have hvert : S H ≤ S J := by
      intro u hu
      have hm : i u ∈ C J := (mem_iff_torus_relations _ (hclosed J hJ) _).mpr (fun k hk =>
        (show k ∈ torusAnnihilator (C H : Set (ι → Circle)) from heC ▸ hk) _ (Subgroup.mem_map_of_mem i hu))
      obtain ⟨v,hv,hvu⟩ := hm
      exact hinj hvu ▸ hv
    apply Subset.antisymm h
    intro z hz
    have hm : p z ∈ p '' orbit J x := by
      rw [hproj J,heq,←hproj H]
      exact mem_image_of_mem p hz
    obtain ⟨y,hy,he⟩ := hm
    obtain ⟨u,rfl⟩ := hf y z he
    have heH := homogeneous_vertical_translate_eq_of_inter (J := H) u x (smul_mem_smul_set (h hy)) hz
    have hu : u ∈ S J := hvert (mem_stabilizer_iff.mpr heH)
    exact (mem_stabilizer_iff.mp hu) ▸ smul_mem_smul_set hy

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem bracket_dilates {N : Subgroup G} (hN : ⁅N,(⊤ : Subgroup G)⁆ ≤ Subgroup.center G)
    {v x y : G} (hv : v ∈ N) (b : G) (m p : ℕ) (hx : x*(v^m)⁻¹ ∈ Subgroup.center G)
    (hy : Group.Abelianization.of y = Group.Abelianization.of (b^p)) :
    ⁅x,y⁆ = ⁅v,b⁆^(m*p) := by
  have hc {a : G} (ha : a ∈ N) (t : G) : ⁅a,t⁆ ∈ Subgroup.center G :=
    hN (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top t))
  rw [terminal_bracket_of_lifts hx (hc (N.pow_mem hv m)) hy,
    ←(show Commute b ⁅v^m,b⁆ from Subgroup.mem_center_iff.mp (hc (N.pow_mem hv m) b) b).commutatorElement_pow_right,
    ←(show Commute v ⁅v,b⁆ from Subgroup.mem_center_iff.mp (hc hv b) v).commutatorElement_pow_left,pow_mul]

private def centralPowerPairs (S : Subgroup (G × G)) (p q : ℕ) : Subgroup G where
  carrier := {v | v ∈ Subgroup.center G ∧ (v^p,v^q) ∈ S}
  one_mem' := ⟨(Subgroup.center G).one_mem,by rw [one_pow,one_pow]; exact S.one_mem⟩
  mul_mem' := fun {v w} hv hw => by
    have h : Commute v w := Subgroup.mem_center_iff.mp hw.1 v
    exact ⟨(Subgroup.center G).mul_mem hv.1 hw.1,by rw [h.mul_pow,h.mul_pow]; exact S.mul_mem hv.2 hw.2⟩
  inv_mem' := fun {v} hv => ⟨(Subgroup.center G).inv_mem hv.1,by rw [inv_pow,inv_pow]; exact S.inv_mem hv.2⟩

/-- In a group of class at most n+1, horizontal (p,q) lifts into the
actual subgroup S give (p^(n+1),q^(n+1)) lifts of its last lower central
layer. The resulting pairs even belong to the same layer of S. -/
theorem pair_contains_terminal_lowerCentral (n : ℕ)
    (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥) (S : Subgroup (G × G)) (p q : ℕ)
    (h : HasHorizontalPairLifts S p q) :
    ∀ v ∈ (⊤ : Subgroup G).lowerCentralSeries n,
      (v^(p^(n+1)),v^(q^(n+1))) ∈ S.lowerCentralSeries n := by
  induction n generalizing G with
  | zero =>
    have hker : (Group.Abelianization.of : G →* _).ker = ⊥ := by rw [Group.Abelianization.ker_of]; exact hn
    have hi : Injective (Group.Abelianization.of : G →* _) := (MonoidHom.ker_eq_bot_iff _).mp hker
    intro v _
    obtain ⟨z,hz,hp,hq⟩ := h v
    simpa only [zero_add,pow_one,Subgroup.lowerCentralSeries_zero,←hi hp,←hi hq] using hz
  | succ n ih =>
    let N := (⊤ : Subgroup G).lowerCentralSeries n
    let K := (⊤ : Subgroup G).lowerCentralSeries (n+1)
    let f := QuotientGroup.mk' K
    have hf : Surjective f := QuotientGroup.mk'_surjective K
    have hK : K ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
    have hmap (j : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries j).map f =
        (⊤ : Subgroup (G ⧸ K)).lowerCentralSeries j := by
      rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr hf]
    have hnil : (⊤ : Subgroup (G ⧸ K)).lowerCentralSeries (n+1) = ⊥ := by
      rw [←hmap,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
    let D := centralPowerPairs (S.lowerCentralSeries (n+1)) (p^(n+1+1)) (q^(n+1+1))
    have hD : K ≤ D := by
      apply Subgroup.commutator_le.mpr
      intro v hv b _
      have hv' : f v ∈ (⊤ : Subgroup (G ⧸ K)).lowerCentralSeries n := hmap n ▸ ⟨v,hv,rfl⟩
      have hpair := ih hnil (S.map (f.prodMap f)) (h.map f hf) (f v) hv'
      rw [←S.map_lowerCentralSeries] at hpair
      obtain ⟨s,hs,he⟩ := hpair
      obtain ⟨t,ht,hp,hq⟩ := h b
      have hs₁ : s.1 * (v^(p^(n+1)))⁻¹ ∈ K := by
        rw [←div_eq_mul_inv]
        exact QuotientGroup.eq_iff_div_mem.mp ((congrArg Prod.fst he).trans (map_pow f _ _).symm)
      have hs₂ : s.2 * (v^(q^(n+1)))⁻¹ ∈ K := by
        rw [←div_eq_mul_inv]
        exact QuotientGroup.eq_iff_div_mem.mp ((congrArg Prod.snd he).trans (map_pow f _ _).symm)
      have hz := Subgroup.commutator_mem_commutator hs ht
      change (⁅s.1,t.1⁆,⁅s.2,t.2⁆) ∈ S.lowerCentralSeries (n+1) at hz
      rw [bracket_dilates (N := N) hK hv b (p^(n+1)) p (hK hs₁) hp,
        bracket_dilates (N := N) hK hv b (q^(n+1)) q (hK hs₂) hq] at hz
      exact ⟨hK (Subgroup.commutator_mem_commutator hv (Subgroup.mem_top b)),by
        simpa only [pow_succ p (n+1),pow_succ q (n+1)] using hz⟩
    exact fun _ hv => (hD hv).2

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

variable {G : Type*} [Group G]

/-- In any group, on each successive lower central quotient the two
dilation powers lift simultaneously to the matching layer of S. -/
theorem pair_lifts_lowerCentral_mod_next (n : ℕ) (S : Subgroup (G × G)) (p q : ℕ)
    (h : HasHorizontalPairLifts S p q) (v : G) (hv : v ∈ (⊤ : Subgroup G).lowerCentralSeries n) :
    ∃ z ∈ S.lowerCentralSeries n, z.1/(v^(p^(n+1))) ∈ (⊤ : Subgroup G).lowerCentralSeries (n+1) ∧
      z.2/(v^(q^(n+1))) ∈ (⊤ : Subgroup G).lowerCentralSeries (n+1) := by
  let K := (⊤ : Subgroup G).lowerCentralSeries (n+1)
  let f := QuotientGroup.mk' K
  have hf : Surjective f := QuotientGroup.mk'_surjective K
  have hm (j : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries j).map f =
      (⊤ : Subgroup (G ⧸ K)).lowerCentralSeries j := by
    rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr hf]
  have hnil : (⊤ : Subgroup (G ⧸ K)).lowerCentralSeries (n+1) = ⊥ := by
    rw [←hm,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  have hv' : f v ∈ (⊤ : Subgroup (G ⧸ K)).lowerCentralSeries n := hm n ▸ ⟨v,hv,rfl⟩
  have hl := pair_contains_terminal_lowerCentral n hnil _ p q (h.map f hf) _ hv'
  rw [←S.map_lowerCentralSeries] at hl
  obtain ⟨z,hz,he⟩ := hl
  exact ⟨z,hz,QuotientGroup.eq_iff_div_mem.mp ((congrArg Prod.fst he).trans (map_pow f _ _).symm),
    QuotientGroup.eq_iff_div_mem.mp ((congrArg Prod.snd he).trans (map_pow f _ _).symm)⟩

/-- Closed pair stabilizers also contain the weighted powers of the
topological closure of the last algebraic lower central layer. -/
theorem closed_pair_contains_terminal [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)
    (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥) (S : Subgroup (G × G))
    (hS : IsClosed (S : Set (G × G))) (p q : ℕ) (h : HasHorizontalPairLifts S p q)
    {v : G} (hv : v ∈ ((⊤ : Subgroup G).lowerCentralSeries n).topologicalClosure) :
    (v^(p^(n+1)),v^(q^(n+1))) ∈ S := by
  let D (x : G) := (x^(p^(n+1)),x^(q^(n+1)))
  have hD : Continuous D := (continuous_id.pow _).prodMk (continuous_id.pow _)
  have hsub : ((⊤ : Subgroup G).lowerCentralSeries n : Set G) ⊆ D ⁻¹' S := fun x hx =>
    S.lowerCentralSeries_le_self n (pair_contains_terminal_lowerCentral n hn S p q h x hx)
  exact (hS.preimage hD).closure_subset_iff.mpr hsub hv

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology
open scoped commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- With one connected argument, the algebraic commutator subgroup is
itself connected, before taking any topological closure. -/
theorem connected_commutator_of_left_connected (A B : Subgroup G) [ConnectedSpace A] :
    ConnectedSpace (⁅A,B⁆ : Subgroup G) := by
  let D := ⁅A,B⁆
  let I := Subgroup.connectedComponentOfOne D
  have hD : D ≤ I.map D.subtype := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    let f : A → D := fun t => ⟨⁅t.val,b⁆,Subgroup.commutator_mem_commutator t.property hb⟩
    have hf : Continuous f := (show Continuous (fun t : A => ⁅t.val,b⁆) by
      simp only [commutatorElement_def]
      fun_prop).subtype_mk _
    have h1 : f 1 = 1 := Subtype.ext (commutatorElement_one_left b)
    have hmem := hf.mapsTo_connectedComponent (1:A) (show (⟨a,ha⟩ : A) ∈ connectedComponent (1:A) by simp)
    rw [h1] at hmem
    exact ⟨f ⟨a,ha⟩,hmem,rfl⟩
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨(1:D),eq_univ_of_forall fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := hD x.property
  exact (Subtype.ext he : y = x) ▸ hy

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- One extra generator over a normal subgroup produces no further
commutators beyond those involving the normal subgroup. -/
theorem commutator_eq_of_one_extra_generator (A : Subgroup G) [A.Normal] (a : G)
    (hg : Subgroup.closure (insert a (A : Set G)) = ⊤) : commutator G = ⁅A,⊤⁆ := by
  let D := ⁅A,(⊤ : Subgroup G)⁆
  let p := QuotientGroup.mk' D
  have hc (x : G) (hx : x ∈ A) (y : G) : Commute (p x) (p y) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y))
  let E := insert a (A : Set G)
  have hr : Subgroup.closure (p '' E) = ⊤ := by
    rw [←MonoidHom.map_closure,show Subgroup.closure E = ⊤ from hg,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective D)]
  have hpair : (p '' E).Pairwise Commute := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact (hne rfl).elim
      · exact (hc y hy _).symm
    · exact hc x hx y
  have htop : IsMulCommutative (⊤ : Subgroup (G ⧸ D)) := hr ▸ Subgroup.isMulCommutative_closure hpair
  let : IsMulCommutative (G ⧸ D) := ⟨⟨fun x y => setLike_mul_comm (s := (⊤ : Subgroup (G ⧸ D))) (Subgroup.mem_top x) (Subgroup.mem_top y)⟩⟩
  exact le_antisymm (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (inferInstance : IsMulCommutative (G ⧸ D)))
    (Subgroup.commutator_mono le_top le_rfl)

theorem connected_lowerCentral_of_component_and_time (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (n : ℕ) :
    ConnectedSpace ((⊤ : Subgroup G).lowerCentralSeries (n+1)) := by
  let A := Subgroup.connectedComponentOfOne G
  let : A.Normal := ⟨fun x hx g => by
    have h : Continuous (fun z : G => g*z*g⁻¹) := (continuous_const.mul continuous_id).mul continuous_const
    have hmem := h.mapsTo_connectedComponent 1 hx
    change g*x*g⁻¹ ∈ connectedComponent (1:G)
    simpa only [mul_one,mul_inv_cancel] using hmem⟩
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1:G)))
  induction n with
  | zero =>
    rw [Subgroup.top_lowerCentralSeries_one,commutator_eq_of_one_extra_generator A a hg]
    exact connected_commutator_of_left_connected A ⊤
  | succ n ih =>
    let : ConnectedSpace ((⊤ : Subgroup G).lowerCentralSeries (n+1)) := ih
    exact connected_commutator_of_left_connected _ _

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology
open scoped Pointwise commutatorElement

noncomputable section

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

def horizontalOrbitGroup (p : G →* B) (a : G) : Subgroup G := (Subgroup.zpowers (p a)).topologicalClosure.comap p

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem time_mem_horizontalOrbitGroup (p : G →* B) (a : G) : a ∈ horizontalOrbitGroup p a :=
  (Subgroup.zpowers (p a)).le_topologicalClosure (Subgroup.mem_zpowers _)

def horizontalTimeSubgroup (p : G →* B) (a : G) : Subgroup (horizontalOrbitGroup p a) :=
  Subgroup.connectedComponentOfOne _ ⊔ Subgroup.zpowers ⟨a,time_mem_horizontalOrbitGroup p a⟩

/-- The actual connected commutator subgroup lies in the identity
component of the inverse image of the horizontal cyclic orbit. -/
theorem commutator_in_horizontal_component (p : G →* B) (a : G)
    (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) :
    commutator G ≤ (Subgroup.connectedComponentOfOne (horizontalOrbitGroup p a)).map (horizontalOrbitGroup p a).subtype := by
  let P := horizontalOrbitGroup p a
  have hconn := connected_lowerCentral_of_component_and_time a hgen 0
  rw [Nat.zero_add,Subgroup.top_lowerCentralSeries_one] at hconn
  let _ : ConnectedSpace (commutator G) := hconn
  have hle : commutator G ≤ P := fun x hx => by
    change p x ∈ (Subgroup.zpowers (p a)).topologicalClosure
    rw [show p x = 1 from Group.Abelianization.commutator_le_ker p hx]
    exact Subgroup.one_mem _
  let i := Subgroup.inclusion hle
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  intro x hx
  refine ⟨i ⟨x,hx⟩,?_,rfl⟩
  change i ⟨x,hx⟩ ∈ connectedComponent (1:P)
  exact (isPreconnected_range hi).subset_connectedComponent ⟨1,map_one i⟩ (mem_range_self _)

/-- The subgroup generated by the relative component and the original
time projects onto the entire closed horizontal orbit when the component
is open in its own group. This includes disconnected cyclic closures. -/
theorem horizontal_time_image (p : G →* B) (hp : IsOpenMap p) (a : G)
    (ho : IsOpen (Subgroup.connectedComponentOfOne (horizontalOrbitGroup p a) : Set (horizontalOrbitGroup p a))) :
    (horizontalTimeSubgroup p a).map (p.comp (horizontalOrbitGroup p a).subtype) =
      (Subgroup.zpowers (p a)).topologicalClosure := by
  let R := (Subgroup.zpowers (p a)).topologicalClosure
  let P := horizontalOrbitGroup p a
  let M := horizontalTimeSubgroup p a
  let q := p.subgroupComap R
  have hM : IsOpen (M : Set P) := Subgroup.isOpen_mono (show Subgroup.connectedComponentOfOne P ≤ M from le_sup_left) ho
  have hq : IsOpenMap q := hp.restrictPreimage (R : Set B)
  have hI : IsOpen (M.map q : Set R) := hq _ hM
  let I := M.map (p.comp P.subtype)
  have he : (I : Set B) = Subtype.val '' (M.map q : Set R) := by
    ext y
    constructor
    · rintro ⟨m,hm,rfl⟩
      exact ⟨q m,⟨m,hm,rfl⟩,rfl⟩
    · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
      exact ⟨m,hm,rfl⟩
  have hcl : IsClosed (I : Set B) := he ▸ (Subgroup.isClosed_topologicalClosure _).isClosedMap_subtype_val _ ((M.map q).isClosed_of_isOpen hI)
  have hpa : p a ∈ I := ⟨⟨a,time_mem_horizontalOrbitGroup p a⟩,
    (show Subgroup.zpowers (⟨a,time_mem_horizontalOrbitGroup p a⟩ : P) ≤ M from le_sup_right) (Subgroup.mem_zpowers _),rfl⟩
  exact le_antisymm (by rintro _ ⟨k,_,rfl⟩; exact k.property)
    ((Subgroup.zpowers (p a)).topologicalClosure_minimal (Subgroup.zpowers_le.mpr hpa) hcl)

/-- Exact reduction for the full horizontal quotient. Every point of
the closed inverse image is a time-component element times an actual
lattice element. The lattice may be non-normal. -/
theorem horizontal_reduction_eq_mul_lattice (p : G →* B) (hp : IsOpenMap p) (Λ : Subgroup G)
    (hk : p.ker = commutator G ⊔ Λ) (a : G)
    (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (ho : IsOpen (Subgroup.connectedComponentOfOne (horizontalOrbitGroup p a) : Set (horizontalOrbitGroup p a))) :
    let P := horizontalOrbitGroup p a
    let M := (horizontalTimeSubgroup p a).map P.subtype
    (P : Set G) = (M : Set G) * (Λ : Set G) := by
  intro P M
  have hc : commutator G ≤ M := (commutator_in_horizontal_component p a hgen).trans
    (Subgroup.map_mono (show Subgroup.connectedComponentOfOne P ≤ horizontalTimeSubgroup p a from le_sup_left))
  have hL : Λ ≤ p.ker := hk ▸ le_sup_right
  ext x
  constructor
  · intro hx
    have hi : p x ∈ (horizontalTimeSubgroup p a).map (p.comp P.subtype) := by
      rw [horizontal_time_image p hp a ho]
      exact hx
    obtain ⟨m,hm,he⟩ := hi
    have hker : m.val⁻¹*x ∈ p.ker := by
      change p (m.val⁻¹*x) = 1
      change p m.val = p x at he
      rw [map_mul,map_inv,he,inv_mul_cancel]
    obtain ⟨d,hd,l,hl,hdl⟩ := Subgroup.mem_sup_of_normal_left.mp (hk ▸ hker)
    refine ⟨m.val*d,M.mul_mem ⟨m,hm,rfl⟩ (hc hd),l,hl,?_⟩
    change (m.val*d)*l = x
    rw [mul_assoc,hdl,mul_inv_cancel_left]
  · rintro ⟨_,⟨m,_,rfl⟩,l,hl,rfl⟩
    have hlP : l ∈ P := by
      change p l ∈ (Subgroup.zpowers (p a)).topologicalClosure
      rw [show p l = 1 from hL hl]
      exact Subgroup.one_mem _
    exact P.mul_mem m.property hlP

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set MulAction

noncomputable section

/-- Invariant probability on a compact transitive space has full support.
A nonempty open set has finitely many translates covering the space. -/
theorem homogeneous_probability_open_pos {G Q : Type*} [Group G] [MulAction G Q]
    [TopologicalSpace Q] [ContinuousConstSMul G Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [MulAction.IsPretransitive G Q] (μ : Measure Q) [IsProbabilityMeasure μ]
    (hinv : ∀ g : G, MeasurePreserving (fun q : Q => g • q) μ μ) : μ.IsOpenPosMeasure := by
  classical
  refine ⟨fun U hU ⟨u,hu⟩ hzero => ?_⟩
  let V (g : G) := (fun x : Q => g • x) ⁻¹' U
  have hc : univ ⊆ ⋃ g : G, V g := by
    intro x _
    obtain ⟨g,hg⟩ := exists_smul_eq G x u
    exact mem_iUnion.mpr ⟨g,show g • x ∈ U from hg ▸ hu⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V (fun g => hU.preimage (continuous_const_smul g)) hc
  have hz (g : G) : μ (V g) = 0 := ((hinv g).measure_preimage hU.measurableSet.nullMeasurableSet).trans hzero
  have he : μ (univ : Set Q) ≤ 0 := calc
    _ ≤ μ (⋃ g ∈ t, V g) := measure_mono ht
    _ ≤ ∑ g ∈ t, μ (V g) := measure_biUnion_finset_le _ _
    _ = 0 := by simp [hz]
  simp at he

/-- Every orbit of an open subgroup on a homogeneous space is open.
Right multiplication by a coset representative and the quotient map are open. -/
theorem open_subgroup_orbit {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (Γ K : Subgroup H) (hK : IsOpen (K : Set H)) (q : H ⧸ Γ) : IsOpen (orbit K q) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  have he : orbit K (QuotientGroup.mk x : H ⧸ Γ) = QuotientGroup.mk '' ((fun g : H => g*x) '' (K : Set H)) := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨k.val*x,⟨k.val,k.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨⟨g,hg⟩,rfl⟩
  rw [he]
  exact QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_right x _ hK)

/-- If the generator of an ergodic translation belongs to an open
subgroup, that subgroup already acts transitively on the whole compact
homogeneous space, including its finite connected components. -/
theorem open_subgroup_transitive_of_ergodic {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (Γ K : Subgroup H) (hK : IsOpen (K : Set H)) [CompactSpace (H ⧸ Γ)]
    [MeasurableSpace (H ⧸ Γ)] [BorelSpace (H ⧸ Γ)] (μ : Measure (H ⧸ Γ)) [IsProbabilityMeasure μ]
    (hinv : ∀ g : H, MeasurePreserving (fun q : H ⧸ Γ => g • q) μ μ)
    (τ : K) (hE : Ergodic (fun q : H ⧸ Γ => τ.val • q) μ) :
    MulAction.IsPretransitive K (H ⧸ Γ) := by
  let : μ.IsOpenPosMeasure := homogeneous_probability_open_pos μ hinv
  have hfull (x : H ⧸ Γ) : μ (orbit K x)ᶜ = 0 := by
    have hO := open_subgroup_orbit Γ K hK x
    have hpre : (fun q : H ⧸ Γ => τ.val • q) ⁻¹' orbit K x = orbit K x := by
      ext q
      change (τ • q ∈ orbit K x) ↔ q ∈ orbit K x
      rw [←orbit_eq_iff,orbit_smul,orbit_eq_iff]
    exact (hE.measure_self_or_compl_eq_zero hO.measurableSet.nullMeasurableSet (by rw [hpre])).resolve_left
      (hO.measure_ne_zero μ ⟨x,mem_orbit_self _⟩)
  constructor
  intro x y
  change y ∈ orbit K x
  by_contra hn
  have hsub : orbit K y ⊆ (orbit K x)ᶜ := by
    intro z hz hz'
    exact hn (mem_orbit_trans (mem_orbit_symm.mp hz) hz')
  exact (open_subgroup_orbit Γ K hK y).measure_ne_zero μ ⟨y,mem_orbit_self _⟩ (measure_mono_null hsub (hfull x))

end

end OddLogChowla

end
