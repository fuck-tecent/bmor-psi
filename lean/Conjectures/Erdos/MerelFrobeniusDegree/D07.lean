import Mathlib.Topology.KrullDimension
import Conjectures.Erdos.MerelFrobeniusDegree.D05
import Conjectures.Erdos.MerelFrobeniusDegree.D06
import Conjectures.Erdos.MerelFrobeniusDegree.D04

-- Intersection.TranslateDimension
section

/-!
# Dimension bounds for a sequence of translated cuts

The height of an irreducible closed subset is measured in the ambient space.
To cut a closed support, choose one closed point from each member of a finite
irreducible decomposition. A cut avoiding those points contains none of the
members. This argument also applies to empty supports.
-/

namespace MerelFD.Intersection

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {Z : Set X} {g : ℕ}

/-- Every irreducible closed subset contained in `Z` has height at most `g`. -/
def DimLE (Z : Set X) (g : ℕ) : Prop :=
  ∀ W : IrreducibleCloseds X, (W : Set X) ⊆ Z → Order.height W ≤ g

theorem dimLE_of_topologicalKrullDim_le (hd : topologicalKrullDim X ≤ g) :
    DimLE (Set.univ : Set X) g := by
  intro W _
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_natCast]
  exact (Order.height_le_krullDim W).trans hd

variable [NoetherianSpace X] [T0Space X]

private theorem closedPointIn (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ x ∈ Z, IsClosed ({x} : Set X) := by
  let S : Set (Closeds X) := {s | (s : Set X).Nonempty ∧ (s : Set X) ⊆ Z}
  obtain ⟨s, hs, hmin⟩ := wellFounded_lt.has_min S ⟨⟨Z, hZ⟩, hne, Set.Subset.rfl⟩
  have he (x : X) (hx : x ∈ s) : closure ({x} : Set X) = s := by
    let c : Closeds X := ⟨closure {x}, isClosed_closure⟩
    have hcs : c ≤ s := closure_minimal (Set.singleton_subset_iff.mpr hx) s.isClosed
    have hc : c ∈ S := ⟨⟨x, subset_closure (Set.mem_singleton x)⟩, Set.Subset.trans hcs hs.2⟩
    exact congrArg (fun t : Closeds X ↦ (t : Set X)) (hcs.eq_of_not_lt (hmin c hc))
  obtain ⟨x, hx⟩ := hs.1
  have hsingleton : (s : Set X) = {x} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hx)
    exact Inseparable.eq (inseparable_iff_closure_eq.mpr ((he y hy).trans (he x hx).symm))
  exact ⟨x, hs.2 hx, hsingleton ▸ s.isClosed⟩

private theorem closedPointTest (hZ : IsClosed Z) :
    ∃ P : Set X, P.Finite ∧ P ⊆ Z ∧ (∀ x ∈ P, IsClosed ({x} : Set X)) ∧
      ∀ W : IrreducibleCloseds X, (W : Set X) ⊆ Z →
        ∃ T : IrreducibleCloseds X, (T : Set X) ⊆ Z ∧ W ≤ T ∧ ∃ p ∈ P, p ∈ T := by
  classical
  obtain ⟨S, hfin, hcl, hirr, hcov⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have : Finite S := hfin.to_subtype
  have sub (s : S) : s.val ⊆ Z :=
    hcov.symm ▸ Set.subset_sUnion_of_mem s.property
  choose p hp hpc using fun s : S ↦
    closedPointIn (hcl s s.property) (hirr s s.property).nonempty
  refine ⟨Set.range p, Set.finite_range p, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact sub s (hp s)
  · rintro _ ⟨s, rfl⟩
    exact hpc s
  · intro W hW
    obtain ⟨t, ht, hWt⟩ := isIrreducible_iff_sUnion_isClosed.mp W.isIrreducible
      hfin.toFinset (by simpa using hcl) (by simpa [hcov] using hW)
    have htS : t ∈ S := hfin.mem_toFinset.mp ht
    let s : S := ⟨t, htS⟩
    exact ⟨⟨t, hirr t htS, hcl t htS⟩, sub s, hWt, p s, Set.mem_range_self s, hp s⟩

/-- A finite set of closed test points suffices for a dimension drop.
The cut itself need not be closed to obtain the height bound. -/
theorem DimLE.exists_avoid (h : DimLE Z (g + 1)) (hZ : IsClosed Z) :
    ∃ P : Set X, P.Finite ∧ P ⊆ Z ∧ (∀ x ∈ P, IsClosed ({x} : Set X)) ∧
      ∀ D : Set X, Disjoint P D → DimLE (Z ∩ D) g := by
  obtain ⟨P, hf, hs, hc, htest⟩ := closedPointTest hZ
  refine ⟨P, hf, hs, hc, ?_⟩
  intro D hd W hW
  obtain ⟨T, hT, hle, p, hp, hpT⟩ := htest W (hW.trans Set.inter_subset_left)
  have hlt : W < T := lt_of_le_not_ge hle fun hge ↦
    Set.disjoint_left.mp hd hp (hW (hge hpT)).2
  have hh := (Order.height_add_one_le hlt).trans (h T hT)
  rw [Nat.cast_add, Nat.cast_one] at hh
  exact (ENat.add_le_add_iff_right (by simp : (1 : ENat) ≠ ⊤)).mp hh

/-- A closed support of height zero is finite, including the empty support. -/
theorem DimLE.finite (h : DimLE Z 0) (hZ : IsClosed Z) : Z.Finite := by
  obtain ⟨P, hf, _, hc, htest⟩ := closedPointTest hZ
  refine hf.subset fun x hx ↦ ?_
  let W : IrreducibleCloseds X :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  obtain ⟨T, hT, hle, p, hp, hpT⟩ :=
    htest W (closure_minimal (Set.singleton_subset_iff.mpr hx) hZ)
  have hmin : IsMin T := Order.height_eq_zero.mp (by simpa using h T hT)
  let U : IrreducibleCloseds X := ⟨{p}, isIrreducible_singleton, hc p hp⟩
  have hTU : T ≤ U := hmin (show U ≤ T from Set.singleton_subset_iff.mpr hpT)
  have hxp : x = p := hTU (hle (show x ∈ W from subset_closure (Set.mem_singleton x)))
  exact hxp.symm ▸ hp

variable {α : Type*}

private def cutPrefix (D : Fin g → α → Set X) (a : Fin g → α) (k : ℕ) : Set X :=
  {x | ∀ j : Fin g, j.val < k → x ∈ D j (a j)}

omit [TopologicalSpace X] [NoetherianSpace X] [T0Space X] in
private theorem cutPrefix_update (D : Fin g → α → Set X) (a : Fin g → α) (i : Fin g) (b : α) :
    cutPrefix D (Function.update a i b) (i.val + 1) = cutPrefix D a i.val ∩ D i b := by
  ext x
  constructor
  · intro hx
    refine ⟨?_, by simpa using hx i i.val.lt_succ_self⟩
    intro j hj
    have hne : j ≠ i := ne_of_lt (show j < i from hj)
    simpa [Function.update_of_ne hne] using hx j (Nat.lt_succ_of_lt hj)
  · rintro ⟨ha, hb⟩ j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with he | hlt
    · obtain rfl := Fin.ext he
      simpa using hb
    · rw [Function.update_of_ne (ne_of_lt (show j < i from hlt))]
      exact ha j hlt

/-- Choose successive cuts with finite final intersection.
At each step the auxiliary constraint `ok` can use the entire history of earlier
parameters. In particular it can depend on the scheme structure of an earlier
intersection. Only the selected cuts have to be closed. -/
theorem exists_finite_cuts [Nonempty α] (hd : topologicalKrullDim X ≤ g)
    (D : Fin g → α → Set X) (ok : Fin g → (Fin g → α) → α → Prop)
    (causal : ∀ (i : Fin g) (a b : Fin g → α), (∀ j, j < i → a j = b j) → ok i a = ok i b)
    (step : ∀ (i : Fin g) (a : Fin g → α) (P : Set X), P.Finite →
      P ⊆ (⋂ j, ⋂ (_ : j < i), D j (a j)) → (∀ x ∈ P, IsClosed ({x} : Set X)) →
      ∃ b, ok i a b ∧ IsClosed (D i b) ∧ Disjoint P (D i b)) :
    ∃ a : Fin g → α, (∀ i, ok i a (a i)) ∧ (⋂ i, D i (a i)).Finite := by
  have aux (k : ℕ) (hk : k ≤ g) : ∃ a : Fin g → α,
      (∀ i : Fin g, i.val < k → ok i a (a i)) ∧
      IsClosed (cutPrefix D a k) ∧ DimLE (cutPrefix D a k) (g - k) := by
    induction k with
    | zero =>
      let a : Fin g → α := fun _ ↦ Classical.choice ‹Nonempty α›
      have h0 : cutPrefix D a 0 = Set.univ := by ext; simp [cutPrefix]
      refine ⟨a, fun i hi ↦ (Nat.not_lt_zero i.val hi).elim, ?_⟩
      rw [h0, Nat.sub_zero]
      exact ⟨isClosed_univ, dimLE_of_topologicalKrullDim_le hd⟩
    | succ k ih =>
      obtain ⟨a, ha, hcl, hdim⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin g := ⟨k, hk⟩
      rw [show g - k = g - (k + 1) + 1 by omega] at hdim
      obtain ⟨P, hf, hs, hc, hdrop⟩ := hdim.exists_avoid hcl
      obtain ⟨b, hb, hclosed, hdisj⟩ := step i a P hf
        (fun _ hx ↦ Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hj ↦ hs hx j hj) hc
      have prev (j : Fin g) (hj : j < i) : a j = Function.update a i b j :=
        (Function.update_of_ne (ne_of_lt hj) _ _).symm
      refine ⟨Function.update a i b, ?_, ?_⟩
      · intro j hj
        rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with rfl | hji
        · rw [← causal _ _ _ prev, Function.update_self]
          exact hb
        · rw [← causal j a _ (fun l hl ↦ prev l (hl.trans hji)), ← prev j hji]
          exact ha j hji
      · rw [cutPrefix_update D a i b]
        exact ⟨hcl.inter hclosed, hdrop _ hdisj⟩
  obtain ⟨a, ha, hcl, hdim⟩ := aux g le_rfl
  rw [Nat.sub_self] at hdim
  refine ⟨a, fun i ↦ ha i i.isLt, (hdim.finite hcl).subset ?_⟩
  exact fun _ hx j _ ↦ Set.mem_iInter.mp hx j

end MerelFD.Intersection

end

-- Intersection.TranslateAvoidance
section

/-!
# Regular finite intersections of translates

At each step use the scheme structure of the *previous* intersection to
exclude associated points. The extra finite set controlling the dimension
of the support is chosen independently.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u
variable {X : Scheme.{u}} {g : ℕ}

/-- The scheme cut out by all equations strictly before index i. -/
noncomputable def preceding (I : Fin g → X.IdealSheafData) (i : Fin g) :
    X.IdealSheafData := ⨆ j, ⨆ (_ : j < i), I j

theorem preceding_congr {I J : Fin g → X.IdealSheafData} {i : Fin g}
    (h : ∀ j, j < i → I j = J j) : preceding I i = preceding J i :=
  iSup_congr fun j => iSup_congr (h j)

/-- For locally principal ideals every list of local generators is weakly
regular, in the specified order. -/
def RegularCuts (I : Fin g → X.IdealSheafData) : Prop :=
  ∀ i, StalkRegularElement (preceding I i) (I i)

/-- Finiteness of the support. This imposes no reducedness condition. -/
def FiniteCuts (I : Fin g → X.IdealSheafData) : Prop :=
  (⋂ i, ((I i).support : Set X)).Finite

theorem FiniteCuts.isFinite {I : Fin g → X.IdealSheafData} (h : FiniteCuts I)
    {Y : Scheme.{u}} (p : X ⟶ Y) [IsProper p] :
    IsFinite ((iSup I).subschemeι ≫ p) := isFinite_intersection p I h

variable {S : Scheme.{u}} {A : Over S}

noncomputable def translateCuts (G : PointLaw A) (D : Fin g → A.left.IdealSheafData)
    (a : Fin g → SectionPoint A) (i : Fin g) : A.left.IdealSheafData :=
  (D i).comap (translation G (a i)).hom

/-- The moving argument only needs a separate finite bad set for each step.
This version works with parameter spaces other than the group itself. -/
theorem exists_regular_cuts [IsLocallyNoetherian X] [CompactSpace X]
    {α : Type*} [Nonempty α] (hdim : topologicalKrullDim X ≤ g)
    (I : Fin g → α → X.IdealSheafData)
    (move : ∀ i, ∀ P : Set X, P.Finite → ∃ a, Disjoint P ((I i a).support : Set X)) :
    ∃ a : Fin g → α, RegularCuts (fun i => I i (a i)) ∧ FiniteCuts (fun i => I i (a i)) := by
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  let J (i : Fin g) (a : Fin g → α) := preceding (fun j => I j (a j)) i
  refine exists_finite_cuts hdim (fun i b => (I i b).support)
    (fun i a b => StalkRegularElement (J i a) (I i b)) ?_ ?_
  · intro i a b hab
    have he : J i a = J i b := preceding_congr fun j hj => congrArg (I j) (hab j hj)
    rw [he]
  · intro i a P hp _ _
    obtain ⟨Q, hq, hreg⟩ := exists_finite_associated_stalk (J i a)
    obtain ⟨b, hb⟩ := move i (P ∪ Q) (hp.union hq)
    exact ⟨b, hreg _ (hb.mono_left Set.subset_union_right), (I i b).support.isClosed,
      hb.mono_left Set.subset_union_left⟩

variable {K : Type u} [Field K] [IsAlgClosed K] {V : Over (Spec (.of K))}

/-- For g proper supports on the connected group, pick g independent
translations giving both a finite intersection and regular successive cuts.
The empty list when g = 0 is included. -/
theorem exists_regular_translates [IsProper V.hom] [PreconnectedSpace V.left]
    (G : PointLaw V) (hdim : topologicalKrullDim V.left ≤ g)
    (D : Fin g → V.left.IdealSheafData) (hd : ∀ i, ((D i).support : Set V.left) ≠ Set.univ) :
    ∃ a, RegularCuts (translateCuts G D a) ∧ FiniteCuts (translateCuts G D a) := by
  have := QuasiCompact.compactSpace_of_compactSpace V.hom
  have := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : AlgebraicGeometry.IsNoetherian V.left := ⟨⟩
  have := preirreducible_of_group G
  let _ := G.group (Over.mk (𝟙 _))
  exact exists_regular_cuts hdim (fun i b => (D i).comap (translation G b).hom)
    (fun i => exists_translation_avoiding G (D i) (hd i))

end MerelFD.Intersection

end

-- Intersection.TranslateGeometric
section

/-!
# Regular finite intersections after passing to an algebraic closure

The choices of translation points are made over the extension field.
The original supports and dimension bound are tested over the ground field.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable (Ω : Type u) [Field Ω] [IsAlgClosed Ω] {K : Type u} [Field K]
  [Algebra K Ω] [Algebra.IsIntegral K Ω] {g : ℕ} {V : Over (Spec (.of K))}

/-- Over an algebraically closed algebraic extension, a proper geometrically connected
group admits independent translations cutting a regular finite intersection. -/
theorem exists_regular_translates_baseChange [IsProper V.hom] [GeometricallyConnected V.hom]
    (G : PointLaw V) (hdim : topologicalKrullDim V.left ≤ g)
    (D : Fin g → V.left.IdealSheafData) (hd : ∀ i, ((D i).support : Set V.left) ≠ Set.univ) :
    let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let D' : Fin g → ((Over.pullback k).obj V).left.IdealSheafData :=
      fun i => (D i).comap (pullback.fst V.hom k)
    ∃ a, RegularCuts (translateCuts (baseChangeLaw G k) D' a) ∧
      FiniteCuts (translateCuts (baseChangeLaw G k) D' a) := by
  intro k D'
  let W := (Over.pullback k).obj V
  have : IsProper W.hom := inferInstanceAs (IsProper (pullback.snd V.hom k))
  have : ConnectedSpace W.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd V.hom k)
  exact exists_regular_translates (V := W) (baseChangeLaw G k)
    (dim_baseChange_le Ω (A := V) hdim) D'
    (fun i => support_baseChange_ne_univ Ω (A := V) (D i) (hd i))

end MerelFD.Intersection

end
