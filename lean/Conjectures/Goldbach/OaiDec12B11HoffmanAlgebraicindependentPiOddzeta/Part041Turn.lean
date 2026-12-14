import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part019Shuffle
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part030PullH
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Betti.Prism
section

/-!
# Prism homotopy

Natural cochain homotopy for singular and test cochains.
-/

section
noncomputable section

open CategoryTheory Simplicial
namespace OAI.NumberTheory.Transcendence.Betti

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {i j : ℤ} {m n : ℕ}

namespace SS
variable {K : SSet.{0}}

def ofEval : {i : ℤ} → (∀ n : ℕ, (n : ℤ) = i → K _⦋n⦌ → A) → (cochain A K).E i
  | .ofNat n => fun f => f n rfl
  | .negSucc _ => fun _ => 0

@[simp] lemma eval_ofEval (f : ∀ n : ℕ, (n : ℤ) = i → K _⦋n⦌ → A)
    (h : (n : ℤ) = i) : eval n h (ofEval f) = f n h := by subst i; rfl

lemma eval_ext {x y : (cochain A K).E i}
    (h : ∀ (n : ℕ) (e : (n : ℤ) = i) s, eval n e x s = eval n e y s) :
    x = y := by
  cases i with
  | ofNat n => exact ext n rfl (h n rfl)
  | negSucc _ => exact Subsingleton.elim ..

@[simp] lemma eval_reindex (h : (n : ℤ) = j) (e : i=j) (x : (cochain A K).E i) :
    eval n h ((cochain A K).reindex e x) = eval n (by omega) x := by subst i; rfl

end SS

lemma Test.by_eval {X : Test} {s t : X.K _⦋n⦌} (h : ∀ x, X.eval s x = X.eval t x) :
    s = t := X.inj n (ContinuousMap.ext h)

namespace Test.Prism
open SimplexCategory

variable {X Y X' Y' : Test} {F : C(unitInterval × X, Y)} (p : X.Prism Y F)

include p

/-- One tile of the prism, specified by a pair of simplex maps. -/
def tile (s : X.K _⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) :
    Y.K _⦋m⦌ :=
  (p ((X.ok_eval s).op b) a).lift

lemma tile_eval (s : X.K _⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) (x) :
    Y.eval (p.tile s a b) x = F (clock a x, X.eval s (simplexMap b x)) := by
  rw [tile, OK.eval_lift]; rfl

lemma tile_face (s : X.K _⦋n⦌) a b (k : Fin (m+2)) :
    Y.K.δ k (p.tile s a b) = p.tile s (δ k ≫ a) (δ k ≫ b) := by
  refine by_eval fun x => ?_
  rw [Y.eval_δ, ContinuousMap.comp_apply, tile_eval, tile_eval]
  rw [face, clock_simplexMap, ← ContinuousMap.comp_apply (simplexMap b), ← simplexMap_comp]
  rfl

lemma tile_of_face (s : X.K _⦋n+1⦌) (k : Fin (n+2)) (a : ⦋m⦌ ⟶ ⦋1⦌) b :
    p.tile (X.K.δ k s) a b = p.tile s a (b ≫ δ k) := by
  refine by_eval fun x => ?_
  rw [tile_eval, tile_eval, X.eval_δ, ContinuousMap.comp_apply,
    face, ← ContinuousMap.comp_apply (simplexMap _) (simplexMap b), ← simplexMap_comp]
  rfl

lemma tile_zero (f : X ⟶ Y) (h : ∀ x, F (0,x) = f.map x)
    (s : X.K _⦋n⦌) (a : ⦋n⦌ ⟶ ⦋0⦌) :
    p.tile s (a ≫ δ 1) (𝟙 _) = f.app.app _ s := by
  refine by_eval fun x => ?_
  rw [tile_eval, f.eval_app]
  have e : SC.Sh.val (a ≫ δ 1) = fun _ => (0 : Fin 2) := by
    funext i; rw [SC.Sh.val_comp, show SC.Sh.val a i = 0 by omega]; rfl
  change F (clock (SC.Sh.val (a ≫ δ 1)) x, X.eval s (simplexMap id x)) = _
  rw [e, clock_zero, simplexMap_id,h]
  rfl

lemma tile_one (f : X ⟶ Y) (h : ∀ x, F (1,x) = f.map x)
    (s : X.K _⦋n⦌) (a : ⦋n⦌ ⟶ ⦋0⦌) :
    p.tile s (a ≫ δ 0) (𝟙 _) = f.app.app _ s := by
  refine by_eval fun x => ?_
  rw [tile_eval, f.eval_app]
  have e : SC.Sh.val (a ≫ δ 0) = fun _ => (1 : Fin 2) := by
    funext i; rw [SC.Sh.val_comp, show SC.Sh.val a i = 0 by omega]; rfl
  change F (clock (SC.Sh.val (a ≫ δ 0)) x, X.eval s (simplexMap id x)) = _
  rw [e, clock_one, simplexMap_id,h]
  rfl

/-- Prism operator. -/
def op (A : Type) [AddCommGroup A] (i : ℤ) : (Y.cochain A).E i →+ (X.cochain A).E (i-1) where
  toFun c := SS.ofEval fun n h s =>
    SC.sh (Nat.add_comm 1 n) fun a b => SS.eval (n+1) (by omega) c (p.tile s a b)
  map_zero' := by
    refine SS.eval_ext fun n h s => ?_
    simp only [SS.eval_ofEval, map_zero, Pi.zero_apply]
    exact SC.sh_zero _
  map_add' _ _ := by
    refine SS.eval_ext fun n h s => ?_
    simp only [SS.eval_ofEval, map_add, Pi.add_apply]
    exact SC.sh_add' _ _ _

lemma eval_op (c : (Y.cochain A).E i) (s : X.K _⦋n⦌) (h : (n : ℤ) = i-1) :
    SS.eval n h (p.op A i c) s =
      SC.sh (Nat.add_comm 1 n) fun a b => SS.eval (n+1) (by omega) c (p.tile s a b) :=
  congrFun (SS.eval_ofEval _ h) _

section
variable (f g : X ⟶ Y) (h₀ : ∀ x, F (0,x) = f.map x) (h₁ : ∀ x, F (1,x) = g.map x)

omit p in
private lemma prism_id (q : SC.Sh.Form (n+1) 1 (n+1) A) :
    SC.sh (Nat.add_comm 1 (n+1)) (fun a b => altSum fun k => q (δ k ≫ a) (δ k ≫ b)) =
      (q (SC.collapse _ ≫ δ 0) (𝟙 _) - q (SC.collapse _ ≫ δ 1) (𝟙 _)) -
        altSum (fun k => SC.sh (Nat.add_comm 1 n) (fun a b => q a (b ≫ δ k))) := by
  simp only [altSum, ← Cx.sign_natCast]
  rw [SC.sh_boundary (a := 0) (by omega) q, SC.sh_zero_left,
    SC.sh_sum _ _ (fun k a b => Cx.sign k.val • q a (b ≫ δ k)), Fin.sum_univ_two]
  simp [SC.sh_zsmul, sub_eq_add_neg]

include h₀ h₁

lemma op_d (h : i+1=j) (c : (Y.cochain A).E i) :
    p.op A j ((Y.cochain A).d h c) =
    (X.cochain A).reindex (by omega) ((pull A g).f i c - (pull A f).f i c) -
    (X.cochain A).d (by omega) (p.op A i c) := by
  refine SS.eval_ext fun n hn s => ?_
  simp only [map_sub, Pi.sub_apply, SS.eval_reindex, pull, SS.eval_pull, eval_op, SS.eval_d,
    tile_face]
  cases n with
  | succ n =>
    rw [prism_id (fun a b => SS.eval (n+1) (by omega) c (p.tile s a b)),
        SS.eval_d]
    simp only [tile_zero _ _ h₀, tile_one _ _ h₁, eval_op, tile_of_face]
  | zero =>
    have e : p.op A i c = 0 := SS.eval_ext fun _ h' => by omega
    rw [e, map_zero, map_zero, Pi.zero_apply, sub_zero, SC.sh_zero_right, altSum_succ, altSum_succ]
    have t (k : Fin 2) : p.tile s (δ k ≫ 𝟙 _) (δ k ≫ SC.collapse _) =
        p.tile s (𝟙 _ ≫ δ k) (𝟙 _) := by
      rw [Category.comp_id, Category.id_comp,
          show δ k ≫ SC.collapse _ = 𝟙 _ from Subsingleton.elim ..]
    rw [t, t, tile_one _ _ h₁, Fin.succ_zero_eq_one, tile_zero _ _ h₀, altSum_nil, sub_zero]

def homotopy (A : Type) [AddCommGroup A] : Cx.Homotopy (pull A g) (pull A f) :=
  ⟨p.op A, p.op_d f g h₀ h₁⟩

lemma pull_H (A : Type) [AddCommGroup A] (i) :
    (pull A f).H i = (pull A g).H i :=
  ((p.homotopy f g h₀ h₁ A).H_eq i).symm

end

lemma op_natural {G : C(unitInterval × X', Y')} (p' : X'.Prism Y' G)
    (u : X ⟶ X') (v : Y ⟶ Y') (h : ∀ t x, v.map (F (t,x)) = G (t,u.map x))
    (c : (Y'.cochain A).E i) :
    p.op A i ((pull A v).f _ c) = (pull A u).f _ (p'.op A i c) := by
  refine SS.eval_ext fun n hn s => ?_
  simp only [pull, eval_op, SS.eval_pull]
  refine congrArg (SC.sh _) (funext fun a => funext fun b => congrArg (SS.eval _ _ c) ?_)
  refine by_eval fun x => ?_
  rw [v.eval_app, ContinuousMap.comp_apply, tile_eval, tile_eval, h, u.eval_app]
  rfl

lemma op_post (u : A →+ B) (c : (Y.cochain A).E i) :
    p.op B i ((SS.post _ u).f i c) = (SS.post _ u).f _ (p.op A i c) := by
  refine SS.eval_ext fun n hn s => ?_
  simp only [eval_op, SS.eval_post, SC.map_sh]

end Test.Prism

section

variable {X Y X' Y' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  {f g : C(X,Y)} {f' g' : C(X',Y')}

abbrev Test.allMap (f : C(X,Y)) : Test.all X ⟶ Test.all Y :=
  Test.singular.map (TopCat.ofHom f)

lemma Test.prism_all (F : C(unitInterval × X,Y)) :
    (Test.all X).Prism (Test.all Y) F :=
  fun _ _ _ _ => Test.ok_all _

/-- Prism. `sd + ds = pull g - pull f`. -/
def prism (A : Type) [AddCommGroup A] (F : f.Homotopy g) :
    Cx.Homotopy (pull A g) (pull A f) :=
  (Test.prism_all F.toContinuousMap).homotopy (Test.allMap f) (Test.allMap g)
    F.map_zero_left F.map_one_left A

lemma prism_natural (F : f.Homotopy g) (F' : f'.Homotopy g')
    (u : C(X,X')) (v : C(Y,Y')) (h : ∀ t x, v (F (t,x)) = F' (t,u x))
    (c : (cochain A Y').E i) :
    (prism A F).s i ((pull A v).f _ c) = (pull A u).f _ ((prism A F').s i c) :=
  (Test.prism_all F.toContinuousMap).op_natural (Test.prism_all F'.toContinuousMap)
    (Test.allMap u) (Test.allMap v) h c

lemma prism_post (F : f.Homotopy g) (u : A →+ B) (c : (cochain A Y).E i) :
    (prism B F).s i ((post _ u).f _ c) = (post _ u).f _ ((prism A F).s i c) :=
  (Test.prism_all F.toContinuousMap).op_post u c

lemma eval_prism (F : f.Homotopy g) (c : (cochain A Y).E i)
    (s : C(simplex n,X)) (h : (n:ℤ) = i-1) :
    eval n h ((prism A F).s i c) s =
      SC.sh (Nat.add_comm 1 n) fun a b =>
        eval (n+1) (by omega) c (F.toContinuousMap.comp
          ((clock a).prodMk (s.comp (simplexMap b)))) := by
  let p := Test.prism_all F.toContinuousMap
  refine (p.eval_op c s h).trans (congrArg (SC.sh _) (funext fun a => funext fun b => ?_))
  exact congrArg (eval (n+1) _ c) (ContinuousMap.ext (p.tile_eval s a b))

lemma pull_H_homotopic (h : f.Homotopic g) (A : Type) [AddCommGroup A] (i : ℤ) :
    (pull A f).H i = (pull A g).H i :=
  ((prism A h.some).H_eq i).symm

lemma pull_H_comp_left {r : C(Y,X)}
    (h : (r.comp f).Homotopic (.id X)) (a : cohom A X i) :
    (pull A f).H i ((pull A r).H i a) = a := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp,
    pull_H_homotopic h, pull_id, Cx.Hom.id_H]; rfl

lemma pull_qiso_homotopy (r : C(Y,X)) (h₁ : (r.comp f).Homotopic (.id X))
    (h₂ : (f.comp r).Homotopic (.id Y)) :
    (pull A f).Qiso :=
  fun i => ⟨Function.LeftInverse.injective (g := (pull A r).H i) (pull_H_comp_left h₂),
    fun a => ⟨_, pull_H_comp_left h₁ a⟩⟩

end

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
section

section

open Topology TopologicalSpace Set

namespace OAI.NumberTheory.Transcendence.Betti

/-- A space regular for comparison: metrizable and strongly locally
contractible. -/
structure BettiRegular (X : Type) [TopologicalSpace X] : Prop where
  metrizable : MetrizableSpace X
  slc : StronglyLocallyContractibleSpace X

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace BettiRegular

lemma t2 (h : BettiRegular X) : T2Space X := by
  have := h.metrizable; infer_instance

lemma prod (h : BettiRegular X) (g : BettiRegular Y) : BettiRegular (X × Y) := by
  cases h; cases g; constructor <;> infer_instance

lemma of_isOpenEmbedding (h : BettiRegular Y) {f : X → Y} (hf : IsOpenEmbedding f) :
    BettiRegular X := by
  cases h
  exact ⟨hf.isEmbedding.metrizableSpace, hf.stronglyLocallyContractibleSpace⟩

lemma homeomorph (h : BettiRegular X) (e : X ≃ₜ Y) : BettiRegular Y :=
  h.of_isOpenEmbedding e.symm.isOpenEmbedding

lemma isOpen (h : BettiRegular X) {s : Set X} (hs : IsOpen s) : BettiRegular s :=
  h.of_isOpenEmbedding hs.isOpenEmbedding_subtypeVal

lemma of_basis [MetrizableSpace X]
    (h : ∀ x : X, ∀ s ∈ 𝓝 x, ∃ t ∈ 𝓝 x, t ⊆ s ∧ ContractibleSpace (t : Set X)) :
    BettiRegular X := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨t, ht, hts, ct⟩ := h x s hs
  exact ⟨t, ht, ct, hts⟩

lemma discrete [DiscreteTopology X] : BettiRegular X :=
  of_basis fun x s hs =>
    ⟨{x}, by simp [nhds_discrete], singleton_subset_iff.mpr (mem_of_mem_nhds hs), inferInstance⟩

lemma of_local [MetrizableSpace X]
    (h : ∀ x : X, ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ BettiRegular s) :
    BettiRegular X := by
  apply of_basis
  intro x t ht
  obtain ⟨s, hs, hx, ⟨_, _⟩⟩ := h x
  let y : s := ⟨x, hx⟩
  obtain ⟨u, ⟨hu, cu⟩, ht⟩ := (contractible_basis y).mem_iff.mp
    (continuous_subtype_val.continuousAt.preimage_mem_nhds ht)
  exact ⟨_, hs.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hu,
    image_subset_iff.mpr ht,
    (IsEmbedding.subtypeVal.homeomorphImage u).contractibleSpace_iff.mp cu⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma convex {s : Set E} (h : Convex ℝ s) : BettiRegular s := by
  apply of_basis
  intro x t ht
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_ball.mem_iff.mp ht
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ hr, hrt, ?_⟩
  apply (IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace_iff.mpr
  change ContractibleSpace ↑((Subtype.val : s → E) '' (Subtype.val ⁻¹' Metric.ball x.val r))
  rw [Subtype.image_preimage_coe]
  exact (h.inter (convex_ball _ _)).contractibleSpace ⟨_, x.property, Metric.mem_ball_self hr⟩

lemma normed : BettiRegular E :=
  (convex convex_univ).homeomorph (Homeomorph.Set.univ E)

end BettiRegular

/-- Finite type by Mayer-Vietoris. -/
inductive MVFinite : (X : Type) → [TopologicalSpace X] → Prop
  | empty {X : Type} [TopologicalSpace X] [IsEmpty X] : MVFinite X
  | unit : MVFinite Unit
  | homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (h : MVFinite X) (e : ContinuousMap.HomotopyEquiv X Y) : MVFinite Y
  | cover {X : Type} [TopologicalSpace X] {s t : Set X}
      (hs : IsOpen s) (ht : IsOpen t) (st : s ∪ t = univ)
      (fs : MVFinite s) (ft : MVFinite t) (fst : MVFinite ↑(s ∩ t)) : MVFinite X

variable (Y) in
def prodSubset (s : Set X) : s × Y ≃ₜ ↑((Prod.fst : X × Y → X) ⁻¹' s) where
  toFun p := ⟨(p.1, p.2), p.1.property⟩
  invFun p := (⟨p.val.1, p.property⟩, p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace MVFinite

lemma homeomorph (h : MVFinite X) (e : X ≃ₜ Y) : MVFinite Y :=
  h.homotopyEquiv e.toHomotopyEquiv

lemma contractible [ContractibleSpace X] : MVFinite X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact unit.homotopyEquiv e.symm

lemma convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (h : Convex ℝ s) : MVFinite s := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact empty
  · have := h.contractibleSpace hn
    exact contractible

lemma prod (h : MVFinite X) (g : MVFinite Y) : MVFinite (X × Y) := by
  induction h with
  | empty => exact empty
  | unit => exact g.homeomorph (Homeomorph.uniqueProd _ _).symm
  | homotopyEquiv _ e ih => exact ih.homotopyEquiv (e.prodCongr (.refl Y))
  | cover hs ht st _ _ _ fs ft fst =>
    refine cover (hs.preimage continuous_fst) (ht.preimage continuous_fst)
      (by rw [← preimage_union, st]; rfl)
      (fs.homeomorph (prodSubset Y _)) (ft.homeomorph (prodSubset Y _)) ?_
    rw [← preimage_inter]
    exact fst.homeomorph (prodSubset Y _)

lemma preimage {f : Y → X} (hf : IsEmbedding f) {s : Set X}
    (hs : s ⊆ range f) (h : MVFinite s) : MVFinite ↑(f ⁻¹' s) :=
  h.homeomorph (hf.homeomorphOfSubsetRange hs).symm

lemma sub_preimage {t s : Set X} (hst : s ⊆ t) (h : MVFinite s) :
    MVFinite ↑((Subtype.val : t → X) ⁻¹' s) :=
  h.preimage IsEmbedding.subtypeVal (by simpa using hst)

lemma union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (fs : MVFinite s) (ft : MVFinite t) (fst : MVFinite ↑(s ∩ t)) :
    MVFinite ↑(s ∪ t) := by
  refine cover (hs.preimage continuous_subtype_val) (ht.preimage continuous_subtype_val)
    (by rw [← preimage_union]; exact eq_univ_of_forall fun x => x.property)
    (fs.sub_preimage subset_union_left) (ft.sub_preimage subset_union_right) ?_
  rw [← preimage_inter]
  exact fst.sub_preimage (inter_subset_left.trans subset_union_left)

end MVFinite

section Glue

variable {ι : Type*}

/-- Glue a property known for intersections, using binary gluing. -/
lemma glue_finite {α : Type*} (P : Set α → Prop) (empty : P ∅)
    (glue : ∀ s t, P s → P t → P (s ∩ t) → P (s ∪ t))
    (U : ι → Set α)
    (basis : ∀ I : Finset ι, I.Nonempty → P (⋂ i ∈ I, U i))
    (I : Finset ι) : P (⋃ i ∈ I, U i) := by
  classical
  suffices ∀ J : Finset ι, P ((⋃ i ∈ I, U i) ∩ ⋂ j ∈ J, U j) by
    simpa using this ∅
  induction I using Finset.induction_on with
  | empty => simp [empty]
  | @insert i I _ ih =>
    intro J
    have eq : (⋂ j ∈ insert i J, U j) = U i ∩ ⋂ j ∈ J, U j := by simp
    have eq' : (⋃ k ∈ insert i I, U k) = U i ∪ ⋃ k ∈ I, U k := by simp
    rw [eq', union_inter_distrib_right]
    apply glue
    · rw [← eq]; exact basis _ (by simp)
    · exact ih _
    · have := ih (insert i J)
      rw [eq] at this
      simpa [inter_assoc, inter_left_comm, inter_comm] using this

lemma MVFinite.iUnion [Finite ι] (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (h : ∀ I : Finset ι, I.Nonempty → MVFinite ↑(⋂ i ∈ I, U i)) :
    MVFinite ↑(⋃ i, U i) := by
  let := Fintype.ofFinite ι
  have g := glue_finite (fun s : Set X => IsOpen s ∧ MVFinite s)
    ⟨isOpen_empty, .empty⟩
    (fun _ _ hs ht h => ⟨hs.1.union ht.1, .union hs.1 ht.1 hs.2 ht.2 h.2⟩)
    U (fun I hI => ⟨isOpen_biInter_finset (fun _ _ => op _), h I hI⟩)
    Finset.univ
  have he : (⋃ i ∈ Finset.univ, U i) = ⋃ i, U i := by simp
  rw [← he]
  exact g.2

lemma MVFinite.of_cover [Finite ι] (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ I : Finset ι, I.Nonempty → MVFinite ↑(⋂ i ∈ I, U i)) :
    MVFinite X := by
  have he : (⋃ i, U i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (cov x)
  have f := MVFinite.iUnion U op h
  rw [he] at f
  exact f.homeomorph (Homeomorph.Set.univ X)

lemma MVFinite.of_good_cover [Finite ι] (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ I : Finset ι, I.Nonempty → (⋂ i ∈ I, U i).Nonempty →
      ContractibleSpace ↑(⋂ i ∈ I, U i)) :
    MVFinite X := by
  apply MVFinite.of_cover U op cov
  intro I hI
  rcases (⋂ i ∈ I, U i).eq_empty_or_nonempty with e|hne
  · rw [e]
    exact .empty
  · have := h I hI hne
    exact .contractible

lemma MVFinite.discrete [DiscreteTopology X] [Finite X] : MVFinite X := by
  apply MVFinite.of_good_cover (fun x => {x})
    (fun _ => isOpen_discrete _) (fun x => ⟨x, rfl⟩)
  rintro I ⟨x, hx⟩ ⟨y, hy⟩
  have hs : (⋂ i ∈ I, ({i} : Set X)) ⊆ {x} := biInter_subset_of_mem hx
  obtain rfl : y = x := hs hy
  rw [hs.antisymm (singleton_subset_iff.mpr hy)]
  infer_instance

end Glue
end OAI.NumberTheory.Transcendence.Betti

end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Point
section

/-!
# Degree zero and contractible spaces

H⁰ values at points, equality along paths; identification with functions on
path components. 1-simplex-path conversion.
-/

section
noncomputable section

open CategoryTheory Simplicial
namespace OAI.NumberTheory.Transcendence.Betti
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R] {i : ℤ}

/-- 1-simplex to interval. -/
abbrev interval : simplex 1 ≃ₜ unitInterval := BarycentricSimplex.interval

@[simp] lemma interval_vertex_zero : interval (vertex 0) = 0 := rfl
@[simp] lemma interval_vertex_one : interval (vertex 1) = 1 := rfl
@[simp] lemma interval_symm_zero : interval.symm 0 = vertex 0 :=
  interval.symm_apply_eq.mpr interval_vertex_zero.symm
@[simp] lemma interval_symm_one : interval.symm 1 = vertex 1 :=
  interval.symm_apply_eq.mpr interval_vertex_one.symm

/-- Vertex as singular simplex. -/
def point (x : X) : C(simplex 0, X) := ContinuousMap.const _ x

@[simp] lemma point_apply (x : X) z : point x z = x := rfl
@[simp] lemma comp_point (f : C(X,Y)) (x : X) : f.comp (point x) = point (f x) := rfl

instance : Subsingleton (simplex 0) :=
  inferInstanceAs (Subsingleton (barycentricSimplex (Fin 1)))

@[simp] lemma point_eval (s : C(simplex 0, X)) z : point (s z) = s :=
  ContinuousMap.ext fun _ => congrArg s (Subsingleton.elim ..)

variable {x y : X}

/-- Path to 1-simplex. -/
def edge (p : Path x y) : C(simplex 1, X) := p.toContinuousMap.comp interval

@[simp] lemma edge_apply (p : Path x y) z : edge p z = p (interval z) := rfl
@[simp] lemma edge_source (p : Path x y) : edge p (vertex 0) = x := p.source
@[simp] lemma edge_target (p : Path x y) : edge p (vertex 1) = y := p.target

lemma edge_map (f : C(X,Y)) (p : Path x y) :
    edge (p.map f.continuous) = f.comp (edge p) := rfl

/-- 1-simplex to path. -/
def toPath (s : C(simplex 1,X)) : Path (s (vertex 0)) (s (vertex 1)) where
  toContinuousMap := s.comp interval.symm
  source' := congrArg s interval_symm_zero
  target' := congrArg s interval_symm_one

@[simp] lemma toPath_apply (s : C(simplex 1,X)) t : toPath s t = s (interval.symm t) := rfl

@[simp] lemma edge_toPath (s : C(simplex 1,X)) : edge (toPath s) = s :=
  ContinuousMap.ext fun z => congrArg s (interval.symm_apply_apply z)

lemma edge_cast (p : Path x y) {x' y'} (hx : x' = x) (hy : y' = y) :
    edge (p.cast hx hy) = edge p := rfl

@[simp] lemma toPath_edge (p : Path x y) :
    toPath (edge p) = p.cast (edge_source p) (edge_target p) :=
  Path.ext (funext fun t => congrArg p (interval.apply_symm_apply t))

lemma comp_face_zero (s : C(simplex 1,X)) : s.comp (face 0) = point (s (vertex 1)) := by
  rw [← point_eval (s.comp _) (vertex 0), ContinuousMap.comp_apply, face_vertex]; rfl

lemma comp_face_one (s : C(simplex 1,X)) : s.comp (face 1) = point (s (vertex 0)) := by
  rw [← point_eval (s.comp _) (vertex 0), ContinuousMap.comp_apply, face_vertex]; rfl

/-- Evaluate a zero-cochain as a function on points. -/
def evalZero : (cochain A X).E 0 ≃+ (X → A) where
  toFun c x := eval 0 (by rfl) c (point x)
  invFun f := (eval 0 (by rfl)).symm (fun s => f (s (vertex 0)))
  left_inv c := eval_ext 0 (by rfl) (fun s => by simp)
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma evalZero_apply (c : (cochain A X).E 0) (x) :
    evalZero c x = eval 0 (by rfl) c (point x) := rfl

@[simp] lemma evalZero_pull (f : C(X,Y)) (c : (cochain A Y).E 0) (x) :
    evalZero ((pull A f).f 0 c) x = evalZero c (f x) := rfl

@[simp] lemma evalZero_post (f : A →+ B) (c : (cochain A X).E 0) (x) :
    evalZero ((post X f).f 0 c) x = f (evalZero c x) := rfl

@[simp] lemma evalZero_smul [Module R A] (r : R) (c : (cochain A X).E 0) :
    evalZero (r • c) = r • evalZero c := rfl

@[simp] lemma evalZero_aug (a : A) (x : X) : evalZero (aug X a) x = a := rfl

lemma eval_d_zero (h : ((1 : ℕ) : ℤ) = i) (c : (cochain A X).E 0)
    (s : C(simplex 1,X)) :
    eval 1 h ((cochain A X).d (by omega) c) s =
      evalZero c (s (vertex 1)) - evalZero c (s (vertex 0)) := by
  rw [eval_d (n := 0), altSum_succ, altSum_succ, altSum_nil, sub_zero,
    Fin.succ_zero_eq_one, comp_face_zero, comp_face_one]
  rfl

lemma eval_d_edge (h : ((1 : ℕ) : ℤ) = i) (c : (cochain A X).E 0)
    (p : Path x y) :
    eval 1 h ((cochain A X).d (by omega) c) (edge p) =
      evalZero c y - evalZero c x := by rw [eval_d_zero, edge_source, edge_target]

lemma cycle_zero_iff (c : (cochain A X).E 0) :
    (cochain A X).Cycle c ↔ ∀ x y, Joined x y → evalZero c x = evalZero c y := by
  rw [Cx.cycle_iff (j := 1) (by decide)]
  constructor
  · rintro h x y ⟨p⟩
    symm; rw [← sub_eq_zero, ← eval_d_edge (i := 1) (by rfl) c p, h]; rfl
  · intro h
    refine eval_ext 1 (by rfl) fun s => ?_
    rw [eval_d_zero, h _ _ ⟨(toPath s).symm⟩, sub_self]; rfl

lemma SS.zero_bdry {K : SSet.{0}} {c : (SS.cochain A K).E 0}
    (h : (SS.cochain A K).Bdry c) : c = 0 := by
  obtain ⟨x,rfl⟩ := h.exists_d_eq (i := -1) (by decide)
  have := SS.isGE (A := A) (K := K) (-1) (by decide)
  rw [Subsingleton.elim x 0, map_zero]

/-- Evaluate a degree-zero class at a point. -/
def value (x : X) : cohom A X 0 →+ A :=
  (cochain A X).desc (fun c => evalZero c x) (by simp) (fun c hc => by rw [SS.zero_bdry hc]; rfl)

@[simp] lemma value_cl (x : X) {c : (cochain A X).E 0} (hc : (cochain A X).Cycle c) :
    value x ((cochain A X).cl c) = evalZero c x :=
  Cx.desc_cl _ _ _ hc

@[simp] lemma value_constClass (x : X) (a : A) : value x (constClass X a) = a := by
  rw [← cl_aug, value_cl x (cycle_aug _), evalZero_aug]

lemma value_ext {a b : cohom A X 0} (h : ∀ x, value x a = value x b) : a = b := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  obtain ⟨d,hd,rfl⟩ := Cx.cl_surj b
  exact congrArg _ (evalZero.injective (funext fun x =>
    (value_cl x hc).symm.trans ((h x).trans (value_cl x hd))))

lemma value_joined (a : cohom A X 0) (h : Joined x y) : value x a = value y a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [value_cl x hc, value_cl y hc]
  exact (cycle_zero_iff _).mp hc _ _ h

@[simp] lemma value_pull (f : C(X,Y)) (a : cohom A Y 0) (x) :
    value x ((pull A f).H 0 a) = value (f x) a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, value_cl _ (hc.map _), value_cl _ hc, evalZero_pull]

@[simp] lemma value_post (f : A →+ B) (a : cohom A X 0) (x) :
    value x ((post X f).H 0 a) = f (value x a) := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, value_cl _ (hc.map _), value_cl _ hc, evalZero_post]

@[simp] lemma value_smul [Module R A] (r : R) (a : cohom A X 0) (x) :
    value x (r • a) = r • value x a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [← Cx.cl_smul _ hc, value_cl _ (hc.smul r), value_cl _ hc, evalZero_smul]; rfl

lemma exists_value (f : X → A) (h : ∀ x y, Joined x y → f x = f y) :
    ∃ a : cohom A X 0, ∀ x, value x a = f x := by
  have c : (cochain A X).Cycle (evalZero.symm f) := by
    rwa [cycle_zero_iff, AddEquiv.apply_symm_apply]
  exact ⟨_,fun x => (value_cl x c).trans (by rw [AddEquiv.apply_symm_apply])⟩

/-- Degree zero cohomology is functions on path components. -/
def valueEquiv : cohom A X 0 ≃+ (ZerothHomotopy X → A) :=
  AddEquiv.ofBijective
    ({ toFun := fun a => ZerothHomotopy.lift (fun x => value x a)
         (fun _ _ p => value_joined a ⟨p⟩)
       map_zero' := funext (ZerothHomotopy.rec fun x => map_zero (value x))
       map_add' := fun a b => funext (ZerothHomotopy.rec fun x => map_add (value x) a b) } :
       cohom A X 0 →+ (ZerothHomotopy X → A))
    ⟨fun _ _ e => value_ext (fun x => congrFun e (.mk x)), fun f => by
      obtain ⟨a,ha⟩ := exists_value (fun x => f (.mk x))
        (fun _ _ p => congrArg f (ZerothHomotopy.sound p.some))
      exact ⟨a, funext (ZerothHomotopy.rec ha)⟩⟩

@[simp] lemma valueEquiv_mk (a : cohom A X 0) (x : X) :
    valueEquiv a (.mk x) = value x a := rfl

def valueLinearEquiv [Module R A] : cohom A X 0 ≃ₗ[R] (ZerothHomotopy X → A) where
  __ := valueEquiv
  map_smul' r a := funext (ZerothHomotopy.rec fun x => value_smul r a x)

lemma constClass_injective [Nonempty X] :
    Function.Injective (constClass (A := A) X) :=
  Function.LeftInverse.injective (g := value (Classical.arbitrary X)) (value_constClass _)

section
variable [PathConnectedSpace X]

lemma constClass_value (x : X) (a : cohom A X 0) :
    constClass X (value x a) = a :=
  value_ext (fun _ => (value_constClass ..).trans
    (value_joined _ (PathConnectedSpace.joined ..)))

lemma constClass_bijective :
    Function.Bijective (constClass (A := A) X) :=
  ⟨constClass_injective, fun a => ⟨_,constClass_value (Classical.arbitrary X) a⟩⟩

variable (R A X)

/-- Degree zero cohomology of a path-connected space. -/
def constEquiv [Module R A] : A ≃ₗ[R] cohom A X 0 :=
  LinearEquiv.ofBijective
    { (constClass X : A →+ cohom A X 0) with map_smul' := constClass_smul }
    constClass_bijective

@[simp] lemma constEquiv_apply [Module R A] (a : A) : constEquiv X A R a = constClass X a := rfl

end

lemma cohom_subsingleton_unit (hi : i ≠ 0) : Subsingleton (cohom A Unit i) := by
  rw [Cx.exact_iff]
  cases i with
  | negSucc n =>
    intro c hc
    rw [Subsingleton.elim c 0]
    exact Cx.bdry_zero
  | ofNat n =>
    cases n with
    | zero => exact (hi rfl).elim
    | succ n =>
      intro c hc
      let a := eval (n+1) rfl c (ContinuousMap.const _ ())
      have ea (s) : eval (n+1) rfl c s = a := congrArg _ (Subsingleton.elim ..)
      have e := (cycle_iff (n+1) rfl _).mp hc (ContinuousMap.const _ ())
      simp only [ea] at e
      rw [altSum_succ, sub_eq_zero] at e
      refine (Cx.bdry_iff (i := n) (by rfl) c).mpr
        ⟨(eval n rfl).symm (fun _ => a), eval_ext (n+1) rfl (fun s => ?_)⟩
      rw [eval_d, AddEquiv.apply_symm_apply,ea]
      exact e.symm

lemma pull_qiso_equiv (e : ContinuousMap.HomotopyEquiv X Y) :
    (pull A e.toFun).Qiso :=
  pull_qiso_homotopy e.invFun e.left_inv e.right_inv

lemma cohom_subsingleton_contractible [ContractibleSpace X] (hi : i ≠ 0) :
    Subsingleton (cohom A X i) := by
  have := cohom_subsingleton_unit (A := A) hi
  exact (pull_qiso_equiv (A := A) (ContractibleSpace.hequiv_unit X).some.symm i).1.subsingleton

lemma pull_qiso_contractible [ContractibleSpace X] [ContractibleSpace Y] (f : C(X,Y)) :
    (pull A f).Qiso := by
  intro i
  by_cases h : i = 0
  · subst i
    have hx := constClass_bijective (X := X) (A := A)
    have hy := constClass_bijective (X := Y) (A := A)
    exact (Function.Bijective.of_comp_iff _ hy).mp (by
      rw [show ((pull A f).H 0) ∘ (constClass Y) = constClass X from funext (pull_constClass f)]
      exact hx)
  · have := cohom_subsingleton_contractible (X := X) (A := A) h
    have := cohom_subsingleton_contractible (X := Y) (A := A) h
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Path
section

/-!
# Path evaluation and first cohomology

`pathEval p c` evaluates a one-cochain at the singular simplex attached
to a path from its source to its target; `loopValue` pairs loops with
cohomology. We identify H¹ on path-connected spaces with additive
homomorphisms on the fundamental group via this pairing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R]

/-- Evaluate on the simplex of a path. -/
def pathEval (p : Path x y) : (cochain A X).E 1 →+ A where
  toFun c := eval 1 (by rfl) c (edge p)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {c : (cochain A X).E 1}

lemma pathEval_apply (p : Path x y) (c : (cochain A X).E 1) :
    pathEval p c = eval 1 (by rfl) c (edge p) := rfl

@[simp] lemma pathEval_smul [Module R A] (r : R) (p : Path x y) (c : (cochain A X).E 1) :
    pathEval p (r • c) = r • pathEval p c := rfl

@[simp] lemma pathEval_pull (f : C(X,Y)) (p : Path x y) (c : (cochain A Y).E 1) :
    pathEval p ((pull A f).f 1 c) = pathEval (p.map f.continuous) c := rfl

@[simp] lemma pathEval_post (f : A →+ B) (p : Path x y) (c : (cochain A X).E 1) :
    pathEval p ((post X f).f 1 c) = f (pathEval p c) := rfl

@[simp] lemma pathEval_d (p : Path x y) (b : (cochain A X).E 0) :
    pathEval p ((cochain A X).d (by decide) b) = evalZero b y - evalZero b x :=
  eval_d_edge _ b p

@[simp] lemma pathEval_cast {x' y'} (hx : x' = x) (hy : y' = y) (p : Path x y) :
    pathEval (A := A) (p.cast hx hy) = pathEval p := rfl

lemma pathEval_congr {x' y'} {p : Path x y} {q : Path x' y'} (h : ∀ t, p t = q t) :
    pathEval (A := A) p = pathEval q := by
  have e : edge p = edge q := ContinuousMap.ext fun _ => h _
  exact AddMonoidHom.ext fun _ => by rw [pathEval_apply, pathEval_apply,e]

lemma pathEval_ext {d : (cochain A X).E 1}
    (h : ∀ ⦃x y⦄ (p : Path x y), pathEval p c = pathEval p d) : c = d :=
  eval_ext 1 (by rfl) fun s => by rw [← edge_toPath s]; exact h _

open scoped unitInterval

private lemma primitive [ContractibleSpace Y] (hc : (cochain A X).Cycle c) (f : C(Y,X)) :
    ∃ v : Y → A, ∀ ⦃x y⦄ (p : Path x y) (q : I → Y), Continuous q →
      (∀ t, f (q t) = p t) → pathEval p c = v (q 1) - v (q 0) := by
  obtain ⟨b,hb⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
      (hc.map (pull A f))).exists_d_eq (i := 0) (by decide)
  refine ⟨evalZero b, fun x y p q hq e => ?_⟩
  let q' : Path (q 0) (q 1) := ⟨⟨q,hq⟩, rfl, rfl⟩
  rw [← pathEval_d q' b, hb, pathEval_pull,
    pathEval_congr (p := q'.map f.continuous) (q := p) e]

lemma pathEval_refl (hc : (cochain A X).Cycle c) (x : X) :
    pathEval (Path.refl x) c = 0 := by
  obtain ⟨_,hv⟩ := primitive hc (ContinuousMap.const Unit x)
  exact (hv _ (fun _ => ()) continuous_const (fun _ => rfl)).trans (sub_self _)

lemma contractible_interval : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

local instance fieldb600p0 : OAI.projectionType (@contractible_interval) := @contractible_interval

lemma pathEval_homotopic (hc : (cochain A X).Cycle c) {p q : Path x y} (h : p.Homotopic q) :
    pathEval p c = pathEval q c := by
  obtain ⟨F⟩ := h
  obtain ⟨v,hv⟩ := primitive hc F.toContinuousMap
  have h0 := hv (Path.refl x) (fun t => (t,0)) (by fun_prop) F.source
  have h1 := hv (Path.refl y) (fun t => (t,1)) (by fun_prop) F.target
  rw [pathEval_refl hc, eq_comm, sub_eq_zero] at h0 h1
  rw [hv p (fun t => (0,t)) (by fun_prop) F.map_zero_left,
      hv q (fun t => (1,t)) (by fun_prop) F.map_one_left, h0, h1]

lemma pathEval_symm (hc : (cochain A X).Cycle c) (p : Path x y) :
    pathEval p.symm c = -pathEval p c := by
  obtain ⟨v,hv⟩ := primitive hc p.toContinuousMap
  rw [hv p.symm unitInterval.symm (by fun_prop) (fun _ => rfl),
      hv p id continuous_id (fun _ => rfl)]
  simp

lemma pathEval_trans (hc : (cochain A X).Cycle c) (p : Path x y) (q : Path y z) :
    pathEval (p.trans q) c = pathEval p c + pathEval q c := by
  obtain ⟨v,hv⟩ := primitive hc (p.trans q).toContinuousMap
  let half (t : I) : I := ⟨t.val/2, by
    constructor <;> linarith [t.property.1,t.property.2]⟩
  have h {x y z : X} (p : Path x y) (q : Path y z) (t) : p.trans q (half t) = p t := by
    rw [Path.trans_apply, dite_eq_left (show t.val/2 ≤ _ by linarith [t.property.2])]
    exact congrArg p (Subtype.ext (show 2 * (t.val / 2) = _ by ring))
  have hp := hv p half (by unfold half; fun_prop) (h p q)
  have hq := hv q.symm (fun t => unitInterval.symm (half t)) (by unfold half; fun_prop) (by
    intro t
    change (p.trans q).symm (half t) = _
    rw [Path.trans_symm]; exact h _ _ _)
  have h0 : half 0 = 0 := Subtype.ext (by simp [half])
  have h1 : unitInterval.symm (half 1) = half 1 := Subtype.ext (by norm_num [half])
  rw [h0] at hp
  rw [pathEval_symm hc, h0, unitInterval.symm_zero, h1] at hq
  rw [hv (p.trans q) id continuous_id (fun _ => rfl), hp, ← neg_neg (pathEval q c), hq]
  simp only [id_eq]
  abel

/-- Conversely, path-invariant additive assignments are precisely cocycles. -/
lemma cycle_of_pathEval
    (trans : ∀ ⦃x y z⦄ (p : Path x y) (q : Path y z),
      pathEval (p.trans q) c = pathEval p c + pathEval q c)
    (hom : ∀ ⦃x y⦄ ⦃p q : Path x y⦄, p.Homotopic q → pathEval p c = pathEval q c) :
    (cochain A X).Cycle c := by
  have : ContractibleSpace (simplex 2) :=
    (BarycentricSimplex.convex _).contractibleSpace ⟨_, (vertex 0).property⟩
  rw [cycle_iff 1 (by rfl)]
  intro s
  let path (j : Fin 3) :
      Path (vertex (j.succAbove 0)) (vertex (j.succAbove 1)) :=
    (toPath (face j)).cast (face_vertex ..).symm (face_vertex ..).symm
  have read (j) : eval 1 (by rfl) c (s.comp (face j)) =
      pathEval ((path j).map s.continuous) c := by
    rw [pathEval_apply, edge_map s, edge_cast, edge_toPath]
  simp only [read]
  have h := SimplyConnectedSpace.paths_homotopic (path 1) ((path 2).trans (path 0))
  rw [altSum_succ, altSum_succ, altSum_succ, altSum_nil]
  have hh := hom (h.map s)
  erw [Path.map_trans, trans] at hh
  rw [sub_zero, sub_eq_zero, eq_sub_iff_add_eq, add_comm]
  exact hh.symm

/-- Any assignment to paths gives a 1-cochain. -/
def ofPath (w : ∀ ⦃x y : X⦄, Path x y → A) : (cochain A X).E 1 :=
  (eval 1 (by rfl)).symm (fun s => w (toPath s))

@[simp] lemma pathEval_ofPath (w : ∀ ⦃x y : X⦄, Path x y → A) (p : Path x y) :
    pathEval p (ofPath w) = w p := by
  have h {x' y'} (e : x' = x) (f : y' = y) : w (p.cast e f) = w p := by
    subst x'; subst y'; rfl
  rw [ofPath, pathEval_apply, AddEquiv.apply_symm_apply, toPath_edge,h]

/-! ### Loops -/

/-- Evaluate cohomology on a loop. -/
def loopValue (p : Path x x) : cohom A X 1 →+ A :=
  (cochain A X).desc (pathEval p) (fun _ _ _ _ => map_add ..) (by
    intro _ h; obtain ⟨b,rfl⟩ := h.exists_d_eq (i := 0) (by decide); simp)

@[simp] lemma loopValue_cl (p : Path x x) (hc : (cochain A X).Cycle c) :
    loopValue p ((cochain A X).cl c) = pathEval p c :=
  Cx.desc_cl _ _ _ hc

@[simp] lemma loopValue_pull (f : C(X,Y)) (p : Path x x) (a : cohom A Y 1) :
    loopValue p ((pull A f).H 1 a) = loopValue (p.map f.continuous) a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, loopValue_cl _ (hc.map _), loopValue_cl _ hc, pathEval_pull]

@[simp] lemma loopValue_post (f : A →+ B) (p : Path x x) (a : cohom A X 1) :
    loopValue p ((post X f).H 1 a) = f (loopValue p a) := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, loopValue_cl _ (hc.map _), loopValue_cl _ hc, pathEval_post]

@[simp] lemma loopValue_smul [Module R A] (r : R) (p : Path x x) (a : cohom A X 1) :
    loopValue p (r • a) = r • loopValue p a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [← Cx.cl_smul r hc, loopValue_cl _ (hc.smul r), loopValue_cl _ hc, pathEval_smul]

@[simp] lemma loopValue_cast {x'} (p : Path x x) (h : x' = x) :
    loopValue (A := A) (p.cast h h) = loopValue p := by subst x'; rfl

lemma loopValue_congr {p : Path x x} {q : Path y y} (h : ∀ t, p t = q t) :
    loopValue (A := A) p = loopValue q := by
  obtain rfl : x = y := by simpa using h 0
  rw [Path.ext (funext h)]

lemma loopValue_homotopic {p q : Path x x} (h : p.Homotopic q) :
    loopValue (A := A) p = loopValue q := by
  refine Cx.H_ext fun _ hc => ?_
  rw [loopValue_cl _ hc, loopValue_cl _ hc, pathEval_homotopic hc h]

@[simp] lemma loopValue_trans (p q : Path x x) (a : cohom A X 1) :
    loopValue (p.trans q) a = loopValue p a + loopValue q a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  simp only [loopValue_cl _ hc, pathEval_trans hc]

@[simp] lemma loopValue_refl (x : X) (a : cohom A X 1) : loopValue (Path.refl x) a = 0 := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [loopValue_cl _ hc, pathEval_refl hc]

@[simp] lemma loopValue_symm (p : Path x x) (a : cohom A X 1) :
    loopValue p.symm a = -loopValue p a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  simp only [loopValue_cl _ hc, pathEval_symm hc]

lemma loopValue_conj (p : Path x y) (q : Path y y) :
    loopValue (A := A) ((p.trans q).trans p.symm) = loopValue q := by
  refine Cx.H_ext fun _ hc => ?_
  simp only [loopValue_cl _ hc, pathEval_trans hc, pathEval_symm hc]
  abel

lemma bdry_of_pathEval_loops (hc : (cochain A X).Cycle c)
    (h : ∀ (x : X) (p : Path x x), pathEval p c = 0) :
    (cochain A X).Bdry c := by
  choose b hb using ZerothHomotopy.mk_surjective (X := X)
  have j (x : X) : Joined (b (ZerothHomotopy.mk x)) x :=
    Quotient.exact (hb _)
  let l (x : X) := (j x).some
  refine (Cx.bdry_iff (i := 0) (by decide) _).mpr
    ⟨evalZero.symm (fun x => pathEval (l x) c), pathEval_ext fun x y p => ?_⟩
  rw [pathEval_d, AddEquiv.apply_symm_apply]
  have e := h _ (((l x).trans p).trans
    ((l y).symm.cast rfl (congrArg b (ZerothHomotopy.sound p))))
  rw [pathEval_trans hc, pathEval_trans hc, pathEval_cast, pathEval_symm hc,
    ← sub_eq_add_neg, sub_eq_zero] at e
  rw [← e, add_sub_cancel_left]

lemma loopValue_ext {a b : cohom A X 1}
    (h : ∀ (x : X) (p : Path x x), loopValue p a = loopValue p b) : a = b := by
  obtain ⟨c,hc,e⟩ := Cx.cl_surj (a - b)
  rw [← sub_eq_zero, ← e, Cx.cl_eq_zero hc]
  exact bdry_of_pathEval_loops hc fun _ p => by
    rw [← loopValue_cl p hc, e, map_sub, h, sub_self]

lemma loopValue_ext_based [PathConnectedSpace X] {a b : cohom A X 1}
    (h : ∀ p : Path x x, loopValue p a = loopValue p b) : a = b := by
  refine loopValue_ext fun y q => ?_
  rw [← loopValue_conj (PathConnectedSpace.somePath x y) q, h]

/-! ### Identification with fundamental group characters -/

/-- Class of a loop in the fundamental group, written additively.
Caution: this uses reverse concatenation for addition, as in Mathlib. -/
def loopClass (p : Path x x) : Additive (FundamentalGroup X x) :=
  Additive.ofMul (FundamentalGroup.fromPath ⟦p⟧)

lemma loopClass_surjective : Function.Surjective (loopClass (x := x)) := fun q => by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath q.toMul)
  exact ⟨p, congrArg (fun t => Additive.ofMul (FundamentalGroup.fromPath t)) hp⟩

@[simp] lemma loopClass_trans (p q : Path x x) :
    loopClass (p.trans q) = loopClass q + loopClass p := rfl

@[simp] lemma loopClass_refl : loopClass (.refl x) = 0 := rfl

@[simp] lemma loopClass_symm (p : Path x x) :
    loopClass p.symm = -loopClass p := rfl

def fundamentalValue (x : X) (u : Additive (FundamentalGroup X x)) : cohom A X 1 →+ A :=
  Quotient.lift loopValue (fun _ _ h => loopValue_homotopic h)
    (FundamentalGroup.toPath u.toMul)

@[simp] lemma fundamentalValue_class (p : Path x x) :
    fundamentalValue (A := A) x (loopClass p) = loopValue p := rfl

def character (x : X) : cohom A X 1 →+ (Additive (FundamentalGroup X x) →+ A) where
  toFun a :=
    { toFun := fun u => fundamentalValue x u a
      map_zero' := loopValue_refl x a
      map_add' := by
        intro u v
        obtain ⟨p,rfl⟩ := loopClass_surjective u
        obtain ⟨q,rfl⟩ := loopClass_surjective v
        exact (loopValue_trans q p a).trans (add_comm ..) }
  map_zero' := AddMonoidHom.ext fun u => map_zero (fundamentalValue x u)
  map_add' a b := AddMonoidHom.ext fun u => map_add (fundamentalValue x u) a b

@[simp] lemma character_class (a : cohom A X 1) (p : Path x x) :
    character x a (loopClass p) = loopValue p a := rfl

@[simp] lemma character_smul [Module R A] (r : R) (a : cohom A X 1) :
    character x (r • a) = r • character x a := by
  refine AddMonoidHom.ext fun u => ?_
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  exact loopValue_smul ..

lemma character_pull (f : C(X,Y)) (a : cohom A Y 1)
    (u : Additive (FundamentalGroup X x)) :
    character x ((pull A f).H 1 a) u =
      character (f x) a (Additive.ofMul (FundamentalGroup.map f x u.toMul)) := by
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  exact loopValue_pull ..

lemma character_post (f : A →+ B) (a : cohom A X 1)
    (u : Additive (FundamentalGroup X x)) :
    character x ((post X f).H 1 a) u = f (character x a u) := by
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  exact loopValue_post ..

section
open Path.Homotopic.Quotient

variable {o : X} (l : ∀ x : X, Path o x)

private def closePath (p : Path x y) : Additive (FundamentalGroup X o) :=
  loopClass (((l x).trans p).trans (l y).symm)

private lemma closePath_as (p : Path x y) :
    FundamentalGroup.toPath (closePath l p).toMul =
      ((mk (l x)).trans (mk p)).trans (mk (l y)).symm := rfl

private lemma loop_ext {a b : Additive (FundamentalGroup X o)}
    (h : FundamentalGroup.toPath a.toMul = FundamentalGroup.toPath b.toMul) : a = b :=
  congrArg (fun t => Additive.ofMul (FundamentalGroup.fromPath t)) h

private lemma closePath_trans (p : Path x y) (q : Path y z) :
    closePath l (p.trans q) = closePath l q + closePath l p := by
  apply loop_ext
  change FundamentalGroup.toPath (closePath l (p.trans q)).toMul =
      (FundamentalGroup.toPath (closePath l p).toMul).trans
        (FundamentalGroup.toPath (closePath l q).toMul)
  rw [closePath_as, closePath_as, closePath_as, mk_trans]
  simp only [trans_assoc]
  rw [← trans_assoc (mk (l y)).symm, symm_trans, refl_trans]

private lemma closePath_hom {p q : Path x y} (h : p.Homotopic q) :
    closePath l p = closePath l q := by
  apply loop_ext
  change FundamentalGroup.toPath (closePath l p).toMul =
    FundamentalGroup.toPath (closePath l q).toMul
  rw [closePath_as, closePath_as, show mk p = mk q from Quotient.sound h]

end

variable [PathConnectedSpace X]

theorem character_bijective : Function.Bijective (character (A := A) x) := by
  constructor
  · exact fun _ _ e => loopValue_ext_based (x := x) (fun p => DFunLike.congr_fun e (loopClass p))
  intro χ
  let l := PathConnectedSpace.somePath x
  let c := ofPath (fun _ _ p => χ (closePath l p))
  have hc : (cochain A X).Cycle c := by
    apply cycle_of_pathEval
    · intro _ _ _ _ _
      simp only [c, pathEval_ofPath, closePath_trans, map_add]
      exact add_comm _ _
    · intro _ _ _ _ h
      simp only [c, pathEval_ofPath, closePath_hom l h]
  refine ⟨(cochain A X).cl c, AddMonoidHom.ext (fun u => ?_)⟩
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  rw [character_class, loopValue_cl _ hc]
  simp only [c, pathEval_ofPath, closePath, loopClass_trans, loopClass_symm, map_add, map_neg]
  abel

/-- Evaluation identifies cohomology with characters. -/
def characterEquiv (x : X) [Module R A] :
    cohom A X 1 ≃ₗ[R] (Additive (FundamentalGroup X x) →+ A) :=
  LinearEquiv.ofBijective
    { character x with map_smul' := character_smul }
    character_bijective

@[simp] lemma characterEquiv_apply [Module R A] (a : cohom A X 1) :
    characterEquiv (R := R) x a = character x a := rfl

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Turn
section

/-!
# Log continuation and winding

`genLoop` winds once positively in `ℂˣ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {x y z : ℂˣ}

/-- Exponential with values in units. -/
def cexp : C(ℂ,ℂˣ) where
  toFun a := Units.mk0 a.exp a.exp_ne_zero
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr Complex.continuous_exp

lemma cexp_cover : IsCoveringMap cexp := by
  have h : IsCoveringMap (unitsHomeomorphNeZero ∘ cexp) := Complex.isCoveringMap_exp
  simpa [← Function.comp_assoc] using h.homeomorph_comp unitsHomeomorphNeZero.symm

@[simp] lemma coe_cexp (a) : (cexp a : ℂ) = Complex.exp a := rfl

@[simp] lemma cexp_zero : cexp 0 = 1 := Units.ext Complex.exp_zero

lemma cexp_add (a b) : cexp (a+b) = cexp a * cexp b := Units.ext (Complex.exp_add ..)

lemma cexp_sub (a b) : cexp (a-b) = cexp a / cexp b := Units.ext (by simp [Complex.exp_sub])

@[simp] lemma cexp_log (x : ℂˣ) : cexp (Complex.log x) = x := Units.ext (Complex.exp_log x.ne_zero)

lemma cexp_surjective : Function.Surjective cexp := fun x => ⟨_,cexp_log x⟩

instance : PathConnectedSpace ℂˣ := cexp_surjective.pathConnectedSpace cexp.continuous

/-- Continuous log along a path, with principal starting value. -/
def logAlong (p : Path x y) : C(I,ℂ) :=
  cexp_cover.liftPath p.toContinuousMap (Complex.log x) (p.source.trans (cexp_log _).symm)

@[simp] lemma cexp_logAlong (p : Path x y) (t) : cexp (logAlong p t) = p t :=
  congrFun (cexp_cover.liftPath_lifts ..) t

@[simp] lemma logAlong_zero (p : Path x y) : logAlong p 0 = Complex.log x :=
  cexp_cover.liftPath_zero ..

/-- Change of log along a path. -/
def logDelta (p : Path x y) : ℂ := logAlong p 1 - logAlong p 0

lemma cexp_logDelta (p : Path x y) : cexp (logDelta p) = y / x := by
  rw [logDelta, cexp_sub, cexp_logAlong, cexp_logAlong, p.source,p.target]

lemma exp_logDelta (p : Path x y) : Complex.exp (logDelta p) = y / (x : ℂ) := by
  rw [← coe_cexp, cexp_logDelta, Units.val_div_eq_div_val]

lemma logDelta_eq (p : Path x y) (q : I → ℂ) (hq : Continuous q)
    (e : ∀ t, Complex.exp (q t) = (p t : ℂ)) :
    logDelta p = q 1 - q 0 := by
  have h : (fun t => logAlong p t - logAlong p 0) = (fun t => q t - q 0) :=
    cexp_cover.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => by
        have hq (t) : cexp (q t) = p t := Units.ext (e t)
        simp only [Function.comp_apply, cexp_sub, hq, cexp_logAlong]) 0 (by simp)
  exact congrFun h 1

lemma exists_logPath (p : Path x y) {a} (ha : cexp a = x) :
    ∃ r : Path a (a + logDelta p), ∀ t, cexp (r t) = p t := by
  obtain ⟨r,he,h0⟩ := cexp_cover.exists_path_lifts p.toContinuousMap a (p.source.trans ha.symm)
  have hr (t) : cexp (r t) = p t := congrFun he t
  exact ⟨⟨r, h0, by
    rw [logDelta_eq p r r.continuous (fun t => congrArg Units.val (hr t)),h0,add_sub_cancel]
    rfl⟩,hr⟩

lemma logDelta_eq_path (p : Path x y) {a b} (r : Path a b) (h : ∀ t, cexp (r t) = p t) :
    logDelta p = b - a := by
  rw [logDelta_eq p r r.continuous (fun t => congrArg Units.val (h t)),r.source,r.target]

@[simp] lemma logDelta_trans (p : Path x y) (q : Path y z) :
    logDelta (p.trans q) = logDelta p + logDelta q := by
  obtain ⟨a,ha⟩ := cexp_surjective x
  obtain ⟨r,hr⟩ := exists_logPath p ha
  obtain ⟨s,hs⟩ := exists_logPath q (a := a + logDelta p) (by rw [← r.target,hr,p.target])
  rw [logDelta_eq_path _ (r.trans s) (by
    intro t
    rw [Path.trans_apply, Path.trans_apply]
    split
    · rw [hr]
    · rw [hs])]
  abel

@[simp] lemma logDelta_refl : logDelta (.refl x) = 0 :=
  (logDelta_eq_path (.refl x) (.refl (Complex.log x)) (fun _ => cexp_log _)).trans (sub_self _)

lemma homotopic_iff_logDelta {p q : Path x y} :
    p.Homotopic q ↔ logDelta p = logDelta q := by
  constructor
  · intro h
    rw [logDelta,logDelta,logAlong_zero,logAlong_zero, sub_left_inj]
    exact cexp_cover.liftPath_apply_one_eq_of_homotopicRel h _ _ _
  · intro e
    obtain ⟨a,ha⟩ := cexp_surjective x
    obtain ⟨r,hr⟩ := exists_logPath p ha
    have := exists_logPath q ha
    rw [← e] at this
    obtain ⟨s,hs⟩ := this
    have hb : y = cexp (a + logDelta p) := by rw [← r.target,hr,p.target]
    have h := ((SimplyConnectedSpace.paths_homotopic r s).map cexp).pathCast ha.symm hb
    rw [show ((r.map cexp.continuous).cast ha.symm hb) = p from Path.ext (funext hr),
      show ((s.map cexp.continuous).cast ha.symm hb) = q from Path.ext (funext hs)] at h
    exact h

@[simp] lemma logDelta_symm (p : Path x y) : logDelta p.symm = -logDelta p := by
  rw [eq_neg_iff_add_eq_zero, ← logDelta_trans, homotopic_iff_logDelta.mp
    (Path.Homotopic.symm_trans p), logDelta_refl]

/-- Exponential path, given a logarithm of the ratio. -/
def ofLog (x y : ℂˣ) (l : ℂ) (h : l.exp = y / (x : ℂ)) : Path x y where
  toFun t := x * cexp (l * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    have e : cexp l = y / x := Units.ext (by rw [Units.val_div_eq_div_val]; exact h)
    simp [e]

@[simp] lemma ofLog_apply (l : ℂ) h t : ofLog x y l h t = x * cexp (l * (t : ℝ)) := rfl

@[simp] lemma logDelta_ofLog (l : ℂ) h : logDelta (ofLog x y l h) = l := by
  rw [logDelta_eq _ (fun t => Complex.log x + l * (t : ℝ)) (by fun_prop)]
  · simp
  · intro t
    rw [← coe_cexp,cexp_add,cexp_log]; rfl

lemma homotopic_ofLog_iff (p : Path x y) (l : ℂ) h :
    p.Homotopic (ofLog x y l h) ↔ logDelta p = l := by
  rw [homotopic_iff_logDelta,logDelta_ofLog]

/-- Paths up to homotopy are logarithms of the ratio. -/
def logDeltaEquiv (x y : ℂˣ) :
    Path.Homotopic.Quotient x y ≃ {l : ℂ // l.exp = y / (x : ℂ)} where
  toFun := Quotient.lift (fun p => ⟨logDelta p,exp_logDelta p⟩)
    (fun _ _ h => Subtype.ext (homotopic_iff_logDelta.mp h))
  invFun l := ⟦ofLog x y l.val l.property⟧
  left_inv := Quotient.ind (fun p => Eq.symm (Quotient.sound ((homotopic_ofLog_iff p ..).mpr rfl)))
  right_inv _ := Subtype.ext (logDelta_ofLog ..)

/-- Positive generator. -/
def genLoop : Path (1 : ℂˣ) 1 :=
  ofLog 1 1 ((2 * (Real.pi : ℂ) * Complex.I)) (by rw [Complex.exp_two_pi_mul_I]; simp)

lemma genLoop_apply (t) : genLoop t = cexp (((2 * (Real.pi : ℂ) * Complex.I)) * (t : ℝ)) := by simp [genLoop]

@[simp] lemma logDelta_genLoop : logDelta genLoop = ((2 * (Real.pi : ℂ) * Complex.I)) := logDelta_ofLog ..

lemma exists_logDelta_int (p : Path x x) : ∃ n : ℤ, logDelta p = n * ((2 * (Real.pi : ℂ) * Complex.I)) :=
  Complex.exp_eq_one_iff.mp (by rw [exp_logDelta,div_self x.ne_zero])

/-- Winding number in units. -/
def wind (p : Path x x) : ℤ := (exists_logDelta_int p).choose

lemma logDelta_wind (p : Path x x) : logDelta p = wind p * ((2 * (Real.pi : ℂ) * Complex.I)) :=
  (exists_logDelta_int p).choose_spec

lemma wind_eq (p : Path x x) (n : ℤ) (h : logDelta p = n * ((2 * (Real.pi : ℂ) * Complex.I))) : wind p = n := by
  have nz : ((2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact_mod_cast mul_right_cancel₀ nz ((logDelta_wind p).symm.trans h)

@[simp] lemma wind_trans (p q : Path x x) : wind (p.trans q) = wind p + wind q := by
  apply wind_eq
  rw [logDelta_trans,logDelta_wind p,logDelta_wind q,Int.cast_add,add_mul]

@[simp] lemma wind_genLoop : wind genLoop = 1 := wind_eq _ _ (by simp)

@[simp] lemma wind_refl : wind (.refl x) = 0 := wind_eq _ _ (by simp)

lemma homotopic_iff_wind {p q : Path x x} : p.Homotopic q ↔ wind p = wind q := by
  rw [homotopic_iff_logDelta]
  exact ⟨fun h => wind_eq _ _ (h.trans (logDelta_wind q)), fun h =>
    (logDelta_wind p).trans (by rw [h, ← logDelta_wind])⟩

def windHom (x : ℂˣ) : Additive (FundamentalGroup ℂˣ x) →+ ℤ where
  toFun u := Quotient.lift wind (fun _ _ h => homotopic_iff_wind.mp h)
    (FundamentalGroup.toPath u.toMul)
  map_zero' := wind_refl
  map_add' := by
    intro u v
    obtain ⟨p,rfl⟩ := loopClass_surjective u
    obtain ⟨q,rfl⟩ := loopClass_surjective v
    exact (wind_trans q p).trans (add_comm ..)

def windEquiv (x : ℂˣ) : Additive (FundamentalGroup ℂˣ x) ≃+ ℤ :=
  AddEquiv.ofBijective (windHom x) (by
    constructor
    · intro u v h
      obtain ⟨p,rfl⟩ := loopClass_surjective u
      obtain ⟨q,rfl⟩ := loopClass_surjective v
      exact congrArg (fun t => Additive.ofMul (FundamentalGroup.fromPath t))
        (show Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q from
          Quotient.sound (homotopic_iff_wind.mpr h))
    · intro n
      let p := ofLog x x (n * ((2 * (Real.pi : ℂ) * Complex.I)))
        (by rw [Complex.exp_int_mul_two_pi_mul_I,div_self x.ne_zero])
      exact ⟨loopClass p,wind_eq _ _ (logDelta_ofLog ..)⟩)

@[simp] lemma windEquiv_loopClass (p : Path x x) : windEquiv x (loopClass p) = wind p := rfl

lemma loopClass_eq (p : Path (1 : ℂˣ) 1) : loopClass p = wind p • loopClass genLoop := by
  apply (windEquiv 1).injective
  rw [map_zsmul,windEquiv_loopClass,windEquiv_loopClass,wind_genLoop]
  simp

variable {A : Type} [AddCommGroup A]

lemma loopValue_eq_wind (p : Path x x) (a : cohom A ℂˣ 1) :
    loopValue p a = wind p • loopValue genLoop a := by
  let t := PathConnectedSpace.somePath 1 x
  have e : wind ((t.trans p).trans t.symm) = wind p := by
    apply wind_eq
    rw [logDelta_trans,logDelta_trans, logDelta_symm, ← logDelta_wind]
    abel
  rw [← loopValue_conj t p, ← character_class, loopClass_eq, e, map_zsmul, character_class]

theorem loopValue_genLoop_bijective : Function.Bijective (loopValue (A := A) genLoop) := by
  constructor
  · exact fun a b h => loopValue_ext
      (fun _ p => by rw [loopValue_eq_wind p a, loopValue_eq_wind p b,h])
  · intro a
    obtain ⟨b,hb⟩ := (character_bijective (x := (1 : ℂˣ))).2
      ((zmultiplesHom A a).comp (windHom 1))
    refine ⟨b,?_⟩
    rw [← character_class,hb]
    change wind genLoop • a = _
    simp

/-- Cohomology class determined by its value on `genLoop`. -/
def windClass : A ≃+ cohom A ℂˣ 1 :=
  (AddEquiv.ofBijective _ loopValue_genLoop_bijective).symm

@[simp] lemma windClass_symm (a : cohom A ℂˣ 1) :
    windClass.symm a = loopValue genLoop a := rfl

@[simp] lemma genLoop_windClass (a : A) : loopValue genLoop (windClass a) = a :=
  windClass.symm_apply_apply a

@[simp] lemma windClass_genLoop (a : cohom A ℂˣ 1) : windClass (loopValue genLoop a) = a :=
  windClass.apply_symm_apply a

lemma loopValue_windClass (p : Path x x) (a : A) : loopValue p (windClass a) = wind p • a := by
  rw [loopValue_eq_wind, genLoop_windClass]

@[simp] lemma windClass_smul {R : Type} [Ring R] [Module R A] (r : R) (a : A) :
    windClass (r • a) = r • windClass a := by
  apply loopValue_genLoop_bijective.1; simp

@[simp] lemma post_windClass {B : Type} [AddCommGroup B] (f : A →+ B) (a : A) :
    (post ℂˣ f).H 1 (windClass a) = windClass (f a) := by
  apply loopValue_genLoop_bijective.1; simp

@[simp] lemma logDelta_mul {x' y' : ℂˣ} (p : Path x y) (q : Path x' y') :
    logDelta (p.mul q) = logDelta p + logDelta q := by
  rw [logDelta_eq _ (fun t => logAlong p t + logAlong q t) (by fun_prop)]
  · unfold logDelta; abel
  · intro t
    rw [← coe_cexp,cexp_add,cexp_logAlong,cexp_logAlong]; rfl

@[simp] lemma wind_mul (p : Path x x) (q : Path y y) :
    wind (p.mul q) = wind p + wind q := by
  apply wind_eq
  rw [logDelta_mul,logDelta_wind p,logDelta_wind q, Int.cast_add,add_mul]

variable {X : Type} [TopologicalSpace X]

lemma pull_mul_units (f g : C(X,ℂˣ)) (a : cohom A ℂˣ 1) :
    (pull A (f*g)).H 1 a = (pull A f).H 1 a + (pull A g).H 1 a := by
  refine loopValue_ext (fun _ p => ?_)
  rw [map_add,loopValue_pull,loopValue_pull,loopValue_pull]
  let r := p.map f.continuous
  let s := p.map g.continuous
  change loopValue (r.mul s) a = loopValue r a + loopValue s a
  rw [loopValue_eq_wind (r.mul s),loopValue_eq_wind r,loopValue_eq_wind s,
    wind_mul,add_smul]

end OAI.NumberTheory.Transcendence.Betti

end
end
end
