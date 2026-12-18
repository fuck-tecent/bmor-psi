import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer002
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer003
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part013Pull
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part061Transfer
import Mathlib.Algebra.Ring.GeomSum

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src031

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Singmaster.Transport
open scoped Classical
variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [DecidableEq σ]
variable {w : τ → ℝ}

theorem graded_line (d : Direction σ s) {t : W p s (MvPolynomial τ K)}
    (ht : WDeg w 1 t) : Graded w (line d t) := by
  cases d with
  | inl i =>
    refine ⟨fun j => ?_,fun a => ?_⟩
    · by_cases h : j = i
      · subst j; simpa [line] using ht
      · simp [line,h]
    · simp [line]
  | inr a =>
    refine ⟨fun i => ?_,fun b => ?_⟩
    · simp [line]
    · simp only [line,coeff_monomial_apply]
      split
      next h =>
        subst b
        have ha : s-a.val.degree = 1 := by have := a.property; omega
        simpa only [ha,Nat.cast_one] using ht
      · exact WDeg.zero

theorem small_line (d : Direction σ s) {t : W p s (MvPolynomial τ K)}
    (ht : WLow w 1 t) : Small w (line d t) := by
  cases d with
  | inl i =>
    refine ⟨fun j => ?_,fun a => ?_⟩
    · by_cases h : j = i
      · subst j; simpa [line] using ht
      · simp [line,h]
    · simp [line]
  | inr a =>
    refine ⟨fun i => ?_,fun b => ?_⟩
    · simp [line]
    · simp only [line,coeff_monomial_apply]
      split
      · exact ht
      · exact WLow.zero

theorem deep_line (d : Direction σ s) {t : W p s K} (ht : W.base t = 0) :
    Deep (line d t) := by
  have hv : t ∈ V p s K 1 := by
    apply mem_V.mpr
    intro j hj
    have he : j = 0 := Fin.ext (by show j.val = 0;omega)
    rw [he,←W.base_apply,ht]
  cases d with
  | inl i =>
    refine ⟨fun j => ?_,fun a => ?_⟩
    · by_cases h : j = i
      · subst j; simpa [line] using hv
      · simp [line,h]
    · simp [line]
  | inr a =>
    refine ⟨fun i => ?_,fun b => ?_⟩
    · simp [line]
    · simp only [line,coeff_monomial_apply]
      split
      next h =>
        subst b
        have ha : s-a.val.degree = 1 := by have := a.property; omega
        simpa only [ha] using hv
      · exact Ideal.zero_mem _

variable [CharP K p]

theorem normal_line_eq (d : Direction σ s) {t u : W p s K} (he : W.base t = W.base u) :
    normal (line d t) = normal (line d u) := by
  rw [normal_eq_iff,←line_neg,←line_add]
  apply deep_line
  rw [map_add,map_neg,he,neg_add_cancel]

def linePath [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP K p] (d : Direction σ s) :
    Path 1 (fun x : K => line d (W.teich (p:=p) x)) where
  poly := line d (W.teich (X none))
  grade := graded_line _ (WDeg.teich (Deg.X (by simp [axisWt])))
  eval x := by
    rw [map_line,map_line,W.map_teich,W.map_teich]
    have he : evalAt (σ:=σ) (s:=s) x (X none) = C x :=
      aeval_X (fun i => Option.elim i (C x) X) none
    rw [he]
  shift x := by
    refine ⟨line d (W.teich (X none)),small_line _ (WLow.teich (Low.X le_rfl)),?_⟩
    rw [map_line,map_line,W.map_teich,W.map_teich,←line_add]
    apply normal_line_eq
    have he : around (σ:=σ) (s:=s) x (X none) = C x + X none :=
      aeval_X (fun i => Option.elim i (C x + X none) (fun j => X (some j))) none
    rw [map_add,W.base_teich,W.base_teich,W.base_teich,he]

end Singmaster.Graph
end

end Src031

section Src032

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Classical
variable {σ τ K : Type*} [CommRing K] {p s E : ℕ} [Fact p.Prime] [NeZero s]

theorem small_graph_move {w : τ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (D : MvPolynomial σ (W p s (MvPolynomial τ K)))
    (u z : σ → W p s (MvPolynomial τ K)) (hz : ∀ i, WLow w 1 (z i))
    : Small w ((graph s D u)⁻¹ * graph s D (u+z)) := by
  constructor
  · intro i
    rw [mul_u,inv_u,graph_u,graph_u,neg_add_cancel_left]
    exact hz i
  · intro a
    by_cases ha : a.degree < s
    · have h₁ := wLow_coeff_translate_sub hw z hz (translate u D) a
      have h₂ := wLow_coeff_translate_sub hw z hz (trunc s (translate u D)) a
      have he := h₁.sub h₂
      rw [coeff_sub_apply,coeff_sub_apply,coeff_trunc,ite_eq_left ha,
        sub_sub_sub_cancel_right] at he
      rw [mul_poly, inv_poly,graph_poly,graph_poly,graph_u,graph_u,map_neg,
        translate_translate,show u+z+ -u = z by abel,neg_add_eq_sub, coeff_sub_apply,
        coeff_trunc,ite_eq_left ha,add_comm u z,←translate_translate]
      exact he
    · have hn : a ∉ (((graph s D u)⁻¹ * graph s D (u+z)).poly).support := by
        intro H
        exact ha ((le_totalDegree H).trans_lt (G.degree_lt _))
      have hx : coeff a (((graph s D u)⁻¹ * graph s D (u+z)).poly) = 0 := notMem_support_iff.mp hn
      rw [hx]
      exact WLow.zero

variable [DecidableEq σ]

theorem graded_graph_axis (i : σ) (D : MvPolynomial σ (W p s K))
    (hD : D.degreeOf i ≤ E) (hE : 0 < E) (v : σ → W p s K) :
    Graded (axisWt (σ:=σ) (s:=s) E)
      (graph s (MvPolynomial.map (W.map C) D)
        (Function.update (W.map C ∘ v) i (W.teich (X none)))) := by
  let z : σ → W p s (Axis σ s K) :=
    Function.update (W.map C ∘ v) i (W.teich (X none))
  let r : σ → ℝ := fun j => if j = i then (E:ℝ)⁻¹ else 0
  have hz (j : σ) : WDeg (axisWt E) (r j) (z j) := by
    simp only [z,r,Function.update_apply,Function.comp_apply]
    split
    · exact WDeg.teich (Deg.X le_rfl)
    · exact WDeg.map_C
  constructor
  · intro j
    apply (hz j).mono
    unfold r
    split
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hE)
    · exact zero_le_one
  · intro a
    rw [graph_poly,coeff_trunc]
    split
    next ha =>
      rw [coeff_translate,hasse_map,eval_eq]
      apply WDeg.sum
      intro b hb
      have hd : b i ≤ E :=
        (monomial_le_degreeOf i (support_map_subset _ _ hb)).trans
          ((degreeOf_hasse_le a D i).trans ((Nat.sub_le _ _).trans hD))
      have hp : WDeg (axisWt E) (∑ j ∈ b.support, (b j : ℝ)*r j)
          (∏ j ∈ b.support, z j ^ b j) := WDeg.prod fun j _ => (hz j).pow _
      have hb' : ∑ j ∈ b.support, (b j : ℝ)*r j ≤ 1 := by
        simp only [r,mul_ite,mul_zero,Finset.sum_ite_eq',←div_eq_mul_inv]
        split
        · exact (div_le_one (by positivity : 0 < (E:ℝ))).mpr (by exact_mod_cast hd)
        · exact zero_le_one
      rw [coeff_map]
      apply ((WDeg.map_C).mul hp).mono
      rw [zero_add]
      exact hb'.trans (by exact_mod_cast (show 1 ≤ s-a.degree by omega))
    · exact WDeg.zero

omit [DecidableEq σ] [NeZero s] in
private theorem fixedW {τ' : Type*} (f : MvPolynomial τ K →+* MvPolynomial τ' K)
    (hf : ∀ x, f (C x) = C x) (t : W p s K) : W.map f (W.map C t) = W.map C t := by
  apply W.ext
  intro j
  simp only [W.slot_map,hf]

theorem param_graph_map {τ' : Type*} (f : MvPolynomial τ K →+* MvPolynomial τ' K)
    (hf : ∀ x, f (C x) = C x) (i : σ) (D : MvPolynomial σ (W p s K))
    (v : σ → W p s K) (a : MvPolynomial τ K) :
    map (W.map f) (graph s (MvPolynomial.map (W.map C) D)
      (Function.update (W.map C ∘ v) i (W.teich a))) =
    graph s (MvPolynomial.map (W.map C) D)
      (Function.update (W.map C ∘ v) i (W.teich (f a))) := by
  rw [map_graph,Function.comp_update,W.map_teich]
  have he : MvPolynomial.map (W.map f) (MvPolynomial.map (W.map C) D) =
      MvPolynomial.map (W.map C) D := by
    ext a
    simp only [coeff_map,fixedW f hf]
  have hu : W.map f ∘ (W.map C ∘ v) = W.map C ∘ v := funext fun _ => fixedW _ hf _
  rw [he,hu]

variable [CharP K p] [Fintype σ]
def graphPath (i : σ) (D : MvPolynomial σ (W p s K))
    (hD : D.degreeOf i ≤ E) (hE : 0 < E) (v : σ → W p s K) :
    Path E (fun x : K => graph s D (Function.update v i (W.teich x))) where
  poly := graph s (MvPolynomial.map (W.map C) D)
    (Function.update (W.map C ∘ v) i (W.teich (X none)))
  grade := graded_graph_axis i D hD hE v
  eval x := by
    rw [param_graph_map _ (fun z => aeval_C _ _),map_graph,Function.comp_update,W.map_teich]
    have he : evalAt (σ:=σ) (s:=s) x (X none) = C x :=
      aeval_X (fun i => Option.elim i (C x) X) none
    rw [he]
  shift x := by
    let F : MvPolynomial σ (W p s (Axis σ s K)) := MvPolynomial.map (W.map C) D
    let u : σ → W p s (Axis σ s K) := Function.update (W.map C ∘ v) i (W.teich (C x))
    let z : σ → W p s (Axis σ s K) := Pi.single i (W.teich (X none))
    have hz : ∀ j, WLow (jetWt p) 1 (z j) := by
      intro j
      by_cases hj : j = i
      · subst j
        unfold z
        rw [Pi.single_eq_same]
        exact WLow.teich (Low.X le_rfl)
      · simp [z,hj]
    have he : around (σ:=σ) (s:=s) x (X none) = C x + X none :=
      aeval_X (fun i => Option.elim i (C x + X none) (fun j => X (some j))) none
    refine ⟨_,small_graph_move jetWt_nonneg F u z hz,?_⟩
    rw [param_graph_map _ (fun z => aeval_C _ _),map_graph,Function.comp_update,W.map_teich,he]
    change _ = normal (graph s F u * ((graph s F u)⁻¹ * graph s F (u+z)))
    rw [mul_inv_cancel_left]
    apply normal_graph_eq
    intro j
    by_cases hj : j = i
    · subst j; simp [u,z]
    · simp [u,z,hj]

end Singmaster.Graph
end

end Src032

section Src033

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Transport Singmaster.Transport
open scoped Classical Matrix
variable {σ : Type} {p s E ν m q : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable {a ω : ℝ}

def W₀ (σ : Type) [Fintype σ] (s : ℕ) : ℕ := Fintype.card (Slot σ s)
def degreeCap (s q : ℕ) : ℕ := 4*s^2*q

abbrev VIndex (σ : Type) [Fintype σ] (s p q : ℕ) [NeZero s] [Fact p.Prime] :=
  ↥(largeMonomials σ s p ((degreeCap s q:ℝ)*(p:ℝ)^(s-1)))
abbrev BIndex (σ : Type) [Fintype σ] (s p q : ℕ) [Fact p.Prime] (a : ℝ) :=
  ↥(smallMonomials σ s p (a*q*(p:ℝ)^(s-1)))

def sectionAt (q : ℕ) (a : ℝ) (g : G σ s (W p s (ZMod p))) :
    Matrix (VIndex σ s p q) (BIndex σ s p q a) (ZMod p) := frame _ _ g

def projection (σ : Type) [Fintype σ] (s p q : ℕ) [NeZero s] [Fact p.Prime] (a : ℝ) :
    Matrix (BIndex σ s p q a) (VIndex σ s p q) (ZMod p) := tests _ _ _

theorem std_subset (ha : a ≤ 1/4) :
    smallMonomials σ s p (a*q*(p:ℝ)^(s-1)) ⊆
      largeMonomials σ s p ((degreeCap s q:ℝ)*(p:ℝ)^(s-1)) := by
  apply tests_subset
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold degreeCap
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg s)]

theorem projection_section (ha : a ≤ 1/4) (g : G σ s (W p s (ZMod p))) :
    projection σ s p q a * sectionAt q a g = 1 :=
  tests_frame (std_subset ha) g

theorem section_normal (ha : a ≤ 1/4)
    {g h : G σ s (W p s (ZMod p))} (he : normal g = normal h) :
    sectionAt q a g = sectionAt q a h := frame_normal_eq _ he (std_subset ha)

structure Fit (σ : Type) [Fintype σ] (s E q m ν : ℕ) (a ω : ℝ) : Prop where
  deg : 0 < E
  pos : 0 < a
  small : a ≤ 1/4
  qpos : 0 < q
  nonneg : 0 ≤ ω
  thin : 4*W₀ σ s*ω ≤ a
  many : (W₀ σ s:ℝ) ≤ ω*q
  orders : (ν:ℝ) ≤ ω*q
  nodes : E*(degreeCap s q:ℝ) ≤ ω*(m*ν)

def loss (σ : Type) [Fintype σ] (s : ℕ) (a ω : ℝ) : ℝ := 8*W₀ σ s*ω/a+ω

def Move (q m ν : ℕ) (a ω : ℝ) (u : W p s (ZMod p) → G σ s (W p s (ZMod p))) : Prop :=
  ∀ z : W p s (ZMod p),
    ((discrepancy (fun j : Hermite.Slot m ν => sectionAt q a (u j.1.val))
      (fun i => sectionAt q a (u (z + i.1.val))) (Hermite.matrix (W.base z))).rank : ℝ) ≤
      loss σ s a ω*(m*ν)*Fintype.card (BIndex σ s p q a)

theorem move_of_path {u : W p s (ZMod p) → G σ s (W p s (ZMod p))}
    (H : Path E (fun x => u (W.teich x))) (f : Fit σ s E q m ν a ω) (hp : m ≤ p)
    (hn : ∀ t, normal (u t) = normal (u (W.teich (W.base t)))) : Move q m ν a ω u := by
  intro z
  have he (x : W p s (ZMod p)) :
      sectionAt q a (u x) = sectionAt q a (u (W.teich (W.base x))) :=
    section_normal f.small (hn x)
  have h₁ (j : Hermite.Slot m ν) : sectionAt q a (u j.1.val) =
      sectionAt q a (u (W.teich (j.1.val:ZMod p))) := by
    rw [he, map_natCast]
  have h₂ (j : Hermite.Slot m ν) : sectionAt q a (u (z+j.1.val)) =
      sectionAt q a (u (W.teich (W.base z + j.1.val))) := by
    rw [he, map_add,map_natCast]
  simp only [h₁,h₂,Fintype.card_coe]
  exact primitive_rank H f.deg f.pos f.small f.qpos f.nonneg f.thin f.many hp f.orders f.nodes
    (W.base z)

variable [DecidableEq σ]

theorem line_move (f : Fit σ s 1 q m ν a ω) (hp : m ≤ p)
    (g : G σ s (W p s (ZMod p))) (d : Direction σ s) :
    Move q m ν a ω (fun t => g * line d t) := by
  refine move_of_path ((linePath p d).left g) f hp ?_
  intro t
  rw [←normal_mul_normal, normal_line_eq d (u:=W.teich (W.base t)) (by rw [W.base_teich]),
    normal_mul_normal]

theorem graph_move (f : Fit σ s E q m ν a ω) (hp : m ≤ p)
    (g : G σ s (W p s (ZMod p))) (i : σ)
    (D : MvPolynomial σ (W p s (ZMod p))) (hD : D.degreeOf i ≤ E)
    (v : σ → W p s (ZMod p)) :
    Move q m ν a ω (fun t => g * graph s D (Function.update v i t)) := by
  refine move_of_path ((graphPath i D hD f.deg v).left g) f hp ?_
  intro t
  have he : normal (graph s D (Function.update v i t)) =
      normal (graph s D (Function.update v i (W.teich (W.base t)))) := by
    apply normal_graph_eq
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  rw [←normal_mul_normal,he,normal_mul_normal]

end Singmaster.Graph
end

end Src033

section Src034

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ K R : Type*} [CommRing K] [CommRing R] {p s : ℕ} [Fact p.Prime] [NeZero s]

theorem Short.tau_mul {g : G σ s (W p s K)} (hg : Short g) (z : W p s K) :
    Short (tau z * g) := by
  classical
  refine ⟨?_,?_⟩
  · simp only [mul_u,tau_u,zero_add]; exact hg.1
  · intro a
    rw [mul_poly,tau_poly,translate_C,coeff_add_apply,coeff_C_apply]
    split
    next h =>
      subst a
      rw [map_zero,Nat.sub_zero]
      exact lo_eq_self fun j hj => (j.isLt.not_ge hj).elim
    · rw [zero_add]; exact hg.2 a

variable [Finite σ]
def central (p : ℕ) [Fact p.Prime] (x : Slot σ s → K) : W p s K :=
  (cell p x).poly.coeff 0

theorem central_map (f : K →+* R) (x : Slot σ s → K) :
    W.map (p:=p) f (central p x) = central p (f ∘ x) := by
  unfold central
  rw [←cell_map, map_poly, coeff_map_apply]

theorem deg_central {τ : Type*} {w : τ → ℝ} {x : Slot σ s → MvPolynomial τ K}
    (hx : ∀ i, Deg w (largeWt p i) (x i)) : WDeg w s (central p x) := by
  simpa only [map_zero,Nat.sub_zero,central] using (graded_cell hx).2 0

def centerMask (u : W p s K) (g : G σ s (W p s K)) : W p s (MvPolynomial (Slot σ s) K) :=
  W.map C u * central p (point g⁻¹)

def centerInc (σ : Type*) [Finite σ] (u : W p s K) :
    W p s (MvPolynomial (Slot σ s) K) :=
  W.map C u * central p X

theorem deg_centerMask (u : W p s K) (g : G σ s (W p s K)) :
    WDeg (largeWt p) s (centerMask u g) := by
  simpa only [zero_add,centerMask] using (WDeg.map_C (x:=u)).mul (deg_central (deg_point g⁻¹))

theorem low_centerInc (u : W p s K) :
    WLow (smallWt p) 1 (centerInc σ u) := by
  have hx : Small (smallWt p) (cell p (X : Slot σ s → (MvPolynomial (Slot σ s) K))) :=
    small_cell fun _ => Low.X le_rfl
  have hw : ∀ i : Slot σ s, 0 ≤ smallWt p i := fun _ => zero_le_one.trans (smallWt_one_le _)
  simpa only [zero_add,centerInc,central] using
    (WLow.any hw (x:=W.map C u)).mul (hx.2 0)

variable [CharP K p]
theorem central_tau (z : W p s K) :
    central p (point (tau (σ:=σ) z)) = W.map C z + central p X := by
  classical
  unfold central
  rw [point,map_tau,cell_act,((short_cell X).tau_mul _).fixed,mul_poly,tau_poly,
    translate_C,coeff_add_apply,coeff_C_apply,ite_eq_left rfl]

theorem aeval_centerMask (u c : W p s K) (hu : u*c = 1) (g : G σ s (W p s K))
    (z : W p s K) :
    W.map (aeval (R:=K) (point (tau (c*z)*g))) (centerMask u g) =
      W.map C z + centerInc σ u := by
  let f := (aeval (R:=K) (point (tau (c*z)*g))).toRingHom
  have h₁ : W.map f (W.map C u) = W.map C u := by
    apply W.ext
    intro j
    rw [W.slot_map,W.slot_map]
    exact aeval_C _ _
  have h₂ : f ∘ point g⁻¹ = point (tau (c*z)) := by
    have h := point_mul g⁻¹ (tau (c*z)*g)
    rw [show g⁻¹ * (tau (c*z)*g) = tau (c*z) by rw [(tau_commute _ g).eq, inv_mul_cancel_left]] at h
    exact h.symm
  change W.map f (W.map C u * central p (point g⁻¹)) = _
  rw [map_mul,h₁,central_map,h₂,central_tau,mul_add,←map_mul,←mul_assoc,hu,one_mul]
  rfl

end Singmaster.Graph
end

end Src034

section Src035

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
open scoped Classical Matrix
variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable {S T : Finset (Slot σ s →₀ ℕ)}

theorem actionMat_tests (g : G σ s (W p s K)) (h : T ⊆ S) :
    actionMat S S g * (tests S T K)ᵀ = actionMat S T g := by
  rw [←Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i j
  rw [tests_mul h]
  rfl

omit [NeZero s] [Fintype σ] in
theorem tests_apply (h : T ⊆ S) (i : ↥T) (j : ↥S) :
    tests S T K i j = if (⟨i.val,h i.property⟩ : ↥S) = j then 1 else 0 := by
  exact if_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ rfl rfl

variable [CharP K p]

theorem lift_frame (g : G σ s (W p s K)) (h : T ⊆ S)
    (P : Matrix (↥S) (↥T) K) :
    ∃ Q : Matrix (↥S) (↥T) K, P = actionMat S S g * Q ∧
      (P = frame S T g → ∀ v : ↥S, v.val ∉ T → ∀ b, Q v b = 0) := by
  by_cases he : P = frame S T g
  · refine ⟨(tests S T K)ᵀ * (actionMat T T g)⁻¹,?_,?_⟩
    · rw [←Matrix.mul_assoc,actionMat_tests g h,he,frame]
    · intro _ v hv b
      have hz (i : ↥T) : (tests S T K)ᵀ v i = 0 := by
        have hne : i.val ≠ v.val := fun e => hv (e ▸ i.property)
        simp only [tests,Matrix.transpose_apply,Matrix.of_apply,ite_eq_right hne]
      simp only [Matrix.mul_apply,hz,zero_mul,Finset.sum_const_zero]
  · refine ⟨(actionMat S S g)⁻¹ * P,?_,fun e => (he e).elim⟩
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv,Matrix.one_mul]
    rw [det_actionMat]
    exact isUnit_one

end Singmaster.Graph
end

end Src035

section Src036

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open MvPolynomial Finsupp OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical Matrix Kronecker
variable {σ I K : Type*} [CommRing K] {p s : ℕ}
variable [Fintype I] [DecidableEq I] [Fintype σ] [NeZero s] [Fact p.Prime]
variable {D d e r β : ℝ}

def channel (p : ℕ) (i : I) (x : I × Slot σ s) : ℝ :=
  if x.1 = i then largeWt p x.2 else 0

omit [Fintype σ] [NeZero s] [Fact p.Prime] in
theorem weight_channel (i : I) (m : (I × Slot σ s) →₀ ℕ) :
    weight (channel p i) m = weight (largeWt p) (m.curry i) := by
  rw [weight_eq_sum_curry,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channel]
  · intro j _ hj
    simp [channel,hj,weight_apply]

abbrev Ambient (σ : Type*) [Fintype σ] (s p : ℕ) [NeZero s] [Fact p.Prime] (D : ℝ) :=
  ↥(largeMonomials σ s p D)
abbrev Aperture (σ : Type*) [Fintype σ] (s p : ℕ) [Fact p.Prime] (d : ℝ) :=
  ↥(smallMonomials σ s p d)

def embed (h : s*d ≤ D) (b : (Aperture σ s p d)) : (Ambient σ s p D) := ⟨b.val,tests_subset h b.property⟩

theorem test_degree (h : s*d ≤ D) (b : I → (Aperture σ s p d)) (i : I) :
    Deg (channel p i) (s*d) (testMonomial (k:=K) Subtype.val (embed h) b) := by
  apply Deg.monomial
  rw [weight_channel,joint,curry_joinAddEquiv]
  exact (weight_large_le (b i).val).trans
    (mul_le_mul_of_nonneg_left (mem_smallMonomials.mp (b i).property) (Nat.cast_nonneg _))

theorem support_test (h : s*d ≤ D) (he : s*d + e ≤ D) (b : I → (Aperture σ s p d))
    {f : MvPolynomial (I × Slot σ s) K} (hf : ∀ i, Deg (channel p i) e f) :
    ∀ m ∈ (testMonomial Subtype.val (embed h) b * f).support,
      m ∈ Set.range (joint (Subtype.val : (Ambient σ s p D) → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i,mem_largeMonomials.mpr ?_⟩,joinAddEquiv_curry _⟩
  rw [←weight_channel i m]
  exact ((test_degree h b i).mul (hf i) m hm).trans he

theorem joint_bound (hd : 0 ≤ d) (hD : 0 ≤ D)
    (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I) (v : I → (Ambient σ s p D))
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ d) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (d+β*D)*Fintype.card I := by
  rw [joint,weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (d + if j ∈ J then D else 0) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · exact (weight_small_le_large (v j).val).trans
          ((mem_largeMonomials.mp (v j).property).trans (le_add_of_nonneg_left hd))
      · rw [add_zero]; exact hv j ‹_›
    _ = Fintype.card I * d + J.card * D := by simp [Finset.sum_add_distrib]
    _ ≤ Fintype.card I * d + β * Fintype.card I * D := by gcongr
    _ = _ := by ring

def Residual (g : I → G σ s (W p s K)) (e r : ℝ)
    (f : MvPolynomial (I × Slot σ s) K) : Prop :=
  (∀ i, Deg (channel p i) e f) ∧
  High (fun x => smallWt p x.2) r (inBlocks (fun i => point (g i)) f)

variable [CharP K p] {Row Col : Type*} [Fintype Row]

set_option maxHeartbeats 400000 in
theorem read_jets (hd : 0 ≤ d) (h : s*d ≤ D) (he : s*d + e ≤ D)
    (hr : (d+β*D)*Fintype.card I ≤ r)
    (g : I → G σ s (W p s K)) (F : Matrix Col Row (MvPolynomial (I × Slot σ s) K))
    (U : Matrix Row Col K) (target : Matrix Col Col K)
    (P : I → Matrix (Ambient σ s p D) (Aperture σ s p d) K)
    (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I)
    (hP : ∀ i ∉ J, P i = frame (largeMonomials σ s p D) (smallMonomials σ s p d) (g i))
    (hf : ∀ a b, Residual g e r ((F * U.map (C (σ:=I × Slot σ s))) a b - C (target a b))) :
    inflate (Subtype.val : (Ambient σ s p D) → Slot σ s →₀ ℕ) (embed (σ:=σ) (p:=p) h) F * (piKronecker P ⊗ₖ U) =
      piKronecker (fun i => tests (largeMonomials σ s p D) (smallMonomials σ s p d) K * P i) ⊗ₖ target := by
  choose Q hQ hz using fun i => lift_frame (g i) (tests_subset h) (P i)
  refine inflate_correct (addr := (Subtype.val : (Ambient σ s p D) → Slot σ s →₀ ℕ)) Subtype.val_injective (embed (σ:=σ) (p:=p) h) (tests (largeMonomials σ s p D) (smallMonomials σ s p d) K) (tests_apply (tests_subset h))
    (fun i => point (g i)) F U target P Q hQ ?_
  intro b a a'
  refine ⟨support_test h he b (hf a a').1,?_⟩
  intro v c hn
  rw [piKronecker_apply] at hn
  rw [map_mul]
  apply ((hf a a').2.mul_left (fun x => zero_le_one.trans (smallWt_one_le _))).coeff_eq_zero
  refine (joint_bound hd ((mul_nonneg (Nat.cast_nonneg _) hd).trans h) J hJ v ?_).trans hr
  intro j hj
  exact mem_smallMonomials.mp (by
    by_contra hv
    exact hn (Finset.prod_eq_zero (Finset.mem_univ j) (hz j (hP j hj) (v j) hv (c j))))

end Singmaster.Graph
end

end Src036

section Src037

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder MvPolynomial
variable {σ I K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [Fintype σ] [DecidableEq I]

def combine (θ : I → (W p s (MvPolynomial (Slot σ s) K))) (i : I) : W p s (MvPolynomial (I × Slot σ s) K) := W.map (rename (Prod.mk i)) (θ i)

omit [NeZero s] [Fintype σ] in
theorem combine_deg (θ : I → (W p s (MvPolynomial (Slot σ s) K))) (hθ : ∀ i, WDeg (largeWt p) s (θ i))
    (f : WP I s K) (i : I) {d : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) d f) :
    Deg (channel p i) (s * d) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg s)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channel])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channel, h])

omit [Fintype σ] [DecidableEq I] [NeZero s] in
theorem combine_subst (θ : I → (W p s (MvPolynomial (Slot σ s) K)))
    (c : I → Slot σ s → MvPolynomial (Slot σ s) K) (i : I) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]

omit [Fintype σ] [DecidableEq I] [NeZero s] in
theorem combine_shift (z : I → W p s K) (y : I → (W p s (MvPolynomial (Slot σ s) K))) (i : I) :
    combine (fun j => W.map C (z j) + y j) i =
      W.map (algebraMap K (MvPolynomial (I × Slot σ s) K)) (z i) + combine y i := by
  unfold combine
  rw [map_add]
  congr 1
  apply W.ext; intro r
  simp only [W.slot_map,rename_C,algebraMap_eq]

variable [CharP K p]
def shifted (c : W p s K) (g : I → G σ s (W p s K)) (z : I → W p s K) :
    I → G σ s (W p s K) := fun i => tau (c*z i) * g i

def transfer (u : W p s K) (g : I → G σ s (W p s K)) :
    WP I s K →ₐ[K] (MvPolynomial (I × Slot σ s) K) :=
  waeval (combine (fun i => centerMask u (g i)))

omit [DecidableEq I] in
theorem transfer_shift (u c : W p s K) (hu : u*c = 1) (g : I → G σ s (W p s K))
    (z : I → W p s K) (f : WP I s K) :
    inBlocks (fun i => point (shifted c g z i)) (transfer u g f) =
      waeval (combine (fun _ : I => centerInc σ u)) (shift z f) := by
  rw [transfer,algHom_waeval,waeval_shift]
  apply waeval_congr
  intro i
  rw [combine_subst]
  simp only [shifted,aeval_centerMask u c hu]
  exact combine_shift _ _ _

theorem transfer_residual (u c : W p s K) (hu : u*c = 1) (g : I → G σ s (W p s K))
    (z : I → W p s K) (f : WP I s K) {r d : ℝ}
    (hd : ∀ i : I, Deg (fun x => if x.1 = i then wt p x else 0) d f)
    (hf : Jet z r f 0) :
    Residual (shifted c g z) (s*d) r (transfer u g f) := by
  refine ⟨fun i => combine_deg _ (fun j => deg_centerMask u (g j)) f i (hd i),?_⟩
  rw [transfer_shift u c hu]
  rw [Jet,sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i,j⟩
  simp only [combine,W.slot_map]
  have h := low_centerInc (σ:=σ) u j
  rw [one_mul] at h
  exact h.rename (fun _ => le_rfl)

end Singmaster.Graph
end

end Src037

section Src038

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical Matrix Kronecker
variable {σ I K Row Col : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [Fintype σ] [DecidableEq I] [Fintype I] [Fintype Row] [CharP K p]
variable {D d e r β : ℝ}

def OneChannel (e : ℝ) (M : Matrix Col Row (WP I s K)) : Prop :=
  ∀ a b i, Deg (fun x => if x.1 = i then wt p x else 0) e (M a b)

def Evaluates (M : Matrix Col Row (WP I s K)) (z : I → W p s K) (r : ℝ)
    (U : Matrix Row Col K) (Y : Matrix Col Col K) : Prop :=
  ∀ a b, Jet z r (∑ j, M a j * C (U j b)) (C (Y a b))

omit [Fintype I] in
theorem transfer_evaluates (u c : W p s K) (hu : u*c = 1)
    (g : I → G σ s (W p s K)) (z : I → W p s K)
    {M : Matrix Col Row (WP I s K)} (he : 0 ≤ e) (hM : OneChannel (p:=p) e M)
    {U : Matrix Row Col K} {Y : Matrix Col Col K} (hz : Evaluates M z r U Y)
    (a b : Col) :
    Residual (shifted c g z) (s*e) r
      ((M.map (transfer u g) * U.map (C (σ:=I × Slot σ s))) a b - C (Y a b)) := by
  let f := (∑ j, M a j * C (U j b)) - C (Y a b)
  have hh : Jet z r f 0 := by rw [Jet,sub_zero]; exact hz a b
  have hd (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) e f := by
    apply Deg.sub _ (Deg.C he)
    apply Deg.sum
    intro j _
    rw [mul_comm]
    exact (hM a j i).C_mul _
  have ht := transfer_residual u c hu g z f hd hh
  simpa only [f,map_sub,map_sum,map_mul,algHom_C,algebraMap_eq,Matrix.mul_apply,
    Matrix.map_apply] using ht

abbrev Dec (σ I K Row Col : Type*) [Fintype σ] [Fintype I] (p s : ℕ)
    [Fact p.Prime] [NeZero s] (D d : ℝ) :=
  Matrix ((I → Aperture σ s p d) × Col) ((I → Ambient σ s p D) × Row) K

def decoder (h : s*d ≤ D) (u : W p s K) (g : I → G σ s (W p s K))
    (M : Matrix Col Row (WP I s K)) : Dec σ I K Row Col p s D d :=
  inflate (Subtype.val : (Ambient σ s p D) → Slot σ s →₀ ℕ) (embed (σ:=σ) (p:=p) h)
    (M.map (transfer u g))

theorem decoder_spec (u c : W p s K) (hu : u*c = 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : s*d ≤ D) (hDE : s*d + s*e ≤ D) (hr : (d+β*D)*Fintype.card I ≤ r)
    (g : I → G σ s (W p s K)) (z : I → W p s K)
    {M : Matrix Col Row (WP I s K)} (hM : OneChannel (p:=p) e M)
    {U : Matrix Row Col K} {Y : Matrix Col Col K} (hz : Evaluates M z r U Y)
    (P : I → Matrix (Ambient σ s p D) (Aperture σ s p d) K) (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I)
    (hP : ∀ i ∉ J, P i = frame (largeMonomials σ s p D) (smallMonomials σ s p d) (shifted c g z i)) :
    decoder h u g M * (piKronecker P ⊗ₖ U) =
      piKronecker (fun i => tests (largeMonomials σ s p D) (smallMonomials σ s p d) K * P i) ⊗ₖ Y :=
  read_jets hd h hDE hr (shifted c g z) _ _ _ _ J hJ hP
    (transfer_evaluates u c hu g z he hM hz)

end Singmaster.Graph
end

end Src038

section Src039

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical Matrix Kronecker
variable {σ I K V B Row Col : Type*} [CommRing K] [Fintype I] [DecidableEq I]

def wired (v : I → V → K) (x : Row → K) : (I → V) × Row → K :=
  fun i => (∏ j, v j (i.1 j)) * x i.2

omit [DecidableEq I] in
theorem wired_col (P : I → Matrix V B K) (y : I → B) (U : Matrix Row Col K) (c : Col) :
    (piKronecker P ⊗ₖ U).col (y,c) = wired (fun i => (P i).col (y i)) (U.col c) := by
  ext ⟨i,j⟩
  simp only [Matrix.col_apply, Matrix.kronecker_apply,piKronecker_apply,wired]

theorem wired_mul [Fintype B] [Fintype Col] (P : I → Matrix V B K)
    (y : I → B → K) (U : Matrix Row Col K) (z : Col → K) :
    (piKronecker P ⊗ₖ U) *ᵥ wired y z =
      wired (fun i => P i *ᵥ y i) (U *ᵥ z) := by
  let T := fun i => Matrix.replicateCol Unit (y i)
  let X := Matrix.replicateCol Unit z
  have h : wired y z = (piKronecker T ⊗ₖ X).col (fun _ => (),()) :=
    (wired_col T _ X _).symm
  rw [h]
  change ((piKronecker P ⊗ₖ U) * (piKronecker T ⊗ₖ X)).col (fun _ => (),()) = _
  rw [←Matrix.mul_kronecker_mul,←piKronecker_mul,wired_col]
  rfl

variable {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ] [CharP K p]
variable {D d e r β : ℝ}

omit [CharP K p] [DecidableEq I] [Fintype I] in
theorem channels_factor (hd : 0 ≤ d) (g : I → G σ s (W p s K))
    (J : Finset I) (v : I → (Ambient σ s p D) → K)
    (hv : ∀ i ∉ J, v i ∈ (frame (largeMonomials σ s p D) (smallMonomials σ s p d) (g i)).mulVecLin.range) :
    ∃ P : I → Matrix (Ambient σ s p D) (Aperture σ s p d) K, ∃ y : I → (Aperture σ s p d) → K, (∀ i ∉ J, P i = frame (largeMonomials σ s p D) (smallMonomials σ s p d) (g i)) ∧
      (∀ i, P i *ᵥ y i = v i) := by
  classical
  have he (i : I) : ∃ P : Matrix (Ambient σ s p D) (Aperture σ s p d) K, ∃ y : (Aperture σ s p d) → K,
      (i ∉ J → P = frame (largeMonomials σ s p D) (smallMonomials σ s p d) (g i)) ∧ P *ᵥ y = v i := by
    by_cases hi : i ∈ J
    · let j : (Aperture σ s p d) := ⟨0,mem_smallMonomials.mpr (by simpa using hd)⟩
      refine ⟨Matrix.replicateCol _ (v i),Pi.single j 1, fun h => (h hi).elim,?_⟩
      rw [Matrix.mulVec_single_one]
      rfl
    · obtain ⟨y,hy⟩ := hv i hi
      exact ⟨_, y,fun _ => rfl,hy⟩
  choose P y hy using he
  exact ⟨P,y,fun i => (hy i).1,fun i => (hy i).2⟩

variable [Fintype Row] [Fintype Col]
theorem decoder_vector (u c : W p s K) (hu : u*c = 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : s*d ≤ D) (hDE : s*d + s*e ≤ D) (hr : (d+β*D)*Fintype.card I ≤ r)
    (g : I → G σ s (W p s K)) (z : I → W p s K)
    {M : Matrix Col Row (WP I s K)} (hM : OneChannel (p:=p) e M)
    {x : Row → K} {t : Col → K}
    (hz : ∀ a, Jet z r (∑ j, M a j * C (x j)) (C (t a)))
    (J : Finset I) (hJ : (J.card : ℝ) ≤ β * Fintype.card I)
    (v : I → (Ambient σ s p D) → K) (hv : ∀ i ∉ J, v i ∈ (frame (largeMonomials σ s p D) (smallMonomials σ s p d) (shifted c g z i)).mulVecLin.range) :
    decoder h u g M *ᵥ wired v x = wired (fun i => tests (largeMonomials σ s p D) (smallMonomials σ s p d) K *ᵥ v i) t := by
  obtain ⟨P,y,hP,hy⟩ := channels_factor hd (shifted c g z) J v hv
  let U := Matrix.replicateCol Col x
  let Y := Matrix.replicateCol Col t
  have ht : Evaluates M z r U Y := fun a _ => hz a
  have hm := decoder_spec u c hu hd he h hDE hr g z hM ht P J hJ hP
  funext b
  let a : Col → K := Pi.single b.2 (1:K)
  have hU : U *ᵥ a = x := by rw [show a = Pi.single b.2 1 from rfl, Matrix.mulVec_single_one]; rfl
  have hY : Y *ᵥ a = t := by rw [show a = Pi.single b.2 1 from rfl, Matrix.mulVec_single_one]; rfl
  have hsum := congrArg (fun Z => Z *ᵥ wired y a) hm
  rw [← Matrix.mulVec_mulVec, wired_mul,wired_mul,hU,hY] at hsum
  simp only [← Matrix.mulVec_mulVec,hy] at hsum
  exact congrFun hsum b

end Singmaster.Graph
end

end Src039

section Src040

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f : WP σ s R} {d : ℝ}

theorem Deg.coadd_energy (hf : Deg (energy p) d f) :
    Deg (Sum.elim (energy p) (energy p)) d (coadd p f) := by
  apply hf.waeval_energy
  intro i
  apply WEnergy.add <;>
    intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Deg.X le_rfl

theorem Deg.invDeriv_energy (hf : Deg (energy p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (energy p) (d - Finsupp.weight (energy p) m) (invDeriv p m f) :=
  hf.coadd_energy.coeffL m

end OAI.NumberTheory.ABC.Witt

namespace Singmaster
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {f : WP σ s K} {d : ℝ}

private theorem deg_iterate_D_energy (i : σ) (k : Fin s) (hf : Deg (energy p) d f) (n : ℕ) :
    Deg (energy p) (d - n * energy p (i,k)) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single] using ih.invDeriv_energy (Finsupp.single (i,k) 1)

theorem iterate_D_eq_zero_of_energy (i : σ) (k : Fin s) (hk : 1 ≤ k.val) (a : ℕ)
    (hf : Deg (energy p) ((a:ℝ) * (p:ℝ)^k.val) f) :
    (D p i k)^[a+1] f = 0 := by
  have hp : 0 < (p : ℝ) ^ k.val :=
    pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
  have hk' : (1:ℝ) ≤ (k.val:ℝ) := by exact_mod_cast hk
  have he : (p:ℝ)^k.val ≤ energy p (i,k) := by
    change (p:ℝ)^k.val ≤ (k.val:ℝ)*(p:ℝ)^k.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hp.le
  have hdeg := deg_iterate_D_energy i k hf (a+1)
  refine High.eq_zero ((Low.any (energy_nonneg p)).high ?_) hdeg
  rw [sub_neg, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ (a:ℝ)+1 by positivity)
  linarith

end Singmaster

end Src040

section Src041

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (D D_apply)
variable {σ R : Type*} [DecidableEq σ] [CommRing R] {p s : ℕ}
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s R}

def wAxis (p : ℕ) (i : σ) : σ × Fin s → ℝ :=
  scaledWt p (fun j => if j = i then 1 else 0)

structure WBox (p : ℕ) (m : σ → ℕ) (d : ℝ) (f : WP σ s R) : Prop where
  en : Deg (energy p) d f
  axis : ∀ i, Deg (wAxis p i) (d * m i) f

theorem wAxis_nonneg (i : σ) (j : σ × Fin s) : 0 ≤ wAxis p i j :=
  scaledWt_nonneg p (fun _ => by split <;> norm_num) j

namespace WBox

theorem mono (hf : WBox p m d f) (he : d ≤ e) : WBox p m e f :=
  ⟨hf.en.mono he, fun i => (hf.axis i).mono (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem zero : WBox p m d (0 : WP σ s R) := ⟨Deg.zero, fun _ => Deg.zero⟩

theorem const (c : R) (hd : 0 ≤ d) : WBox p m d (C c : WP σ s R) :=
  ⟨Deg.C hd, fun _ => Deg.C (by positivity)⟩

theorem one (hd : 0 ≤ d) : WBox p m d (1 : WP σ s R) :=
  ⟨Deg.one hd, fun _ => Deg.one (by positivity)⟩

theorem add (hf : WBox p m d f) (hg : WBox p m d g) : WBox p m d (f + g) :=
  ⟨hf.en.add hg.en, fun i => (hf.axis i).add (hg.axis i)⟩

theorem neg (hf : WBox p m d f) : WBox p m d (-f) :=
  ⟨hf.en.neg, fun i => (hf.axis i).neg⟩

theorem mul (hf : WBox p m d f) (hg : WBox p m e g) : WBox p m (d + e) (f * g) :=
  ⟨hf.en.mul hg.en, fun i => by rw [add_mul]; exact (hf.axis i).mul (hg.axis i)⟩

theorem C_mul (hf : WBox p m d f) (c : R) : WBox p m d (C c * f) :=
  ⟨hf.en.C_mul c, fun i => (hf.axis i).C_mul c⟩

theorem pow (hf : WBox p m d f) (n : ℕ) : WBox p m (n*d) (f^n) :=
  ⟨hf.en.pow n, fun i => by rw [mul_assoc]; exact (hf.axis i).pow n⟩

theorem sum {ι : Type*} {u : Finset ι} {F : ι → WP σ s R}
    (hF : ∀ i ∈ u, WBox p m d (F i)) : WBox p m d (∑ i ∈ u, F i) :=
  ⟨Deg.sum (fun j hj => (hF j hj).en), fun i => Deg.sum (fun j hj => (hF j hj).axis i)⟩

theorem det {n : ℕ} {M : Matrix (Fin n) (Fin n) (WP σ s R)}
    (hM : ∀ i j, WBox p m d (M i j)) : WBox p m (n*d) M.det := by
  constructor
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Deg.det (M := M) (c := fun _ => d) (fun i j => (hM i j).en)
  · intro i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using Deg.det (M := M) (c := fun _ => d * m i) (fun x y => (hM x y).axis i)

variable [Fact p.Prime]

theorem inv (hf : WBox p m d f) (a : σ × Fin s →₀ ℕ) : WBox p m d (invDeriv p a f) := by
  constructor
  · exact (hf.en.invDeriv_energy a).mono (sub_le_self _ (weight_nonneg (energy_nonneg p) a))
  · intro i
    exact ((hf.axis i).invDeriv_scaled a).mono (sub_le_self _ (weight_nonneg (wAxis_nonneg i) a))

theorem iter (hf : WBox p m d f) (i : σ) (k : Fin s) (n : ℕ) :
    WBox p m d ((D p i k)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply', D_apply]; exact ih.inv _

theorem root [CharP R p] [IsDomain R] (hf : WBox p m (p*d) (f^p)) : WBox p m d f :=
  ⟨hf.en.of_frobenius, fun i => by
    have hi := hf.axis i
    rw [mul_assoc] at hi
    exact hi.of_frobenius⟩

end WBox
end Singmaster
end

end Src041

section Src042

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s K} {b : ℕ} {i : σ}
variable {S : Set (σ → W p s K)}

def JetFactor (S : Set (σ → W p s K)) (m : σ → ℕ) (i : σ) (b : ℕ)
    (r d : ℝ) (f : WP σ s K) : Prop :=
  ∃ L, WBox p m d L ∧ ∀ z ∈ S, Jet z r f (X (i,(0:Fin s))^b * L)

namespace JetFactor

theorem mono (hf : JetFactor S m i b r d f) (he : d ≤ e) (ht : t ≤ r) :
    JetFactor S m i b t e f := by
  obtain ⟨L,hL,hj⟩ := hf
  exact ⟨L,hL.mono he,fun z hz => (hj z hz).mono ht⟩

theorem congr (hf : JetFactor S m i b r d f) (hg : ∀ z ∈ S, Jet z r g f) :
    JetFactor S m i b r d g := by
  obtain ⟨L,hL,hj⟩ := hf
  exact ⟨L,hL,fun z hz => (hg z hz).trans (hj z hz)⟩

theorem zero : JetFactor S m i b r d 0 :=
  ⟨0,WBox.zero,fun _ _ => Jet.of_eq (mul_zero _).symm⟩

theorem add (hf : JetFactor S m i b r d f) (hg : JetFactor S m i b r d g) :
    JetFactor S m i b r d (f+g) := by
  obtain ⟨L,hL,hj⟩ := hf
  obtain ⟨M,hM,hk⟩ := hg
  exact ⟨L+M,hL.add hM,fun z hz => by rw [mul_add]; exact (hj z hz).add (hk z hz)⟩

theorem sum {ι : Type*} {u : Finset ι} {F : ι → WP σ s K}
    (hF : ∀ j ∈ u, JetFactor S m i b r d (F j)) :
    JetFactor S m i b r d (∑ j ∈ u, F j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact add (hF _ (Finset.mem_insert_self _ _)) (ih (fun a ha => hF _ (Finset.mem_insert_of_mem ha)))

theorem mul_left (hf : JetFactor S m i b r d f) (hg : WBox p m e g) :
    JetFactor S m i b r (e+d) (g*f) := by
  obtain ⟨L,hL,hj⟩ := hf
  exact ⟨g*L,hg.mul hL,fun z hz => by rw [mul_left_comm]; exact (hj z hz).mul_left _⟩

theorem mul_right (hf : JetFactor S m i b r d f) (hg : WBox p m e g) :
    JetFactor S m i b r (d+e) (f*g) := by
  rw [mul_comm,add_comm]
  exact hf.mul_left hg

theorem of_low (hf : WBox p m d f)
    (hl : Low (Pi.single (i,(0:Fin s)) 1) (b:ℝ) f) :
    JetFactor S m i b r d f := by
  let v : Unit → σ × Fin s := fun _ => (i,0)
  let B : Unit → ℕ := fun _ => b
  have he : (∏ j, X (v j) ^ B j) * divAxes f v B = f := by
    apply prod_mul_divAxes (fun _ _ _ => Subsingleton.elim _ _)
    intro a ha j
    have h := hl a ha
    dsimp only at h
    rw [Finsupp.weight_single_index, nsmul_eq_mul, mul_one] at h
    exact Nat.cast_le.mp h
  refine ⟨divAxes f v B, ⟨?_,?_⟩, fun z _ => Jet.of_eq ?_⟩
  · exact (hf.en.divAxes v B).mono (sub_le_self _
      (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _)))
  · intro k
    exact ((hf.axis k).divAxes v B).mono (sub_le_self _
      (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (wAxis_nonneg _ _)))
  · simpa only [Fintype.prod_unique] using he.symm

end JetFactor
end Singmaster
end

end Src042

section Src043

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]

def wAdj (A : W p s (MvPolynomial σ K)) : W p s (MvPolynomial σ K) :=
  ∑ j ∈ Finset.range s, (W.teich (W.base A) - A)^j * (W.teich (W.base A))^(s-1-j)

theorem mul_wAdj [CharP K p] (A : W p s (MvPolynomial σ K)) :
    A * wAdj A = W.teich ((W.base A)^s) := by
  let T : W p s (MvPolynomial σ K) := W.teich (W.base A)
  have hz : (T-A)^s = 0 := W.pow_s_eq_zero (by simp [T])
  have h := (Commute.all (T-A) T).mul_neg_geom_sum₂ s
  rw [sub_sub_cancel, hz, sub_zero] at h
  exact h.trans (map_pow W.teich _ _).symm

theorem wAdj_wDeg {w : σ → ℝ} {d : ℝ} {A : W p s (MvPolynomial σ K)}
    (hd : 0 ≤ d) (hA : WDeg w d A) : WDeg w (s*d) (wAdj A) := by
  have hT : WDeg w d (W.teich (p := p) (s := s) (W.base A)) := WDeg.teich (by
    rw [W.base_apply]
    exact hA.slot_zero)
  unfold wAdj
  apply WDeg.sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hh := ((hT.sub hA).pow j).mul (hT.pow (s-1-j))
  refine hh.mono ?_
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd

theorem wAdj_wEnergy [CharP K p] {t : ℕ} {A : W p s (WP σ t K)}
    (hA : WEnergy (energy p) A) : WEnergy (energy p) (wAdj A) := by
  have hT : WEnergy (energy p) (W.teich (p := p) (s := s) (W.base A)) := by
    apply WEnergy.of_deg_zero
    apply WDeg.teich
    rw [W.base_apply]
    simpa using hA 0
  exact WEnergy.sum fun j _ => ((hT.sub hA).pow j).mul (hT.pow (s-1-j))

omit [NeZero s] in

theorem waeval_teich_mul_of_homog {f : WP τ s K} {n : ℕ} (hf : Homog (wt p) (n:ℝ) f)
    (g : τ → W p s (MvPolynomial σ K)) (T : MvPolynomial σ K) :
    waeval (fun i => W.teich T * g i) f = T^n * waeval g f := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hn : (Finsupp.weight (fun i : τ × Fin s => p^i.2.val) m : ℕ) = n := by
    have he := hf m hm
    have he' : ((Finsupp.weight (fun i : τ × Fin s => p^i.2.val) m : ℕ) : ℝ) = n := by
      rw [← weight_natCast]
      simp_rw [Nat.cast_pow]
      exact he
    exact_mod_cast he'
  rw [waeval_monomial, waeval_monomial]
  simp only [W.slot_teich_mul, mul_pow, ← pow_mul]
  rw [Finsupp.prod_mul]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, show (∑ i ∈ m.support, p ^ i.2.val * m i) = n from ?_]
  · ring
  · rw [← hn, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

end Singmaster
end

end Src043
