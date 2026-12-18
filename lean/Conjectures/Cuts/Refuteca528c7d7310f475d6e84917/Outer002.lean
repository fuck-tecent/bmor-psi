import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer001
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Ideal.Operations

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src010

noncomputable section
namespace Singmaster.Graph
open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem coeff_trunc_of_lt {s : ℕ} (D : MvPolynomial σ R) {a : σ →₀ ℕ}
    (ha : a.degree < s) : (trunc s D).coeff a = D.coeff a := by
  simp [coeff_trunc, ha]

theorem coeff_trunc_of_le {s : ℕ} (D : MvPolynomial σ R) {a : σ →₀ ℕ}
    (ha : s ≤ a.degree) : (trunc s D).coeff a = 0 := by
  simp [coeff_trunc, Nat.not_lt.mpr ha]

private theorem prod_powers_mem (I : Ideal R) (h : σ → R) (hh : ∀ i, h i ∈ I)
    (b : σ →₀ ℕ) (t : Finset σ) :
    (∏ i ∈ t, h i ^ b i) ∈ I ^ (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hh i) _) ih

theorem coeff_translate_mem_pow (I : Ideal R) (h : σ → R) (hh : ∀ i, h i ∈ I)
    (s : ℕ) (F : MvPolynomial σ R)
    (hF : ∀ b, F.coeff b ∈ I ^ (s-b.degree)) (a : σ →₀ ℕ) :
    (translate h F).coeff a ∈ I ^ (s-a.degree) := by
  classical
  rw [coeff_translate, eval_eq]
  apply Submodule.sum_mem
  intro b _
  change coeff b (hasse a F) * _ ∈ _
  rw [coeff_hasse]
  have hC : ((b+a).choose a : R) * F.coeff (b+a) ∈ I ^ (s-(b+a).degree) :=
    Ideal.mul_mem_left _ _ (hF (b+a))
  have hP := prod_powers_mem I h hh b b.support
  rw [← Finsupp.degree_apply] at hP
  have hmul := Ideal.mul_mem_mul hC hP
  rw [← pow_add] at hmul
  apply Ideal.pow_le_pow_right (I:=I) _ hmul
  rw [map_add]
  omega

theorem graph_step_poly {s : ℕ} [NeZero s] (D : MvPolynomial σ R) (u h : σ → R) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly =
      trunc s (translate h (translate u D - trunc s (translate u D))) := by
  have hh : u+h + -u = h := by abel
  have ht : (translate (u+h) D).coeff = (translate h (translate u D)).coeff := by
    rw [translate_translate, add_comm h u]
  simp only [mul_poly, inv_poly, graph_poly, graph_u, map_neg, translate_translate, hh]
  ext a
  simp only [coeff_add_apply, coeff_neg, coeff_trunc, map_sub, coeff_sub, congrFun ht]
  split
  · abel
  · rename_i ha
    have hz : (translate h (trunc s (translate u D))).coeff a = 0 := by
      by_contra hne
      exact ha ((le_totalDegree (mem_support_iff.mpr hne)).trans_lt
        ((totalDegree_translate_le _ _).trans_lt (totalDegree_trunc_lt _)))
    simp only [hz, neg_zero, add_zero]

theorem coeff_graph_step_of_lt {s : ℕ} [NeZero s] (D : MvPolynomial σ R)
    (u h : σ → R) {a : σ →₀ ℕ} (ha : a.degree < s) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly.coeff a =
      (translate h (translate u D - trunc s (translate u D))).coeff a := by
  rw [graph_step_poly, coeff_trunc_of_lt _ ha]

theorem coeff_graph_step_mem_pow {s : ℕ} [NeZero s] (I : Ideal R) (h : σ → R)
    (hh : ∀ i, h i ∈ I) (D : MvPolynomial σ R) (u : σ → R) (a : σ →₀ ℕ) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly.coeff a ∈ I ^ (s-a.degree) := by
  have hF (b : σ →₀ ℕ) :
      (translate u D-trunc s (translate u D)).coeff b ∈ I ^ (s-b.degree) := by
    by_cases hb : b.degree < s
    · simp only [coeff_sub, coeff_trunc_of_lt _ hb, sub_self]
      exact Ideal.zero_mem _
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hb), pow_zero, Ideal.one_eq_top]
      trivial
  rw [graph_step_poly]
  by_cases ha : a.degree < s
  · rw [coeff_trunc_of_lt _ ha]
    exact coeff_translate_mem_pow I h hh s _ hF a
  · rw [coeff_trunc_of_le _ (Nat.le_of_not_gt ha)]
    exact Ideal.zero_mem _

theorem coeff_translate_mem_filtration (V : ℕ → Ideal R) (hV₀ : V 0 = ⊤)
    (hVmul : ∀ i j, V i * V j ≤ V (i+j)) (hVanti : Antitone V)
    (h : σ → R) (hh : ∀ i, h i ∈ V 1) (s : ℕ) (F : MvPolynomial σ R)
    (hF : ∀ b, F.coeff b ∈ V (s-b.degree)) (a : σ →₀ ℕ) :
    (translate h F).coeff a ∈ V (s-a.degree) := by
  classical
  have hp (n : ℕ) : (V 1)^n ≤ V n := by
    induction n with
    | zero => simp [hV₀]
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul' ih le_rfl).trans (hVmul n 1)
  rw [coeff_translate, eval_eq]
  apply Submodule.sum_mem
  intro b _
  change coeff b (hasse a F) * _ ∈ _
  rw [coeff_hasse]
  have hC : ((b+a).choose a : R) * F.coeff (b+a) ∈ V (s-(b+a).degree) :=
    Ideal.mul_mem_left _ _ (hF (b+a))
  have hP := prod_powers_mem (V 1) h hh b b.support
  rw [← Finsupp.degree_apply] at hP
  have hmul := hVmul _ _ (Ideal.mul_mem_mul hC (hp _ hP))
  apply hVanti _ hmul
  rw [map_add]
  omega

theorem coeff_graph_step_mem_filtration {s : ℕ} [NeZero s]
    (V : ℕ → Ideal R) (hV₀ : V 0 = ⊤) (hVmul : ∀ i j, V i * V j ≤ V (i+j))
    (hVanti : Antitone V) (h : σ → R) (hh : ∀ i, h i ∈ V 1)
    (D : MvPolynomial σ R) (u : σ → R) (a : σ →₀ ℕ) :
    ((graph s D u)⁻¹ * graph s D (u+h)).poly.coeff a ∈ V (s-a.degree) := by
  have hF (b : σ →₀ ℕ) :
      (translate u D-trunc s (translate u D)).coeff b ∈ V (s-b.degree) := by
    by_cases hb : b.degree < s
    · simp only [coeff_sub, coeff_trunc_of_lt _ hb, sub_self]
      exact Ideal.zero_mem _
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hb), hV₀]
      trivial
  rw [graph_step_poly]
  by_cases ha : a.degree < s
  · rw [coeff_trunc_of_lt _ ha]
    exact coeff_translate_mem_filtration V hV₀ hVmul hVanti h hh s _ hF a
  · rw [coeff_trunc_of_le _ (Nat.le_of_not_gt ha)]
    exact Ideal.zero_mem _

end Singmaster.Graph
end

end Src010

section Src011

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R S : Type*} [CommRing R] [CommRing S]
variable {p s : ℕ} [Fact p.Prime]

@[simp] theorem lo_zero (n : ℕ) : lo n (0 : W p s R) = 0 := by
  apply W.ext
  intro j
  simp

@[simp] theorem hi_zero (n : ℕ) : hi n (0 : W p s R) = 0 := by
  apply W.ext
  intro j
  simp

def lowP (s : ℕ) (F : MvPolynomial σ (W p s R)) : MvPolynomial σ (W p s R) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset F.support
    (fun a => lo (s-a.degree) (F.coeff a)) (by
      intro a ha
      apply mem_support_iff.mpr
      intro hz
      exact ha (by simp [hz])))

def highP (s : ℕ) (F : MvPolynomial σ (W p s R)) : MvPolynomial σ (W p s R) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset F.support
    (fun a => hi (s-a.degree) (F.coeff a)) (by
      intro a ha
      apply mem_support_iff.mpr
      intro hz
      exact ha (by simp [hz])))

@[simp] theorem coeff_lowP (F : MvPolynomial σ (W p s R)) (a : σ →₀ ℕ) :
    (lowP s F).coeff a = lo (s-a.degree) (F.coeff a) := rfl

@[simp] theorem coeff_highP (F : MvPolynomial σ (W p s R)) (a : σ →₀ ℕ) :
    (highP s F).coeff a = hi (s-a.degree) (F.coeff a) := rfl

theorem support_lowP_subset (F : MvPolynomial σ (W p s R)) :
    (lowP s F).support ⊆ F.support := by
  intro a ha
  have hm : (lowP s F).coeff a ≠ 0 := mem_support_iff.mp ha
  rw [coeff_lowP] at hm
  exact mem_support_iff.mpr fun hz => hm (by simp [hz])

theorem support_highP_subset (F : MvPolynomial σ (W p s R)) :
    (highP s F).support ⊆ F.support := by
  intro a ha
  have hm : (highP s F).coeff a ≠ 0 := mem_support_iff.mp ha
  rw [coeff_highP] at hm
  exact mem_support_iff.mpr fun hz => hm (by simp [hz])

theorem totalDegree_lowP_le (F : MvPolynomial σ (W p s R)) :
    (lowP s F).totalDegree ≤ F.totalDegree :=
  totalDegree_le_of_support_subset (support_lowP_subset F)

theorem totalDegree_highP_le (F : MvPolynomial σ (W p s R)) :
    (highP s F).totalDegree ≤ F.totalDegree :=
  totalDegree_le_of_support_subset (support_highP_subset F)

theorem lowP_add_highP (F : MvPolynomial σ (W p s R)) : lowP s F + highP s F = F := by
  apply MvPolynomial.ext
  intro a
  simpa only [coeff_add_apply, coeff_lowP, coeff_highP] using lo_add_hi (s-a.degree) (F.coeff a)

theorem lowP_map (f : R →+* S) (F : MvPolynomial σ (W p s R)) :
    lowP s (MvPolynomial.map (W.map f) F) = MvPolynomial.map (W.map f) (lowP s F) := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_lowP, coeff_map, lo_map]

theorem highP_map (f : R →+* S) (F : MvPolynomial σ (W p s R)) :
    highP s (MvPolynomial.map (W.map f) F) = MvPolynomial.map (W.map f) (highP s F) := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_highP, coeff_map, hi_map]

def isShort (s : ℕ) (F : MvPolynomial σ (W p s R)) : Prop :=
  ∀ a, lo (s-a.degree) (F.coeff a) = F.coeff a

def isDeep (s : ℕ) (F : MvPolynomial σ (W p s R)) : Prop :=
  ∀ a, F.coeff a ∈ V p s R (s-a.degree)

theorem lowP_isShort (F : MvPolynomial σ (W p s R)) : isShort s (lowP s F) := by
  intro a
  simp only [coeff_lowP, lo_lo]

theorem highP_isDeep (F : MvPolynomial σ (W p s R)) : isDeep s (highP s F) := by
  intro a
  rw [coeff_highP]
  exact hi_mem_V _ _

theorem lowP_add_of_isDeep (F : MvPolynomial σ (W p s R))
    {G : MvPolynomial σ (W p s R)} (hG : isDeep s G) : lowP s (F+G) = lowP s F := by
  apply MvPolynomial.ext
  intro a
  simpa only [coeff_lowP, coeff_add_apply] using lo_add_of_mem_V (F.coeff a) (hG a)

theorem lowP_eq_of_isShort {F : MvPolynomial σ (W p s R)} (hF : isShort s F) :
    lowP s F = F := by
  apply MvPolynomial.ext
  intro a
  exact hF a

theorem V_zero : V p s R 0 = ⊤ := by
  ext w
  simp [mem_V]

theorem isDeep.translate [CharP R p] {F : MvPolynomial σ (W p s R)}
    (hF : isDeep s F) (h : σ → W p s R) (hh : ∀ i, h i ∈ V p s R 1) :
    isDeep s (translate h F) :=
  coeff_translate_mem_filtration _ V_zero V_mul_le V_antitone h hh s F hF

theorem isDeep.add {F G : MvPolynomial σ (W p s R)}
    (hF : isDeep s F) (hG : isDeep s G) : isDeep s (F+G) := by
  intro a
  rw [coeff_add_apply]
  exact Ideal.add_mem _ (hF a) (hG a)

theorem isDeep.sub {F G : MvPolynomial σ (W p s R)}
    (hF : isDeep s F) (hG : isDeep s G) : isDeep s (F-G) := by
  intro a
  simpa only [coeff_sub] using (Ideal.sub_mem _ (hF a) (hG a))

theorem lowP_eq_of_sub_isDeep {F G : MvPolynomial σ (W p s R)}
    (h : isDeep s (F-G)) : lowP s F = lowP s G := by
  apply MvPolynomial.ext
  intro a
  simpa only [coeff_lowP] using (lo_eq_of_sub_mem_V (by simpa only [coeff_sub] using h a) :
    lo (s-a.degree) (F.coeff a) = lo (s-a.degree) (G.coeff a))

end Singmaster.Graph
end

end Src011

section Src012

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R S : Type*} {p s : ℕ} [Fact p.Prime] [CommRing R] [CommRing S]
variable {g h l : G σ s (W p s R)}

def upper (g : G σ s (W p s R)) (i : σ) := hi 1 (g.u i)

def align (g : G σ s (W p s R)) := translate (-upper g) g.poly

theorem align_degree_lt (g : G σ s (W p s R)) : (align g).totalDegree < s :=
  (totalDegree_translate_le _ _).trans_lt g.degree_lt

def normal (g : G σ s (W p s R)) : G σ s (W p s R) :=
  ⟨fun i => lo 1 (g.u i),lowP s (align g),
    (totalDegree_lowP_le _).trans_lt (align_degree_lt g)⟩

def tail (g : G σ s (W p s R)) : G σ s (W p s R) :=
  ⟨upper g,translate (upper g) (highP s (align g)),
    (totalDegree_translate_le _ _).trans_lt
      ((totalDegree_highP_le _).trans_lt (align_degree_lt g))⟩

def Short (l : G σ s (W p s R)) : Prop :=
  (∀ i, lo 1 (l.u i) = l.u i) ∧ isShort s l.poly

def Deep (h : G σ s (W p s R)) : Prop :=
  (∀ i, h.u i ∈ V p s R 1) ∧ isDeep s h.poly

@[simp] theorem normal_u (g : G σ s (W p s R)) (i : σ) :
    (normal g).u i = lo 1 (g.u i) := rfl

@[simp] theorem normal_poly (g : G σ s (W p s R)) :
    (normal g).poly = lowP s (align g) := rfl

theorem short_normal (g : G σ s (W p s R)) : Short (normal g) :=
  ⟨fun _ => lo_lo _ _,lowP_isShort _⟩

theorem factor (g : G σ s (W p s R)) : normal g * tail g = g := by
  apply G.ext
  · funext i
    exact lo_add_hi _ _
  · change translate (upper g) (lowP s (align g)) +
      translate (upper g) (highP s (align g)) = g.poly
    rw [← map_add,lowP_add_highP,align,translate_translate,add_neg_cancel,translate_zero]
    rfl

variable [NeZero s]
theorem map_normal (f : R →+* S) (g : G σ s (W p s R)) :
    map (W.map f) (normal g) = normal (map (W.map f) g) := by
  apply G.ext
  · funext i
    simp only [map_u,Function.comp_apply,normal_u,lo_map]
  · have hu : W.map f ∘ (-upper g) = -upper (map (W.map f) g) := by
      funext i
      simp only [Function.comp_apply,Pi.neg_apply,upper,map_u,hi_map,map_neg]
    rw [map_poly,normal_poly,normal_poly,align,align,← lowP_map,map_poly,map_translate,hu]

theorem short_one : Short (1 : G σ s (W p s R)) := by
  constructor
  · intro i; simp
  · intro i; simp

theorem deep_one : Deep (1 : G σ s (W p s R)) := by
  constructor
  · intro i; simp
  · intro i; simp

variable [CharP R p]

omit [NeZero s] in
theorem deep_tail (g : G σ s (W p s R)) : Deep (tail g) :=
  ⟨fun _ => hi_mem_V _ _,(highP_isDeep _).translate _ (fun _ => hi_mem_V _ _)⟩

omit [NeZero s] in
theorem Deep.mul (hg : Deep g) (hh : Deep h) : Deep (g*h) :=
  ⟨fun i => Ideal.add_mem _ (hg.1 i) (hh.1 i),
    (hg.2.translate _ hh.1).add hh.2⟩

omit [NeZero s] in
theorem Deep.inv (hh : Deep h) : Deep h⁻¹ := by
  have hu (i : σ) : (-h.u) i ∈ V p s R 1 := (V p s R 1).neg_mem (hh.1 i)
  refine ⟨hu,fun a => ?_⟩
  rw [inv_poly,MvPolynomial.coeff_neg_apply]
  exact (V p s R _).neg_mem (hh.2.translate _ hu a)

omit [NeZero s] in
theorem normal_unique (hl : Short l) (hh : Deep h) : normal (l*h) = l := by
  have hu (i : σ) : lo 1 ((l*h).u i) = l.u i := by
    rw [mul_u,Pi.add_apply,lo_add_of_mem_V _ (hh.1 i),hl.1]
  have he : upper (l*h) = h.u := by
    funext i
    apply add_left_cancel (a:=l.u i)
    calc
      _ = lo 1 ((l*h).u i) + hi 1 ((l*h).u i) := by rw [hu]; rfl
      _ = _ := lo_add_hi _ _
  apply G.ext
  · exact funext hu
  · rw [normal_poly,align,he,mul_poly,map_add,translate_translate,neg_add_cancel,
      translate_zero,AlgHom.id_apply,lowP_add_of_isDeep _ (hh.2.translate (-h.u)
        (fun i => (V p s R 1).neg_mem (hh.1 i))),lowP_eq_of_isShort hl.2]

theorem tail_unique (hl : Short l) (hh : Deep h) : tail (l*h) = h := by
  have H := factor (l*h)
  rw [normal_unique hl hh] at H
  exact mul_left_cancel H

theorem normal_mul_deep (g : G σ s (W p s R)) (hh : Deep h) :
    normal (g*h) = normal g := by
  conv_lhs => rw [← factor g,mul_assoc]
  exact normal_unique (short_normal _) ((deep_tail _).mul hh)

theorem Short.fixed (hl : Short l) : normal l = l := by
  simpa using normal_unique hl deep_one

theorem normal_normal (g : G σ s (W p s R)) : normal (normal g) = normal g :=
  (short_normal _).fixed

theorem normal_mul_normal (g h : G σ s (W p s R)) :
    normal (g * normal h) = normal (g*h) := by
  conv_rhs => rw [← factor h,← mul_assoc,normal_mul_deep _ (deep_tail _)]

theorem normal_eq_iff : normal g = normal h ↔ Deep (g⁻¹*h) := by
  constructor
  · intro he
    rw [← factor g,← factor h,he,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact (deep_tail g).inv.mul (deep_tail h)
  · intro hd
    rw [← normal_mul_deep g hd,mul_inv_cancel_left]

theorem normal_graph_eq (D : MvPolynomial σ (W p s R)) (u v : σ → W p s R)
    (h : ∀ i, W.base (u i) = W.base (v i)) :
    normal (graph s D u) = normal (graph s D v) := by
  have hh (i : σ) : (v-u) i ∈ V p s R 1 := by
    apply mem_V.mpr
    intro j hj
    have hj' : j = 0 := Fin.ext (show j.val = 0 by omega)
    rw [hj',← W.base_apply,Pi.sub_apply,map_sub,h,sub_self]
  have hs : Deep ((graph s D u)⁻¹ * graph s D (u+(v-u))) := by
    refine ⟨?_,coeff_graph_step_mem_filtration (V p s R) V_zero V_mul_le V_antitone
      _ hh D u⟩
    rw [mul_u,inv_u,graph_u,graph_u,neg_add_cancel_left]
    exact hh
  rw [add_sub_cancel] at hs
  exact normal_eq_iff.mpr hs

end Singmaster.Graph
end

end Src012

section Src013

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction

abbrev Root (σ : Type*) (s : ℕ) := σ ⊕ Mon σ (s-1)

def step {σ : Type*} {s : ℕ} : Root σ s → ℕ
  | .inl _ => 1
  | .inr a => s-a.val.degree

abbrev Slot (σ : Type*) (s : ℕ) := Σ r : Root σ s, Fin (step r)

variable {σ R S : Type*} {p s : ℕ} [CommRing R] [CommRing S]

theorem step_le [NeZero s] (r : Root σ s) : step r ≤ s := by
  cases r with
  | inl i => exact Nat.pos_of_ne_zero (NeZero.ne s)
  | inr a => exact Nat.sub_le _ _

def entry (g : G σ s R) : Root σ s → R
  | .inl i => g.u i
  | .inr a => g.poly.coeff a.val

@[simp] theorem entry_inl (g : G σ s R) (i : σ) : entry g (.inl i) = g.u i := rfl
@[simp] theorem entry_inr (g : G σ s R) (a : Mon σ (s-1)) :
    entry g (.inr a) = g.poly.coeff a.val := rfl

variable [NeZero s]

theorem entry_map (f : R →+* S) (g : G σ s R) (r : Root σ s) :
    entry (map f g) r = f (entry g r) := by
  cases r
  · rfl
  · exact coeff_map _ _ _

omit [NeZero s] in
theorem entry_injective : Function.Injective (entry (σ:=σ) (s:=s) (R:=R)) := by
  intro g h he
  apply G.ext
  · funext i
    exact congrFun he (.inl i)
  · apply coeffVec_ext (d:=s-1) (Nat.le_sub_one_of_lt g.degree_lt)
      (Nat.le_sub_one_of_lt h.degree_lt)
    funext a
    exact congrFun he (.inr a)

def ofEntry [Finite σ] (a : Root σ s → R) : G σ s R :=
  ⟨fun i => a (.inl i), fromCoeffs (fun m => a (.inr m)),
    (totalDegree_fromCoeffs _).trans_lt (Nat.sub_one_lt (NeZero.ne s))⟩

@[simp] theorem entry_ofEntry [Finite σ] (a : Root σ s → R) : entry (ofEntry a) = a := by
  funext r
  cases r with
  | inl i => rfl
  | inr m => exact congrFun (coeffVec_fromCoeffs (fun t => a (.inr t))) m

@[simp] theorem ofEntry_entry [Finite σ] (g : G σ s R) : ofEntry (entry g) = g :=
  entry_injective (entry_ofEntry (entry g))

theorem ofEntry_map [Finite σ] (f : R →+* S) (a : Root σ s → R) :
    map f (ofEntry a) = ofEntry (f ∘ a) := by
  apply entry_injective
  funext r
  simp [entry_map, Function.comp_apply]

def slotIndex (i : Slot σ s) : Fin s := Fin.castLE (step_le i.1) i.2

variable [Fact p.Prime]

def get (g : G σ s (W p s R)) (i : Slot σ s) : R :=
  (entry g i.1).slot (slotIndex i)

private def fill (a : Slot σ s → R) (r : Root σ s) : W p s R :=
  W.mk fun j => if h : j.val < step r then a ⟨r,⟨j.val,h⟩⟩ else 0

omit [NeZero s] [Fact p.Prime] in
private theorem slot_fill (a : Slot σ s → R) (r : Root σ s) (j : Fin s) :
    (fill (p:=p) a r).slot j = if h : j.val < step r then a ⟨r,⟨j.val,h⟩⟩ else 0 := rfl

def cell [Finite σ] (p : ℕ) [Fact p.Prime] (a : Slot σ s → R) : G σ s (W p s R) :=
  ofEntry (fill a)

@[simp] theorem entry_cell [Finite σ] (a : Slot σ s → R) (r : Root σ s) :
    entry (cell p a) r = fill a r :=
  congrFun (entry_ofEntry _) r

@[simp] theorem get_cell [Finite σ] (a : Slot σ s → R) : get (cell p a) = a := by
  funext i
  obtain ⟨r,j⟩ := i
  rw [get, entry_cell, slot_fill]
  exact dite_eq_left j.isLt

omit [NeZero s] in
theorem short_iff_entry (g : G σ s (W p s R)) :
    Short g ↔ ∀ r : Root σ s, lo (step r) (entry g r) = entry g r := by
  constructor
  · intro h r
    cases r with
    | inl i => exact h.1 i
    | inr a => exact h.2 a.val
  · intro h
    refine ⟨fun i => h (.inl i), fun a => ?_⟩
    by_cases ha : a.degree ≤ s-1
    · exact h (.inr ⟨a,ha⟩)
    · have hz : g.poly.coeff a = 0 := by
        by_contra hn
        exact ha (Nat.le_sub_one_of_lt ((le_totalDegree (mem_support_iff.mpr hn)).trans_lt g.degree_lt))
      simp [hz]

theorem short_cell [Finite σ] (a : Slot σ s → R) : Short (cell p a) := by
  rw [short_iff_entry]
  intro r
  rw [entry_cell]
  apply lo_eq_self
  intro j hj
  rw [slot_fill, dite_eq_right (Nat.not_lt.mpr hj)]

theorem cell_get_of_short [Finite σ] {g : G σ s (W p s R)} (hg : Short g) :
    cell p (get g) = g := by
  apply entry_injective
  funext r
  rw [entry_cell]
  apply W.ext
  intro j
  rw [slot_fill]
  by_cases hj : j.val < step r
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj]
    have he := congrArg (fun w : W p s R => w.slot j) ((short_iff_entry g).mp hg r)
    simpa only [slot_lo, ite_eq_right hj] using he

theorem get_map (f : R →+* S) (g : G σ s (W p s R)) :
    get (map (W.map f) g) = f ∘ get g := by
  funext i
  simp only [get, entry_map, W.slot_map, Function.comp_apply]

theorem cell_map [Finite σ] (f : R →+* S) (a : Slot σ s → R) :
    map (W.map f) (cell p a) = cell p (f ∘ a) := by
  apply entry_injective
  funext r
  rw [entry_map, entry_cell, entry_cell]
  apply W.ext
  intro j
  rw [W.slot_map, slot_fill, slot_fill]
  split <;> simp

theorem slot_entry_cell [Finite σ] (a : Slot σ s → R) (r : Root σ s) (j : Fin s) :
    (entry (cell p a) r).slot j =
      if h : j.val < step r then a ⟨r,⟨j.val,h⟩⟩ else 0 := by
  rw [entry_cell, slot_fill]

def shortEquiv [Finite σ] : {g : G σ s (W p s R) // Short g} ≃ (Slot σ s → R) where
  toFun g := get g.val
  invFun a := ⟨cell p a, short_cell a⟩
  left_inv g := Subtype.ext (cell_get_of_short g.property)
  right_inv a := get_cell (p:=p) a

end Singmaster.Graph
end

end Src013

section Src014

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {w : τ → ℝ}
variable (z : σ → W p s (MvPolynomial τ K))
variable (F : MvPolynomial σ (W p s (MvPolynomial τ K)))

private theorem wDeg_natCast (n : ℕ) : WDeg w 0 (n : W p s (MvPolynomial τ K)) := by
  rw [← map_natCast (W.map (p:=p) (s:=s) (C (σ:=τ) (R:=K)))]
  exact WDeg.map_C

theorem wDeg_coeff_translate
    (hz : ∀ i, WDeg w 1 (z i))
    (hD : F.totalDegree < s)
    (hF : ∀ a, WDeg w ((s-a.degree : ℕ) : ℝ) (F.coeff a))
    (a : σ →₀ ℕ) :
    WDeg w ((s-a.degree : ℕ) : ℝ) ((translate z F).coeff a) := by
  classical
  rw [coeff_translate, eval_eq]
  apply WDeg.sum
  intro b hb
  change WDeg w _ (coeff b (hasse a F) * _)
  rw [coeff_hasse]
  have hNZ : F.coeff (b+a) ≠ 0 := by
    intro h
    have hh := mem_support_iff.mp hb
    change coeff b (hasse a F) ≠ 0 at hh
    rw [coeff_hasse, h, mul_zero] at hh
    exact hh rfl
  have hda : b.degree + a.degree ≤ s := by
    rw [← map_add]
    exact (le_totalDegree (mem_support_iff.mpr hNZ)).trans hD.le
  have hP : WDeg w (b.degree : ℝ) (∏ i ∈ b.support, z i ^ b i) := by
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact WDeg.prod fun i _ => by simpa using (hz i).pow (b i)
  have hd : (s-(b+a).degree : ℕ) + b.degree = s-a.degree := by
    rw [map_add]
    omega
  have hd' : ((s-(b+a).degree : ℕ) : ℝ) + (b.degree : ℝ) =
      ((s-a.degree : ℕ) : ℝ) := by exact_mod_cast hd
  simpa only [zero_add, hd'] using ((wDeg_natCast _).mul (hF (b+a))).mul hP

theorem wLow_coeff_translate_of_le {d : ℝ}
    (hz : ∀ i, WLow w 0 (z i)) (a : σ →₀ ℕ)
    (hF : ∀ c, a ≤ c → WLow w d (F.coeff c)) :
    WLow w d ((translate z F).coeff a) := by
  classical
  rw [coeff_translate, eval_eq]
  apply WLow.sum
  intro b _
  change WLow w d (coeff b (hasse a F) * _)
  rw [coeff_hasse]
  have hC := (wDeg_natCast (w := -w) (p:=p) (s:=s) (K:=K) ((b+a).choose a))
  have hN : WLow w 0 ((b+a).choose a : W p s (MvPolynomial τ K)) := by
    rw [wlow_iff_wdeg_neg, neg_zero]
    exact hC
  have hP : WLow w 0 (∏ i ∈ b.support, z i ^ b i) := by
    have h := WLow.prod (c := fun _ : σ => 0) (t := b.support)
      (z := fun i => z i ^ b i) fun i _ => by simpa using (hz i).pow (b i)
    simpa using h
  simpa only [zero_add, add_zero] using
    (hN.mul (hF (b+a) (le_add_of_nonneg_left (show 0 ≤ b from zero_le)))).mul hP

theorem wLow_coeff_translate {d : ℝ}
    (hz : ∀ i, WLow w 0 (z i)) (hF : ∀ a, WLow w d (F.coeff a)) (a : σ →₀ ℕ) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate_of_le z F hz a fun c _ => hF c

theorem wLow_coeff_translate_one
    (hz : ∀ i, WLow w 1 (z i)) (hF : ∀ a, WLow w 1 (F.coeff a)) (a : σ →₀ ℕ) :
    WLow w 1 ((translate z F).coeff a) :=
  wLow_coeff_translate z F (fun i => (hz i).mono zero_le_one) hF a

theorem wLow_coeff_translate_of_ne_zero {d : ℝ}
    (hz : ∀ i, WLow w 0 (z i)) (hF : ∀ a ≠ 0, WLow w d (F.coeff a))
    {a : σ →₀ ℕ} (ha : a ≠ 0) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate_of_le z F hz a fun c hac => hF c fun hc =>
    ha (le_antisymm (hc ▸ hac) (show 0 ≤ a from zero_le))

theorem wLow_coeff_translate_of_nonneg {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ a, WLow w d (F.coeff a)) (a : σ →₀ ℕ) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate z F (fun _ => WLow.any hw) hF a

theorem wLow_coeff_translate_of_nonneg_of_ne_zero {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ a ≠ 0, WLow w d (F.coeff a))
    {a : σ →₀ ℕ} (ha : a ≠ 0) :
    WLow w d ((translate z F).coeff a) :=
  wLow_coeff_translate_of_ne_zero z F (fun _ => WLow.any hw) hF ha

end Singmaster.Graph
end

end Src014

section Src015

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {w : τ → ℝ}

def Small (w : τ → ℝ) (g : G σ s (W p s (MvPolynomial τ K))) : Prop :=
  (∀ i, WLow w 1 (g.u i)) ∧ ∀ a, WLow w 1 (g.poly.coeff a)

theorem wLow_coeff_translate_sub (hw : ∀ i, 0 ≤ w i)
    (u : σ → W p s (MvPolynomial τ K)) (hu : ∀ i, WLow w 1 (u i))
    (F : MvPolynomial σ (W p s (MvPolynomial τ K))) (a : σ →₀ ℕ) :
    WLow w 1 ((translate u F - F).coeff a) := by
  classical
  let H := hasse a F - C (F.coeff a)
  have h0 : H.coeff 0 = 0 := by
    dsimp only [H]
    simp only [coeff_sub, coeff_C, ite_true]
    rw [← constantCoeff_eq, constantCoeff_hasse, sub_self]
  have he : (translate u F - F).coeff a = eval u H := by
    simp only [coeff_sub, coeff_translate]
    simp [H]
  rw [he, eval_eq]
  apply WLow.sum
  intro b hb
  have hn : b ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hb) h0
  have hP : WLow w (b.degree : ℝ) (∏ i ∈ b.support, u i ^ b i) := by
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact WLow.prod fun i _ => by simpa using (hu i).pow (b i)
  apply ((WLow.any hw : WLow w 0 (H.coeff b)).mul hP).mono
  rw [zero_add]
  have hpos : 0 < b.degree := Nat.pos_of_ne_zero (fun h => hn ((Finsupp.degree_eq_zero_iff _).mp h))
  exact_mod_cast hpos

theorem Small.mul (hw : ∀ i, 0 ≤ w i) {g h : G σ s (W p s (MvPolynomial τ K))}
    (hg : Small w g) (hh : Small w h) : Small w (g * h) := by
  refine ⟨fun i => (hg.1 i).add (hh.1 i), fun a => ?_⟩
  rw [mul_poly, coeff_add_apply]
  exact (wLow_coeff_translate_of_nonneg h.u g.poly hw hg.2 a).add (hh.2 a)

theorem Small.conjugate (hw : ∀ i, 0 ≤ w i) {g : G σ s (W p s (MvPolynomial τ K))}
    (hg : Small w g) (h : G σ s (W p s (MvPolynomial τ K))) : Small w (h*g*h⁻¹) := by
  constructor
  · intro i
    simpa only [mul_u, inv_u, add_right_comm h.u g.u (-h.u), add_neg_cancel, zero_add] using hg.1 i
  · intro a
    have he : (h*g*h⁻¹).poly =
        translate (-h.u) (translate g.u h.poly - h.poly) + translate (-h.u) g.poly := by
      simp only [mul_poly, inv_u, inv_poly, map_add, map_sub]
      abel
    rw [he, coeff_add_apply]
    exact (wLow_coeff_translate_of_nonneg (-h.u) _ hw
      (wLow_coeff_translate_sub hw g.u hg.1 h.poly) a).add
      (wLow_coeff_translate_of_nonneg (-h.u) g.poly hw hg.2 a)

theorem Small.normal (hw : ∀ i, 0 ≤ w i) {g : G σ s (W p s (MvPolynomial τ K))}
    (hg : Small w g) : Small w (normal g) := by
  constructor
  · intro i j
    rw [normal_u, slot_lo]
    split
    · exact hg.1 i j
    · exact Low.zero
  · intro a j
    rw [normal_poly, coeff_lowP, slot_lo]
    split
    · exact wLow_coeff_translate_of_nonneg (-upper g) g.poly hw hg.2 a j
    · exact Low.zero

end Singmaster.Graph
end

end Src015

section Src016

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R S : Type*} {p s : ℕ} [Fact p.Prime] [CommRing R] [CommRing S]
variable {g h l : G σ s (W p s R)}
variable {τ K : Type*} [CommRing K] {w : τ → ℝ}
variable {x y : G σ s (W p s (MvPolynomial τ K))}

def Graded (w : τ → ℝ) (x : G σ s (W p s (MvPolynomial τ K))) : Prop :=
  (∀ i, WDeg w 1 (x.u i)) ∧
    ∀ a, WDeg w (↑(s-a.degree):ℝ) (x.poly.coeff a)

omit [Fact p.Prime] in
theorem deg_lo {x : W p s (MvPolynomial τ K)} {d : ℝ} (n : ℕ) (hx : WDeg w d x) :
    WDeg w d (lo n x) := by
  intro j
  rw [slot_lo]
  split
  · exact hx j
  · exact Deg.zero

omit [Fact p.Prime] in
theorem deg_hi {x : W p s (MvPolynomial τ K)} {d : ℝ} (n : ℕ) (hx : WDeg w d x) :
    WDeg w d (hi n x) := by
  intro j
  rw [slot_hi]
  split
  · exact Deg.zero
  · exact hx j

theorem Graded.mul (hx : Graded w x) (hy : Graded w y) : Graded w (x*y) := by
  refine ⟨fun i => (hx.1 i).add (hy.1 i),?_⟩
  intro a
  rw [mul_poly,coeff_add_apply]
  exact (wDeg_coeff_translate _ _ hy.1 x.degree_lt hx.2 a).add (hy.2 a)

theorem Graded.inv (hx : Graded w x) : Graded w x⁻¹ := by
  refine ⟨fun i => (hx.1 i).neg,?_⟩
  intro a
  rw [inv_poly,coeff_neg_apply]
  exact (wDeg_coeff_translate (-x.u) _ (fun i => (hx.1 i).neg) x.degree_lt hx.2 a).neg

theorem Graded.normal (hx : Graded w x) : Graded w (normal x) := by
  refine ⟨fun i => deg_lo _ (hx.1 i),?_⟩
  intro a
  rw [normal_poly,coeff_lowP]
  exact deg_lo _ (wDeg_coeff_translate (-upper x) _ (fun i => (deg_hi _ (hx.1 i)).neg)
    x.degree_lt hx.2 a)

variable [NeZero s]
theorem Graded.constant (g : G σ s (W p s K)) :
    Graded w (map (W.map C) g) := by
  refine ⟨fun _ => WDeg.map_C.mono zero_le_one,?_⟩
  intro a
  rw [map_poly,coeff_map_apply]
  exact WDeg.map_C.mono (by positivity)

theorem Graded.tau {d : W p s (MvPolynomial τ K)} (hd : WDeg w s d) :
    Graded w (tau (σ:=σ) d) := by
  classical
  refine ⟨fun _ => WDeg.zero,?_⟩
  intro a
  rw [tau_poly,coeff_C_apply]
  split
  next h =>
    subst a
    simpa using hd
  · exact WDeg.zero

end Singmaster.Graph
end

end Src016

section Src017

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ τ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {w : τ → ℝ} {g : G σ s (W p s (MvPolynomial τ K))}
variable {x : Slot σ s → MvPolynomial τ K}

def smallWt (p : ℕ) (i : Slot σ s) : ℝ := (p:ℝ)^i.2.val

def largeWt (p : ℕ) (i : Slot σ s) : ℝ := step i.1 * smallWt p i

theorem step_pos (r : Root σ s) : 0 < step r := by
  cases r with
  | inl _ => exact Nat.one_pos
  | inr a =>
    have := a.le
    have := NeZero.pos s
    change 0 < s-a.val.degree
    omega

omit [NeZero s] in
theorem smallWt_one_le (i : Slot σ s) : 1 ≤ smallWt p i := by
  exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)

omit [Fact p.Prime] in
theorem smallWt_le_largeWt (p : ℕ) (i : Slot σ s) : smallWt p i ≤ largeWt p i :=
  le_mul_of_one_le_left (by unfold smallWt; positivity)
    (by exact_mod_cast (step_pos i.1 : 1 ≤ step i.1))

theorem largeWt_one_le (i : Slot σ s) : 1 ≤ largeWt p i :=
  (smallWt_one_le i).trans (smallWt_le_largeWt p i)

omit [Fact p.Prime] in
theorem largeWt_le (p : ℕ) (i : Slot σ s) : largeWt p i ≤ s*smallWt p i :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast step_le i.1) (by unfold smallWt; positivity)

omit [NeZero s] in
theorem graded_iff :
    Graded w g ↔ ∀ r, WDeg w (step r) (entry g r) := by
  constructor
  · intro h r
    cases r with
    | inl i => simpa only [step,Nat.cast_one,entry_inl] using h.1 i
    | inr a => exact h.2 a.val
  · intro h
    constructor
    · exact fun i => by simpa only [entry_inl,step,Nat.cast_one] using h (.inl i)
    · intro a
      by_cases ha : a.degree ≤ s-1
      · exact h (.inr ⟨a,ha⟩)
      · have hz : g.poly.coeff a = 0 := by
          by_contra hn
          exact ha (Nat.le_sub_one_of_lt ((le_totalDegree (mem_support_iff.mpr hn)).trans_lt g.degree_lt))
        rw [hz]; exact WDeg.zero

omit [NeZero s] in
theorem small_iff :
    Small w g ↔ ∀ r, WLow w 1 (entry g r) := by
  constructor
  · intro h r
    cases r with
    | inl i => exact h.1 i
    | inr a => exact h.2 a.val
  · intro h
    refine ⟨fun i => h (.inl i),fun a => ?_⟩
    by_cases ha : a.degree ≤ s-1
    · exact h (.inr ⟨a,ha⟩)
    · have hz : g.poly.coeff a = 0 := by
        by_contra hn
        exact ha (Nat.le_sub_one_of_lt ((le_totalDegree (mem_support_iff.mpr hn)).trans_lt g.degree_lt))
      rw [hz]; exact WLow.zero

theorem Graded.get (hg : Graded w g) (i : Slot σ s) :
    Deg w (largeWt p i) (get g i) :=
  graded_iff.mp hg i.1 (slotIndex i)

theorem Small.get (hg : Small w g) (i : Slot σ s) :
    Low w (smallWt p i) (get g i) := by
  have h := small_iff.mp hg i.1 (slotIndex i)
  rw [one_mul] at h
  exact h

variable [Finite σ]
theorem graded_cell (hx : ∀ i, Deg w (largeWt p i) (x i)) :
    Graded w (cell p x) := by
  apply graded_iff.mpr
  intro r j
  rw [slot_entry_cell]
  split
  next h => exact hx ⟨r,j.val,h⟩
  · exact Deg.zero

theorem small_cell (hx : ∀ i, Low w (smallWt p i) (x i)) :
    Small w (cell p x) := by
  apply small_iff.mpr
  intro r j
  rw [slot_entry_cell,one_mul]
  split
  next h => exact hx ⟨r,j.val,h⟩
  · exact Low.zero

end Singmaster.Graph
end

end Src017

section Src018

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ τ K R : Type*} [CommRing K] [CommRing R] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable [Finite σ]

def act (g : G σ s (W p s K)) (x : Slot σ s → K) : Slot σ s → K :=
  get (normal (g * cell p x))

theorem cell_act (g : G σ s (W p s K)) (x : Slot σ s → K) :
    cell p (act g x) = normal (g * cell p x) :=
  cell_get_of_short (short_normal _)

theorem act_map (f : K →+* R) (g : G σ s (W p s K)) (x : Slot σ s → K) :
    f ∘ act g x = act (map (W.map f) g) (f ∘ x) := by
  unfold act
  rw [← get_map, map_normal, map_mul, cell_map]

theorem deg_act {w : τ → ℝ} {g : G σ s (W p s (MvPolynomial τ K))}
    {x : Slot σ s → MvPolynomial τ K} (hg : Graded w g)
    (hx : ∀ i, Deg w (largeWt p i) (x i)) (i : Slot σ s) :
    Deg w (largeWt p i) (act g x i) :=
  (hg.mul (graded_cell hx)).normal.get i

def point (g : G σ s (W p s K)) : Slot σ s → MvPolynomial (Slot σ s) K :=
  act (map (W.map C) g) X

theorem deg_point (g : G σ s (W p s K)) (i : Slot σ s) :
    Deg (largeWt p) (largeWt p i) (point g i) :=
  deg_act (Graded.constant g) (fun _ => Deg.X le_rfl) i

theorem aeval_point (g : G σ s (W p s K)) [Algebra K R] (x : Slot σ s → R) :
    (fun i => aeval x (point g i)) = act (map (W.map (algebraMap K R)) g) x := by
  have he : map (W.map (aeval (R:=K) x).toRingHom) (map (W.map C) g) =
      map (W.map (algebraMap K R)) g := by
    apply entry_injective
    funext r
    apply W.ext
    intro j
    simp only [entry_map, W.slot_map]
    exact aeval_C x _
  have hv : (aeval (R:=K) x).toRingHom ∘ X = x := funext (aeval_X _)
  change (aeval (R:=K) x).toRingHom ∘ act (map (W.map C) g) X = _
  rw [act_map, he, hv]

variable [CharP K p]

@[simp] theorem act_one (x : Slot σ s → K) :
    act (1 : G σ s (W p s K)) x = x := by
  rw [act, one_mul, (short_cell x).fixed, get_cell]

theorem act_mul (g h : G σ s (W p s K)) (x : Slot σ s → K) :
    act (g*h) x = act g (act h x) := by
  rw [act, act, cell_act, normal_mul_normal, mul_assoc]

@[simp] theorem point_one :
    point (1 : G σ s (W p s K)) = X := by
  rw [point,map_one,act_one]

theorem point_mul (g h : G σ s (W p s K)) :
    point (g*h) = fun i => aeval (point h) (point g i) := by
  rw [aeval_point, algebraMap_eq, point, map_mul, act_mul]
  rfl

theorem aeval_point_mul (g h : G σ s (W p s K)) (f : MvPolynomial (Slot σ s) K) :
    aeval (point (g*h)) f = aeval (point h) (aeval (point g) f) := by
  rw [point_mul]
  exact (aeval_bind₁ _ _ _).symm

end Singmaster.Graph
end

end Src018

section Src019

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α β K : Type*} [CommRing K] [Fintype α] [Fintype β]
variable {u : α → ℝ} {v : β → ℝ} {D : ℝ}

private def rightExps (m : α ⊕ β →₀ ℕ) : β →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp m).2

private theorem weight_eq_split (m : α ⊕ β →₀ ℕ) :
    Finsupp.weight (Sum.elim u v) m =
      (∑ i, (m (.inl i) : ℝ) * u i) + Finsupp.weight v (rightExps m) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finsupp.weight_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, rightExps,
    Finsupp.snd_sumFinsuppEquivProdFinsupp, nsmul_eq_mul]

private theorem aeval_monomial_drop (a : α → K) (m : α ⊕ β →₀ ℕ) (c : K) :
    aeval (Sum.elim (fun i => C (a i)) X) (monomial m c) =
      monomial (rightExps m) (c * ∏ i, a i ^ m (.inl i)) := by
  classical
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, algebraMap_eq, ← map_pow, ← map_prod]
  rw [← mul_assoc, ← map_mul]
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, C_mul_monomial, mul_one]
  congr 2
  change (∑ i, Finsupp.single i (rightExps m i)) = rightExps m
  rw [← Finsupp.sum_fintype (rightExps m) Finsupp.single Finsupp.single_zero]
  exact Finsupp.sum_single _

theorem deg_aeval_drop (hu : ∀ i, 0 ≤ u i) {P : MvPolynomial (α⊕β) K}
    (hP : Deg (Sum.elim u v) D P) (a : α → K) :
    Deg v D (aeval (Sum.elim (fun i => C (a i)) X) P) := by
  classical
  rw [P.as_sum, map_sum]
  apply Deg.sum
  intro m hm
  rw [aeval_monomial_drop]
  apply Deg.monomial
  have hd : Finsupp.weight (Sum.elim u v) m ≤ D := hP m hm
  rw [weight_eq_split] at hd
  have hn : 0 ≤ ∑ i, (m (.inl i) : ℝ) * u i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hu i))
  linarith

theorem deg_aeval_drop_sub (hu : ∀ i, 1 ≤ u i) {P : MvPolynomial (α⊕β) K}
    (hP : Deg (Sum.elim u v) D P) (a b : α → K) :
    Deg v (D-1)
      (aeval (Sum.elim (fun i => C (a i)) X) P -
        aeval (Sum.elim (fun i => C (b i)) X) P) := by
  classical
  have he : aeval (Sum.elim (fun i => C (a i)) X) P -
      aeval (Sum.elim (fun i => C (b i)) X) P =
      ∑ m ∈ P.support, (aeval (Sum.elim (fun i => C (a i)) X) (monomial m (P.coeff m)) -
        aeval (Sum.elim (fun i => C (b i)) X) (monomial m (P.coeff m))) := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum]
    exact (Finset.sum_sub_distrib _ _).symm
  rw [he]
  apply Deg.sum
  intro m hm
  by_cases hz : ∀ i : α, m (.inl i) = 0
  · rw [aeval_monomial_drop,aeval_monomial_drop]
    simp [hz]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hg : 1 ≤ (m (.inl i) : ℝ) * u i := by
      have hi' : (1 : ℝ) ≤ (m (.inl i) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      simpa using mul_le_mul hi' (hu i) (by norm_num) (by positivity : 0 ≤ (m (.inl i) : ℝ))
    have hL : 1 ≤ ∑ j, (m (.inl j) : ℝ) * u j := hg.trans
      (Finset.single_le_sum (f:=fun j => (m (.inl j) : ℝ) * u j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hu j)))
        (Finset.mem_univ i))
    have hd : Finsupp.weight (Sum.elim u v) m ≤ D := hP m hm
    rw [weight_eq_split] at hd
    have hr : Finsupp.weight v (rightExps m) ≤ D-1 := by linarith
    rw [aeval_monomial_drop, aeval_monomial_drop]
    exact (Deg.monomial hr).sub (Deg.monomial hr)

theorem deg_aeval_drop_sub_zero (hu : ∀ i, 1 ≤ u i) {P : MvPolynomial (α⊕β) K}
    (hP : Deg (Sum.elim u v) D P) (a : α → K) :
    Deg v (D-1)
      (aeval (Sum.elim (fun i => C (a i)) X) P -
        aeval (Sum.elim (fun _ => C (0:K)) X) P) :=
  deg_aeval_drop_sub hu hP a (fun _ => 0)

end Singmaster.Graph
end

end Src019

section Src020

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]

theorem det_eq_one_of_weight_triangular (d : α → ℝ) (A : Matrix α α K)
    (hd : ∀ i, A i i = 1) (hz : ∀ i j, i ≠ j → d i ≤ d j → A i j = 0) :
    A.det = 1 := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (Equiv.refl α)]
  · simp [hd]
  · intro e _ he
    have hx : ∃ i, e i ≠ i ∧ d (e i) ≤ d i := by
      by_contra! h
      have hle (i : α) : d i ≤ d (e i) := by
        by_cases hi : e i = i
        · simp [hi]
        · exact (h i hi).le
      have hne : ∃ i, e i ≠ i := by
        by_contra! hall
        apply he
        exact Equiv.ext hall
      obtain ⟨i, hi⟩ := hne
      have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i)
        ⟨i, Finset.mem_univ i, h i hi⟩
      rw [Equiv.sum_comp] at hlt
      exact (lt_irrefl _) hlt
    obtain ⟨i, hi, hdi⟩ := hx
    have hp : (∏ j, A (e j) j) = 0 :=
      Finset.prod_eq_zero (f := fun j => A (e j) j) (Finset.mem_univ i) (hz _ _ hi hdi)
    rw [hp, smul_zero]
  · simp

theorem mulVec_bijective_of_det_eq_one (A : Matrix α α K) (hA : A.det = 1) :
    Function.Bijective A.mulVec := by
  let h : Invertible A := A.invertibleOfIsUnitDet (hA ▸ isUnit_one)
  exact (A.toLinearEquiv' h).bijective

theorem mulVec_bijective_of_weight_triangular (d : α → ℝ) (A : Matrix α α K)
    (hd : ∀ i, A i i = 1) (hz : ∀ i j, i ≠ j → d i ≤ d j → A i j = 0) :
    Function.Bijective A.mulVec :=
  mulVec_bijective_of_det_eq_one A (det_eq_one_of_weight_triangular d A hd hz)

theorem coeffMatrix_det_eq_one {τ : Type*}
    (m : α → τ →₀ ℕ) (hm : Function.Injective m) (v : τ → ℝ)
    (F : α → MvPolynomial τ K)
    (hf : ∀ i, Deg v (Finsupp.weight v (m i)-1) (F i-monomial (m i) 1)) :
    (Matrix.of (fun i j => (F i).coeff (m j))).det = 1 := by
  classical
  have h (i j : α) (hij : Finsupp.weight v (m i) ≤ Finsupp.weight v (m j)) :
      (F i).coeff (m j) = (monomial (m i) (1:K)).coeff (m j) := by
    by_contra hne
    have hs : m j ∈ (F i-monomial (m i) 1).support := by
      apply mem_support_iff.mpr
      simp only [coeff_sub, sub_ne_zero]
      exact hne
    have hd := hf i (m j) hs
    linarith
  apply det_eq_one_of_weight_triangular (fun i => Finsupp.weight v (m i))
  · intro i
    change (F i).coeff (m i) = 1
    rw [h i i le_rfl, coeff_monomial_apply, ite_eq_left rfl]
  · intro i j hn hd
    change (F i).coeff (m j) = 0
    rw [h i j hd, coeff_monomial_apply, ite_eq_right (fun he => hn (hm he))]

theorem coeffMatrix_mulVec_bijective {τ : Type*}
    (m : α → τ →₀ ℕ) (hm : Function.Injective m) (v : τ → ℝ)
    (F : α → MvPolynomial τ K)
    (hf : ∀ i, Deg v (Finsupp.weight v (m i)-1) (F i-monomial (m i) 1)) :
    Function.Bijective (Matrix.of (fun i j => (F i).coeff (m j))).mulVec :=
  mulVec_bijective_of_det_eq_one _ (coeffMatrix_det_eq_one m hm v F hf)

end Singmaster.Graph
end

end Src020

section Src021

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]

abbrev Full (σ : Type*) (s : ℕ) := Root σ s × Fin s
abbrev PairVars (σ : Type*) (s : ℕ) := Full σ s ⊕ Slot σ s

def fullWt (p : ℕ) (i : Full σ s) : ℝ := step i.1 * (p:ℝ)^i.2.val
def fullPoint (g : G σ s (W p s K)) (i : Full σ s) : K :=
  (entry g i.1).slot i.2

omit [Fintype σ] in
theorem fullWt_one_le (i : Full σ s) : 1 ≤ fullWt p i :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (step_pos i.1 : 1 ≤ step i.1))
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le))

def generic (σ : Type*) [Fintype σ] (K : Type*) [CommRing K] (p s : ℕ)
    [Fact p.Prime] [NeZero s] : G σ s (W p s (MvPolynomial (PairVars σ s) K)) :=
  ofEntry (fun r => W.mk (fun j => X (.inl (r,j))))

theorem graded_generic :
    Graded (Sum.elim (fullWt p) (largeWt p)) (generic σ K p s) := by
  apply graded_iff.mpr
  intro r j
  rw [generic, entry_ofEntry]
  exact Deg.X le_rfl

def mixed (p : ℕ) [Fact p.Prime] : Slot σ s → MvPolynomial (PairVars σ s) K :=
  act (generic σ K p s) (X ∘ Sum.inr)

theorem deg_mixed (p : ℕ) [Fact p.Prime] (i : Slot σ s) :
    Deg (Sum.elim (fullWt p) (largeWt p)) (largeWt p i) (mixed (K:=K) p i) :=
  deg_act graded_generic (fun _ => Deg.X le_rfl) i

theorem specialize_mixed (g : G σ s (W p s K)) :
    (fun i => aeval (R:=K) (Sum.elim (fun j => C (fullPoint g j)) X) (mixed (σ:=σ) (s:=s) (K:=K) p i)) =
      point g := by
  let f : MvPolynomial (PairVars σ s) K →+* MvPolynomial (Slot σ s) K :=
    (aeval (R:=K) (Sum.elim (fun j => C (fullPoint g j)) X)).toRingHom
  have hl : map (W.map f) (generic σ K p s) = map (W.map C) g := by
    apply entry_injective
    funext r
    apply W.ext
    intro j
    rw [entry_map, generic, entry_ofEntry, W.slot_map, entry_map, W.slot_map]
    exact aeval_X (Sum.elim (fun i => C (fullPoint g i)) X) (.inl (r,j))
  have hr : f ∘ (X ∘ Sum.inr) = X := by
    funext i
    exact aeval_X (Sum.elim (fun j => C (fullPoint g j)) X) (.inr i)
  change f ∘ act (generic σ K p s) (X ∘ Sum.inr) = _
  rw [act_map, hl, hr]
  rfl

theorem specialize_substitution (g : G σ s (W p s K)) (F : MvPolynomial (Slot σ s) K) :
    aeval (R:=K) (Sum.elim (fun j => C (fullPoint g j)) X) (aeval (mixed (σ:=σ) (s:=s) (K:=K) p) F) =
      aeval (point g) F := by
  rw [aeval_eq_bind₁ (mixed (σ:=σ) (s:=s) (K:=K) p), aeval_bind₁, specialize_mixed]

variable [CharP K p]

theorem deg_point_drop (g : G σ s (W p s K)) (F : MvPolynomial (Slot σ s) K)
    {d : ℝ} (hf : Deg (largeWt p) d F) :
    Deg (largeWt p) (d-1) (aeval (point g) F - F) := by
  have hd := deg_aeval_drop_sub (fun i => fullWt_one_le (p:=p) i)
    (hf.aeval (deg_mixed p)) (fullPoint g) (fullPoint (1 : G σ s (W p s K)))
  rw [specialize_substitution, specialize_substitution, point_one, aeval_X_left_apply] at hd
  exact hd

theorem det_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : G σ s (W p s K)) (m : ι → Slot σ s →₀ ℕ) (hm : Function.Injective m) :
    (Matrix.of (fun i j => (aeval (point g) (monomial (m i) (1:K))).coeff (m j))).det = 1 :=
  coeffMatrix_det_eq_one m hm (largeWt p)
    (fun i => aeval (point g) (monomial (m i) (1:K))) (fun i => deg_point_drop g (monomial (m i) (1:K)) (Deg.monomial le_rfl))

end Singmaster.Graph
end

end Src021
