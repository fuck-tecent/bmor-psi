import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C014CentralLift
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C029PrimeTwist

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.CentralLift.Solve
/-! # Solving the simultaneous congruences on the regular unions -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.Marked

variable {α ι : Type*} {F : Scheme α ι} (M : Marked F)
variable {x y : α} {p q k : ℕ} {A B : Finset (Pt α)} {τ σ : Coeff}
variable {S : α → Finset (Pt α)}

/-- Every eligible branch, including all comparisons to a repeated label. -/
def Solves (x : α) (k : ℕ) (A : Finset (Pt α)) (τ : Coeff) : Prop :=
  ∀ ⦃x' r a D⦄, (x',r) ∈ A → r ≠ k → r ∉ M.bad x →
    F.Comp F.limit (x,k) (x',r) a D → Level F.pos.d k (D + shift r τ)

lemma local_solution (hk : k ∈ F.P) (x : α) (hA : F.Cluster F.limit A) :
    ∃ τ, Degree F.pos.d τ ∧ M.Solves x k A τ := by
  let R (r : ℕ) (D : Coeff) := r ≠ k ∧ r ∉ M.bad x ∧
    ∃ x' a, (x',r) ∈ A ∧ F.Comp F.limit (x,k) (x',r) a D
  have hcop (r D) (hR : R r D) : Nat.Coprime r k := by
    obtain ⟨hne,_,x',a,hx',_⟩ := hR
    exact (Nat.coprime_primes (F.pos.prime _ (hA.1 _ hx')) (F.pos.prime _ hk)).mpr hne
  have hcompat (r D) (hR : R r D) (s L) (hS : R s L) :
      Level F.pos.d k (shift r L - shift s D) := by
    obtain ⟨_,hxr,x',a,hx',hD⟩ := hR
    obtain ⟨_,hxs,y',b,hy',hL⟩ := hS
    obtain ⟨e,B,hB⟩ := hA.2 _ hx' _ hy'
    exact M.triangle hk (hA.1 _ hx') (hA.1 _ hy') hxr hxs hD hL hB
  obtain ⟨τ,hτ,hsol⟩ := simultaneous F.pos.d k R hcop hcompat
  exact ⟨τ,hτ,fun _ _ _ _ hv hn hb hd => hsol _ _ ⟨hn,hb,_,_,hv,hd⟩⟩

lemma joint_solution (hk : k ∈ F.P) (W : Finset α)
    (hS : ∀ x ∈ W, F.Cluster F.limit (S x)) :
    ∃ τ : α → Coeff, (∀ x, Degree F.pos.d (τ x)) ∧
      ∀ x ∈ W, M.Solves x k (S x) (τ x) := by
  classical
  have hc (x) : ∃ t, Degree F.pos.d t ∧ (x ∈ W → M.Solves x k (S x) t) := by
    by_cases hx : x ∈ W
    · obtain ⟨t,ht,hs⟩ := M.local_solution hk x (hS x hx)
      exact ⟨t,ht,fun _ => hs⟩
    · exact ⟨0,fun _ _ => rfl,fun h => (hx h).elim⟩
  exact ⟨fun x => (hc x).choose,fun x => (hc x).choose_spec.1,
    fun x hx => (hc x).choose_spec.2 hx⟩

/-- Excluded labels may vary with the vertex. -/
def banned (k : ℕ) (x y : α) := insert k (M.bad x ∪ M.bad y)

lemma label_survives (hB : F.Cluster F.limit B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < B.card) :
    ∃ v ∈ B, v.2 ≠ k ∧ v.2 ∉ M.bad x ∧ v.2 ∉ M.bad y := by
  by_contra! hn
  have hmap (v) (hv : v ∈ B) : v.2 ∈ M.banned k x y := by
    by_cases he : v.2 = k
    · exact mem_insert.mpr (.inl he)
    by_cases hb : v.2 ∈ M.bad x
    · exact mem_insert_of_mem (mem_union_left _ hb)
    exact mem_insert_of_mem (mem_union_right _ (hn v hv he hb))
  have hh : (M.banned k x y).card ≤ 1 + (M.bad x).card + (M.bad y).card := by
    unfold banned
    apply (card_insert_le _ _).trans
    have hm := card_union_le (M.bad x) (M.bad y)
    omega
  apply hbig.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width F.limit)
    (fun a _ => F.thin_cluster hB a)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hh

lemma along_edge {E : Edges α} {D : Coeff} {c : Hor ι}
    (he : F.Respects E) (hbase : F.base ≤ F.limit)
    (hk : k ∈ F.P) (hxq : q ∉ M.bad x)
    (hxy : (p,q) ∈ E x y) (hD : F.Comp F.limit (x,p) (y,q) c D)
    (hA : F.Cluster F.limit A) (hB : F.Cluster F.limit B) (hx : (x,k) ∈ A) (hy : (y,k) ∈ B)
    (hτ : M.Solves x k A τ) (hσ : M.Solves y k B σ)
    {U : Finset (Pt α)} (hU : U ⊆ B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < U.card)
    (hpre : ∀ v ∈ U, ∃ a, (a,v.2) ∈ A ∧ (p,q) ∈ E a v.1) :
    Level F.pos.d k (D + shift q τ - shift p σ) := by
  obtain ⟨v,hv,hne,hrx,hry⟩ := M.label_survives (k := k) (F.cluster_mono hB hU) hbig
  obtain ⟨a,ha,he'⟩ := hpre v hv
  obtain ⟨_,_,hL⟩ := F.D_mono (he.2 he') hbase
  obtain ⟨_,_,h₁⟩ := hA.2 _ hx _ ha
  obtain ⟨_,_,h₂⟩ := hB.2 _ hy _ (hU hv)
  have hr := hB.1 _ (hU hv)
  have hcop := (Nat.coprime_primes (F.pos.prime _ hr) (F.pos.prime _ hk)).mpr hne
  exact correct_edge hcop
    (M.square hk hr (he.1 hxy).1 (he.1 hxy).2.1 hxq hrx hD h₁ h₂ hL)
    (hτ ha hne hrx h₁) (hσ (hU hv) hne hry h₂)

end Chowla.CentralLift.Marked
end
end

-- Chowla.CentralLift.Advance
/-! # A single central lift on the surviving vertices

Each vertex receives one integer polynomial. The conclusion holds on
every retained arc with the original comparison constants.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Scheme α ι}
variable {C σ θ : ℝ} {E E' Es Ew : Edges α} {V W S : Finset α} {r : ℕ}

theorem Scheme.Ready.base_le (h : F.Ready C σ θ) : F.base ≤ F.limit := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have h₁ := F.le_outer hc
  exact ((h.radius _).trans h₁).trans ((F.le_grow (hc.trans h₁)).trans h.hsmall)

def Lifted (F : Scheme α ι) (E' : Edges α) (r : ℕ) (τ : α → Coeff) : Prop :=
  (∀ x, Degree F.pos.d (τ x)) ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E' x y →
    ∀ ⦃c A⦄, F.Comp F.base (x,p) (y,q) c A →
      Level F.pos.d r (A + shift q (τ x) - shift p (τ y))

namespace Marked
variable [Fintype α] [DecidableEq α] (M : Marked F)

/-- At least one matched label avoids the two forbidden sets. -/
def Room : Prop := ∀ x y : α,
  ((1 + (M.bad x).card + (M.bad y).card : ℝ) * width F.limit) < F.N^((995:ℝ)/1000)

theorem complete (h : F.Ready C σ θ) (he : F.Respects E) (hr : r ∈ F.P)
    (hroom : M.Room) (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hw : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  let U (x : α) := F.through (F.radii C 11) F.threshold (x,r)
  have hu x hx := F.last_union h (hreg x hx) (hreach x hx)
  obtain ⟨τ,hτ,hsol⟩ := M.joint_solution (S := U) hr W (fun x hx => (hu x hx).2.1)
  refine ⟨τ,hτ,?_⟩
  intro x y p q hxy c A hA
  obtain ⟨hx,hy,hE⟩ := hsub hxy
  obtain ⟨S₁,S₂,hS₁,hS₂,hx',hy',hm₁,hm₂,hmatch⟩ :=
    F.matched_last h he hg (hw hx) (hw hy) hE (hreach x hx)
  have h₁ := (hu x hx).2.2 S₁ hS₁ hx' hm₁
  have h₂ := (hu y hy).2.2 S₂ hS₂ hy' hm₂
  have hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < S₂.card := by
    exact_mod_cast (hroom x y).trans_le ((h.lower le_rfl le_rfl).trans hm₂)
  have hxy' := (hg.choose_spec.2 (hw hx) (hw hy) hE).1
  refine M.along_edge he h.base_le hr (hmark hxy) hxy' (F.extend hA h.base_le)
    (hu x hx).2.1 (hu y hy).2.1 (hu x hx).1 (hu y hy).1 (hsol x hx) (hsol y hy)
    h₂ hbig ?_
  intro v hv
  obtain ⟨a,ha,hv'⟩ := hmatch v hv
  exact ⟨a,h₁ ha,hv'⟩

theorem advance {Ts Tw : α → α → ℝ} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hroom : M.Room)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 7, F.Gate E Ew V r F.weak (F.radii C (4+i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ*F.N) x)
    (hW : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hpath : ∀ x ∈ W, ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  have hreach (x) (hx : x ∈ W) := F.propagate h he hgs (fun i hi => hgw i (by omega))
    hs hw hstart (hpath x hx)
  exact M.complete h he hr hroom (hgw 6 (by decide)) hW hreg hreach hsub hmark

end Marked
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Colors
/-! # Initial clusters from two-step walks grouped by horizontal sum -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}

/-- A pair of directed comparisons from the middle point gives a colour
of the path between its endpoints. -/
def Colored (ab : Pt α × Pt α) (z : Pt α) (c : Hor ι) : Prop :=
  ∃ f g D B, F.Comp F.base z ab.1 f D ∧ F.Comp F.base z ab.2 g B ∧ g - f = c

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma color_exists (he : F.Respects E) (hs : F.base ≤ F.limit)
    (z : Pt α) (ab : Pt α × Pt α) (hz : ab ∈ pairs F.pos E z) :
    ∃ c ∈ F.palette F.base ab.1 ab.2, F.Colored ab z c := by
  obtain ⟨ha,hb,-⟩ := mem_offDiag.mp hz
  obtain ⟨hpa,ha⟩ := (mem_adjacent F.pos).mp ha
  obtain ⟨hpb,hb⟩ := (mem_adjacent F.pos).mp hb
  obtain ⟨f,D,hf⟩ := he.2 ha
  obtain ⟨g,B,hg⟩ := he.2 hb
  have hbr := F.two hs hpa hpb (he.1 ha).1 (F.reverse hf) (F.reverse hg)
  have hid : -f - -g = g - f := by funext i; simp only [Pi.sub_apply,Pi.neg_apply];ring
  rw [hid] at hbr
  exact ⟨_,F.colors hs hbr,f,g,D,B,hf,hg,rfl⟩

theorem color_cluster (he : F.Respects E) (hs : F.base ≤ F.limit)
    (Z : Finset (Pt α)) (ab : Pt α × Pt α) (c : Hor ι) :
    F.Cluster F.initial (Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c) := by
  let S := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
  have rel (z) (hz : z ∈ S) := mem_offDiag.mp (mem_filter.mp hz).2.1
  have hlabel (z) (hz : z ∈ S) : z.2 ∈ F.P :=
    (he.1 ((mem_adjacent F.pos).mp (rel _ hz).1).2).1
  refine ⟨hlabel,?_⟩
  intro u hu v hv
  obtain ⟨ua,ub,hne⟩ := rel u hu
  have hdiff : ab.1.2 ≠ ab.2.2 := fun h => hne (adj_unique F.pos he.1 ua ub h)
  have ha := ((mem_adjacent F.pos).mp ua).1
  have hb := ((mem_adjacent F.pos).mp ub).1
  obtain ⟨f,g,A,B,hf,hg,hid⟩ := (mem_filter.mp hu).2.2
  obtain ⟨f',g',D,L,hf',hg',hid'⟩ := (mem_filter.mp hv).2.2
  have heq : f-f' = g-g' := by
    funext i
    have h := congrFun (hid.trans hid'.symm) i
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h]
  have h1 := F.two hs (hlabel _ hu) (hlabel _ hv) ha hf hf'
  have h2 := F.two hs (hlabel _ hu) (hlabel _ hv) hb hg hg'
  rw [heq] at h1
  exact F.descend hs ha hb hdiff h1 h2

theorem rare_pairs (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ)
    (Z : Finset (Pt α))
    (hz : ∀ z ∈ Z, ¬ F.reached z.2 F.initial (σ*F.N) z.1) :
    ∑ z ∈ Z, ((pairs F.pos E z).card : ℝ) ≤ 2 * F.J₀ * σ * Y * F.N^3 := by
  have hN : 0 ≤ F.N := Nat.cast_nonneg _
  have bound (ab : Pt α × Pt α) :
      ((Z.filter fun z => ab ∈ pairs F.pos E z).card : ℝ) ≤ F.J₀ * (σ*F.N) := by
    let R (c : Hor ι) := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
    let T := F.palette F.base ab.1 ab.2
    have hsub : (Z.filter fun z => ab ∈ pairs F.pos E z) ⊆ T.biUnion R := by
      intro z h
      obtain ⟨hz',hab⟩ := mem_filter.mp h
      obtain ⟨c,hc,hcol⟩ := F.color_exists he hs z ab hab
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hz',hab,hcol⟩⟩
    apply (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ T, σ*F.N := by
        refine sum_le_sum fun c hc => ?_
        by_contra! h
        obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hσ hN).trans_lt h))
        exact hz z (mem_filter.mp hz').1 ⟨_,F.color_cluster he hs Z ab c,hz',h.le⟩
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.initial_cap _ _)) (by positivity)
  rw [sum_card_incidence Z (pairPool F.pos) (pairs F.pos E)
    (fun z _ => pairs_subset F.pos he.1 z)]
  calc
    _ ≤ ∑ _ ∈ pairPool F.pos, F.J₀ * (σ*F.N) := sum_le_sum fun ab _ => bound ab
    _ = ((pairPool F.pos).card : ℝ) * (F.J₀ * (σ * F.N)) := by simp
    _ ≤ (2 * Y * F.N^2) * (F.J₀ * (σ * F.N)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (Nat.cast_le.mpr (pairPool_bound F.pos)).trans
      rw [Nat.cast_mul,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right hY (sq_nonneg _)
    _ = _ := by ring

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Starts
/-! # Initial clusters from two-step walks grouped by horizontal sum -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}

variable [Fintype α] [DecidableEq α]

def seeds (U : Finset α) (σ : ℝ) (r : ℕ) : Finset α :=
  U.filter fun u => F.reached r F.initial (σ*F.N) u

def available (U : Finset α) (σ Y : ℝ) : Finset ℕ :=
  F.P.filter fun r => 4 * σ * Y ≤ ((seeds F U σ r).card : ℝ)

omit [Fintype α] [DecidableEq α] in
theorem seeds_sum (U : Finset α) (σ : ℝ) :
    (( (U ×ˢ F.P).filter fun z => F.reached z.2 F.initial (σ*F.N) z.1).card : ℝ) =
      ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) := by
  simp only [seeds,card_filter,sum_product,Nat.cast_sum]
  rw [sum_comm]

omit [Fintype α] [DecidableEq α] in
theorem seeds_upper (hY : 0 ≤ Y) (hu : (U.card : ℝ) ≤ 2*Y) (hσ : 0 ≤ σ) :
    ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) ≤
      2*Y*((available F U σ Y).card : ℝ) + 4*σ*Y*F.N := by
  let f := fun r => ((seeds F U σ r).card : ℝ)
  let s := available F U σ Y
  rw [← sum_filter_add_sum_filter_not F.P (fun r => r ∈ s) f]
  apply add_le_add
  · have hs : s ⊆ F.P := filter_subset _ _
    have h : (F.P.filter fun r => r ∈ s) = s := by
      ext r; simp [and_iff_right_of_imp (show r ∈ s → r ∈ F.P from fun hr => hs hr)]
    rw [h]
    exact (sum_le_sum (g := fun _ => 2*Y) (fun r _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu)).trans
        (le_of_eq (by simp [s,mul_comm]))
  · calc
      _ ≤ ∑ _ ∈ F.P.filter (fun r => r ∉ s), 4*σ*Y := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hp,hn⟩ := mem_filter.mp hr
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem total_upper (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) (U : Finset α) :
    ∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ) ≤
      (2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N) * F.N^2 +
        2 * F.J₀ * σ * Y * F.N^3 := by
  let good := fun z : Pt α => F.reached z.2 F.initial (σ * F.N) z.1
  have hY0 : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  rw [← sum_filter_add_sum_filter_not (U ×ˢ F.P) good]
  apply add_le_add _ (rare_pairs F he hs hY hσ _ (fun z hz => (mem_filter.mp hz).2))
  calc
    _ ≤ ∑ _ ∈ (U ×ˢ F.P).filter good, F.N^2 := by
      apply sum_le_sum
      intro z _
      have h : (pairs F.pos E z).card ≤ F.P.card^2 := by
        rw [pairs,offDiag_card,sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (adj_bound F.pos he.1 _) (adj_bound F.pos he.1 _))
      unfold P at h
      unfold N Frame.N
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, seeds_sum F]
      exact mul_le_mul_of_nonneg_right (seeds_upper F hY0 hu hσ) (sq_nonneg _)

/-- The labels from which one may start at at least 4σY vertices.
The loss t³/4 is measured against the current, already pruned, graph. -/
theorem many_starts (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hY0 : 0 < Y)
    (hN : 0 < F.N) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hU : t*Y ≤ U.card)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N^2 ≤ (row E W u).card)
    (hsmall : 24 * (1 + F.J₀) * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N) :
    (t^3/4)*F.N ≤ ((available F U σ Y).card : ℝ) := by
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  have hlo := total_lower F.pos he.1 hN hU hu ht W hdeg
  have hhi := total_upper F he hs hY hσ U
  have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Y * F.N^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * F.N^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Y * F.N^2 by positivity)
  have hh : 0 ≤ (F.J₀:ℝ) * σ * Y * F.N^3 := by positivity
  change t^3 * Y * F.N^3 ≤ (∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ)) + 2*Y*F.N^2 at hlo
  have hh' : 0 ≤ σ * Y * F.N^3 := by positivity
  linarith only [hlo,hhi,h1,h2,hh,hh']

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Geometry
/-! # Comparison data before any central correction

All coefficients are in the original variable. The level, the central
correction and the graph will vary during the iteration. The comparison
geometry, the palette and the marked primes are fixed.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- A comparison at the original level and a branch with one extra prime
dilation. The branch records only the positive-degree coefficients. Its
constant may be changed on composing integral horizontal translations. -/
structure Geometry (α ι : Type*) where
  pos : Frame α
  base : ℝ
  limit : ℝ
  grow : ℝ → ℝ
  base_ge : 1/10 ≤ base
  grows : ∀ ⦃C⦄, 0 ≤ C → C ≤ grow C
  monotone : Monotone grow
  Comp : ℝ → Pt α → Pt α → Hor ι → Coeff → Prop
  degree : ∀ ⦃C u v c D⦄, Comp C u v c D → Degree pos.d D
  location : ∀ ⦃C u v c D⦄, Comp C u v c D → |pos.loc u - pos.loc v| ≤ C*pos.Q
  extend : ∀ ⦃C R u v c D⦄, Comp C u v c D → C ≤ R → Comp R u v c D
  reverse : ∀ ⦃C u v c D⦄, Comp C u v c D → Comp C v u (-c) (-D)
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Coeff → Prop
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  J : ℕ
  J₀ : ℕ
  colors : ∀ ⦃C u v a c D⦄, C ≤ limit → Branch C u v a c D → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B →
    Branch C u v a.2 (c-e) (shift v.2 D - shift u.2 B)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x,p) (y,q) c D → Comp C (x',p) (y',q) e B →
    Comp C (x,r) (x',s) f A →
    Branch C (y,r) (y',s) p (f-c+e) (shift q A - shift s D + shift r B)
  descend : ∀ ⦃C u v a b c A B⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c A → Branch C u v b c B →
    ∃ e D, Comp (grow C) u v e D ∧
      ∀ i : ℕ, 0 < i → i ≤ pos.d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i

/-- The one-time exclusion of horizontal coincidences. Paths are at
the original level, with no reference to any future lifting primes. -/
structure Separation {α ι : Type*} (F : Geometry α ι) where
  bad : α → Finset ℕ
  Path : ℕ → α → α → ℕ → ℕ → Coeff → Prop
  one : ∀ ⦃x y p q r c A⦄, p ∈ F.pos.P → q ∈ F.pos.P → r ∈ F.pos.P →
    F.Comp F.limit (x,p) (y,q) c A → Path 1 x y (q*r) (p*r) (shift r A)
  append : ∀ ⦃n x y z a b d A B⦄, n ≤ 2 → Path n x y a b A → Path 1 y z b d B →
    Path (n+1) x z a d (A+B)
  unique : ∀ ⦃n x y p q b A B⦄, n ≤ 3 → p ∈ F.pos.P → q ∈ F.pos.P →
    p ∉ bad x → q ∉ bad x → Path 1 x y (p*q) b A → Path n x y (p*q) b B →
    ∀ i : ℕ, 0 < i → i ≤ F.pos.d → A i = B i

namespace Geometry
variable {α ι : Type*} (F : Geometry α ι)

/-- Graph input in the original coordinates. -/
def Respects (E : Edges α) : Prop :=
  F.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c A, F.Comp F.base (x,p) (y,q) c A

/-- The physical, unscaled congruence on every retained edge. -/
def Corrects (E : Edges α) (m : ℕ) (τ : α → Coeff) : Prop :=
  (∀ x, Degree F.pos.d (τ x)) ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
    ∀ ⦃c A⦄, F.Comp F.base (x,p) (y,q) c A →
      Level F.pos.d m (A + shift q (τ x) - shift p (τ y))

end Geometry
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Normal
/-! # Transport of the comparison geometry to a corrected level

No lifting prime needs to be fresh. Even when a branch label divides
the old level, the two different labels in descent are relatively prime
to each other and Bézout recovers divisibility by the whole old level.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {m r s d : ℕ} {A B D : Coeff}

theorem Level.of_coprime_scales (h : Level d m (shift r D))
    (k : Level d m (shift s D)) (hcop : Nat.Coprime r s) : Level d m D := by
  intro i hi hd
  obtain ⟨x,hx⟩ := h i hi hd
  obtain ⟨y,hy⟩ := k i hi hd
  let a := (r^i).gcdA (s^i)
  let b := (r^i).gcdB (s^i)
  have hbez : (r:ℤ)^i * a + (s:ℤ)^i * b = 1 := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
      (hcop.pow i i).gcd_eq_one, Int.natCast_one]
  refine ⟨a*x+b*y,?_⟩
  simp only [shift] at hx hy
  linear_combination a * hx + b * hy - D i * hbez

/-- B is the nonconstant part in the variable mt of a physical correction A. -/
def Normal (d m : ℕ) (A B : Coeff) : Prop :=
  Degree d B ∧ ∀ i, 0 < i → i ≤ d → A i = (m:ℤ)^i * B i

lemma Level.normal (h : Level d m A) : ∃ B, Normal d m A B := by
  choose f hf using fun i : ℕ => show ∃ b : ℤ,
      (0 < i → i ≤ d → A i = (m:ℤ)^i * b) ∧ (d < i → b = 0) from by
    by_cases hi : 0 < i ∧ i ≤ d
    · obtain ⟨b,hb⟩ := h i hi.1 hi.2
      exact ⟨b,fun _ _ => hb,fun hd => (not_lt.mpr hi.2 hd).elim⟩
    exact ⟨0,fun h₁ h₂ => (hi ⟨h₁,h₂⟩).elim,fun _ => rfl⟩
  exact ⟨f,fun i => (hf i).2,fun i => (hf i).1⟩

lemma Normal.level (h : Normal d m A B) : Level d m A :=
  fun i hi hd => ⟨B i,h.2 i hi hd⟩

namespace Geometry

variable {α ι : Type*} (F : Geometry α ι) (m : ℕ) (τ : α → Coeff)

def At (C : ℝ) (u v : Pt α) (c : Hor ι) (B : Coeff) : Prop :=
  ∃ A, F.Comp C u v c A ∧ Normal F.pos.d m (A + shift v.2 (τ u.1) - shift u.2 (τ v.1)) B

def Via (C : ℝ) (u v : Pt α) (a : ℕ) (c : Hor ι) : Prop :=
  ∃ D, F.Branch C u v a c D ∧
    Level F.pos.d m (D + shift (v.2*a) (τ u.1) - shift (u.2*a) (τ v.1))

variable {m τ F} {C : ℝ} {u v w : Pt α} {c e f : Hor ι}

lemma At.reverse (h : F.At m τ C u v c B) : F.At m τ C v u (-c) (-B) := by
  obtain ⟨A,hA,hB⟩ := h
  refine ⟨-A,F.reverse hA,fun i hi => by simp [hB.1 i hi],?_⟩
  intro i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  have h := hB.2 i hi hd
  simp only [Pi.sub_apply,Pi.add_apply] at h
  linear_combination -h

lemma At.two (hC : C ≤ F.limit) (hu : u.2 ∈ F.pos.P) (hv : v.2 ∈ F.pos.P)
    (hw : w.2 ∈ F.pos.P) (h : F.At m τ C u w c A) (k : F.At m τ C v w e B) :
    F.Via m τ C u v w.2 (c-e) := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  refine ⟨_,F.two hC hu hv hw hD hL,?_⟩
  convert (hA.level.scale v.2).sub (hB.level.scale u.2) using 1
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow]
  ring

lemma At.three {x x' y y' : α} {p q r s : ℕ} (hC : C ≤ F.limit)
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P) (hs : s ∈ F.pos.P)
    (h : F.At m τ C (x,p) (y,q) c D) (k : F.At m τ C (x',p) (y',q) e B)
    (l : F.At m τ C (x,r) (x',s) f A) :
    F.Via m τ C (y,r) (y',s) p (f-c+e) := by
  obtain ⟨D',hD,h₁⟩ := h
  obtain ⟨B',hB,h₂⟩ := k
  obtain ⟨A',hA,h₃⟩ := l
  refine ⟨_,F.three hC hp hq hr hs hD hB hA,?_⟩
  convert ((h₃.level.scale q).sub (h₁.level.scale s)).add (h₂.level.scale r) using 1
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow]
  ring

lemma Via.descend {a b : ℕ} (hC : C ≤ F.limit)
    (ha : a ∈ F.pos.P) (hb : b ∈ F.pos.P) (hne : a ≠ b)
    (h : F.Via m τ C u v a c) (k : F.Via m τ C u v b c) :
    ∃ e D, F.At m τ (F.grow C) u v e D := by
  obtain ⟨A,hA,h₁⟩ := h
  obtain ⟨B,hB,h₂⟩ := k
  obtain ⟨e,D,hD,he⟩ := F.descend hC ha hb hne hA hB
  suffices hl : Level F.pos.d m (D + shift v.2 (τ u.1) - shift u.2 (τ v.1)) by
    obtain ⟨D',hD'⟩ := hl.normal
    exact ⟨e,D',D,hD,hD'⟩
  apply Level.of_coprime_scales (r := a) (s := b) _ _
    ((Nat.coprime_primes (F.pos.prime _ ha) (F.pos.prime _ hb)).mpr hne)
  · intro i hi hd
    convert h₁ i hi hd using 1
    simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow,(he i hi hd).1]
    ring
  intro i hi hd
  convert h₂ i hi hd using 1
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow,(he i hi hd).2]
  ring

end Geometry
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Transport
/-! # Uniformity of path uniqueness in the level and the correction -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι}

def Geometry.system (F : Geometry α ι) (m : ℕ) (τ : α → Coeff) : Scheme α ι where
  pos := F.pos
  base := F.base
  limit := F.limit
  grow := F.grow
  base_ge := F.base_ge
  grows := F.grows
  monotone := F.monotone
  Comp := F.At m τ
  degree := fun {_ _ _ _ _} h => h.choose_spec.2.1
  location := fun {_ _ _ _ _} h => F.location h.choose_spec.1
  extend := by
    rintro _ _ _ _ _ _ ⟨D,hD,h⟩ hle
    exact ⟨D,F.extend hD hle,h⟩
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := F.Via m τ
  palette := F.palette
  J := F.J
  J₀ := F.J₀
  colors := fun {_ _ _ _ _} hC h => F.colors hC h.choose_spec.1
  color_cap := F.color_cap
  initial_cap := F.initial_cap
  two := fun {_ _ _ _ _ _ _ _} hC hu hv hw h k => Geometry.At.two hC hu hv hw h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hC hp hq hr hs h k l => Geometry.At.three hC hp hq hr hs h k l
  descend := fun {_ _ _ _ _ _} hC ha hb hne h k => Geometry.Via.descend hC ha hb hne h k

namespace Separation
variable (S : Separation F) {m : ℕ} {τ : α → Coeff}

/-- The physical coordinates are recovered by adding the two endpoint
corrections. At internal vertices these cancel exactly. -/
def Route (m : ℕ) (τ : α → Coeff) (n : ℕ) (x y : α) (a b : ℕ) (B : Coeff) : Prop :=
  ∃ A, S.Path n x y a b A ∧ ∀ i, 0 < i → i ≤ F.pos.d →
    (A + shift a (τ x) - shift b (τ y)) i = (m:ℤ)^i * B i

lemma one_route {x y : α} {p q r : ℕ} {c : Hor ι} {B : Coeff}
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P)
    (h : F.At m τ F.limit (x,p) (y,q) c B) :
    S.Route m τ 1 x y (q*r) (p*r) (shift r B) := by
  obtain ⟨A,hA,hB⟩ := h
  refine ⟨_,S.one hp hq hr hA,?_⟩
  intro i hi hd
  have he := hB.2 i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow] at he ⊢
  linear_combination (r:ℤ)^i * he

lemma append_route {n a b d : ℕ} {x y z : α} {A B : Coeff} (hn : n ≤ 2)
    (h : S.Route m τ n x y a b A) (k : S.Route m τ 1 y z b d B) :
    S.Route m τ (n+1) x z a d (A+B) := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  refine ⟨_,S.append hn hD hL,?_⟩
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

lemma unique_route {n p q b : ℕ} {x y : α} {A B : Coeff}
    (hm : 0 < m) (hn : n ≤ 3) (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P)
    (hxp : p ∉ S.bad x) (hxq : q ∉ S.bad x)
    (h : S.Route m τ 1 x y (p*q) b A) (k : S.Route m τ n x y (p*q) b B) :
    ∀ i, 0 < i → i ≤ F.pos.d → A i = B i := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,S.unique hn hp hq hxp hxq hD hL i hi hd] at h₁
  exact mul_left_cancel₀ (show (m:ℤ)^i ≠ 0 by positivity) (h₁.symm.trans h₂)

/-- The same forbidden sets serve at all levels. -/
def marks (m : ℕ) (hm : 0 < m) (τ : α → Coeff) : Marked (F.system m τ) where
  bad := S.bad
  Path := S.Route m τ
  one := fun {_ _ _ _ _ _ _} hp hq hr h => S.one_route hp hq hr h
  append := fun {_ _ _ _ _ _ _ _ _} hn h k => S.append_route hn h k
  unique := fun {_ _ _ _ _ _ _ _} hn hp hq hxp hxq h k => S.unique_route hm hn hp hq hxp hxq h k

end Separation
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Group
/-! # Two-step multiplication in the comparison coordinates -/

noncomputable section
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift
variable {ι : Type*}

def vec (c : Hor ι) : ι → ℝ := fun i => c i

@[simp] lemma vec_add (a b : Hor ι) : vec (a+b) = vec a + vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_sub (a b : Hor ι) : vec (a-b) = vec a - vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_neg (a : Hor ι) : vec (-a) = -vec a := by
  funext i
  simp [vec]

variable [Fintype ι]
variable {B : Bracket ι} {a b c : Hor ι} {x y z e f : ι → ℝ} {u v w A D g j : ℝ}

def lattice (B : Bracket ι) (a b : Hor ι) : ℤ := ∑ j, (∑ i, B.M i j * a i) * b j

lemma lattice_real (B : Bracket ι) (a b : Hor ι) :
    (lattice B a b:ℝ) = B.apply (vec a) (vec b) := by
  simp [lattice,vec,Bracket.apply]

lemma negL (B : Bracket ι) (x y : ι → ℝ) : B.apply (-x) y = - B.apply x y := by
  simpa using B.smul_left (-1) x y

lemma negR (B : Bracket ι) (x y : ι → ℝ) : B.apply x (-y) = - B.apply x y := by
  simpa using B.smul_right (-1) x y

lemma subL (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply (x-y) z = B.apply x z - B.apply y z := by
  simp only [sub_eq_add_neg,B.add_left,negL]

lemma subR (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply x (y-z) = B.apply x y - B.apply x z := by
  simp only [sub_eq_add_neg,B.add_right,negR]

/-- The equality (x,u) = (e,g)(y,v)(a,A) pointwise. -/
structure Match (B : Bracket ι) (x y : ι → ℝ) (u v : ℝ) (a : Hor ι) (A : ℝ)
    (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : x = e + y + vec a
  central : u-v = A + g + B.apply e y + B.apply (e+y) (vec a)

namespace Match

lemma reverse (h : Match B x y u v a A e g) : Match B y x v u (-a) (-A) (-e) (-g) := by
  constructor
  · rw [h.horiz,vec_neg]
    abel
  rw [h.horiz, vec_neg]
  simp only [B.add_left,B.add_right,negL,negR,B.self]
  have hh := h.central
  rw [B.add_left] at hh
  linarith

lemma chain (h : Match B x y u v a A e g) (k : Match B y z v w b D f j) :
    Match B x z u w (a+b) (A+D+lattice B b a) (e+f) (g+j+B.apply e f) := by
  constructor
  · rw [h.horiz,k.horiz,vec_add]
    abel
  have hh := h.central
  have hk := k.central
  rw [k.horiz] at hh
  simp only [lattice_real,vec_add,B.add_left,B.add_right] at hh hk ⊢
  linarith

lemma same (h : Match B x y u v a A e g) (k : Match B x y u v a D f j) :
    e = f ∧ A-D = j-g := by
  have he := add_right_cancel (add_right_cancel (h.horiz.symm.trans k.horiz))
  subst f
  exact ⟨rfl,by linarith [h.central,k.central]⟩

/-- The horizontal discrepancy enters through the commutator evaluated
at the source. Its remaining terms have bounded size or are integral. -/
lemma difference (h : Match B x y u v a A e g) (k : Match B x y u v b D f j) :
    2 * B.apply x (vec (a-b)) + (A-D+lattice B a b) = j-g+B.apply e f := by
  have hf : f = e + vec a - vec b := by
    have hxy := h.horiz.symm.trans k.horiz
    calc
      f = (f + y + vec b) - y - vec b := by abel
      _ = _ := by rw [← hxy]; abel
  have hh := h.central
  have hk := k.central
  rw [hf] at hk
  rw [h.horiz,hf]
  simp only [lattice_real,vec_sub,B.add_left,B.add_right,subL,subR,B.self] at hh hk ⊢
  rw [B.flip (vec a) y,B.flip (vec b) y] at hk
  linarith

end Match
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Bound
/-! # Quantitative two-step composition on polynomially growing windows

Horizontal errors have weight one and central errors weight two. Thus
composition increases only the bound and keeps the growth exponent fixed.
-/

noncomputable section
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

def blend (K C : ℝ) := 2*C + K*C^2

def bump (K C : ℝ) := blend K (C^3)

variable {K C M R S T : ℝ}

lemma blend_ge (hk : 0 ≤ K) (_hc : 0 ≤ C) : 2*C ≤ blend K C :=
  le_add_of_nonneg_right (by positivity)

lemma blend_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : blend K C ≤ blend K M := by
  unfold blend
  gcongr

lemma bump_ge (hk : 0 ≤ K) (hc : 1 ≤ C) : C ≤ bump K C := by
  have hc' := zero_le_one.trans hc
  have hh : C ≤ C^3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
  exact hh.trans ((by linarith : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))

lemma bump_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : bump K C ≤ bump K M :=
  blend_mono hk (by positivity) (pow_le_pow_left₀ hc hle 3)

variable {ι : Type*}

structure Local (C R : ℝ) (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : ∀ i, |e i| ≤ C*R
  central : |g| ≤ C*R^2

variable {e f : ι → ℝ} {g j : ℝ}

lemma Local.reverse (h : Local C R e g) : Local C R (-e) (-g) :=
  ⟨fun i => by simpa using h.horiz i,by simpa using h.central⟩

lemma Local.mono (h : Local C R e g) (hr : 0 ≤ R) (hle : C ≤ M) : Local M R e g :=
  ⟨fun i => (h.horiz i).trans (by gcongr),h.central.trans (by gcongr)⟩

lemma Local.resize (h : Local C S e g) (hc : 1 ≤ C)
    (hs : 0 ≤ S) (hr : 0 ≤ R) (hle : S ≤ C*R) : Local (C^3) R e g := by
  have hc' := zero_le_one.trans hc
  constructor
  · intro i
    exact (h.horiz i).trans ((mul_le_mul_of_nonneg_left hle hc').trans
      (by rw [← mul_assoc,← sq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) hr))
  exact h.central.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle 2) hc').trans
    (le_of_eq (by ring)))

variable [Fintype ι] {B : Bracket ι} {D : ℝ}

def cost (ι : Type*) [Fintype ι] (D : ℝ) := (Fintype.card ι:ℝ)^2 * D

lemma cost_nonneg (hD : 0 ≤ D) : 0 ≤ cost ι D := by unfold cost; positivity

lemma Local.chain (hB : B.Bounded D) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (h : Local C R e g) (k : Local C R f j) :
    Local (blend (cost ι D) C) R (e+f) (g+j+B.apply e f) := by
  have hh := hB.eval (mul_nonneg hc hr) h.horiz k.horiz
  constructor
  · intro i
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (h.horiz i) (k.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (blend_ge (cost_nonneg hB.nonneg) hc) hr
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h.central k.central)) hh).trans
  unfold blend cost
  exact le_of_eq (by ring)

structure Controlled (B : Bracket ι) (C R S : ℝ) (x y : ι → ℝ) (u v : ℝ)
    (a : Hor ι) (A : ℝ) : Prop where
  base : 1 ≤ C
  left : 1 ≤ R
  right : 1 ≤ S
  lr : S ≤ C*R
  rl : R ≤ C*S
  rep : ∃ e g, Match B x y u v a A e g ∧ Local C R e g ∧ Local C S e g

namespace Controlled
variable {x y z : ι → ℝ} {u v w A L : ℝ} {a b : Hor ι}

lemma mono (h : Controlled B C R S x y u v a A) (hle : C ≤ M) :
    Controlled B M R S x y u v a A := by
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base.trans hle,h.left,h.right,h.lr.trans (by gcongr),h.rl.trans (by gcongr),
    e,g,ha,hb.mono hr hle,hc.mono hs hle⟩

lemma reverse (h : Controlled B C R S x y u v a A) :
    Controlled B C S R y x v u (-a) (-A) := by
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base,h.right,h.left,h.rl,h.lr,-e,-g,ha.reverse,hc.reverse,hb.reverse⟩

lemma chain (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C S T y z v w b L) :
    Controlled B (bump (cost ι D) C) R T x z u w (a+b) (A+L+lattice B b a) := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  have ht := zero_le_one.trans k.right
  have hk : 0 ≤ cost ι D := cost_nonneg hB.nonneg
  have hpow : C^2 ≤ C^3 := pow_le_pow_right₀ h.base (by decide)
  have hle : C^2 ≤ bump (cost ι D) C := hpow.trans
    ((by linarith [pow_nonneg hc 3] : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))
  have h₁ : C ≤ C^3 := by simpa using pow_le_pow_right₀ h.base (by decide : 1 ≤ 3)
  obtain ⟨e,g,he,her,hes⟩ := h.rep
  obtain ⟨f,j,hf,hfs,hft⟩ := k.rep
  refine ⟨h.base.trans (bump_ge hk h.base),h.left,k.right,?_,?_,
    _,_,he.chain hf,Local.chain hB (by positivity) hr (her.mono hr h₁)
      (hfs.resize h.base hs hr h.lr),
    Local.chain hB (by positivity) ht (hes.resize h.base hs ht k.rl) (hft.mono ht h₁)⟩
  · apply k.lr.trans
    apply (mul_le_mul_of_nonneg_left h.lr hc).trans
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hle hr
  apply h.rl.trans
  apply (mul_le_mul_of_nonneg_left k.rl hc).trans
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right hle ht

lemma same (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v a L) :
    |A-L| ≤ 2*C*R^2 := by
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  rw [(he.same hf).2,mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add hfr.central her.central)

lemma difference (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v b L) {Z : ℝ} (hle : R ≤ Z) :
    (∀ i, |vec (a-b) i| ≤ 2*C*Z) ∧
    |2 * B.apply x (vec (a-b)) + (A-L+lattice B a b)| ≤ blend (cost ι D) C*Z^2 := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  constructor
  · have hv : vec (a-b) = f-e := by
      rw [vec_sub]
      have heq := he.horiz.symm.trans hf.horiz
      calc
        _ = ((e + y + vec a) - y - e) - vec b := by abel
        _ = _ := by rw [heq]; abel
    intro i
    rw [hv,Pi.sub_apply]
    refine (abs_sub _ _).trans ((add_le_add (hfr.horiz i) (her.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [he.difference hf]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_sub _ _).trans (add_le_add hfr.central her.central))
    (hB.eval (mul_nonneg hc hr) her.horiz hfr.horiz)).trans
    ((le_of_eq (by unfold blend cost; ring :
      C*R^2 + C*R^2 + (Fintype.card ι:ℝ)^2 * D * (C*R)^2 =
        blend (cost ι D) C * R^2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle 2)
        ((by positivity : 0 ≤ 2*C).trans (blend_ge (cost_nonneg hB.nonneg) hc))))

end Controlled
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Charts
/-! # Fixed horizontal and central coordinates -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

lemma eval_add (d : ℕ) (A B : Coeff) (t : ℝ) :
    rightEval d (A+B) t = rightEval d A t + rightEval d B t := by
  simp [rightEval,coeffEval,add_mul,sum_add_distrib]

lemma eval_neg (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (-A) t = -rightEval d A t := by
  simp [rightEval,coeffEval]

lemma eval_shift (d a : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) t = rightEval d A (a*t) := by
  simp only [rightEval,coeffEval,shift,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Coordinates before the central corrections. The parameter H in the
auxiliary frame is unused. The physical window has radius h. -/
structure Charts (α ι : Type*) [Fintype ι] where
  pos : Frame α
  h : ℝ
  hpos : 0 < h
  B : Bracket ι
  D : ℝ
  hB : B.Bounded D
  v : α → ℕ → ι → ℝ
  z : α → ℕ → ℝ

namespace Charts
variable (G : Charts α ι)

abbrev d := G.pos.d
abbrev n := G.d + 1
abbrev X := G.pos.X
abbrev Q := G.pos.Q
abbrev P := G.pos.P
abbrev K := cost ι G.D

lemma kpos : 0 ≤ G.K := cost_nonneg G.hB.nonneg

def weight (x : α) (t : ℝ) := (1 + |t/G.h - G.X x|)^G.n

lemma weight_ge (x : α) (t : ℝ) : 1 ≤ G.weight x t :=
  one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

lemma weight_center (x : α) : G.weight x (G.h * G.X x) = 1 := by
  simp [weight,mul_div_cancel_left₀ _ G.hpos.ne']

def jump (C : ℝ) := bump G.K (max 1 C)
def radius (C : ℝ) := G.jump (G.jump C)
def grow (C : ℝ) := 2*G.radius C

lemma jump_ge (C : ℝ) : max 1 C ≤ G.jump C := bump_ge G.kpos (le_max_left _ _)
lemma jump_large (C : ℝ) : C ≤ G.jump C := (le_max_right _ _).trans (G.jump_ge C)
lemma jump_mono : Monotone G.jump := fun _ _ h =>
  bump_mono G.kpos (zero_le_one.trans (le_max_left _ _)) (max_le_max_left _ h)
lemma radius_ge (C : ℝ) : 1 ≤ G.radius C := (le_max_left _ _).trans (G.jump_ge _)
lemma radius_large (C : ℝ) : C ≤ G.radius C := (G.jump_large C).trans (G.jump_large _)
lemma radius_mono : Monotone G.radius := G.jump_mono.comp G.jump_mono
lemma grow_ge (C : ℝ) : G.radius C ≤ G.grow C := by unfold grow; linarith [G.radius_ge C]
lemma grow_mono : Monotone G.grow := fun _ _ h =>
  mul_le_mul_of_nonneg_left (G.radius_mono h) (by norm_num)

/-- A composed right polynomial may have acquired an integral constant
through the alternating product of two horizontal right translations. -/
def Compare (C : ℝ) (x y : α) (a b : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x (a*t)) (G.weight y (b*t))
    (vectorEval G.d (G.v x) (a*t)) (vectorEval G.d (G.v y) (b*t))
    (coeffEval G.d (G.z x) (a*t)) (coeffEval G.d (G.z y) (b*t))
    c (rightEval G.d A t + k)

namespace Compare
variable {G} {C M : ℝ} {x y z : α} {a b r : ℕ} {c e : Hor ι} {A L : Coeff}

lemma mono (h : G.Compare C x y a b c A) (hle : C ≤ M) : G.Compare M x y a b c A := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun t => (hk t).mono hle⟩

lemma reverse (h : G.Compare C x y a b c A) : G.Compare C y x b a (-c) (-A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,fun t => ?_⟩
  simpa only [eval_neg,Int.cast_neg,neg_add] using (hk t).reverse

lemma dilate (h : G.Compare C x y a b c A) (r : ℕ) :
    G.Compare C x y (a*r) (b*r) c (shift r A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t => ?_⟩
  simpa only [eval_shift,Nat.cast_mul,mul_assoc] using hk (r*t)

lemma chain (h : G.Compare C x y a b c A) (k : G.Compare C y z b r e L) :
    G.Compare (G.jump C) x z a r (c+e) (A+L) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j+lattice G.B e c,fun t => ?_⟩
  have h' := Controlled.chain G.hB ((hi t).mono (le_max_right 1 C))
    ((hj t).mono (le_max_right 1 C))
  rw [eval_add,Int.cast_add,Int.cast_add,
    show rightEval G.d A t + rightEval G.d L t +
        (i + (j:ℝ) + lattice G.B e c) =
      rightEval G.d A t + i + (rightEval G.d L t + j) + lattice G.B e c by ring]
  exact h'

end Compare
end Charts

def digits (C : ℝ) := ⌈C+1⌉₊
def paletteSize (ι : Type*) [Fintype ι] (C : ℝ) := (2 * digits C + 1)^Fintype.card ι

def box (C : ℝ) (v : ι → ℝ) : Finset (Hor ι) := by
  classical
  exact Fintype.piFinset fun i => Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)

lemma box_card (C : ℝ) (v : ι → ℝ) : (box C v).card = paletteSize ι C := by
  classical
  have hi (i : ι) :
      (Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)).card = 2*digits C + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [box,Fintype.card_piFinset,hi,prod_const,card_univ,paletteSize]

lemma palette_mono {C R : ℝ} (h : C ≤ R) : paletteSize ι C ≤ paletteSize ι R := by
  unfold paletteSize
  have hd : digits C ≤ digits R := Nat.ceil_mono (by linarith)
  gcongr

lemma mem_box {C : ℝ} {v : ι → ℝ} {c : Hor ι} (h : ∀ i, |v i - c i| ≤ C) : c ∈ box C v := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := abs_le.mp (h i)
  have hs : C+1 ≤ (digits C:ℝ) := Nat.le_ceil _
  have hi := Int.floor_le (v i)
  have hj := Int.lt_floor_add_one (v i)
  apply mem_Icc.mpr
  constructor
  · exact_mod_cast (show (⌊v i⌋:ℝ) - digits C ≤ c i by linarith)
  exact_mod_cast (show (c i:ℝ) ≤ (⌊v i⌋:ℝ) + digits C by linarith)

namespace Charts
variable (G : Charts α ι)

def Comp (C : ℝ) (u v : Pt α) (c : Hor ι) (A : Coeff) : Prop :=
  |G.pos.loc u - G.pos.loc v| ≤ C*G.Q ∧ Degree G.d A ∧
    G.Compare C u.1 v.1 v.2 u.2 c A

def Branch (C : ℝ) (u v : Pt α) (a : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  u.2 ∈ G.P ∧ v.2 ∈ G.P ∧ a ∈ G.P ∧ Degree G.d A ∧
    G.Compare (G.radius C) u.1 v.1 (v.2*a) (u.2*a) c A

def offset (u v : Pt α) :=
  vectorEval G.d (G.v u.1) (G.h * G.X u.1) -
    vectorEval G.d (G.v v.1) (u.2 * (G.h * G.X u.1 / v.2))

variable {G} {u v : Pt α} {C : ℝ} {a : ℕ} {c : Hor ι} {A : Coeff}

lemma Branch.test (h : G.Branch C u v a c A) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B (G.radius C)
      (G.weight u.1 (v.2*t)) (G.weight v.1 (u.2*t))
      (vectorEval G.d (G.v u.1) (v.2*t)) (vectorEval G.d (G.v v.1) (u.2*t))
      (coeffEval G.d (G.z u.1) (v.2*t)) (coeffEval G.d (G.z v.1) (u.2*t))
      c (rightEval G.d A (t/a) + k) := by
  obtain ⟨_,_,ha,_,k,hk⟩ := h
  have ha' : (a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ ha).ne_zero
  refine ⟨k,fun t => ?_⟩
  simpa only [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ ha'] using hk (t/a)

lemma Branch.color (h : G.Branch C u v a c A) : c ∈ box (G.radius C) (G.offset u v) := by
  have hp : (v.2:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ h.2.1).ne_zero
  obtain ⟨k,hk⟩ := h.test
  have hw := hk (G.h * G.X u.1 / v.2)
  rw [mul_div_cancel₀ _ hp,G.weight_center] at hw
  obtain ⟨e,g,he,hb,_⟩ := hw.rep
  apply mem_box
  intro i
  have hh := congrFun he.horiz i
  unfold offset
  simp only [Pi.add_apply,Pi.sub_apply,vec] at hh ⊢
  rw [hh,add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  simpa using hb.horiz i

end Charts

section
variable {A B : Coeff} {d : ℕ}

lemma Degree.shifted (h : Degree d A) (a : ℕ) : Degree d (shift a A) := by
  intro i hi
  simp [shift,h i hi]

lemma Degree.neg (h : Degree d A) : Degree d (-A) := by
  intro i hi
  simp [h i hi]

lemma Degree.add (h : Degree d A) (k : Degree d B) : Degree d (A+B) := by
  intro i hi
  simp [h i hi,k i hi]

lemma Degree.sub (h : Degree d A) (k : Degree d B) : Degree d (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

namespace Charts.Comp
variable {G : Charts α ι}
    {u v w : Pt α} {C M : ℝ} {c e f : Hor ι}

lemma mono (h : G.Comp C u v c A) (hle : C ≤ M) : G.Comp M u v c A :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle G.pos.Qpos.le),h.2.1,h.2.2.mono hle⟩

lemma reverse (h : G.Comp C u v c A) : G.Comp C v u (-c) (-A) :=
  ⟨(abs_sub_comm _ _).le.trans h.1,h.2.1.neg,h.2.2.reverse⟩

lemma two (hu : u.2 ∈ G.P) (hv : v.2 ∈ G.P) (hw : w.2 ∈ G.P)
    (h : G.Comp C u w c A) (k : G.Comp C v w e B) :
    G.Branch C u v w.2 (c-e) (shift v.2 A - shift u.2 B) := by
  refine ⟨hu,hv,hw,(h.2.1.shifted _).sub (k.2.1.shifted _),?_⟩
  have h₁ := h.2.2.dilate v.2
  have h₂ := (k.2.2.dilate u.2).reverse
  rw [Nat.mul_comm w.2 v.2] at h₁
  rw [Nat.mul_comm v.2 u.2,Nat.mul_comm w.2 u.2] at h₂
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact (h₁.chain h₂).mono (G.jump_large _)

lemma three {x x' y y' : α} {p q r s : ℕ} {D : Coeff}
    (hp : p ∈ G.P) (_hq : q ∈ G.P) (hr : r ∈ G.P) (hs : s ∈ G.P)
    (h : G.Comp C (x,p) (y,q) c D) (k : G.Comp C (x',p) (y',q) e B)
    (l : G.Comp C (x,r) (x',s) f A) :
    G.Branch C (y,r) (y',s) p (f-c+e) (shift q A - shift s D + shift r B) := by
  refine ⟨hr,hs,hp,((l.2.1.shifted _).sub (h.2.1.shifted _)).add (k.2.1.shifted _),?_⟩
  have h₁ := (h.2.2.dilate s).reverse
  have h₂ := l.2.2.dilate q
  have h₃ := k.2.2.dilate r
  dsimp only at h₁ h₂ h₃
  rw [Nat.mul_comm p s,Nat.mul_comm q s] at h₁
  rw [Nat.mul_comm q r,Nat.mul_comm p r] at h₃
  rw [sub_eq_neg_add,sub_eq_neg_add]
  exact (h₁.chain h₂).chain (h₃.mono (G.jump_large _))

end Charts.Comp
end
end Chowla.CentralLift
end
end

-- Chowla.PrimeTwist.Palette
/-! # A common integral form after deleting exceptional vertices -/

noncomputable section
open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι] {E : Edges α} {P : Finset ℕ} {S : Finset α}
  {Y T : ℝ}

private theorem palette_bound (ι : Type*) [Fintype ι] (k : ℕ) (ht : 2 ≤ T) :
    ((CentralLift.box (T^k) (0 : ι → ℝ)).card:ℝ) ≤ T^((k+3) * Fintype.card ι) := by
  rw [CentralLift.box_card,CentralLift.paletteSize,Nat.cast_pow,pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  have ht₁ : 1 ≤ T := by linarith
  have hk : 1 ≤ T^k := one_le_pow₀ ht₁
  have hh : (CentralLift.digits (T^k):ℝ) < T^k+1+1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h₃ : (8:ℝ) ≤ T^3 := by
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) ht 3)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_add]
  linarith only [hh,hk,mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hk)]

/-- Extract a single nonzero bounded form whose property holds simultaneously
on many vertices. Both the vertex fraction and the coefficient bound are
explicit powers of the same parameter. -/
theorem common_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (k : ℕ) (H : α → (ι → ℤ) → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m) :
    ∃ (U : Finset α) (m : ι → ℤ), U ⊆ S ∧
      Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card ∧
      m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ ∀ i ∈ U, H i m := by
  classical
  let f := fun i => ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m
  obtain ⟨V,hV,hsize,hf⟩ := many_of_supported hl hb ht hm f hs
  have hY : 0 < Y := by
    have hpos : 0 < Y * (P.card:ℝ)^2 := by
      by_contra! h
      obtain ⟨i,hi,_⟩ := hs ∅ (empty_subset _) (by simpa [countEdges] using h)
      exact notMem_empty _ hi
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  have ht₀ : 0 < T := by linarith
  have hV' : 0 < (V.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hsize) (by positivity)
  unfold f at hf
  choose! m hm₀ hmt hmH using hf
  let A := CentralLift.box (T^k) (0 : ι → ℝ)
  have ha : ∀ i ∈ V, m i ∈ A := by
    intro i hi
    exact CentralLift.mem_box (fun t => by simpa using hmt i hi t)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hV')
  have hc : A.card • (Y / T^(3 + (k+3) * Fintype.card ι)) ≤ (V.card:ℝ) := by
    rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),pow_add]
    calc
      _ ≤ T^((k+3) * Fintype.card ι) * (T^3 * (V.card:ℝ)) :=
        mul_le_mul (palette_bound ι k ht) hsize hY.le (by positivity)
      _ = _ := by ring
  obtain ⟨w,_,hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to ha ⟨_,ha i hi⟩ hc
  let U := V.filter fun i => m i = w
  have hu : Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hw
  have hu' : 0 < (U.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hu) (by positivity)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp hu')
  obtain ⟨hj',hw'⟩ := mem_filter.mp hj
  refine ⟨U,w,(filter_subset _ _).trans hV,hu,hw' ▸ hm₀ j hj',hw' ▸ hmt j hj',?_⟩
  intro l h
  obtain ⟨hl',he⟩ := mem_filter.mp h
  exact he ▸ hmH l hl'

end Chowla.PrimeTwist.Spectrum
end
