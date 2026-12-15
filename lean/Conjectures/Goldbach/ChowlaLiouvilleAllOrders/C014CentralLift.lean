import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C011Law

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.CentralLift.Congruence
/-! # Simultaneous central congruences at a lifting prime

A coefficient in this file is an integer in the variable Mt. The
constant term is unrestricted. Passing to Mp therefore asks precisely
for divisibility of the i-th coefficient by p^i in positive degrees.
-/

noncomputable section
namespace Chowla.CentralLift

abbrev Coeff := ℕ → ℤ

def shift (a : ℕ) (D : Coeff) : Coeff := fun i => (a : ℤ)^i * D i

def Level (d p : ℕ) (D : Coeff) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d → (p : ℤ)^i ∣ D i

def Degree (d : ℕ) (D : Coeff) : Prop := ∀ i, d < i → D i = 0

variable {p q r s d : ℕ} {A B D : Coeff}

lemma Level.add (h : Level d p A) (h' : Level d p B) : Level d p (A+B) :=
  fun i hi hd => dvd_add (h i hi hd) (h' i hi hd)

lemma Level.sub (h : Level d p A) (h' : Level d p B) : Level d p (A-B) :=
  fun i hi hd => dvd_sub (h i hi hd) (h' i hi hd)

lemma Level.scale (h : Level d p A) (r : ℕ) : Level d p (shift r A) :=
  fun i hi hd => dvd_mul_of_dvd_right (h i hi hd) _

lemma Level.cancel (h : Level d p (shift r A)) (hcop : Nat.Coprime r p) :
    Level d p A := by
  intro i hi hd
  obtain ⟨k,hk⟩ := h i hi hd
  change (r : ℤ)^i * A i = (p : ℤ)^i * k at hk
  let a := (r^i).gcdA (p^i)
  let b := (r^i).gcdB (p^i)
  have hbez : (r : ℤ)^i * a + (p : ℤ)^i * b = 1 := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
      (hcop.pow i i).gcd_eq_one, Int.natCast_one]
  refine ⟨a*k + b*A i, ?_⟩
  linear_combination a * hk - A i * hbez

/-- A single right correction for every admissible branch. Repeated labels
and even distinct comparisons at the same branch are allowed. -/
theorem simultaneous (d p : ℕ) (R : ℕ → Coeff → Prop)
    (hcop : ∀ r A, R r A → Nat.Coprime r p)
    (hcompat : ∀ r A, R r A → ∀ s B, R s B →
      Level d p (shift r B - shift s A)) :
    ∃ τ : Coeff, Degree d τ ∧ ∀ r A, R r A → Level d p (A + shift r τ) := by
  classical
  by_cases h : ∃ r A, R r A
  · obtain ⟨r,A,hA⟩ := h
    let inv (i : ℕ) := (r^i).gcdA (p^i)
    let τ : Coeff := fun i => if i ≤ d then -(inv i) * A i else 0
    have hτ : Level d p (A + shift r τ) := by
      intro i hi hd
      have hbez : (r : ℤ)^i * inv i + (p : ℤ)^i * (r^i).gcdB (p^i) = 1 := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
          ((hcop r A hA).pow i i).gcd_eq_one, Int.natCast_one]
      refine ⟨(r^i).gcdB (p^i) * A i, ?_⟩
      simp only [Pi.add_apply, shift, τ, ite_eq_left hd]
      linear_combination -A i * hbez
    refine ⟨τ,fun i hi => ite_eq_right (not_le.mpr hi),?_⟩
    intro s B hB
    apply Level.cancel (r := r) _ (hcop r A hA)
    have he : shift r (B + shift s τ) =
        (shift r B - shift s A) + shift s (A + shift r τ) := by
      funext i
      simp only [shift, Pi.add_apply, Pi.sub_apply]
      ring
    rw [he]
    exact (hcompat r A hA s B hB).add (hτ.scale s)
  · exact ⟨fun _ => 0,fun _ _ => rfl,fun r A hA => (h ⟨r,A,hA⟩).elim⟩

/-- The three-link comparison promotes a prescribed edge to the next level. -/
theorem correct_edge {k : ℕ} {τ σ : Coeff} (hcop : Nat.Coprime r k)
    (h : Level d k (shift r D - shift q A + shift p B))
    (hx : Level d k (A + shift r τ)) (hy : Level d k (B + shift r σ)) :
    Level d k (D + shift q τ - shift p σ) := by
  apply Level.cancel (r := r) _ hcop
  have he : shift r (D + shift q τ - shift p σ) =
      (shift r D - shift q A + shift p B) + shift q (A + shift r τ) -
        shift p (B + shift r σ) := by
    funext i
    simp only [shift, Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact (h.add (hx.scale q)).sub (hy.scale p)

end Chowla.CentralLift
end

-- Chowla.CentralLift.Basic
/-! # Local comparison data for a central lift

The scalar frame supplies positions and the prime band. The additional
relation records an integral horizontal constant and central coefficients
in the variable Mt. A branch is a composed path with one extra dilation.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

abbrev Hor (ι : Type*) := ι → ℤ

structure Scheme (α ι : Type*) where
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
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Prop
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  J : ℕ
  J₀ : ℕ
  colors : ∀ ⦃C u v a c⦄, C ≤ limit → Branch C u v a c → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B → Branch C u v a.2 (c-e)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x,p) (y,q) c D → Comp C (x',p) (y',q) e B →
    Comp C (x,r) (x',s) f A → Branch C (y,r) (y',s) p (f-c+e)
  descend : ∀ ⦃C u v a b c⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c → Branch C u v b c → ∃ e D, Comp (grow C) u v e D

namespace Scheme

variable {α ι : Type*} (G : Scheme α ι) {C R : ℝ} {u v : Pt α}

abbrev P := G.pos.P
abbrev Q := G.pos.Q
abbrev X := G.pos.X
abbrev N := G.pos.N
abbrev loc := G.pos.loc
abbrev weak := G.pos.weak
abbrev cutoff := G.pos.cutoff
abbrev threshold := G.pos.threshold
abbrev Small (C : ℝ) := C ≤ G.limit
abbrev outer (C : ℝ) := G.grow (G.grow C)
abbrev initial := G.grow G.base
abbrev occupancy := G.J * width G.limit

def D (C : ℝ) (u v : Pt α) : Prop := ∃ c A, G.Comp C u v c A

def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ G.P) ∧ ∀ u ∈ S, ∀ v ∈ S, G.D C u v

def Respects (E : Edges α) : Prop :=
  G.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y → G.D G.base (x,p) (y,q)

lemma labelling {E : Edges α} (h : G.Respects E) : Labelling E G.P := G.pos.labelling h.1

lemma D_loc (h : G.D C u v) : |G.loc u - G.loc v| ≤ C*G.Q := by
  obtain ⟨_,_,h⟩ := h
  exact G.location h

lemma symm (h : G.D C u v) : G.D C v u := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.reverse h⟩

lemma D_mono (h : G.D C u v) (hle : C ≤ R) : G.D R u v := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.extend h hle⟩

lemma cluster_mono {S T : Finset (Pt α)} (h : G.Cluster C S) (ht : T ⊆ S) :
    G.Cluster C T := ⟨fun z hz => h.1 z (ht hz),fun _ hu _ hv => h.2 _ (ht hu) _ (ht hv)⟩

lemma thin_cluster {S : Finset (Pt α)} (hc : G.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · intro p
    simp
  exact G.pos.thin_loc S (G.loc z) hc.1 fun u hu => G.D_loc (hc.2 u hu z hz)

lemma le_grow (hC : 0 ≤ C) : C ≤ G.grow C := G.grows hC
lemma grow_nonneg (hC : 0 ≤ C) : 0 ≤ G.grow C := hC.trans (G.grows hC)
lemma le_outer (hC : 0 ≤ C) : C ≤ G.outer C := (G.grows hC).trans (G.grows (G.grow_nonneg hC))
lemma outer_mono (h : C ≤ R) : G.outer C ≤ G.outer R := G.monotone (G.monotone h)
lemma small_mono (h : C ≤ R) (hs : G.Small R) : G.Small C := h.trans hs

variable [Fintype α]
abbrev pool := G.pos.pool
abbrev window := G.pos.window

end Scheme
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Comparison
/-! # Many common neighbours and the exceptional-label bound -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ} {u v : Pt α} {p : ℕ}

def branches (C : ℝ) (u v : Pt α) := F.P.filter fun a => ∃ c, F.Branch C u v a c

/-- If descent fails, distinct dilations have disjoint sets of colours. -/
theorem branch_cap (hs : F.Small C) (h : ¬F.D (F.grow C) u v) :
    (F.branches C u v).card ≤ F.J := by
  let f (a : ℕ) := if h : ∃ c, F.Branch C u v a c then h.choose else (0 : Hor ι)
  have hf (a) (ha : a ∈ F.branches C u v) : F.Branch C u v a (f a) := by
    have hh := (mem_filter.mp ha).2
    unfold f
    rw [dite_eq_left hh]
    exact hh.choose_spec
  apply le_trans _ (F.color_cap hs u v)
  refine card_le_card_of_injOn f (fun a ha => F.colors hs (hf a ha)) ?_
  intro a ha b hb he
  by_contra hne
  have he' := hf a ha
  rw [he] at he'
  exact h (F.descend hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne he' (hf b hb))

/-- More than J times the local occupancy gives a descended comparison. -/
theorem common (hs : F.Small C) (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P)
    {S : Finset (Pt α)} (hsize : F.occupancy < S.card)
    (hp : ∀ a ∈ S, a.2 ∈ F.P) (ha : ∀ a ∈ S, F.D C u a) (hb : ∀ a ∈ S, F.D C v a) :
    F.D (F.grow C) u v := by
  by_contra hbad
  have hmap (a : Pt α) (h : a ∈ S) : a.2 ∈ F.branches C u v := by
    obtain ⟨c,A,hA⟩ := ha a h
    obtain ⟨e,B,hB⟩ := hb a h
    exact mem_filter.mpr ⟨hp _ h,_,F.two hs hu hv (hp _ h) hA hB⟩
  have hl := F.pos.thin_loc S (F.loc u) hp (fun a h => F.D_loc (F.symm (ha a h)))
  apply hsize.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width C)
    (fun r _ => hl r)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (F.branch_cap hs hbad) (width_mono hs)

theorem between [DecidableEq α] {S T : Finset (Pt α)} (hs : F.Small C)
    (hS : F.Cluster C S) (hT : F.Cluster C T) (h : F.occupancy < (S ∩ T).card)
    (hu : u ∈ S) (hv : v ∈ T) : F.D (F.grow C) u v :=
  F.common hs (hS.1 _ hu) (hT.1 _ hv) h
    (fun a ha => hS.1 a (mem_inter.mp ha).1)
    (fun a ha => hS.2 _ hu a (mem_inter.mp ha).1)
    (fun a ha => hT.2 _ hv a (mem_inter.mp ha).2)

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x,p) (u.1,q) ∧
      F.D C (x',p) (v.1,q) ∧ F.D C (x,u.2) (x',v.2)

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6*C)*F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x,u.2) - F.loc (y,v.2)
  let b := F.loc (x,p) - F.loc (u.1,q)
  let c := F.loc (y,p) - F.loc (v.1,q)
  have hC : 0 ≤ C*F.Q := (abs_nonneg _).trans (F.D_loc hxu)
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C*F.Q) :
      |d * z| ≤ 2*F.Q * (C*F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.pos.band d hd).2 hz (abs_nonneg _) (by have := F.pos.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p*a - u.2*b + v.2*c := by
    unfold a b c loc Frame.loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.pos.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.pos.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ)*a - u.2*b + v.2*c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ)*a| + |(u.2 : ℝ)*b| + |(v.2 : ℝ)*c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) :=
      (add_le_add) (add_le_add (hscaled p hp a (F.D_loc hxy)) (hscaled _ hu b (F.D_loc hxu)))
        (hscaled _ hv c (F.D_loc hyv))
    _ = _ := by ring

lemma corner_branch (hs : F.Small C) (h : F.Corner C p u v) :
    p ∈ F.branches C u v := by
  obtain ⟨hp,hu,hv,q,hq,x,y,⟨c,D,hD⟩,⟨e,A,hA⟩,⟨f,B,hB⟩⟩ := h
  exact mem_filter.mpr ⟨hp,_,F.three hs hp hq hu hv hD hA hB⟩

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Packing
/-! # Packing with bounded intersections

Small pairwise intersections imply a stronger local estimate than the
second-moment bound. Add sets one at a time. The preceding cardinality
bound ensures that at most half the points of each new set are covered.
-/

noncomputable section
open Finset Chowla.Clusters
namespace Chowla.CentralLift
variable {α : Type*} [DecidableEq α]

def Meets (m : ℕ) (S T : Finset (Pt α)) := m < (S ∩ T).card

def Packed (m : ℕ) (G : Finset (Finset (Pt α))) : Prop :=
  ∀ ⦃S⦄, S ∈ G → ∀ ⦃T⦄, T ∈ G → S ≠ T → (S ∩ T).card ≤ m

/-- A maximal packing built in decreasing size order. -/
theorem greedy (m : ℕ) (C : Finset (Finset (Pt α))) (hC : ∀ S ∈ C, Meets m S S) :
    ∃ F ⊆ C, Packed m F ∧
      ∀ S ∈ C, ∃ T ∈ F, Meets m S T ∧ S.card ≤ T.card := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp, by simp [Packed], by simp⟩
    obtain ⟨T, hT, hmax⟩ := C.exists_max_image card h
    let R := C.filter fun S => ¬Meets m S T
    have hR : R ⊆ C := filter_subset _ _
    have hTR : T ∉ R := fun ht => (mem_filter.mp ht).2 (hC T hT)
    have hs : R ⊂ C := ⟨hR, fun h' => hTR (h' hT)⟩
    obtain ⟨G, hG, hpair, hdom⟩ := ih R hs (fun S hS => hC S (hR hS))
    refine ⟨insert T G, insert_subset hT (hG.trans hR), ?_, ?_⟩
    · intro S hS U hU hne
      rcases mem_insert.mp hS with rfl | hS' <;> rcases mem_insert.mp hU with rfl | hU'
      · exact (hne rfl).elim
      · rw [inter_comm]
        exact le_of_not_gt (mem_filter.mp (hG hU')).2
      · exact le_of_not_gt (mem_filter.mp (hG hS')).2
      · exact hpair hS' hU' hne
    · intro S hS
      by_cases hst : Meets m S T
      · exact ⟨T, mem_insert_self _ _, hst, hmax S hS⟩
      obtain ⟨U, hU, hu⟩ := hdom S (mem_filter.mpr ⟨hS, hst⟩)
      exact ⟨U, mem_insert_of_mem hU, hu⟩

variable {G : Finset (Finset (Pt α))} {m t : ℕ}

/-- Direct occupancy estimate for any one window U. -/
theorem local_pack (U : Finset (Pt α)) (ht : 0 < t) (hu : 4*m*U.card ≤ t^2)
    (hG : Packed m G) (hsub : ∀ S ∈ G, S ⊆ U) (hsize : ∀ S ∈ G, t ≤ S.card) :
    G.card*t ≤ 2*(G.biUnion id).card := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert S G hS ih =>
    have hinc : G ⊆ insert S G := subset_insert _ _
    have hpair : Packed m G :=
      fun _ ha _ hb hne => hG (hinc ha) (hinc hb) hne
    have him := ih hpair (fun A ha => hsub A (hinc ha)) (fun A ha => hsize A (hinc ha))
    have hU : G.biUnion id ⊆ U := by
      intro x hx
      obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
      exact hsub A (hinc ha) hx
    have hcnt : G.card*t ≤ 2*U.card := him.trans (Nat.mul_le_mul_left _ (card_le_card hU))
    have hbound : 2*(G.card*m) ≤ t := by
      apply le_of_mul_le_mul_right _ ht
      calc
        _ = 2*m*(G.card*t) := by ring
        _ ≤ 2*m*(2*U.card) := Nat.mul_le_mul_left _ hcnt
        _ = 4*m*U.card := by ring
        _ ≤ t*t := by simpa only [sq] using hu
    have hov : (S ∩ G.biUnion id).card ≤ G.card*m := by
      rw [inter_biUnion]
      apply card_biUnion_le_card_mul
      intro T hT
      exact hG (mem_insert_self _ _) (hinc hT) (by rintro rfl; exact hS hT)
    have hcard := card_union_add_card_inter S (G.biUnion id)
    have hs := hsize S (mem_insert_self _ _)
    rw [biUnion_insert,card_insert_of_notMem hS,Nat.add_mul,one_mul,id]
    omega

end Chowla.CentralLift
end

-- Chowla.CentralLift.Enlarge
/-! # Greedy clusters and their enlargements -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ} {t : ℕ}

variable [Fintype α]

def candidates (C : ℝ) (t : ℕ) : Finset (Finset (Pt α)) :=
  F.pool.powerset.filter fun S => F.Cluster C S ∧ t ≤ S.card

lemma mem_candidates {S : Finset (Pt α)} :
    S ∈ F.candidates C t ↔ F.Cluster C S ∧ t ≤ S.card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => F.pos.mem_pool.mpr (h.1.1 z hz)), h⟩

variable [DecidableEq α]

def enlarge (C : ℝ) (t : ℕ) (R : Finset (Pt α)) : Finset (Pt α) :=
  ((F.candidates C t).filter fun S => Meets F.occupancy S R).biUnion id

lemma mem_enlarge {R : Finset (Pt α)} {z : Pt α} :
    z ∈ F.enlarge C t R ↔ ∃ S ∈ F.candidates C t, Meets F.occupancy S R ∧ z ∈ S := by
  simp only [enlarge, mem_biUnion, mem_filter, id, and_assoc]

lemma subset_enlarge {R : Finset (Pt α)} (ht : F.occupancy < t)
    (hR : R ∈ F.candidates C t) : R ⊆ F.enlarge C t R := by
  obtain ⟨hc,hm⟩ := F.mem_candidates.mp hR
  exact fun _ h => F.mem_enlarge.mpr ⟨R, hR, (by simpa [Meets] using ht.trans_le hm), h⟩

/-- Every large candidate meeting a seed strongly can be adjoined at once. -/
theorem enlarge_cluster {R : Finset (Pt α)} (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hR : R ∈ F.candidates C t) :
    F.Cluster (F.outer C) (F.enlarge C t R) := by
  obtain ⟨hr, hm⟩ := F.mem_candidates.mp hR
  have h₁ := F.small_mono (F.le_grow (F.grow_nonneg hC)) hs
  have h₀ := F.small_mono (F.le_grow hC) h₁
  constructor
  · intro z hz
    obtain ⟨S, hS, -, hz⟩ := F.mem_enlarge.mp hz
    exact (F.mem_candidates.mp hS).1.1 z hz
  · intro x hx y hy
    obtain ⟨S, hS, hSR, hx⟩ := F.mem_enlarge.mp hx
    obtain ⟨T, hT, hTR, hy⟩ := F.mem_enlarge.mp hy
    have hcS := (F.mem_candidates.mp hS).1
    have hcT := (F.mem_candidates.mp hT).1
    exact F.common h₁ (hcS.1 _ hx) (hcT.1 _ hy) (ht.trans_le hm)
      hr.1 (fun _ ha => F.between h₀ hcS hr hSR hx ha)
      (fun _ hb => F.between h₀ hcT hr hTR hy hb)

/-- A packing together with its domination property. -/
structure Seeds (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) : Prop where
  sub : G ⊆ F.candidates C t
  pair : Packed F.occupancy G
  dominates : ∀ S ∈ F.candidates C t, ∃ T ∈ G, Meets F.occupancy S T ∧ S.card ≤ T.card

lemma exists_seeds (ht : F.occupancy < t) : ∃ G, F.Seeds C t G := by
  have he : ∀ S ∈ F.candidates C t, Meets F.occupancy S S := by
    intro S hS
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    exact (by simpa [Meets] using ht.trans_le hm)
  obtain ⟨G, hG, hp, hd⟩ := greedy F.occupancy _ he
  exact ⟨G, hG, hp, hd⟩

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Witness
/-! # Witnesses to failure of movement along an edge

Rows are (input vertex, output vertex, carried prime label). The two
counts are defined on the larger set of all geometrically allowed
arcs, independently of the chosen subgraph.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift

namespace Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ}
variable {p q r s : ℕ} {x y x' y' : α}

def Failed (C : ℝ) (p q : ℕ) (a b : Row α) : Prop :=
  F.D C (a.1,p) (a.2.1,q) ∧ F.D C (b.1,p) (b.2.1,q) ∧
  F.D C (a.1,a.2.2) (b.1,b.2.2) ∧ ¬F.D (F.grow C) (a.2.1,a.2.2) (b.2.1,b.2.2)

lemma failed_corner (hp : p ∈ F.P) (hq : q ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (h : F.Failed C p q (x,y,r) (x',y',s)) : F.Corner C p (y,r) (y',s) :=
  ⟨hp,hr,hs,q,hq,x,x',h.1,h.2.1,h.2.2.1⟩

variable [Fintype α]

def rows := (univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P

def allowed (C : ℝ) :=
  ((univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P ×ˢ F.P).filter
    fun e => F.D C (e.1,e.2.2.1) (e.2.1,e.2.2.2)

@[simp] theorem mem_rows : (x,y,r) ∈ F.rows ↔ r ∈ F.P := by simp [rows]

@[simp] theorem mem_allowed : (x,y,p,q) ∈ F.allowed C ↔
    p ∈ F.P ∧ q ∈ F.P ∧ F.D C (x,p) (y,q) := by simp [allowed, and_assoc]

def first (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α) :=
  F.rows.filter fun a => F.Failed C e.2.2.1 e.2.2.2 (e.1,e.2.1,r) a

def second (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α × Row α) :=
  (F.rows ×ˢ F.rows).filter fun z =>
    F.D C (e.1,r) (z.1.1,z.1.2.2) ∧ F.Failed C e.2.2.1 e.2.2.2 z.1 z.2

@[simp] theorem mem_first : (x',y',s) ∈ F.first C r (x,y,p,q) ↔
    s ∈ F.P ∧ F.Failed C p q (x,y,r) (x',y',s) := by simp [first]

@[simp] theorem mem_second {x₁ y₁ x₂ y₂ : α} {s₁ s₂ : ℕ} :
    ((x₁,y₁,s₁),(x₂,y₂,s₂)) ∈ F.second C r (x,y,p,q) ↔
    s₁ ∈ F.P ∧ s₂ ∈ F.P ∧ F.D C (x,r) (x₁,s₁) ∧
      F.Failed C p q (x₁,y₁,s₁) (x₂,y₂,s₂) := by simp [second, and_assoc]

variable [DecidableEq α]

/-- Total count of incident witnesses is a sum over the first coordinate. -/
def incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :=
  (F.allowed C).biUnion fun e => {e} ×ˢ W e

@[simp] lemma mem_incidence {ι : Type*} [DecidableEq ι] {W : Arc α → Finset ι}
    {e : Arc α} {a : ι} : (e,a) ∈ F.incidence C W ↔ e ∈ F.allowed C ∧ a ∈ W e := by
  simp [incidence]

lemma card_incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :
    (F.incidence C W).card = ∑ e ∈ F.allowed C, (W e).card := by
  rw [incidence, card_biUnion]
  · simp
  · intro e _ e' _ hne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact hne ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
      (mem_singleton.mp (mem_product.mp hz').1))

end Scheme
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Density
/-! # Keeping track of overlap counts

A local packing bound controls the total cost of weak intersections.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

def packConst (C : ℝ) := 4 * F.occupancy * width (2 * F.outer C)

def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * F.occupancy

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card*t ≤ 2*(width (2*F.outer C) * F.P.card) := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : Packed F.occupancy H :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  have ht' : 0 < t := (Nat.zero_le _).trans_lt ht
  obtain ⟨a, ha⟩ := card_pos.mp (ht'.trans_le hcard)
  let W := F.window (2*F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.pos.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (F.D_loc (h₂.2 _ hv' _ hzT)) (F.D_loc (h₁.2 _ hzS _ ha'))).trans
    exact le_of_eq (by ring)
  have hbound : W.card ≤ width (2*F.outer C) * F.P.card := F.pos.card_window _ _
  have hw : 4 * F.occupancy * W.card ≤ t^2 := by
    apply (Nat.mul_le_mul_left _ hbound).trans
    rw [← Nat.mul_assoc]
    exact hwin
  apply (local_pack W ht' hw hd hsub
    (fun T hT => (F.mem_candidates.mp (hG.sub (hHG hT))).2)).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ hbound
  apply card_le_card
  intro v hv
  obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
  exact hsub T hT hv

lemma cost_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    2 * F.cost C t G * t ≤ G.card * (F.packConst C * F.P.card) := by
  unfold cost
  rw [mul_sum, sum_mul, ← sum_const_nat (s := G)
    (f := fun _ => F.packConst C * F.P.card) (fun _ _ => rfl)]
  refine sum_le_sum fun S hS => ?_
  calc
    _ = 2 * F.occupancy * ((F.touching C t G S).card*t) := by ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left _ (F.pack_local hC hs ht hwin hG hS)).trans
      exact le_of_eq (by unfold packConst; ring)

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Retain
/-! # Movement when a bounded number of common neighbours is required -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift

variable {α ι : Type*} [DecidableEq α]

private lemma many_common {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    {u v : Pt α} {m : ℕ} (hL : 2*m < S.card)
    (hu : u ∈ retained S R) (hv : v ∈ retained S R) :
    ∃ T ⊆ S, m < T.card ∧ (∀ a ∈ T, R u a) ∧ (∀ a ∈ T, R v a) := by
  let T := S \ (missing S R u ∪ missing S R v)
  have ht : T ⊆ S := sdiff_subset
  have hlarge : m < T.card := by
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    have h₃ := card_union_le (missing S R u) (missing S R v)
    have hsub : missing S R u ∪ missing S R v ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h₄ : T.card + (missing S R u ∪ missing S R v).card = S.card :=
      card_sdiff_add_card_eq_card hsub
    omega
  refine ⟨T,ht,hlarge,?_,?_⟩
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_left _ (mem_filter.mpr ⟨h₁,h⟩))
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_right _ (mem_filter.mpr ⟨h₁,h⟩))

theorem Scheme.retain_image (F : Scheme α ι) {C : ℝ} {S : Finset (Pt α)} {z : Pt α}
    (hs : F.Small (F.grow C)) (hc : F.Cluster C S) (hz : z ∈ S)
    (hL : 2 * F.occupancy < S.card) (g : Pt α → Pt α)
    (hl : ∀ a ∈ S, (g a).2 = a.2) (hi : Set.InjOn g (S : Set (Pt α)))
    (h₁ : 4 * (missing S (fun a b => F.D (F.grow C) (g a) (g b)) z).card ≤ S.card)
    (h₂ : 8 * (missingPairs S (fun a b => F.D (F.grow C) (g a) (g b))).card ≤ S.card^2) :
    ∃ T, F.Cluster (F.outer C) T ∧ g z ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a ∈ S, g a = v := by
  let R (a b : Pt α) := F.D (F.grow C) (g a) (g b)
  let U := retained S R
  have hsub : U ⊆ S := filter_subset _ _
  have hp (v) (hv : v ∈ S) : (g v).2 ∈ F.P := (hl v hv).symm ▸ hc.1 _ hv
  have hz' : z ∈ U := mem_filter.mpr ⟨hz,h₁⟩
  refine ⟨U.image g,⟨?_,?_⟩,mem_image_of_mem _ hz',?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hp _ (hsub ha)
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨T,ht,hlarge,ha',hb'⟩ := many_common hL ha hb
    have hmany : F.occupancy < (T.image g).card := by
      rw [card_image_of_injOn (hi.mono ht)]
      exact hlarge
    apply F.common hs (hp _ (hsub ha)) (hp _ (hsub hb)) hmany
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact hp z (ht hz)
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact ha' z hz
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact hb' z hz
  · rw [card_image_of_injOn (hi.mono hsub)]
    exact retain_half (card_pos.mpr ⟨z,hz⟩) h₂
  · intro v hv
    obtain ⟨a,ha,he⟩ := mem_image.mp hv
    exact ⟨a,hsub ha,he⟩

end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Counts
/-! # First and second movement counts

We charge the first failure to its two output positions and its second
transport label. Only J first transport labels can then occur. A second
failure is charged to the first failure of its two subsidiary rows.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {r : ℕ}

private def key₁ (z : Arc α × Row α) : α × Pt α × ℕ :=
  (z.1.2.1,(z.2.2.1,z.2.2.2),z.1.2.2.2)

private def keys₁ (C : ℝ) (r : ℕ) :=
  (univ : Finset α).biUnion fun y =>
    {y} ×ˢ F.window (6*C) (F.loc (y,r)) ×ˢ F.P

private lemma card_keys₁ (C : ℝ) (r : ℕ) :
    (F.keys₁ C r).card ≤ Fintype.card α * (width (6*C) * F.P.card * F.P.card) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro y _
  rw [card_product, card_singleton, one_mul, card_product]
  exact Nat.mul_le_mul_right _ (F.pos.card_window _ _)

private lemma key₁_mem (hr : r ∈ F.P) (z : Arc α × Row α)
    (hz : z ∈ F.incidence C (F.first C r)) : key₁ z ∈ F.keys₁ C r := by
  rcases z with ⟨⟨x,y,p,q⟩,x',y',s⟩
  rw [mem_incidence, mem_allowed, mem_first] at hz
  obtain ⟨⟨hp,hq,-⟩, hS, hbad⟩ := hz
  have hloc := F.corner_loc (F.failed_corner hp hq hr hS hbad)
  rw [abs_sub_comm] at hloc
  exact mem_biUnion.mpr ⟨y, mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_product.mpr ⟨F.pos.mem_window.mpr ⟨hS,hloc⟩,hq⟩⟩⟩

private lemma fibre₁ (hr : r ∈ F.P) (hs : F.Small C) (k : α × Pt α × ℕ) :
    ((F.incidence C (F.first C r)).filter fun z => key₁ z = k).card ≤ (width C)^2 * F.J := by
  rcases k with ⟨y,⟨y',s⟩,q⟩
  let S := (F.incidence C (F.first C r)).filter fun z => key₁ z = (y,(y',s),q)
  rcases S.eq_empty_or_nonempty with he | ⟨⟨⟨x₀,y₀,p,q₀⟩,x₀',y₀',s₀⟩, hw⟩
  · change S.card ≤ _
    simp [he]
  simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hw
  obtain ⟨⟨⟨hp,hq,-⟩, hS, hbad⟩, ey, ⟨ey',es⟩, eq⟩ := hw
  subst y₀ y₀' s₀ q₀
  have hbadD : ¬F.D (F.grow C) (y,r) (y',s) := hbad.2.2.2
  have hpmap (z : Arc α × Row α) (hz : z ∈ S) : z.1.2.2.1 ∈ F.branches C (y,r) (y',s) := by
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,_⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    exact F.corner_branch hs (F.failed_corner hp₁ hq hr hS hbad')
  apply le_trans _ (Nat.mul_le_mul_left _ (F.branch_cap hs hbadD))
  apply card_le_mul_card_image_of_maps_to (f := fun z => z.1.2.2.1) hpmap
  intro a ha
  have ha' := (mem_filter.mp ha).1
  let T := S.filter fun z => z.1.2.2.1 = a
  have hfix (z) (hz : z ∈ T) :
      z = ((z.1.1,y,a,q),(z.2.1,y',s)) ∧ F.D C (z.1.1,a) (y,q) ∧
      F.D C (z.2.1,a) (y',q) := by
    obtain ⟨hz,ep⟩ := mem_filter.mp hz
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,hxy⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    change p₁ = a at ep
    subst p₁
    exact ⟨rfl,hxy,hbad'.2.1⟩
  apply F.pos.fibre_pair T (fun z => z.1.1) (fun z => z.2.1) (F.loc (y,q))
    (fun _ => F.loc (y',q)) ha' ha'
  · intro z hz
    have h := F.D_loc (hfix z hz).2.1
    exact h
  · intro z hz
    have h := F.D_loc (hfix z hz).2.2
    exact h
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- First failure count, summed over all geometrically allowed arcs. -/
theorem count_first (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.first C r e).card) ≤
      F.J * width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₁) (F.key₁_mem hr)
    ((width C)^2 * F.J) (fun k _ => F.fibre₁ hr hs k)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₁ C r)).trans
  exact le_of_eq (by ring)

private def key₂ (z : Arc α × Row α × Row α) : ℕ × Arc α × Row α :=
  (z.2.1.2.2,(z.2.1.1,z.2.1.2.1,z.1.2.2),z.2.2)

private def keys₂ (C : ℝ) :=
  F.P.biUnion fun s => {s} ×ˢ F.incidence C (F.first C s)

private lemma card_keys₂ (hs : F.Small C) :
    (F.keys₂ C).card ≤ F.P.card *
      (F.J * width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2) := by
  apply card_biUnion_le_card_mul
  intro s hS
  rw [card_product, card_singleton, one_mul, card_incidence]
  exact F.count_first hS hs

private lemma key₂_mem (z : Arc α × Row α × Row α)
    (hz : z ∈ F.incidence C (F.second C r)) : key₂ z ∈ F.keys₂ C := by
  rcases z with ⟨⟨x,y,p,q⟩,⟨x₁,y₁,s₁⟩,x₂,y₂,s₂⟩
  rw [mem_incidence, mem_allowed, mem_second] at hz
  obtain ⟨⟨hp,hq,-⟩, hs₁, hs₂, -, hbad⟩ := hz
  refine mem_biUnion.mpr ⟨s₁,hs₁,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
  exact F.mem_incidence.mpr ⟨F.mem_allowed.mpr ⟨hp,hq,hbad.1⟩, F.mem_first.mpr ⟨hs₂,hbad⟩⟩

private lemma fibre₂ (hr : r ∈ F.P) (k : ℕ × Arc α × Row α) (hk : k ∈ F.keys₂ C) :
    ((F.incidence C (F.second C r)).filter fun z => key₂ z = k).card ≤ (width C)^2 := by
  rcases k with ⟨s₁,⟨x₁,y₁,p,q⟩,x₂,y₂,s₂⟩
  obtain ⟨s, _, hk⟩ := mem_biUnion.mp hk
  have hq := (F.mem_allowed.mp (F.mem_incidence.mp (mem_product.mp hk).2).1).2.1
  let S := (F.incidence C (F.second C r)).filter fun z =>
    key₂ z = (s₁,(x₁,y₁,p,q),(x₂,y₂,s₂))
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1,z.1.2.1,p,q),(x₁,y₁,s₁),(x₂,y₂,s₂)) ∧
      F.D C (z.1.1,r) (x₁,s₁) ∧ F.D C (z.1.1,p) (z.1.2.1,q) := by
    rcases z with ⟨⟨x,y,p',q'⟩,⟨a,b,s⟩,c,d,t⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_second,key₂,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨_,_,hxy⟩,_,_,ha,-⟩,es,⟨ea,eb,ep,eq⟩,ec,ed,et⟩ := hz
    subst s a b p' q' c d t
    exact ⟨rfl,ha,hxy⟩
  apply F.pos.fibre_pair S (fun z => z.1.1) (fun z => z.1.2.1) (F.loc (x₁,s₁))
    (fun x => F.loc (x,p)) hr hq
  · intro z hz
    have h := F.D_loc (hfix z hz).2.1
    exact h
  · intro z hz
    have h := F.D_loc (F.symm (hfix z hz).2.2)
    exact h
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- Second failure count, summed over all geometrically allowed arcs. -/
theorem count_second (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.second C r e).card) ≤
      F.J * width (6*C) * (width C)^4 * Fintype.card α * F.P.card^3 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₂) (F.key₂_mem (r := r))
    ((width C)^2) (F.fibre₂ hr)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₂ hs)).trans
  exact le_of_eq (by ring)

def moveConst (C : ℝ) := F.J * width (6*C) * ((width C)^2 + (width C)^4)

/-- An arc meets the two movement thresholds k and Nk. -/
def Good (C : ℝ) (r k : ℕ) (e : Arc α) : Prop :=
  (F.first C r e).card ≤ k ∧ (F.second C r e).card ≤ F.P.card * k

def exceptional (C : ℝ) (r k : ℕ) :=
  (F.allowed C).filter fun e => ¬ F.Good C r k e

/-- For positive k the union of the exceptional sets has size at most
moveConst(C)|A|N²/k. -/
theorem exceptional_le (hr : r ∈ F.P) (hs : F.Small C) (k : ℕ) :
    (F.exceptional C r k).card * k ≤ F.moveConst C * Fintype.card α * F.P.card^2 := by
  have hN : 0 < F.P.card := card_pos.mpr ⟨r,hr⟩
  apply le_of_mul_le_mul_right _ hN
  let w (e : Arc α) := (F.first C r e).card * F.P.card + (F.second C r e).card
  calc
    _ = ∑ _ ∈ F.exceptional C r k, k * F.P.card := by rw [sum_const_nat (fun _ _ => rfl), mul_assoc]
    _ ≤ ∑ e ∈ F.exceptional C r k, w e := by
      apply sum_le_sum
      intro e he
      have hbad := (mem_filter.mp he).2
      by_cases h : (F.first C r e).card ≤ k
      · have h' : F.P.card * k ≤ (F.second C r e).card :=
          (lt_of_not_ge (fun h' => hbad ⟨h,h'⟩)).le
        rw [Nat.mul_comm]
        exact h'.trans (Nat.le_add_left _ _)
      exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (Nat.le_add_right _ _)
    _ ≤ ∑ e ∈ F.allowed C, w e :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ e ∈ F.allowed C, (F.first C r e).card) * F.P.card +
        (∑ e ∈ F.allowed C, (F.second C r e).card) := by
      simp only [w,sum_add_distrib,sum_mul]
    _ ≤ _ := by
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ (F.count_first hr hs))
        (F.count_second hr hs)).trans
      exact le_of_eq (by unfold moveConst; ring)

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Overlap
/-! # Regular points and the total size of the seeds -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Points shared with a touching set but without two common labels. -/
def overlap (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α)))
    (J : Finset (Pt α) → Finset (Pt α)) (S : Finset (Pt α)) :=
  ((F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)).biUnion
    (fun T => J S ∩ J T)

lemma mem_overlap {S T : Finset (Pt α)} {z : Pt α}
    {J : Finset (Pt α) → Finset (Pt α)}
    (ht : T ∈ G) (hs : z ∈ F.enlarge C t S) (ht' : z ∈ F.enlarge C t T)
    (hw : ¬Meets F.occupancy (J S) (J T)) (hz : z ∈ J S) (hz' : z ∈ J T) :
    z ∈ F.overlap C t G J S :=
  mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr
    ⟨ht, ⟨z, mem_inter.mpr ⟨hs, ht'⟩⟩⟩, hw⟩, mem_inter.mpr ⟨hz, hz'⟩⟩

lemma overlap_le {J : Finset (Pt α) → Finset (Pt α)} :
    (∑ S ∈ G, (F.overlap C t G J S).card) ≤ F.cost C t G := by
  refine sum_le_sum fun S hS => ?_
  unfold overlap
  let H := (F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)
  refine le_trans (card_biUnion_le_card_mul H (fun T => J S ∩ J T) F.occupancy ?_)
    (Nat.mul_le_mul_right _ (card_filter_le _ _))
  intro T hT
  exact le_of_not_gt (mem_filter.mp hT).2

/-- Count every point of the seeds once, plus the weak intersections. -/
theorem seed_size (ht : F.occupancy < t) (hG : F.Seeds C t G) :
    (∑ S ∈ G, S.card) ≤ F.pool.card + F.cost C t G := by
  let O := F.overlap C t G id
  let J (S : Finset (Pt α)) := S \ O S
  have hj : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
    intro S hS T hT hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    have h₃ := (mem_sdiff.mp hz').1
    exact h₂ (F.mem_overlap (J := id) hT (F.subset_enlarge ht (hG.sub hS) h₁)
      (F.subset_enlarge ht (hG.sub hT) h₃) (not_lt.mpr (hG.pair hS hT hne)) h₁ h₃)
  have hu : G.biUnion J ⊆ F.pool := by
    intro z hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    exact F.pos.mem_pool.mpr ((F.mem_candidates.mp (hG.sub hS)).1.1 z (mem_sdiff.mp hz).1)
  have ho : (∑ S ∈ G, (O S).card) ≤ F.cost C t G := F.overlap_le
  calc
    _ ≤ ∑ S ∈ G, ((J S).card + (O S).card) := by
      refine sum_le_sum fun S _ => ?_
      have hsub : S ⊆ J S ∪ O S := by
        intro z hz
        by_cases h : z ∈ O S
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← card_biUnion hj]
      exact add_le_add (card_le_card hu) ho

/-- All large candidates through z are mutually compatible. -/
def Regular (C : ℝ) (t : ℕ) (z : Pt α) : Prop :=
  ∀ S T : Finset (Pt α), F.Cluster C S → t ≤ S.card → z ∈ S →
    F.Cluster C T → t ≤ T.card → z ∈ T →
    ∀ u ∈ S, ∀ v ∈ T, F.D (F.grow (F.outer C)) u v

theorem regular_except (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hG : F.Seeds C t G) :
    ∃ bad ⊆ F.pool, bad.card ≤ F.cost C t G ∧ ∀ z ∉ bad, F.Regular C t z := by
  let E := F.enlarge C t
  let O := F.overlap C t G E
  have hE (S) (hS : S ∈ G) : F.Cluster (F.outer C) (E S) :=
    F.enlarge_cluster hC hs ht (hG.sub hS)
  refine ⟨G.biUnion O, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨T, _, hz⟩ := mem_biUnion.mp hz
    exact F.pos.mem_pool.mpr ((hE S hS).1 _ (mem_inter.mp hz).1)
  · exact card_biUnion_le.trans F.overlap_le
  · intro z hz S T hS hsm hzs hT htm hzt u hu v hv
    have hs' := F.mem_candidates.mpr ⟨hS, hsm⟩
    have ht' := F.mem_candidates.mpr ⟨hT, htm⟩
    obtain ⟨A,ha,hsa,-⟩ := hG.dominates S hs'
    obtain ⟨B,hb,htb,-⟩ := hG.dominates T ht'
    have hA : S ⊆ E A := fun _ hx => F.mem_enlarge.mpr ⟨S, hs', hsa, hx⟩
    have hB : T ⊆ E B := fun _ hx => F.mem_enlarge.mpr ⟨T, ht', htb, hx⟩
    have hstr : Meets F.occupancy (E A) (E B) := by
      by_contra hn
      exact hz (mem_biUnion.mpr ⟨A,ha,
        F.mem_overlap hb (hA hzs) (hB hzt) hn (hA hzs) (hB hzt)⟩)
    exact F.between hs (hE _ ha) (hE _ hb)
      hstr (hA hu) (hB hv)

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Move
/-! # Moving a cluster along a good edge

The movement conclusion retains the marked point, at least half the
input cardinality, and a genuine edge preimage for every retained point.
All geometric exceptions are determined before choosing the subgraph.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme
variable {α ι : Type*} (F : Scheme α ι) {E : Edges α} {p q r : ℕ} {C : ℝ}
variable {x y : α} {S : Finset (Pt α)}

variable [Fintype α]

lemma allowed_of_edge (he : F.Respects E) (hC : F.base ≤ C) (h : (p,q) ∈ E x y) :
    (x,y,p,q) ∈ F.allowed C :=
  F.mem_allowed.mpr ⟨(he.1 h).1,(he.1 h).2.1,F.D_mono (he.2 h) hC⟩

private def target (f : Pt α → α) (a : Pt α) : Pt α := (f a,a.2)
private def leg (f : Pt α → α) (a : Pt α) : Row α := (a.1,f a,a.2)

omit [Fintype α] in
private theorem leg_inj (f : Pt α → α) : Function.Injective (leg f) := by
  intro a b h
  exact Prod.ext (congrArg (fun z : Row α => z.1) h) (congrArg (fun z : Row α => z.2.2) h)

variable {f : Pt α → α}

omit [Fintype α] in
private theorem failed_of_missing (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a))
    {a b : Pt α} (ha : a ∈ S) (hb : b ∈ S)
    (hbad : ¬F.D (F.grow C) (target f a) (target f b)) :
    F.Failed C p q (leg f a) (leg f b) :=
  ⟨F.D_mono (he.2 (hf a ha)) hC,F.D_mono (he.2 (hf b hb)) hC,
    hc.2 _ ha _ hb,hbad⟩

private theorem missing_first (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hxy : (p,q) ∈ E x y)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) :
    (missing S (fun a b => F.D (F.grow C) (target f a) (target f b)) (x,r)).card ≤
      (F.first C r (x,y,p,q)).card := by
  have heq : f (x,r) = y := (F.labelling he).target (hf _ hz) hxy
  apply card_le_card_of_injOn (leg f) _ (leg_inj f).injOn
  rintro ⟨u,s⟩ hu
  obtain ⟨hu,hbad⟩ := mem_filter.mp hu
  have hfail := F.failed_of_missing he hC hc hf hz hu hbad
  change F.Failed C p q (x,f (x,r),r) (u,f (u,s),s) at hfail
  rw [heq] at hfail
  exact F.mem_first.mpr ⟨hc.1 _ hu,hfail⟩

private theorem missing_second (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) (y : α) :
    (missingPairs S (fun a b => F.D (F.grow C) (target f a) (target f b))).card ≤
      (F.second C r (x,y,p,q)).card := by
  apply card_le_card_of_injOn (fun z => (leg f z.1,leg f z.2))
  · rintro ⟨⟨a,s⟩,b,t⟩ h
    obtain ⟨h,hbad⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact F.mem_second.mpr ⟨hc.1 _ ha, hc.1 _ hb, hc.2 _ hz _ ha,
      F.failed_of_missing he hC hc hf ha hb hbad⟩
  · intro a _ b _ h
    exact Prod.ext (leg_inj f (congrArg Prod.fst h)) (leg_inj f (congrArg Prod.snd h))

variable [DecidableEq α]

/-- The hypotheses on the source size give explicit finite versions of the
two negligible failure fractions and of the two-label requirement. -/
theorem move {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hxy : (p,q) ∈ E x y) (hg : F.Good C r k (x,y,p,q))
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have htotal (a : Pt α) : ∃ b, a ∈ S → (p,q) ∈ E a.1 b := by
    by_cases ha : a ∈ S
    · obtain ⟨b,hb⟩ := hmatch a ha
      exact ⟨b, fun _ => hb⟩
    exact ⟨y, fun h => (ha h).elim⟩
  let f := fun a => Classical.choose (htotal a)
  have hf (a) : a ∈ S → (p,q) ∈ E a.1 (f a) := Classical.choose_spec (htotal a)
  have hi : Set.InjOn (target f) (S : Set (Pt α)) := by
    intro a ha b hb hab
    have hfb : f a = f b := congrArg Prod.fst hab
    have he' := hf a ha
    rw [hfb] at he'
    have hlabel := congrArg Prod.snd hab
    exact Prod.ext ((F.labelling he).source he' (hf b hb)) hlabel
  have h₁' := (Nat.mul_le_mul_left 4
    ((F.missing_first he hC hc hz hxy hf).trans hg.1)).trans h₁
  have h₂' := (Nat.mul_le_mul_left 8
    ((F.missing_second he hC hc hz hf y).trans hg.2)).trans h₂
  obtain ⟨T,hT,hy,hsize,hpre⟩ := F.retain_image hs hc hz hL
    (target f) (fun _ _ => rfl) hi h₁' h₂'
  have hfix : target f (x,r) = (y,r) :=
    Prod.ext ((F.labelling he).target (hf _ hz) hxy) rfl
  rw [hfix] at hy
  refine ⟨T,hT,hy,hsize,?_⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := hpre v hv
  exact ⟨a.1,ha,hf a ha⟩

/-- The exceptional set is uniform in the subgraph and in all choices of a
source cluster or of the target witnesses. -/
theorem move_except {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C)
    (hs : F.Small (F.grow C)) (hxy : (p,q) ∈ E x y)
    (hg : (x,y,p,q) ∉ F.exceptional C r k)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hgood : F.Good C r k (x,y,p,q) := by
    by_contra h
    exact hg (mem_filter.mpr ⟨F.allowed_of_edge he hC hxy,h⟩)
  exact F.move he hC hs hxy hgood hc hz hL h₁ h₂ hmatch

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Cover
/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N²/t².
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hG : F.Seeds C t G) :
    ∃ K, F.Covers C t K ∧
      (∑ T ∈ K, T.card) ≤ 2 * F.pool.card + F.cost C t G := by
  let E := F.enlarge C t
  have chooseSeed (z : Pt α) : ∃ T : Finset (Pt α),
      ∀ S ∈ G, z ∈ E S → T ∈ G ∧ z ∈ E T ∧ S.card ≤ T.card := by
    let L := G.filter fun S => z ∈ E S
    by_cases h : L.Nonempty
    · obtain ⟨T,hT,hmax⟩ := L.exists_max_image card h
      exact ⟨T, fun S hS hz => ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2,
        hmax S (mem_filter.mpr ⟨hS,hz⟩)⟩⟩
    · exact ⟨∅, fun S hS hz => (h ⟨S,mem_filter.mpr ⟨hS,hz⟩⟩).elim⟩
  let A (z : Pt α) := Classical.choose (chooseSeed z)
  let J (S : Finset (Pt α)) := F.pool.filter fun z => A z = S ∧ z ∈ E S
  let L (S : Finset (Pt α)) := S ∪ J S
  have hj : (∑ S ∈ G, (J S).card) ≤ F.pool.card := by
    have hd : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
      intro S _ T _ hne
      exact disjoint_left.mpr fun _ hz hz' =>
        hne ((mem_filter.mp hz).2.1.symm.trans (mem_filter.mp hz').2.1)
    rw [← card_biUnion hd]
    apply card_le_card
    intro z hz
    obtain ⟨_, _, hz'⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hz').1
  refine ⟨G.image L, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    apply F.cluster_mono (F.enlarge_cluster hC hs ht (hG.sub hS))
    exact union_subset (F.subset_enlarge ht (hG.sub hS)) (fun _ hz => (mem_filter.mp hz).2.2)
  · intro S hS hm z hz
    have hc := F.mem_candidates.mpr ⟨hS, hm⟩
    obtain ⟨T,hT,hst,hsize⟩ := hG.dominates S hc
    have hzT := F.mem_enlarge.mpr ⟨S,hc,hst,hz⟩
    obtain ⟨ha,hza,hle⟩ := Classical.choose_spec (chooseSeed z) T hT hzT
    have hj' : z ∈ J (A z) :=
      mem_filter.mpr ⟨F.pos.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size ht hG; omega

/-- Sum the local estimates and absorb the weak intersection cost. -/
theorem cost_bounds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    F.cost C t G ≤ F.pool.card ∧
    F.cost C t G * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  have hloc := F.cost_local hC hs ht hwin hG
  have h₁ : 2 * F.cost C t G ≤ G.card*t := by
    apply le_of_mul_le_mul_right _ ((Nat.zero_le _).trans_lt ht)
    rw [mul_assoc G.card, ← sq]
    exact hloc.trans (Nat.mul_le_mul_left _ hwin)
  have h₂ : G.card*t ≤ F.pool.card + F.cost C t G := by
    apply le_trans _ (F.seed_size ht hG)
    rw [← sum_const_nat (s := G) (f := fun _ => t) (fun _ _ => rfl)]
    exact sum_le_sum fun S hS => (F.mem_candidates.mp (hG.sub hS)).2
  have h₃ : G.card*t ≤ 2 * F.pool.card := by omega
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2 * F.cost C t G * t * t := by ring
    _ ≤ G.card * (F.packConst C * F.P.card) * t := Nat.mul_le_mul_right _ hloc
    _ = G.card*t * (F.packConst C * F.P.card) := by ring
    _ ≤ 2 * F.pool.card * (F.packConst C * F.P.card) := Nat.mul_le_mul_right _ h₃
    _ = _ := by rw [pool,F.pos.card_pool]; unfold P; ring

/-- Covering and regularity with explicit constants. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      bad.card * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  obtain ⟨hc,he⟩ := F.cost_bounds hC hs ht hwin hG
  refine ⟨K,bad,hK,hpool,hreg,?_,(Nat.mul_le_mul_right _ hbad).trans he⟩
  rw [pool,F.pos.card_pool] at hc hsize
  rw [mul_assoc, P]
  omega

/-- Union of the candidates through a marked point. -/
def through (C : ℝ) (t : ℕ) (z : Pt α) :=
  ((F.candidates C t).filter fun S => z ∈ S).biUnion id

lemma subset_through {S : Finset (Pt α)} {z : Pt α}
    (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    S ⊆ F.through C t z :=
  fun _ h => mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨F.mem_candidates.mpr ⟨hc,hm⟩,hz⟩,h⟩

theorem through_cluster {z : Pt α} (hr : F.Regular C t z) :
    F.Cluster (F.grow (F.outer C)) (F.through C t z) := by
  constructor
  · intro u hu
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    exact (F.mem_candidates.mp (mem_filter.mp hS).1).1.1 _ hu
  · intro u hu v hv
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hS,hzs⟩ := mem_filter.mp hS
    obtain ⟨hT,hzt⟩ := mem_filter.mp hT
    obtain ⟨hc,hm⟩ := F.mem_candidates.mp hS
    obtain ⟨hc',hm'⟩ := F.mem_candidates.mp hT
    exact hr S T hc hm hzs hc' hm' hzt u hu v hv

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Powers
/-! # Explicit powers with boundedly many horizontal colours -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.Clusters
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι) {C : ℝ}

/-- The threshold N^0.99 gives a cost O(N^0.02) per original vertex. -/
theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hpack : (F.packConst C : ℝ) ≤ F.N^((98 : ℝ)/100))
    (ht : F.occupancy < F.threshold) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N^((2 : ℝ)/100) := by
  have hp := zero_lt_one.trans_le hN
  have hk : F.N^((198:ℝ)/100) ≤ (F.threshold : ℝ)^2 := by
    rw [show (198:ℝ)/100 = 99/100 * (↑(2:ℕ) : ℝ) by norm_num,Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hwin : F.packConst C * F.P.card ≤ F.threshold^2 := by
    have h : (F.packConst C : ℝ)*F.N ≤ (F.threshold : ℝ)^2 := by
      apply (mul_le_mul_of_nonneg_right hpack hp.le).trans
      rw [show F.N^((98:ℝ)/100)*F.N = F.N^((198:ℝ)/100) by
        rw [show (198:ℝ)/100 = 98/100 + 1 by norm_num,Real.rpow_add hp,Real.rpow_one]]
      exact hk
    change (F.packConst C : ℝ)*(F.P.card : ℝ) ≤ (F.threshold : ℝ)^2 at h
    exact_mod_cast h
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering hC hs ht hwin
  refine ⟨K,bad,hK,hb,hr,hsize,?_⟩
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((198:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
  rw [mul_assoc _ (F.N^((2 : ℝ)/100)), ← Real.rpow_add hp,
    show (2 : ℝ)/100 + 198/100 = 2 by norm_num, Real.rpow_two]
  change (bad.card : ℝ)*(F.threshold : ℝ)^2 ≤
    (F.packConst C : ℝ)*Fintype.card α*(F.P.card : ℝ)^2
  exact_mod_cast he

/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (F.moveConst C : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have h := F.pos.ge_one ⟨r,hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * F.N^2 := by
    change ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * (F.P.card:ℝ)^2
    exact_mod_cast F.exceptional_le hr hs F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left (F.pos.cutoff_upper h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm _ (2 : ℝ)]
  apply (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_assoc _ (F.N ^ ((105 : ℝ)/100)), ← Real.rpow_add hp,
    show (105 : ℝ)/100 + 95/100 = 2 by norm_num, Real.rpow_two]
  exact le_of_eq (by ring)

omit [DecidableEq α] in
theorem good_power {e : Arc α} {r : ℕ} (h : F.Good C r F.cutoff e) :
    ((F.first C r e).card : ℝ) ≤ F.N^((95 : ℝ)/100) ∧
    ((F.second C r e).card : ℝ) ≤ F.N^((195 : ℝ)/100) := by
  have hn : 0 ≤ F.N := Nat.cast_nonneg _
  refine ⟨(Nat.cast_le.mpr h.1).trans F.pos.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.pos.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ)/100 = 1 + 95/100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * F.occupancy < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hm : F.N^((989 : ℝ)/1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hN := F.pos.ge_one ⟨p,(he.1 hxy).1⟩
  obtain ⟨h₁,h₂⟩ := F.pos.cutoff_comparison hN hbig hm
  have hL : 2 * F.occupancy < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Step
/-! # Combining the covering with movement

The source points used in transport may lie in a larger covering
cluster. The conclusion records both this source subcluster and its
image, since they enter the root comparison at the last step.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {E : Edges α} {p q r : ℕ}
variable {x y : α} {C R ξ m : ℝ}

open Chowla.Clusters.Frame (useful mem_useful)

lemma cluster_relax {S : Finset (Pt α)} (h : F.Cluster C S) (hle : C ≤ R) :
    F.Cluster R S :=
  ⟨h.1,fun _ hu _ hv => F.D_mono (h.2 _ hu _ hv) hle⟩

def nextRadius (C : ℝ) := F.outer (F.outer C)

lemma le_nextRadius (hC : 0 ≤ C) : C ≤ F.nextRadius C :=
  (F.le_outer hC).trans (F.le_outer (hC.trans (F.le_outer hC)))

def Matched (E : Edges α) (r p q : ℕ) (x y : α) (R m : ℝ) : Prop :=
  ∃ A B, F.Cluster R A ∧ F.Cluster R B ∧ (x,r) ∈ A ∧ (y,r) ∈ B ∧
    m ≤ (A.card : ℝ) ∧ m ≤ (B.card : ℝ) ∧
    ∀ v ∈ B, ∃ a, (a,v.2) ∈ A ∧ (p,q) ∈ E a v.1

variable [Fintype α] [DecidableEq α] {K : Finset (Finset (Pt α))}

/-- A retained edge whose useful fraction is at least ξ transports a
cluster of size m to one of size at least ξm/2. -/
theorem step {S : Finset (Pt α)}
    (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow (F.outer C)))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * F.occupancy < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff)
    (hk : F.Covers C F.threshold K)
    (huse : ∀ T ∈ K, (x,r) ∈ T → ξ * T.card ≤ ((useful E p q T).card : ℝ))
    (hξ : 0 ≤ ξ) (hm : F.N^((99 : ℝ)/100) ≤ m)
    (hξm : F.N^((989 : ℝ)/1000) ≤ ξ*m)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hsize : m ≤ S.card) :
    F.Matched E r p q x y (F.nextRadius C) (ξ*m/2) := by
  have hC' : 0 ≤ C := by linarith [F.base_ge]
  have hR := hC'.trans (F.le_outer hC')
  have hthr := F.pos.threshold_le.mpr (hm.trans hsize)
  obtain ⟨T, hT, hxt, hst⟩ := hk.2 S hc hthr _ hz
  let A := useful E p q T
  have hA := F.cluster_mono (hk.1 _ hT) (show A ⊆ T from fun _ ha => (mem_useful.mp ha).1)
  have hxA : (x,r) ∈ A := mem_useful.mpr ⟨hxt, y,hxy⟩
  have hsizeA : ξ*m ≤ (A.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (hsize.trans (Nat.cast_le.mpr hst)) hξ).trans (huse T hT hxt)
  obtain ⟨B,hB,hyB,hsizeB,hpre⟩ := F.move_power he (hC.trans (F.le_outer hC')) hs
    hbig hwidth hxy hg hA hxA (hξm.trans hsizeA) (fun _ ha => (mem_useful.mp ha).2)
  have hsizeB' : (A.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hsizeB
  exact ⟨A,B,F.cluster_relax hA (F.le_outer hR),hB,hxA,hyB,
    by linarith [Nat.cast_nonneg (α := ℝ) A.card], by linarith, hpre⟩

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Propagate
/-! # Radii and size thresholds for one lifting round

The size at stage (i,j) allows i strong moves and j weak moves.
The seventh weak move checks an edge between reached vertices.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Clusters.Frame Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι)
variable {C σ θ ξ m : ℝ} {i j : ℕ}

def radii (C : ℝ) : ℕ → ℝ
  | 0 => C
  | i+1 => F.nextRadius (radii C i)

@[simp] lemma radii_zero (C : ℝ) : F.radii C 0 = C := rfl

lemma radii_succ (C : ℝ) (i : ℕ) : F.radii C (i+1) = F.nextRadius (F.radii C i) := rfl

lemma radii_ge (hC : 0 ≤ C) (i : ℕ) : C ≤ F.radii C i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (F.le_nextRadius (hC.trans ih))

lemma radii_mono (hC : 0 ≤ C) : Monotone (F.radii C) :=
  monotone_nat_of_le_succ fun i => F.le_nextRadius (hC.trans (F.radii_ge hC i))

def size (σ θ : ℝ) (i j : ℕ) : ℝ := σ * F.N * (θ/2)^i * (F.weak/2)^j

@[simp] lemma size_zero (σ θ : ℝ) : F.size σ θ 0 0 = σ * F.N := by simp [size]

lemma size_strong (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ (i+1) j = θ * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

lemma size_weak (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ i (j+1) = F.weak * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

/-- The chosen prime label at x lies in a sufficiently large cluster. -/
def reached (r : ℕ) (C m : ℝ) (x : α) : Prop :=
  ∃ S, F.Cluster C S ∧ (x,r) ∈ S ∧ m ≤ (S.card : ℝ)

/-- Simultaneous numeric hypotheses at one terminal radius. -/
structure Ready (C σ θ : ℝ) : Prop where
  hC : F.base ≤ C
  hN : 1 ≤ F.N
  hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000)
  hsmall : F.Small (F.grow (F.outer (F.radii C 11)))
  hwidth : (2 : ℝ) * F.occupancy < F.N^((989 : ℝ)/1000)
  hσ : F.weak ≤ σ
  hθ : F.weak ≤ θ
  upper : θ ≤ 1

variable [Fintype α] [DecidableEq α]

/-- The two movement conditions on retained edges at a single radius. -/
def Gate (E E' : Edges α) (V : Finset α) (r : ℕ) (ξ C : ℝ) : Prop :=
  ∃ K, F.Covers C F.threshold K ∧
    ∀ ⦃x y p q⦄, x ∈ V → y ∈ V → (p,q) ∈ E' x y →
      (p,q) ∈ E x y ∧ (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff ∧
      ∀ S ∈ K, (x,r) ∈ S → ξ * S.card ≤ ((useful E p q S).card : ℝ)

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Loss
/-! # The numerical losses in four strong and seven weak moves -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
namespace Chowla.CentralLift.Scheme.Ready

variable {α ι : Type*} {F : Scheme α ι} {C σ θ : ℝ} {i j : ℕ}

lemma pos (h : F.Ready C σ θ) : 0 < F.N := zero_lt_one.trans_le h.hN

lemma weak_pos (h : F.Ready C σ θ) : 0 < F.weak := Real.rpow_pos_of_pos h.pos _

lemma weak_one (h : F.Ready C σ θ) : F.weak ≤ 1 := h.hθ.trans h.upper

lemma theta_pos (h : F.Ready C σ θ) : 0 < θ := h.weak_pos.trans_le h.hθ

lemma nonneg (h : F.Ready C σ θ) : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1/10).trans (F.base_ge.trans h.hC)

lemma radius (h : F.Ready C σ θ) (i : ℕ) : F.base ≤ F.radii C i :=
  h.hC.trans (F.radii_ge h.nonneg i)

lemma small (h : F.Ready C σ θ) (hi : i ≤ 11) :
    F.Small (F.grow (F.outer (F.radii C i))) :=
  F.small_mono (F.monotone (F.outer_mono (F.radii_mono h.nonneg hi))) h.hsmall

lemma big (h : F.Ready C σ θ) : 8 ≤ F.N ^ ((28 : ℝ)/1000) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.hbig 3
  rw [← Real.rpow_mul_natCast h.pos.le] at he
  calc
    _ = (2:ℝ)^3 := by norm_num
    _ ≤ _ := he
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)

lemma weak_half (h : F.Ready C σ θ) : F.N ^ ((-4:ℝ)/10000) ≤ F.weak/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left h.hbig (Real.rpow_nonneg h.pos.le _)).trans ?_
  rw [← Real.rpow_add h.pos, show (-4:ℝ)/10000 + 3/10000 = -1/10000 by norm_num]
  exact le_rfl

lemma lower (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((995 : ℝ)/1000) ≤ F.size σ θ i j := by
  have hN := h.pos
  let z := F.N ^ ((-4 : ℝ)/10000)
  have hz : 0 ≤ z := Real.rpow_nonneg h.pos.le _
  have hz' : z ≤ θ/2 := h.weak_half.trans (div_le_div_of_nonneg_right h.hθ (by norm_num))
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  calc
    _ ≤ F.weak * F.N * z^i * z^j := by
      unfold z Scheme.weak Frame.weak
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le,
        show F.N^((-1:ℝ)/10000) * F.N = F.N^((-1:ℝ)/10000 + 1) by
          rw [Real.rpow_add hN, Real.rpow_one],
        ← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le h.hN (by linarith only [hi',hj'])
    _ ≤ _ := by
      unfold size
      apply mul_le_mul _ (pow_le_pow_left₀ hz h.weak_half j) (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hz hz' i) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h.hσ hN.le

lemma large (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((99 : ℝ)/100) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (99:ℝ)/100 ≤ 995/1000)).trans
    (h.lower hi hj)

lemma sufficient (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((989 : ℝ)/1000) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)).trans
    (h.large hi hj)

lemma size_pos (h : F.Ready C σ θ) (i j : ℕ) : 0 < F.size σ θ i j := by
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hn := h.pos
  unfold size
  positivity

lemma width_threshold (h : F.Ready C σ θ) : F.occupancy < F.threshold := by
  have ht := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)
  have hk : (2 : ℝ) * F.occupancy < F.threshold :=
    h.hwidth.trans_le (ht.trans (Nat.le_ceil _))
  have h' : 2 * F.occupancy < F.threshold := by exact_mod_cast hk
  omega

end Chowla.CentralLift.Scheme.Ready
end
end

-- Chowla.CentralLift.Reach
/-! # Transport through the four strong and six weak graph steps -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C σ θ ξ m m' : ℝ} {V S : Finset α} {E E' Es Ew : Edges α}
variable {T Ts Tw : α → α → ℝ} {i p q r n : ℕ} {x y : α}

/-- A selected edge suffices for a matched pair of clusters, without
any restriction on the route used to reach the source. -/
theorem matched_at (h : F.Ready C σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hg : F.Gate E E' V r ξ (F.radii C i))
    (hξ : 0 ≤ ξ) (hm : F.N^((99:ℝ)/100) ≤ m)
    (hm' : F.N^((989:ℝ)/1000) ≤ m') (hstep : m' = ξ*m/2)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p,q) ∈ E' x y)
    (hr : F.reached r (F.radii C i) m x) :
    F.Matched E r p q x y (F.radii C (i+1)) m' := by
  obtain ⟨K,hK,hg⟩ := hg
  obtain ⟨hxy',hgood,huse⟩ := hg hx hy hxy
  obtain ⟨A,hA,hz,hsize⟩ := hr
  have hpos : 0 ≤ F.N^((989:ℝ)/1000) := Real.rpow_nonneg h.pos.le _
  have hij : i ≤ 11 := by omega
  rw [hstep, radii_succ]
  exact F.step he (h.radius i) (h.small hij) h.big h.hwidth hxy'
    hgood hK huse hξ hm (by linarith) hA hz hsize

/-- Propagation in a graph of positive transitions, allowing a vertex to
remain fixed at any step. -/
theorem propagate_segment {a : ℕ} {m : ℕ → ℝ}
    (h : F.Ready C σ θ) (he : F.Respects E)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hlen : a+n ≤ 11)
    (hg : ∀ i < n, F.Gate E E' V r ξ (F.radii C (a+i)))
    (ht : ∀ ⦃x y⦄, 0 < T x y → Link E' V x y)
    (hl : ∀ i ≤ n, F.N^((99:ℝ)/100) ≤ m i)
    (hm : ∀ i < n, m (i+1) = ξ * m i / 2)
    (hstart : ∀ x ∈ S, F.reached r (F.radii C a) (m 0) x)
    (hx : Paths.Reaches T S n x) :
    F.reached r (F.radii C (a+n)) (m n) x := by
  induction n generalizing x with
  | zero => exact hstart x hx
  | succ n ih =>
    have hn : n < n+1 := Nat.lt_succ_self n
    have hprev : ∀ y, Paths.Reaches T S n y → F.reached r (F.radii C (a+n)) (m n) y :=
      fun _ hy => ih (by omega) (fun i hi => hg i (by omega))
        (fun i hi => hl i (by omega)) (fun i hi => hm i (by omega)) hy
    rcases hx with hx | ⟨y,hy,hxy⟩
    · obtain ⟨A,hA,hz,hsize⟩ := hprev x hx
      have hm0 := (Real.rpow_nonneg h.pos.le _).trans (hl n hn.le)
      have hdecr : m (n+1) ≤ m n := by
        rw [hm n hn]
        linarith only [mul_le_mul_of_nonneg_right hξ' hm0,hm0]
      exact ⟨A,F.cluster_relax hA (F.radii_mono h.nonneg (by omega)),hz,hdecr.trans hsize⟩
    · obtain ⟨hyV,hxV,⟨p,q⟩,hE⟩ := ht hxy
      have hlow := (Real.rpow_le_rpow_of_exponent_le h.hN
        (by norm_num : (989:ℝ)/1000 ≤ 99/100)).trans (hl (n+1) le_rfl)
      obtain ⟨_,B,_,hB,_,hz,_,hsize,_⟩ := F.matched_at h he (by omega : a+n ≤ 10)
        (hg n hn) hξ (hl n hn.le) hlow (hm n hn) hyV hxV hE (hprev y hy)
      exact ⟨B,hB,hz,hsize⟩

/-- A four-step strong route followed by a six-step weak route. -/
theorem propagate (h : F.Ready C σ θ) (he : F.Respects E)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 6, F.Gate E Ew V r F.weak (F.radii C (4+i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ*F.N) x)
    (hx : ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x) :
    F.reached r (F.radii C 10) (F.size σ θ 4 6) x := by
  obtain ⟨y, hy, hx⟩ := hx
  have hfirst : F.reached r (F.radii C 4) (F.size σ θ 4 0) y := by
    exact F.propagate_segment (a := 0) (m := fun i => F.size σ θ i 0) h he
      h.theta_pos.le h.upper (by decide) (fun i hi => by simpa using hgs i hi) hs
      (fun _ hi => h.large hi (by decide)) (fun _ _ => F.size_strong _ _ _ _)
      (fun z hz => by simpa using hstart z hz) hy
  exact F.propagate_segment (a := 4) (m := fun j => F.size σ θ 4 j) h he
    h.weak_pos.le h.weak_one (by decide) hgw hw
    (fun j hj => h.large le_rfl (by omega)) (fun _ _ => F.size_weak _ _ _ _)
    (fun z hz => (mem_singleton.mp hz).symm ▸ hfirst) hx

/-- The seventh weak step retains matching preimages for the comparison
of the two chosen roots. -/
theorem matched_last (h : F.Ready C σ θ) (he : F.Respects E)
    (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p,q) ∈ Ew x y)
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7) :=
  F.matched_at h he le_rfl hg h.weak_pos.le (h.large le_rfl (by decide))
    (h.sufficient le_rfl le_rfl) (F.size_weak σ θ 4 6) hx hy hxy hr

/-- At a reached regular vertex the regular union contains the incoming
and every outgoing cluster, simultaneously. -/
theorem last_union (h : F.Ready C σ θ)
    (hreg : F.Regular (F.radii C 11) F.threshold (x,r))
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    let U := F.through (F.radii C 11) F.threshold (x,r)
    (x,r) ∈ U ∧ F.Cluster F.limit U ∧
      ∀ T, F.Cluster (F.radii C 11) T → (x,r) ∈ T →
        F.size σ θ 4 7 ≤ (T.card : ℝ) → T ⊆ U := by
  obtain ⟨S,hS,hs,hsize⟩ := hr
  have hS' := F.cluster_relax hS (F.radii_mono h.nonneg (by decide : 10 ≤ 11))
  have hm := F.pos.threshold_le.mpr ((h.large le_rfl (by decide : 6 ≤ 7)).trans hsize)
  refine ⟨F.subset_through hS' hm hs hs,F.cluster_relax (F.through_cluster hreg) h.hsmall,?_⟩
  intro T hT hz ht
  exact F.subset_through hT (F.pos.threshold_le.mpr ((h.large le_rfl le_rfl).trans ht)) hz

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Paths
/-! # The marked comparison rule and the branch identities

The path relation records only nonconstant central coefficients. Right
horizontal factors are constant, so their alternating products contribute
only to degree zero. Paths have at most three comparisons, each scaled by
one additional prime. The uniqueness hypothesis concerns a single direct
comparison and a path on exactly the same two inputs.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- Marked horizontal uniqueness, in the form used for one lift.
Path n x y a b A compares g_x(at) to g_y(bt) through n links. -/
structure Marked {α ι : Type*} (F : Scheme α ι) where
  bad : α → Finset ℕ
  Path : ℕ → α → α → ℕ → ℕ → Coeff → Prop
  one : ∀ ⦃x y p q r c A⦄, p ∈ F.P → q ∈ F.P → r ∈ F.P →
    F.Comp F.limit (x,p) (y,q) c A → Path 1 x y (q*r) (p*r) (shift r A)
  append : ∀ ⦃n x y z a b d A B⦄, n ≤ 2 → Path n x y a b A → Path 1 y z b d B →
    Path (n+1) x z a d (A+B)
  unique : ∀ ⦃n x y p q b A B⦄, n ≤ 3 → p ∈ F.P → q ∈ F.P →
    p ∉ bad x → q ∉ bad x → Path 1 x y (p*q) b A → Path n x y (p*q) b B →
    ∀ i : ℕ, 0 < i → i ≤ F.pos.d → A i = B i

namespace Marked

variable {α ι : Type*} {F : Scheme α ι} (M : Marked F)
    {p q r s k : ℕ} {x y x' y' : α} {A B D L : Coeff} {a b c e : Hor ι}

/-- Triangle comparison. Repeated r=s is allowed and gives consistency
between different members with a common label. -/
lemma triangle (hk : k ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (hxr : r ∉ M.bad x) (hxs : s ∉ M.bad x)
    (hA : F.Comp F.limit (x,k) (x',r) a A)
    (hB : F.Comp F.limit (x,k) (y',s) b B)
    (hL : F.Comp F.limit (x',r) (y',s) e L) :
    Level F.pos.d k (shift r B - shift s A) := by
  have h₁ := M.one hk hr hs hA
  have h₂ := M.one hr hs hk hL
  rw [Nat.mul_comm s k,Nat.mul_comm r k] at h₂
  have hthree := M.append (by decide : 1 ≤ 2) h₁ h₂
  have hd := M.one hk hs hr hB
  rw [Nat.mul_comm s r] at hd
  intro i hi hdi
  have h := M.unique (by decide : 1+1 ≤ 3) hr hs hxr hxs hd hthree i hi hdi
  rw [Pi.sub_apply,h,Pi.add_apply,add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- The direct edge and the route via two matching branches. -/
lemma square (hk : k ∈ F.P) (hr : r ∈ F.P) (hp : p ∈ F.P) (hq : q ∈ F.P)
    (hxq : q ∉ M.bad x) (hxr : r ∉ M.bad x)
    (hD : F.Comp F.limit (x,p) (y,q) c D)
    (hA : F.Comp F.limit (x,k) (x',r) a A)
    (hB : F.Comp F.limit (y,k) (y',r) b B)
    (hL : F.Comp F.limit (x',p) (y',q) e L) :
    Level F.pos.d k (shift r D - shift q A + shift p B) := by
  have hd := M.one hp hq hr hD
  have h₁ := M.one hk hr hq hA
  have h₂ := M.one hp hq hk hL
  have h₃ := M.one hr hk hp (F.reverse hB)
  rw [Nat.mul_comm r q] at h₁
  rw [Nat.mul_comm q k] at h₂
  rw [Nat.mul_comm k p,Nat.mul_comm r p] at h₃
  have hpath := M.append (by decide : 1 + 1 ≤ 2) (M.append (by decide : 1 ≤ 2) h₁ h₂) h₃
  intro i hi hdi
  have h := M.unique (by decide : 1+1+1 ≤ 3) hq hr hxq hxr hd hpath i hi hdi
  rw [Pi.add_apply,Pi.sub_apply,h]
  refine ⟨L i, ?_⟩
  simp only [Pi.add_apply,shift,Pi.neg_apply]
  ring

end Marked
end Chowla.CentralLift
end
end
