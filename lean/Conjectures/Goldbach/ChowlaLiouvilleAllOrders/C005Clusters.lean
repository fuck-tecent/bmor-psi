import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C004Lift

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Clusters.Packing
/-! # Packing finite sets of labelled points

An ordered pair of points with unequal labels can occur in at most one
member of a weakly intersecting family. The estimates are in natural
numbers and keep the threshold on the left.
-/

noncomputable section
open Finset
namespace Chowla.Clusters

variable {α : Type*}

abbrev Pt (α : Type*) := α × ℕ

/-- Ordered pairs bearing distinct labels. -/
def cross (S : Finset (Pt α)) : Finset (Pt α × Pt α) :=
  (S ×ˢ S).filter fun z => z.1.2 ≠ z.2.2

def Strong (S T : Finset (Pt α)) : Prop := ¬Disjoint (cross S) (cross T)

lemma strong_iff {S T : Finset (Pt α)} :
    Strong S T ↔ ∃ u ∈ S, u ∈ T ∧ ∃ v ∈ S, v ∈ T ∧ u.2 ≠ v.2 := by
  rw [Strong, not_disjoint_iff]
  constructor
  · rintro ⟨⟨u,v⟩, hS, hT⟩
    simp only [cross, mem_filter, mem_product] at hS hT
    exact ⟨u, hS.1.1, hT.1.1, v, hS.1.2, hT.1.2, hS.2⟩
  · rintro ⟨u, hu, hu', v, hv, hv', hne⟩
    exact ⟨(u,v), by simp [cross, hu, hv, hne], by simp [cross, hu', hv', hne]⟩

lemma Strong.symm {S T : Finset (Pt α)} (h : Strong S T) : Strong T S :=
  fun hd => h hd.symm

/-- A maximal packing built in decreasing size order. -/
theorem greedy [DecidableEq α] (C : Finset (Finset (Pt α))) (hC : ∀ S ∈ C, Strong S S) :
    ∃ F ⊆ C, (F : Set (Finset (Pt α))).PairwiseDisjoint cross ∧
      ∀ S ∈ C, ∃ T ∈ F, Strong S T ∧ S.card ≤ T.card := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨T, hT, hmax⟩ := C.exists_max_image card h
    let R := C.filter fun S => ¬Strong S T
    have hR : R ⊆ C := filter_subset _ _
    have hTR : T ∉ R := fun ht => (mem_filter.mp ht).2 (hC T hT)
    have hs : R ⊂ C := ⟨hR, fun h' => hTR (h' hT)⟩
    obtain ⟨G, hG, hpair, hdom⟩ := ih R hs (fun S hS => hC S (hR hS))
    refine ⟨insert T G, insert_subset hT (hG.trans hR), ?_, ?_⟩
    · intro S hS U hU hne
      rcases mem_insert.mp hS with rfl | hS' <;> rcases mem_insert.mp hU with rfl | hU'
      · exact (hne rfl).elim
      · exact (not_not.mp (mem_filter.mp (hG hU')).2).symm
      · exact not_not.mp (mem_filter.mp (hG hS')).2
      · exact hpair hS' hU' hne
    · intro S hS
      by_cases hst : Strong S T
      · exact ⟨T, mem_insert_self _ _, hst, hmax S hS⟩
      obtain ⟨U, hU, hu⟩ := hdom S (mem_filter.mpr ⟨hS, hst⟩)
      exact ⟨U, mem_insert_of_mem hU, hu⟩

/-- A uniform bound for the size of each label fibre. -/
def Thin (S : Finset (Pt α)) (L : ℕ) : Prop :=
  ∀ p : ℕ, (S.filter fun z => z.2 = p).card ≤ L

lemma Thin.mono {S T : Finset (Pt α)} {L : ℕ} (h : Thin T L) (hst : S ⊆ T) : Thin S L :=
  fun p => (card_le_card (filter_subset_filter _ hst)).trans (h p)

lemma Thin.card_le_of_weak [DecidableEq α] {S T : Finset (Pt α)} {L : ℕ}
    (hs : Thin S L) (hw : ¬Strong S T) : (S ∩ T).card ≤ L := by
  rcases (S ∩ T).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  refine le_trans (card_le_card ?_) (hs x.2)
  intro y hy
  obtain ⟨hyS,hyT⟩ := mem_inter.mp hy
  refine mem_filter.mpr ⟨hyS, ?_⟩
  exact by_contra fun hne => hw (strong_iff.mpr
    ⟨y, hyS, hyT, x, (mem_inter.mp hx).1, (mem_inter.mp hx).2, hne⟩)

lemma Thin.cross_lower [DecidableEq α] {S : Finset (Pt α)} {L : ℕ}
    (hs : Thin S L) (hL : 2*L ≤ S.card) : S.card^2 ≤ 2*(cross S).card := by
  let T := (S ×ˢ S).filter fun z => ¬z.1.2 ≠ z.2.2
  have he : (cross S).card + T.card = S.card * S.card := by
    rw [← card_product]
    exact card_filter_add_card_filter_not _
  have ht : T.card ≤ L*S.card := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun z hz => (mem_product.mp (mem_filter.mp hz).1).1) L ?_
    intro u hu
    apply le_trans _ (hs u.2)
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      obtain ⟨hT, heq⟩ := mem_filter.mp hz
      obtain ⟨hS, hne⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨(mem_product.mp hS).2, heq ▸ (not_not.mp hne).symm⟩
    · intro v hv w hw heq
      exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) heq
  nlinarith only [he, ht, Nat.mul_le_mul_right S.card hL]

lemma Thin.strong_self [DecidableEq α] {S : Finset (Pt α)} {L : ℕ} (hs : Thin S L)
    (hL : 2*L ≤ S.card) (hS : 0 < S.card) : Strong S S := by
  have he := hs.cross_lower hL
  have hm : 0 < (cross S).card := by nlinarith
  obtain ⟨a, ha⟩ := card_pos.mp hm
  exact not_disjoint_iff.mpr ⟨a, ha, ha⟩

lemma packing_bound [DecidableEq α] (F : Finset (Finset (Pt α))) (t : ℕ)
    (hp : (F : Set (Finset (Pt α))).PairwiseDisjoint cross)
    (hm : ∀ S ∈ F, t^2 ≤ 2*(cross S).card) :
    F.card*t^2 ≤ 2*(F.biUnion cross).card := by
  rw [card_biUnion hp, mul_sum]
  have hh := sum_le_sum hm
  rw [sum_const_nat (m := t^2) (fun _ _ => rfl)] at hh
  exact hh

end Chowla.Clusters
end

-- Chowla.Clusters.Basic
/-! # Geometry of labelled real points

The diameter test uses the unnormalized locations pX and real
representatives of phases modulo one. Its two inequalities are
exactly the location and frequency bounds of §A.24.
-/

noncomputable section

noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters

structure Frame (α : Type*) where
  d : ℕ
  Q : ℝ
  H : ℝ
  P : Finset ℕ
  X : α → ℝ
  φ : α → ℝ
  hQ : 1 ≤ Q
  hH : 0 < H
  prime : ∀ p ∈ P, p.Prime
  band : ∀ p ∈ P, Q ≤ p ∧ (p : ℝ) ≤ 2*Q
  sep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|

/-- Maximum number of positions of one label in a window of radius CQ. -/
def width (C : ℝ) : ℕ := ⌊2*C⌋₊ + 1

lemma width_mono {C D : ℝ} (h : C ≤ D) : width C ≤ width D :=
  Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1

lemma width_pos (C : ℝ) : 0 < width C := Nat.succ_pos _

namespace Frame

variable {α : Type*} (F : Frame α)

def loc (z : Pt α) : ℝ := z.2 * F.X z.1

def D (C : ℝ) (u v : Pt α) : Prop :=
  |F.loc u - F.loc v| ≤ C * F.Q ∧
  Near ((v.2 : ℝ)^F.d * F.φ u.1 - (u.2 : ℝ)^F.d * F.φ v.1) (C / F.H)

def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ F.P) ∧ (∀ u ∈ S, ∀ v ∈ S, F.D C u v)

/-- A common dilation of the radius for joining and for transport. -/
def grow (C : ℝ) : ℝ := 6 * (2 : ℝ)^F.d * C

/-- Explicit smallness sufficient for all coprimality arguments at radius C. -/
def Small (C : ℝ) : Prop :=
  2 * (2*F.Q)^F.d * (3 * (2*F.Q)^F.d * (C / F.H)) < 1

lemma Qpos : 0 < F.Q := lt_of_lt_of_le zero_lt_one F.hQ

lemma label_pos {p : ℕ} (hp : p ∈ F.P) : (0 : ℝ) < p :=
  F.Qpos.trans_le (F.band p hp).1

lemma grow_ge {C : ℝ} (hC : 0 ≤ C) : 6*C ≤ F.grow C := by
  have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := F.d)
  exact mul_le_mul_of_nonneg_right (by linarith) hC

lemma le_grow {C : ℝ} (hC : 0 ≤ C) : C ≤ F.grow C :=
  le_trans (by linarith : C ≤ 6*C) (F.grow_ge hC)

lemma grow_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ F.grow C := hC.trans (F.le_grow hC)

lemma small_mono {C R : ℝ} (h : C ≤ R) (hs : F.Small R) : F.Small C := by
  have hq := F.Qpos
  have hh := F.hH
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hh.le) (by positivity))
    (by positivity)) hs

lemma symm {C : ℝ} {u v : Pt α} (h : F.D C u v) : F.D C v u := by
  refine ⟨by rw [abs_sub_comm]; exact h.1, ?_⟩
  simpa only [neg_sub] using h.2.neg

lemma D_mono {C R : ℝ} {u v : Pt α} (h : F.D C u v) (hle : C ≤ R) : F.D R u v :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle F.Qpos.le),
    h.2.mono (div_le_div_of_nonneg_right hle F.hH.le)⟩

lemma cluster_mono {C : ℝ} {S T : Finset (Pt α)} (h : F.Cluster C S) (ht : T ⊆ S) :
    F.Cluster C T :=
  ⟨fun z hz => h.1 z (ht hz), fun u hu v hv => h.2 u (ht hu) v (ht hv)⟩

variable {C : ℝ}

lemma card_loc (S : Finset α) {p : ℕ} (hp : p ∈ F.P) (a : ℝ)
    (h : ∀ x ∈ S, |(p : ℝ) * F.X x - a| ≤ C * F.Q) :
    S.card ≤ width C := by
  let f (x : α) := F.X x - a / p + C
  have hi (x) (hx : x ∈ S) : 0 ≤ f x ∧ f x ≤ 2*C := by
    have hc := (abs_nonneg _).trans (h x hx)
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hc F.Qpos
    have hm := (h x hx).trans (mul_le_mul_of_nonneg_left (F.band p hp).1 hC)
    have hxx : |F.X x - a / p| ≤ C := by
      apply le_of_mul_le_mul_left _ (F.label_pos hp)
      rw [← abs_of_pos (F.label_pos hp), ← abs_mul, abs_of_pos (F.label_pos hp),
        mul_sub, mul_div_cancel₀ _ (F.label_pos hp).ne', mul_comm (p : ℝ) C]
      exact hm
    obtain ⟨hl, hu⟩ := abs_le.mp hxx
    unfold f
    constructor <;> linarith
  rw [← card_range (width C)]
  apply card_le_card_of_injOn (fun x => ⌊f x⌋₊)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hi x hx).2))
  · intro x hx y hy he
    change ⌊f x⌋₊ = ⌊f y⌋₊ at he
    have hl := Nat.floor_le (hi x hx).1
    have hu := Nat.lt_floor_add_one (f x)
    rw [he] at hl hu
    have hv := Nat.floor_le (hi y hy).1
    have hw := Nat.lt_floor_add_one (f y)
    by_contra hne
    apply (F.sep x y hne).not_gt
    have heq : F.X x - F.X y = f x - f y := by unfold f; ring
    rw [heq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma thin_loc (S : Finset (Pt α)) (a : ℝ)
    (hl : ∀ z ∈ S, z.2 ∈ F.P) (h : ∀ z ∈ S, |F.loc z - a| ≤ C*F.Q) :
    Thin S (width C) := by
  classical
  intro p
  by_cases hp : p ∈ F.P
  · let T := S.filter fun z => z.2 = p
    have hi : Set.InjOn Prod.fst (T : Set (Pt α)) := by
      intro z hz w hw he
      exact Prod.ext he ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    rw [← card_image_of_injOn hi]
    apply F.card_loc _ hp a
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    rw [← (mem_filter.mp hz).2]
    exact h z (mem_filter.mp hz).1
  · have he : S.filter (fun z => z.2 = p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact hp ((mem_filter.mp hz).2 ▸ hl z (mem_filter.mp hz).1)
    simp [he]

lemma thin_cluster {S : Finset (Pt α)} (hc : F.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · intro p
    simp
  exact F.thin_loc S (F.loc z) hc.1 fun u hu => (hc.2 u hu z hz).1

variable [Fintype α]

def pool : Finset (Pt α) := univ ×ˢ F.P

@[simp] lemma mem_pool {z : Pt α} : z ∈ F.pool ↔ z.2 ∈ F.P := by simp [pool]

@[simp] lemma card_pool : F.pool.card = Fintype.card α * F.P.card := by simp [pool]

def window (C a : ℝ) : Finset (Pt α) :=
  F.pool.filter fun z => |F.loc z - a| ≤ C * F.Q

@[simp] lemma mem_window {z : Pt α} {a : ℝ} :
    z ∈ F.window C a ↔ z.2 ∈ F.P ∧ |F.loc z - a| ≤ C * F.Q := by
  simp [window]

lemma card_window (C a : ℝ) :
    (F.window C a).card ≤ width C * F.P.card := by
  have hl : ∀ z ∈ F.window C a, z.2 ∈ F.P := fun _ h => (F.mem_window.mp h).1
  have ht := F.thin_loc (F.window C a) a hl (fun _ h => (F.mem_window.mp h).2)
  exact card_le_mul_card_image_of_maps_to (f := Prod.snd) hl _ (fun p _ => ht p)

end Frame
end Chowla.Clusters
end
end

-- Chowla.Clusters.Geometry
/-! # Coprime geometry of clusters

Three facts are used in the covering and movement arguments. Two
common neighbours of different labels certify proximity. A failed
transport determines its first label uniquely. A cluster through
a marked label has a simultaneous root with a sharp error.
-/

noncomputable section

noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ} {p q r s : ℕ}

/-- Upper bound on the multiplier from a single prime label. -/
def scale : ℝ := (2*F.Q)^F.d

def err (C : ℝ) : ℝ := 3 * F.scale * (C / F.H)

lemma scale_ge : 1 ≤ F.scale :=
  one_le_pow₀ (by linarith [F.hQ] : 1 ≤ 2*F.Q)

lemma power_le (hp : p ∈ F.P) : (p : ℝ)^F.d ≤ F.scale :=
  pow_le_pow_left₀ (Nat.cast_nonneg p) (F.band p hp).2 F.d

lemma power_ge (hp : p ∈ F.P) : F.Q^F.d ≤ (p : ℝ)^F.d :=
  pow_le_pow_left₀ F.Qpos.le (F.band p hp).1 F.d

lemma pow_pair (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q) :
    Nat.Coprime (p^F.d) (q^F.d) :=
  (((Nat.coprime_primes (F.prime p hp) (F.prime q hq)).mpr hne).pow_left _).pow_right _

lemma err_le (hp : p ∈ F.P) (hC : 0 ≤ C) : F.err C / (p : ℝ)^F.d ≤ F.grow C / F.H := by
  have hH := F.hH
  have hp' := F.label_pos hp
  have hQ := F.Qpos
  apply (div_le_iff₀ (pow_pos hp' F.d)).mpr
  calc
    _ = (3 * (2 : ℝ)^F.d * C / F.H) * F.Q^F.d := by
      unfold err scale
      rw [mul_pow]
      ring
    _ ≤ _ := by
      unfold grow
      apply mul_le_mul _ (F.power_ge hp) (by positivity) (by positivity)
      apply div_le_div_of_nonneg_right _ hH.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hC

/-- Compatibility with a second accurate congruence rules out a wrong branch. -/
lemma unzoom {a ε η : ℝ} (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q)
    (hs : F.Small C) (hε : ε ≤ F.err C) (hη : η ≤ F.err C)
    (h : Near ((p : ℝ)^F.d * a) ε) (h' : Near ((q : ℝ)^F.d * a) η) :
    Near a (ε / (p : ℝ)^F.d) := by
  have hsm : (q : ℝ)^F.d * ε + (p : ℝ)^F.d * η < 1 := by
    calc
      _ ≤ F.scale * F.err C + F.scale * F.err C := by
        have hh := zero_le_one.trans F.scale_ge
        exact add_le_add (mul_le_mul (F.power_le hq) hε h.nonneg hh)
          (mul_le_mul (F.power_le hp) hη h'.nonneg hh)
      _ = 2 * F.scale * F.err C := by ring
      _ < _ := hs
  have hp' : 0 < p^F.d := pow_pos (F.prime p hp).pos _
  rw [← Nat.cast_pow] at h ⊢
  rw [← Nat.cast_pow] at h'
  exact Near.coprime hp' (F.pow_pair hp hq hne) h h' (by simpa only [Nat.cast_pow] using hsm)

lemma cancel {a : ℝ} (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q)
    (hs : F.Small C) (hC : 0 ≤ C)
    (h : Near ((p : ℝ)^F.d * a) (F.err C))
    (h' : Near ((q : ℝ)^F.d * a) (F.err C)) :
    Near a (F.grow C / F.H) :=
  (F.unzoom hp hq hne hs le_rfl le_rfl h h').mono (F.err_le hp hC)

lemma one_common {u v a : Pt α} (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P)
    (hua : F.D C u a) (hva : F.D C v a) :
    Near ((a.2 : ℝ)^F.d * ((v.2 : ℝ)^F.d * F.φ u.1 - (u.2 : ℝ)^F.d * F.φ v.1))
      (F.err C) := by
  have he := (hua.2.pow_mul v.2 F.d).sub (hva.2.pow_mul u.2 F.d)
  convert he.mono (η := F.err C) ?_ using 1
  · ring
  · unfold err
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hua.2.nonneg
    linarith [F.power_le hu, F.power_le hv, F.scale_ge]

/-- Two different common labels force a small unscaled phase discrepancy. -/
theorem common {u v a b : Pt α} (hs : F.Small C) (hC : 0 ≤ C)
    (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P) (ha : a.2 ∈ F.P) (hb : b.2 ∈ F.P)
    (hne : a.2 ≠ b.2) (hua : F.D C u a) (hva : F.D C v a)
    (hub : F.D C u b) (hvb : F.D C v b) : F.D (F.grow C) u v := by
  refine ⟨?_, F.cancel ha hb hne hs hC (F.one_common hu hv hua hva)
    (F.one_common hu hv hub hvb)⟩
  apply (abs_sub_le _ (F.loc a) _).trans
  apply (add_le_add hua.1 (F.symm hva).1).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [F.grow_ge hC]) F.Qpos.le

/-- Merging strongly intersecting clusters. -/
theorem between {S T : Finset (Pt α)} {u v : Pt α}
    (hs : F.Small C) (hC : 0 ≤ C) (hS : F.Cluster C S) (hT : F.Cluster C T)
    (h : Strong S T) (hu : u ∈ S) (hv : v ∈ T) : F.D (F.grow C) u v := by
  obtain ⟨a, ha, ha', b, hb, hb', hne⟩ := strong_iff.mp h
  exact F.common hs hC (hS.1 u hu) (hT.1 v hv) (hS.1 a ha) (hS.1 b hb) hne
    (hS.2 u hu a ha) (hT.2 v hv a ha') (hS.2 u hu b hb) (hT.2 v hv b hb')

/-- Choosing a lift of one phase using a coprime label. -/
lemma first_root {x y : α} (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q)
    (hxy : F.D C (x,p) (y,q)) :
    ∃ β : ℝ, Near ((p : ℝ)^F.d * β - F.φ x) 0 ∧
      Near ((q : ℝ)^F.d * β - F.φ y) ((C / F.H) / (p : ℝ)^F.d) := by
  obtain ⟨k, hk⟩ := hxy.2
  change |(q : ℝ)^F.d * F.φ x - (p : ℝ)^F.d * F.φ y - k| ≤ C / F.H at hk
  let m := q^F.d
  let n := p^F.d
  let a := m.gcdA n * k
  let b := m.gcdB n * k
  have hab : (q : ℝ)^F.d * a + (p : ℝ)^F.d * b = k := by
    have hbez : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, (F.pow_pair hq hp hne.symm).gcd_eq_one, Nat.cast_one]
    have hk' : (m : ℤ) * a + (n : ℤ) * b = k := by
      unfold a b
      linear_combination k * hbez
    have he : (m : ℝ) * a + (n : ℝ) * b = k := by exact_mod_cast hk'
    simpa only [m, n, Nat.cast_pow] using he
  let β := (F.φ x - a) / (p : ℝ)^F.d
  have hpos := pow_pos (F.label_pos hp) F.d
  have hb : (p : ℝ)^F.d * β = F.φ x - a := mul_div_cancel₀ _ hpos.ne'
  refine ⟨β, Near.of_eq (-a) (by rw [Int.cast_neg, hb]; ring), b, ?_⟩
  rw [le_div_iff₀' hpos, ← abs_of_pos hpos, ← abs_mul]
  have he : (p : ℝ)^F.d * ((q : ℝ)^F.d * β - F.φ y - b) =
      (q : ℝ)^F.d * F.φ x - (p : ℝ)^F.d * F.φ y - k := by
    linear_combination (q : ℝ)^F.d * hb - hab
  rw [he]
  exact hk

lemma error_aux (hp : p ∈ F.P) (hr : r ∈ F.P) (hC : 0 ≤ C) :
    (r : ℝ)^F.d * ((C / F.H) / (p : ℝ)^F.d) + C/F.H ≤ F.err C := by
  have hε := div_nonneg hC F.hH.le
  have hpow : 1 ≤ (p : ℝ)^F.d := one_le_pow₀ (F.hQ.trans (F.band p hp).1)
  have h := mul_le_mul (F.power_le hr) (div_le_self hε hpow)
    (div_nonneg hε (zero_le_one.trans hpow)) (zero_le_one.trans F.scale_ge)
  refine (add_le_add_left h _).trans ?_
  unfold err
  nlinarith only [hε, mul_le_mul_of_nonneg_right F.scale_ge hε]

/-- A root chosen at the marked point serves the entire cluster. -/
theorem root {S : Finset (Pt α)} {x : α}
    (hs : F.Small C) (hc : F.Cluster C S) (hx : (x,p) ∈ S) (hstrong : Strong S S) :
    ∃ β : ℝ, Near ((p : ℝ)^F.d * β - F.φ x) 0 ∧
      ∀ z ∈ S, Near ((z.2 : ℝ)^F.d * β - F.φ z.1) (C / (F.H * F.Q^F.d)) := by
  obtain ⟨u, hu, _, v, hv, _, huv⟩ := strong_iff.mp hstrong
  have hother : ∃ w ∈ S, p ≠ w.2 := by
    by_cases he : p = u.2
    · exact ⟨v, hv, he ▸ huv⟩
    · exact ⟨u, hu, he⟩
  obtain ⟨⟨y,q⟩, hy, hpq⟩ := hother
  have hp := hc.1 (x,p) hx
  have hq := hc.1 (y,q) hy
  obtain ⟨β, hβ, hβ'⟩ := F.first_root hp hq hpq (hc.2 _ hx _ hy)
  refine ⟨β, hβ, ?_⟩
  intro z hz
  have hpz := hc.2 (x,p) hx z hz
  have hqz := hc.2 (y,q) hy z hz
  have hC := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hpz.1) F.Qpos
  let a := (z.2 : ℝ)^F.d * β - F.φ z.1
  have h1 : Near ((p : ℝ)^F.d * a) (C/F.H) := by
    have ht := (hβ.pow_mul z.2 F.d).add hpz.2
    rw [mul_zero, zero_add] at ht
    convert ht using 1
    unfold a
    dsimp only
    ring
  have h2 : Near ((q : ℝ)^F.d * a) (F.err C) := by
    have ht := (hβ'.pow_mul z.2 F.d).add hqz.2
    convert ht.mono (F.error_aux hp (hc.1 z hz) hC) using 1
    unfold a
    dsimp only
    ring
  have he : C/F.H ≤ F.err C := by
    unfold err
    exact le_mul_of_one_le_left h1.nonneg (by linarith [F.scale_ge])
  refine (F.unzoom hp hq hpq hs he le_rfl h1 h2).mono ?_
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left h1.nonneg (pow_pos F.Qpos _) (F.power_ge hp)

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Square
/-! # Uniqueness of the exceptional prime in a transport square -/

noncomputable section
noncomputable section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ} {p q : ℕ} {u v : Pt α}

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x,p) (u.1,q) ∧
      F.D C (x',p) (v.1,q) ∧ F.D C (x,u.2) (x',v.2)

lemma corner_phase (h : F.Corner C p u v) :
    Near ((p : ℝ)^F.d * ((v.2 : ℝ)^F.d * F.φ u.1 - (u.2 : ℝ)^F.d * F.φ v.1))
      (F.err C) := by
  obtain ⟨_, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  have he := ((hxy.2.pow_mul q F.d).sub (hxu.2.pow_mul v.2 F.d)).add
    (hyv.2.pow_mul u.2 F.d)
  convert he.mono (η := F.err C) ?_ using 1
  · dsimp only
    ring
  · unfold err
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hxy.2.nonneg
    linarith only [F.power_le hu, F.power_le hv, F.power_le hq]

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6*C)*F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x,u.2) - F.loc (y,v.2)
  let b := F.loc (x,p) - F.loc (u.1,q)
  let c := F.loc (y,p) - F.loc (v.1,q)
  have hC : 0 ≤ C*F.Q := (abs_nonneg _).trans hxu.1
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C*F.Q) :
      |d * z| ≤ 2*F.Q * (C*F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.band d hd).2 hz (abs_nonneg _) (by have := F.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p*a - u.2*b + v.2*c := by
    unfold a b c loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ)*a - u.2*b + v.2*c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ)*a| + |(u.2 : ℝ)*b| + |(v.2 : ℝ)*c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) :=
      (add_le_add) (add_le_add (hscaled p hp a hxy.1) (hscaled _ hu b hxu.1))
        (hscaled _ hv c hyv.1)
    _ = _ := by ring

/-- The first label is unique if the fourth side fails the enlarged test. -/
theorem corner_unique (hs : F.Small C) (hC : 0 ≤ C)
    (h : F.Corner C p u v) (h' : F.Corner C q u v) (hbad : ¬ F.D (F.grow C) u v) :
    p = q := by
  by_contra hne
  exact hbad ⟨(F.corner_loc h).trans (mul_le_mul_of_nonneg_right (F.grow_ge hC) F.Qpos.le),
    F.cancel h.1 h'.1 hne hs hC (F.corner_phase h) (F.corner_phase h')⟩

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Enlarge
/-! # Greedy clusters and their enlargements -/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ} {t : ℕ}

/-- Two applications of the geometric gluing estimate. -/
def outer (C : ℝ) := F.grow (F.grow C)

lemma le_outer (hC : 0 ≤ C) : C ≤ F.outer C :=
  (F.le_grow hC).trans (F.le_grow (F.grow_nonneg hC))

/-- At the chosen threshold each candidate meets itself strongly. -/
lemma strong_self {S : Finset (Pt α)} (hc : F.Cluster C S)
    (ht : 2 * width C ≤ t) (hS : t ≤ S.card) : Strong S S := by
  have hL := ht.trans hS
  have _ := width_pos C
  exact (F.thin_cluster hc).strong_self hL (by omega)

variable [Fintype α]

def candidates (C : ℝ) (t : ℕ) : Finset (Finset (Pt α)) :=
  F.pool.powerset.filter fun S => F.Cluster C S ∧ t ≤ S.card

lemma mem_candidates {S : Finset (Pt α)} :
    S ∈ F.candidates C t ↔ F.Cluster C S ∧ t ≤ S.card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => F.mem_pool.mpr (h.1.1 z hz)), h⟩

variable [DecidableEq α]

def enlarge (C : ℝ) (t : ℕ) (R : Finset (Pt α)) : Finset (Pt α) :=
  ((F.candidates C t).filter fun S => Strong S R).biUnion id

lemma mem_enlarge {R : Finset (Pt α)} {z : Pt α} :
    z ∈ F.enlarge C t R ↔ ∃ S ∈ F.candidates C t, Strong S R ∧ z ∈ S := by
  simp only [enlarge, mem_biUnion, mem_filter, id, and_assoc]

lemma subset_enlarge {R : Finset (Pt α)} (ht : 2 * width C ≤ t)
    (hR : R ∈ F.candidates C t) : R ⊆ F.enlarge C t R := by
  obtain ⟨hc,hm⟩ := F.mem_candidates.mp hR
  exact fun _ h => F.mem_enlarge.mpr ⟨R, hR, F.strong_self hc ht hm, h⟩

/-- Every large candidate meeting a seed strongly can be adjoined at once. -/
theorem enlarge_cluster {R : Finset (Pt α)} (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : 2 * width C ≤ t) (hR : R ∈ F.candidates C t) :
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
    obtain ⟨a, ha, -, b, hb, -, hne⟩ := strong_iff.mp (F.strong_self hr ht hm)
    exact F.common h₁ (F.grow_nonneg hC) (hcS.1 _ hx) (hcT.1 _ hy)
      (hr.1 _ ha) (hr.1 _ hb) hne
      (F.between h₀ hC hcS hr hSR hx ha) (F.between h₀ hC hcT hr hTR hy ha)
      (F.between h₀ hC hcS hr hSR hx hb) (F.between h₀ hC hcT hr hTR hy hb)

/-- A packing together with its domination property. -/
structure Seeds (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) : Prop where
  sub : G ⊆ F.candidates C t
  pair : (G : Set (Finset (Pt α))).PairwiseDisjoint cross
  dominates : ∀ S ∈ F.candidates C t, ∃ T ∈ G, Strong S T ∧ S.card ≤ T.card

lemma exists_seeds (ht : 2 * width C ≤ t) : ∃ G, F.Seeds C t G := by
  have he : ∀ S ∈ F.candidates C t, Strong S S := by
    intro S hS
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    exact F.strong_self hc ht hm
  obtain ⟨G, hG, hp, hd⟩ := greedy _ he
  exact ⟨G, hG, hp, hd⟩

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Witness
/-! # Witnesses to failure of movement along an edge

Rows are (input vertex, output vertex, carried prime label). The two
counts are defined on the larger set of all geometrically allowed
arcs, independently of the chosen subgraph.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters

abbrev Arc (α : Type*) := α × State α
abbrev Row (α : Type*) := α × α × ℕ

namespace Frame

variable {α : Type*} (F : Frame α) {C : ℝ}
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

omit [Fintype α] in
/-- Restriction to two successive location windows bounds a fibre, even
when the second window depends on the first vertex. -/
lemma fibre_pair {ι : Type*} (S : Finset ι) (f g : ι → α)
    (a : ℝ) (b : α → ℝ) (hp : p ∈ F.P) (hq : q ∈ F.P)
    (hf : ∀ z ∈ S, |(p : ℝ)*F.X (f z) - a| ≤ C*F.Q)
    (hg : ∀ z ∈ S, |(q : ℝ)*F.X (g z) - b (f z)| ≤ C*F.Q)
    (hinj : ∀ z ∈ S, ∀ z' ∈ S, f z = f z' → g z = g z' → z = z') :
    S.card ≤ (width C)^2 := by
  have hfirst : (S.image f).card ≤ width C := by
    refine F.card_loc _ hp a ?_
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact hf z hz
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul_left _ hfirst)
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ hz => mem_image_of_mem f hz)
  intro x _
  let T := S.filter fun z => f z = x
  have hi : Set.InjOn g (T : Set ι) := by
    intro z hz z' hz' he
    obtain ⟨h₁,e₁⟩ := mem_filter.mp hz
    obtain ⟨h₂,e₂⟩ := mem_filter.mp hz'
    exact hinj z h₁ z' h₂ (e₁.trans e₂.symm) he
  rw [← card_image_of_injOn hi]
  apply F.card_loc _ hq (b x)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact he ▸ hg z hz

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

end Frame
end Chowla.Clusters
end
end

-- Chowla.Clusters.Density
/-! # Keeping track of overlap counts

The packing estimate is applied once to all ordered pairs and once
to the points in a single window. Multiplying the two estimates gives
the fourth power of the size threshold.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

lemma cross_card (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    ∀ S ∈ G, t^2 ≤ 2 * (cross S).card := by
  intro S hS
  obtain ⟨hc, hm⟩ := F.mem_candidates.mp (hG.sub hS)
  exact (Nat.pow_le_pow_left hm _).trans ((F.thin_cluster hc).cross_lower (ht.trans hm))

lemma pack_total (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    G.card*t^2 ≤ 2*(width C * F.P.card * F.pool.card) := by
  apply (packing_bound G t hG.pair (F.cross_card ht hG)).trans
  apply Nat.mul_le_mul_left
  have hxy (z : Pt α × Pt α) (hz : z ∈ G.biUnion cross) :
      z.1 ∈ F.pool ∧ z.2 ∈ F.window C (F.loc z.1) := by
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hz).1
    have hc := (F.mem_candidates.mp (hG.sub hS)).1
    exact ⟨F.mem_pool.mpr (hc.1 _ hu), F.mem_window.mpr ⟨hc.1 _ hv, (hc.2 _ hv _ hu).1⟩⟩
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun z hz => (hxy z hz).1)
  intro u hu
  apply le_trans _ (F.card_window C (F.loc u))
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact he ▸ (hxy z hz).2
  · intro z hz w hw he
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card*t^2 ≤ 2*(width (2*F.outer C) * F.P.card)^2 := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : (H : Set (Finset (Pt α))).PairwiseDisjoint cross :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  apply (packing_bound H t hd (fun T hT => F.cross_card ht hG T (hHG hT))).trans
  apply Nat.mul_le_mul_left
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  obtain ⟨a, ha⟩ := card_pos.mp ((width_pos C).trans_le (by omega : width C ≤ S.card))
  let W := F.window (2*F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (h₂.2 _ hv' _ hzT).1 (h₁.2 _ hzS _ ha').1).trans
    exact le_of_eq (by ring)
  calc
    _ ≤ (W ×ˢ W).card := by
      apply card_le_card
      intro z hz
      obtain ⟨T, hT, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨hsub _ hT hu, hsub _ hT hv⟩
    _ ≤ _ := by
      rw [card_product, ← sq]
      exact Nat.pow_le_pow_left (F.card_window _ _) 2

/-- Total cost of all weak intersections of touching enlargements. -/
def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * width (F.outer C)

def packConst (C : ℝ) : ℕ :=
  4 * width C * (width (2 * F.outer C))^2 * width (F.outer C)

theorem cost_le (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
    (hG : F.Seeds C t G) :
    F.cost C t G * t^4 ≤ F.packConst C * Fintype.card α * F.P.card^4 := by
  let M := 2 * (width (2 * F.outer C) * F.P.card)^2 * width (F.outer C)
  have hlocal : F.cost C t G * t^2 ≤ G.card * M := by
    unfold cost
    rw [sum_mul, ← sum_const_nat (s := G) (f := fun _ => M) (fun _ _ => rfl)]
    refine sum_le_sum fun S hS => ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (F.pack_local hC hs ht hG hS)
  calc
    _ = F.cost C t G * t^2 * t^2 := by ring
    _ ≤ G.card * M * t^2 := Nat.mul_le_mul_right _ hlocal
    _ = G.card * t^2 * M := by ring
    _ ≤ 2*(width C * F.P.card * F.pool.card) * M :=
      Nat.mul_le_mul_right _ (F.pack_total ht hG)
    _ = _ := by rw [card_pool]; unfold M packConst; ring

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Retain
/-! # Retaining targets with at least three quarters adjacency -/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters

variable {α : Type*} [DecidableEq α]

def missing (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) (u : Pt α) :=
  S.filter fun v => ¬ R u v

def missingPairs (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) :=
  (S ×ˢ S).filter fun z => ¬ R z.1 z.2

def retained (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) :=
  S.filter fun u => 4*(missing S R u).card ≤ S.card

omit [DecidableEq α] in
lemma missing_eq (S : Finset (Pt α)) (R : Pt α → Pt α → Prop) :
    (missingPairs S R).card = ∑ u ∈ S, (missing S R u).card := by
  have h := Finset.sum_product S S (fun z => if ¬ R z.1 z.2 then 1 else (0 : ℕ))
  simpa only [missingPairs, missing, sum_boole, Nat.cast_id] using h

lemma retain_half {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    (hs : 0 < S.card) (hm : 8*(missingPairs S R).card ≤ S.card^2) :
    S.card ≤ 2*(retained S R).card := by
  let T := S \ retained S R
  have he : T.card * S.card ≤ 4*(missingPairs S R).card := by
    rw [missing_eq, mul_sum]
    calc
      _ = ∑ _ ∈ T, S.card := by rw [sum_const_nat (fun _ _ => rfl)]
      _ ≤ ∑ u ∈ T, 4 * (missing S R u).card := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
        exact le_of_not_ge fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hsmall : 2*T.card ≤ S.card := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [hm,he]
  have hsub : retained S R ⊆ S := filter_subset _ _
  have hadd : T.card + (retained S R).card = S.card := card_sdiff_add_card_eq_card hsub
  omega

/-- Two retained points have two common neighbours of distinct labels.
The neighbours need not themselves have been retained. -/
lemma retained_common {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    {u v : Pt α} {L : ℕ} (hthin : Thin S L) (hL : 2*L < S.card)
    (hu : u ∈ retained S R) (hv : v ∈ retained S R) :
    ∃ a ∈ S, ∃ b ∈ S, a.2 ≠ b.2 ∧ R u a ∧ R v a ∧ R u b ∧ R v b := by
  let T := S \ (missing S R u ∪ missing S R v)
  have ht : T ⊆ S := sdiff_subset
  have hlarge : L < T.card := by
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    have h₃ := card_union_le (missing S R u) (missing S R v)
    have hsub : missing S R u ∪ missing S R v ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h₄ : T.card + (missing S R u ∪ missing S R v).card = S.card :=
      card_sdiff_add_card_eq_card hsub
    omega
  have hstrong : Strong T T := by
    by_contra hn
    have hc := (hthin.mono ht).card_le_of_weak hn
    rw [inter_self] at hc
    exact hlarge.not_ge hc
  have hgood (a) (ha : a ∈ T) : R u a ∧ R v a := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact ⟨by_contra (fun h => h₂ (mem_union_left _ (mem_filter.mpr ⟨h₁,h⟩))),
      by_contra (fun h => h₂ (mem_union_right _ (mem_filter.mpr ⟨h₁,h⟩)))⟩
  obtain ⟨a,ha,-,b,hb,-,hne⟩ := strong_iff.mp hstrong
  exact ⟨a,ht ha,b,ht hb,hne,(hgood a ha).1,(hgood a ha).2,hgood b hb⟩

/-- Retain a cluster in the targets of a truncatedly specified matching.
Cardinalities and failures are measured on the source, so all occurrences
are counted even if the same target is offered by another edge. -/
theorem Frame.retain_image (F : Frame α) {C : ℝ} {S : Finset (Pt α)} {z : Pt α}
    (hC : 0 ≤ C) (hs : F.Small (F.grow C)) (hc : F.Cluster C S) (hz : z ∈ S)
    (hL : 2 * width C < S.card) (g : Pt α → Pt α)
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
    obtain ⟨c,hc',d,hd,hne,hac,hbc,had,hbd⟩ :=
      retained_common (F.thin_cluster hc) hL ha hb
    exact F.common hs (F.grow_nonneg hC) (hp _ (hsub ha)) (hp _ (hsub hb)) (hp _ hc') (hp _ hd)
      (by rw [hl c hc', hl d hd]; exact hne) hac hbc had hbd
  · rw [card_image_of_injOn (hi.mono hsub)]
    exact retain_half (card_pos.mpr ⟨z,hz⟩) h₂
  · intro v hv
    obtain ⟨a,ha,he⟩ := mem_image.mp hv
    exact ⟨a,hsub ha,he⟩

end Chowla.Clusters
end
end

-- Chowla.Clusters.Overlap
/-! # Regular points and the total size of the seeds -/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Points shared with a touching set but without two common labels. -/
def overlap (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α)))
    (J : Finset (Pt α) → Finset (Pt α)) (S : Finset (Pt α)) :=
  ((F.touching C t G S).filter fun T => ¬Strong (J S) (J T)).biUnion
    (fun T => J S ∩ J T)

lemma mem_overlap {S T : Finset (Pt α)} {z : Pt α}
    {J : Finset (Pt α) → Finset (Pt α)}
    (ht : T ∈ G) (hs : z ∈ F.enlarge C t S) (ht' : z ∈ F.enlarge C t T)
    (hw : ¬Strong (J S) (J T)) (hz : z ∈ J S) (hz' : z ∈ J T) :
    z ∈ F.overlap C t G J S :=
  mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr
    ⟨ht, ⟨z, mem_inter.mpr ⟨hs, ht'⟩⟩⟩, hw⟩, mem_inter.mpr ⟨hz, hz'⟩⟩

lemma overlap_le {J : Finset (Pt α) → Finset (Pt α)}
    (hthin : ∀ S ∈ G, Thin (J S) (width (F.outer C))) :
    (∑ S ∈ G, (F.overlap C t G J S).card) ≤ F.cost C t G := by
  refine sum_le_sum fun S hS => ?_
  unfold overlap
  apply (card_biUnion_le_card_mul _ _ (width (F.outer C))
    (fun T hT => (hthin S hS).card_le_of_weak (mem_filter.mp hT).2)).trans
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- Count every point of the seeds once, plus the weak intersections. -/
theorem seed_size (hC : 0 ≤ C) (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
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
      (F.subset_enlarge ht (hG.sub hT) h₃) (fun h => h (hG.pair hS hT hne)) h₁ h₃)
  have hu : G.biUnion J ⊆ F.pool := by
    intro z hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    exact F.mem_pool.mpr ((F.mem_candidates.mp (hG.sub hS)).1.1 z (mem_sdiff.mp hz).1)
  have ho : (∑ S ∈ G, (O S).card) ≤ F.cost C t G := by
    apply F.overlap_le
    intro S hS p
    exact ((F.thin_cluster (F.mem_candidates.mp (hG.sub hS)).1) p).trans
      (width_mono (F.le_outer hC))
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
    (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    ∃ bad ⊆ F.pool, bad.card ≤ F.cost C t G ∧ ∀ z ∉ bad, F.Regular C t z := by
  let E := F.enlarge C t
  let O := F.overlap C t G E
  have hE (S) (hS : S ∈ G) : F.Cluster (F.outer C) (E S) :=
    F.enlarge_cluster hC hs ht (hG.sub hS)
  refine ⟨G.biUnion O, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨T, _, hz⟩ := mem_biUnion.mp hz
    exact F.mem_pool.mpr ((hE S hS).1 _ (mem_inter.mp hz).1)
  · exact card_biUnion_le.trans (F.overlap_le (fun S hS => F.thin_cluster (hE S hS)))
  · intro z hz S T hS hsm hzs hT htm hzt u hu v hv
    have hs' := F.mem_candidates.mpr ⟨hS, hsm⟩
    have ht' := F.mem_candidates.mpr ⟨hT, htm⟩
    obtain ⟨A,ha,hsa,-⟩ := hG.dominates S hs'
    obtain ⟨B,hb,htb,-⟩ := hG.dominates T ht'
    have hA : S ⊆ E A := fun _ hx => F.mem_enlarge.mpr ⟨S, hs', hsa, hx⟩
    have hB : T ⊆ E B := fun _ hx => F.mem_enlarge.mpr ⟨T, ht', htb, hx⟩
    have hstr : Strong (E A) (E B) := by
      by_contra hn
      exact hz (mem_biUnion.mpr ⟨A,ha,
        F.mem_overlap hb (hA hzs) (hB hzt) hn (hA hzs) (hB hzt)⟩)
    exact F.between hs (hC.trans (F.le_outer hC)) (hE _ ha) (hE _ hb)
      hstr (hA hu) (hB hv)

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Counts
/-! # First and second movement counts

We charge the first failure to its two output positions and its second
transport label. The first transport label is then forced. A second
failure is charged to the first failure of its two subsidiary rows.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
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
  exact Nat.mul_le_mul_right _ (F.card_window _ _)

private lemma key₁_mem (hr : r ∈ F.P) (z : Arc α × Row α)
    (hz : z ∈ F.incidence C (F.first C r)) : key₁ z ∈ F.keys₁ C r := by
  rcases z with ⟨⟨x,y,p,q⟩,x',y',s⟩
  rw [mem_incidence, mem_allowed, mem_first] at hz
  obtain ⟨⟨hp,hq,-⟩, hS, hbad⟩ := hz
  have hloc := F.corner_loc (F.failed_corner hp hq hr hS hbad)
  rw [abs_sub_comm] at hloc
  exact mem_biUnion.mpr ⟨y, mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_product.mpr ⟨F.mem_window.mpr ⟨hS,hloc⟩,hq⟩⟩⟩

private lemma fibre₁ (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) (k : α × Pt α × ℕ) :
    ((F.incidence C (F.first C r)).filter fun z => key₁ z = k).card ≤ (width C)^2 := by
  rcases k with ⟨y,⟨y',s⟩,q⟩
  let S := (F.incidence C (F.first C r)).filter fun z => key₁ z = (y,(y',s),q)
  rcases S.eq_empty_or_nonempty with he | ⟨⟨⟨x₀,y₀,p,q₀⟩,x₀',y₀',s₀⟩, hw⟩
  · change S.card ≤ _
    simp [he]
  simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hw
  obtain ⟨⟨⟨hp,hq,-⟩, hS, hbad⟩, ey, ⟨ey',es⟩, eq⟩ := hw
  subst y₀ y₀' s₀ q₀
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1,y,p,q),(z.2.1,y',s)) ∧ F.D C (z.1.1,p) (y,q) ∧
      F.D C (z.2.1,p) (y',q) := by
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,hxy⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    have ep := F.corner_unique hs hC (F.failed_corner hp₁ hq hr hS hbad')
      (F.failed_corner hp hq hr hS hbad) hbad.2.2.2
    subst p₁
    exact ⟨rfl,hxy,hbad'.2.1⟩
  apply F.fibre_pair S (fun z => z.1.1) (fun z => z.2.1) (F.loc (y,q))
    (fun _ => F.loc (y',q)) hp hp
  · exact fun z hz => (hfix z hz).2.1.1
  · exact fun z hz => (hfix z hz).2.2.1
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- First failure count, summed over all geometrically allowed arcs. -/
theorem count_first (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    (∑ e ∈ F.allowed C, (F.first C r e).card) ≤
      width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₁) (F.key₁_mem hr)
    ((width C)^2) (fun k _ => F.fibre₁ hr hs hC k)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₁ C r)).trans
  exact le_of_eq (by ring)

private def key₂ (z : Arc α × Row α × Row α) : ℕ × Arc α × Row α :=
  (z.2.1.2.2,(z.2.1.1,z.2.1.2.1,z.1.2.2),z.2.2)

private def keys₂ (C : ℝ) :=
  F.P.biUnion fun s => {s} ×ˢ F.incidence C (F.first C s)

private lemma card_keys₂ (hs : F.Small C) (hC : 0 ≤ C) :
    (F.keys₂ C).card ≤ F.P.card *
      (width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2) := by
  apply card_biUnion_le_card_mul
  intro s hS
  rw [card_product, card_singleton, one_mul, card_incidence]
  exact F.count_first hS hs hC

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
  apply F.fibre_pair S (fun z => z.1.1) (fun z => z.1.2.1) (F.loc (x₁,s₁))
    (fun x => F.loc (x,p)) hr hq
  · exact fun z hz => (hfix z hz).2.1.1
  · exact fun z hz => (F.symm (hfix z hz).2.2).1
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- Second failure count, summed over all geometrically allowed arcs. -/
theorem count_second (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    (∑ e ∈ F.allowed C, (F.second C r e).card) ≤
      width (6*C) * (width C)^4 * Fintype.card α * F.P.card^3 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₂) (F.key₂_mem (r := r))
    ((width C)^2) (F.fibre₂ hr)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₂ hs hC)).trans
  exact le_of_eq (by ring)

def moveConst (C : ℝ) := width (6*C) * ((width C)^2 + (width C)^4)

/-- An arc meets the two movement thresholds k and Nk. -/
def Good (C : ℝ) (r k : ℕ) (e : Arc α) : Prop :=
  (F.first C r e).card ≤ k ∧ (F.second C r e).card ≤ F.P.card * k

def exceptional (C : ℝ) (r k : ℕ) :=
  (F.allowed C).filter fun e => ¬ F.Good C r k e

/-- For positive k the union of the exceptional sets has size at most
moveConst(C)|A|N²/k. -/
theorem exceptional_le (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) (k : ℕ) :
    (F.exceptional C r k).card * k ≤ moveConst C * Fintype.card α * F.P.card^2 := by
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
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ (F.count_first hr hs hC))
        (F.count_second hr hs hC)).trans
      exact le_of_eq (by unfold moveConst; ring)

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Move
/-! # Moving a cluster along a good edge

The movement conclusion retains the marked point, at least half the
input cardinality, and a genuine edge preimage for every retained point.
All geometric exceptions are determined before choosing the subgraph.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters.Frame
variable {α : Type*} (F : Frame α) {E : Edges α} {p q r : ℕ} {C : ℝ}
variable {x y : α} {S : Finset (Pt α)}

/-- Edges with the location and phase bounds used for the initial graph. -/
def Respects (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → p ∈ F.P ∧ q ∈ F.P ∧ F.D (1/10) (x,p) (y,q)

lemma labelling (he : F.Respects E) : Labelling E F.P := by
  refine Labelling.of_location F.prime F.Qpos (fun p hp => (F.band p hp).1) F.sep
    (fun h => ⟨(he h).1,(he h).2.1⟩) ?_
  intro a b p q h
  apply (he h).2.2.1.trans
  exact le_of_eq (by ring)

variable [Fintype α]

lemma allowed_of_edge (he : F.Respects E) (hC : 1/10 ≤ C) (h : (p,q) ∈ E x y) :
    (x,y,p,q) ∈ F.allowed C :=
  F.mem_allowed.mpr ⟨(he h).1,(he h).2.1,F.D_mono (he h).2.2 hC⟩

private def target (f : Pt α → α) (a : Pt α) : Pt α := (f a,a.2)
private def leg (f : Pt α → α) (a : Pt α) : Row α := (a.1,f a,a.2)

omit [Fintype α] in
private theorem leg_inj (f : Pt α → α) : Function.Injective (leg f) := by
  intro a b h
  exact Prod.ext (congrArg (fun z : Row α => z.1) h) (congrArg (fun z : Row α => z.2.2) h)

variable {f : Pt α → α}

omit [Fintype α] in
private theorem failed_of_missing (he : F.Respects E) (hC : 1/10 ≤ C)
    (hc : F.Cluster C S) (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a))
    {a b : Pt α} (ha : a ∈ S) (hb : b ∈ S)
    (hbad : ¬F.D (F.grow C) (target f a) (target f b)) :
    F.Failed C p q (leg f a) (leg f b) :=
  ⟨F.D_mono (he (hf a ha)).2.2 hC,F.D_mono (he (hf b hb)).2.2 hC,
    hc.2 _ ha _ hb,hbad⟩

private theorem missing_first (he : F.Respects E) (hC : 1/10 ≤ C)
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

private theorem missing_second (he : F.Respects E) (hC : 1/10 ≤ C)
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
theorem move {k : ℕ} (he : F.Respects E) (hC : 1/10 ≤ C) (hs : F.Small (F.grow C))
    (hxy : (p,q) ∈ E x y) (hg : F.Good C r k (x,y,p,q))
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * width C < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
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
  obtain ⟨T,hT,hy,hsize,hpre⟩ := F.retain_image (by linarith : 0 ≤ C) hs hc hz hL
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
theorem move_except {k : ℕ} (he : F.Respects E) (hC : 1/10 ≤ C)
    (hs : F.Small (F.grow C)) (hxy : (p,q) ∈ E x y)
    (hg : (x,y,p,q) ∉ F.exceptional C r k)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * width C < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hgood : F.Good C r k (x,y,p,q) := by
    by_contra h
    exact hg (mem_filter.mpr ⟨F.allowed_of_edge he hC hxy,h⟩)
  exact F.move he hC hs hxy hgood hc hz hL h₁ h₂ hmatch

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Cover
/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N⁴/t⁴.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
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
      mem_filter.mpr ⟨F.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size hC ht hG; omega

/-- Finite covering and regularity with the fourth power of t cleared. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) * t^4 ≤ 2 * F.pool.card * t^4 +
        F.packConst C * Fintype.card α * F.P.card^4 ∧
      bad.card * t^4 ≤ F.packConst C * Fintype.card α * F.P.card^4 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  have he := F.cost_le hC hs ht hG
  refine ⟨K,bad,hK,hpool,hreg,?_,(Nat.mul_le_mul_right _ hbad).trans he⟩
  apply (Nat.mul_le_mul_right _ hsize).trans
  rw [add_mul]
  exact Nat.add_le_add_left he _

/-- A real relative threshold gives total size at most 3|A|N and at most
packConst(C)|A|/η⁴ exceptional points when packConst(C) ≤ η⁴N. -/
theorem covering_relative (hC : 0 ≤ C) (hs : F.Small (F.outer C)) {η : ℝ}
    (hη : 0 < η) (hN : 0 < F.P.card) (hm : (F.packConst C : ℝ) ≤ η^4 * F.P.card)
    (ht : 2 * width C ≤ t) (hcut : η * F.P.card ≤ (t : ℝ)) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ F.packConst C * (Fintype.card α : ℝ) / η^4 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  have hc := F.cost_le hC hs ht hG
  have hpow : η^4 * (F.P.card : ℝ)^4 ≤ (t : ℝ)^4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcut _
  have hcost : (F.cost C t G : ℝ) * η^4 ≤ F.packConst C * (Fintype.card α : ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (F.P.card : ℝ)^4)
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
    exact_mod_cast hc
  have hpool' : F.cost C t G ≤ F.pool.card := by
    have hx : (F.cost C t G : ℝ) ≤ (F.pool.card : ℝ) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < η^4)
      rw [card_pool, Nat.cast_mul]
      apply hcost.trans
      apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)
    exact_mod_cast hx
  refine ⟨K,bad,hK,hpool,hreg,?_,?_⟩
  · rw [card_pool] at hpool' hsize
    rw [mul_assoc]
    omega
  · apply (Nat.cast_le.mpr hbad).trans
    exact (le_div_iff₀ (by positivity : 0 < η^4)).mpr hcost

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

/-- At a regular point the root is good simultaneously for every incident
large cluster, regardless of the path by which it was reached. -/
theorem regular_root {z : Pt α} (hr : F.Regular C t z)
    (hs : F.Small (F.grow (F.outer C))) (ht : 2 * width C ≤ t)
    {S : Finset (Pt α)} (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    ∃ β : ℝ, Near ((z.2 : ℝ)^F.d * β - F.φ z.1) 0 ∧
      ∀ T : Finset (Pt α), F.Cluster C T → t ≤ T.card → z ∈ T →
        ∀ v ∈ T, Near ((v.2 : ℝ)^F.d * β - F.φ v.1)
          (F.grow (F.outer C) / (F.H * F.Q^F.d)) := by
  have h := F.subset_through hc hm hz
  obtain ⟨a,ha,-,b,hb,-,hne⟩ := strong_iff.mp (F.strong_self hc ht hm)
  have he := strong_iff.mpr ⟨a,h ha,h ha,b,h hb,h hb,hne⟩
  obtain ⟨β,hβ,hgood⟩ := F.root hs (F.through_cluster hr) (h hz) he
  exact ⟨β,hβ,fun T hT ht' hz' v hv => hgood v (F.subset_through hT ht' hz' hv)⟩

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Powers
/-! # Explicit exponents for covering and movement

The only largeness requirements are displayed as inequalities on Q,
H and N. The constants in the failures depend only on d and C.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ}

/-- The paper's condition H ≥ Q^(3d) suffices for the coprime argument
once Q^d exceeds a constant depending only on C and d. -/
theorem small_of_height (hH : F.Q^(3*F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ)^F.d)^2 * C < F.Q^F.d) : F.Small C := by
  unfold Small
  have h := F.Qpos
  calc
    _ = ((F.Q^F.d)^2 * (6 * ((2 : ℝ)^F.d)^2 * C)) / F.H := by rw [mul_pow]; ring
    _ < _ := by
      rw [div_lt_iff₀ F.hH, one_mul]
      apply lt_of_lt_of_le _ hH
      refine (mul_lt_mul_of_pos_left hQ (by positivity : 0 < (F.Q^F.d)^2)).trans_eq ?_
      rw [Nat.mul_comm, pow_mul]
      ring

/-- Number of prime labels as a real scalar. -/
def N : ℝ := F.P.card

def threshold : ℕ := ⌈F.N ^ ((99 : ℝ)/100)⌉₊
def cutoff : ℕ := ⌊F.N ^ ((95 : ℝ)/100)⌋₊

lemma ge_one (h : F.P.Nonempty) : 1 ≤ F.N := by
  have he : 1 ≤ F.P.card := card_pos.mpr h
  unfold N
  exact_mod_cast he

lemma threshold_le {m : ℕ} : F.threshold ≤ m ↔ F.N ^ ((99 : ℝ)/100) ≤ m :=
  Nat.ceil_le

lemma cutoff_le : (F.cutoff : ℝ) ≤ F.N ^ ((95 : ℝ)/100) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma cutoff_upper (h : 1 ≤ F.N) : F.N ^ ((95 : ℝ)/100) ≤ 2 * F.cutoff := by
  have hu : F.N ^ ((95 : ℝ)/100) < (F.cutoff : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 1 ≤ F.N ^ ((95 : ℝ)/100) := Real.one_le_rpow h (by norm_num)
  have hpos : 1 ≤ F.cutoff := by
    simpa only [cutoff,Nat.floor_one] using Nat.floor_mono hlo
  have hpos' : (1 : ℝ) ≤ F.cutoff := by exact_mod_cast hpos
  linarith

lemma cutoff_comparison {m : ℕ} (h : 1 ≤ F.N) (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hm : F.N ^ ((989 : ℝ)/1000) ≤ (m : ℝ)) :
    4*F.cutoff ≤ m ∧ 8 * (F.P.card * F.cutoff) ≤ m^2 := by
  have hpos := zero_lt_one.trans_le h
  have hN := hpos.le
  constructor
  · have h4 : (4 : ℝ) ≤ F.N ^ ((39 : ℝ)/1000) :=
      (by norm_num : (4 : ℝ) ≤ 8).trans (hbig.trans
        (Real.rpow_le_rpow_of_exponent_le h (by norm_num)))
    have h1 : (4 : ℝ) * F.cutoff ≤ m := by
      apply (mul_le_mul h4 F.cutoff_le (Nat.cast_nonneg _) (by positivity)).trans
      rw [← Real.rpow_add hpos, show (39 : ℝ)/1000 + 95/100 = 989/1000 by norm_num]
      exact hm
    exact_mod_cast h1
  · have h2 : (8 : ℝ) * (F.N * F.cutoff) ≤ (m : ℝ)^2 := by
      refine (mul_le_mul hbig (mul_le_mul_of_nonneg_left F.cutoff_le hN)
        (by positivity) (by positivity)).trans ?_
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hm 2)
      rw [← Real.rpow_mul_natCast hN,
        show F.N * F.N^((95:ℝ)/100) = F.N^(1 + (95:ℝ)/100) by
          rw [Real.rpow_add hpos,Real.rpow_one], ← Real.rpow_add hpos]
      norm_num
    unfold N at h2
    exact_mod_cast h2

variable [Fintype α] [DecidableEq α]

theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hm : (F.packConst C : ℝ) ≤ F.N^((96 : ℝ)/100))
    (ht : (2 : ℝ) * width C ≤ F.N^((99 : ℝ)/100)) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N^((4 : ℝ)/100) := by
  have hp := zero_lt_one.trans_le hN
  have hn : 0 < F.P.card := Nat.cast_pos.mp hp
  let η := F.N ^ ((-1 : ℝ)/100)
  have hη : 0 < η := Real.rpow_pos_of_pos hp _
  have hcut : η * F.P.card ≤ (F.threshold : ℝ) := by
    change η * F.N ≤ _
    unfold η
    rw [show F.N^((-1:ℝ)/100) * F.N = F.N^((99:ℝ)/100) by
      rw [show (99:ℝ)/100 = -1/100 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]]
    exact Nat.le_ceil _
  have hM : (F.packConst C : ℝ) ≤ η^4 * F.P.card := by
    change _ ≤ η^4 * F.N
    unfold η
    rw [← Real.rpow_mul_natCast hp.le]
    apply hm.trans_eq
    rw [show (96:ℝ)/100 = (-1/100) * (↑(4:ℕ) : ℝ) + 1 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  have ht' : 2 * width C ≤ F.threshold := by
    have h' : (2 : ℝ) * width C ≤ F.threshold := ht.trans (Nat.le_ceil _)
    exact_mod_cast h'
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_relative hC hs hη hn hM ht' hcut
  refine ⟨K,bad,hK,hb,hr,hsize,he.trans_eq ?_⟩
  unfold η
  rw [div_eq_mul_inv, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg hp.le]
  norm_num

/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (moveConst C : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have h := F.ge_one ⟨r,hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (moveConst C : ℝ) * Fintype.card α * F.N^2 := by
    unfold N
    exact_mod_cast F.exceptional_le hr hs hC F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left (F.cutoff_upper h) (Nat.cast_nonneg _)).trans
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
  refine ⟨(Nat.cast_le.mpr h.1).trans F.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ)/100 = 1 + 95/100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : 1/10 ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * width C < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hm : F.N^((989 : ℝ)/1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hN := F.ge_one ⟨p,(he hxy).1⟩
  obtain ⟨h₁,h₂⟩ := F.cutoff_comparison hN hbig hm
  have hL : 2 * width C < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Step
/-! # Combining the covering with movement

The source points used in transport may lie in a larger covering
cluster. The conclusion records both this source subcluster and its
image, since they enter the root comparison at the last step.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {E : Edges α} {p q r : ℕ}
variable {x y : α} {C R ξ m : ℝ}

def useful (E : Edges α) (p q : ℕ) (S : Finset (Pt α)) :=
  S.filter fun a => ∃ b, (p,q) ∈ E a.1 b

@[simp] lemma mem_useful {a : Pt α} {S : Finset (Pt α)} :
    a ∈ useful E p q S ↔ a ∈ S ∧ ∃ b, (p,q) ∈ E a.1 b := mem_filter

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
    (he : F.Respects E) (hC : 1/10 ≤ C) (hs : F.Small (F.grow (F.outer C)))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * width (F.outer C) < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff)
    (hk : F.Covers C F.threshold K)
    (huse : ∀ T ∈ K, (x,r) ∈ T → ξ * T.card ≤ ((useful E p q T).card : ℝ))
    (hξ : 0 ≤ ξ) (hm : F.N^((99 : ℝ)/100) ≤ m)
    (hξm : F.N^((989 : ℝ)/1000) ≤ ξ*m)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hsize : m ≤ S.card) :
    F.Matched E r p q x y (F.nextRadius C) (ξ*m/2) := by
  have hC' : 0 ≤ C := by linarith
  have hR := hC'.trans (F.le_outer hC')
  have hthr := F.threshold_le.mpr (hm.trans hsize)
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

end Chowla.Clusters.Frame
end
end
