import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscLemma2Defs
open Classical

namespace GNW

 
def directNat (k j : ℕ) : ℕ := 2 * k - 1 - j

 
def foldNat (k j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then 0 else if j < k then 2 * k + 1 - j
  else if j = k then k + 1 else if j = k + 1 then k else 2 * k + 1 - j

 
def Pairing.direct (k : ℕ) : Pairing (2 * k) where
  π j := ⟨directNat k j, by unfold directNat; omega⟩
  invol j := by
    apply Fin.ext
    have := j.isLt
    show directNat k (directNat k j) = j
    unfold directNat; omega

 
lemma foldNat_lt {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k) : foldNat k j < 2 * k := by
  unfold foldNat; split_ifs <;> omega

lemma foldNat_foldNat {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k) : foldNat k (foldNat k j) = j := by
  generalize hy : foldNat k j = y
  unfold foldNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega

def Pairing.fold (k : ℕ) (hk : 2 ≤ k) : Pairing (2 * k) where
  π j := ⟨foldNat k j, foldNat_lt hk j.isLt⟩
  invol j := Fin.ext (foldNat_foldNat hk j.isLt)

 
def stripNat (K e1 j : ℕ) : ℕ :=
  if j < K then 2 * K + e1 - 1 - j
  else if j < K + e1 then j
  else if j < 2 * K + e1 then 2 * K + e1 - 1 - j
  else j

 
def stripFoldNat (K e1 s e j : ℕ) : ℕ :=
  if j = s - 1 then s
  else if j = s then s - 1
  else if s + 1 ≤ j ∧ j ≤ e - 1 then 2 * K + e1 + 1 - j
  else if j = 2 * K + e1 - e + 1 then 2 * K + e1 - e
  else if j = 2 * K + e1 - e then 2 * K + e1 - e + 1
  else if 2 * K + e1 - e + 2 ≤ j ∧ j ≤ 2 * K + e1 - s then 2 * K + e1 + 1 - j
  else stripNat K e1 j

 
lemma stripNat_lt {K e1 e2 j : ℕ} (hj : j < 2 * K + e1 + e2) : stripNat K e1 j < 2 * K + e1 + e2 := by
  unfold stripNat; split_ifs <;> omega

lemma stripNat_stripNat {K e1 e2 j : ℕ} (hj : j < 2 * K + e1 + e2) :
    stripNat K e1 (stripNat K e1 j) = j := by
  generalize hy : stripNat K e1 j = y
  unfold stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega

def Pairing.strip (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripNat K e1 j, stripNat_lt j.isLt⟩
  invol j := Fin.ext (stripNat_stripNat j.isLt)

 
lemma stripFoldNat_lt {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldNat K e1 s e j < 2 * K + e1 + e2 := by
  unfold stripFoldNat stripNat; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma stripFoldNat_stripFoldNat {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldNat K e1 s e (stripFoldNat K e1 s e j) = j := by
  generalize hy : stripFoldNat K e1 s e j = y
  unfold stripFoldNat stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega

def Pairing.stripFold (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (s e : ℕ) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ K) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripFoldNat K e1 s e j, stripFoldNat_lt hs hse heK j.isLt⟩
  invol j := Fin.ext (stripFoldNat_stripFoldNat hs hse heK j.isLt)

 
def InBlock (K e1 s e j : ℕ) : Prop :=
  (s ≤ j + 1 ∧ j + 1 ≤ e) ∨ (2 * K + e1 - e ≤ j ∧ j ≤ 2 * K + e1 - s)

end GNW
end Source_DiscLemma2Defs

section Source_TorusLevel
open Equiv Function

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

omit [Fintype D] [DecidableEq D] in
@[simp] private lemma vert_σ_pow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]

omit [Fintype D] [DecidableEq D] in
@[simp] private lemma vert_σ_symm (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  conv_rhs => rw [← M.σ.apply_symm_apply d]
  rw [M.vert_σ]

omit [Fintype D] [DecidableEq D] in
@[simp] private lemma head_α (d : D) : M.head (M.α d) = M.vert d := by
  simp [head]

omit [Fintype D] [DecidableEq D] in
private lemma vert_α (d : D) : M.vert (M.α d) = M.head d := rfl

 
def IsCornerFace (v : M.Vertex) (F : M.Face) : Prop := ∃ c, M.vert c = v ∧ M.cornerFace c = F

omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_cornerFace (c : D) : M.IsCornerFace (M.vert c) (M.cornerFace c) := ⟨c, rfl, rfl⟩

omit [Fintype D] [DecidableEq D] in
 
lemma isCornerFace_face (d : D) : M.IsCornerFace (M.vert d) (M.face d) :=
  ⟨M.σ.symm d, by simp, by simp [cornerFace]⟩

omit [Fintype D] [DecidableEq D] in
 
lemma isCornerFace_face_α (d : D) : M.IsCornerFace (M.vert d) (M.face (M.α d)) :=
  ⟨d, rfl, M.cornerFace_eq d⟩

omit [Fintype D] [DecidableEq D] in
 
lemma isCornerFace_head_face (d : D) : M.IsCornerFace (M.head d) (M.face d) := by
  have := M.isCornerFace_face_α (M.α d)
  simpa [vert_α] using this

omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_head_face_α (d : D) : M.IsCornerFace (M.head d) (M.face (M.α d)) := by
  have := M.isCornerFace_face (M.α d)
  simpa [vert_α] using this

 
lemma crossing_even (p : M.Face → Prop) [DecidablePred p] (v : M.Vertex) :
    Even (Finset.univ.filter fun d => M.vert d = v ∧ ¬ (p (M.face d) ↔ p (M.face (M.α d)))).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  set S := Finset.univ.filter fun d => M.vert d = v with hS
  have h1 : ((Finset.univ.filter fun d => M.vert d = v ∧
      ¬ (p (M.face d) ↔ p (M.face (M.α d)))).card : ZMod 2) =
      ∑ d ∈ S, ((if p (M.face d) then 1 else 0) + (if p (M.face (M.α d)) then 1 else 0)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases ha : p (M.face d) <;> by_cases hb : p (M.face (M.α d)) <;> simp [ha, hb]; decide
  have h2 : ∑ d ∈ S, (if p (M.face (M.α d)) then (1 : ZMod 2) else 0) =
      ∑ d ∈ S, (if p (M.face d) then (1 : ZMod 2) else 0) := by
    refine Finset.sum_nbij' (fun d => M.σ d) (fun d => M.σ.symm d) ?_ ?_ ?_ ?_ ?_
    · intro d hd; simpa [hS] using hd
    · intro d hd; simpa [hS] using hd
    · intro d _; simp
    · intro d _; simp
    · intro d _; rw [M.face_α_eq_face_σ]
  rw [h1, Finset.sum_add_distrib, h2]
  generalize ∑ d ∈ S, (if p (M.face d) then (1 : ZMod 2) else 0) = x
  fin_cases x <;> decide

 
lemma degIn_eq_card (F : Finset D) (v : M.Vertex) :
    M.degIn F v = (F.filter fun d => M.vert d = v).card := rfl

omit [Fintype D] [DecidableEq D] in
 
lemma fReach_symm {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, by simp⟩ ih

omit [Fintype D] [DecidableEq D] in
lemma fReach_mono {F G : Finset D} (hFG : F ⊆ G) {v w : M.Vertex} (h : M.FReach F v w) :
    M.FReach G v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, h1, h2⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨d, hFG hd, h1, h2⟩

omit [Fintype D] [DecidableEq D] in
lemma fReach_single {F : Finset D} {d : D} (hd : d ∈ F) : M.FReach F (M.vert d) (M.head d) :=
  Relation.ReflTransGen.single ⟨d, hd, rfl, rfl⟩

 

structure IsSimplePathIn (F Q : Finset D) (x y : M.Vertex) : Prop where
  sub : Q ⊆ F
  α_mem : ∀ d ∈ Q, M.α d ∈ Q
  deg_x : M.degIn Q x = 1
  deg_y : M.degIn Q y = 1
  deg_mid : ∀ v, v ≠ x → v ≠ y → M.degIn Q v = 0 ∨ M.degIn Q v = 2
  reach : M.FReach Q x y
  conn : ∀ d ∈ Q, M.FReach Q (M.vert d) x

namespace IsSimplePathIn

variable {M} {F Q : Finset D} {x y : M.Vertex}

 
lemma symm (h : M.IsSimplePathIn F Q x y) : M.IsSimplePathIn F Q y x where
  sub := h.sub
  α_mem := h.α_mem
  deg_x := h.deg_y
  deg_y := h.deg_x
  deg_mid v h1 h2 := h.deg_mid v h2 h1
  reach := M.fReach_symm h.α_mem h.reach
  conn d hd := (h.conn d hd).trans h.reach

end IsSimplePathIn

end CMap

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

 

lemma vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by simp [tDart, ω]

lemma head_α_tDart (i : Fin K.n) : M.head (M.α (K.tDart i)) = K.ω := by simp [K.vert_tDart]

lemma vert_α_tDart (i : Fin K.n) : M.vert (M.α (K.tDart i)) = K.t i := rfl

lemma t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (K.vert_tDart i)

lemma t_injective : Injective K.t := fun i j h => K.term_inj i j h

lemma tDart_injective : Injective K.tDart := fun i j h => K.t_injective (by simp [t, h])

lemma n_pos : 0 < K.n := by
  rw [← K.deg_ω]; exact Finset.card_pos.2 ⟨K.x0, by simp⟩

 
lemma exists_tDart {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [ω] using K.vert_tDart i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ K.tDart_injective]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩

lemma σ_pow_n : (M.σ ^ K.n) K.x0 = K.x0 := by
  have hv : M.vert ((M.σ ^ K.n) K.x0) = K.ω := by simp [ω]
  obtain ⟨i, hi⟩ := K.exists_tDart hv
  have hlt := i.isLt
  have h2 : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
    apply (M.σ ^ (i : ℕ)).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact hi.symm
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by simp [tDart, h0]
    rw [← hi, this]
  · exfalso
    have : K.tDart ⟨K.n - i, by omega⟩ = K.tDart ⟨0, K.n_pos⟩ := by
      simp [tDart, h2]
    have := congrArg Fin.val (K.tDart_injective this)
    simp at this; omega

lemma σ_pow_mod (k : ℕ) : (M.σ ^ (k % K.n)) K.x0 = (M.σ ^ k) K.x0 := by
  have h : ∀ m : ℕ, (M.σ ^ (K.n * m)) K.x0 = K.x0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, K.σ_pow_n, ih]
  conv_rhs => rw [← Nat.mod_add_div k K.n, pow_add, Perm.mul_apply, h]

 
def prev (i : Fin K.n) : Fin K.n := ⟨((i : ℕ) + K.n - 1) % K.n, Nat.mod_lt _ K.n_pos⟩

lemma σ_tDart_prev (i : Fin K.n) : M.σ (K.tDart (K.prev i)) = K.tDart i := by
  simp only [tDart, prev]
  rw [K.σ_pow_mod, ← Perm.mul_apply, ← pow_succ']
  have : (i : ℕ) + K.n - 1 + 1 = i + K.n := by have := K.n_pos; omega
  rw [this, pow_add, Perm.mul_apply, K.σ_pow_n]

 
def gap (i : Fin K.n) : M.Face := M.cornerFace (K.tDart i)

lemma face_α_tDart (i : Fin K.n) : M.face (M.α (K.tDart i)) = K.gap i := (M.cornerFace_eq _).symm

lemma face_tDart (i : Fin K.n) : M.face (K.tDart i) = K.gap (K.prev i) := by
  rw [gap, CMap.cornerFace, K.σ_tDart_prev]

 
lemma eq_α_tDart {d : D} {i : Fin K.n} (h1 : M.vert d = K.t i) (h2 : M.head d = K.ω) :
    d = M.α (K.tDart i) :=
  K.noMulti d _ (by rw [h1]; rfl) (by rw [h2, CMap.head_α, K.vert_tDart])

 
lemma head_ne_ω_of_not_t {d : D} (hv : ∀ i, M.vert d ≠ K.t i) : M.head d ≠ K.ω := by
  intro h
  obtain ⟨i, hi⟩ := K.exists_tDart (show M.vert (M.α d) = K.ω from h)
  apply hv i
  simp [t, hi]

 

 
def IsLip (g : M.Face → ℤ) : Prop :=
  ∀ c c' : D, M.vert c = M.vert c' → M.vert c ≠ K.ω →
    |g (M.cornerFace c) - g (M.cornerFace c')| ≤ 1

variable {K} in
lemma IsLip.le {g : M.Face → ℤ} (hg : K.IsLip g) {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : |g F - g F'| ≤ 1 := by
  obtain ⟨c, rfl, rfl⟩ := hF
  obtain ⟨c', hc', rfl⟩ := hF'
  exact hg c c' hc'.symm hv

variable {K} in
lemma IsLip.faces {g : M.Face → ℤ} (hg : K.IsLip g) {d : D} (hd : M.vert d ≠ K.ω) :
    |g (M.face d) - g (M.face (M.α d))| ≤ 1 :=
  hg.le hd (M.isCornerFace_face d) (M.isCornerFace_face_α d)

 
def IsStep (t a b : ℤ) : Prop := (a = t - 1 ∧ b = t) ∨ (a = t ∧ b = t - 1)

instance (t a b : ℤ) : Decidable (IsStep t a b) := by unfold IsStep; infer_instance

lemma IsStep.symm {t a b : ℤ} (h : IsStep t a b) : IsStep t b a := by
  unfold IsStep at *; omega

lemma isStep_iff_cross {t a b : ℤ} (h : |a - b| ≤ 1) : IsStep t a b ↔ ¬ (a < t ↔ b < t) := by
  rw [abs_le] at h
  unfold IsStep
  constructor
  · intro h1 h2; omega
  · intro h1
    by_cases ha : a < t <;> by_cases hb : b < t <;> simp_all <;> omega

 
def layer (g : M.Face → ℤ) (t : ℤ) : Finset D :=
  Finset.univ.filter fun d =>
    M.vert d ≠ K.ω ∧ M.head d ≠ K.ω ∧ IsStep t (g (M.face d)) (g (M.face (M.α d)))

lemma mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} :
    d ∈ K.layer g t ↔
      M.vert d ≠ K.ω ∧ M.head d ≠ K.ω ∧ IsStep t (g (M.face d)) (g (M.face (M.α d))) := by
  simp [layer]

lemma α_mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} (h : d ∈ K.layer g t) :
    M.α d ∈ K.layer g t := by
  rw [mem_layer] at *
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, by simpa using h1, by simpa using h3.symm⟩

lemma layer_deg_ω (g : M.Face → ℤ) (t : ℤ) : M.degIn (K.layer g t) K.ω = 0 := by
  rw [CMap.degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  exact (K.mem_layer.1 hd).1 h

 
def Straddles (g : M.Face → ℤ) (t : ℤ) (i : Fin K.n) : Prop :=
  IsStep t (g (K.gap (K.prev i))) (g (K.gap i))

instance (g : M.Face → ℤ) (t : ℤ) : DecidablePred (K.Straddles g t) := fun i => by
  unfold Straddles; infer_instance

 
theorem layer_deg_even {g : M.Face → ℤ} (hg : K.IsLip g) (t : ℤ) {v : M.Vertex}
    (hv : v ≠ K.ω) (hvt : ∀ i, v ≠ K.t i) : Even (M.degIn (K.layer g t) v) := by
  have := M.crossing_even (fun F => g F < t) v
  rw [CMap.degIn_eq_card]
  convert this using 2
  ext d
  simp only [Finset.mem_filter, K.mem_layer, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, rfl⟩
    exact ⟨rfl, (isStep_iff_cross (hg.faces h1)).1 h3⟩
  · rintro ⟨rfl, h5⟩
    exact ⟨⟨hv, K.head_ne_ω_of_not_t hvt, (isStep_iff_cross (hg.faces hv)).2 h5⟩, rfl⟩

 

theorem layer_deg_t_odd_iff {g : M.Face → ℤ} (hg : K.IsLip g) (t : ℤ) (i : Fin K.n) :
    Odd (M.degIn (K.layer g t) (K.t i)) ↔ K.Straddles g t i := by
  set e := M.α (K.tDart i) with he_def
  set C := Finset.univ.filter fun d =>
    M.vert d = K.t i ∧ ¬ (g (M.face d) < t ↔ g (M.face (M.α d)) < t) with hC_def
  have hC : Even C.card := M.crossing_even (fun F => g F < t) (K.t i)
  have hL : (K.layer g t).filter (fun d => M.vert d = K.t i) = C.erase e := by
    ext d
    simp only [Finset.mem_filter, K.mem_layer, Finset.mem_erase, Finset.mem_univ, true_and, C]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨?_, h4, (isStep_iff_cross (hg.faces h1)).1 h3⟩
      rintro rfl
      exact h2 (K.head_α_tDart i)
    · rintro ⟨hne, h4, h5⟩
      have h1 : M.vert d ≠ K.ω := h4 ▸ K.t_ne_ω i
      have h2 : M.head d ≠ K.ω := fun h => hne (K.eq_α_tDart h4 h)
      exact ⟨⟨h1, h2, (isStep_iff_cross (hg.faces h1)).2 h5⟩, h4⟩
  have hve : M.vert e = K.t i := rfl
  have heC : e ∈ C ↔ K.Straddles g t i := by
    have hclose := hg.faces (show M.vert e ≠ K.ω from hve ▸ K.t_ne_ω i)
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hve]
    rw [← isStep_iff_cross hclose]
    simp only [e, CMap.α_α', K.face_α_tDart, K.face_tDart, Straddles]
    constructor <;> intro h <;> exact IsStep.symm h
  rw [CMap.degIn_eq_card, hL, ← heC]
  by_cases he : e ∈ C
  · simp only [he, iff_true]
    rw [Finset.card_erase_of_mem he]
    obtain ⟨k, hk⟩ := hC
    have : 0 < C.card := Finset.card_pos.2 ⟨e, he⟩
    exact ⟨k - 1, by omega⟩
  · simp only [he, iff_false]
    rw [Finset.erase_eq_of_notMem he, Nat.not_odd_iff_even]
    exact hC

 
theorem layer_unique {g : M.Face → ℤ} (hg : K.IsLip g) {t t' : ℤ} {v : M.Vertex}
    (h : M.degIn (K.layer g t) v ≠ 0) (h' : M.degIn (K.layer g t') v ≠ 0) : t = t' := by
  obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 h
  obtain ⟨d', hd'⟩ := Finset.card_ne_zero.1 h'
  simp only [Finset.mem_filter, K.mem_layer] at hd hd'
  obtain ⟨⟨h1, -, h3⟩, rfl⟩ := hd
  obtain ⟨⟨-, -, h3'⟩, hv⟩ := hd'
  have a1 := hg.le h1 (M.isCornerFace_face d) (by rw [← hv]; exact M.isCornerFace_face d')
  have a2 := hg.le h1 (M.isCornerFace_face d) (by rw [← hv]; exact M.isCornerFace_face_α d')
  have a3 := hg.le h1 (M.isCornerFace_face_α d) (by rw [← hv]; exact M.isCornerFace_face d')
  have a4 := hg.le h1 (M.isCornerFace_face_α d) (by rw [← hv]; exact M.isCornerFace_face_α d')
  rw [abs_le] at a1 a2 a3 a4
  unfold IsStep at h3 h3'
  omega

end Disc

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

 
def dartGraph (F : Finset D) : SimpleGraph M.Vertex :=
  SimpleGraph.fromRel fun v w => ∃ d ∈ F, M.vert d = v ∧ M.head d = w

omit [Fintype D] [DecidableEq D] in
lemma dartGraph_adj {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex} :
    (M.dartGraph F).Adj v w ↔ v ≠ w ∧ ∃ d ∈ F, M.vert d = v ∧ M.head d = w := by
  simp only [dartGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | ⟨d, hd, h1, h2⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, M.α d, hF d hd, by rw [vert_α, h2], by rw [head_α, h1]⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma reachable_of_fReach {F : Finset D} {v w : M.Vertex} (h : M.FReach F v w) :
    (M.dartGraph F).Reachable v w := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    by_cases hbc : M.vert d = M.head d
    · rw [← hbc]; exact ih
    · refine ih.trans (SimpleGraph.Adj.reachable ?_)
      simp only [dartGraph, SimpleGraph.fromRel_adj]
      exact ⟨hbc, Or.inl ⟨d, hd, rfl, rfl⟩⟩

omit [Fintype D] [DecidableEq D] in
 
lemma fReach_of_walk {F Q : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {x y : M.Vertex}
    (p : (M.dartGraph F).Walk x y)
    (hQ : ∀ d ∈ F, s(M.vert d, M.head d) ∈ p.edges → d ∈ Q) :
    ∀ {a b : M.Vertex} (q : (M.dartGraph F).Walk a b), (∀ e ∈ q.edges, e ∈ p.edges) →
      ∀ u ∈ q.support, M.FReach Q a u := by
  intro a b q
  induction q with
  | nil =>
    intro _ u hu
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    rw [hu]
    exact Relation.ReflTransGen.refl
  | cons hadj q' ih =>
    rename_i a' c _
    intro hq u hu
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Relation.ReflTransGen.refl
    · have hedge : s(a', c) ∈ p.edges := hq _ (by simp)
      obtain ⟨-, d, hd, h1, h2⟩ := (M.dartGraph_adj hF).1 hadj
      have hdQ : d ∈ Q := hQ d hd (by rw [h1, h2]; exact hedge)
      exact Relation.ReflTransGen.head ⟨d, hdQ, h1, h2⟩
        (ih (fun e he => hq e (by simp [he])) u hu)

 
def level (g : M.Face → ℤ) (d : D) : ℤ := max (g (M.face d)) (g (M.face (M.α d)))

omit [Fintype D] [DecidableEq D] in
lemma level_α (g : M.Face → ℤ) (d : D) : M.level g (M.α d) = M.level g d := by
  simp [level, max_comm]

 
def layerUnion (g : M.Face → ℤ) (Q : ℤ → Finset D) : Finset D :=
  Finset.univ.filter fun d => d ∈ Q (M.level g d)

end CMap

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

include K in
 
theorem exists_simplePath {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {x y : M.Vertex}
    (hxy : x ≠ y) (h : M.FReach F x y) : ∃ Q, M.IsSimplePathIn F Q x y := by
  obtain ⟨p, hp⟩ := (M.reachable_of_fReach h).some.toPath
  set Q := F.filter fun d => s(M.vert d, M.head d) ∈ p.edges with hQdef
  have hQ : ∀ d ∈ F, s(M.vert d, M.head d) ∈ p.edges → d ∈ Q := fun d hd he =>
    Finset.mem_filter.2 ⟨hd, he⟩
  have hdeg : ∀ v, M.degIn Q v = (p.toSubgraph.neighborSet v).ncard := by
    intro v
    have hset : p.toSubgraph.neighborSet v =
        (((Q.filter fun d => M.vert d = v).image M.head : Finset M.Vertex) : Set M.Vertex) := by
      ext w
      simp only [SimpleGraph.Subgraph.mem_neighborSet,
        SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_filter, Q]
      constructor
      · intro hw
        obtain ⟨-, d, hd, h1, h2⟩ := (M.dartGraph_adj hF).1 (p.adj_of_mem_edges hw)
        exact ⟨d, ⟨⟨hd, by rw [h1, h2]; exact hw⟩, h1⟩, h2⟩
      · rintro ⟨d, ⟨⟨_, he⟩, h1⟩, h2⟩
        rw [← h1, ← h2]
        exact he
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, CMap.degIn_eq_card]
    intro d hd e he hde
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd he
    exact K.noMulti d e (by rw [hd.2, he.2]) hde
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hxy
  have hQα : ∀ d ∈ Q, M.α d ∈ Q := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hF d hd.1, ?_⟩
    rw [CMap.vert_α, CMap.head_α, Sym2.eq_swap]
    exact hd.2
  have hreach := M.fReach_of_walk hF p hQ p (fun e he => he)
  refine ⟨Q, Finset.filter_subset _ _, hQα, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdeg, hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
  · rw [hdeg, hp.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
  · intro v hvx hvy
    rw [hdeg]
    by_cases hv : v ∈ p.support
    · right
      obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hv
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hvx (by rw [← hk, SimpleGraph.Walk.getVert_zero])
      have hkl' : k < p.length := by
        rcases lt_or_eq_of_le hkl with h | h
        · exact h
        · exact absurd (by rw [← hk, h, SimpleGraph.Walk.getVert_length]) hvy
      rw [← hk]
      exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hk0 hkl'
    · left
      rw [Set.ncard_eq_zero]
      ext w
      simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact hv (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hw)
  · exact hreach y p.end_mem_support
  · intro d hd
    have hmem : M.vert d ∈ p.support :=
      p.fst_mem_support_of_mem_edges (Finset.mem_filter.1 hd).2
    exact M.fReach_symm hQα (hreach _ hmem)

 
theorem layer_fReach {g : M.Face → ℤ} (hg : K.IsLip g) {t : ℤ} {i j : Fin K.n} (hij : i ≠ j)
    (hi : K.Straddles g t i) (hj : K.Straddles g t j)
    (honly : ∀ k, K.Straddles g t k → k = i ∨ k = j) :
    M.FReach (K.layer g t) (K.t i) (K.t j) := by
  classical
  set L := K.layer g t with hL
  set C := Finset.univ.filter fun v => M.FReach L (K.t i) v with hC
  set E := L.filter fun d => M.vert d ∈ C with hE
  have hEeven : ((E.card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => M.α d) ?_ ?_ ?_ ?_
    · intro d _; simp only [Nat.cast_one]; decide
    · intro d _ _; exact M.α_ne d
    · intro d hd
      simp only [E, C, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨K.α_mem_layer hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩
    · intro d _; simp
  have hsum : E.card = ∑ v ∈ C, M.degIn L v := by
    rw [Finset.card_eq_sum_card_fiberwise (s := E) (f := M.vert) (t := C)
      (fun d hd => (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [CMap.degIn_eq_card, hE, Finset.filter_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hv, h3⟩
  have hti : K.t i ≠ K.t j := K.t_injective.ne hij
  have hterm : ∀ v, ((M.degIn L v : ℕ) : ZMod 2) =
      (if v = K.t i then 1 else 0) + (if v = K.t j then 1 else 0) := by
    intro v
    by_cases hω : v = K.ω
    · subst hω
      rw [K.layer_deg_ω]
      simp [(K.t_ne_ω i).symm, (K.t_ne_ω j).symm]
    by_cases ht : ∃ k, v = K.t k
    · obtain ⟨k, rfl⟩ := ht
      by_cases hk : K.Straddles g t k
      · rw [(ZMod.natCast_eq_one_iff_odd).2 ((K.layer_deg_t_odd_iff hg t k).2 hk)]
        rcases honly k hk with rfl | rfl
        · simp [hti]
        · simp [hti.symm]
      · have hev : Even (M.degIn L (K.t k)) :=
          Nat.not_odd_iff_even.1 (mt (K.layer_deg_t_odd_iff hg t k).1 hk)
        rw [(ZMod.natCast_eq_zero_iff_even).2 hev]
        have hki : k ≠ i := fun h => hk (h ▸ hi)
        have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [K.t_injective.ne hki, K.t_injective.ne hkj]
    · have ht' : ∀ k, v ≠ K.t k := fun k h => ht ⟨k, h⟩
      rw [(ZMod.natCast_eq_zero_iff_even).2 (K.layer_deg_even hg t hω ht')]
      simp [ht' i, ht' j]
  rw [hsum, Nat.cast_sum] at hEeven
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hEeven
  have hiC : K.t i ∈ C := by simp [C]; exact Relation.ReflTransGen.refl
  by_contra hjC
  have hjC' : K.t j ∉ C := by simpa [C] using hjC
  simp only [hiC, hjC', ite_true, ite_false] at hEeven
  exact absurd hEeven (by decide)

 

theorem exists_layer_path {g : M.Face → ℤ} (hg : K.IsLip g) {t : ℤ} {i j : Fin K.n}
    (hij : i ≠ j) (hi : K.Straddles g t i) (hj : K.Straddles g t j)
    (honly : ∀ k, K.Straddles g t k → k = i ∨ k = j) :
    ∃ Q, M.IsSimplePathIn (K.layer g t) Q (K.t i) (K.t j) :=
  K.exists_simplePath (fun _ hd => K.α_mem_layer hd) (K.t_injective.ne hij)
    (K.layer_fReach hg hij hi hj honly)

 

lemma level_of_mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} (h : d ∈ K.layer g t) :
    M.level g d = t := by
  obtain ⟨-, -, h3⟩ := K.mem_layer.1 h
  unfold CMap.level
  unfold IsStep at h3
  rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact max_eq_right (by omega)
  · exact max_eq_left (by omega)

lemma mem_layerUnion {g : M.Face → ℤ} {Q : ℤ → Finset D} (hsub : ∀ t, Q t ⊆ K.layer g t)
    {d : D} : d ∈ M.layerUnion g Q ↔ ∃ t, d ∈ Q t := by
  simp only [CMap.layerUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨t, ht⟩
    rwa [K.level_of_mem_layer (hsub t ht)]

 
lemma degIn_layerUnion_eq {g : M.Face → ℤ} (hg : K.IsLip g) {Q : ℤ → Finset D}
    (hsub : ∀ t, Q t ⊆ K.layer g t) {t : ℤ} {d0 : D} (hd0 : d0 ∈ Q t) :
    M.degIn (M.layerUnion g Q) (M.vert d0) = M.degIn (Q t) (M.vert d0) := by
  rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
  congr 1
  ext d
  simp only [Finset.mem_filter, K.mem_layerUnion hsub]
  constructor
  · rintro ⟨⟨t', ht'⟩, hv⟩
    have : t' = t := K.layer_unique hg (v := M.vert d0)
      (Finset.card_ne_zero.2 ⟨d, Finset.mem_filter.2 ⟨hsub t' ht', hv⟩⟩)
      (Finset.card_ne_zero.2 ⟨d0, Finset.mem_filter.2 ⟨hsub t hd0, rfl⟩⟩)
    subst this
    exact ⟨ht', hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨t, h⟩, hv⟩

lemma degIn_layerUnion_zero {g : M.Face → ℤ} {Q : ℤ → Finset D}
    (hsub : ∀ t, Q t ⊆ K.layer g t) {v : M.Vertex} (h : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v) :
    M.degIn (M.layerUnion g Q) v = 0 := by
  rw [CMap.degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd hv
  obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
  exact h t d ht hv

 



theorem isLinkage_layerUnion {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2)
    (hflat : ∀ i, g (K.gap (K.prev i)) = g (K.gap i) →
      ∀ c, M.vert c = K.t i → g (M.cornerFace c) = g (K.gap i))
    (P : Pairing K.n)
    (hP : ∀ i, P.π i ≠ i → ∃ t, K.Straddles g t i ∧ K.Straddles g t (P.π i))
    (hPfix : ∀ i, P.π i = i → g (K.gap (K.prev i)) = g (K.gap i))
    (Q : ℤ → Finset D)
    (hQ0 : ∀ t, (∀ i, ¬ K.Straddles g t i) → Q t = ∅)
    (hQ : ∀ t i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
      M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j)) :
    K.IsLinkage P (M.layerUnion g Q) := by
  have hpair : ∀ t, (∃ i, K.Straddles g t i) →
      ∃ i j, i ≠ j ∧ K.Straddles g t i ∧ K.Straddles g t j := by
    rintro t ⟨i, hi⟩
    rcases hcount t with h0 | h2
    · exact absurd h0 (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩)
    · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 h2
      have ha : a ∈ Finset.univ.filter (K.Straddles g t) := by rw [hs]; simp
      have hb : b ∈ Finset.univ.filter (K.Straddles g t) := by rw [hs]; simp
      exact ⟨a, b, hab, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩
  have hpath : ∀ t, ∀ d ∈ Q t,
      ∃ i j, i ≠ j ∧ M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j) := by
    intro t d hd
    by_cases hs : ∃ i, K.Straddles g t i
    · obtain ⟨i, j, hij, hi, hj⟩ := hpair t hs
      exact ⟨i, j, hij, hQ t i j hij hi hj⟩
    · rw [hQ0 t (fun i hi => hs ⟨i, hi⟩)] at hd
      simp at hd
  have hsub : ∀ t, Q t ⊆ K.layer g t := by
    intro t d hd
    obtain ⟨i, j, -, hp⟩ := hpath t d hd
    exact hp.sub hd
  have hflat' : ∀ i, P.π i = i → ∀ t, ∀ d ∈ Q t, M.vert d ≠ K.t i := by
    intro i hi t d hd hv
    have h3 := (K.mem_layer.1 (hsub t hd)).2.2
    have e1 := hflat i (hPfix i hi) (M.σ.symm d) (by simpa using hv)
    have e2 := hflat i (hPfix i hi) d hv
    rw [show M.cornerFace (M.σ.symm d) = M.face d by simp [CMap.cornerFace]] at e1
    rw [M.cornerFace_eq] at e2
    rw [e1, e2] at h3
    unfold IsStep at h3
    omega
  have hunion : ∀ t, Q t ⊆ M.layerUnion g Q := fun t d hd =>
    (K.mem_layerUnion hsub).2 ⟨t, hd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    obtain ⟨i, j, -, hp⟩ := hpath t d ht
    exact hunion t (hp.α_mem d ht)
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    exact (K.mem_layer.1 (hsub t ht)).1
  · intro v
    by_cases h : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h
      rw [K.degIn_layerUnion_eq hg hsub hd]
      obtain ⟨i, j, -, hp⟩ := hpath t d hd
      by_cases hvi : M.vert d = K.t i
      · rw [hvi, hp.deg_x]; omega
      by_cases hvj : M.vert d = K.t j
      · rw [hvj, hp.deg_y]; omega
      rcases hp.deg_mid _ hvi hvj with h | h <;> omega
    · have h' : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v := fun t d hd hv => h ⟨t, d, hd, hv⟩
      rw [K.degIn_layerUnion_zero hsub h']
      omega
  · intro i
    by_cases hπ : P.π i = i
    · simp only [hπ, ↓reduceIte]
      exact K.degIn_layerUnion_zero hsub (hflat' i hπ)
    · simp only [hπ, ↓reduceIte]
      obtain ⟨t, hi, hπi⟩ := hP i hπ
      have hp := hQ t i (P.π i) (Ne.symm hπ) hi hπi
      have hpos : 0 < M.degIn (Q t) (K.t i) := by rw [hp.deg_x]; omega
      rw [CMap.degIn_eq_card] at hpos
      obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hd
      rw [← hd.2, K.degIn_layerUnion_eq hg hsub hd.1, hd.2, hp.deg_x]
  · intro v hv
    by_cases h : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h
      rw [K.degIn_layerUnion_eq hg hsub hd]
      obtain ⟨i, j, -, hp⟩ := hpath t d hd
      rcases hp.deg_mid _ (hv i) (hv j) with h | h <;> omega
    · have h' : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v := fun t d hd hv => h ⟨t, d, hd, hv⟩
      rw [K.degIn_layerUnion_zero hsub h']
      omega
  · intro i
    by_cases hπ : P.π i = i
    · rw [hπ]
      exact Relation.ReflTransGen.refl
    · obtain ⟨t, hi, hπi⟩ := hP i hπ
      exact M.fReach_mono (hunion t) (hQ t i (P.π i) (Ne.symm hπ) hi hπi).reach
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    obtain ⟨i, j, -, hp⟩ := hpath t d ht
    exact ⟨i, M.fReach_mono (hunion t) (hp.conn d ht)⟩

 

theorem exists_layerPaths {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2) :
    ∃ Q : ℤ → Finset D, (∀ t, (∀ i, ¬ K.Straddles g t i) → Q t = ∅) ∧
      ∀ t i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
        M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j) := by
  have key : ∀ t, ∃ Qt : Finset D, ((∀ i, ¬ K.Straddles g t i) → Qt = ∅) ∧
      ∀ i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
        M.IsSimplePathIn (K.layer g t) Qt (K.t i) (K.t j) := by
    intro t
    rcases hcount t with h0 | h2
    · refine ⟨∅, fun _ => rfl, fun i j _ hi _ => ?_⟩
      exact absurd h0 (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩)
    · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 h2
      have hmem : ∀ k, K.Straddles g t k ↔ k = a ∨ k = b := by
        intro k
        have := Finset.ext_iff.1 hs k
        simpa using this
      obtain ⟨Qt, hQt⟩ := K.exists_layer_path hg hab ((hmem a).2 (Or.inl rfl))
        ((hmem b).2 (Or.inr rfl)) (fun k hk => (hmem k).1 hk)
      refine ⟨Qt, fun h => absurd ((hmem a).2 (Or.inl rfl)) (h a), ?_⟩
      intro i j hij hi hj
      rcases (hmem i).1 hi with rfl | rfl <;> rcases (hmem j).1 hj with rfl | rfl
      · exact absurd rfl hij
      · exact hQt
      · exact hQt.symm
      · exact absurd rfl hij
  choose Q hQ0 hQ using key
  exact ⟨Q, hQ0, hQ⟩

 
theorem exists_isLinkage {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2)
    (hflat : ∀ i, g (K.gap (K.prev i)) = g (K.gap i) →
      ∀ c, M.vert c = K.t i → g (M.cornerFace c) = g (K.gap i))
    (P : Pairing K.n)
    (hP : ∀ i, P.π i ≠ i → ∃ t, K.Straddles g t i ∧ K.Straddles g t (P.π i))
    (hPfix : ∀ i, P.π i = i → g (K.gap (K.prev i)) = g (K.gap i)) :
    ∃ F, K.IsLinkage P F := by
  obtain ⟨Q, hQ0, hQ⟩ := K.exists_layerPaths hg hcount
  exact ⟨_, K.isLinkage_layerUnion hg hcount hflat P hP hPfix Q hQ0 hQ⟩

 

 
def faceGraph : SimpleGraph M.Face where
  Adj F F' := F ≠ F' ∧ ∃ c c', M.vert c = M.vert c' ∧ M.vert c ≠ K.ω ∧
    M.cornerFace c = F ∧ M.cornerFace c' = F'
  symm := ⟨fun _ _ ⟨hne, c, c', h1, h2, h3, h4⟩ => ⟨hne.symm, c', c, h1.symm, h1 ▸ h2, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

 
noncomputable def faceDist (F F' : M.Face) : ℕ := K.faceGraph.dist F F'

lemma faceGraph_adj_of_corner {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') (hne : F ≠ F') :
    K.faceGraph.Adj F F' := by
  obtain ⟨c, rfl, rfl⟩ := hF
  obtain ⟨c', hc', rfl⟩ := hF'
  exact ⟨hne, c, c', hc'.symm, hv, rfl, rfl⟩

lemma faceDist_le_one {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : K.faceDist F F' ≤ 1 := by
  by_cases h : F = F'
  · subst h; simp [faceDist]
  · rw [faceDist, SimpleGraph.dist_eq_one_iff_adj.2 (K.faceGraph_adj_of_corner hv hF hF' h)]

lemma faceGraph_reachable_of_corner {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : K.faceGraph.Reachable F F' := by
  by_cases h : F = F'
  · subst h; exact SimpleGraph.Reachable.refl _
  · exact (K.faceGraph_adj_of_corner hv hF hF' h).reachable

 
lemma faceGraph_reachable_α (d : D) : K.faceGraph.Reachable (M.face d) (M.face (M.α d)) := by
  by_cases h : M.vert d = K.ω
  · exact K.faceGraph_reachable_of_corner (K.head_ne d h) (M.isCornerFace_head_face d)
      (M.isCornerFace_head_face_α d)
  · exact K.faceGraph_reachable_of_corner h (M.isCornerFace_face d) (M.isCornerFace_face_α d)

 
theorem faceGraph_connected : K.faceGraph.Connected := by
  have : Nonempty M.Face := ⟨M.face K.x0⟩
  refine ⟨fun F F' => ?_⟩
  obtain ⟨d, rfl⟩ := M.face_surjective F
  obtain ⟨e, rfl⟩ := M.face_surjective F'
  induction K.sphere.1 d e with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih =>
    rcases hst with rfl | rfl
    · rw [← M.face_α_eq_face_σ]
      exact ih.trans (K.faceGraph_reachable_α _)
    · exact ih.trans (K.faceGraph_reachable_α _)

variable {K} in
 
theorem IsLip.abs_sub_le_faceDist {g : M.Face → ℤ} (hg : K.IsLip g) (F F' : M.Face) :
    |g F - g F'| ≤ K.faceDist F F' := by
  obtain ⟨p, hp⟩ := K.faceGraph_connected.exists_walk_length_eq_dist F F'
  rw [faceDist, ← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u v w hadj p ih =>
    have h12 : |g u - g v| ≤ 1 := by
      obtain ⟨-, c1, c2, h1, h2, e1, e2⟩ := hadj
      rw [← e1, ← e2]
      exact hg c1 c2 h1 h2
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have := abs_sub_le (g u) (g v) (g w)
    linarith

lemma univ_nonempty_fin : (Finset.univ : Finset (Fin K.n)).Nonempty :=
  ⟨⟨0, K.n_pos⟩, Finset.mem_univ _⟩

 
noncomputable def extend (val : Fin K.n → ℤ) (F : M.Face) : ℤ :=
  Finset.univ.inf' K.univ_nonempty_fin fun i => val i + (K.faceDist (K.gap i) F : ℤ)

 
theorem extend_gap (val : Fin K.n → ℤ)
    (hval : ∀ i j, |val i - val j| ≤ (K.faceDist (K.gap i) (K.gap j) : ℤ)) (j : Fin K.n) :
    K.extend val (K.gap j) = val j := by
  apply le_antisymm
  · refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
    simp [faceDist]
  · refine Finset.le_inf' _ _ fun i _ => ?_
    have := hval i j
    rw [abs_le] at this
    linarith

 
theorem extend_isLip (val : Fin K.n → ℤ) : K.IsLip (K.extend val) := by
  have key : ∀ F F', K.faceDist F F' ≤ 1 → K.extend val F' ≤ K.extend val F + 1 := by
    intro F F' hFF
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' K.univ_nonempty_fin
      (fun i => val i + (K.faceDist (K.gap i) F : ℤ))
    have htri : K.faceDist (K.gap i) F' ≤ K.faceDist (K.gap i) F + K.faceDist F F' :=
      K.faceGraph_connected.dist_triangle
    have h2 : (K.faceDist (K.gap i) F' : ℤ) ≤ K.faceDist (K.gap i) F + 1 := by
      exact_mod_cast htri.trans (Nat.add_le_add_left hFF _)
    calc K.extend val F' ≤ val i + (K.faceDist (K.gap i) F' : ℤ) :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ ≤ val i + K.faceDist (K.gap i) F + 1 := by linarith
      _ = K.extend val F + 1 := by rw [extend, hi]
  intro c c' hcc hc
  have hF : M.IsCornerFace (M.vert c) (M.cornerFace c) := M.isCornerFace_cornerFace c
  have hF' : M.IsCornerFace (M.vert c) (M.cornerFace c') := ⟨c', hcc.symm, rfl⟩
  have k1 := key _ _ (K.faceDist_le_one hc hF hF')
  have k2 := key _ _ (K.faceDist_le_one hc hF' hF)
  rw [abs_le]
  constructor <;> linarith

variable {K} in
 
theorem IsLip.max {g h : M.Face → ℤ} (hg : K.IsLip g) (hh : K.IsLip h) :
    K.IsLip fun F => max (g F) (h F) := fun c c' hcc hc =>
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hg c c' hcc hc) (hh c c' hcc hc))

variable {K} in
 
theorem IsLip.min {g h : M.Face → ℤ} (hg : K.IsLip g) (hh : K.IsLip h) :
    K.IsLip fun F => min (g F) (h F) := fun c c' hcc hc =>
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hg c c' hcc hc) (hh c c' hcc hc))

end Disc

end GNW
end Source_TorusLevel

section Source_DiscOrient
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (N : CMap D)

 
private lemma or_reach_head {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.head e = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, e, he, _, hb⟩
  · exact absurd h.symm hab
  · exact ⟨e, he, hb⟩

 
private lemma or_reach_vert {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.vert e = a := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, ha, _⟩, _⟩
  · exact absurd h hab
  · exact ⟨e, he, ha⟩

 
private lemma or_degIn_erase (F : Finset D) (e : D) (v : N.Vertex) :
    N.degIn (F.erase e) v + (if e ∈ F ∧ N.vert e = v then 1 else 0) = N.degIn F v := by
  unfold degIn
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 h)
  · rw [Finset.erase_eq_of_notMem (by simpa [Finset.mem_filter] using h), add_zero]

 
private lemma or_card_filter_insert {O : Finset D} {e : D} (he : e ∉ O) (p : D → Prop)
    [DecidablePred p] :
    ((insert e O).filter p).card = (O.filter p).card + (if p e then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => he (Finset.mem_filter.1 h').1)]
  · rw [add_zero]

 

private lemma or_reach_erase {F : Finset D} (hα : ∀ e ∈ F, N.α e ∈ F) {d : D} {x y : N.Vertex}
    (hdv : N.vert d = x) (hdy : N.head d = y) (hxy : x ≠ y)
    (huniq : ∀ e ∈ F, N.vert e = x → e = d) {a b : N.Vertex} (ha : a ≠ x)
    (h : N.FReach F a b) :
    N.FReach ((F.erase d).erase (N.α d)) a (if b = x then y else b) := by
  induction h with
  | refl => rw [if_neg ha]; try exact Relation.ReflTransGen.refl
  | @tail b' c' _ hbc ih =>
    obtain ⟨e, he, heb, hec⟩ := hbc
    by_cases hcx : c' = x
    · have h1 : N.α e = d := huniq _ (hα e he) (hec.trans hcx)
      have he' : e = N.α d := by rw [← h1, N.α_α']
      have hb : b' = y := by rw [← heb, he']; exact hdy
      rw [if_pos hcx]
      rw [hb, if_neg (Ne.symm hxy)] at ih
      exact ih
    · rw [if_neg hcx]
      by_cases hbx : b' = x
      · have hed : e = d := huniq e he (heb.trans hbx)
        rw [if_pos hbx] at ih
        have hc : c' = y := by rw [← hec, hed]; exact hdy
        rw [hc]; exact ih
      · rw [if_neg hbx] at ih
        refine Relation.ReflTransGen.tail ih ⟨e, ?_, heb, hec⟩
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, he⟩⟩
        · intro hed
          apply hcx
          rw [← hec, hed]
          show N.vert (N.α (N.α d)) = x
          rw [N.α_α']; exact hdv
        · intro hed
          exact hbx (by rw [← heb, hed]; exact hdv)

private theorem or_main (n : ℕ) : ∀ (F : Finset D), F.card = n → (∀ d ∈ F, N.α d ∈ F) →
    (∀ v, N.degIn F v ≤ 2) → ∀ (st : N.Vertex → Prop) [DecidablePred st],
    (∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w)) →
    (∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) →
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro F hcard hα hle st _ hst hacyc
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨d0, hd0⟩
  · refine ⟨∅, Finset.empty_subset _, by simp, fun v => ?_⟩
    simp [degIn]
  
  obtain ⟨x, hx1, -⟩ := hacyc d0 hd0
  obtain ⟨d, hdx⟩ := Finset.card_eq_one.1
    (show (F.filter fun d => N.vert d = x).card = 1 from hx1)
  have hdmem : d ∈ F.filter (fun d => N.vert d = x) := by
    rw [hdx]; exact Finset.mem_singleton_self d
  have hdF : d ∈ F := (Finset.mem_filter.1 hdmem).1
  have hdv : N.vert d = x := (Finset.mem_filter.1 hdmem).2
  have huniq : ∀ e ∈ F, N.vert e = x → e = d := fun e he hev => by
    have : e ∈ F.filter (fun d => N.vert d = x) := Finset.mem_filter.2 ⟨he, hev⟩
    rw [hdx] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨y, hdy⟩ : ∃ y, N.head d = y := ⟨_, rfl⟩
  have hαd : N.α d ∈ F := hα d hdF
  have hαdv : N.vert (N.α d) = y := hdy
  have hαdh : N.head (N.α d) = x := by
    show N.vert (N.α (N.α d)) = x
    rw [N.α_α']; exact hdv
  have hxy : x ≠ y := by
    intro h
    exact N.α_ne d (huniq (N.α d) hαd (hαdv.trans h.symm))
  
  obtain ⟨F', hF'⟩ : ∃ F', F' = (F.erase d).erase (N.α d) := ⟨_, rfl⟩
  have hmem' : ∀ e, e ∈ F' ↔ e ≠ N.α d ∧ e ≠ d ∧ e ∈ F := by
    intro e; rw [hF', Finset.mem_erase, Finset.mem_erase]
  have hF'sub : F' ⊆ F := fun e he => ((hmem' e).1 he).2.2
  have hcard' : F'.card < n := by
    have h1 := Finset.card_erase_add_one hdF
    have h2 := Finset.card_erase_add_one
      (Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩ : N.α d ∈ F.erase d)
    rw [hF']; omega
  have hα' : ∀ e ∈ F', N.α e ∈ F' := by
    intro e he
    rw [hmem'] at he ⊢
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨fun h => h2 (N.α.injective h), fun h => h1 ?_, hα e h3⟩
    rw [← h, N.α_α']
  have hdeg : ∀ v, N.degIn F' v + (if y = v then 1 else 0) + (if x = v then 1 else 0) =
      N.degIn F v := by
    intro v
    have h1 := N.or_degIn_erase (F.erase d) (N.α d) v
    have h2 := N.or_degIn_erase F d v
    have hm : N.α d ∈ F.erase d := Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩
    simp only [hm, hdF, true_and, hαdv, hdv] at h1 h2
    rw [hF']; omega
  have hdeg_x : N.degIn F' x = 0 := by
    have := hdeg x
    rw [if_neg hxy.symm, if_pos rfl] at this
    omega
  have hdeg_y : N.degIn F' y + 1 = N.degIn F y := by
    have := hdeg y
    rw [if_pos rfl, if_neg hxy] at this
    omega
  have hdeg_o : ∀ v, v ≠ x → v ≠ y → N.degIn F' v = N.degIn F v := by
    intro v hvx hvy
    have := hdeg v
    rw [if_neg (Ne.symm hvy), if_neg (Ne.symm hvx)] at this
    omega
  have hle' : ∀ v, N.degIn F' v ≤ 2 := by
    intro v; have := hdeg v; have := hle v; omega
  
  have hyF' : (∃ e ∈ F', N.vert e = y) → N.degIn F y = 2 := by
    rintro ⟨e, he, hey⟩
    have h1 : 0 < N.degIn F' y := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hey⟩⟩
    have := hle y
    omega
  have hreach_y : ∀ u, u ≠ y → N.FReach F' u y → N.degIn F y = 2 := by
    intro u hu h
    obtain ⟨e, he, hey⟩ := N.or_reach_head h hu
    exact hyF' ⟨N.α e, hα' e he, hey⟩
  have hfromx : ∀ w, w ≠ x → N.FReach F x w → N.FReach F y w := by
    intro w hw h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hex, hec⟩, hcw⟩
    · exact absurd h hw.symm
    · have hed : e = d := huniq e he hex
      have hc : c = y := by rw [← hec, hed]; exact hdy
      rw [hc] at hcw
      exact hcw
  have hR : ∀ {a b : N.Vertex}, a ≠ x → N.FReach F a b → N.FReach F' a (if b = x then y else b) := by
    intro a b ha h
    rw [hF']
    exact N.or_reach_erase hα hdv hdy hxy huniq ha h
  
  obtain ⟨st', hsty, hsto⟩ : ∃ st' : N.Vertex → Prop, (st' y ↔ st x) ∧ ∀ v, v ≠ y → (st' v ↔ st v) :=
    ⟨fun v => if v = y then st x else st v, by simp, fun v hv => by simp [hv]⟩
  have hst' : ∀ v, N.degIn F' v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F' w = 1 ∧ N.FReach F' v w ∧ (st' v ↔ ¬ st' w) := by
    intro v hv
    by_cases hvy : v = y
    · rw [hvy] at hv ⊢
      have hy2 : N.degIn F y = 2 := by have := hdeg_y; omega
      obtain ⟨w, hwx, hw1, hxw, hstw⟩ := hst x hx1
      have hyw := hR hxy.symm (hfromx w hwx hxw)
      rw [if_neg hwx] at hyw
      have hwy : w ≠ y := by intro h; rw [h] at hw1; omega
      refine ⟨w, hwy, ?_, hyw, ?_⟩
      · rw [hdeg_o w hwx hwy]; exact hw1
      · rw [hsty, hsto w hwy]; exact hstw
    · have hvx : v ≠ x := by intro h; rw [h, hdeg_x] at hv; exact absurd hv (by decide)
      have hv1 : N.degIn F v = 1 := by rw [← hdeg_o v hvx hvy]; exact hv
      obtain ⟨w, hwv, hw1, hvw, hstw⟩ := hst v hv1
      have hvw' := hR hvx hvw
      by_cases hwx : w = x
      · rw [if_pos hwx] at hvw'
        have hy2 := hreach_y v hvy hvw'
        refine ⟨y, Ne.symm hvy, by have := hdeg_y; omega, hvw', ?_⟩
        rw [hsto v hvy, hsty, ← hwx]; exact hstw
      · rw [if_neg hwx] at hvw'
        have hwy : w ≠ y := by
          intro h
          rw [h] at hvw' hw1
          have := hreach_y v hvy hvw'
          omega
        refine ⟨w, hwv, ?_, hvw', ?_⟩
        · rw [hdeg_o w hwx hwy]; exact hw1
        · rw [hsto v hvy, hsto w hwy]; exact hstw
  have hacyc' : ∀ e ∈ F', ∃ w, N.degIn F' w = 1 ∧ N.FReach F' (N.vert e) w := by
    intro e he
    obtain ⟨_, hed, heF⟩ := (hmem' e).1 he
    have hux : N.vert e ≠ x := fun h => hed (huniq e heF h)
    obtain ⟨w, hw1, hw⟩ := hacyc e heF
    have hw' := hR hux hw
    refine ⟨if w = x then y else w, ?_, hw'⟩
    by_cases hw'' : (if w = x then y else w) = y
    · rw [hw'']
      have hy2 : N.degIn F y = 2 := by
        by_cases huy : N.vert e = y
        · exact hyF' ⟨e, he, huy⟩
        · rw [hw''] at hw'
          exact hreach_y _ huy hw'
      have := hdeg_y
      omega
    · have hwx : w ≠ x := fun h => hw'' (if_pos h)
      rw [if_neg hwx] at hw'' ⊢
      rw [hdeg_o w hwx hw'']; exact hw1
  
  have hsty1 : N.degIn F y = 1 → (st y ↔ ¬ st x) := by
    intro hy1
    obtain ⟨w, hwx, _, hxw, hstw⟩ := hst x hx1
    have hyw := hR hxy.symm (hfromx w hwx hxw)
    rw [if_neg hwx] at hyw
    have hwy : w = y := by
      by_contra hwy
      obtain ⟨e, he, hey⟩ := N.or_reach_vert hyw (Ne.symm hwy)
      have := hyF' ⟨e, he, hey⟩
      omega
    rw [hwy] at hstw
    tauto
  
  obtain ⟨O', hO'sub, hO'α, hO'cnt⟩ := ih F'.card hcard' F' rfl hα' hle' st' hst' hacyc'
  
  obtain ⟨e0, he0, hve0, hhe0⟩ : ∃ e0, (e0 = d ∨ e0 = N.α d) ∧
      N.vert e0 = (if st x then x else y) ∧ N.head e0 = (if st x then y else x) := by
    by_cases hsx : st x
    · exact ⟨d, Or.inl rfl, by rw [if_pos hsx, hdv], by rw [if_pos hsx, hdy]⟩
    · exact ⟨N.α d, Or.inr rfl, by rw [if_neg hsx]; exact hαdv, by rw [if_neg hsx]; exact hαdh⟩
  have he0F : e0 ∈ F := by rcases he0 with h | h <;> rw [h] <;> assumption
  have he0F' : e0 ∉ F' := by
    intro h
    obtain ⟨h1, h2, _⟩ := (hmem' e0).1 h
    rcases he0 with h | h
    · exact h2 h
    · exact h1 h
  have he0O' : e0 ∉ O' := fun h => he0F' (hO'sub h)
  refine ⟨insert e0 O', Finset.insert_subset he0F (hO'sub.trans hF'sub), ?_, fun v => ?_⟩
  · intro z hz
    by_cases hzF' : z ∈ F'
    · have hαz := hα' z hzF'
      have hz0 : z ≠ e0 := fun h => he0F' (h ▸ hzF')
      have hαz0 : N.α z ≠ e0 := fun h => he0F' (h ▸ hαz)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hz0, hαz0, false_or]
      exact hO'α z hzF'
    · have hzd : z = d ∨ z = N.α d := by
        by_contra hc
        push_neg at hc
        exact hzF' ((hmem' z).2 ⟨hc.2, hc.1, hz⟩)
      have hzO' : z ∉ O' := fun h => hzF' (hO'sub h)
      have hαzF' : N.α z ∉ F' := fun h => hzF' (by simpa using hα' _ h)
      have hαzO' : N.α z ∉ O' := fun h => hαzF' (hO'sub h)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hzO', hαzO', or_false]
      have hne := N.α_ne d
      rcases hzd with h | h <;> rcases he0 with h' | h' <;> rw [h, h'] <;>
        simp [hne, Ne.symm hne]
  · rw [or_card_filter_insert he0O', or_card_filter_insert he0O', (hO'cnt v).1, (hO'cnt v).2,
      hve0, hhe0]
    by_cases hvx : v = x
    · rw [hvx, hdeg_x, hx1]
      by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm]
    by_cases hvy : v = y
    · rw [hvy]
      have hy12 : N.degIn F y = 1 ∨ N.degIn F y = 2 := by
        have := hle y
        have : 0 < N.degIn F y := Finset.card_pos.2 ⟨N.α d, Finset.mem_filter.2 ⟨hαd, hαdv⟩⟩
        omega
      rcases hy12 with hy1 | hy2
      · have hy0 : N.degIn F' y = 0 := by have := hdeg_y; omega
        have h := hsty1 hy1
        rw [hy0, hy1]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, h]
      · have hy1' : N.degIn F' y = 1 := by have := hdeg_y; omega
        rw [hy1', hy2]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, hsty]
    · rw [hdeg_o v hvx hvy]
      by_cases hsx : st x <;> simp [hsx, Ne.symm hvx, Ne.symm hvy, hsto v hvy]

 
theorem exists_orientation (F : Finset D) (hα : ∀ d ∈ F, N.α d ∈ F)
    (hle : ∀ v, N.degIn F v ≤ 2) (st : N.Vertex → Prop) [DecidablePred st]
    (hst : ∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w))
    (hacyc : ∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) :
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) :=
  N.or_main F.card F rfl hα hle st hst hacyc

end GNW.CMap
end Source_DiscOrient
