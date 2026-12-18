import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part018
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part019
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscRowPath
open Classical

namespace GNW.Five

open GNW

universe u

namespace RowGraph

variable {Rg : RowGraph.{u}}

 

 
noncomputable def rp (a b : Rg.X) (o : ℕ) : Rg.X := (Rg.next ^ ((Rg.dist a b).sign * (o : ℤ))) a

 
noncomputable def rlen (a b : Rg.X) : ℕ := (Rg.dist a b).natAbs

lemma rp_zero (a b : Rg.X) : Rg.rp a b 0 = a := by simp [rp]

lemma row_rp (a b : Rg.X) (o : ℕ) : Rg.row (Rg.rp a b o) = Rg.row a := row_zpow' _ _

lemma dist_rp (a b : Rg.X) (o : ℕ) : Rg.dist a (Rg.rp a b o) = (Rg.dist a b).sign * o :=
  dist_zpow _ _

lemma rp_rlen {a b : Rg.X} (hr : Rg.row a = Rg.row b) : Rg.rp a b (Rg.rlen a b) = b := by
  unfold rp rlen
  rw [Int.sign_mul_natAbs, dist_spec hr]

lemma rp_succ (a b : Rg.X) (o : ℕ) :
    Rg.rp a b (o + 1) = (Rg.next ^ (Rg.dist a b).sign) (Rg.rp a b o) := by
  unfold rp
  rw [← zpow_add_apply]
  congr 2
  push_cast
  ring

lemma rp_inj {a b : Rg.X} (hd : Rg.dist a b ≠ 0) {o o' : ℕ} (h : Rg.rp a b o = Rg.rp a b o') :
    o = o' := by
  have := zpow_inj h
  have hs : (Rg.dist a b).sign ≠ 0 := by rwa [Ne, Int.sign_eq_zero_iff_zero]
  have : (o : ℤ) = o' := mul_left_cancel₀ hs this
  exact_mod_cast this

lemma rp_eq_zero_dist {a b : Rg.X} (hd : Rg.dist a b = 0) (o : ℕ) : Rg.rp a b o = a := by
  simp [rp, hd]

 
lemma mem_rp_iff {a b : Rg.X} (hr : Rg.row a = Rg.row b) (x : Rg.X) :
    (∃ o ≤ Rg.rlen a b, Rg.rp a b o = x) ↔
      Rg.row x = Rg.row a ∧ ((0 ≤ Rg.dist a x ∧ Rg.dist a x ≤ Rg.dist a b) ∨
        (Rg.dist a b ≤ Rg.dist a x ∧ Rg.dist a x ≤ 0)) := by
  constructor
  · rintro ⟨o, ho, rfl⟩
    refine ⟨row_rp _ _ _, ?_⟩
    rw [dist_rp]
    unfold rlen at ho
    rcases lt_trichotomy (Rg.dist a b) 0 with h | h | h
    · right; rw [Int.sign_eq_neg_one_of_neg h]; omega
    · left; rw [h]; simp
    · left; rw [Int.sign_eq_one_of_pos h]; omega
  · rintro ⟨hx, hd⟩
    have hd' : Rg.row a = Rg.row x := hx.symm
    rcases lt_trichotomy (Rg.dist a b) 0 with h | h | h
    · refine ⟨(Rg.dist a x).natAbs, by unfold rlen; omega, ?_⟩
      unfold rp
      rw [Int.sign_eq_neg_one_of_neg h, show (-1 : ℤ) * ((Rg.dist a x).natAbs : ℤ) = Rg.dist a x by
        omega, dist_spec hd']
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [rp_zero]
      exact eq_of_dist hd' (by omega)
    · refine ⟨(Rg.dist a x).natAbs, by unfold rlen; omega, ?_⟩
      unfold rp
      rw [Int.sign_eq_one_of_pos h, show (1 : ℤ) * ((Rg.dist a x).natAbs : ℤ) = Rg.dist a x by
        omega, dist_spec hd']

 
noncomputable def rpList (a b : Rg.X) : List Rg.X := (List.range (Rg.rlen a b + 1)).map (Rg.rp a b)

lemma rpList_length (a b : Rg.X) : (Rg.rpList a b).length = Rg.rlen a b + 1 := by
  simp [rpList]

lemma rpList_getElem (a b : Rg.X) (o : ℕ) (h : o < (Rg.rpList a b).length) :
    (Rg.rpList a b)[o] = Rg.rp a b o := by
  simp [rpList]

lemma rpList_ne_nil (a b : Rg.X) : Rg.rpList a b ≠ [] := by
  rw [← List.length_pos_iff, rpList_length]; omega

lemma mem_rpList (a b x : Rg.X) : x ∈ Rg.rpList a b ↔ ∃ o ≤ Rg.rlen a b, Rg.rp a b o = x := by
  simp only [rpList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨o, ho, rfl⟩; exact ⟨o, by omega, rfl⟩
  · rintro ⟨o, ho, rfl⟩; exact ⟨o, by omega, rfl⟩

lemma rpList_head (a b : Rg.X) : (Rg.rpList a b).head (rpList_ne_nil a b) = a := by
  rw [List.head_eq_getElem, rpList_getElem, rp_zero]

lemma rpList_getLast {a b : Rg.X} (hr : Rg.row a = Rg.row b) :
    (Rg.rpList a b).getLast (rpList_ne_nil a b) = b := by
  rw [List.getLast_eq_getElem, rpList_getElem]
  simp only [rpList_length, Nat.add_sub_cancel]
  exact rp_rlen hr

lemma rpList_nodup (a b : Rg.X) : (Rg.rpList a b).Nodup := by
  unfold rpList
  by_cases hd : Rg.dist a b = 0
  · have : Rg.rlen a b = 0 := by unfold rlen; rw [hd]; rfl
    rw [this]; simp
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro x _ y _ h
    exact rp_inj hd h

end RowGraph

 

section Cat

variable {α : Type*}

 
def catUpTo (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | K + 1 => catUpTo f K ++ f K

variable (f : ℕ → List α)

@[simp] lemma catUpTo_zero : catUpTo f 0 = [] := rfl

lemma catUpTo_succ (K : ℕ) : catUpTo f (K + 1) = catUpTo f K ++ f K := rfl

lemma catUpTo_length (K : ℕ) :
    (catUpTo f K).length = ∑ k ∈ Finset.range K, (f k).length := by
  induction K with
  | zero => simp
  | succ K ih => rw [catUpTo_succ, List.length_append, ih, Finset.sum_range_succ]

lemma catUpTo_prefix {k K : ℕ} (h : k ≤ K) : catUpTo f k <+: catUpTo f K := by
  induction K with
  | zero => rw [Nat.le_zero.1 h]
  | succ K ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

lemma getElem_catUpTo {k K o : ℕ} (hk : k < K) (ho : o < (f k).length) :
    (catUpTo f K)[(catUpTo f k).length + o]'(by
      have := (catUpTo_prefix f (Nat.succ_le_of_lt hk)).length_le
      rw [catUpTo_succ, List.length_append] at this
      omega) = (f k)[o] := by
  have hp := catUpTo_prefix f (Nat.succ_le_of_lt hk)
  have hlt : (catUpTo f k).length + o < (catUpTo f (k + 1)).length := by
    rw [catUpTo_succ, List.length_append]; omega
  rw [← List.IsPrefix.getElem hp hlt]
  simp only [catUpTo_succ]
  rw [List.getElem_append_right (by omega)]
  simp

lemma mem_catUpTo {x : α} {K : ℕ} : x ∈ catUpTo f K ↔ ∃ k < K, x ∈ f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [catUpTo_succ, List.mem_append, ih]
    constructor
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, by omega, hx⟩
      · exact ⟨K, by omega, hx⟩
    · rintro ⟨k, hk, hx⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact Or.inl ⟨k, h, hx⟩
      · exact Or.inr hx

lemma catUpTo_getLast? (hne : ∀ k, f k ≠ []) (K : ℕ) :
    (catUpTo f (K + 1)).getLast? = (f K).getLast? := by
  rw [catUpTo_succ, List.getLast?_append]
  cases h : (f K).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) (hne K)
  | some x => simp

lemma isChain_catUpTo {R : α → α → Prop} (hne : ∀ k, f k ≠ []) {K : ℕ}
    (hch : ∀ k < K, (f k).IsChain R)
    (hlink : ∀ k, k + 1 < K → ∀ x ∈ (f k).getLast?, ∀ y ∈ (f (k + 1)).head?, R x y) :
    (catUpTo f K).IsChain R := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [catUpTo_succ, List.isChain_append]
    refine ⟨ih (fun k hk => hch k (by omega)) (fun k hk => hlink k (by omega)),
      hch K (by omega), ?_⟩
    intro x hx y hy
    cases K with
    | zero => simp at hx
    | succ K =>
      rw [catUpTo_getLast? f hne] at hx
      exact hlink K (by omega) x hx y hy

lemma nodup_catUpTo {K : ℕ} (hnd : ∀ k < K, (f k).Nodup)
    (hdisj : ∀ k k', k < k' → k' < K → List.Disjoint (f k) (f k')) : (catUpTo f K).Nodup := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [catUpTo_succ, List.nodup_append]
    refine ⟨ih (fun k hk => hnd k (by omega)) (fun k k' h h' => hdisj k k' h (by omega)),
      hnd K (by omega), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨k, hk, hxk⟩ := (mem_catUpTo f).1 hx
    exact hdisj k K hk (by omega) hxk hy

lemma catUpTo_head? (hne : ∀ k, f k ≠ []) {K : ℕ} (hK : 0 < K) :
    (catUpTo f K).head? = (f 0).head? := by
  induction K with
  | zero => omega
  | succ K ih =>
    rw [catUpTo_succ, List.head?_append]
    cases K with
    | zero => simp
    | succ K => rw [ih (by omega)]; cases h : (f 0).head? <;> simp_all

end Cat

end GNW.Five
end Source_TorusFiveDiscRowPath

section Source_TorusTightVertex
open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 


theorem vertex_struct {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) :=
  T.vertex_struct_pf ho

 
theorem H_step {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) :=
  T.H_step_pf h z

 
theorem lev_rowNext {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z :=
  T.lev_rowNext_pf ho z

 
theorem not_g_of_hi {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q :=
  T.not_g_of_hi_pf h

theorem g_of_lo {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q :=
  T.g_of_lo_pf h

theorem g_α (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q :=
  T.g_α_pf q

 
theorem g_out {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) :=
  T.g_out_pf hx

theorem not_g_in {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) :=
  T.not_g_in_pf hx

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightVertex

section Source_TorusTightSimple
open Equiv Function

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 

theorem isSimple_of_min (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple :=
  isSimple_of_min_pf τ hY hwdA hwdB hBY hne S hS hn hmin

 
theorem isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple :=
  isSimple_of_min τ hY hwdA hwdB hBY hne S hS hn fun m S' hS' => by
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega

end GNW.CMap.TorusCoords
end Source_TorusTightSimple
