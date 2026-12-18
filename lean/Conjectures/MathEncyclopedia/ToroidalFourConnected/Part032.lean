import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part012
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part021
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part024
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part025
import Mathlib.Logic.Equiv.Fin.Rotate

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscBridgePDisc
open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

namespace Bridge

theorem tDart_inj : Function.Injective K.tDart := fun i j h => t_inj K (by simp [Disc.t, h])

theorem n_pos' : 0 < K.n := by
  rw [← K.deg_ω]
  exact Finset.card_pos.2 ⟨K.x0, by simp⟩

 
theorem exists_tDart' {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [Disc.ω] using vert_tDart K i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ (tDart_inj K)]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [Disc.ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩

theorem pow_n_x0 : (M.σ ^ K.n) K.x0 = K.x0 := by
  have hv : M.vert ((M.σ ^ K.n) K.x0) = K.ω := by simp [Disc.ω, vert_σ_pow]
  obtain ⟨i, hi⟩ := exists_tDart' K hv
  have hlt := i.isLt
  have h2 : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
    apply (M.σ ^ (i : ℕ)).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact hi.symm
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by simp [Disc.tDart, h0]
    rw [← hi, this]
  · exfalso
    have : K.tDart ⟨K.n - i, by omega⟩ = K.tDart ⟨0, n_pos' K⟩ := by
      simp [Disc.tDart, h2]
    have := congrArg Fin.val (tDart_inj K this)
    simp at this
    omega

theorem pow_mod_x0 (k : ℕ) : (M.σ ^ (k % K.n)) K.x0 = (M.σ ^ k) K.x0 := by
  have h : ∀ m : ℕ, (M.σ ^ (K.n * m)) K.x0 = K.x0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_n_x0, ih]
  conv_rhs => rw [← Nat.mod_add_div k K.n, pow_add, Equiv.Perm.mul_apply, h]

 
theorem pairing_eq {n : ℕ} {P Q : Pairing n} (h : ∀ j, (P.π j : ℕ) = Q.π j) : P = Q := by
  cases P
  cases Q
  congr 1
  funext j
  exact Fin.ext (h j)

end Bridge

 
theorem isSimple (K : Disc M) : M.IsSimple := ⟨K.noLoop, K.noMulti⟩

 
noncomputable def toPDisc : PDisc M.Vertex K.n where
  Γ := M.toPGraph K.isSimple K.sphere
  ω := K.ω
  t := K.t
  ω_mem := Finset.mem_univ _
  t_adj i := show M.Adj K.ω (K.t i) from ⟨K.tDart i, Bridge.vert_tDart K i, rfl⟩
  t_all v h := by
    obtain ⟨d, hd, rfl⟩ := (show M.Adj K.ω v from h)
    obtain ⟨i, rfl⟩ := Bridge.exists_tDart' K hd
    exact ⟨i, rfl⟩
  t_inj := Bridge.t_inj K
  t_rot i := by
    show M.pRot K.ω (M.head (K.tDart i)) = K.t (finRotate K.n i)
    have h := K.isSimple.pRot_dart (K.tDart i)
    rw [Bridge.vert_tDart] at h
    rw [h]
    simp only [Disc.t, Disc.tDart]
    rw [Pairing.val_finRotate, Bridge.pow_mod_x0, pow_succ', Equiv.Perm.mul_apply]

theorem compat_toPDisc : K.Compat K.toPDisc :=
  ⟨fun _ _ => Iff.rfl, fun _ => Finset.mem_univ _, rfl, fun _ => rfl⟩

end Disc

end GNW
end Source_DiscBridgePDisc

section Source_PlanarTYGeom
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

 

 
lemma cross_end {p m q : ℕ} (hpm : p < m) (hmq : m < q) (hq : q ≤ X.j) {l₁ l₂ : List V}
    (h₁ : P.IsPathFT l₁ (X.c p) (X.c q)) (h₂ : P.IsPathFT l₂ (X.c m) (X.c (X.j + 1))) :
    ∃ z, z ∈ l₁ ∧ z ∈ l₂ :=
  IsFaceCycle.sep P X.hC hpm hmq (by have := X.j_lt_n; omega) X.hjn (Or.inr (by omega)) h₁ h₂

 
lemma cross_start {p m q : ℕ} (hp : 0 < p) (hpm : p < m) (hmq : m < q) (hq : q ≤ X.j)
    {l₁ l₂ : List V} (h₁ : P.IsPathFT l₁ (X.c p) (X.c q))
    (h₂ : P.IsPathFT l₂ (X.c m) (X.c 0)) : ∃ z, z ∈ l₁ ∧ z ∈ l₂ :=
  IsFaceCycle.sep P X.hC hpm hmq (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega)
    (Or.inl hp) h₁ h₂

 

lemma cut_i : X.IsCut X.i := by
  refine ⟨le_rfl, X.hij, ?_⟩
  intro w _ p hp q _ h
  have := (X.mem_SAtt.1 hp).1; omega

lemma cut_j : X.IsCut X.j := by
  refine ⟨X.hij, le_rfl, ?_⟩
  intro w _ p _ q hq h
  have := (X.mem_SAtt.1 hq).2.1; omega

 
lemma spanning {m : ℕ} (hg : (X.grp m).Nonempty) :
    ∃ w ∈ P.verts \ X.R, X.nxt m ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  have h := X.mem_grp.1 ((X.grp m).min'_mem hg)
  rw [X.nxt_eq_min hg]
  exact h.2.2

lemma nxt_mem_grp {m : ℕ} (hg : (X.grp m).Nonempty) : X.nxt m ∈ X.grp m := by
  rw [X.nxt_eq_min hg]; exact (X.grp m).min'_mem hg

lemma nxt_le_of_mem_grp {m a : ℕ} (ha : a ∈ X.grp m) : X.nxt m ≤ a := by
  rw [X.nxt_eq_min ⟨a, ha⟩]; exact (X.grp m).min'_le a ha

 
lemma SAtt_sub_of_between {a m : ℕ} (ha : X.IsCut a) (hm : X.IsCut m) {w : V}
    (hw : w ∈ P.verts \ X.R) {y : ℕ} (hy : y ∈ X.SAtt w) (hay : a < y) (hym : y < m) :
    X.SAtt w ⊆ Finset.Icc a m := by
  intro q hq
  rw [Finset.mem_Icc]
  constructor
  · by_contra h
    exact ha.2.2 w hw q hq y hy ⟨by omega, hay⟩
  · by_contra h
    exact hm.2.2 w hw y hy q hq ⟨hym, by omega⟩

 
lemma not_cut_inside {m : ℕ} (hg : (X.grp m).Nonempty) {y : ℕ} (h1 : X.nxt m < y)
    (h2 : y < m) : ¬ X.IsCut y := by
  intro hy
  obtain ⟨w, hw, ha, hm⟩ := X.spanning hg
  exact hy.2.2 w hw _ ha _ hm ⟨h1, h2⟩

 
lemma cut_le_nxt {m1 m2 : ℕ} (h1 : X.IsCut m1) (hg : (X.grp m2).Nonempty) (h12 : m1 < m2) :
    m1 ≤ X.nxt m2 := by
  by_contra h
  exact X.not_cut_inside hg (by omega) h12 h1

 

 

lemma geo_sep {l m r m' : ℕ} (hlm : l < m) (hmr : m < r) (hr : r < X.n) (hm' : m' < X.n)
    (hout : m' < l ∨ r < m') {A B : Set V} (hA : P.ReachIn A (X.c l) (X.c r)) (hlA : X.c l ∈ A)
    (hB : P.ReachIn B (X.c m) (X.c m')) (hmB : X.c m ∈ B) : ∃ z, z ∈ A ∧ z ∈ B := by
  obtain ⟨p, hp, hpA⟩ := P.exists_isPathFT_of_reachIn hA (X.c_mem_verts l) hlA
  obtain ⟨q, hq, hqB⟩ := P.exists_isPathFT_of_reachIn hB (X.c_mem_verts m) hmB
  obtain ⟨z, hz1, hz2⟩ := IsFaceCycle.sep P X.hC hlm hmr hr hm' hout hp hq
  exact ⟨z, hpA z hz1, hqB z hz2⟩

 
lemma geo_reach_att {w p q : V} (hp : p ∈ P.att X.R w) (hq : q ∈ P.att X.R w) :
    P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} p q := by
  obtain ⟨-, z1, hz1, hz1p⟩ := P.mem_att.1 hp
  obtain ⟨-, z2, hz2, hz2q⟩ := P.mem_att.1 hq
  have h1 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} p z1 :=
    P.reachIn_of_adj (P.adj_symm hz1p) (Or.inr (Or.inl rfl)) (Or.inl hz1)
  have h2 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} z1 z2 :=
    P.reachIn_mono (fun z hz => Or.inl hz) (P.reachIn_of_mem_comp hz1 hz2)
  have h3 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} z2 q :=
    P.reachIn_of_adj hz2q (Or.inl hz2) (Or.inr (Or.inr rfl))
  exact P.reachIn_trans (P.reachIn_trans h1 h2) h3

 
lemma geo_reach_T_end {t : V} (ht : t ∈ X.T) : P.ReachIn {z | z ∈ X.T} t (X.c (X.j + 1)) := by
  obtain ⟨l₁, l₂, hl, -, h₂⟩ := X.hT.exists_split ht
  exact h₂.reachIn (fun z hz => by
    rw [Set.mem_setOf_eq, hl]; exact List.mem_append_right _ hz)

 
lemma geo_path_two_split {l : List V} {x y a b : V} (h : P.IsPathFT l x y) (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) :
    (∃ L₁ L₂, P.IsPathFT L₁ x a ∧ P.IsPathFT L₂ b y ∧ (∀ z ∈ L₁, z ∈ l) ∧ (∀ z ∈ L₂, z ∈ l) ∧
      ∀ z ∈ L₁, z ∉ L₂) ∨
    (∃ L₁ L₂, P.IsPathFT L₁ x b ∧ P.IsPathFT L₂ a y ∧ (∀ z ∈ L₁, z ∈ l) ∧ (∀ z ∈ L₂, z ∈ l) ∧
      ∀ z ∈ L₁, z ∉ L₂) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h.exists_split ha
  rcases List.mem_append.1 hb with hb1 | hb2
  · 
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb1
    have h' : P.IsPathFT (m₁ ++ b :: (m₂ ++ a :: l₂)) x y := by
      have := h; rwa [List.append_assoc, List.cons_append] at this
    have hnd : ((m₁ ++ [b]) ++ (m₂ ++ a :: l₂)).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact h'.1.nodup
    right
    refine ⟨m₁ ++ [b], a :: l₂, h'.split.1, h₂, ?_, ?_, ?_⟩
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz1 hz2
      exact (List.nodup_append.1 hnd).2.2 z hz1 z (List.mem_append_right _ hz2) rfl
  · rcases List.mem_cons.1 hb2 with hba | hb2
    · exact absurd hba.symm hab
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb2
    have h₂' : P.IsPathFT ((a :: m₁) ++ b :: m₂) a y := h₂
    have hnd : ((l₁ ++ [a]) ++ (m₁ ++ b :: m₂)).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact h.1.nodup
    left
    refine ⟨l₁ ++ [a], b :: m₂, h₁, h₂'.split.2, ?_, ?_, ?_⟩
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz1 hz2
      exact (List.nodup_append.1 hnd).2.2 z hz1 z (List.mem_append_right _ hz2) rfl

lemma S_not_comp {z w : V} (hz : z ∈ X.S) : z ∉ P.comp X.R w :=
  P.not_mem_comp_of_mem (X.mem_R.2 (Or.inl hz))

lemma T_not_comp {z w : V} (hz : z ∈ X.T) : z ∉ P.comp X.R w :=
  P.not_mem_comp_of_mem (X.mem_R.2 (Or.inr hz))

lemma comp_ne_c {w z : V} {s : ℕ} (hz : z ∈ P.comp X.R w) (hs1 : X.i ≤ s) (hs2 : s ≤ X.j) :
    z ≠ X.c s := by
  rintro rfl; exact X.S_not_comp (X.c_mem_S hs1 hs2) hz

lemma c_not_T {s : ℕ} (hs1 : X.i ≤ s) (hs2 : s ≤ X.j) : X.c s ∉ X.T :=
  fun h => X.T_not_S h (X.c_mem_S hs1 hs2)

 
lemma comp_eq_of_interleave {w₁ w₂ : V} {x₁ y₁ x₂ y₂ : ℕ} (h1 : x₁ < y₁) (h2 : y₁ < x₂)
    (h3 : x₂ < y₂) (hx₁ : x₁ ∈ X.SAtt w₁) (hx₂ : x₂ ∈ X.SAtt w₁) (hy₁ : y₁ ∈ X.SAtt w₂)
    (hy₂ : y₂ ∈ X.SAtt w₂) : P.comp X.R w₁ = P.comp X.R w₂ := by
  rcases P.comp_eq_or_disjoint X.R w₁ w₂ with h | hd
  · exact h
  exfalso
  have hx₁' := X.mem_SAtt.1 hx₁
  have hx₂' := X.mem_SAtt.1 hx₂
  have hy₁' := X.mem_SAtt.1 hy₁
  have hy₂' := X.mem_SAtt.1 hy₂
  have hjn := X.j_lt_n
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep h1 h2 (by omega) (by omega) (Or.inr h3)
    (X.geo_reach_att hx₁'.2.2 hx₂'.2.2) (Or.inr (Or.inl rfl))
    (X.geo_reach_att hy₁'.2.2 hy₂'.2.2) (Or.inr (Or.inl rfl))
  simp only [Set.mem_setOf_eq] at hzA hzB
  rcases hzA with hz | rfl | rfl
  · rcases hzB with hz' | rfl | rfl
    · exact Finset.disjoint_left.1 hd hz hz'
    · exact X.comp_ne_c hz hy₁'.1 hy₁'.2.1 rfl
    · exact X.comp_ne_c hz hy₂'.1 hy₂'.2.1 rfl
  · rcases hzB with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hx₁'.1 hx₁'.2.1 rfl
    · have := (X.c_eq_iff hx₁'.2.1 hy₁'.2.1).1 hz'; omega
    · have := (X.c_eq_iff hx₁'.2.1 hy₂'.2.1).1 hz'; omega
  · rcases hzB with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hx₂'.1 hx₂'.2.1 rfl
    · have := (X.c_eq_iff hx₂'.2.1 hy₁'.2.1).1 hz'; omega
    · have := (X.c_eq_iff hx₂'.2.1 hy₂'.2.1).1 hz'; omega

 
theorem nxt_cut {m : ℕ} (hm : X.IsCut m) (him : X.i < m) :
    X.IsCut (X.nxt m) ∧ X.i ≤ X.nxt m := by
  have hmj := hm.2.1
  by_cases hg : (X.grp m).Nonempty
  · have ha := X.mem_grp.1 (X.nxt_mem_grp hg)
    refine ⟨⟨ha.1, by omega, ?_⟩, ha.1⟩
    intro w hw p hp q hq hpq
    obtain ⟨hpa, haq⟩ := hpq
    rcases lt_trichotomy q m with hqm | hqm | hqm
    · obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
      have hc := X.comp_eq_of_interleave hpa haq hqm hp hq ha0 hm0
      have hS : X.SAtt w = X.SAtt w0 := by
        apply X.SAtt_eq_of_mem_comp; rw [← hc]; exact P.mem_comp_self hw
      have hmw : m ∈ X.SAtt w := by rw [hS]; exact hm0
      have hp' : p ∈ X.grp m := X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hmw⟩
      have := X.nxt_le_of_mem_grp hp'; omega
    · subst hqm
      have hp' : p ∈ X.grp q := X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hq⟩
      have := X.nxt_le_of_mem_grp hp'; omega
    · exact hm.2.2 w hw p hp q hq ⟨by omega, hqm⟩
  · rw [X.nxt_eq_pred hg]
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    intro w hw p hp q hq hpq
    obtain ⟨hpa, haq⟩ := hpq
    rcases Nat.lt_or_ge m q with hqm | hqm
    · exact hm.2.2 w hw p hp q hq ⟨by omega, hqm⟩
    · have hqm' : q = m := by omega
      subst hqm'
      exact hg ⟨p, X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hq⟩⟩

 
theorem far_not_mem {w : V} (hw : w ∈ P.verts \ X.R) (hS : (X.SAtt w).Nonempty) {t : ℕ}
    (ht1 : X.j + 1 < t) (ht2 : t < X.n) : X.c t ∉ P.comp X.R w := by
  intro hct
  obtain ⟨y, hy⟩ := hS
  have hy' := X.mem_SAtt.1 hy
  obtain ⟨-, z0, hz0, hz0y⟩ := P.mem_att.1 hy'.2.2
  have hB : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = X.c y} (X.c y) (X.c t) :=
    P.reachIn_trans (P.reachIn_of_adj (P.adj_symm hz0y) (Or.inr rfl) (Or.inl hz0))
      (P.reachIn_mono (fun z hz => Or.inl hz) (P.reachIn_of_mem_comp hz0 hct))
  have hA : P.ReachIn {z | z ∈ X.T} (X.c 0) (X.c (X.j + 1)) := X.hT.reachIn (fun z hz => hz)
  have hi := X.hi
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep (l := 0) (m := y) (r := X.j + 1) (m' := t)
    (by omega) (by omega) X.hjn ht2 (Or.inr ht1) hA X.hT.first_mem hB (Or.inr rfl)
  simp only [Set.mem_setOf_eq] at hzA hzB
  rcases hzB with hz | rfl
  · exact X.T_not_comp hzA hz
  · exact X.c_not_T hy'.1 hy'.2.1 hzA

 
lemma att_both {m : ℕ} (hg : (X.grp m).Nonempty) {w : V}
    (hw : w ∈ X.GComp (X.nxt m) m) {t : V} (ht : t ∈ X.TAtt w) :
    X.nxt m ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  obtain ⟨hwR, hsub, hne, hna, hnm⟩ := X.mem_GComp.1 hw
  obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
  rcases P.comp_eq_or_disjoint X.R w w0 with hc | hd
  · have hS : X.SAtt w = X.SAtt w0 := by
      apply X.SAtt_eq_of_mem_comp; rw [← hc]; exact P.mem_comp_self hwR
    rw [hS]; exact ⟨ha0, hm0⟩
  have key : ∀ y ∈ X.SAtt w, y = X.nxt m ∨ y = m := by
    intro y hy
    have hy1 := Finset.mem_Icc.1 (hsub hy)
    by_contra hyy
    have hay : X.nxt m < y := lt_of_le_of_ne hy1.1 (fun h => hyy (Or.inl h.symm))
    have hym : y < m := lt_of_le_of_ne hy1.2 (fun h => hyy (Or.inr h))
    have hy' := X.mem_SAtt.1 hy
    have ha0' := X.mem_SAtt.1 ha0
    have hm0' := X.mem_SAtt.1 hm0
    have ht' := X.mem_TAtt.1 ht
    have htT := X.TAtt_mem_T ht
    have hjn := X.hjn
    have hB : P.ReachIn {z | (z ∈ P.comp X.R w ∨ z = X.c y ∨ z = t) ∨ z ∈ X.T}
        (X.c y) (X.c (X.j + 1)) :=
      P.reachIn_trans (P.reachIn_mono (fun z hz => Or.inl hz) (X.geo_reach_att hy'.2.2 ht'.1))
        (P.reachIn_mono (fun z hz => Or.inr hz) (X.geo_reach_T_end htT))
    obtain ⟨z, hzA, hzB⟩ := X.geo_sep hay hym (by omega) hjn (Or.inr (by omega))
      (X.geo_reach_att ha0'.2.2 hm0'.2.2) (Or.inr (Or.inl rfl)) hB
      (Or.inl (Or.inr (Or.inl rfl)))
    simp only [Set.mem_setOf_eq] at hzA hzB
    have hzB' : z ∈ P.comp X.R w ∨ z = X.c y ∨ z ∈ X.T := by
      rcases hzB with (h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [h]; exact htT))
      · exact Or.inr (Or.inr h)
    rcases hzA with hz | rfl | rfl
    · rcases hzB' with hz' | rfl | hz'
      · exact Finset.disjoint_left.1 hd hz' hz
      · exact X.comp_ne_c hz hy'.1 hy'.2.1 rfl
      · exact X.T_not_comp hz' hz
    · rcases hzB' with hz' | hz' | hz'
      · exact X.comp_ne_c hz' ha0'.1 ha0'.2.1 rfl
      · have := (X.c_eq_iff ha0'.2.1 hy'.2.1).1 hz'; omega
      · exact X.c_not_T ha0'.1 ha0'.2.1 hz'
    · rcases hzB' with hz' | hz' | hz'
      · exact X.comp_ne_c hz' hm0'.1 hm0'.2.1 rfl
      · have := (X.c_eq_iff hm0'.2.1 hy'.2.1).1 hz'; omega
      · exact X.c_not_T hm0'.1 hm0'.2.1 hz'
  constructor
  · by_contra ha
    refine hnm ((hne.subset_singleton_iff).1 fun y hy => ?_)
    rcases key y hy with h | h
    · exact absurd (h ▸ hy) ha
    · rw [h]; exact Finset.mem_singleton_self _
  · by_contra hm'
    refine hna ((hne.subset_singleton_iff).1 fun y hy => ?_)
    rcases key y hy with h | h
    · rw [h]; exact Finset.mem_singleton_self _
    · exact absurd (h ▸ hy) hm'

 

lemma no_cross_T {w w' : V} (hd : Disjoint (P.comp X.R w) (P.comp X.R w')) {a m : ℕ}
    (ha : a ∈ X.SAtt w') (hm : m ∈ X.SAtt w) (ham : a < m)
    {t t' : V} (ht : t ∈ P.att X.R w) (ht' : t' ∈ P.att X.R w')
    {L₁ L₂ : List V} (h₁ : P.IsPathFT L₁ (X.c 0) t) (h₂ : P.IsPathFT L₂ t' (X.c (X.j + 1)))
    (hL₁ : ∀ z ∈ L₁, z ∈ X.T) (hL₂ : ∀ z ∈ L₂, z ∈ X.T) (hL : ∀ z ∈ L₁, z ∉ L₂) : False := by
  have ha' := X.mem_SAtt.1 ha
  have hm' := X.mem_SAtt.1 hm
  have hi := X.hi
  have hjn := X.hjn
  have hA : P.ReachIn {z | z ∈ L₁ ∨ (z ∈ P.comp X.R w ∨ z = t ∨ z = X.c m)} (X.c 0) (X.c m) :=
    P.reachIn_trans (h₁.reachIn (fun z hz => Or.inl hz))
      (P.reachIn_mono (fun z hz => Or.inr hz) (X.geo_reach_att ht hm'.2.2))
  have hB : P.ReachIn {z | (z ∈ P.comp X.R w' ∨ z = X.c a ∨ z = t') ∨ z ∈ L₂}
      (X.c a) (X.c (X.j + 1)) :=
    P.reachIn_trans (P.reachIn_mono (fun z hz => Or.inl hz) (X.geo_reach_att ha'.2.2 ht'))
      (h₂.reachIn (fun z hz => Or.inr hz))
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep (l := 0) (m := a) (r := m) (m' := X.j + 1)
    (by omega) ham (by omega) hjn (Or.inr (by omega)) hA (Or.inl h₁.first_mem) hB
    (Or.inl (Or.inr (Or.inl rfl)))
  simp only [Set.mem_setOf_eq] at hzA hzB
  have hzA' : z ∈ L₁ ∨ z ∈ P.comp X.R w ∨ z = X.c m := by
    rcases hzA with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (by rw [h]; exact h₁.last_mem)
    · exact Or.inr (Or.inr h)
  have hzB' : z ∈ P.comp X.R w' ∨ z = X.c a ∨ z ∈ L₂ := by
    rcases hzB with (h | h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [h]; exact h₂.first_mem))
    · exact Or.inr (Or.inr h)
  rcases hzA' with hz | hz | rfl
  · rcases hzB' with hz' | rfl | hz'
    · exact X.T_not_comp (hL₁ z hz) hz'
    · exact X.c_not_T ha'.1 ha'.2.1 (hL₁ _ hz)
    · exact hL z hz hz'
  · rcases hzB' with hz' | rfl | hz'
    · exact Finset.disjoint_left.1 hd hz hz'
    · exact X.comp_ne_c hz ha'.1 ha'.2.1 rfl
    · exact X.T_not_comp (hL₂ z hz') hz
  · rcases hzB' with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hm'.1 hm'.2.1 rfl
    · have := (X.c_eq_iff hm'.2.1 ha'.2.1).1 hz'; omega
    · exact X.c_not_T hm'.1 hm'.2.1 (hL₂ _ hz')

 
lemma TAtt_eq_or_comp_eq {m : ℕ} (hg : (X.grp m).Nonempty)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ X.GComp (X.nxt m) m) (hw₂ : w₂ ∈ X.GComp (X.nxt m) m)
    {t₁ t₂ : V} (ht₁ : t₁ ∈ X.TAtt w₁) (ht₂ : t₂ ∈ X.TAtt w₂) :
    t₁ = t₂ ∨ P.comp X.R w₁ = P.comp X.R w₂ := by
  by_cases h12 : t₁ = t₂
  · exact Or.inl h12
  right
  rcases P.comp_eq_or_disjoint X.R w₁ w₂ with hc | hd
  · exact hc
  exfalso
  obtain ⟨ha₁, hm₁⟩ := X.att_both hg hw₁ ht₁
  obtain ⟨ha₂, hm₂⟩ := X.att_both hg hw₂ ht₂
  have ham : X.nxt m < m := (X.mem_grp.1 (X.nxt_mem_grp hg)).2.1
  rcases geo_path_two_split X.hT (X.TAtt_mem_T ht₁) (X.TAtt_mem_T ht₂) h12 with
    ⟨L₁, L₂, h₁, h₂, hL₁, hL₂, hL⟩ | ⟨L₁, L₂, h₁, h₂, hL₁, hL₂, hL⟩
  · exact X.no_cross_T hd ha₂ hm₁ ham (X.mem_TAtt.1 ht₁).1 (X.mem_TAtt.1 ht₂).1 h₁ h₂
      hL₁ hL₂ hL
  · exact X.no_cross_T hd.symm ha₁ hm₂ ham (X.mem_TAtt.1 ht₂).1 (X.mem_TAtt.1 ht₁).1 h₁ h₂
      hL₁ hL₂ hL

 
theorem U_card {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty) :
    (X.U (X.nxt m) m).card ≤ 2 := by
  rcases (X.U (X.nxt m) m).eq_empty_or_nonempty with h | ⟨t₁, ht₁⟩
  · rw [h]; simp
  obtain ⟨w₁, hw₁, ht₁'⟩ := X.mem_U.1 ht₁
  have hsub : X.U (X.nxt m) m ⊆ X.TAtt w₁ := by
    intro z hz
    obtain ⟨w₂, hw₂, hz'⟩ := X.mem_U.1 hz
    rcases X.TAtt_eq_or_comp_eq hg hw₁ hw₂ ht₁' hz' with h | h
    · rw [← h]; exact ht₁'
    · have : X.TAtt w₂ = X.TAtt w₁ := by
        apply X.TAtt_eq_of_mem_comp; rw [h]; exact P.mem_comp_self (X.mem_GComp.1 hw₂).1
      rw [← this]; exact hz'
  refine (Finset.card_le_card hsub).trans ?_
  obtain ⟨hw₁R, -, ⟨y, hy⟩, -, -⟩ := X.mem_GComp.1 hw₁
  have hy' := X.mem_SAtt.1 hy
  obtain ⟨-, z, hz, hzy⟩ := P.mem_att.1 hy'.2.2
  exact X.hT2 w₁ hw₁R ⟨z, hz, Or.inl ⟨X.c y, X.c_mem_S hy'.1 hy'.2.1, hzy⟩⟩

 
theorem Wg_closed {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {x : V} (hx : x ∈ X.Wg (X.nxt m) m)
    (hxX : x ∉ insert (X.c (X.nxt m)) (insert (X.c m) (X.U (X.nxt m) m))) {y : V}
    (hxy : P.adj x y) : y ∈ X.Wg (X.nxt m) m := by
  have hxa : x ≠ X.c (X.nxt m) := fun h => hxX (by rw [h]; simp)
  have hxm : x ≠ X.c m := fun h => hxX (by rw [h]; simp)
  have hxU : x ∉ X.U (X.nxt m) m := fun h => hxX (by simp [h])
  obtain ⟨hacut, hia⟩ := X.nxt_cut hm him
  have ham : X.nxt m < m := (X.mem_grp.1 (X.nxt_mem_grp hg)).2.1
  have hmj := hm.2.1
  have hjn := X.hjn
  rcases X.mem_Wg.1 hx with hxarc | hxG | hxU'
  · 
    obtain ⟨z, hz1, hz2, rfl⟩ := X.mem_arc.1 hxarc
    have hza : X.nxt m < z := lt_of_le_of_ne hz1 (fun h => hxa (by rw [h]))
    have hzm : z < m := lt_of_le_of_ne hz2 (fun h => hxm (by rw [h]))
    obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
    have ha0' := X.mem_SAtt.1 ha0
    have hm0' := X.mem_SAtt.1 hm0
    have hA := X.geo_reach_att ha0'.2.2 hm0'.2.2
    by_cases hyR : y ∈ X.R
    · rcases X.mem_R.1 hyR with hyS | hyT
      · obtain ⟨q, hq1, hq2, rfl⟩ := X.mem_S.1 hyS
        
        have chord : q < X.nxt m ∨ m < q → False := by
          intro hout
          have hB : P.ReachIn {v | v = X.c z ∨ v = X.c q} (X.c z) (X.c q) :=
            P.reachIn_of_adj hxy (Or.inl rfl) (Or.inr rfl)
          obtain ⟨v, hvA, hvB⟩ := X.geo_sep hza hzm (by omega) (by omega) hout hA
            (Or.inr (Or.inl rfl)) hB (Or.inl rfl)
          simp only [Set.mem_setOf_eq] at hvA hvB
          rcases hvB with rfl | rfl
          · rcases hvA with hv | hv | hv
            · exact X.comp_ne_c hv (by omega) (by omega) rfl
            · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
            · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
          · rcases hvA with hv | hv | hv
            · exact X.comp_ne_c hv hq1 hq2 rfl
            · have := (X.c_eq_iff hq2 (by omega)).1 hv; omega
            · have := (X.c_eq_iff hq2 (by omega)).1 hv; omega
        rcases Nat.lt_or_ge q (X.nxt m) with hqa | hqa
        · exact absurd (Or.inl hqa) chord
        rcases Nat.lt_or_ge m q with hqm | hqm
        · exact absurd (Or.inr hqm) chord
        exact X.mem_Wg.2 (Or.inl (X.c_mem_arc hqa hqm))
      · 
        exfalso
        have hB : P.ReachIn {v | v = X.c z ∨ v ∈ X.T} (X.c z) (X.c (X.j + 1)) :=
          P.reachIn_trans (P.reachIn_of_adj hxy (Or.inl rfl) (Or.inr hyT))
            (P.reachIn_mono (fun v hv => Or.inr hv) (X.geo_reach_T_end hyT))
        obtain ⟨v, hvA, hvB⟩ := X.geo_sep hza hzm (by omega) hjn (Or.inr (by omega)) hA
          (Or.inr (Or.inl rfl)) hB (Or.inl rfl)
        simp only [Set.mem_setOf_eq] at hvA hvB
        rcases hvB with rfl | hvT
        · rcases hvA with hv | hv | hv
          · exact X.comp_ne_c hv (by omega) (by omega) rfl
          · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
          · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
        · rcases hvA with hv | rfl | rfl
          · exact X.T_not_comp hvT hv
          · exact X.c_not_T (by omega) (by omega) hvT
          · exact X.c_not_T (by omega) (by omega) hvT
    · 
      have hyV : y ∈ P.verts \ X.R := Finset.mem_sdiff.2 ⟨P.adj_mem' hxy, hyR⟩
      have hzS : z ∈ X.SAtt y := X.mem_SAtt.2 ⟨by omega, by omega,
        P.mem_att_of_adj (P.mem_comp_self hyV) (P.adj_symm hxy)
          (X.mem_R.2 (Or.inl (X.c_mem_S (by omega) (by omega))))⟩
      have hsub := X.SAtt_sub_of_between hacut hm hyV hzS hza hzm
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨hyV, hsub, ⟨z, hzS⟩, ?_, ?_⟩)))
      · intro h; rw [h] at hzS; have := Finset.mem_singleton.1 hzS; omega
      · intro h; rw [h] at hzS; have := Finset.mem_singleton.1 hzS; omega
  · obtain ⟨hxV, hsub, hne, hna, hnm⟩ := X.mem_GComp.1 hxG
    by_cases hyR : y ∈ X.R
    · rcases X.mem_R.1 hyR with hyS | hyT
      · obtain ⟨q, hq1, hq2, rfl⟩ := X.mem_S.1 hyS
        have hq : q ∈ X.SAtt x :=
          X.mem_SAtt.2 ⟨hq1, hq2, P.mem_att_of_adj (P.mem_comp_self hxV) hxy hyR⟩
        have := Finset.mem_Icc.1 (hsub hq)
        exact X.mem_Wg.2 (Or.inl (X.c_mem_arc this.1 this.2))
      · have hyS : y ∉ X.S := X.T_not_S hyT
        have : y ∈ X.TAtt x :=
          X.mem_TAtt.2 ⟨P.mem_att_of_adj (P.mem_comp_self hxV) hxy hyR, hyS⟩
        exact X.mem_Wg.2 (Or.inr (Or.inr (X.mem_U.2 ⟨x, hxG, this⟩)))
    · have hyc : y ∈ P.comp X.R x := P.mem_comp_of_adj (P.mem_comp_self hxV) hxy hyR
      have hS := X.SAtt_eq_of_mem_comp hyc
      have hyV : y ∈ P.verts \ X.R := P.comp_subset _ _ hyc
      refine X.mem_Wg.2 (Or.inr (Or.inl ?_))
      rw [X.mem_GComp, hS]
      exact ⟨hyV, hsub, hne, hna, hnm⟩
  · exact absurd hxU' hxU

end TYSet

end PGraph

end GNW
end Source_PlanarTYGeom

section Source_PlanarOzekiStep1
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 

 
lemma splice {T M : List V} {a b p q : V} (hT : P.IsPathFT T a b) (hp : p ∈ T) (hq : q ∈ T)
    (hpq : p ≠ q) (hM : P.IsPathFT M p q) (hMT : ∀ v ∈ M, v ∈ T → v = p ∨ v = q) :
    ∃ T', P.IsPathFT T' a b ∧ (∀ v ∈ M, v ∈ T') ∧ ∀ v ∈ T', v ∈ T ∨ v ∈ M := by
  have key : ∀ {T : List V} {a b : V} (A B : List V), P.IsPathFT T a b → T = A ++ p :: B →
      q ∈ B → (∀ v ∈ M, v ∈ T → v = p ∨ v = q) →
      ∃ T', P.IsPathFT T' a b ∧ (∀ v ∈ M, v ∈ T') ∧ ∀ v ∈ T', v ∈ T ∨ v ∈ M := by
    intro T a b A B hT hTe hqB hMT
    obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hqB
    subst hTe
    have h1 : P.IsPathFT (A ++ [p]) a p := hT.split.1
    have hT2 := hT.split.2
    have h3 : P.IsPathFT (q :: B2) q b := by
      have e : p :: (B1 ++ q :: B2) = (p :: B1) ++ q :: B2 := rfl
      rw [e] at hT2; exact hT2.split.2
    have hnd := hT.isPath.nodup
    have hd1 := List.disjoint_of_nodup_append hnd
    have hnd2 := (List.nodup_append.1 hnd).2.1
    have hpB : p ∉ B1 ++ q :: B2 := (List.nodup_cons.1 hnd2).1
    have hqA : q ∉ A := fun h => hd1 h (List.mem_cons_of_mem _ hqB)
    have hAM := P.isPathFT_append h1 hM (by
      intro v hv1 hv2
      rcases hMT v hv2 (by
        rcases List.mem_append.1 hv1 with h | h
        · exact List.mem_append_left _ h
        · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self) with h | h
      · exact h
      · exfalso; subst h
        rcases List.mem_append.1 hv1 with h | h
        · exact hqA h
        · exact hpq (List.mem_singleton.1 h).symm)
    have hfin := P.isPathFT_append hAM h3 (by
      intro v hv1 hv2
      have hvT : v ∈ A ++ p :: (B1 ++ q :: B2) := by
        rcases List.mem_cons.1 hv2 with h | h
        · rw [h]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hqB)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      rcases List.mem_append.1 hv1 with h | h
      · exfalso
        rcases List.mem_append.1 h with h | h
        · exact hd1 h (by
            rcases List.mem_cons.1 hv2 with h' | h'
            · rw [h']; exact List.mem_cons_of_mem _ hqB
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h')))
        · rw [List.mem_singleton.1 h] at hv2
          exact hpB (List.mem_append_right _ hv2)
      · rcases hMT v (List.mem_of_mem_tail h) hvT with h' | h'
        · exfalso; rw [h'] at hv2; exact hpB (List.mem_append_right _ hv2)
        · exact h')
    refine ⟨_, hfin, ?_, ?_⟩
    · intro v hv
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hM.2.1
      rw [ht] at hv
      rcases List.mem_cons.1 hv with h | h
      · rw [h]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_singleton_self _)))
      · rw [ht]; exact List.mem_append_left _ (List.mem_append_right _ h)
    · intro v hv
      rcases List.mem_append.1 hv with h | h
      · rcases List.mem_append.1 h with h | h
        · left
          rcases List.mem_append.1 h with h | h
          · exact List.mem_append_left _ h
          · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
        · right; exact List.mem_of_mem_tail h
      · left
        exact List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  obtain ⟨A, B, hTe⟩ := List.append_of_mem hp
  have hqAB : q ∈ A ∨ q ∈ B := by
    rw [hTe] at hq
    rcases List.mem_append.1 hq with h | h
    · exact Or.inl h
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hpq
      · exact Or.inr h
  rcases hqAB with hqA | hqB
  · have hTr : T.reverse = B.reverse ++ p :: A.reverse := by rw [hTe]; simp
    obtain ⟨T', hT', hM', hT'T⟩ := key B.reverse A.reverse hT.reverse hTr
      (List.mem_reverse.2 hqA) (fun v hv hvT => hMT v hv (List.mem_reverse.1 hvT))
    refine ⟨T'.reverse, hT'.reverse, fun v hv => List.mem_reverse.2 (hM' v hv), ?_⟩
    intro v hv
    rcases hT'T v (List.mem_reverse.1 hv) with h | h
    · exact Or.inl (List.mem_reverse.1 h)
    · exact Or.inr h
  · exact key A B hT hTe hqB hMT

 

section Arc

variable {P} {u0 v0 : V} {n : ℕ}

lemma faceSeq_not_mem_outerSeg (hC : P.IsFaceCycle u0 v0 n) {j t : ℕ} (hjt : j < t)
    (htn : t < n) : P.faceSeq u0 v0 t ∉ P.outerSeg u0 v0 j := by
  intro h
  obtain ⟨i, hi, he⟩ := P.mem_outerSeg.1 h
  have := faceCycle_win hC (s := i) (t := t) (by omega) (by omega) he
  omega

lemma faceSeq_mem_verts (hC : P.IsFaceCycle u0 v0 n) (t : ℕ) : P.faceSeq u0 v0 t ∈ P.verts :=
  P.adj_mem (P.adj_faceSeq hC.1 t)

lemma faceSeq_mem_compSeg (hC : P.IsFaceCycle u0 v0 n) {j t : ℕ} (hjt : j < t) (htn : t < n) :
    P.faceSeq u0 v0 t ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : t = j
    · subst ht
      exact P.mem_comp_self (Finset.mem_sdiff.2 ⟨faceSeq_mem_verts hC _,
        faceSeq_not_mem_outerSeg hC (by omega) htn⟩)
    · exact P.mem_comp_of_adj (ih (by omega) (by omega)) (P.adj_faceSeq hC.1 t)
        (faceSeq_not_mem_outerSeg hC (by omega) htn)

end Arc

 

 
structure OzStep1 where
  u0 : V
  v0 : V
  n : ℕ
  j : ℕ
  tw : ℕ
  y : V
  T : List V
  hC : P.IsFaceCycle u0 v0 n
  hjn : j + 1 < n
  hT : P.IsPathFT T (P.faceSeq u0 v0 (j + 1)) y
  hTK : ∀ z ∈ T, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))
  hw : P.faceSeq u0 v0 tw ∈ T
  htw1 : j + 1 ≤ tw
  htwn : tw < n
   
  hmax : ∀ t', tw < t' → t' < n → ¬ ∃ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y ∧
    (∀ z ∈ l, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))) ∧ P.faceSeq u0 v0 t' ∈ l
   
  hT1 : ∀ w ∈ P.verts \ (P.outerSeg u0 v0 j ∪ T.toFinset),
    (P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w \ P.outerSeg u0 v0 j).card ≤ 3
   
  hT2 : ∀ w ∈ P.verts \ (P.outerSeg u0 v0 j ∪ T.toFinset),
    ((∃ p ∈ P.outerSeg u0 v0 j, p ∈ P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w) ∨
      ∃ z ∈ P.comp (P.outerSeg u0 v0 j ∪ T.toFinset) w, P.OnFace u0 v0 z) →
    (P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w \ P.outerSeg u0 v0 j).card ≤ 2
   
  hlen : 3 ≤ T.length ∨ (T = [P.faceSeq u0 v0 (j + 1), y] ∧
    ∀ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y →
      (∀ z ∈ l, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))) →
      UsesEdge l (P.faceSeq u0 v0 (j + 1)) y)
  hyu : y ≠ P.faceSeq u0 v0 (j + 1)
   
  ty : ℕ
  hty : j + 1 < ty ∧ ty < n
  hyc : P.faceSeq u0 v0 ty = y

 

 
noncomputable def delEdgeData (a b : V) : P.SubData where
  W := P.verts
  K := fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  K_symm := fun ⟨h, hn⟩ => ⟨P.adj_symm h, fun h' => hn (by tauto)⟩
  K_adj := fun h => h.1
  K_mem := fun h => P.adj_mem h.1
  W_sub := subset_rfl

lemma delEdgeData_eq (a b : V) : P.restrict (P.delEdgeData a b) = P.deleteEdge a b := rfl

 
lemma delEdge_comp_att {a b : V} (hab : P.adj a b) {S : Finset V} (ha : a ∈ S) (hb : b ∈ S)
    {u : V} (hu : u ∈ P.verts \ S) :
    P.comp S u = (P.restrict (P.delEdgeData a b)).comp S u ∧
      P.att S u = (P.restrict (P.delEdgeData a b)).att S u := by
  have hX : ({a, b} : Finset V) ⊆ (P.delEdgeData a b).W := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact P.adj_mem hab
    · rw [Finset.mem_singleton.1 hz]; exact P.adj_mem' hab
  have hbd : ∀ {a' b'}, P.adj a' b' → a' ∈ (P.delEdgeData a b).W → a' ∉ ({a, b} : Finset V) →
      (P.delEdgeData a b).K a' b' := by
    intro a' b' h _ ha'
    refine ⟨h, ?_⟩
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact ha' (Finset.mem_insert_self _ _)
    · exact ha' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hXS : ({a, b} : Finset V) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton.1 hz]; exact hb
  obtain ⟨h1, h2⟩ := P.comp_att_restrict (P.delEdgeData a b) {a, b} hX hbd hXS hu
  have hc : ∀ z ∈ (P.restrict (P.delEdgeData a b)).verts, z ∈ S ∩ (P.delEdgeData a b).W ↔ z ∈ S := by
    intro z hz; rw [Finset.mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  rw [(P.restrict _).comp_congr hc] at h1
  rw [(P.restrict _).att_congr hc] at h2
  exact ⟨h1, h2⟩

 

theorem tutte_avoid_edge {a0 b0 p q : V} (hab0 : P.adj a0 b0)
    (hconn : ∀ z ∈ P.verts, P.ReachIn ↑P.verts p z) (hp : P.OnFace a0 b0 p) (hq : q ∈ P.verts)
    (hqf : P.OnFace a0 b0 q)
    (hpq : P.adj p q) {l : List V} (hl : P.IsPathFT l p q) (hlu : ¬ UsesEdge l p q)
    (hG : OzekiGProp (P.restrict (P.delEdgeData p q))) :
    ∃ T, P.IsPathFT T p q ∧ 3 ≤ T.length ∧ P.IsTutte T.toFinset ∧
      P.Controls T.toFinset {z | P.OnFace a0 b0 z} := by
  have hl' : (P.restrict (P.delEdgeData p q)).IsPathFT l p q := by
    rw [delEdgeData_eq, deleteEdge_isPathFT_iff]; exact ⟨hl, hlu⟩
  have hrpq : (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts p q :=
    hl'.reachIn (fun z hz => hl.mem_verts hz)
  
  have hconn' : ∀ z ∈ P.verts, (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts p z := by
    intro z hz
    have h := hconn z hz
    unfold ReachIn at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hpb hbc ih =>
      have ih' := ih (P.reachIn_mem_of_mem hpb (hl.first_mem_verts))
      by_cases hK : (P.delEdgeData p q).K b c
      · exact Relation.ReflTransGen.tail ih' ⟨hK, hbc.2.1, hbc.2.2⟩
      · have hbc' : (b = p ∧ c = q) ∨ (b = q ∧ c = p) := by
          by_contra hn; exact hK ⟨hbc.1, hn⟩
        rcases hbc' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hrpq
        · exact Relation.ReflTransGen.refl
  have hpv : p ∈ P.verts := P.adj_mem hpq
  have hnbr : ∀ z ∈ P.verts, ∃ w, (P.delEdgeData p q).K z w := by
    intro z hz
    have : ∃ t, z ≠ t ∧ (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts z t := by
      by_cases hzp : z = p
      · subst hzp; exact ⟨q, P.adj_ne hpq, hrpq⟩
      · exact ⟨p, hzp, (P.restrict _).reachIn_symm (hconn' z hz)⟩
    obtain ⟨t, hne, hr⟩ := this
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc.1⟩
  obtain ⟨u, hu⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hp
  obtain ⟨p1, hK, hM⟩ := P.exists_kept_merged _ hab0 hu (hnbr p hpv)
  obtain ⟨T, hT, -, hTt, hTc⟩ := hG.apply OzReq.none (u0 := p) (v0 := p1) (x := p) (y := q) hK
    ⟨0, rfl⟩ hq (by
      obtain ⟨u', hu'⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hqf
      exact P.merged_onFace _ hab0 hK hM hu' hq (hnbr q hq) (hconn' q hq))
    (P.adj_ne hpq) trivial ⟨l, hl', trivial⟩
  have hT' : P.IsPathFT T p q ∧ ¬ UsesEdge T p q := by
    rw [delEdgeData_eq, deleteEdge_isPathFT_iff] at hT; exact hT
  have hpT : p ∈ T.toFinset := List.mem_toFinset.2 hT'.1.first_mem
  have hqT : q ∈ T.toFinset := List.mem_toFinset.2 hT'.1.last_mem
  refine ⟨T, hT'.1, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hT'.1.2.1
    rcases t with _ | ⟨b, t⟩
    · exfalso; have := hT'.1.2.2; rw [ht] at this; simp at this; exact P.adj_ne hpq this
    · rcases t with _ | ⟨c, t⟩
      · exfalso
        have hb := hT'.1.2.2; rw [ht] at hb; simp at hb
        apply hT'.2; rw [ht, hb]; exact Or.inl (List.subsegment_refl _)
      · rw [ht]; simp
  · intro u hu
    rw [(P.delEdge_comp_att hpq hpT hqT hu).2]
    exact hTt u hu
  · intro u hu ⟨w, hw, hwC⟩
    obtain ⟨hc, ha⟩ := P.delEdge_comp_att hpq hpT hqT hu
    rw [ha]
    rw [hc] at hw
    have hwv : w ∈ P.verts := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset _ u hw)).1
    obtain ⟨u', hu'⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hwC
    exact hTc u hu ⟨w, hw, P.merged_onFace _ hab0 hK hM hu' hwv (hnbr w hwv) (hconn' w hwv)⟩

 

theorem tutte_three_or_cut {a0 b0 p q w : V} (hab0 : P.adj a0 b0)
    (hconn : ∀ z ∈ P.verts, P.ReachIn ↑P.verts p z) (hp : P.OnFace a0 b0 p)
    (hqf : P.OnFace a0 b0 q)
    (hG : OzekiGProp (P.restrict (P.delEdgeData p q))) {T0 : List V}
    (hT0 : P.IsPathFT T0 p q) (hpq : p ≠ q) (hw : w ∈ T0) (hT0t : P.IsTutte T0.toFinset)
    (hT0c : P.Controls T0.toFinset {z | P.OnFace a0 b0 z}) :
    ∃ T, P.IsPathFT T p q ∧ w ∈ T ∧ P.IsTutte T.toFinset ∧
      P.Controls T.toFinset {z | P.OnFace a0 b0 z} ∧
      (3 ≤ T.length ∨ (T = [p, q] ∧ ∀ l, P.IsPathFT l p q → UsesEdge l p q)) := by
  by_cases h3 : 3 ≤ T0.length
  · exact ⟨T0, hT0, hw, hT0t, hT0c, Or.inl h3⟩
  have hT0e : T0 = [p, q] := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hT0.2.1
    rcases t with _ | ⟨b, t⟩
    · exfalso; have := hT0.2.2; rw [ht] at this; simp at this; exact hpq this
    · rcases t with _ | ⟨c, t⟩
      · have hb := hT0.2.2; rw [ht] at hb; simp at hb; rw [ht, hb]
      · exfalso; rw [ht] at h3; simp at h3
  by_cases hcut : ∀ l, P.IsPathFT l p q → UsesEdge l p q
  · exact ⟨T0, hT0, hw, hT0t, hT0c, Or.inr ⟨hT0e, hcut⟩⟩
  push_neg at hcut
  obtain ⟨l, hl, hlu⟩ := hcut
  have hpq' : P.adj p q := by
    have := hT0.1.isChain; rw [hT0e] at this; exact List.isChain_pair.1 this
  obtain ⟨T, hT, hT3, hTt, hTc⟩ := P.tutte_avoid_edge hab0 hconn hp (P.adj_mem' hpq') hqf hpq' hl hlu hG
  refine ⟨T, hT, ?_, hTt, hTc, Or.inl hT3⟩
  rw [hT0e] at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact hT.first_mem
  · rw [List.mem_singleton.1 hw]; exact hT.last_mem

 

section Sdiff

variable {P} {Z : Finset V} {u : V}

 
lemma att_union_sdiff {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V} (hw : w ∈ P.comp Z u)
    (hwT : w ∉ T) :
    P.att (Z ∪ T) w \ Z =
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w := by
  ext p
  rw [Finset.mem_sdiff, att_union_iff hT hw hwT]
  constructor
  · rintro ⟨h | h, hpZ⟩
    · exact absurd h.1 hpZ
    · exact h
  · intro h
    refine ⟨Or.inr h, fun hpZ => ?_⟩
    exact P.not_mem_comp_of_mem hpZ (hT ((P.restrict _).att_subset T w h))

end Sdiff

 
theorem ozeki_step1 (hG : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q)
    {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {j : ℕ} (hjn : j + 1 < n) {y : V}
    (hy : y ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
    (hyu : y ≠ P.faceSeq u0 v0 (j + 1)) (hyf : P.OnFace u0 v0 y) :
    ∃ X : P.OzStep1, X.u0 = u0 ∧ X.v0 = v0 ∧ X.n = n ∧ X.j = j ∧ X.y = y := by
  have h0 : P.adj u0 v0 := hC.1
  have hu2K : P.faceSeq u0 v0 (j + 1) ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) :=
    faceSeq_mem_compSeg hC (by omega) hjn
  have hZ : ∀ p ∈ P.outerSeg u0 v0 j, P.OnFace u0 v0 p := P.outerSeg_onFace
  have hcard : 2 ≤ (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))).card := by
    have hsub : ({P.faceSeq u0 v0 (j + 1), y} : Finset V) ⊆
        P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hu2K
      · rw [Finset.mem_singleton.1 hz]; exact hy
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hyu)] at this
    exact this
  have hcardH : (P.restrict (P.indData (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
      (P.comp_subset_verts _ _))).verts.card < P.verts.card := by
    show (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))).card < P.verts.card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (P.comp_subset_verts _ _)]
    refine ⟨P.faceSeq u0 v0 0, faceSeq_mem_verts hC 0, ?_⟩
    exact P.not_mem_comp_of_mem (P.mem_outerSeg.2 ⟨0, Nat.zero_le _, rfl⟩)
  
  obtain ⟨a, b, hab, hM⟩ := compGraph_base h0 hZ hcard
    ⟨_, hu2K, Or.inl ⟨j + 1, rfl⟩⟩
  have hface := compGraph_face h0 hZ hcard hab hM
  
  set K := P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) with hKdef
  let Good : ℕ → Prop := fun t => ∃ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y ∧
    (∀ z ∈ l, z ∈ K) ∧ P.faceSeq u0 v0 t ∈ l
  have hgood0 : Good (j + 1) := by
    obtain ⟨l, hl, hlK⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hu2K hy)
      (P.mem_verts_of_mem_comp hu2K) hu2K
    exact ⟨l, hl, hlK, hl.first_mem⟩
  have hFne : ((Finset.Ico (j + 1) n).filter Good).Nonempty :=
    ⟨j + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hjn⟩, hgood0⟩⟩
  set tw := ((Finset.Ico (j + 1) n).filter Good).max' hFne with htwdef
  have htwF := Finset.max'_mem _ hFne
  rw [← htwdef, Finset.mem_filter, Finset.mem_Ico] at htwF
  obtain ⟨⟨htw1, htwn⟩, l0, hl0, hl0K, hwl0⟩ := htwF
  have hmax : ∀ t', tw < t' → t' < n → ¬ Good t' := by
    intro t' h1 h2 hg
    have : t' ≤ tw := Finset.le_max' _ t' (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h2⟩, hg⟩)
    omega
  have hwK : P.faceSeq u0 v0 tw ∈ K := hl0K _ hwl0
  
  obtain ⟨T0, hT0H, hT0w, hT0t, hT0c⟩ := (hG _ hcardH).apply (OzReq.vert (P.faceSeq u0 v0 tw))
    (u0 := a) (v0 := b) (x := P.faceSeq u0 v0 (j + 1)) (y := y) hab
    (hface.1 _ hu2K (Or.inl ⟨j + 1, rfl⟩)) hy (hface.1 _ hy (Or.inl hyf)) (Ne.symm hyu)
    (hface.1 _ hwK (Or.inl ⟨tw, rfl⟩))
    ⟨l0, (P.ind_isPathFT_iff _ _).2 ⟨hl0, hl0K⟩, hwl0⟩
  
  obtain ⟨T, hTH, hTw, hTt, hTc, hlenH⟩ :=
    (P.restrict (P.indData (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
      (P.comp_subset_verts _ _))).tutte_three_or_cut hab
      (fun z hz => compGraph_reachIn hu2K hz) (hface.1 _ hu2K (Or.inl ⟨j + 1, rfl⟩))
      (hface.1 _ hy (Or.inl hyf)) (hG _ hcardH) hT0H (Ne.symm hyu) hT0w hT0t hT0c
  obtain ⟨hT, hTK⟩ := (P.ind_isPathFT_iff _ _).1 hTH
  have hTK' : T.toFinset ⊆ K := fun z hz => hTK z (List.mem_toFinset.1 hz)
  
  obtain ⟨ty, hty, hyc⟩ := faceCycle_idx hC hyf
  refine ⟨⟨u0, v0, n, j, tw, y, T, hC, hjn, hT, hTK, hTw, htw1, htwn, hmax, ?_, ?_, ?_, hyu,
    ty, ⟨?_, hty⟩, hyc⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro w hw
    have hwS := (Finset.mem_sdiff.1 hw).2
    rw [Finset.mem_union, not_or] at hwS
    by_cases hwK' : w ∈ K
    · rw [att_union_sdiff hTK' hwK' hwS.2]
      exact hTt w (Finset.mem_sdiff.2 ⟨hwK', hwS.2⟩)
    · have := att_union_subset_of_not_mem hTK' hwK'
      rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp
  · intro w hw hB
    have hwS := (Finset.mem_sdiff.1 hw).2
    rw [Finset.mem_union, not_or] at hwS
    by_cases hwK' : w ∈ K
    · rw [att_union_sdiff hTK' hwK' hwS.2]
      exact claim3_first h0 hZ hcard hab hM hTK' hTc hwK' hwS.2 hB
    · have := att_union_subset_of_not_mem hTK' hwK'
      rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp
  · rcases hlenH with h | ⟨he, hcut⟩
    · exact Or.inl h
    · exact Or.inr ⟨he, fun l hl hlK => hcut l ((P.ind_isPathFT_iff _ _).2 ⟨hl, hlK⟩)⟩
  · rcases Nat.lt_or_ge (j + 1) ty with h | h
    · exact h
    · exfalso
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact P.not_mem_of_mem_comp hy (P.mem_outerSeg.2 ⟨ty, by omega, hyc⟩)
      · exact hyu (by rw [← hyc, h])

 
lemma path_mem_comp {l : List V} {a b : V} {Z : Finset V} (hl : P.IsPathFT l a b)
    (hZ : ∀ z ∈ l, z ∉ Z) : ∀ z ∈ l, z ∈ P.comp Z a := by
  intro z hz
  obtain ⟨l₁, l₂, rfl, h1, -⟩ := hl.exists_split hz
  refine P.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨hl.mem_verts hz, hZ z hz⟩, h1.reachIn ?_⟩
  intro v hv
  have hv' : v ∈ l₁ ++ z :: l₂ := by
    rcases List.mem_append.1 hv with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hl.mem_verts hv', hZ v hv'⟩)

 
lemma eq_pair_of_usesEdge {l : List V} {a b : V} (hl : P.IsPathFT l a b) (hab : a ≠ b)
    (hu : UsesEdge l a b) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  have hnd := List.nodup_cons.1 hl.isPath.nodup
  rcases hu with ⟨s, r, h⟩ | ⟨s, r, h⟩
  · rcases s with _ | ⟨c, s⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rcases r with _ | ⟨d, r⟩
      · rfl
      · exfalso
        have hl2 := hl.2.2
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl2
        have hb : b ∈ d :: r := List.mem_of_getLast? hl2
        exact (List.nodup_cons.1 hnd.2).1 hb
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hnd.1 (by simp)
  · rcases s with _ | ⟨c, s⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm hab
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hnd.1 (by simp)

namespace OzStep1

variable {P} (X : P.OzStep1)

 
def c (t : ℕ) : V := P.faceSeq X.u0 X.v0 t

 
noncomputable def S : Finset V := P.outerSeg X.u0 X.v0 X.j

 
noncomputable def K : Finset V := P.comp X.S (X.c (X.j + 1))

 
noncomputable def R : Finset V := X.S ∪ X.T.toFinset

lemma T_sub_K : X.T.toFinset ⊆ X.K := fun z hz => X.hTK z (List.mem_toFinset.1 hz)

lemma c_mem_K {t : ℕ} (h1 : X.j < t) (h2 : t < X.n) : X.c t ∈ X.K :=
  faceSeq_mem_compSeg X.hC h1 h2

lemma not_mem_S_of_mem_K {z : V} (hz : z ∈ X.K) : z ∉ X.S := P.not_mem_of_mem_comp hz

 
lemma comp_sub_K {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T) {z : V} (hz : z ∈ P.comp X.R w) :
    z ∈ X.K ∧ z ∉ X.T := by
  have hwT' : w ∉ X.T.toFinset := by rwa [List.mem_toFinset]
  unfold R at hz
  rw [comp_union_eq (u := X.c (X.j + 1)) (Z := X.S) hwK hwT'] at hz
  have := (P.restrict _).comp_subset _ w hz
  rw [restrict_verts, indData_W, Finset.mem_sdiff, List.mem_toFinset] at this
  exact this

 

lemma hTS : ∀ z ∈ X.T, z ∉ P.outerSeg X.u0 X.v0 X.j :=
  fun z hz => P.not_mem_of_mem_comp (X.hTK z hz)

lemma htw : X.j + 1 ≤ X.tw ∧ X.tw < X.n := ⟨X.htw1, X.htwn⟩

lemma hwT : P.faceSeq X.u0 X.v0 X.tw ∈ X.T := X.hw

lemma hyf : P.OnFace X.u0 X.v0 X.y := ⟨X.ty, X.hyc⟩

 
lemma hT2G : ∀ w ∈ P.verts \ (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset),
    (∃ z ∈ P.comp (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset) w,
      (∃ s ∈ P.outerSeg X.u0 X.v0 X.j, P.adj z s) ∨
      (∃ t, X.j + 1 < t ∧ t < X.n ∧ z = P.faceSeq X.u0 X.v0 t)) →
    (P.att (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset) w \ P.outerSeg X.u0 X.v0 X.j).card ≤ 2 := by
  rintro w hw ⟨z, hz, h⟩
  apply X.hT2 w hw
  rcases h with ⟨s, hs, hzs⟩ | ⟨t, -, -, rfl⟩
  · exact Or.inl ⟨s, hs, P.mem_att.2 ⟨Finset.mem_union_left _ hs, z, hz, hzs⟩⟩
  · exact Or.inr ⟨_, hz, ⟨t, rfl⟩⟩

 
lemma hT3 : ∀ t, X.tw < t → t < X.n → ∀ l, P.IsPathFT l (P.faceSeq X.u0 X.v0 (X.j + 1)) X.y →
    (∀ z ∈ l, z ∉ P.outerSeg X.u0 X.v0 X.j) → P.faceSeq X.u0 X.v0 t ∉ l := by
  intro t h1 h2 l hl hlS hct
  exact X.hmax t h1 h2 ⟨l, hl, P.path_mem_comp hl hlS, hct⟩

 
lemma hlenG : 3 ≤ X.T.length ∨ ∀ l, P.IsPathFT l (P.faceSeq X.u0 X.v0 (X.j + 1)) X.y →
    (∀ z ∈ l, z ∉ P.outerSeg X.u0 X.v0 X.j) → l = [P.faceSeq X.u0 X.v0 (X.j + 1), X.y] := by
  rcases X.hlen with h | ⟨-, hcut⟩
  · exact Or.inl h
  · right
    intro l hl hlS
    exact P.eq_pair_of_usesEdge hl (Ne.symm X.hyu) (hcut l hl (P.path_mem_comp hl hlS))

 

theorem claim3_far {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T) {t' : ℕ} (ht1 : X.tw < t')
    (ht2 : t' < X.n) (hct : X.c t' ∈ P.comp X.R w) : (P.att X.R w \ X.S).card ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.1 hlt
  
  have hattT : ∀ z ∈ P.att X.R w \ X.S, z ∈ X.T ∧ ∃ d ∈ P.comp X.R w, P.adj d z := by
    intro z hz
    obtain ⟨hzR, hzS⟩ := Finset.mem_sdiff.1 hz
    obtain ⟨hzR', d, hd, hdz⟩ := P.mem_att.1 hzR
    unfold R at hzR'
    rcases Finset.mem_union.1 hzR' with h | h
    · exact absurd h hzS
    · exact ⟨List.mem_toFinset.1 h, d, hd, hdz⟩
  
  have hFne : ((Finset.Icc X.tw t').filter (fun s => X.c s ∈ X.T)).Nonempty :=
    ⟨X.tw, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, ht1.le⟩, X.hw⟩⟩
  set s1 := ((Finset.Icc X.tw t').filter (fun s => X.c s ∈ X.T)).max' hFne with hs1def
  have hs1F := Finset.max'_mem _ hFne
  rw [← hs1def, Finset.mem_filter, Finset.mem_Icc] at hs1F
  obtain ⟨⟨hs1a, hs1b⟩, hs1T⟩ := hs1F
  have hs1max : ∀ s, s1 < s → s ≤ t' → X.c s ∉ X.T := by
    intro s h1 h2 hs
    have : s ≤ s1 := Finset.le_max' _ s (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, hs⟩)
    omega
  have hctT : X.c t' ∉ X.T := (X.comp_sub_K hwK hwT hct).2
  have hs1t : s1 < t' := by
    rcases Nat.lt_or_eq_of_le hs1b with h | h
    · exact h
    · exfalso; rw [h] at hs1T; exact hctT hs1T
  
  have hE : ∀ r, s1 < r → r ≤ t' → X.c r ∈ P.comp X.R w := by
    intro r h1 h2
    obtain ⟨d, rfl⟩ : ∃ d, r = t' - d := ⟨t' - r, by omega⟩
    induction d with
    | zero => simpa using hct
    | succ d ih =>
      have hd' : X.c (t' - d) ∈ P.comp X.R w := ih (by omega) (by omega)
      have hrS : X.c (t' - (d + 1)) ∉ X.S :=
        faceSeq_not_mem_outerSeg X.hC (by have := X.htw1; omega) (by omega)
      have hrT : X.c (t' - (d + 1)) ∉ X.T := hs1max _ h1 h2
      have hadj : P.adj (X.c (t' - d)) (X.c (t' - (d + 1))) := by
        have := P.adj_faceSeq X.hC.1 (t' - (d + 1))
        rw [show t' - (d + 1) + 1 = t' - d by omega] at this
        exact P.adj_symm this
      refine P.mem_comp_of_adj hd' hadj ?_
      unfold R; rw [Finset.mem_union, not_or, List.mem_toFinset]; exact ⟨hrS, hrT⟩
  
  obtain ⟨z, hz, hzs⟩ : ∃ z ∈ P.att X.R w \ X.S, z ≠ X.c s1 := by
    by_cases h : z1 = X.c s1
    · exact ⟨z2, hz2, fun h' => hz12 (h.trans h'.symm)⟩
    · exact ⟨z1, hz1, h⟩
  obtain ⟨hzT, d, hd, hdz⟩ := hattT z hz
  
  obtain ⟨L, hL, hLD⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hd hct)
    (P.mem_verts_of_mem_comp hd) hd
  obtain ⟨L₁, v, L₂, hLe, ⟨r, hr1, hr2, hrv⟩, hL₁⟩ := list_exists_first
    (fun v => ∃ r, s1 < r ∧ r ≤ t' ∧ X.c r = v) L ⟨_, hL.last_mem, t', hs1t, le_rfl, rfl⟩
  rw [hLe] at hL
  have hQ := hL.split.1.reverse
  rw [← hrv] at hQ
  
  have hA := faceCycle_arc_path X.hC (p := s1) (k := r - s1) (by have := X.htwn; omega)
  rw [show s1 + (r - s1) = r by omega] at hA
  have hAQ := P.isPathFT_append hA hQ (by
    intro v hv1 hv2
    obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 hv1
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hv2
    rcases hv2 with hv2 | hv2
    · exfalso
      by_cases hq : q = s1
      · subst hq
        have := (X.comp_sub_K hwK hwT (hLD _ (by rw [hLe]; exact List.mem_append_left _ hv2))).2
        exact this hs1T
      · exact hL₁ _ hv2 ⟨q, by omega, by omega, rfl⟩
    · exact hv2)
  have hzM : z ∉ seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail := by
    intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 h
      by_cases hq : q = s1
      · subst hq; exact hzs rfl
      · exact hs1max q (by omega) (by omega) hzT
    · have h' := List.mem_reverse.1 (List.mem_of_mem_tail h)
      have hzD : z ∈ P.comp X.R w := by
        rcases List.mem_append.1 h' with h' | h'
        · exact hLD _ (by rw [hLe]; exact List.mem_append_left _ h')
        · rw [List.mem_singleton.1 h']; exact hE r hr1 hr2
      exact (X.comp_sub_K hwK hwT hzD).2 hzT
  have hdl : (seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail).getLast? = some d := hAQ.2.2
  have hM := hAQ.concat hdz hzM
  
  have hMT : ∀ v ∈ seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail ++ [z],
      (v ∈ X.T → v = X.c s1 ∨ v = z) ∧ v ∈ X.K := by
    intro v hv
    rcases List.mem_append.1 hv with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 h
        by_cases hq : q = s1
        · subst hq; exact ⟨fun _ => Or.inl rfl, X.hTK _ hs1T⟩
        · have hqD := hE q (by omega) (by omega)
          exact ⟨fun hT => absurd hT (X.comp_sub_K hwK hwT hqD).2, (X.comp_sub_K hwK hwT hqD).1⟩
      · have h' := List.mem_reverse.1 (List.mem_of_mem_tail h)
        have hvD : v ∈ P.comp X.R w := by
          rcases List.mem_append.1 h' with h' | h'
          · exact hLD _ (by rw [hLe]; exact List.mem_append_left _ h')
          · rw [List.mem_singleton.1 h']; exact hE r hr1 hr2
        exact ⟨fun hT => absurd hT (X.comp_sub_K hwK hwT hvD).2, (X.comp_sub_K hwK hwT hvD).1⟩
    · rw [List.mem_singleton.1 h]; exact ⟨fun _ => Or.inr rfl, X.hTK _ hzT⟩
  obtain ⟨T', hT', hMT', hT'T⟩ := P.splice X.hT hs1T hzT (Ne.symm hzs) hM
    (fun v hv _ => (hMT v hv).1 ‹_›)
  apply X.hmax r (by omega) (by have := X.htwn; omega)
  refine ⟨T', hT', ?_, hMT' _ ?_⟩
  · intro v hv
    rcases hT'T v hv with h | h
    · exact X.hTK v h
    · exact (hMT v h).2
  · apply List.mem_append_left
    apply List.mem_append_left
    exact (mem_seqArc _).2 ⟨r, by omega, by omega, rfl⟩

 
theorem claim3_near {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T)
    (hS : ∃ p ∈ X.S, p ∈ P.att X.R w) {t' : ℕ} (ht1 : X.j + 1 < t') (ht2 : t' < X.tw) :
    X.c t' ∉ P.comp X.R w := by
  intro hct
  obtain ⟨p, hpS, hp⟩ := hS
  obtain ⟨-, d, hd, hdp⟩ := P.mem_att.1 hp
  obtain ⟨s, hs, rfl⟩ := P.mem_outerSeg.1 hpS
  obtain ⟨L, hL, hLD⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hd hct)
    (P.mem_verts_of_mem_comp hd) hd
  have hpL : P.faceSeq X.u0 X.v0 s ∉ L := fun h =>
    X.not_mem_S_of_mem_K (X.comp_sub_K hwK hwT (hLD _ h)).1 hpS
  have hq := hL.cons (P.adj_symm hdp) hpL
  obtain ⟨A, B, hTe, hpre, -⟩ := X.hT.exists_split X.hw
  obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross X.hC (i := s) (j := X.j + 1) (k := t') (l := X.tw)
    (by omega) ht1 ht2 X.htwn hq hpre
  have hzT : z ∈ X.T := by
    rw [hTe]
    rcases List.mem_append.1 hz2 with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  rcases List.mem_cons.1 hz1 with h | h
  · rw [h] at hzT
    exact X.not_mem_S_of_mem_K (X.hTK _ hzT) hpS
  · exact (X.comp_sub_K hwK hwT (hLD _ h)).2 hzT

 

theorem claim3 {w : V} (hw : w ∈ P.verts \ X.R)
    (hS : ∃ p ∈ X.S, p ∈ P.att X.R w) {t' : ℕ} (ht1 : X.j + 1 ≤ t') (ht2 : t' < X.n)
    (hct : X.c t' ∈ P.comp X.R w) : (P.att X.R w \ X.S).card ≤ 1 := by
  have hwR := (Finset.mem_sdiff.1 hw).2
  unfold R at hwR
  rw [Finset.mem_union, not_or, List.mem_toFinset] at hwR
  by_cases hwK : w ∈ X.K
  · by_cases h : X.tw < t'
    · exact X.claim3_far hwK hwR.2 h ht2 hct
    · exfalso
      have hctT := (X.comp_sub_K hwK hwR.2 hct).2
      rcases Nat.lt_or_eq_of_le ht1 with h1 | h1
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h2 | h2
        · exact X.claim3_near hwK hwR.2 hS h1 h2 hct
        · rw [h2] at hctT; exact hctT X.hw
      · rw [← h1] at hctT
        exact hctT X.hT.first_mem
  · have := att_union_subset_of_not_mem (Z := X.S) (u := X.c (X.j + 1)) X.T_sub_K hwK
    unfold R
    rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp

end OzStep1

end PGraph

end GNW
end Source_PlanarOzekiStep1
