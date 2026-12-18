import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part019
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part027
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part044
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part045
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part056
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part057
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part058
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusTight
open Equiv Function

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 
private lemma tight_cover_face_eq (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {e e' : D} {w w' : ℤ × ℤ} (hf : M.face e = M.face e')
    (hw : w - G e = w' - G e') : τ.cover.face (e, w) = τ.cover.face (e', w') := by
  rw [M.face_eq_iff] at hf
  obtain ⟨k, hk⟩ := hf.exists_nat_pow_eq
  have key : ∀ j : ℕ, (τ.cover.φ ^ j) (e, w) = ((M.φ ^ j) e, w + (G ((M.φ ^ j) e) - G e)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply, pow_succ', Perm.mul_apply, hG]
      refine Prod.ext rfl ?_
      simp only
      abel
  apply (τ.cover.face_eq_iff _ _).2
  refine ⟨k, ?_⟩
  rw [zpow_natCast, key, hk]
  refine Prod.ext rfl ?_
  have : w' = w - G e + G e' := by rw [← sub_add_cancel w' (G e'), ← hw]
  simp only [this]
  abel

private lemma tight_det_list_sum (l : List (ℤ × ℤ)) (Y : ℤ × ℤ) :
    det l.sum Y = (l.map fun x => det x Y).sum := by
  induction l with
  | nil => simp [det_zero_left]
  | cons x l ih => simp [det_add_left, ih]

 
private lemma tight_cls_sup {A : Finset D} (hA : M.IsFamily A) {s : Finset (Finset D)}
    (hs : s ⊆ M.famCycles A) : τ.cls (s.sup id) = ∑ C ∈ s, τ.cls C := by
  classical
  have hdisj : (s : Set (Finset D)).PairwiseDisjoint id := by
    intro C hC C' hC' hne
    exact hA.famCycles_disjoint (hs hC) (hs hC') hne
  unfold cls
  rw [Finset.sup_eq_biUnion, Finset.sum_biUnion hdisj]
  rfl

 

theorem exists_tightCurve (hτ : τ.IsGood) (hM : M.IsTorus) {Y : ℤ × ℤ}
    (hY : Lattice.Primitive Y) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hAmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Y ≤ det (τ.cls A) Y)
    (hBY : det (τ.cls B) Y = det (τ.cls A) Y) (hne : τ.cls B ≠ τ.cls A)
    (hpos : 0 < det (τ.cls A) Y) :
    ∃ n, ∃ S : M.VFCurve n, S.IsSimple ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls A) Y ∧
      τ.curveCls S = Y := by
  classical
  set N := det (τ.cls A) Y with hNdef
   
  set Smax : Finset (Finset D) :=
    Finset.univ.filter (fun A' => M.IsFamily A' ∧ det (τ.cls A') Y = N) with hSmax
  have hSne : Smax.Nonempty := ⟨A, by simp [hSmax, hA, hNdef]⟩
  obtain ⟨A₀, hA₀S, hmin⟩ := Smax.exists_min_image Finset.card hSne
  have hA₀ : M.IsFamily A₀ := (Finset.mem_filter.1 hA₀S).2.1
  have hA₀N : det (τ.cls A₀) Y = N := (Finset.mem_filter.1 hA₀S).2.2
  have hAmax₀ : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Y ≤ det (τ.cls A₀) Y := by
    intro A' hA'; rw [hA₀N]; exact hAmax A' hA'
  
  have hcycpos : ∀ C ∈ M.famCycles A₀, 0 < det (τ.cls C) Y := by
    intro C hC
    set s := (M.famCycles A₀).erase C with hs
    have hsub : s ⊆ M.famCycles A₀ := Finset.erase_subset _ _
    have hA₁ : M.IsFamily (s.sup id) := hA₀.sup_subset s hsub
    have hcls : τ.cls A₀ = τ.cls C + τ.cls (s.sup id) := by
      rw [tight_cls_sup hA₀ hsub, Finset.add_sum_erase _ _ hC]
      exact cls_eq_sum_famCycles hA₀
    have hlt : (s.sup id).card < A₀.card := by
      apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · refine Finset.sup_le fun C' hC' => ?_
        exact (hA₀.mem_famCycles (hsub hC')).2
      · intro hsup
        obtain ⟨d, hd⟩ := (hA₀.mem_famCycles hC).1.2.1
        have hdA : d ∈ A₀ := (hA₀.mem_famCycles hC).2 hd
        have := hsup hdA
        rw [Finset.mem_sup] at this
        obtain ⟨C', hC's, hdC'⟩ := this
        have hne' : C' ≠ C := Finset.ne_of_mem_erase hC's
        exact Finset.disjoint_left.1 (hA₀.famCycles_disjoint (hsub hC's) hC hne') hdC' hd
    have hle := hAmax (s.sup id) hA₁
    have hneN : det (τ.cls (s.sup id)) Y ≠ N := by
      intro heq
      have hmem : s.sup id ∈ Smax := by simp [hSmax, hA₁, heq]
      exact absurd (hmin _ hmem) (not_le.2 hlt)
    have h2 : det (τ.cls A₀) Y = det (τ.cls C) Y + det (τ.cls (s.sup id)) Y := by
      rw [hcls, det_add_left]
    have h3 : det (τ.cls (s.sup id)) Y < N := lt_of_le_of_ne hle hneN
    linarith
  
  have hA₀ne : A₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : τ.cls (∅ : Finset D) = 0 := by simp [cls]
    rw [this, det_zero_left] at hA₀N
    omega
  obtain ⟨d₀, hd₀⟩ := hA₀ne
  set C₀ := M.famCycle A₀ d₀ with hC₀def
  have hC₀ : C₀ ∈ M.famCycles A₀ := Finset.mem_image_of_mem _ hd₀
  set p := τ.cls C₀ with hpdef
  have hprim : ∀ C ∈ M.famCycles A₀, Lattice.Primitive (τ.cls C) := by
    intro C hC
    rcases cls_cyc_primitive hτ (hA₀.mem_famCycles hC).1 with h0 | h1
    · have := hcycpos C hC
      rw [h0, det_zero_left] at this
      exact absurd this (lt_irrefl 0)
    · exact h1
  have hp : Lattice.Primitive p := hprim C₀ hC₀
  have hpY : 0 < det p Y := hcycpos C₀ hC₀
  have hall : ∀ C ∈ M.famCycles A₀, τ.cls C = p := by
    intro C hC
    by_cases hCC : C = C₀
    · rw [hCC]
    have hpar : det (τ.cls C) p = 0 :=
      det_cls_eq_zero_of_disjoint hτ (hA₀.mem_famCycles hC).1.1 (hA₀.mem_famCycles hC₀).1.1
        (hA₀.famCycles_vertex_disjoint hC hC₀ hCC)
    obtain ⟨t, ht⟩ := Lattice.eq_smul_of_det_eq_zero hp hpar
    have htpos : 0 < t := by
      have h1 := hcycpos C hC
      rw [ht] at h1
      have h2 : det (t • p) Y = t * det p Y := by
        simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [h2] at h1
      exact pos_of_mul_pos_left h1 hpY.le
    have hg := Lattice.gcd_smul_primitive htpos.le hp
    have hpC := hprim C hC
    rw [ht] at hpC
    unfold Lattice.Primitive at hpC
    rw [hpC] at hg
    rw [ht, ← hg]
    simp
  have hcyc : ∀ d ∈ A₀, ∑ e ∈ M.orb A₀ d, τ.ω e = p := by
    intro d hd
    have hmem : M.famCycle A₀ d ∈ M.famCycles A₀ := Finset.mem_image_of_mem _ hd
    have := hall _ hmem
    exact this
   
  have h7 : ∀ W : List M.Arc, M.IsSimpleClosedWalk A₀ W →
      0 ≤ (W.map fun a => det (M.arcCls τ.ω a) Y).sum := by
    intro W hW
    have hfam := hW.rewire_isFamily hA₀
    have hsum := hW.rewire_sum τ.ω τ.ω_α hA₀
    have hle := hAmax₀ _ hfam
    have hc : τ.cls (M.rewire A₀ W) = τ.cls A₀ - M.walkCls τ.ω W := hsum
    rw [hc, tdet_sub_left] at hle
    have : det (M.walkCls τ.ω W) Y = (W.map fun a => det (M.arcCls τ.ω a) Y).sum := by
      unfold walkCls
      rw [tight_det_list_sum, List.map_map]
      rfl
    linarith
  obtain ⟨P, hP⟩ := exists_arcPotential (M := M) (A := A₀) (fun a => det (M.arcCls τ.ω a) Y) h7
   
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨h, hσ, hsh⟩ := exists_height hτ A₀ hA₀.balanced
  let T : τ.TightSetup :=
    { A := A₀
      hA := hA₀
      Y := Y
      p := p
      hp := hp
      hpY := hpY
      hcyc := hcyc
      hN := by rw [hA₀N]; exact hpos
      G := G
      hG := hG
      P := P
      hP := hP
      H := fun q => h (τ.cover.cornerFace q)
      H_σ := fun d z => hσ (d, z)
      H_face := fun d z d' z' hf hw => by
        show h (τ.cover.face (M.σ d, z)) = h (τ.cover.face (M.σ d', z'))
        rw [tight_cover_face_eq τ hG hf hw]
      H_shift := fun d z w => by
        show h (τ.cover.face (M.σ d, z + w)) = h (τ.cover.face (M.σ d, z)) + _
        rw [← hsh]
        rfl
      hsurj := hτ.2.1 Y (Lattice.Primitive.ne_zero hY) }
  obtain ⟨n₁, S₁, hS₁, hn₁⟩ := T.exists_curve
  have hn₁' : ((n₁ + 1 : ℕ) : ℤ) = N := by rw [hn₁]; exact hA₀N
   
  have hex : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y := ⟨n₁, S₁, hS₁⟩
  obtain ⟨S₀, hS₀⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ n₁ := Nat.find_min' hex ⟨S₁, hS₁⟩
  have hwd := det_cls_curveCls_le hτ hA S₀
  rw [hS₀] at hwd
  have hn₀ : ((Nat.find hex + 1 : ℕ) : ℤ) = N := by
    have : (Nat.find hex : ℤ) ≤ n₁ := by exact_mod_cast hle
    push_cast at hn₁' ⊢
    omega
  refine ⟨Nat.find hex, S₀, ?_, hn₀, hS₀⟩
  exact isSimple_of_min τ hY (fun m S => det_cls_curveCls_le hτ hA S)
    (fun m S => det_cls_curveCls_le hτ hB S) hBY hne S₀ hS₀ hn₀
    (fun m S' hS' => Nat.find_min' hex ⟨S', hS'⟩)

 


theorem TightSetup.exists_tightCurve_X (T : τ.TightSetup) (hτ : τ.IsGood)
    (hY : Lattice.Primitive T.Y) {B : Finset D} (hB : M.IsFamily B)
    (hBY : det (τ.cls B) T.Y = det (τ.cls T.A) T.Y) (hne : τ.cls B ≠ τ.cls T.A) :
    ∃ n, ∃ S : M.VFCurve n, S.IsSimple ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
      τ.curveCls S = T.Y ∧
      (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
      (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) := by
  obtain ⟨n, S, hS, hn, h1, h2⟩ := T.exists_curve_X
  exact ⟨n, S, isSimple_of_card τ hY (fun m S => det_cls_curveCls_le hτ T.hA S)
    (fun m S => det_cls_curveCls_le hτ hB S) hBY hne S hS hn, hn, hS, h1, h2⟩

end GNW.CMap.TorusCoords
end Source_TorusTight

section Source_DiscExtendPiece
open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')

 
def Split (j : ℕ) : Prop :=
  j < E.Q.length ∧ (j = 0 ∨ j = E.Q.length - 1 ∨ ∃ w, E.AttEdge j w ∧ ¬ E.StrictIn P' w j)

 
noncomputable def nextSplit (σ : ℕ) : ℕ :=
  if h : ∃ j, σ < j ∧ E.Split P' j then Nat.find h else σ

 
def Bd (x : V) : Prop := x ∈ P'.S ∨ ∃ j, E.Split P' j ∧ x = E.qi j

 
def GroupPiece (σ : ℕ) (w : V) : Prop :=
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ k ≤ σ) ∧
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ E.nextSplit P' σ ≤ k)

 
def Seed (σ : ℕ) (x : V) : Prop :=
  (∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ x = E.qi j) ∨
  (x ∉ P'.sel ∧ (∃ k, E.AttEdge k x) ∧ E.GroupPiece P' σ x)

 
noncomputable def Reg (σ : ℕ) : Finset V :=
  E.D.Γ.verts.filter fun u => ¬ E.Bd P' u ∧
    ∃ s, E.Seed P' σ s ∧ E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s u

 
noncomputable def Anc (σ : ℕ) : Finset V :=
  P'.sel.filter fun p => ∃ x ∈ E.Reg P' σ, E.D.Γ.adj x p

 

lemma split_zero : E.Split P' 0 :=
  ⟨by have := E.two_le_length; omega, Or.inl rfl⟩

lemma split_last : E.Split P' (E.Q.length - 1) :=
  ⟨by have := E.two_le_length; omega, Or.inr (Or.inl rfl)⟩

lemma nextSplit_spec {σ : ℕ} (hσ : σ < E.Q.length - 1) :
    σ < E.nextSplit P' σ ∧ E.Split P' (E.nextSplit P' σ) ∧
      ∀ j, σ < j → j < E.nextSplit P' σ → ¬ E.Split P' j := by
  have h : ∃ j, σ < j ∧ E.Split P' j := ⟨_, hσ, E.split_last P'⟩
  have e : E.nextSplit P' σ = Nat.find h := by unfold nextSplit; exact dif_pos h
  rw [e]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
    fun j hj hjlt hs => Nat.find_min h hjlt ⟨hj, hs⟩⟩

lemma nextSplit_le {σ j : ℕ} (hσj : σ < j) (hj : E.Split P' j) : E.nextSplit P' σ ≤ j := by
  have h : ∃ j, σ < j ∧ E.Split P' j := ⟨j, hσj, hj⟩
  have e : E.nextSplit P' σ = Nat.find h := by unfold nextSplit; exact dif_pos h
  rw [e]
  exact Nat.find_min' h ⟨hσj, hj⟩

 
lemma groupNoSplit {k1 k2 j : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hj : k1 < j ∧ j < k2) : ¬ E.Split P' j := by
  rintro ⟨-, h0 | hL | ⟨w, hw, hns⟩⟩
  · omega
  · have := h2.1; omega
  · apply hns
    have hgw : E.SameGroup P' w1 w :=
      E.contiguous P' h1 h2 hg hw (Or.inl (Or.inl hj.1)) (Or.inl (Or.inl hj.2))
    exact ⟨⟨k1, w1, h1, E.sameGroup_symm P' hgw, hj.1⟩,
      ⟨k2, w2, h2, E.sameGroup_trans P' (E.sameGroup_symm P' hgw) hg, hj.2⟩⟩

 
lemma split_of_first {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) : E.Split P' s1 := by
  refine ⟨hf.1.1, Or.inr (Or.inr ⟨w1, hf.1, ?_⟩)⟩
  rintro ⟨⟨k, w', hk, -, hlt⟩, -⟩
  exact hf.2.2 k w' hk (Nat.zero_le _) (Or.inl hlt)

 
lemma split_of_last {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) : E.Split P' t1 := by
  refine ⟨hl.1.1, Or.inr (Or.inr ⟨w1, hl.1, ?_⟩)⟩
  rintro ⟨-, ⟨k, w', hk, -, hlt⟩⟩
  exact hl.2 k w' hk (Or.inl hlt)

 
lemma split_of_degenerate {k : ℕ} {w : V} (h : E.AttEdge k w)
    (hdeg : ∀ k' w', E.AttEdge k' w' → E.SameGroup P' w w' → k' = k) : E.Split P' k := by
  refine ⟨h.1, Or.inr (Or.inr ⟨w, h, ?_⟩)⟩
  rintro ⟨⟨k', w', hk', hg', hlt⟩, -⟩
  have := hdeg k' w' hk' hg'
  omega

 
lemma pc_exists_min {k : ℕ} {w w0 : V} (h : E.AttEdge k w0) (hg : E.SameGroup P' w w0) :
    ∃ k1 w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1 ∧ k1 ≤ k ∧ E.Split P' k1 := by
  have hex : ∃ k1, ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1 := ⟨k, w0, h, hg⟩
  obtain ⟨w1, hw1, hg1⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, w1, hw1, hg1, Nat.find_min' hex ⟨w0, h, hg⟩, hw1.1,
    Or.inr (Or.inr ⟨w1, hw1, ?_⟩)⟩
  rintro ⟨⟨k', w', hk', hg', hlt⟩, -⟩
  exact Nat.find_min hex hlt ⟨w', hk', E.sameGroup_trans P' hg1 hg'⟩

 
lemma pc_exists_max {k : ℕ} {w w0 : V} (h : E.AttEdge k w0) (hg : E.SameGroup P' w w0) :
    ∃ k2 w2, E.AttEdge k2 w2 ∧ E.SameGroup P' w w2 ∧ k ≤ k2 ∧ E.Split P' k2 := by
  have hkL : k ≤ E.Q.length := h.1.le
  obtain ⟨K, ⟨w2, hw2, hg2⟩, hKle, hKmax⟩ : ∃ K, (∃ w1, E.AttEdge K w1 ∧ E.SameGroup P' w w1) ∧
      k ≤ K ∧ ∀ k', K < k' → k' ≤ E.Q.length → ¬ ∃ w1, E.AttEdge k' w1 ∧ E.SameGroup P' w w1 :=
    ⟨Nat.findGreatest (fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) E.Q.length,
      Nat.findGreatest_spec (P := fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) hkL
        ⟨w0, h, hg⟩,
      Nat.le_findGreatest (P := fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) hkL
        ⟨w0, h, hg⟩,
      fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  refine ⟨K, w2, hw2, hg2, hKle, hw2.1, Or.inr (Or.inr ⟨w2, hw2, ?_⟩)⟩
  rintro ⟨-, ⟨k', w', hk', hg', hlt⟩⟩
  exact hKmax k' hlt hk'.1.le ⟨w', hk', E.sameGroup_trans P' hg2 hg'⟩

 
lemma pc_groupPiece_congr {σ : ℕ} {w w' : V} (h : E.GroupPiece P' σ w)
    (hg : E.SameGroup P' w w') : E.GroupPiece P' σ w' := by
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  have hg' := E.sameGroup_symm P' hg
  exact ⟨⟨k1, w1, a1, E.sameGroup_trans P' hg' g1, l1⟩,
    ⟨k2, w2, a2, E.sameGroup_trans P' hg' g2, l2⟩⟩

 
lemma groupPiece_of_interior {σ j : ℕ} {w : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) (h : E.AttEdge j w) : E.GroupPiece P' σ w := by
  obtain ⟨-, -, hmin⟩ := E.nextSplit_spec P' hlt
  obtain ⟨k1, w1, a1, g1, le1, s1⟩ := E.pc_exists_min P' h (E.sameGroup_refl P' h.2.1)
  obtain ⟨k2, w2, a2, g2, le2, s2⟩ := E.pc_exists_max P' h (E.sameGroup_refl P' h.2.1)
  refine ⟨⟨k1, w1, a1, g1, ?_⟩, ⟨k2, w2, a2, g2, ?_⟩⟩
  · by_contra hc
    push_neg at hc
    exact hmin k1 hc (by omega) s1
  · by_contra hc
    push_neg at hc
    exact hmin k2 (by omega) hc s2

 
lemma groupPiece_unique {σ : ℕ} {w w' : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (h' : E.GroupPiece P' σ w') : E.SameGroup P' w w' := by
  obtain ⟨hσ', -, -⟩ := E.nextSplit_spec P' hlt
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  obtain ⟨⟨k1', w1', a1', g1', l1'⟩, ⟨k2', w2', a2', g2', l2'⟩⟩ := h'
  rcases E.attLt_trichotomy a1 a1' with hlt1 | ⟨rfl, rfl⟩ | hlt1
  · have : E.SameGroup P' w1 w1' :=
      E.contiguous P' a1 a2 (E.sameGroup_trans P' (E.sameGroup_symm P' g1) g2) a1'
        (Or.inl hlt1) (Or.inl (Or.inl (by omega)))
    exact E.sameGroup_trans P' (E.sameGroup_trans P' g1 this) (E.sameGroup_symm P' g1')
  · exact E.sameGroup_trans P' g1 (E.sameGroup_symm P' g1')
  · have : E.SameGroup P' w1' w1 :=
      E.contiguous P' a1' a2' (E.sameGroup_trans P' (E.sameGroup_symm P' g1') g2') a1
        (Or.inl hlt1) (Or.inl (Or.inl (by omega)))
    exact E.sameGroup_trans P' g1
      (E.sameGroup_trans P' (E.sameGroup_symm P' this) (E.sameGroup_symm P' g1'))

 
lemma attEdge_of_groupPiece {σ k : ℕ} {w w' : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (hk : E.AttEdge k w') (hg : E.SameGroup P' w w') :
    σ ≤ k ∧ k ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  constructor
  · by_contra hc
    push_neg at hc
    exact E.groupNoSplit P' hk a2 (E.sameGroup_trans P' (E.sameGroup_symm P' hg) g2)
      ⟨hc, by omega⟩ hσ
  · by_contra hc
    push_neg at hc
    exact E.groupNoSplit P' a1 hk (E.sameGroup_trans P' (E.sameGroup_symm P' g1) hg)
      ⟨by omega, hc⟩ hs'

 
lemma exists_groupPiece {k1 k2 : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hk : k1 < k2) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.GroupPiece P' σ w1 := by
  obtain ⟨ka, wa, aa, ga, la, sa⟩ := E.pc_exists_min P' h1 (E.sameGroup_refl P' h1.2.1)
  obtain ⟨kb, wb, ab, gb, lb, sb⟩ := E.pc_exists_max P' h2 hg
  obtain ⟨σ, hσs, hσle, haσ⟩ : ∃ σ, E.Split P' σ ∧ σ ≤ k1 ∧ ka ≤ σ :=
    ⟨Nat.findGreatest (E.Split P') k1, Nat.findGreatest_spec (Nat.zero_le k1) (E.split_zero P'),
      Nat.findGreatest_le k1, Nat.le_findGreatest la sa⟩
  have hlt : σ < E.Q.length - 1 := by have := h2.1; omega
  exact ⟨σ, hσs, hlt, ⟨ka, wa, aa, ga, haσ⟩, ⟨kb, wb, ab, gb, E.nextSplit_le P' (by omega) sb⟩⟩

 
lemma strictIn_of_groupPiece {σ k0 : ℕ} {w : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (hk : σ < k0 ∧ k0 < E.nextSplit P' σ) : E.StrictIn P' w k0 := by
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  exact ⟨⟨k1, w1, a1, g1, by omega⟩, ⟨k2, w2, a2, g2, by omega⟩⟩

 

lemma pc_mem_S {x : V} : x ∈ P'.S ↔ x = E.D.ω ∨ x ∈ P'.sel := by
  rw [E.S_eq P', Finset.mem_insert]

lemma pc_bd_ω : E.Bd P' E.D.ω := Or.inl ((E.pc_mem_S P').2 (Or.inl rfl))

lemma pc_bd_sel {x : V} (h : x ∈ P'.sel) : E.Bd P' x := Or.inl ((E.pc_mem_S P').2 (Or.inr h))

lemma pc_bd_split {j : ℕ} (h : E.Split P' j) : E.Bd P' (E.qi j) := Or.inr ⟨j, h, rfl⟩

lemma pc_not_bd_Q {j : ℕ} (hj : j < E.Q.length) (hns : ¬ E.Split P' j) :
    ¬ E.Bd P' (E.qi j) := by
  rintro (h | ⟨j', hs, e⟩)
  · rcases (E.pc_mem_S P').1 h with e | e
    · exact E.qi_ne_ω hj e
    · exact E.Lset_not_Q (E.sel_sub_Lset P' e) (E.qi_mem hj)
  · rw [E.qi_inj hj hs.1 e] at hns
    exact hns hs

lemma pc_not_bd_L {x : V} (hx : x ∈ E.Lset) (hs : x ∉ P'.sel) : ¬ E.Bd P' x := by
  rintro (h | ⟨j, hj, rfl⟩)
  · rcases (E.pc_mem_S P').1 h with e | e
    · exact E.Lset_ne_ω hx e
    · exact hs e
  · exact E.Lset_not_Q hx (E.qi_mem hj.1)

lemma pc_mem_reg {σ : ℕ} {x : V} : x ∈ E.Reg P' σ ↔ x ∈ E.D.Γ.verts ∧ ¬ E.Bd P' x ∧
    ∃ s, E.Seed P' σ s ∧ E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s x := by
  unfold Reg
  exact Finset.mem_filter

lemma pc_mem_anc {σ : ℕ} {p : V} :
    p ∈ E.Anc P' σ ↔ p ∈ P'.sel ∧ ∃ x ∈ E.Reg P' σ, E.D.Γ.adj x p := by
  unfold Anc
  exact Finset.mem_filter

 

 
lemma pc_chord {σ j j' : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) (hj' : j' < E.Q.length)
    (ha : E.D.Γ.adj (E.qi j) (E.qi j')) : σ ≤ j' ∧ j' ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  constructor
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hσ
    · omega
    · omega
    · exact E.noStraddleChord ⟨hc, hj.1⟩ (by omega) (E.D.Γ.adj_symm ha) hw
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hs'
    · omega
    · omega
    · exact E.noStraddleChord ⟨hj.2, hc⟩ hj' ha hw

 
lemma pc_xbound {σ j0 j : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj0 : σ < j0 ∧ j0 < E.nextSplit P' σ) {y0 y : V} (hy0 : E.IsX y0) (hy : E.IsX y)
    (a0 : E.D.Γ.adj (E.qi j0) y0) (a : E.D.Γ.adj (E.qi j) y) (hj : j < E.Q.length)
    (hr : E.D.Γ.ReachIn {z | E.IsX z} y0 y) : σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  constructor
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hσ
    · omega
    · omega
    · exact E.noStraddleX ⟨hc, hj0.1⟩ (by omega) hy hy0 a a0 (E.D.Γ.reachIn_symm hr) hw
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hs'
    · omega
    · omega
    · exact E.noStraddleX ⟨hj0.2, hc⟩ hj hy0 hy a0 a hr hw

 

 
def PcInv (σ : ℕ) (u : V) : Prop :=
  (u ∈ E.Q → ∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ E.qi j = u) ∧
  (u ∈ E.Lset → u ∉ P'.sel ∧ E.GroupPiece P' σ u ∧ ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u) ∧
  (E.IsX u → ∃ y j, E.D.Γ.ReachIn {z | E.IsX z} u y ∧ σ < j ∧ j < E.nextSplit P' σ ∧
    E.D.Γ.adj (E.qi j) y)

lemma pc_inv_seed {σ : ℕ} (hlt : σ < E.Q.length - 1) {s : V} (hs : E.Seed P' σ s) :
    E.PcInv P' σ s := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
  · have hQ : E.qi j ∈ E.Q := E.qi_mem (by omega)
    exact ⟨fun _ => ⟨j, hj1, hj2, rfl⟩, fun hL => absurd hQ (E.Lset_not_Q hL),
      fun hX => absurd hQ hX.2.2.1⟩
  · exact ⟨fun hQ => absurd hQ (E.Lset_not_Q hk.2.1),
      fun _ => ⟨hsel, hgp, k, s, hk, E.self_mem_OComp P' hk.2.1 hsel⟩,
      fun hX => absurd hk.2.1 hX.2.2.2⟩

lemma pc_inv_step {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x y : V}
    (hx : E.PcInv P' σ x) (hxb : ¬ E.Bd P' x) (h : E.D.Γ.adj x y) (hy : ¬ E.Bd P' y) :
    E.PcInv P' σ y := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hxv : x ∈ E.D.Γ.verts := E.D.Γ.adj_mem h
  have hyv : y ∈ E.D.Γ.verts := E.D.Γ.adj_mem' h
  rcases E.vert_cases hxv with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') hxb
  · 
    obtain ⟨j, hj1, hj2, rfl⟩ := hx.1 hxQ
    rcases E.vert_cases hyv with rfl | hyQ | hyL | hyX
    · exact absurd (E.pc_bd_ω P') hy
    · obtain ⟨j', hj', rfl⟩ := E.mem_Q.1 hyQ
      have hb := E.pc_chord P' hσ hlt ⟨hj1, hj2⟩ hj' h
      have hne1 : j' ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j' ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j', by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩
    · have ha : E.AttEdge j y := ⟨by omega, hyL, h⟩
      exact ⟨fun hQ => absurd hQ (E.Lset_not_Q hyL),
        fun _ => ⟨fun hs => hy (E.pc_bd_sel P' hs),
          E.groupPiece_of_interior P' hσ hlt ⟨hj1, hj2⟩ ha, j, y, ha,
          E.self_mem_OComp P' hyL (fun hs => hy (E.pc_bd_sel P' hs))⟩,
        fun hX => absurd hyL hX.2.2.2⟩
    · exact ⟨fun hQ => absurd hQ hyX.2.2.1, fun hL => absurd hL hyX.2.2.2,
        fun _ => ⟨y, j, E.D.Γ.reachIn_refl _ _, hj1, hj2, h⟩⟩
  · 
    obtain ⟨hxs, hgp, k0, y0, ha0, hy0⟩ := hx.2.1 hxL
    rcases E.Lset_adj hxL h with hyL | hyQ | rfl
    · have hys : y ∉ P'.sel := fun hs => hy (E.pc_bd_sel P' hs)
      have hyO : y ∈ E.OComp P' x := by
        rcases E.OComp_adj P' (E.self_mem_OComp P' hxL hxs) h with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hys
        · exact absurd h1 (E.Lset_not_Q hyL)
      have hgxy := E.sameGroup_of_OComp P' hxL hxs hyO
      refine ⟨fun hQ => absurd hQ (E.Lset_not_Q hyL),
        fun _ => ⟨hys, E.pc_groupPiece_congr P' hgp hgxy, k0, y0, ha0, ?_⟩,
        fun hX => absurd hyL hX.2.2.2⟩
      rw [E.OComp_eq P' hyO]
      exact hy0
    · obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hyQ
      have ha : E.AttEdge j x := ⟨hj, hxL, E.D.Γ.adj_symm h⟩
      have hb := E.attEdge_of_groupPiece P' hσ hlt hgp ha (E.sameGroup_refl P' hxL)
      have hne1 : j ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j, by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩
    · exact absurd (E.pc_bd_ω P') hy
  · 
    obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := hx.2.2 hxX
    rcases E.IsX_adj hxX h with hyX | hyQ
    · refine ⟨fun hQ => absurd hQ hyX.2.2.1, fun hL => absurd hL hyX.2.2.2,
        fun _ => ⟨y0, j0, ?_, hj01, hj02, ha0⟩⟩
      exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm h) hyX hxX) hr0
    · obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hyQ
      have hy0X : E.IsX y0 := E.D.Γ.reachIn_mem_of_mem hr0 hxX
      have hb := E.pc_xbound P' hσ hlt ⟨hj01, hj02⟩ hy0X hxX ha0 (E.D.Γ.adj_symm h) hj
        (E.D.Γ.reachIn_symm hr0)
      have hne1 : j ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j, by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩

lemma pc_inv_reach {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {s u : V}
    (hs : E.Seed P' σ s) (h : E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s u) : E.PcInv P' σ u := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact E.pc_inv_seed P' hlt hs
  | tail _ hab ih => exact E.pc_inv_step P' hσ hlt ih hab.2.1 hab.1 hab.2.2

lemma pc_inv_of_reg {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) : E.PcInv P' σ x := by
  obtain ⟨-, -, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  exact E.pc_inv_reach P' hσ hlt hs hr

 

lemma mem_reg_verts {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∈ E.D.Γ.verts :=
  (Finset.mem_filter.1 hx).1

lemma reg_not_bd {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : ¬ E.Bd P' x :=
  (Finset.mem_filter.1 hx).2.1

lemma reg_not_S {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∉ P'.S := fun h =>
  E.reg_not_bd P' hx (Or.inl h)

 
lemma reg_step {σ : ℕ} {x y : V} (hx : x ∈ E.Reg P' σ) (h : E.D.Γ.adj x y) (hy : ¬ E.Bd P' y) :
    y ∈ E.Reg P' σ := by
  obtain ⟨-, hxb, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  exact (E.pc_mem_reg P').2 ⟨E.D.Γ.adj_mem' h, hy, s, hs,
    E.D.Γ.reachIn_trans hr (E.D.Γ.reachIn_of_adj h hxb hy)⟩

 
lemma pc_seed_reg {σ : ℕ} (hlt : σ < E.Q.length - 1) {s : V} (hs : E.Seed P' σ s) :
    s ∈ E.Reg P' σ := by
  obtain ⟨-, hs', hmin⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  refine (E.pc_mem_reg P').2 ⟨?_, ?_, s, hs, E.D.Γ.reachIn_refl _ _⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨-, ⟨k, hk⟩, -⟩
    · exact E.qi_verts (by omega)
    · exact E.Lset_verts hk.2.1
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, -⟩
    · exact E.pc_not_bd_Q P' (by omega) (hmin j hj1 hj2)
    · exact E.pc_not_bd_L P' hk.2.1 hsel

 
lemma pc_reach_reg {σ : ℕ} (hlt : σ < E.Q.length - 1) {x : V} (hx : x ∈ E.Reg P' σ) :
    ∃ s, E.Seed P' σ s ∧ s ∈ E.Reg P' σ ∧ E.D.Γ.ReachIn {z | z ∈ E.Reg P' σ} s x := by
  obtain ⟨-, -, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  have hsR := E.pc_seed_reg P' hlt hs
  refine ⟨s, hs, hsR, ?_⟩
  clear hx
  unfold PGraph.ReachIn at hr
  induction hr with
  | refl => exact E.D.Γ.reachIn_refl _ _
  | @tail b c _ hab ih =>
    have hb : b ∈ E.Reg P' σ := E.D.Γ.reachIn_mem_of_mem ih hsR
    exact E.D.Γ.reachIn_trans ih (E.D.Γ.reachIn_of_adj hab.1 hb (E.reg_step P' hb hab.1 hab.2.2))

 
lemma reg_Q {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hxQ : x ∈ E.Q) :
    ∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ E.qi j = x :=
  (E.pc_inv_of_reg P' hσ hlt hx).1 hxQ

lemma Q_reg {σ j : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) : E.qi j ∈ E.Reg P' σ :=
  E.pc_seed_reg P' hlt (Or.inl ⟨j, hj.1, hj.2, rfl⟩)

 
lemma reg_L {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hL : x ∈ E.Lset) :
    x ∉ P'.sel ∧ E.GroupPiece P' σ x ∧ ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' x :=
  (E.pc_inv_of_reg P' hσ hlt hx).2.1 hL

 
lemma reg_X {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hX : E.IsX x) {y : V} (hy : E.D.Γ.ReachIn {z | E.IsX z} x y)
    {j : ℕ} (hj : j < E.Q.length) (hadj : E.D.Γ.adj (E.qi j) y) :
    σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := (E.pc_inv_of_reg P' hσ hlt hx).2.2 hX
  have hy0X : E.IsX y0 := E.D.Γ.reachIn_mem_of_mem hr0 hX
  have hyX : E.IsX y := E.D.Γ.reachIn_mem_of_mem hy hX
  exact E.pc_xbound P' hσ hlt ⟨hj01, hj02⟩ hy0X hyX ha0 hadj hj
    (E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm hr0) hy)

lemma pc_reg_disjoint_lt {σ1 σ2 : ℕ} (h1 : E.Split P' σ1) (h2 : E.Split P' σ2)
    (hl1 : σ1 < E.Q.length - 1) (hl2 : σ2 < E.Q.length - 1) (h12 : σ1 < σ2) {x : V}
    (hx1 : x ∈ E.Reg P' σ1) (hx2 : x ∈ E.Reg P' σ2) : False := by
  obtain ⟨hσ1', hs1', -⟩ := E.nextSplit_spec P' hl1
  obtain ⟨hσ2', hs2', -⟩ := E.nextSplit_spec P' hl2
  have hL1 := hs1'.1
  have hL2 := hs2'.1
  have hle : E.nextSplit P' σ1 ≤ σ2 := E.nextSplit_le P' h12 h2
  rcases E.vert_cases (E.mem_reg_verts P' hx1) with rfl | hxQ | hxL | hxX
  · exact E.reg_not_bd P' hx1 (E.pc_bd_ω P')
  · obtain ⟨j1, a1, b1, e1⟩ := E.reg_Q P' h1 hl1 hx1 hxQ
    obtain ⟨j2, a2, b2, e2⟩ := E.reg_Q P' h2 hl2 hx2 hxQ
    have := E.qi_inj (by omega) (by omega) (e1.trans e2.symm)
    omega
  · obtain ⟨-, ⟨⟨ka, wa, aa, ga, la⟩, -⟩, -⟩ := E.reg_L P' h1 hl1 hx1 hxL
    obtain ⟨-, ⟨-, ⟨kb, wb, ab, gb, lb⟩⟩, -⟩ := E.reg_L P' h2 hl2 hx2 hxL
    exact E.groupNoSplit P' aa ab (E.sameGroup_trans P' (E.sameGroup_symm P' ga) gb)
      ⟨by omega, by omega⟩ h2
  · obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := (E.pc_inv_of_reg P' h1 hl1 hx1).2.2 hxX
    have := E.reg_X P' h2 hl2 hx2 hxX hr0 (by omega) ha0
    omega

 
lemma reg_disjoint {σ1 σ2 : ℕ} (h1 : E.Split P' σ1) (h2 : E.Split P' σ2)
    (hl1 : σ1 < E.Q.length - 1) (hl2 : σ2 < E.Q.length - 1) (hne : σ1 ≠ σ2) {x : V}
    (hx1 : x ∈ E.Reg P' σ1) (hx2 : x ∈ E.Reg P' σ2) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact E.pc_reg_disjoint_lt P' h1 h2 hl1 hl2 h hx1 hx2
  · exact E.pc_reg_disjoint_lt P' h2 h1 hl2 hl1 h hx2 hx1

 
lemma pc_reg_not_adj_ω {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : ¬ E.D.Γ.adj x E.D.ω := by
  intro h
  obtain ⟨i, rfl⟩ := E.adj_ω_iff.1 (E.D.Γ.adj_symm h)
  apply E.reg_not_bd P' hx
  have hi := i.isLt
  rcases (show (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with h1 | h1 | h1
  · have e : i = Fin.castLE (by omega) (⟨i, h1⟩ : Fin m) := Fin.ext rfl
    rw [e]
    exact E.pc_bd_sel P' (E.t_mem_sel P' _)
  · rw [show E.D.t i = E.qi 0 by rw [E.qi_zero]; exact congrArg E.D.t (Fin.ext h1)]
    exact E.pc_bd_split P' (E.split_zero P')
  · rw [show E.D.t i = E.qi (E.Q.length - 1) by
      rw [E.qi_last]; exact congrArg E.D.t (Fin.ext h1)]
    exact E.pc_bd_split P' (E.split_last P')

 
lemma pc_reg_adj_qi {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) {j : ℕ} (hj : j < E.Q.length) (h : E.D.Γ.adj x (E.qi j)) :
    σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  rcases E.vert_cases (E.mem_reg_verts P' hx) with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') (E.reg_not_bd P' hx)
  · obtain ⟨j1, h1, h2, rfl⟩ := E.reg_Q P' hσ hlt hx hxQ
    exact E.pc_chord P' hσ hlt ⟨h1, h2⟩ hj h
  · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hx hxL
    exact E.attEdge_of_groupPiece P' hσ hlt hgp ⟨hj, hxL, E.D.Γ.adj_symm h⟩
      (E.sameGroup_refl P' hxL)
  · exact E.reg_X P' hσ hlt hx hxX (E.D.Γ.reachIn_refl _ x) hj (E.D.Γ.adj_symm h)

 
lemma reg_closed {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x y : V}
    (hx : x ∈ E.Reg P' σ) (h : E.D.Γ.adj x y) :
    y ∈ E.Reg P' σ ∨ y = E.qi σ ∨ y = E.qi (E.nextSplit P' σ) ∨ y ∈ E.Anc P' σ := by
  by_cases hy : E.Bd P' y
  swap
  · exact Or.inl (E.reg_step P' hx h hy)
  obtain ⟨-, -, hmin⟩ := E.nextSplit_spec P' hlt
  rcases hy with hyS | ⟨j, hj, rfl⟩
  · rcases (E.pc_mem_S P').1 hyS with rfl | hysel
    · exact absurd h (E.pc_reg_not_adj_ω P' hx)
    · exact Or.inr (Or.inr (Or.inr ((E.pc_mem_anc P').2 ⟨hysel, x, hx, h⟩)))
  · have hb := E.pc_reg_adj_qi P' hσ hlt hx hj.1 h
    rcases (show j = σ ∨ j = E.nextSplit P' σ ∨ (σ < j ∧ j < E.nextSplit P' σ) by omega)
      with e | e | hin
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inr (Or.inr (Or.inl (by rw [e])))
    · exact absurd hj (hmin j hin.1 hin.2)

 
lemma anc_groupPiece {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {p : V}
    (hp : p ∈ E.Anc P' σ) :
    ∃ k w, E.AttEdge k w ∧ E.GroupPiece P' σ w ∧ p ∈ E.anchors P' w := by
  obtain ⟨hp, x, hx, hxp⟩ := (E.pc_mem_anc P').1 hp
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hpL : p ∈ E.Lset := E.sel_sub_Lset P' hp
  rcases E.vert_cases (E.mem_reg_verts P' hx) with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') (E.reg_not_bd P' hx)
  · obtain ⟨j, hj1, hj2, rfl⟩ := E.reg_Q P' hσ hlt hx hxQ
    have ha : E.AttEdge j p := ⟨by omega, hpL, hxp⟩
    refine ⟨j, p, ha, E.groupPiece_of_interior P' hσ hlt ⟨hj1, hj2⟩ ha, ?_⟩
    rw [E.anchors_of_sel P' hp]
    exact Finset.mem_singleton_self _
  · obtain ⟨hxs, hgp, k, y, hk, hyO⟩ := E.reg_L P' hσ hlt hx hxL
    refine ⟨k, y, hk, E.pc_groupPiece_congr P' hgp (E.sameGroup_of_OComp P' hxL hxs hyO), ?_⟩
    rw [E.anchors_eq_of_mem P' hyO, E.mem_anchors P' hxL hxs]
    exact ⟨hp, x, E.self_mem_OComp P' hxL hxs, hxp⟩
  · rcases E.IsX_adj hxX hxp with h | h
    · exact absurd hpL h.2.2.2
    · exact absurd h (E.Lset_not_Q hpL)

 
lemma pc_anc_sub {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {w0 : V}
    (g0 : E.GroupPiece P' σ w0) : E.Anc P' σ ⊆ E.anchors P' w0 := by
  intro p hp
  obtain ⟨k, w, -, g, hpw⟩ := E.anc_groupPiece P' hσ hlt hp
  rw [E.sameGroup_anchors P' (E.groupPiece_unique P' hσ hlt g0 g)]
  exact hpw

lemma anc_card (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) : (E.Anc P' σ).card ≤ 2 := by
  rcases (E.Anc P' σ).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · rw [h]
    simp
  obtain ⟨k0, w0, a0, g0, -⟩ := E.anc_groupPiece P' hσ hlt hp0
  exact (Finset.card_le_card (E.pc_anc_sub P' hσ hlt g0)).trans (E.anchors_card_le_two P' hC a0)

 
lemma anc_two_not_keep {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : (E.Anc P' σ).card = 2) {k0 : ℕ} (hk : σ < k0 ∧ k0 < E.nextSplit P' σ) :
    ¬ E.KeepOK P' k0 := by
  obtain ⟨p0, hp0⟩ : (E.Anc P' σ).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨k1, w0, a0, g0, -⟩ := E.anc_groupPiece P' hσ hlt hp0
  have hcard : 2 ≤ (E.anchors P' w0).card := by
    have := Finset.card_le_card (E.pc_anc_sub P' hσ hlt g0)
    omega
  intro hK
  exact hK k1 w0 a0 ((E.twoAnchor_iff P' a0.2.1).2 hcard)
    (E.strictIn_of_groupPiece P' hσ hlt g0 hk)

 
lemma pc_memT {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {k : ℕ} (h1 : σ ≤ k)
    (h2 : k ≤ E.nextSplit P' σ) :
    E.qi k ∈ E.Reg P' σ ∨ E.qi k = E.qi σ ∨ E.qi k = E.qi (E.nextSplit P' σ) := by
  rcases (show k = σ ∨ k = E.nextSplit P' σ ∨ (σ < k ∧ k < E.nextSplit P' σ) by omega)
    with e | e | h
  · exact Or.inr (Or.inl (by rw [e]))
  · exact Or.inr (Or.inr (by rw [e]))
  · exact Or.inl (E.Q_reg P' hσ hlt h)

 
lemma pc_walk {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    ∀ d k, k + d = E.nextSplit P' σ → σ ≤ k →
      E.D.Γ.ReachIn {y | y ∈ E.Reg P' σ ∨ y = E.qi σ ∨ y = E.qi (E.nextSplit P' σ)}
        (E.qi k) (E.qi (E.nextSplit P' σ)) := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  intro d
  induction d with
  | zero =>
    intro k e _
    rw [Nat.add_zero] at e
    rw [e]
    exact E.D.Γ.reachIn_refl _ _
  | succ d ih =>
    intro k e hk
    exact E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj (E.qi_adj (by omega)) (E.pc_memT P' hσ hlt hk (by omega))
        (E.pc_memT P' hσ hlt (by omega) (by omega)))
      (ih (k + 1) (by omega) (by omega))

 
lemma pc_exposed (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) {r : V} (hr : r ∈ E.Anc P' σ) :
    ∃ l, E.D.Γ.IsPathFT l E.D.ω r ∧
      ∀ x ∈ l, x ≠ r → x ∉ E.Reg P' σ ∧ x ∉ E.Anc P' σ ∧ x ∉ E.Q := by
  have hrsel : r ∈ P'.sel := ((E.pc_mem_anc P').1 hr).1
  obtain ⟨r', hrr', hr'⟩ : ∃ r', r ≠ r' ∧ ∀ x ∈ E.Anc P' σ, x ≠ r → x = r' := by
    by_cases hex : ∃ r' ∈ E.Anc P' σ, r' ≠ r
    · obtain ⟨r', hr'A, hr'r⟩ := hex
      refine ⟨r', Ne.symm hr'r, fun x hx hxr => ?_⟩
      by_contra hxr'
      have hsub : ({r, r', x} : Finset V) ⊆ E.Anc P' σ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with e | e | e <;> rw [e] <;> assumption
      have h3 : ({r, r', x} : Finset V).card = 3 :=
        Finset.card_eq_three.2 ⟨r, r', x, Ne.symm hr'r, Ne.symm hxr, Ne.symm hxr', rfl⟩
      have := Finset.card_le_card hsub
      have := E.anc_card P' hC hσ hlt
      omega
    · push_neg at hex
      exact ⟨E.D.ω, fun e => E.ω_not_mem_sel P' (e ▸ hrsel),
        fun x hx hxr => absurd (hex x hx) hxr⟩
  obtain ⟨i, l, hl, hlsel, hr'l⟩ := E.exists_route P' hrsel r' hrr'
  refine ⟨E.D.ω :: l.reverse,
    hl.reverse.cons (E.D.t_adj _)
      (fun h => E.ω_not_mem_sel P' (hlsel _ (List.mem_reverse.1 h))), ?_⟩
  intro x hx hxr
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨fun h => E.reg_not_bd P' h (E.pc_bd_ω P'),
      fun h => E.ω_not_mem_sel P' ((E.pc_mem_anc P').1 h).1, E.hQω⟩
  · have hxs := hlsel x (List.mem_reverse.1 hx)
    refine ⟨fun h => E.reg_not_bd P' h (E.pc_bd_sel P' hxs), fun h => ?_,
      fun h => E.Lset_not_Q (E.sel_sub_Lset P' hxs) h⟩
    have e := hr' x h hxr
    subst e
    exact hr'l (List.mem_reverse.1 hx)

 
lemma setup (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) :
    E.LocalSetup σ (E.nextSplit P' σ) (E.Reg P' σ) (E.Anc P' σ) := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  exact
  { lt := hσ'
    lt_len := hs'.1
    R_verts := fun x hx => E.mem_reg_verts P' hx
    ω_R := fun h => E.reg_not_bd P' h (E.pc_bd_ω P')
    R_Q := fun x hx hxQ => E.reg_Q P' hσ hlt hx hxQ
    Q_R := fun j h1 h2 => E.Q_reg P' hσ hlt ⟨h1, h2⟩
    ends_R := ⟨fun h => E.reg_not_bd P' h (E.pc_bd_split P' hσ),
      fun h => E.reg_not_bd P' h (E.pc_bd_split P' hs')⟩
    A_disj := fun x hx => by
      have hxs := ((E.pc_mem_anc P').1 hx).1
      exact ⟨fun h => E.reg_not_bd P' h (E.pc_bd_sel P' hxs),
        E.Lset_not_Q (E.sel_sub_Lset P' hxs), fun e => E.ω_not_mem_sel P' (e ▸ hxs)⟩
    A_card := E.anc_card P' hC hσ hlt
    A_adj := fun r hr => ((E.pc_mem_anc P').1 hr).2
    closed := fun x hx y h => E.reg_closed P' hσ hlt hx h
    conn := by
      intro x hx
      obtain ⟨s, hs, hsR, hr⟩ := E.pc_reach_reg P' hlt hx
      refine E.D.Γ.reachIn_trans
        (E.D.Γ.reachIn_symm (E.D.Γ.reachIn_mono (fun y hy => Or.inl hy) hr)) ?_
      rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨-, ⟨k, hk⟩, hgp⟩
      · exact E.pc_walk P' hσ hlt (E.nextSplit P' σ - j) j (by omega) hj1.le
      · obtain ⟨hb1, hb2⟩ :=
          E.attEdge_of_groupPiece P' hσ hlt hgp hk (E.sameGroup_refl P' hk.2.1)
        exact E.D.Γ.reachIn_trans
          (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm hk.2.2) (Or.inl hsR)
            (E.pc_memT P' hσ hlt hb1 hb2))
          (E.pc_walk P' hσ hlt (E.nextSplit P' σ - k) k (by omega) hb1)
    exposed := fun r hr => E.pc_exposed P' hC hσ hlt hr }

 

 
lemma Q_mem_some_reg {j : ℕ} (hj : j < E.Q.length) (hns : ¬ E.Split P' j) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.qi j ∈ E.Reg P' σ := by
  obtain ⟨σ, hσs, hσle, hgr⟩ : ∃ σ, E.Split P' σ ∧ σ ≤ j ∧
      ∀ k, σ < k → k ≤ j → ¬ E.Split P' k :=
    ⟨Nat.findGreatest (E.Split P') j, Nat.findGreatest_spec (Nat.zero_le j) (E.split_zero P'),
      Nat.findGreatest_le j, fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  have hσj : σ < j := lt_of_le_of_ne hσle (fun e => hns (by rw [← e]; exact hσs))
  have hjL : j ≠ E.Q.length - 1 := fun e => hns (by rw [e]; exact E.split_last P')
  have hlt : σ < E.Q.length - 1 := by omega
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hj' : j < E.nextSplit P' σ := by
    by_contra hc
    push_neg at hc
    exact hgr _ hσ' hc hs'
  exact ⟨σ, hσs, hlt, E.Q_reg P' hσs hlt ⟨hσj, hj'⟩⟩

 
lemma attEnd_mem_some_reg {k1 k2 : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hk : k1 < k2) (hw : w1 ∉ P'.sel) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ w1 ∈ E.Reg P' σ := by
  obtain ⟨σ, hσ, hlt, hgp⟩ := E.exists_groupPiece P' h1 h2 hg hk
  exact ⟨σ, hσ, hlt, E.pc_seed_reg P' hlt (Or.inr ⟨hw, ⟨k1, h1⟩, hgp⟩)⟩

 
lemma reg_reach {σ : ℕ} {x y : V} (hx : x ∈ E.Reg P' σ)
    (h : E.D.Γ.ReachIn {z | ¬ E.Bd P' z} x y) : y ∈ E.Reg P' σ := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact E.reg_step P' ih hab.1 hab.2.2

 

 
lemma reg_late {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hge : s1 ≤ σ) (hng : ¬ E.GroupPiece P' σ w1) {x : V}
    (hx : x ∈ E.Reg P' σ) :
    ∃ z, ((∃ j, s1 < j ∧ j < E.Q.length ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z)) ∧
      E.D.Γ.ReachIn {y | (∀ j ≤ s1, y ≠ E.qi j) ∧ y ∉ P'.sel ∧ y ≠ E.D.ω ∧
        ¬ E.SameGroup P' w1 y} z x := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hs1 := hf.1.1
  obtain ⟨s, hs, -, hr⟩ := E.pc_reach_reg P' hlt hx
  refine ⟨s, ?_, E.D.Γ.reachIn_mono ?_ hr⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
    · exact Or.inl ⟨j, by omega, by omega, rfl⟩
    · exact Or.inr ⟨k, hk, hsel,
        fun hg => hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))⟩
  · intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    refine ⟨fun j hj e => ?_, fun h => E.reg_not_bd P' hy (E.pc_bd_sel P' h),
      fun e => E.reg_not_bd P' hy (by rw [e]; exact E.pc_bd_ω P'), fun hg => ?_⟩
    · obtain ⟨j', hj'1, hj'2, e'⟩ := E.reg_Q P' hσ hlt hy (by rw [e]; exact E.qi_mem (by omega))
      have := E.qi_inj (by omega) (by omega) (e'.trans e)
      omega
    · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hy (E.sameGroup_mem_Lset P' hg).2
      exact hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))

 
lemma reg_early {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hle : E.nextSplit P' σ ≤ t1) (hng : ¬ E.GroupPiece P' σ w1)
    {x : V} (hx : x ∈ E.Reg P' σ) :
    ∃ z, ((∃ j, j < t1 ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z)) ∧
      E.D.Γ.ReachIn {y | (∀ j, t1 ≤ j → j < E.Q.length → y ≠ E.qi j) ∧ y ∉ P'.sel ∧
        y ≠ E.D.ω ∧ ¬ E.SameGroup P' w1 y} z x := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  obtain ⟨s, hs, -, hr⟩ := E.pc_reach_reg P' hlt hx
  refine ⟨s, ?_, E.D.Γ.reachIn_mono ?_ hr⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨k, hk, hsel,
        fun hg => hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))⟩
  · intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    refine ⟨fun j hj hjL e => ?_, fun h => E.reg_not_bd P' hy (E.pc_bd_sel P' h),
      fun e => E.reg_not_bd P' hy (by rw [e]; exact E.pc_bd_ω P'), fun hg => ?_⟩
    · obtain ⟨j', hj'1, hj'2, e'⟩ := E.reg_Q P' hσ hlt hy (by rw [e]; exact E.qi_mem hjL)
      have := E.qi_inj (by omega) hjL (e'.trans e)
      omega
    · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hy (E.sameGroup_mem_Lset P' hg).2
      exact hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))

 
lemma first_le_of_anc {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hA : (E.Anc P' σ).Nonempty) : s1 ≤ σ := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨_, _, _, ⟨⟨k1, w1', a1, -, l1⟩, -⟩, -⟩ := E.anc_groupPiece P' hσ hlt hp
  by_contra hc
  push_neg at hc
  exact hf.2.2 k1 w1' a1 (Nat.zero_le _) (Or.inl (by omega))

 
lemma le_last_of_anc {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hA : (E.Anc P' σ).Nonempty) : E.nextSplit P' σ ≤ t1 := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨_, _, _, ⟨-, ⟨k2, w2, a2, -, l2⟩⟩, -⟩ := E.anc_groupPiece P' hσ hlt hp
  by_contra hc
  push_neg at hc
  exact hl.2 k2 w2 a2 (Or.inl (by omega))

end ExtData

end GNW
end Source_DiscExtendPiece

section Source_PlanarThomasYu
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
theorem ty_step1 {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k : ℕ} (hi : 0 < i)
    (hij : i ≤ j) (hjk : j < k) (hk : k < n) :
    ∃ X : P.TYSet, X.u0 = u0 ∧ X.v0 = v0 ∧ X.n = n ∧ X.i = i ∧ X.j = j ∧
      UsesEdge X.T (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) ∧ X.Ex = ∅ := by
  have hn3 := hC.three_le
  set S : Finset V := (P.segList u0 v0 i j).toFinset with hSdef
  have hSmem : ∀ z, z ∈ S ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ P.faceSeq u0 v0 t = z := by
    intro z; rw [hSdef, List.mem_toFinset, P.mem_segList]
  have hnotS : ∀ t, t < n → (t < i ∨ j < t) → P.faceSeq u0 v0 t ∉ S := by
    intro t ht hti hS
    obtain ⟨s, hs1, hs2, hst⟩ := (hSmem _).1 hS
    have := hC.seq_inj (by omega) ht hst
    omega
  have hnotS' : ∀ t, j < t → t ≤ n → P.faceSeq u0 v0 t ∉ S := by
    intro t h1 h2
    rcases Nat.lt_or_ge t n with h | h
    · exact hnotS t h (Or.inr h1)
    · have : t = n := by omega
      subst this; rw [hC.seq_n]; exact hnotS 0 (by omega) (Or.inl hi)
  set D := P.tyDelD S with hD
  have hK : ∀ m, j + 1 ≤ m → m < n → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) :=
    fun m h1 h2 => ⟨hC.adj_seq m, hnotS' m (by omega) h2.le, hnotS' (m + 1) (by omega) (by omega)⟩
  have hfs : ∀ t, j + 1 + t ≤ n → (P.deleteVerts S).faceSeq (P.faceSeq u0 v0 (j + 1))
      (P.faceSeq u0 v0 (j + 1 + 1)) t = P.faceSeq u0 v0 (j + 1 + t) :=
    P.tyf_restrict_faceSeq_seg D u0 v0 hK
  have hds : ∀ t, j + 1 + t < n → (P.deleteVerts S).dartSeq (P.faceSeq u0 v0 (j + 1))
      (P.faceSeq u0 v0 (j + 1 + 1)) t =
        (P.faceSeq u0 v0 (j + 1 + t), P.faceSeq u0 v0 (j + 1 + t + 1)) :=
    P.tyf_restrict_dartSeq_seg D u0 v0 hK
  have h0 : (P.deleteVerts S).adj (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1)) :=
    hK (j + 1) le_rfl (by omega)
  have hx : (P.deleteVerts S).OnFace (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1))
      (P.faceSeq u0 v0 0) := by
    refine ⟨n - (j + 1), ?_⟩
    rw [hfs _ (by omega), show j + 1 + (n - (j + 1)) = n by omega, hC.seq_n]
  have hcj1 : P.faceSeq u0 v0 (j + 1) ∉ S := hnotS' _ (by omega) (by omega)
  have hy : P.faceSeq u0 v0 (j + 1) ∈ (P.deleteVerts S).verts :=
    Finset.mem_sdiff.2 ⟨hC.seq_mem _, hcj1⟩
  have hxy : P.faceSeq u0 v0 0 ≠ P.faceSeq u0 v0 (j + 1) :=
    hC.seq_ne (by omega) (by omega) (by omega)
  have hab : (P.deleteVerts S).DartOnFace (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1))
      (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) := by
    refine ⟨k - (j + 1), ?_⟩
    rw [hds _ (by omega), show j + 1 + (k - (j + 1)) = k by omega]
  have hseg := segList_isPathFT hC (a := j + 1) (b := n) (by omega) (by omega)
  have hpathG : (P.deleteVerts S).IsPathFT (P.segList u0 v0 (j + 1) n).reverse
      (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 (j + 1)) := by
    rw [P.deleteVerts_isPathFT_iff]
    refine ⟨?_, ?_⟩
    · have := hseg.reverse; rwa [hC.seq_n] at this
    · intro z hz
      rw [List.mem_reverse, P.mem_segList] at hz
      obtain ⟨t, h1, h2, rfl⟩ := hz
      exact hnotS' t (by omega) h2
  have huse : UsesEdge (P.segList u0 v0 (j + 1) n).reverse (P.faceSeq u0 v0 k)
      (P.faceSeq u0 v0 (k + 1)) :=
    (segList_usesEdge hC (by omega) (by omega)).reverse
  obtain ⟨T, hTp, hTe, hTt, hTc⟩ :=
    (P.deleteVerts S).ozeki_I' h0 hx hy ⟨0, rfl⟩ hxy hab ⟨_, hpathG, huse⟩
  obtain ⟨hT, hTS⟩ := (P.deleteVerts_isPathFT_iff S).1 hTp
  have hverts : (P.deleteVerts S).verts = P.verts \ S := rfl
  have hw' : ∀ w ∈ P.verts \ (S ∪ T.toFinset), w ∈ (P.deleteVerts S).verts \ T.toFinset := by
    intro w hw
    rw [hverts]
    simp only [Finset.mem_sdiff, Finset.mem_union] at hw ⊢
    tauto
  have hT1 : ∀ w ∈ P.verts \ (S ∪ T.toFinset), (P.att (S ∪ T.toFinset) w \ S).card ≤ 3 := by
    intro w hw
    have := hTt w (hw' w hw)
    rwa [P.tyf_deleteVerts_att] at this
  have hT2 : ∀ w ∈ P.verts \ (S ∪ T.toFinset),
      (∃ z ∈ P.comp (S ∪ T.toFinset) w, (∃ s ∈ S, P.adj z s) ∨
        (∃ t, j + 1 < t ∧ t < n ∧ z = P.faceSeq u0 v0 t)) →
      (P.att (S ∪ T.toFinset) w \ S).card ≤ 2 := by
    rintro w hw ⟨z, hz, hcase⟩
    rw [← P.tyf_deleteVerts_att]
    rcases ((P.deleteVerts S).att T.toFinset w).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, Finset.card_empty]; omega
    apply hTc w (hw' w hw)
    have hz' : z ∈ (P.deleteVerts S).comp T.toFinset w := by rw [P.tyf_deleteVerts_comp]; exact hz
    refine ⟨z, hz', ?_⟩
    show (P.deleteVerts S).OnFace _ _ z
    rcases hcase with ⟨s, hs, hzs⟩ | ⟨t, ht1, ht2, rfl⟩
    · obtain ⟨y, hy1, hy2, rfl⟩ := (hSmem s).1 hs
      have hzR := Finset.mem_sdiff.1 (P.comp_subset _ _ hz)
      have hzW : z ∈ D.W := Finset.mem_sdiff.2 ⟨hzR.1, fun h => hzR.2 (Finset.mem_union_left _ h)⟩
      obtain ⟨hpT, w1, hw1, hw1p⟩ := (P.deleteVerts S).mem_att.1 hp
      have hcompv : ∀ x ∈ (P.deleteVerts S).comp T.toFinset w, x ∈ (P.deleteVerts S).verts :=
        fun x hx => (Finset.mem_sdiff.1 ((P.deleteVerts S).comp_subset _ _ hx)).1
      have hr1 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts z w1 :=
        (P.deleteVerts S).reachIn_mono (fun x hx => hcompv x hx)
          ((P.deleteVerts S).reachIn_of_mem_comp hz' hw1)
      have hr2 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts w1 p :=
        (P.deleteVerts S).reachIn_of_adj hw1p (hcompv w1 hw1)
          ((P.deleteVerts S).adj_mem' hw1p)
      obtain ⟨T1, T2, -, -, hp2⟩ := hTp.exists_split (List.mem_toFinset.1 hpT)
      have hr3 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts p (P.faceSeq u0 v0 (j + 1)) :=
        hp2.reachIn (fun x hx => hp2.mem_verts hx)
      have hreach := (P.deleteVerts S).reachIn_trans hr1 ((P.deleteVerts S).reachIn_trans hr2 hr3)
      have hzT : z ≠ P.faceSeq u0 v0 (j + 1) := by
        intro h
        apply hzR.2
        rw [h]
        exact Finset.mem_union_right _ (List.mem_toFinset.2 hT.last_mem)
      have hdeg : ∃ w', D.K z w' := by
        unfold ReachIn at hreach
        rcases Relation.ReflTransGen.cases_head hreach with h | ⟨b, hb, -⟩
        · exact absurd h hzT
        · exact ⟨b, hb.1⟩
      have hm1 : P.Merged D u0 v0 (P.faceSeq u0 v0 (y - 1)) (P.faceSeq u0 v0 y) := by
        have h := P.merged_dartSeq D u0 v0 (y - 1)
        change P.Merged D u0 v0 (P.faceSeq u0 v0 (y - 1)) (P.faceSeq u0 v0 (y - 1 + 1)) at h
        rwa [show y - 1 + 1 = y by omega] at h
      have hm2 := P.tyf_merged_around D hm1 (fun h => (Finset.mem_sdiff.1 h).2 hs) hC.1 (P.adj_symm hzs)
      exact P.merged_onFace D hC.1 (hK (j + 1) le_rfl (by omega))
        (P.merged_dartSeq D u0 v0 (j + 1)) hm2 hzW hdeg ((P.deleteVerts S).reachIn_symm hreach)
    · refine ⟨t - (j + 1), ?_⟩
      rw [hfs _ (by omega)]
      congr 1; omega
  exact ⟨⟨u0, v0, n, i, j, T, hC, hi, hij, by omega, hT, hTS, hT1, hT2, ∅⟩, rfl, rfl, rfl, rfl,
    rfl, hTe, rfl⟩

 


theorem thomasYu_2_6 (h2 : P.TwoConnected) {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    {i j k : ℕ} (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n) :
    ∃ l, P.IsPathFT l u0 (P.faceSeq u0 v0 i) ∧
      UsesEdge l (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 (j + 1)) ∧
      UsesEdge l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) ∧
      P.IsTutte l.toFinset ∧ P.Controls l.toFinset (P.faceSeg u0 v0 i n) := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
  · have hn3 := hC.three_le
    have hseg := segList_isPathFT hC (a := i) (b := n) (by omega) (by omega)
    have hp : P.IsPathFT (P.segList u0 v0 i n).reverse u0 (P.faceSeq u0 v0 i) := by
      have h := hseg.reverse
      rw [hC.seq_n] at h
      exact h
    have hu : UsesEdge (P.segList u0 v0 i n).reverse (P.faceSeq u0 v0 j)
        (P.faceSeq u0 v0 (j + 1)) :=
      (segList_usesEdge hC (by omega) (by omega)).reverse
    obtain ⟨l, hl, hle, hlt, hlc⟩ := P.ozeki_I' hC.1 ⟨0, rfl⟩ (hC.seq_mem i) ⟨i, rfl⟩
      (hC.seq_ne_zero hi (by omega)).symm ⟨j, rfl⟩ ⟨_, hp, hu⟩
    refine ⟨l, hl, hle, hle, hlt, hlc.mono ?_⟩
    rintro z ⟨t, -, -, rfl⟩
    exact ⟨t, rfl⟩
  · obtain ⟨X, rfl, rfl, rfl, rfl, rfl, hTf, hEx⟩ := P.ty_step1 hC hi hij hjk' hk
    have hJ : X.GrpOK := by
      intro m hm him hg
      refine X.grp_path_exists hm him hg ⟨?_, ?_⟩ ?_
      · intro u0 v0 z₁ z₂ i j h0 hij hseg hz₁ hz₂ hq₁ hq₂
        exact ozeki_IIb' _ h0 hij hseg hz₁ hz₂ hq₁ hq₂
      · intro u0 v0 x y h0 hx hy hyf hxy hr
        exact ozeki_I0' _ h0 hx hy hyf hxy hr
      · intro z _ hz; rw [hEx] at hz; exact absurd hz (Set.notMem_empty z)
    obtain ⟨ht, hc⟩ := X.fin_tutte_controls hJ
    exact ⟨X.L, X.L_path hJ, X.L_usesEdge hJ, hTf.append_right _, ht, hc⟩

 
theorem thomasYu_2_7 (h2 : P.TwoConnected) {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    {j₁ j₂ j₃ : ℕ} (h₁ : j₁ < n) (h₂ : j₂ < n) (h₃ : j₃ < n) :
    ∃ l, P.IsCycle l ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₂) (P.faceSeq u0 v0 (j₂ + 1)) ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₃) (P.faceSeq u0 v0 (j₃ + 1)) ∧
      P.IsTutte l.toFinset ∧ P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  have hn3 := hC.three_le
  have hC' := hC.shift j₁
  
  have rel : ∀ s, s < n → ∃ r, r < n ∧
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r = P.faceSeq u0 v0 s ∧
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1) =
        P.faceSeq u0 v0 (s + 1) ∧ (r = 0 → s = j₁) := by
    intro s hs
    rcases Nat.lt_or_ge s j₁ with h | h
    · refine ⟨s + n - j₁, by omega, ?_, ?_, fun h0 => by omega⟩
      · rw [tyf_faceSeq_shift, show j₁ + (s + n - j₁) = s + n by omega, hC.seq_add_n]
      · rw [tyf_faceSeq_shift, show j₁ + (s + n - j₁ + 1) = (s + 1) + n by omega, hC.seq_add_n]
    · refine ⟨s - j₁, by omega, ?_, ?_, fun h0 => by omega⟩
      · rw [tyf_faceSeq_shift]; congr 1; omega
      · rw [tyf_faceSeq_shift]; congr 1; omega
  obtain ⟨r₂, hr₂, hc₂, hc₂', hz₂⟩ := rel j₂ h₂
  obtain ⟨r₃, hr₃, hc₃, hc₃', hz₃⟩ := rel j₃ h₃
  set s₂ := if r₂ = 0 then 1 else r₂ with hs₂
  set s₃ := if r₃ = 0 then 1 else r₃ with hs₃
  have hs₂1 : 1 ≤ s₂ ∧ s₂ < n := by rw [hs₂]; split_ifs <;> omega
  have hs₃1 : 1 ≤ s₃ ∧ s₃ < n := by rw [hs₃]; split_ifs <;> omega
  obtain ⟨l, hl, hl1, hl2, hlt, hlc⟩ := thomasYu_2_6 P h2 hC' (i := 1) (j := min s₂ s₃)
    (k := max s₂ s₃) one_pos (by omega) (by omega) (by omega)
  
  have huse : ∀ s, (s = s₂ ∨ s = s₃) → UsesEdge l
      (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) s)
      (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (s + 1)) := by
    rintro s (rfl | rfl)
    · rcases le_total s₂ s₃ with h | h
      · rw [min_eq_left h] at hl1; exact hl1
      · rw [max_eq_left h] at hl2; exact hl2
    · rcases le_total s₂ s₃ with h | h
      · rw [max_eq_right h] at hl2; exact hl2
      · rw [min_eq_right h] at hl1; exact hl1
  
  have hhead : l.head? = some (P.faceSeq u0 v0 j₁) := hl.2.1
  have hlast : l.getLast? = some (P.faceSeq u0 v0 (j₁ + 1)) := hl.2.2
  have hne : P.faceSeq u0 v0 j₁ ≠ P.faceSeq u0 v0 (j₁ + 1) := by
    have := hC'.seq_ne_zero (s := 1) one_pos (by omega)
    exact fun h => this h.symm
  have hlen2 := hl.two_le_length hne
  have hlen : 3 ≤ l.length := by
    by_contra hlt3
    have hl2' : l.length = 2 := by omega
    have hu := huse s₂ (Or.inl rfl)
    obtain ⟨x, y, rfl⟩ : ∃ x y, l = [x, y] := by
      match l, hl2' with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have e0 : P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) 0 = P.faceSeq u0 v0 j₁ :=
      rfl
    have e1 : P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) 1 =
        P.faceSeq u0 v0 (j₁ + 1) := rfl
    rcases hu with h | h
    · have h' := h.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at h'
      rw [← e0] at h'
      have := hC'.seq_inj (by omega) (by omega) h'.1
      omega
    · have h' := h.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at h'
      rw [← e0, ← e1] at h'
      have a1 := h'.2
      have a2 := h'.1
      have hs1 : s₂ = 1 := hC'.seq_inj (by omega) (by omega) a1
      rw [hs1] at a2
      have := hC'.seq_inj (by omega) (by omega) a2
      omega
  have hcyc : P.IsCycle l :=
    ⟨hl.1, hlen, _, _, hhead, hlast, P.adj_symm (hC.adj_seq j₁)⟩
  
  have hcu1 : CycleUsesEdge l (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) :=
    Or.inr (Or.inl ⟨hhead, hlast⟩)
  have hcuk : ∀ s r, r < n →
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r = P.faceSeq u0 v0 s →
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1) =
        P.faceSeq u0 v0 (s + 1) → (r = 0 → s = j₁) →
      (r = 0 ∨ UsesEdge l (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r)
        (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1))) →
      CycleUsesEdge l (P.faceSeq u0 v0 s) (P.faceSeq u0 v0 (s + 1)) := by
    intro s r _ hc hc' hz h
    rcases h with h | h
    · rw [hz h]; exact hcu1
    · rw [← hc, ← hc']; exact Or.inl h
  have hcu2 := hcuk j₂ r₂ hr₂ hc₂ hc₂' hz₂ (by
    by_cases h : r₂ = 0
    · exact Or.inl h
    · right; have e : s₂ = r₂ := by rw [hs₂, if_neg h]
      rw [← e]; exact huse s₂ (Or.inl rfl))
  have hcu3 := hcuk j₃ r₃ hr₃ hc₃ hc₃' hz₃ (by
    by_cases h : r₃ = 0
    · exact Or.inl h
    · right; have e : s₃ = r₃ := by rw [hs₃, if_neg h]
      rw [← e]; exact huse s₃ (Or.inr rfl))
  refine ⟨l, hcyc, hcu1, hcu2, hcu3, hlt, hlc.mono ?_⟩
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (hC.onFace_iff z).1 hz
  obtain ⟨r, hr, hcr, -, -⟩ := rel s hs
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · refine ⟨n, by omega, le_rfl, ?_⟩
    rw [hC'.seq_n, ← hcr, h0]
  · exact ⟨r, hpos, hr.le, hcr⟩

end PGraph

end GNW
end Source_PlanarThomasYu
