import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part052
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part058
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part071
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part078
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part079
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part081
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part082
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscL2Main
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 

lemma direct_val (k : ℕ) (x : Fin (2 * k)) : ((Pairing.direct k).π x : ℕ) = 2 * k - 1 - x := rfl

lemma parP_val (j : ℕ) (x : Fin (2 * j + 2 + 2)) :
    ((parP j).π x : ℕ) = if (x : ℕ) < 2 * j + 2 then 2 * j + 1 - x
      else if (x : ℕ) = 2 * j + 2 then 2 * j + 3 else 2 * j + 2 := by
  have hx := x.isLt
  simp only [parP, Pairing.extendLast]
  by_cases h1 : (x : ℕ) < 2 * (j + 1)
  · rw [dif_pos h1, if_pos (by omega)]
    simp only [Fin.coe_castLE]
    show 2 * (j + 1) - 1 - (x : ℕ) = _
    omega
  · rw [dif_neg h1]
    by_cases h2 : (x : ℕ) = 2 * (j + 1)
    · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]
      show 2 * (j + 1) + 1 = _
      omega
    · rw [if_neg h2, if_neg (by omega), if_neg (by omega)]
      show 2 * (j + 1) = _
      omega

lemma rot1_val {n : ℕ} (h : 1 < n) (x : Fin n) :
    ((finRotate n ^ ((⟨1, h⟩ : Fin n) : ℕ)) x : ℕ) = (x + 1) % n :=
  Pairing.val_rot 1 x

 
lemma parP_rot1 (j : ℕ) (i : Fin (2 * (j + 1) + 2)) :
    (finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)) ((parP j).π i) =
      (Pairing.direct (j + 2)).π
        ((finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)) i) := by
  apply Fin.ext
  rw [rot1_val, direct_val, rot1_val, parP_val]
  have hi := i.isLt
  split_ifs with h1 h2
  · rw [Nat.mod_eq_of_lt (show 2 * j + 1 - (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega),
      Nat.mod_eq_of_lt (show (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega)]
    omega
  · rw [show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (show (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega)]
    omega
  · rw [show (i : ℕ) + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (show 2 * j + 2 + 1 < 2 * (j + 1) + 2 by omega)]
    omega

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

 
def L2Step (V : Type*) (j : ℕ) : Prop :=
  ∀ (K : PDisc V (2 * j + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * j + 2)),
    K.NoFree → OuterSpec K Pd E →
    ∀ (Lp : K.Linkage (parP j)), OuterSide K Pd E (Lp.path ⟨2 * j + 2, by omega⟩) →
    ∀ (A : ℕ → List V) (z : V), AFam j K A z →
    ∀ (v : Option V), (∀ x ∈ v, Marker K Pd E z x) →
    ∃ L : K.Linkage (parP j), L.IsTutte ∧ L.Ctrl ⟨2 * j + 2, by omega⟩ ∧ L.Ctrl (tIdx j) ∧
      ∀ x ∈ v, x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1

lemma Linkage.mem_sel_of_mem {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {x : V}
    {i : Fin n} (h : x ∈ L.path i) : x ∈ L.sel :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, List.mem_toFinset.2 h⟩

lemma Linkage.not_mem_path_of_not_sel {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)
    {x : V} (h : x ∉ L.sel) (i : Fin n) : x ∉ L.path i := fun hx => h (L.mem_sel_of_mem hx)

 
lemma sep_of_first_path (j : ℕ) (E : ExtData V (2 * (j + 1) + 2))
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (c : ℕ) (hc : c < 2 * j + 3) :
    ∀ x ∈ E.D.seg ⟨c, by omega⟩, x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨2 * (j + 1) + 2, by omega⟩) := by
  intro x hx hxs hr
  have hP0 := P'.isPath ⟨0, by omega⟩
  have hP0' : E.D.Γ.IsPathFT (P'.path ⟨0, by omega⟩) (E.D.t ⟨0, by omega⟩)
      (E.D.t ⟨2 * j + 3, by omega⟩) := by
    have h1 := PGraph.IsPathFT.of_restrict hP0
    have e : E.old.t ((Pairing.direct (j + 2)).π ⟨0, by omega⟩) = E.D.t ⟨2 * j + 3, by omega⟩ := by
      show E.D.t (Fin.castLE _ _) = _
      congr 1
      all_goals first | rfl | (apply Fin.ext; simp only [Fin.coe_castLE, direct_val] <;> omega)
    rw [e] at h1
    exact h1
  have hω : E.D.ω ∉ P'.path ⟨0, by omega⟩ := P'.avoid _
  have hyP : E.D.t ⟨2 * (j + 1) + 2, by omega⟩ ∉ P'.path ⟨0, by omega⟩ := by
    intro h
    have hW : E.D.t ⟨2 * (j + 1) + 2, by omega⟩ ∈ E.W := (P'.isPath _).mem_verts h
    have := (E.t_mem_W _).1 hW
    simp at this
  refine seg_separate E.D (a := ⟨0, by omega⟩) (c := ⟨2 * j + 3, by omega⟩)
    (Fin.mk_lt_mk.2 (by omega)) hP0' hω (j := ⟨c, by omega⟩) (j' := ⟨2 * (j + 1) + 2, by omega⟩)
    ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl (Fin.mk_le_mk.2 (by omega)))
    hx (E.D.t_mem_seg _) (P'.not_mem_path_of_not_sel hxs _) hyP ?_
  refine PGraph.reachIn_mono _ ?_ hr
  intro y hy
  exact ⟨hy.1, hy.2.1, fun h => hy.2.2 (P'.mem_sel_of_mem h)⟩

 

lemma step_tail (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (hT : P'.IsTutte)
    (hC : P'.Ctrl ⟨2 * j + 3, by omega⟩) (hCT : P'.Ctrl ⟨j, by omega⟩)
    (keep : Option ℕ) (hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0) :
    ∃ L : K.Linkage (parP (j + 1)), L.IsTutte ∧ L.Ctrl ⟨2 * (j + 1) + 2, by omega⟩ ∧
      L.Ctrl (tIdx (j + 1)) ∧
      ∀ k0 ∈ keep, ∀ x, PosOf K Pd E x k0 → x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1 := by
  have hC' : P'.Ctrl ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    have e : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e]; exact hC
  obtain ⟨L, hsame, hnew, hLT, hLC, hLkeep, -, -⟩ :=
    E.extend P' hT hC' keep hkeep False False (fun h => h.elim) (fun h => h.elim)
      (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  have hLCT : L.Ctrl (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2))) :=
    (GNW.PDisc.ctrl_far E) P' L hsame hnew ⟨j, by omega⟩ (by simp; omega) hCT
      (sep_of_first_path j E P' j (by omega))
  obtain ⟨L', -, -, hTut, hctrl, hmark⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, hctrl _ hLC, ?_, ?_⟩
  · have e : tIdx (j + 1) = Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2)) := by
      apply Fin.ext; simp [tIdx]
    rw [e]; exact hctrl _ hLCT
  · intro k0 hk0 x hx
    exact hmark x k0 hx (L.mem_sel_of_mem (hLkeep k0 hk0))

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

lemma aSrc_succ {j l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j + 1) :
    (aSrc j l + 1) % (2 * (j + 1) + 2) = aSrc (j + 1) l := by
  unfold aSrc
  rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma aTgt_succ {j l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j + 1) :
    (aTgt j l + 1) % (2 * (j + 1) + 2) = aTgt (j + 1) l := by
  unfold aTgt
  by_cases hl : l ≤ j
  · rw [if_pos hl, if_pos (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg hl, if_pos (by omega), show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self]
    omega

section rot

variable (j : ℕ) (E : ExtData V (2 * (j + 1) + 2))

 
abbrev r1 : Equiv.Perm (Fin (2 * (j + 1) + 2)) :=
  finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)

lemma r1_val (x : Fin (2 * (j + 1) + 2)) : (r1 j x : ℕ) = (x + 1) % (2 * (j + 1) + 2) :=
  rot1_val (by omega) x

lemma r1_symm_eq {x y : Fin (2 * (j + 1) + 2)} (h : ((y : ℕ) + 1) % (2 * (j + 1) + 2) = x) :
    (r1 j).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [r1_val]; exact h.symm

 
lemma rotOld_t {K : PDisc V (2 * (j + 1) + 2 + 2)} (hEt : E.D.t = K.t) (x : ℕ)
    (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2)
    (e : (x + 1) % (2 * (j + 1) + 2) = b) :
    (E.old.rotate ⟨1, by omega⟩).t ⟨x, hx⟩ = K.t ⟨b, hb⟩ := by
  show E.D.t (Fin.castLE _ (r1 j ⟨x, hx⟩)) = K.t ⟨b, hb⟩
  rw [hEt]; congr 1; apply Fin.ext; simp only [Fin.coe_castLE]; rw [r1_val]; exact e

lemma rotOld_seg (x : ℕ) (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2)
    (e : (x + 1) % (2 * (j + 1) + 2) = b) :
    (E.old.rotate ⟨1, by omega⟩).seg ⟨x, hx⟩ = E.old.seg ⟨b, hb⟩ := by
  show E.old.seg (r1 j ⟨x, hx⟩) = _
  congr 1; apply Fin.ext; rw [r1_val]; exact e

 
noncomputable def rotFwd (P0 : E.old.Linkage (Pairing.direct (j + 2))) :
    (E.old.rotate ⟨1, by omega⟩).Linkage (parP j) :=
  P0.relabel rfl rfl (r1 j) (fun _ => rfl) (parP_rot1 j)

lemma rotFwd_path (P0 : E.old.Linkage (Pairing.direct (j + 2))) (i : Fin (2 * (j + 1) + 2)) :
    (rotFwd j E P0).path i = P0.path (r1 j i) := rfl

 
lemma rotBack (L' : (E.old.rotate ⟨1, by omega⟩).Linkage (parP j)) (hT : L'.IsTutte)
    (hC : L'.Ctrl ⟨2 * j + 2, by omega⟩) (hCT : L'.Ctrl (tIdx j)) :
    ∃ P' : E.old.Linkage (Pairing.direct (j + 2)), P'.IsTutte ∧ P'.Ctrl ⟨2 * j + 3, by omega⟩ ∧
      P'.Ctrl ⟨j, by omega⟩ ∧ P'.sel = L'.sel ∧ P'.S = L'.S := by
  have ht : ∀ i, E.old.t i = (E.old.rotate ⟨1, by omega⟩).t ((r1 j).symm i) := by
    intro i
    show E.old.t i = E.old.t ((r1 j) ((r1 j).symm i))
    rw [Equiv.apply_symm_apply]
  have hP : ∀ i, (r1 j).symm ((Pairing.direct (j + 2)).π i) = (parP j).π ((r1 j).symm i) := by
    intro i
    rw [Equiv.symm_apply_eq, parP_rot1, Equiv.apply_symm_apply]
  refine ⟨L'.relabel (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) rfl rfl (r1 j).symm ht hP,
    (L'.relabel_isTutte _ _ _ _ _).2 hT, ?_, ?_, L'.relabel_sel _ _ _ _ _, L'.relabel_S _ _ _ _ _⟩
  · refine (Linkage.relabel_ctrl (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) L' rfl rfl (r1 j).symm ht hP ⟨2 * j + 3, by omega⟩).2 ?_
    rw [r1_symm_eq j (y := ⟨2 * j + 2, by omega⟩) (by
      show (2 * j + 2 + 1) % (2 * (j + 1) + 2) = 2 * j + 3
      rw [Nat.mod_eq_of_lt (by omega)])]
    exact hC
  · refine (Linkage.relabel_ctrl (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) L' rfl rfl (r1 j).symm ht hP ⟨j, by omega⟩).2 ?_
    by_cases hj : j = 0
    · subst hj
      rw [r1_symm_eq 0 (y := ⟨3, by omega⟩) (by show (3 + 1) % 4 = 0; rfl)]
      exact hCT
    · rw [r1_symm_eq j (y := ⟨j - 1, by omega⟩) (by
        show (j - 1 + 1) % (2 * (j + 1) + 2) = j
        rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      have e : tIdx j = ⟨j - 1, by omega⟩ := by unfold tIdx; rw [if_neg hj]
      rw [← e]; exact hCT

end rot

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

lemma Linkage.ctrl_cast {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {i i' : Fin n}
    (h : (i : ℕ) = i') (hc : L.Ctrl i) : L.Ctrl i' := by
  obtain rfl : i = i' := Fin.ext h
  exact hc

 
lemma nextFam (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V)
    (hA : AFam (j + 1) K A z) :
    ∃ A'' z'', A'' <+: A (j + 2) ∧ E.old.Γ.IsPathFT A'' (K.t ⟨2 * j + 2, by omega⟩) z'' ∧
      z'' ∈ E.old.seg ⟨2 * j + 3, by omega⟩ ∧
      (∀ x ∈ A'', x ∈ E.old.seg ⟨2 * j + 3, by omega⟩ → x = z'') ∧
      AFam j (E.old.rotate ⟨1, by omega⟩) (fun l => if l = j + 2 then A'' else A l) z'' := by
  have hAj2 : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := hA.full (j + 2) (by omega) (by omega)
    have e1 : (⟨aSrc (j + 1) (j + 2), aSrc_lt (by omega)⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * j + 2, by omega⟩ := Fin.ext (by show aSrc (j + 1) (j + 2) = 2 * j + 2; unfold aSrc; omega)
    have e2 : (⟨aTgt (j + 1) (j + 2), aTgt_lt _ _⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * (j + 1) + 2 + 1, by omega⟩ := Fin.ext (by
          show aTgt (j + 1) (j + 2) = 2 * (j + 1) + 2 + 1
          unfold aTgt; split_ifs <;> omega)
    rw [e1, e2] at h; exact h
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht''⟩ :=
    hO.tightPrefix (a := ⟨2 * j + 2, by omega⟩) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
      (hA.avoid (j + 2) (by omega) (by omega))
  have eseg : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * j + 3; omega)
  rw [eseg] at hz''seg ht''
  refine ⟨A'', z'', hpre, hA''p, hz''seg, ht'', ?_⟩
  have hAold : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 1), E.old.Γ.IsPathFT (A l)
      (K.t ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩) (K.t ⟨aTgt (j + 1) l, aTgt_lt _ _⟩) :=
    fun l h1 h2 =>
      (hO.toOld_of_sep (a := ⟨2 * j + 2, by omega⟩) (s := ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩)
        (Fin.mk_lt_mk.2 (by unfold aSrc; omega)) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
        (hA.avoid _ (by omega) (by omega)) (hA.full l h1 (by omega)) (hA.avoid l h1 (by omega))
        (hA.disj (j + 2) l (by omega) (by omega) h1 (by omega) (by omega))).2
  have hseg1 : (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ = E.old.seg ⟨2 * j + 3, by omega⟩ :=
    rotOld_seg j E (2 * j + 2) _ (2 * j + 3) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l h1 h2
    have hl : l ≠ j + 2 := by omega
    simp only [hl, ↓reduceIte]
    rw [rotOld_t j E hO.ht (aSrc j l) _ (aSrc (j + 1) l) (aSrc_lt (by omega)) (aSrc_succ h1 h2),
      rotOld_t j E hO.ht (aTgt j l) _ (aTgt (j + 1) l) (aTgt_lt _ _) (aTgt_succ h1 h2)]
    exact hAold l h1 h2
  · simp only [↓reduceIte]
    rw [rotOld_t j E hO.ht (2 * j + 1) _ (2 * j + 2) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])]
    exact hA''p
  · rw [hseg1]; exact hz''seg
  · intro x hx hxs
    simp only [↓reduceIte] at hx
    rw [hseg1] at hxs
    exact ht'' x hx hxs
  · intro l h1 h2
    by_cases hl : l = j + 2
    · simp only [hl, ↓reduceIte]
      show E.D.ω ∉ A''
      rw [hO.hω]
      exact fun h => hA.avoid (j + 2) (by omega) (by omega) (hpre.subset h)
    · simp only [hl, ↓reduceIte]
      show E.D.ω ∉ A l
      rw [hO.hω]
      exact hA.avoid l h1 (by omega)
  · intro l l' h1 h2 h1' h2' hll'
    by_cases hl : l = j + 2 <;> by_cases hl' : l' = j + 2
    · exact absurd (hl.trans hl'.symm) hll'
    · simp only [hl, hl', ↓reduceIte]
      have hd := hA.disj (j + 2) l' (by omega) (by omega) h1' (by omega) (by omega)
      exact fun x hx1 hx2 => hd (hpre.subset hx1) hx2
    · simp only [hl, hl', ↓reduceIte]
      have hd := hA.disj l (j + 2) h1 (by omega) (by omega) (by omega) (by omega)
      exact fun x hx1 hx2 => hd hx1 (hpre.subset hx2)
    · simp only [hl, hl', ↓reduceIte]
      exact hA.disj l l' h1 (by omega) h1' (by omega) hll'

 
theorem l2step_succ (j : ℕ) (ih : L2Step V j) : L2Step V (j + 1) := by
  intro K Pd E hfree hO Lp hside A z hA v hv
  have hK'free : (E.old.rotate ⟨1, by omega⟩).NoFree := noFree_rotate _ _ (GNW.PDisc.noFree_old E)
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct (j + 2)) Lp hside
  have hπ : (parP j).π ⟨2 * j + 2, by omega⟩ = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT ((rotFwd j E P0).path ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 + 1, by omega⟩) := by
    have h := (rotFwd j E P0).isPath ⟨2 * j + 2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd', E', hO', hside'⟩ := outerPath' (m := 2 * j + 2) (by omega)
    (E.old.rotate ⟨1, by omega⟩) hK'free hW ((rotFwd j E P0).avoid _)
    (fun i hi => (rotFwd j E P0).leaf_avoid_t (π' := Pairing.direct (j + 1)) i hi)
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht'', hA'⟩ := nextFam j K Pd E hO A z hA
  rcases v with _ | x
  · obtain ⟨L', hT', hC', hCT', -⟩ :=
      ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' none (by simp)
    obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
    obtain ⟨L, h1, h2, h3, -⟩ := step_tail j K Pd E hfree hO P' hPT hPC hPCT none (by simp)
    exact ⟨L, h1, h2, h3, by simp⟩
  · obtain ⟨k0, iz, hiz, hz, hk0, hpos⟩ := hv x rfl
    by_cases hF : ∃ ku u, E.First k0 ku u
    · obtain ⟨ku, u, hFu⟩ := hF
      have hmk := marker_transfer j K Pd E hfree hO A z hA hiz hz hk0 hFu Pd' E' hO' A'' z''
        hpre hA''p hz''seg ht''
      obtain ⟨L', hT', hC', hCT', hu⟩ :=
        ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' (some u) (by simpa using hmk)
      obtain ⟨P', hPT, hPC, hPCT, hsel, hS⟩ := rotBack j E L' hT' hC' hCT'
      have hkeep : k0 < E.Q.length ∧ E.KeepOK P' k0 := by
        refine ⟨hpos.1, E.keepOK_of_first P' hPT (P'.ctrl_cast (by simp; omega) hPC) k0 hpos.1 ?_⟩
        intro k w hw
        obtain ⟨-, rfl⟩ := E.first_unique' hw hFu
        rintro ⟨hns, hcard⟩
        rcases hu w rfl with h | h
        · exact hns (hsel ▸ h)
        · have h' : (E.old.Γ.att L'.S w).card ≤ 1 := h
          rw [hS] at hcard
          omega
      obtain ⟨L, h1, h2, h3, h4⟩ :=
        step_tail j K Pd E hfree hO P' hPT hPC hPCT (some k0) (by simpa using hkeep)
      refine ⟨L, h1, h2, h3, ?_⟩
      intro y hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact h4 k0 rfl _ hpos
    · obtain ⟨L', hT', hC', hCT', -⟩ :=
        ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' none (by simp)
      obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
      have hkeep : k0 < E.Q.length ∧ E.KeepOK P' k0 :=
        ⟨hpos.1, E.keepOK_of_first P' hPT (P'.ctrl_cast (by simp; omega) hPC) k0 hpos.1
          (fun k w hw => absurd ⟨k, w, hw⟩ hF)⟩
      obtain ⟨L, h1, h2, h3, h4⟩ :=
        step_tail j K Pd E hfree hO P' hPT hPC hPCT (some k0) (by simpa using hkeep)
      refine ⟨L, h1, h2, h3, ?_⟩
      intro y hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact h4 k0 rfl _ hpos

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

 
lemma reachOff_of_oldPath {m : ℕ} (E : ExtData V m) {l : List V} {x y : V}
    (hl : E.old.Γ.IsPathFT l x y) (hω : E.D.ω ∉ l) : E.D.ReachOff {z | z ∈ E.Q} x y := by
  refine (PGraph.IsPathFT.of_restrict hl).reachIn ?_
  intro w hw
  have hW : w ∈ E.W := hl.mem_verts hw
  have hwω : w ≠ E.D.ω := fun h => hω (h ▸ hw)
  rcases Finset.mem_insert.1 hW with h | h
  · exact absurd h hwω
  · have h' := Finset.mem_filter.1 h
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩

lemma fin2_one : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl

 

lemma base_tail (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    (P0 : E.old.Linkage (Pairing.direct 1)) (keep : Option ℕ)
    (hkm : ∀ k0 ∈ keep, ∃ iz, iz < E.Q.length ∧ E.qi iz = z ∧ k0 ≤ iz ∧ k0 < E.Q.length) :
    ∃ L : K.Linkage (parP 0), L.IsTutte ∧ L.Ctrl ⟨2 * 0 + 2, by omega⟩ ∧ L.Ctrl (tIdx 0) ∧
      ∀ k0 ∈ keep, ∀ x, PosOf K Pd E x k0 → x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1 := by
  have hseg1 : ∀ k w, E.AttEdge k w → w ∈ E.old.seg 1 := fun k w h => (GNW.PDisc.attEdge_mem_oldSeg E) h
  have ht0 : E.old.t 0 ∈ E.old.seg 1 := by
    have h := E.old.t_succ_mem_seg 1
    have e : finRotate 2 (1 : Fin 2) = 0 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rw [e] at h; exact h
  obtain ⟨u1, hu1, hu1F⟩ : ∃ u1 ∈ E.old.seg 1, ∀ k0 ∈ keep, ∀ ku u, E.First k0 ku u → u = u1 := by
    rcases keep with _ | k0
    · exact ⟨E.old.t 0, ht0, by simp⟩
    · by_cases h : ∃ ku u, E.First k0 ku u
      · obtain ⟨ku, u, hu⟩ := h
        refine ⟨u, hseg1 _ _ hu.1, fun k0' hk0' ku' u' hu' => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hk0'
        subst hk0'
        exact (E.first_unique' hu' hu).2
      · refine ⟨E.old.t 0, ht0, fun k0' hk0' ku u hu => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hk0'
        subst hk0'
        exact absurd ⟨ku, u, hu⟩ h
  obtain ⟨w', hw', hw'L⟩ : ∃ w' ∈ E.old.seg 1, ∀ kL w, E.Last kL w → w = w' := by
    by_cases h : ∃ kL w, E.Last kL w
    · obtain ⟨kL, w, hw⟩ := h
      exact ⟨w, hseg1 _ _ hw.1, fun kL' w'' hw'' => (E.last_unique hw'' hw).2⟩
    · exact ⟨E.old.t 0, ht0, fun kL w hw => absurd ⟨kL, w, hw⟩ h⟩
  obtain ⟨P', hPT, hPC, hst1, hst2⟩ :=
    E.old.base2 (π := Pairing.direct 1) (Fin.ext rfl) P0 u1 w' hu1 hw'
  have hstat : ∀ x, (x ∈ P'.sel ∨ (E.old.Γ.att P'.S x).card ≤ 1) → ¬ E.TwoAnchor P' x :=
    fun x h ⟨h1, h2⟩ => h.elim h1 (by omega)
  have hC1 : P'.Ctrl ⟨2 * 0 + 2 - 1, by omega⟩ := hPC
  have hkeep' : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0 := by
    intro k0 hk0
    obtain ⟨iz, -, -, -, hlt⟩ := hkm k0 hk0
    refine ⟨hlt, E.keepOK_of_first P' hPT hC1 k0 hlt ?_⟩
    intro k w hw
    rw [hu1F k0 hk0 k w hw]
    exact hstat _ hst1
  have hconn : E.D.Γ.ConnOn (E.Lset : Set V) := by
    apply E.connOn_of_reach
    intro s hs
    have hs' : (s : ℕ) = 0 ∨ (s : ℕ) = 1 := by omega
    rcases hs' with h | h
    · have e : s = ⟨0, by omega⟩ := Fin.ext h
      rw [e]; exact PGraph.reachIn_refl _ _ _
    · have e : s = ⟨1, by omega⟩ := Fin.ext h
      rw [e]
      have hp := P0.isPath 0
      exact reachOff_of_oldPath E hp (P0.avoid 0)
  have hEnd : E.EndOK P' := ⟨hconn, fun k w hw => by rw [hw'L k w hw]; exact hstat _ hst2⟩
  obtain ⟨L, hsame, hnew, hLT, hLC, hLkeep, -, hLE⟩ :=
    E.extend P' hPT hC1 keep hkeep' False True (fun h => h.elim) (fun _ => hEnd)
      (fun h => h.elim)
      (fun _ k0 hk0 k w hw => by
        obtain ⟨iz, hiz, hz, hk0', -⟩ := hkm k0 hk0
        have e := hw'L k w hw
        subst e
        exact core_hcE K Pd E hfree hO A z hA P' hiz hz hk0' hw hst2)
      (fun h => h.elim)
  obtain ⟨L', -, -, hTut, hctrl, hmark⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, hctrl _ hLC, hctrl _ (hLE trivial), ?_⟩
  intro k0 hk0 x hx
  exact hmark x k0 hx (L.mem_sel_of_mem (hLkeep k0 hk0))

 
theorem l2step_zero : L2Step V 0 := by
  intro K Pd E hfree hO Lp hside A z hA v hv
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct 1) Lp hside
  rcases v with _ | x
  · obtain ⟨L, h1, h2, h3, -⟩ := base_tail K Pd E hfree hO A z hA P0 none (by simp)
    exact ⟨L, h1, h2, h3, by simp⟩
  · obtain ⟨k0, iz, hiz, hz, hk0, hpos⟩ := hv x rfl
    obtain ⟨L, h1, h2, h3, h4⟩ := base_tail K Pd E hfree hO A z hA P0 (some k0)
      (by simpa using ⟨iz, hiz, hz, hk0, hpos.1⟩)
    refine ⟨L, h1, h2, h3, ?_⟩
    intro y hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact h4 k0 rfl _ hpos

theorem l2step_all (j : ℕ) : L2Step V j := by
  induction j with
  | zero => exact l2step_zero
  | succ j ih => exact l2step_succ j ih

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

 
def L2Final (V : Type*) (j : ℕ) : Prop :=
  ∀ (K : PDisc V (2 * j + 2 + 2)), K.NoFree → ∀ (Lp : K.Linkage (parP j)) (A : ℕ → List V) (z : V),
    AFam j K A z →
    ∃ L : K.Linkage (parP j), L.IsTutte ∧ L.Ctrl ⟨2 * j + 1, by omega⟩ ∧ L.Ctrl (tIdx j)

 

lemma final_conn (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V)
    (hA : AFam (j + 1) K A z) (P0 : E.old.Linkage (Pairing.direct (j + 2))) :
    E.D.Γ.ConnOn (E.Lset : Set V) := by
  set R : ℕ → ℕ → Prop := fun x y => ∀ (hx : x < 2 * (j + 1) + 2 + 2) (hy : y < 2 * (j + 1) + 2 + 2),
    E.D.ReachOff {w | w ∈ E.Q} (E.D.t ⟨x, hx⟩) (E.D.t ⟨y, hy⟩) with hR
  have Rsymm : ∀ x y, R x y → R y x := fun x y h hx hy => PGraph.reachIn_symm _ (h hy hx)
  have Rtrans : ∀ x y w, y < 2 * (j + 1) + 2 + 2 → R x y → R y w → R x w :=
    fun x y w hy h1 h2 hx hw => PGraph.reachIn_trans _ (h1 hx hy) (h2 hy hw)
  have Rrefl : ∀ x, R x x := fun x hx _ => PGraph.reachIn_refl _ _ _
  
  have Rpair : ∀ x, x < 2 * (j + 1) + 2 → R x (2 * j + 3 - x) := by
    intro x hx h1 h2
    have hp := P0.isPath ⟨x, hx⟩
    have e1 : E.old.t ⟨x, hx⟩ = E.D.t ⟨x, h1⟩ := rfl
    have e2 : E.old.t ((Pairing.direct (j + 2)).π ⟨x, hx⟩) = E.D.t ⟨2 * j + 3 - x, h2⟩ := by
      show E.D.t (Fin.castLE _ _) = _
      congr 1
      all_goals first | rfl | (apply Fin.ext; simp only [Fin.coe_castLE, direct_val] <;> omega)
    rw [e1, e2] at hp
    exact reachOff_of_oldPath E hp (P0.avoid _)
  
  have hAj2 : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := hA.full (j + 2) (by omega) (by omega)
    have e1 : (⟨aSrc (j + 1) (j + 2), aSrc_lt (by omega)⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * j + 2, by omega⟩ := Fin.ext (by show aSrc (j + 1) (j + 2) = 2 * j + 2; unfold aSrc; omega)
    have e2 : (⟨aTgt (j + 1) (j + 2), aTgt_lt _ _⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * (j + 1) + 2 + 1, by omega⟩ := Fin.ext (by
          show aTgt (j + 1) (j + 2) = 2 * (j + 1) + 2 + 1
          unfold aTgt; split_ifs <;> omega)
    rw [e1, e2] at h; exact h
  have RA : ∀ l, 1 ≤ l → l ≤ j + 1 → R (aSrc (j + 1) l) (aTgt (j + 1) l) := by
    intro l h1 h2 hx hy
    have hp := (hO.toOld_of_sep (a := ⟨2 * j + 2, by omega⟩) (s := ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩)
        (Fin.mk_lt_mk.2 (by unfold aSrc; omega)) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
        (hA.avoid _ (by omega) (by omega)) (hA.full l h1 (by omega)) (hA.avoid l h1 (by omega))
        (hA.disj (j + 2) l (by omega) (by omega) h1 (by omega) (by omega))).2
    rw [← hO.ht] at hp
    refine reachOff_of_oldPath E hp ?_
    rw [hO.hω]; exact hA.avoid l h1 (by omega)
  
  have Rdown : ∀ d p, j + 1 - p = d → p ≤ j + 1 → R (j + 1) p := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hpd hp
      rcases Nat.lt_or_ge d 2 with hd | hd
      · rcases (show d = 0 ∨ d = 1 by omega) with h0 | h1
        · have : p = j + 1 := by omega
          subst this; exact Rrefl _
        · rw [show p = j by omega]
          have h := RA 1 le_rfl (by omega)
          have e1 : aSrc (j + 1) 1 = j + 1 := by unfold aSrc; omega
          have e2 : aTgt (j + 1) 1 = j := by unfold aTgt; rw [if_pos (by omega)]; omega
          rw [e1, e2] at h; exact h
      · 
        have h := RA d (by omega) (by omega)
        have e1 : aSrc (j + 1) d = 2 * j + 1 - p := by unfold aSrc; omega
        have e2 : aTgt (j + 1) d = p := by unfold aTgt; rw [if_pos (by omega)]; omega
        rw [e1, e2] at h
        have hpair := Rpair (2 * j + 1 - p) (by omega)
        rw [show 2 * j + 3 - (2 * j + 1 - p) = p + 2 by omega] at hpair
        have hup := ih (d - 2) (by omega) (p + 2) (by omega) (by omega)
        exact Rtrans _ _ _ (by omega) hup (Rtrans _ _ _ (by omega) (Rsymm _ _ hpair) h)
  apply E.connOn_of_reach
  intro s hs
  have hs' : (s : ℕ) < 2 * (j + 1) + 2 := hs
  have h0 : R 0 (s : ℕ) := by
    have hj0 : R 0 (j + 1) := Rsymm _ _ (Rdown (j + 1) 0 (by omega) (by omega))
    rcases Nat.lt_or_ge (s : ℕ) (j + 2) with hsl | hsl
    · exact Rtrans _ _ _ (by omega) hj0 (Rdown (j + 1 - s) s rfl (by omega))
    · have hq := Rdown (j + 1 - (2 * j + 3 - s)) (2 * j + 3 - s) rfl (by omega)
      have hpair := Rpair (2 * j + 3 - s) (by omega)
      rw [show 2 * j + 3 - (2 * j + 3 - s) = (s : ℕ) by omega] at hpair
      exact Rtrans _ _ _ (by omega) hj0 (Rtrans _ _ _ (by omega) hq hpair)
  exact h0 (by omega) s.isLt

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

 
lemma final_tail (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (hT : P'.IsTutte)
    (hC : P'.Ctrl ⟨2 * j + 3, by omega⟩) (hCT : P'.Ctrl ⟨j, by omega⟩) (hS : E.StartOK P') :
    ∃ L : K.Linkage (parP (j + 1)), L.IsTutte ∧ L.Ctrl ⟨2 * (j + 1) + 1, by omega⟩ ∧
      L.Ctrl (tIdx (j + 1)) := by
  have hC' : P'.Ctrl ⟨2 * (j + 1) + 2 - 1, by omega⟩ := P'.ctrl_cast (by simp; omega) hC
  obtain ⟨L, hsame, hnew, hLT, -, -, hLS, -⟩ :=
    E.extend P' hT hC' none (by simp) True False (fun _ => hS) (fun h => h.elim)
      (fun _ k0 hk0 => by simp at hk0) (fun h => h.elim) (fun _ h => h.elim)
  have hLCT : L.Ctrl (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2))) :=
    (GNW.PDisc.ctrl_far E) P' L hsame hnew ⟨j, by omega⟩ (by simp; omega) hCT
      (sep_of_first_path j E P' j (by omega))
  obtain ⟨L', -, -, hTut, hctrl, -⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, L'.ctrl_cast (by simp only [] <;> omega) (hctrl _ (hLS trivial)), ?_⟩
  have e : tIdx (j + 1) = Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2)) := by
    apply Fin.ext; simp [tIdx]
  rw [e]; exact hctrl _ hLCT

 
theorem l2final_succ (j : ℕ) : L2Final V (j + 1) := by
  intro K hfree Lp A z hA
  have hπ : (parP (j + 1)).π ⟨2 * (j + 1) + 2, by omega⟩ = ⟨2 * (j + 1) + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW : K.Γ.IsPathFT (Lp.path ⟨2 * (j + 1) + 2, by omega⟩) (K.t ⟨2 * (j + 1) + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := Lp.isPath ⟨2 * (j + 1) + 2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd, E, hO, hside⟩ := outerPath' (m := 2 * (j + 1) + 2) (by omega) K hfree hW
    (Lp.avoid _) (fun i hi => Lp.leaf_avoid_t (π' := Pairing.direct (j + 2)) i hi)
  obtain ⟨iz, hiz, hz⟩ := hO.tight_end (a := ⟨2 * (j + 1) + 1, by omega⟩)
    (by show 2 * (j + 1) + 1 < 2 * (j + 1) + 2; omega) hA.tight
    (hA.avoid _ (by omega) (by omega)) hA.zseg hA.tight'
  have hK'free : (E.old.rotate ⟨1, by omega⟩).NoFree := noFree_rotate _ _ (GNW.PDisc.noFree_old E)
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct (j + 2)) Lp hside
  have hπ' : (parP j).π ⟨2 * j + 2, by omega⟩ = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW' : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT ((rotFwd j E P0).path ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 + 1, by omega⟩) := by
    have h := (rotFwd j E P0).isPath ⟨2 * j + 2, by omega⟩
    rw [hπ'] at h; exact h
  obtain ⟨Pd', E', hO', hside'⟩ := outerPath' (m := 2 * j + 2) (by omega)
    (E.old.rotate ⟨1, by omega⟩) hK'free hW' ((rotFwd j E P0).avoid _)
    (fun i hi => (rotFwd j E P0).leaf_avoid_t (π' := Pairing.direct (j + 1)) i hi)
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht'', hA'⟩ := nextFam j K Pd E hO A z hA
  have hconn := final_conn j K Pd E hO A z hA P0
  by_cases hF : ∃ ku u, E.First 0 ku u
  · obtain ⟨ku, u, hFu⟩ := hF
    have hmk := marker_transfer j K Pd E hfree hO A z hA hiz hz (Nat.zero_le _) hFu Pd' E' hO'
      A'' z'' hpre hA''p hz''seg ht''
    obtain ⟨L', hT', hC', hCT', hu⟩ := l2step_all j _ Pd' E' hK'free hO' (rotFwd j E P0) hside'
      _ z'' hA' (some u) (by simpa using hmk)
    obtain ⟨P', hPT, hPC, hPCT, hsel, hS⟩ := rotBack j E L' hT' hC' hCT'
    refine final_tail j K Pd E hfree hO P' hPT hPC hPCT ⟨hconn, ?_⟩
    intro k w hw
    obtain ⟨-, rfl⟩ := E.first_unique' hw hFu
    rintro ⟨hns, hcard⟩
    rcases hu w rfl with h | h
    · exact hns (hsel ▸ h)
    · have h' : (E.old.Γ.att L'.S w).card ≤ 1 := h
      rw [hS] at hcard
      omega
  · obtain ⟨L', hT', hC', hCT', -⟩ := l2step_all j _ Pd' E' hK'free hO' (rotFwd j E P0) hside'
      _ z'' hA' none (by simp)
    obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
    exact final_tail j K Pd E hfree hO P' hPT hPC hPCT
      ⟨hconn, fun k w hw => absurd ⟨k, w, hw⟩ hF⟩

 
theorem l2final_zero : L2Final V 0 := by
  intro K hfree Lp A z hA
  have hπ : (parP 0).π ⟨2, by omega⟩ = ⟨3, by omega⟩ := Fin.ext (by rw [parP_val]; simp)
  have hW : K.Γ.IsPathFT (Lp.path ⟨2 * 0 + 2, by omega⟩) (K.t ⟨2 * 0 + 2, by omega⟩)
      (K.t ⟨2 * 0 + 2 + 1, by omega⟩) := by
    have h := Lp.isPath ⟨2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd, E, hO, hside⟩ := outerPath' (m := 2 * 0 + 2) (by omega) K hfree hW
    (Lp.avoid _) (fun i hi => Lp.leaf_avoid_t (π' := Pairing.direct 1) i hi)
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct 1) Lp hside
  have hseg1 : ∀ k w, E.AttEdge k w → w ∈ E.old.seg 1 := fun k w h => (GNW.PDisc.attEdge_mem_oldSeg E) h
  have ht0 : E.old.t 0 ∈ E.old.seg 1 := by
    have h := E.old.t_succ_mem_seg 1
    have e : finRotate 2 (1 : Fin 2) = 0 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rw [e] at h; exact h
  obtain ⟨u1, hu1, hu1F⟩ : ∃ u1 ∈ E.old.seg 1, ∀ ku u, E.First 0 ku u → u = u1 := by
    by_cases h : ∃ ku u, E.First 0 ku u
    · obtain ⟨ku, u, hu⟩ := h
      exact ⟨u, hseg1 _ _ hu.1, fun ku' u' hu' => (E.first_unique' hu' hu).2⟩
    · exact ⟨E.old.t 0, ht0, fun ku u hu => absurd ⟨ku, u, hu⟩ h⟩
  obtain ⟨w', hw', hw'L⟩ : ∃ w' ∈ E.old.seg 1, ∀ kL w, E.Last kL w → w = w' := by
    by_cases h : ∃ kL w, E.Last kL w
    · obtain ⟨kL, w, hw⟩ := h
      exact ⟨w, hseg1 _ _ hw.1, fun kL' w'' hw'' => (E.last_unique hw'' hw).2⟩
    · exact ⟨E.old.t 0, ht0, fun kL w hw => absurd ⟨kL, w, hw⟩ h⟩
  obtain ⟨P', hPT, hPC, hst1, hst2⟩ :=
    E.old.base2 (π := Pairing.direct 1) (Fin.ext rfl) P0 u1 w' hu1 hw'
  have hstat : ∀ x, (x ∈ P'.sel ∨ (E.old.Γ.att P'.S x).card ≤ 1) → ¬ E.TwoAnchor P' x :=
    fun x h ⟨h1, h2⟩ => h.elim h1 (by omega)
  have hC1 : P'.Ctrl ⟨2 * 0 + 2 - 1, by omega⟩ := hPC
  have hconn : E.D.Γ.ConnOn (E.Lset : Set V) := by
    apply E.connOn_of_reach
    intro s hs
    have hs' : (s : ℕ) = 0 ∨ (s : ℕ) = 1 := by omega
    rcases hs' with h | h
    · have e : s = ⟨0, by omega⟩ := Fin.ext h
      rw [e]; exact PGraph.reachIn_refl _ _ _
    · have e : s = ⟨1, by omega⟩ := Fin.ext h
      rw [e]
      exact reachOff_of_oldPath E (P0.isPath 0) (P0.avoid 0)
  have hStart : E.StartOK P' := ⟨hconn, fun k w hw => by rw [hu1F k w hw]; exact hstat _ hst1⟩
  have hEnd : E.EndOK P' := ⟨hconn, fun k w hw => by rw [hw'L k w hw]; exact hstat _ hst2⟩
  obtain ⟨L, -, -, hLT, -, -, hLS, hLE⟩ :=
    E.extend P' hPT hC1 none (by simp) True True (fun _ => hStart) (fun _ => hEnd)
      (fun _ k0 hk0 => by simp at hk0) (fun _ k0 hk0 => by simp at hk0)
      (fun _ _ k w k' w'' hF hL => by
        have e1 := hu1F k w hF
        have e2 := hw'L k' w'' hL
        subst e1 e2
        exact core_hcSE K Pd E hfree hO A z hA P' hF hst1 hL hst2)
  obtain ⟨L', -, -, hTut, hctrl, -⟩ := hO.lift hfree L
  exact ⟨L', hTut hLT, hctrl _ (hLS trivial), hctrl _ (hLE trivial)⟩

theorem l2final_all (j : ℕ) : L2Final V j := by
  cases j with
  | zero => exact l2final_zero
  | succ j => exact l2final_succ j

end PDisc

end GNW
end Source_DiscL2Main

section Source_DiscLemma1
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

private lemma succ_last {m : ℕ} : Pairing.succ (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp

private lemma succ_last' {m : ℕ} : Pairing.succ (⟨m, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp

 
private lemma exists_rot {n : ℕ} (x i : Fin n) : ∃ k : Fin n, (finRotate n ^ (k : ℕ)) x = i := by
  have hn : 0 < n := Fin.pos x
  refine ⟨⟨(i.val + (n - x.val)) % n, Nat.mod_lt _ hn⟩, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  simp only
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm x.val i.val, Nat.add_assoc,
    Nat.add_sub_cancel' x.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem lemma1_all : ∀ n, Lemma1At V n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  apply lemma1At_of_free
  intro D P hfree hnc hl L
  rcases Nat.lt_or_ge 2 n with hn | hn
  swap
  · exact lemma1Free_le_two hn D P hfree hnc hl L
  by_cases hp : ∃ i, P.Peelable i
  · obtain ⟨i, hi | hi⟩ := hp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨k, hk⟩ := exists_rot (⟨m, by omega⟩ : Fin (m + 2)) i
      apply lemma1_rotate D P k
      have hpp : (P.rotate k).PairPeel ⟨m, by omega⟩ := by
        rw [Pairing.rotate_pairPeel, hk]; exact hi
      obtain ⟨hp1, hp2⟩ := hpp
      have e1 : Pairing.succ (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Pairing.succ_mk (by omega)
      have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
        Pairing.pred_mk (by omega) (by omega)
      rw [e1] at hp1
      rw [e2, e1, succ_last] at hp2
      exact lemma1_pairPeel_last (by omega) (ih m (by omega)) (D.rotate k) (P.rotate k) hp1 hp2
        (noFree_rotate D k hfree) (P.rotate_noncrossing k hnc)
        (by rw [Pairing.rotate_leaves_card]; exact hl) (L.rotate k)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, hk⟩ := exists_rot (⟨m, by omega⟩ : Fin (m + 1)) i
      apply lemma1_rotate D P k
      have hpp : (P.rotate k).SelfPeel ⟨m, by omega⟩ := by
        rw [Pairing.rotate_selfPeel, hk]; exact hi
      obtain ⟨hp1, hp2⟩ := hpp
      have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Pairing.pred_mk (by omega) (by omega)
      rw [e2, succ_last'] at hp2
      exact lemma1_selfPeel_last (by omega) (ih m (by omega)) (D.rotate k) (P.rotate k) hp1 hp2
        (noFree_rotate D k hfree) (P.rotate_noncrossing k hnc)
        (by rw [Pairing.rotate_leaves_card]; exact hl) (L.rotate k)
  · have hnp : ∀ i, ¬ P.Peelable i := fun i h => hp ⟨i, h⟩
    exact lemma1_three (by omega) D P hfree hnc hl (P.allShort_of_not_peelable hnc hl hnp) hnp L

 
theorem lemma1 {n : ℕ} (D : PDisc V n) (P : Pairing n) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves :=
  lemma1_all n D P hnc hl L

end PDisc

end GNW
end Source_DiscLemma1

section Source_TorusFiveBlueArc
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
structure BlueArc {τ : M.TorusCoords} (A : Finset D) (ψ : τ.cover.Face → ℤ) (T : ℤ × ℤ) {n : ℕ}
    (S : M.VFCurve n) (u v : ℤ) where
  CA : CylArc S
  Z : ℕ → τ.SFace S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  v0 : ℤ
  u0 : ℤ
  apos : CA.APos A
  bL : CA.bL = S.hIn
  bR : CA.bR = S.hOut
  v_le_c : v ≤ c
  c_le_v0 : c ≤ v0
  v0_le_u0 : v0 ≤ u0
  u0_le : u0 ≤ c + CA.m + 1
  le_u : c + CA.m + 1 ≤ u
  a0_eq : (CA.a0 : ℤ) = u0 - v0
  inStrip : ∀ k ≤ CA.m + 1, τ.InStrip S (Z k)
  ψZ : ∀ k ≤ CA.m + 1, ψ (Z k).1 = c + k
  Z0 : Z 0 = τ.rGap S T (c - det (τ.cls A) T)
  Zm : Z (CA.m + 1) = τ.lGap S (c + CA.m + 1)
  atL : ∀ k ≤ CA.m, τ.AtV S (Z k) (V k)
  atR : ∀ k ≤ CA.m, τ.AtV S (Z (k + 1)) (V k)
  inC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.inC k, (V k).2)
  outC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.outC k, (V k).2)
  inC_scf : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → τ.scf S (CA.arc.inC k, (V k).2) = Z k
  outC_ccf : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m →
    τ.ccf S (CA.arc.outC k, (V k).2) = Z ((k : ℕ) + 1)
  start : (v0 = c + 1 ∧ (CA.arc.inC 0, (V 0).2) = (S.inC (sIdx n (v0 - det (τ.cls A) T)),
      τ.sPos S (v0 - det (τ.cls A) T) + T)) ∨
    (v0 = c ∧ τ.scf S (CA.arc.inC 0, (V 0).2) = Z 0)
  stop : (u0 = c + CA.m ∧ (CA.arc.outC (Fin.last CA.m), (V CA.m).2) =
      (S.outC (sIdx n (u0 + 1)), τ.sPos S (u0 + 1))) ∨
    (u0 = c + CA.m + 1 ∧ τ.ccf S (CA.arc.outC (Fin.last CA.m), (V CA.m).2) = Z (CA.m + 1))
  pL : M.cornerFace (CA.arc.inC 0) = S.face (sIdx n (c - det (τ.cls A) T))
  pR : M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face (sIdx n (c + CA.m + 1))
  inC_nc : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → ∀ i, CA.arc.inC k ≠ S.inC i ∧ CA.arc.inC k ≠ S.outC i
  outC_nc : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m → ∀ i,
    CA.arc.outC k ≠ S.inC i ∧ CA.arc.outC k ≠ S.outC i
  start_nc : v0 = c → ∀ i, CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i
  stop_nc : u0 = c + CA.m + 1 → ∀ i,
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i

namespace BlueCtx

variable {τ : M.TorusCoords} (C : BlueCtx τ)

lemma rGap_eq_ccf (k : ℤ) : τ.rGap C.S C.T k =
    τ.ccf C.S (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift C.T (M.σ (C.S.inC (sIdx C.n (k + 1))), τ.sPos C.S (k + 1))) =
      τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd C.hS]
    exact (VFCurve.cut_cornerFace_inC C.hS 0 _).trans (C.S.cut.cornerFace_eq _)

lemma lGap_eq_ccf (k : ℤ) : τ.lGap C.S k = τ.ccf C.S (C.S.outC (sIdx C.n k), τ.sPos C.S k) := rfl

lemma ccf_inC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.inC i, z) = τ.ccf C.S (C.S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.inC i, z)) = τ.cover.face (τ.cover.α (C.S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := C.hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩

lemma ccf_outC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.outC i, z) = τ.ccf C.S (C.S.outC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.outC i, z)) =
      τ.cover.face (τ.cover.α (C.S.outC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hii : i = i' := C.hS.2 hf
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩

namespace BStrip

variable {C} (B : C.BStrip)

lemma Z0_eq : B.Z 0 = τ.rGap C.S C.T (B.c - det (τ.cls C.A) C.T) := by
  obtain ⟨j, hj⟩ := C.rGap_of_hIn (B.inStrip 0 (by omega)) B.start
  have h := B.up 0 (by omega)
  rw [hj, C.ψ_rGap] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith

lemma Zm_eq : B.Z (B.m + 1) = τ.lGap C.S (B.c + B.m + 1) := by
  obtain ⟨j, hj⟩ := C.lGap_of_hOut (B.inStrip (B.m + 1) le_rfl) B.stop
  have h := B.up (B.m + 1) le_rfl
  rw [hj, C.hψL] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith

 

 
noncomputable def P (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_P hk) else B.V 0

 
noncomputable def O (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_O hk) else B.V 0

lemma hPO : ∀ k ≤ B.m, B.PSpec k (B.P k) ∧ B.OSpec k (B.O k) := by
  intro k hk
  refine ⟨?_, ?_⟩
  · unfold P; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_P hk)
  · unfold O; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_O hk)

 
noncomputable def toCylArc : CylArc C.S := cylArc B.hPO

lemma P_eq {k : ℕ} (hk : k ≤ B.m) : B.P k = ((B.P k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).1.1.1.symm

lemma O_eq {k : ℕ} (hk : k ≤ B.m) : B.O k = ((B.O k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).2.1.1.symm

lemma P_scf {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) : τ.scf C.S ((B.P k).1, (B.V k).2) = B.Z k := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, -, hPs⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · rw [← B.P_eq hk]; exact hPs

lemma O_ccf {k : ℕ} (hk : k < B.m) :
    τ.ccf C.S ((B.O k).1, (B.V k).2) = B.Z (k + 1) := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, -, hOc⟩
  · have := B.lcopym k hk.le i hi
    omega
  · rw [← B.O_eq hk.le]; exact hOc

 

open Classical in
 
noncomputable def v0 : ℤ := B.c + if ∃ i, B.RC 0 i then 1 else 0

open Classical in
 
noncomputable def u0 : ℤ := B.c + B.m + 1 - if ∃ i, (B.V B.m).1 ∈ C.S.sector i then 1 else 0

lemma one_le_m (h0 : ∃ i, B.RC 0 i) (hm : ∃ i, (B.V B.m).1 ∈ C.S.sector i) : 1 ≤ B.m := by
  by_contra h
  have hm0 : B.m = 0 := by omega
  obtain ⟨i, hi⟩ := h0
  obtain ⟨i', hi'⟩ := hm
  rw [hm0] at hi'
  exact B.not_rc_of_mem hi hi'

lemma c_le_v0 : B.c ≤ B.v0 := by
  unfold v0; split_ifs <;> omega

lemma v0_le_u0 : B.v0 ≤ B.u0 := by
  unfold v0 u0
  split_ifs with h0 hm hm
  · have := B.one_le_m ‹_› ‹_›
    omega
  all_goals omega

lemma u0_le : B.u0 ≤ B.c + B.m + 1 := by
  unfold u0; split_ifs <;> omega

lemma start_eq :
    (B.v0 = B.c + 1 ∧ ((B.P 0).1, (B.V 0).2) = (C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)),
      τ.sPos C.S (B.v0 - det (τ.cls C.A) C.T) + C.T)) ∨
    (B.v0 = B.c ∧ τ.scf C.S ((B.P 0).1, (B.V 0).2) = B.Z 0) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, hPi⟩ | ⟨hnR, -, hPs⟩
  · left
    have hv0 : B.v0 = B.c + 1 := by
      unfold v0; rw [if_pos ⟨i, hi⟩]
    refine ⟨hv0, ?_⟩
    have hsv := C.sameSV_inC hi.1 hi.2
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (B.V 0).2)) (B.V 0) := (atV_ccf _).congr hsv.symm
    have hψ := (C.rcopy_vals hi.1 hi.2 (B.atL 0 (Nat.zero_le _)) (B.atR 0 (Nat.zero_le _))
      (B.up_succ (Nat.zero_le _))).2
    obtain ⟨j, hj⟩ := C.rGap_of_hIn (AtV.inStrip C.hS (B.inStripD (Nat.zero_le _)) hat)
      (C.ccf_inC_snd _ i)
    have hj' : j = B.c - det (τ.cls C.A) C.T := by
      rw [hj, C.ψ_rGap, B.up 0 (by omega)] at hψ
      push_cast at hψ
      linarith
    rw [C.rGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_inC_inj hj
    rw [hPi, h1, h2, hj', hv0, show B.c + 1 - det (τ.cls C.A) C.T =
      B.c - det (τ.cls C.A) C.T + 1 by ring]
  · right
    have hv0 : B.v0 = B.c := by
      unfold v0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnR i hi)]; ring
    refine ⟨hv0, ?_⟩
    rw [← B.P_eq (Nat.zero_le _)]; exact hPs

lemma stop_eq :
    (B.u0 = B.c + B.m ∧ ((B.O B.m).1, (B.V B.m).2) =
      (C.S.outC (sIdx C.n (B.u0 + 1)), τ.sPos C.S (B.u0 + 1))) ∨
    (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O B.m).1, (B.V B.m).2) = B.Z (B.m + 1)) := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, hOi⟩ | ⟨hnL, -, hOc⟩
  · left
    have hu0 : B.u0 = B.c + B.m := by
      unfold u0; rw [if_pos ⟨i, hi⟩]; ring
    refine ⟨hu0, ?_⟩
    have hsv := C.sameSV_outC hi
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (B.V B.m).2)) (B.V B.m) :=
      (atV_ccf _).congr hsv.symm
    have hψ := (C.lcopy_vals hi (B.atL B.m le_rfl) (B.atR B.m le_rfl) (B.up_succ le_rfl)).2
    obtain ⟨j, hj⟩ := C.lGap_of_hOut (AtV.inStrip C.hS (B.inStripD le_rfl) hat)
      (C.ccf_outC_snd _ i)
    have hj' : j = B.c + B.m + 1 := by
      rw [hj, C.hψL, B.up (B.m + 1) le_rfl] at hψ
      push_cast at hψ
      linarith
    rw [C.lGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_outC_inj hj
    rw [hOi, h1, h2, hj', hu0]
  · right
    have hu0 : B.u0 = B.c + B.m + 1 := by
      unfold u0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnL i hi)]; ring
    refine ⟨hu0, ?_⟩
    rw [← B.O_eq le_rfl]; exact hOc

 
lemma a0_eq : (B.toCylArc.a0 : ℤ) = B.u0 - B.v0 := by
  classical
  set F := Finset.univ.filter fun k : Fin (B.m + 1) => ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hF
  set G := Finset.univ.filter fun k : Fin (B.m + 1) => ¬ ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hG
  have hsum : F.card + G.card = B.m + 1 := by
    rw [hF, hG, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have ha0 : B.toCylArc.a0 = F.card := rfl
  have h0G : (∃ i, B.RC 0 i) → (0 : Fin (B.m + 1)) ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, not_forall,
      not_not]
    exact ⟨i, (B.hPO 0 (Nat.zero_le _)).1.1.vert.symm.trans hi.1⟩
  have hmG : (∃ i, (B.V B.m).1 ∈ C.S.sector i) → Fin.last B.m ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, not_forall,
      not_not]
    exact ⟨i, (B.hPO B.m le_rfl).1.1.vert.symm.trans (VFCurve.mem_sector_vert hi)⟩
  
  have hGsub : ∀ k ∈ G, ((k : ℕ) = 0 ∧ ∃ i, B.RC 0 i) ∨
      ((k : ℕ) = B.m ∧ ∃ i, (B.V B.m).1 ∈ C.S.sector i) := by
    intro k hk
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hk
    obtain ⟨i, hi⟩ := hk
    have hv : M.vert (B.V k).1 = C.S.vertex i := (B.hPO k k.is_le).1.1.vert.trans hi
    by_cases hs : (B.V k).1 ∈ C.S.sector i
    · have hkm := B.lcopym k k.is_le i hs
      refine Or.inr ⟨hkm, i, ?_⟩
      rw [← hkm]; exact hs
    · have hk0 := B.rcopy0 k k.is_le i hv hs
      refine Or.inl ⟨hk0, i, ?_⟩
      rw [← hk0]; exact ⟨hv, hs⟩
  have hne : B.m ≠ 0 → (0 : Fin (B.m + 1)) ≠ Fin.last B.m := by
    intro hm0 h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  rw [ha0]
  unfold v0 u0
  split_ifs with hm h0 h0
  · have h1 := B.one_le_m h0 hm
    have hsub : ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) ⊆ G := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0G h0
      · exact hmG hm
    have hsub' : G ⊆ ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨hxm, -⟩
      · exact Or.inl (Fin.ext (by rw [hx0, Fin.val_zero]))
      · exact Or.inr (Fin.ext (by rw [hxm, Fin.val_last]))
    have h2 : G.card = 2 := by
      rw [Finset.Subset.antisymm hsub' hsub, Finset.card_pair (hne (by omega))]
    omega
  · have hsub' : G ⊆ {Fin.last B.m} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨hxm, -⟩
      · exact absurd h0' h0
      · exact Fin.ext (by rw [hxm, Fin.val_last])
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨_, hmG hm⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hsub' : G ⊆ {0} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨-, hm'⟩
      · exact Fin.ext (by rw [hx0, Fin.val_zero])
      · exact absurd hm' hm
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨0, h0G h0⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hG0 : G = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨-, hm'⟩
      · exact h0 h0'
      · exact hm hm'
    rw [hG0, Finset.card_empty] at hsum
    omega

lemma a0_le : (B.toCylArc.a0 : ℤ) ≤ B.u0 - B.v0 := B.a0_eq.le

 
lemma pL_eq : M.cornerFace (B.P 0).1 = C.S.face (sIdx C.n (B.c - det (τ.cls C.A) C.T)) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, hPs⟩
  · rcases B.start_eq with ⟨hv0, he⟩ | ⟨hv0, -⟩
    · have h1 : (B.P 0).1 = C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)) :=
        congrArg Prod.fst he
      rw [h1, M.cornerFace_eq, VFCurve.face_α_inC, hv0,
        show B.c + 1 - det (τ.cls C.A) C.T = B.c - det (τ.cls C.A) C.T + 1 by ring, sIdx_succ, add_sub_cancel_right]
    · unfold v0 at hv0
      rw [if_pos ⟨i, hi⟩] at hv0
      omega
  · have h : τ.cover.face (M.σ (B.P 0).1, (B.P 0).2) =
        τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (B.c - det (τ.cls C.A) C.T + 1)),
          τ.sPos C.S (B.c - det (τ.cls C.A) C.T + 1) + C.T)) := by
      have := congrArg Prod.fst (hPs.trans (B.Z0_eq.trans (C.rGap_eq_ccf _)))
      rw [scf_fst, VFCurve.cut_σ_of_ne hPnc] at this
      exact this
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_inC, sIdx_succ, add_sub_cancel_right] at hf
    exact hf

 
lemma pR_eq : M.cornerFace (B.O B.m).1 = C.S.face (sIdx C.n (B.c + B.m + 1)) := by
  rcases B.stop_eq with ⟨hu0, he⟩ | ⟨-, he⟩
  · have h1 : (B.O B.m).1 = C.S.outC (sIdx C.n (B.u0 + 1)) := congrArg Prod.fst he
    rw [h1, hu0]
    rfl
  · have h : τ.cover.face (τ.cover.α ((B.O B.m).1, (B.V B.m).2)) =
        τ.cover.face (τ.cover.α (C.S.outC (sIdx C.n (B.c + B.m + 1)),
          τ.sPos C.S (B.c + B.m + 1))) :=
      congrArg Prod.fst (he.trans (B.Zm_eq.trans (C.lGap_eq_ccf _)))
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_outC] at hf
    rw [M.cornerFace_eq]
    exact hf

lemma P_nc {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) :
    ∀ i, (B.P k).1 ≠ C.S.inC i ∧ (B.P k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · exact hPnc

lemma P0_nc (hv : B.v0 = B.c) : ∀ i, (B.P 0).1 ≠ C.S.inC i ∧ (B.P 0).1 ≠ C.S.outC i := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · unfold v0 at hv
    rw [if_pos ⟨i, hi⟩] at hv
    omega
  · exact hPnc

lemma O_nc {k : ℕ} (hk : k < B.m) : ∀ i, (B.O k).1 ≠ C.S.inC i ∧ (B.O k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · have := B.lcopym k hk.le i hi
    omega
  · exact hOnc

lemma Om_nc (hu : B.u0 = B.c + B.m + 1) :
    ∀ i, (B.O B.m).1 ≠ C.S.inC i ∧ (B.O B.m).1 ≠ C.S.outC i := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · unfold u0 at hu
    rw [if_pos ⟨i, hi⟩] at hu
    omega
  · exact hOnc

 
noncomputable def toBlueArc {u v : ℤ} (hv : v ≤ B.c) (hu : B.c + B.m + 1 ≤ u) :
    BlueArc C.A C.ψ C.T C.S u v where
  CA := B.toCylArc
  Z := B.Z
  V := B.V
  c := B.c
  v0 := B.v0
  u0 := B.u0
  apos := cylArc_apos B.hPO
  bL := rfl
  bR := rfl
  v_le_c := hv
  c_le_v0 := B.c_le_v0
  v0_le_u0 := B.v0_le_u0
  u0_le := B.u0_le
  le_u := hu
  a0_eq := B.a0_eq
  inStrip := B.inStrip
  ψZ := B.up
  Z0 := B.Z0_eq
  Zm := B.Zm_eq
  atL := B.atL
  atR := B.atR
  inC_sv k := (B.P_eq k.is_le).symm ▸ (B.hPO k k.is_le).1.1
  outC_sv k := (B.O_eq k.is_le).symm ▸ (B.hPO k k.is_le).2.1
  inC_scf k hk := B.P_scf k.is_le hk
  outC_ccf k hk := B.O_ccf hk
  start := by
    show (B.v0 = B.c + 1 ∧ ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1, (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) =
      _) ∨ (B.v0 = B.c ∧ τ.scf C.S ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1,
        (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) = B.Z ((0 : Fin (B.m + 1)) : ℕ))
    rw [Fin.val_zero]
    exact B.start_eq
  stop := by
    show (B.u0 = B.c + B.m ∧ ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) = _) ∨
      (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) =
        B.Z (B.m + 1))
    rw [Fin.val_last]
    exact B.stop_eq
  pL := by
    show M.cornerFace (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 = _
    rw [Fin.val_zero]
    exact B.pL_eq
  pR := by
    show M.cornerFace (B.O ((Fin.last B.m) : ℕ)).1 = _
    rw [Fin.val_last]
    exact B.pR_eq
  inC_nc k hk := B.P_nc k.is_le hk
  outC_nc k hk := B.O_nc hk
  start_nc h := by
    show ∀ i, (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.inC i ∧
      (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_zero]
    exact B.P0_nc h
  stop_nc h := by
    show ∀ i, (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.inC i ∧
      (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_last]
    exact B.Om_nc h

end BStrip

 
theorem nonempty_blueArc {u v : ℤ} (huv : v < u) (hlen : u - v ≤ C.n)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : Nonempty (BlueArc C.A C.ψ C.T C.S u v) := by
  obtain ⟨B, hv, hu⟩ := C.exists_bStrip hlen (C.cand_of_walk huv p hp)
  exact ⟨B.toBlueArc hv hu⟩

end BlueCtx

 
lemma inStrip_rGap_all {τ : M.TorusCoords} {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    {T : ℤ × ℤ} {k0 : ℤ} (h0 : τ.InStrip S (τ.rGap S T k0)) (k : ℤ) :
    τ.InStrip S (τ.rGap S T k) := by
  have key : ∀ d : ℤ, τ.InStrip S (τ.rGap S T (k0 + d)) := by
    intro d
    induction d using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      rw [← add_assoc]
      exact SimpleGraph.Reachable.trans ih (rGap_reach_succ hS T _)
    | pred i ih =>
      have h := rGap_reach_succ (τ := τ) hS T (k0 + (-(i : ℤ) - 1))
      rw [show k0 + (-(i : ℤ) - 1) + 1 = k0 + -(i : ℤ) by ring] at h
      exact SimpleGraph.Reachable.trans ih h.symm
  simpa using key (k - k0)

 


theorem exists_blueArc {τ : M.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.Balanced B)
    (hAB : det (τ.cls A) (τ.cls B) ≠ 0)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {T : ℤ × ℤ} (hT : det T (τ.curveCls S) = 1)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n + 1)
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc A ψ T S u v) := by
  have hR : ∀ k, τ.InStrip S (τ.rGap S T k) :=
    inStrip_rGap_all hS (SimpleGraph.Reachable.trans (inStrip_lGap hS u) p.reachable)
  let C : BlueCtx τ := ⟨hτ, hZ, n, S, hS, A, hA, hSA, B, hB, hAB, T, hT, hR, ψ, hψ, hψL⟩
  exact C.nonempty_blueArc huv (show u - v ≤ (n : ℤ) by omega) p hp

 

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
lemma det_A_B_ne : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd, sub_sub_cancel]
  rw [hB, det_sub_right, det_self, ← F.hSA]
  push_cast
  omega

 
theorem exists_blueArc {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight F.A ψ) (hψL : ∀ k, ψ (τ.lGap S0 k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n0 + 1)
    (p : (τ.stripGraph S0).Walk (τ.lGap S0 u) (τ.rGap S0 F.T (v - det (τ.cls F.A) F.T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc F.A ψ F.T S0 u v) :=
  TorusCoords.exists_blueArc F.hτ F.hZ F.hA F.hB.balanced F.det_A_B_ne S0 hS0
    (by rw [hS0Γ]; exact hS0N) (by rw [hS0Γ]; exact F.hTΓ) hψ hψL huv hlen p hp

end FiveData

end GNW.CMap.TorusCoords
end Source_TorusFiveBlueArc
