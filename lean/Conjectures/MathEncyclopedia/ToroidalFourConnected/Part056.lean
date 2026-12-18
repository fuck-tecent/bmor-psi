import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part001
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part016
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part017
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part025
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part053
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part054
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarOzeki
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
theorem ozekiG_step (Q : PGraph V)
    (hIH : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card →
      OzekiGProp Q' ∧ OzekiIIaProp Q' ∧ OzekiIIbProp Q') : OzekiGProp Q := by
  have hIH' : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card →
      OzekiIProp Q' ∧ OzekiIIaProp Q' ∧ OzekiIIbProp Q' :=
    fun Q' h => ⟨ozekiI_of_G (hIH Q' h).1, (hIH Q' h).2⟩
  refine ozekiG_step' Q (fun h2 => ?_) (fun Q' h => (hIH Q' h).1)
  intro u0 v0 x y a b h0 hx hy hyf hxy hab hp
  exact Q.ozeki_I_twoConnected hIH' h2 h0 hx hy hyf hxy hab hp

 
theorem ozeki_all (Q : PGraph V) : OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q := by
  suffices key : ∀ n, ∀ Q : PGraph V, Q.verts.card = n →
      OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q from key _ Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hG : ∀ Q : PGraph V, Q.verts.card = n → OzekiGProp Q := fun Q hQ =>
      ozekiG_step Q (fun Q' hQ' => ih _ (by omega) Q' rfl)
    intro Q hQ
    have hI : ∀ Q' : PGraph V, Q'.verts.card ≤ Q.verts.card → OzekiIProp Q' := by
      intro Q' hle
      rcases lt_or_eq_of_le hle with h | h
      · exact ozekiI_of_G (ih _ (by omega) Q' rfl).1
      · exact ozekiI_of_G (hG Q' (by omega))
    refine ⟨hG Q hQ, ?_, ?_⟩
    · intro u0 v0 i k j h0 hik hkj hseg
      exact Q.ozeki_IIa_of_I hI h0 hik hkj hseg
    · intro u0 v0 z₁ z₂ i j h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q
      exact Q.ozeki_IIb_of_I hI h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q

 
theorem ozeki_I {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  (P.ozeki_all).1.apply (OzReq.edge a b) h0 hx hy hyf hxy hab hpath

 
theorem ozeki_I0 {u0 v0 x y : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hreach : P.ReachIn ↑P.verts x y) :
    ∃ l, P.IsPathFT l x y ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  have hxv : x ∈ P.verts := by
    obtain ⟨n, rfl⟩ := hx; exact P.adj_mem (P.adj_faceSeq h0 n)
  obtain ⟨l0, hl0, -⟩ := P.exists_isPathFT_of_reachIn hreach hxv hxv
  obtain ⟨l, hl, -, ht, hc⟩ :=
    (P.ozeki_all).1.apply OzReq.none h0 hx hy hyf hxy trivial ⟨l0, hl0, trivial⟩
  exact ⟨l, hl, ht, hc⟩

 
theorem ozeki_I_vertex {u0 v0 x y w : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hw : P.OnFace u0 v0 w)
    (hpath : ∃ l, P.IsPathFT l x y ∧ w ∈ l) :
    ∃ l, P.IsPathFT l x y ∧ w ∈ l ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  (P.ozeki_all).1.apply (OzReq.vert w) h0 hx hy hyf hxy hw hpath

 

theorem ozeki_IIa {u0 v0 : V} (h0 : P.adj u0 v0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hseg : P.SegInj u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 j) ∧ P.faceSeq u0 v0 i ∉ l ∧
      P.IsTutte (insert (P.faceSeq u0 v0 i) l.toFinset) ∧
      P.Controls (insert (P.faceSeq u0 v0 i) l.toFinset) (P.faceSeg u0 v0 i j) :=
  (P.ozeki_all).2.1 h0 hik hkj hseg

 

theorem ozeki_IIb {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) :=
  (P.ozeki_all).2.2 h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q

end PGraph

end GNW
end Source_PlanarOzeki

section Source_TorusCylArc
open Equiv Function Fin.NatCast


namespace GNW.CMap

namespace CylArcAux

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 

section Index

variable {n' : ℕ} (S' : M.VFCurve n')

 
def sIn (j : ℕ) : D := S'.inC (j : Fin (n' + 1))

 
def sOut (j : ℕ) : D := S'.outC (j : Fin (n' + 1))

lemma natCast_add_period (j : ℕ) : ((j + (n' + 1) : ℕ) : Fin (n' + 1)) = (j : Fin (n' + 1)) := by
  apply Fin.ext
  simp [Fin.val_natCast]

lemma sIn_add (j : ℕ) : sIn S' (j + (n' + 1)) = sIn S' j := by
  unfold sIn; rw [natCast_add_period]

lemma sOut_add (j : ℕ) : sOut S' (j + (n' + 1)) = sOut S' j := by
  unfold sOut; rw [natCast_add_period]

lemma vert_sOut (j : ℕ) : M.vert (sOut S' j) = M.vert (sIn S' j) := VFCurve.vert_outC S' _

lemma sameCycle_sIn_sOut (j : ℕ) : M.σ.SameCycle (sIn S' j) (sOut S' j) := S'.same_vertex _

lemma cornerFace_sOut (j : ℕ) : M.cornerFace (sOut S' j) = M.cornerFace (sIn S' (j + 1)) := by
  unfold sOut sIn
  rw [S'.same_face, Nat.cast_succ]

variable {S'}

lemma mod_eq_of_vert (hS' : S'.IsSimple) {j k : ℕ} (h : M.vert (sIn S' j) = M.vert (sIn S' k)) :
    j % (n' + 1) = k % (n' + 1) := by
  have h1 : (j : Fin (n' + 1)) = (k : Fin (n' + 1)) := hS'.1 h
  have := congrArg Fin.val h1
  simpa [Fin.val_natCast] using this

lemma mod_eq_of_face (hS' : S'.IsSimple) {j k : ℕ}
    (h : M.cornerFace (sOut S' j) = M.cornerFace (sOut S' k)) :
    j % (n' + 1) = k % (n' + 1) := by
  have h1 : (j : Fin (n' + 1)) = (k : Fin (n' + 1)) := hS'.2 h
  have := congrArg Fin.val h1
  simpa [Fin.val_natCast] using this

end Index

lemma eq_of_mod_eq {N j k : ℕ} (h : j % N = k % N) (hjk : j ≤ k) (hk : k < j + N) : j = k := by
  rcases Nat.eq_zero_or_pos (k - j) with h0 | hpos
  · omega
  · have h1 : (k - j) % N = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have hd := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
    omega

lemma eq_add_of_mod_eq {N j k : ℕ} (h : j % N = k % N) (hjk : j < k) (hk : k ≤ j + N) :
    k = j + N := by
  have hpos : 0 < k - j := by omega
  have h1 : (k - j) % N = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have hd := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
  omega

lemma sum_range_two_mul (f : ℕ → ℤ) (N : ℕ) :
    ∑ t ∈ Finset.range (2 * N), f t = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

 

section Hole

variable {n : ℕ} {S : M.VFCurve n}

lemma inSec_of_vert (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.inSec x = if x ∈ S.sector i then 1 else 0 := by
  unfold VFCurve.inSec
  by_cases h : x ∈ S.sector i
  · rw [if_pos ⟨i, h⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨i', hi'⟩
    have hv := VFCurve.mem_sector_vert hi'
    have hii : i' = i := hS.1 (hv.symm.trans hx)
    exact h (hii ▸ hi')

lemma inSec_of_not {x : D} (hx : ∀ i, M.vert x ≠ S.vertex i) : S.inSec x = 0 := by
  unfold VFCurve.inSec
  rw [if_neg]
  rintro ⟨i, hi⟩
  exact hx i (VFCurve.mem_sector_vert hi)

lemma holeInd_eq (x : D) : S.holeInd x = if S.cut.cornerFace x = S.hIn then 1 else 0 := by
  unfold VFCurve.holeInd
  rw [S.cut.cornerFace_eq]
  rfl

lemma holeInd_of_not {x : D} (hx : ∀ i, M.cornerFace x ≠ S.face i) : S.holeInd x = 0 := by
  unfold VFCurve.holeInd
  rw [if_neg]
  have hz : ∀ i, M.face (M.α x) ≠ S.face i := fun i h => hx i (by rw [M.cornerFace_eq]; exact h)
  exact (VFCurve.cut_face_ne_new_of_not_mem hz).1

lemma cut_cornerFace_inC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.hIn :=
  VFCurve.cut_cornerFace_inC hS i 0

lemma cut_cornerFace_outC_eq_hOut (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.hOut :=
  VFCurve.cut_cornerFace_outC hS i 0

lemma hIn_ne_hOut (hS : S.IsSimple) : S.hIn ≠ S.hOut :=
  VFCurve.cut_cornerFace_inC_ne_outC hS 0 0

lemma cut_cornerFace_hole (hS : S.IsSimple) {x : D} {i : Fin (n + 1)}
    (hx : M.cornerFace x = S.face i) :
    S.cut.cornerFace x = S.hIn ∨ S.cut.cornerFace x = S.hOut := by
  rw [S.cut.cornerFace_eq]
  exact VFCurve.cut_face_of_mem hS (z := M.α x) (by rw [← M.cornerFace_eq]; exact hx)

lemma holeInd_corner (hS : S.IsSimple) {x : D} {i : Fin (n + 1)}
    (hx : x = S.inC i ∨ x = S.outC i) : S.holeInd x = 1 - S.inSec x := by
  rw [holeInd_eq]
  rcases hx with rfl | rfl
  · rw [if_pos (cut_cornerFace_inC_eq_hIn hS i), inSec_of_vert hS (i := i) rfl,
      if_neg (VFCurve.inC_not_mem_sector i)]
    norm_num
  · rw [cut_cornerFace_outC_eq_hOut hS i, if_neg (hIn_ne_hOut hS).symm,
      inSec_of_vert hS (i := i) (VFCurve.vert_outC S i), if_pos (VFCurve.outC_mem_sector i)]
    norm_num

lemma cornerFace_corner {x : D} {i : Fin (n + 1)} (hx : x = S.inC i ∨ x = S.outC i) :
    ∃ i', M.cornerFace x = S.face i' := by
  rcases hx with rfl | rfl
  · exact ⟨i - 1, by unfold VFCurve.face; rw [S.same_face, sub_add_cancel]⟩
  · exact ⟨i, rfl⟩

lemma inSec_eq_of_cut_vert (hS : S.IsSimple) {x y : D} {i : Fin (n + 1)}
    (hx : M.vert x = S.vertex i) (h : S.cut.vert x = S.cut.vert y) : S.inSec x = S.inSec y := by
  have hy : M.vert y = S.vertex i := (VFCurve.vert_eq_of_cut_vert_eq h).symm.trans hx
  rw [inSec_of_vert hS hx, inSec_of_vert hS hy]
  have hiff : x ∈ S.sector i ↔ y ∈ S.sector i := by
    rw [← VFCurve.cut_vert_eq_outC_iff hS i x, ← VFCurve.cut_vert_eq_outC_iff hS i y, h]
  by_cases hs : x ∈ S.sector i
  · rw [if_pos hs, if_pos (hiff.1 hs)]
  · rw [if_neg hs, if_neg (fun h' => hs (hiff.2 h'))]

variable (S) in
open Classical in
 

noncomputable def cc (x : D) : D :=
  if h : ∃ i, M.vert x = S.vertex i then
    (if x ∈ S.sector h.choose then S.outC h.choose else S.inC h.choose)
  else x

lemma cc_eq (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    cc S x = if x ∈ S.sector i then S.outC i else S.inC i := by
  unfold cc
  have h : ∃ i, M.vert x = S.vertex i := ⟨i, hx⟩
  rw [dif_pos h]
  have hc : h.choose = i := hS.1 (h.choose_spec.symm.trans hx)
  rw [hc]

lemma cc_corner (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    cc S x = S.inC i ∨ cc S x = S.outC i := by
  rw [cc_eq hS hx]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma vert_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    M.vert (cc S x) = S.vertex i := by
  rcases cc_corner hS hx with h | h <;> rw [h]
  · rfl
  · exact VFCurve.vert_outC S i

lemma cut_vert_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.cut.vert (cc S x) = S.cut.vert x := by
  rw [cc_eq hS hx]
  split_ifs with hs
  · exact ((VFCurve.cut_vert_eq_outC_iff hS i x).2 hs).symm
  · exact ((VFCurve.cut_vert_eq_inC_iff hS i x).2 ⟨hx, hs⟩).symm

lemma cut_cornerFace_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.cut.cornerFace (cc S x) = if x ∈ S.sector i then S.hOut else S.hIn := by
  rw [cc_eq hS hx]
  split_ifs
  · exact cut_cornerFace_outC_eq_hOut hS i
  · exact cut_cornerFace_inC_eq_hIn hS i

end Hole

 

section Events

variable {n n' : ℕ} (S : M.VFCurve n) (S' : M.VFCurve n')

 

def Ev (t : ℕ) : Prop :=
  (t % 2 = 0 ∧ ∃ i, M.vert (sIn S' (t / 2)) = S.vertex i) ∨
    (t % 2 = 1 ∧ ∃ i, M.cornerFace (sOut S' (t / 2)) = S.face i)

instance : DecidablePred (Ev S S') := fun t => by unfold Ev; infer_instance

 
noncomputable def evIn (t : ℕ) : ℤ :=
  if t % 2 = 0 then 1 - S.inSec (sIn S' (t / 2)) else S.holeInd (sOut S' (t / 2))

 
noncomputable def evOut (t : ℕ) : ℤ :=
  if t % 2 = 0 then 1 - S.inSec (sOut S' (t / 2)) else S.holeInd (sIn S' (t / 2 + 1))

lemma Ev_two_mul (j : ℕ) : Ev S S' (2 * j) ↔ ∃ i, M.vert (sIn S' j) = S.vertex i := by
  unfold Ev
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  rw [h1, h2]
  simp

lemma Ev_two_mul_add_one (j : ℕ) :
    Ev S S' (2 * j + 1) ↔ ∃ i, M.cornerFace (sOut S' j) = S.face i := by
  unfold Ev
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2]
  simp

lemma evIn_two_mul (j : ℕ) : evIn S S' (2 * j) = 1 - S.inSec (sIn S' j) := by
  unfold evIn; rw [if_pos (by omega), show 2 * j / 2 = j by omega]

lemma evIn_two_mul_add_one (j : ℕ) : evIn S S' (2 * j + 1) = S.holeInd (sOut S' j) := by
  unfold evIn; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

lemma evOut_two_mul (j : ℕ) : evOut S S' (2 * j) = 1 - S.inSec (sOut S' j) := by
  unfold evOut; rw [if_pos (by omega), show 2 * j / 2 = j by omega]

lemma evOut_two_mul_add_one (j : ℕ) : evOut S S' (2 * j + 1) = S.holeInd (sIn S' (j + 1)) := by
  unfold evOut; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

lemma Ev_add (t : ℕ) : Ev S S' (t + 2 * (n' + 1)) ↔ Ev S S' t := by
  unfold Ev
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, sIn_add, sOut_add]

lemma evIn_add (t : ℕ) : evIn S S' (t + 2 * (n' + 1)) = evIn S S' t := by
  unfold evIn
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, sIn_add, sOut_add]

lemma evOut_add (t : ℕ) : evOut S S' (t + 2 * (n' + 1)) = evOut S S' t := by
  unfold evOut
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 + 1 = t / 2 + 1 + (n' + 1) := by omega
  have h3 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, h3, sIn_add, sOut_add]

 
theorem crossing_eq_sum (hS : S.IsSimple) :
    S'.crossing S.holeSet = ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (Ev S S'),
      (evOut S S' t - evIn S S' t) := by
  rw [VFCurve.crossing_holeSet hS S', Finset.sum_filter, sum_range_two_mul]
  have hL : ∑ j : Fin (n' + 1), ((S.holeInd (S'.inC j) + S.inSec (S'.inC j)) -
      (S.holeInd (S'.outC j) + S.inSec (S'.outC j))) =
      ∑ j ∈ Finset.range (n' + 1), ((S.holeInd (sIn S' j) + S.inSec (sIn S' j)) -
        (S.holeInd (sOut S' j) + S.inSec (sOut S' j))) := by
    rw [Finset.sum_range (fun j => (S.holeInd (sIn S' j) + S.inSec (sIn S' j)) -
        (S.holeInd (sOut S' j) + S.inSec (sOut S' j)))]
    simp only [sIn, sOut, Fin.cast_val_eq_self]
  rw [hL]
  have h1 : ∀ j, (if Ev S S' (2 * j) then evOut S S' (2 * j) - evIn S S' (2 * j) else 0) =
      S.inSec (sIn S' j) - S.inSec (sOut S' j) := by
    intro j
    rw [evOut_two_mul, evIn_two_mul]
    by_cases h : Ev S S' (2 * j)
    · rw [if_pos h]; ring
    · rw [if_neg h]
      have hn : ∀ i, M.vert (sIn S' j) ≠ S.vertex i := fun i hi => h ((Ev_two_mul S S' j).2 ⟨i, hi⟩)
      rw [inSec_of_not hn, inSec_of_not (by rw [vert_sOut]; exact hn)]
      ring
  have h2 : ∀ j, (if Ev S S' (2 * j + 1) then evOut S S' (2 * j + 1) - evIn S S' (2 * j + 1)
      else 0) = S.holeInd (sIn S' (j + 1)) - S.holeInd (sOut S' j) := by
    intro j
    rw [evOut_two_mul_add_one, evIn_two_mul_add_one]
    by_cases h : Ev S S' (2 * j + 1)
    · rw [if_pos h]
    · rw [if_neg h]
      have hn : ∀ i, M.cornerFace (sOut S' j) ≠ S.face i :=
        fun i hi => h ((Ev_two_mul_add_one S S' j).2 ⟨i, hi⟩)
      rw [holeInd_of_not hn, holeInd_of_not (by rw [← cornerFace_sOut]; exact hn)]
      ring
  simp only [h1, h2]
  have h3 : ∑ j ∈ Finset.range (n' + 1), (S.holeInd (sIn S' j) - S.holeInd (sIn S' (j + 1))) = 0 := by
    rw [Finset.sum_range_sub' (fun j => S.holeInd (sIn S' j))]
    have := sIn_add S' 0
    rw [zero_add] at this
    rw [this, sub_self]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Events

 

variable {n n' : ℕ} (S : M.VFCurve n) (S' : M.VFCurve n')

 
structure Gap where
  p : ℕ
  e : ℕ
  hp : Ev S S' p
  he : Ev S S' e
  hpe : p < e
  hle : e ≤ p + 2 * (n' + 1)
  hgap : ∀ s, p < s → s < e → ¬ Ev S S' s
  hne : evOut S S' p ≠ evIn S S' e

namespace Gap

variable {S S'} (G : Gap S S')

 
def a : ℕ := (G.p + 1) / 2

 
def b : ℕ := G.e / 2

 
def m : ℕ := G.b - G.a

lemma a_le_b : G.a ≤ G.b := by
  have := G.hpe; unfold a b; omega

lemma b_eq : G.b = G.a + G.m := by
  have := G.a_le_b; unfold m; omega

lemma m_le : G.m ≤ n' + 1 := by
  have := G.hpe; have := G.hle; unfold m a b; omega

lemma p_even (h : G.p % 2 = 0) : G.p = 2 * G.a := by
  unfold a; omega

lemma p_odd (h : G.p % 2 = 1) : G.p = 2 * (G.a - 1) + 1 ∧ 1 ≤ G.a := by
  unfold a; omega

lemma e_even (h : G.e % 2 = 0) : G.e = 2 * G.b := by
  unfold b; omega

lemma e_odd (h : G.e % 2 = 1) : G.e = 2 * G.b + 1 := by
  unfold b; omega

lemma not_both (h : G.m = 0) : ¬ (G.p % 2 = 0 ∧ G.e % 2 = 0) := by
  have := G.hpe; unfold m a b at h; omega

lemma m_eq_N (h : G.m = n' + 1) : G.p % 2 = 0 ∧ G.e % 2 = 0 := by
  have := G.hpe; have := G.hle; unfold m a b at h; omega

lemma nonS_vertex (k : ℕ) (hk : k ≤ G.m) (h0 : k ≠ 0 ∨ G.p % 2 = 1)
    (h1 : k ≠ G.m ∨ G.e % 2 = 1) : ∀ i, M.vert (sIn S' (G.a + k)) ≠ S.vertex i := by
  intro i hi
  have hpe := G.hpe
  have hb := G.b_eq
  refine G.hgap (2 * (G.a + k)) ?_ ?_ ((Ev_two_mul S S' _).2 ⟨i, hi⟩)
  · unfold a; omega
  · unfold b at hb; omega

lemma nonS_face (k : ℕ) (hk : k < G.m) : ∀ i, M.cornerFace (sOut S' (G.a + k)) ≠ S.face i := by
  intro i hi
  have hpe := G.hpe
  have hb := G.b_eq
  refine G.hgap (2 * (G.a + k) + 1) ?_ ?_ ((Ev_two_mul_add_one S S' _).2 ⟨i, hi⟩)
  · unfold a; omega
  · unfold b at hb; omega

lemma start_vertex (h : G.p % 2 = 0) : ∃ i, M.vert (sIn S' G.a) = S.vertex i := by
  have := G.hp
  rw [G.p_even h, Ev_two_mul] at this
  exact this

lemma end_vertex (h : G.e % 2 = 0) : ∃ i, M.vert (sIn S' G.b) = S.vertex i := by
  have := G.he
  rw [G.e_even h, Ev_two_mul] at this
  exact this

lemma start_face (h : G.p % 2 = 1) : ∃ i, M.cornerFace (sIn S' G.a) = S.face i := by
  obtain ⟨hp1, ha⟩ := G.p_odd h
  have := G.hp
  rw [hp1, Ev_two_mul_add_one, cornerFace_sOut, Nat.sub_add_cancel ha] at this
  exact this

lemma end_face (h : G.e % 2 = 1) : ∃ i, M.cornerFace (sOut S' G.b) = S.face i := by
  have := G.he
  rw [G.e_odd h, Ev_two_mul_add_one] at this
  exact this

lemma evOut_p_even (h : G.p % 2 = 0) : evOut S S' G.p = 1 - S.inSec (sOut S' G.a) := by
  rw [G.p_even h, evOut_two_mul]

lemma evOut_p_odd (h : G.p % 2 = 1) : evOut S S' G.p = S.holeInd (sIn S' G.a) := by
  obtain ⟨hp1, ha⟩ := G.p_odd h
  rw [hp1, evOut_two_mul_add_one, Nat.sub_add_cancel ha]

lemma evIn_e_even (h : G.e % 2 = 0) : evIn S S' G.e = 1 - S.inSec (sIn S' G.b) := by
  rw [G.e_even h, evIn_two_mul]

lemma evIn_e_odd (h : G.e % 2 = 1) : evIn S S' G.e = S.holeInd (sOut S' G.b) := by
  rw [G.e_odd h, evIn_two_mul_add_one]

 
lemma start_not_corner (hS : S.IsSimple) (h : G.p % 2 = 0) (i : Fin (n + 1)) :
    sOut S' G.a ≠ S.inC i ∧ sOut S' G.a ≠ S.outC i := by
  have key : ∀ x, (x = S.inC i ∨ x = S.outC i) → x = sOut S' G.a → False := by
    intro x hx hxe
    obtain ⟨i', hi'⟩ := cornerFace_corner (S := S) hx
    rw [hxe] at hi'
    have hpa := G.p_even h
    have hev : Ev S S' (G.p + 1) := by
      rw [hpa, Ev_two_mul_add_one]; exact ⟨i', hi'⟩
    have he1 : G.e = G.p + 1 := by
      by_contra hne'
      exact G.hgap (G.p + 1) (by omega) (by have := G.hpe; omega) hev
    have hodd : G.e % 2 = 1 := by omega
    have hb : G.b = G.a := by unfold b; omega
    apply G.hne
    rw [G.evOut_p_even h, G.evIn_e_odd hodd, hb,
      holeInd_corner hS (by rw [← hxe]; exact hx)]
  exact ⟨fun h' => key _ (Or.inl rfl) h'.symm, fun h' => key _ (Or.inr rfl) h'.symm⟩

 
lemma end_not_corner (hS : S.IsSimple) (h : G.e % 2 = 0) (i : Fin (n + 1)) :
    sIn S' G.b ≠ S.inC i ∧ sIn S' G.b ≠ S.outC i := by
  have key : ∀ x, (x = S.inC i ∨ x = S.outC i) → x = sIn S' G.b → False := by
    intro x hx hxe
    obtain ⟨i', hi'⟩ := cornerFace_corner (S := S) hx
    rw [hxe] at hi'
    have heb := G.e_even h
    have hb1 : 1 ≤ G.b := by have := G.hpe; omega
    have hev : Ev S S' (G.e - 1) := by
      rw [show G.e - 1 = 2 * (G.b - 1) + 1 by omega, Ev_two_mul_add_one, cornerFace_sOut,
        Nat.sub_add_cancel hb1]
      exact ⟨i', hi'⟩
    have hp1 : G.p = G.e - 1 := by
      by_contra hne'
      exact G.hgap (G.e - 1) (by have := G.hpe; omega) (by omega) hev
    have hodd : G.p % 2 = 1 := by omega
    have ha : G.a = G.b := by unfold a; omega
    apply G.hne
    rw [G.evOut_p_odd hodd, G.evIn_e_even h, ha, holeInd_corner hS (by rw [← hxe]; exact hx)]
  exact ⟨fun h' => key _ (Or.inl rfl) h'.symm, fun h' => key _ (Or.inr rfl) h'.symm⟩

 

 
noncomputable def aIn (k : ℕ) : D :=
  if k = 0 ∧ G.p % 2 = 0 then cc S (sOut S' (G.a + k)) else sIn S' (G.a + k)

 
noncomputable def aOut (k : ℕ) : D :=
  if k = G.m ∧ G.e % 2 = 0 then cc S (sIn S' (G.a + k)) else sOut S' (G.a + k)

 
lemma kind (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    (G.aIn k = sIn S' (G.a + k) ∧ G.aOut k = sOut S' (G.a + k) ∧
        ∀ i, M.vert (sIn S' (G.a + k)) ≠ S.vertex i) ∨
      (k = 0 ∧ G.p % 2 = 0 ∧ G.aIn k = cc S (sOut S' G.a) ∧ G.aOut k = sOut S' G.a ∧
        ∃ i, M.vert (sOut S' G.a) = S.vertex i) ∨
      (k = G.m ∧ G.e % 2 = 0 ∧ G.aIn k = sIn S' G.b ∧ G.aOut k = cc S (sIn S' G.b) ∧
        ∃ i, M.vert (sIn S' G.b) = S.vertex i) := by
  by_cases h0 : k = 0 ∧ G.p % 2 = 0
  · obtain ⟨rfl, hp0⟩ := h0
    right; left
    have hout : ¬ (0 = G.m ∧ G.e % 2 = 0) := fun h => G.not_both h.1.symm ⟨hp0, h.2⟩
    obtain ⟨i, hi⟩ := G.start_vertex hp0
    refine ⟨rfl, hp0, ?_, ?_, i, (vert_sOut S' _).trans hi⟩
    · unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    · unfold aOut; rw [if_neg hout, add_zero]
  · by_cases h1 : k = G.m ∧ G.e % 2 = 0
    · obtain ⟨hkm, he0⟩ := h1
      right; right
      refine ⟨hkm, he0, ?_, ?_, G.end_vertex he0⟩
      · unfold aIn; rw [if_neg h0, hkm, ← G.b_eq]
      · unfold aOut; rw [if_pos ⟨hkm, he0⟩, hkm, ← G.b_eq]
    · left
      refine ⟨by unfold aIn; rw [if_neg h0], by unfold aOut; rw [if_neg h1], ?_⟩
      exact G.nonS_vertex k hk (by omega) (by omega)

lemma aIn_of_ne (k : ℕ) (hk : k ≠ 0) : G.aIn k = sIn S' (G.a + k) := by
  unfold aIn; rw [if_neg (fun h => hk h.1)]

lemma aOut_of_ne (k : ℕ) (hk : k ≠ G.m) : G.aOut k = sOut S' (G.a + k) := by
  unfold aOut; rw [if_neg (fun h => hk h.1)]

lemma vert_aIn (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    M.vert (G.aIn k) = M.vert (sIn S' (G.a + k)) := by
  rcases G.kind hS k hk with ⟨h1, -, -⟩ | ⟨rfl, -, h1, -, i, hi⟩ | ⟨hkm, -, h1, -, -⟩
  · rw [h1]
  · rw [h1, vert_cc hS hi, ← hi, vert_sOut, add_zero]
  · rw [h1, hkm, ← G.b_eq]

 

 
noncomputable def bL : S.cut.Face := S.cut.cornerFace (G.aIn 0)

 
noncomputable def bR : S.cut.Face := S.cut.cornerFace (G.aOut G.m)

lemma bL_hole (hS : S.IsSimple) :
    (G.bL = S.hIn ∨ G.bL = S.hOut) ∧ evOut S S' G.p = if G.bL = S.hIn then 1 else 0 := by
  unfold bL
  by_cases hp0 : G.p % 2 = 0
  · obtain ⟨i, hi⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i := (vert_sOut S' _).trans hi
    have h0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    rw [h0, cut_cornerFace_cc hS hx, G.evOut_p_even hp0, inSec_of_vert hS hx]
    by_cases hs : sOut S' G.a ∈ S.sector i
    · rw [if_pos hs, if_pos hs, if_neg (hIn_ne_hOut hS).symm]
      exact ⟨Or.inr rfl, by norm_num⟩
    · rw [if_neg hs, if_neg hs, if_pos rfl]
      exact ⟨Or.inl rfl, by norm_num⟩
  · have hp1 : G.p % 2 = 1 := by omega
    have h0 : G.aIn 0 = sIn S' G.a := by
      unfold aIn; rw [if_neg (fun h => hp0 h.2), add_zero]
    obtain ⟨i, hi⟩ := G.start_face hp1
    rw [h0, G.evOut_p_odd hp1, holeInd_eq]
    exact ⟨cut_cornerFace_hole hS hi, rfl⟩

lemma bR_hole (hS : S.IsSimple) :
    (G.bR = S.hIn ∨ G.bR = S.hOut) ∧ evIn S S' G.e = if G.bR = S.hIn then 1 else 0 := by
  unfold bR
  by_cases he0 : G.e % 2 = 0
  · obtain ⟨i, hi⟩ := G.end_vertex he0
    have h0 : G.aOut G.m = cc S (sIn S' G.b) := by
      unfold aOut; rw [if_pos ⟨rfl, he0⟩, ← G.b_eq]
    rw [h0, cut_cornerFace_cc hS hi, G.evIn_e_even he0, inSec_of_vert hS hi]
    by_cases hs : sIn S' G.b ∈ S.sector i
    · rw [if_pos hs, if_pos hs, if_neg (hIn_ne_hOut hS).symm]
      exact ⟨Or.inr rfl, by norm_num⟩
    · rw [if_neg hs, if_neg hs, if_pos rfl]
      exact ⟨Or.inl rfl, by norm_num⟩
  · have he1 : G.e % 2 = 1 := by omega
    have h0 : G.aOut G.m = sOut S' G.b := by
      unfold aOut; rw [if_neg (fun h => he0 h.2), ← G.b_eq]
    obtain ⟨i, hi⟩ := G.end_face he1
    rw [h0, G.evIn_e_odd he1, holeInd_eq]
    exact ⟨cut_cornerFace_hole hS hi, rfl⟩

lemma holes (hS : S.IsSimple) :
    (G.bL = S.hOut ∧ G.bR = S.hIn) ∨ (G.bL = S.hIn ∧ G.bR = S.hOut) := by
  obtain ⟨hL, hLv⟩ := G.bL_hole hS
  obtain ⟨hR, hRv⟩ := G.bR_hole hS
  have hne := G.hne
  rw [hLv, hRv] at hne
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · rw [hL, hR] at hne; exact absurd rfl hne
  · exact Or.inr ⟨hL, hR⟩
  · exact Or.inl ⟨hL, hR⟩
  · rw [hL, hR] at hne; exact absurd rfl hne

lemma bL_ne_bR (hS : S.IsSimple) : G.bL ≠ G.bR := by
  rcases G.holes hS with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rw [hL, hR]
  · exact (hIn_ne_hOut hS).symm
  · exact hIn_ne_hOut hS

 

lemma same_vertex (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    S.cut.σ.SameCycle (G.aIn k) (G.aOut k) := by
  rcases G.kind hS k hk with ⟨h1, h2, h3⟩ | ⟨-, -, h1, h2, i, hi⟩ | ⟨-, -, h1, h2, i, hi⟩
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact (VFCurve.cut_vert_eq_iff_of_not h3 _).2 (vert_sOut S' _).symm
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact cut_vert_cc hS hi
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact (cut_vert_cc hS hi).symm

lemma ne' (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) : G.aIn k ≠ G.aOut k := by
  rcases G.kind hS k hk with ⟨h1, h2, -⟩ | ⟨-, hp0, h1, h2, i, hi⟩ | ⟨-, he0, h1, h2, i, hi⟩
  · rw [h1, h2]; exact S'.ne _
  · rw [h1, h2]
    have hnc := G.start_not_corner hS hp0 i
    rcases cc_corner hS hi with h | h <;> rw [h]
    · exact fun e => hnc.1 e.symm
    · exact fun e => hnc.2 e.symm
  · rw [h1, h2]
    have hnc := G.end_not_corner hS he0 i
    rcases cc_corner hS hi with h | h <;> rw [h]
    · exact hnc.1
    · exact hnc.2

lemma innerFace_eq (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) = S.cut.face (M.α (sOut S' (G.a + k))) := by
  rw [G.aOut_of_ne k (by omega), S.cut.cornerFace_eq]
  rfl

lemma nonS_face' (k : ℕ) (hk : k < G.m) : ∀ i, M.face (M.α (sOut S' (G.a + k))) ≠ S.face i :=
  fun i h => G.nonS_face k hk i (by rw [M.cornerFace_eq]; exact h)

lemma same_face (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) = S.cut.cornerFace (G.aIn (k + 1)) := by
  rw [G.innerFace_eq k hk, G.aIn_of_ne (k + 1) (by omega), S.cut.cornerFace_eq]
  refine (VFCurve.cut_face_eq_iff_of_not_mem (G.nonS_face' k hk) _).2 ?_
  show M.face (M.α (sOut S' (G.a + k))) = M.face (M.α (sIn S' (G.a + (k + 1))))
  rw [← M.cornerFace_eq, ← M.cornerFace_eq, cornerFace_sOut, ← add_assoc]

 
noncomputable def arc (hS : S.IsSimple) : S.cut.VFArc G.bL G.bR G.m where
  inC k := G.aIn k.val
  outC k := G.aOut k.val
  same_vertex k := G.same_vertex hS k.val (Nat.lt_succ_iff.1 k.isLt)
  ne k := G.ne' hS k.val (Nat.lt_succ_iff.1 k.isLt)
  start := by simp only [Fin.val_zero]; rfl
  stop := rfl
  same_face k := G.same_face k.val k.isLt

@[simp] lemma arc_inC (hS : S.IsSimple) (k : Fin (G.m + 1)) : (G.arc hS).inC k = G.aIn k.val := rfl

@[simp] lemma arc_outC (hS : S.IsSimple) (k : Fin (G.m + 1)) : (G.arc hS).outC k = G.aOut k.val :=
  rfl

lemma vertex_inj (hS : S.IsSimple) (hS' : S'.IsSimple) :
    Injective fun k : Fin (G.m + 1) => S.cut.vert (G.aIn k.val) := by
  have key : ∀ k1 k2 : ℕ, k1 < k2 → k2 ≤ G.m → S.cut.vert (G.aIn k1) ≠ S.cut.vert (G.aIn k2) := by
    intro k1 k2 h12 h2 heq
    have hM := VFCurve.vert_eq_of_cut_vert_eq heq
    rw [G.vert_aIn hS k1 (by omega), G.vert_aIn hS k2 h2] at hM
    have hm := G.m_le
    have hN := eq_add_of_mod_eq (mod_eq_of_vert hS' hM) (by omega) (by omega)
    have hk1 : k1 = 0 := by omega
    have hk2 : k2 = G.m := by omega
    have hmN : G.m = n' + 1 := by omega
    obtain ⟨hp0, he0⟩ := G.m_eq_N hmN
    subst hk1 hk2
    have hA0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    have hAm : G.aIn G.m = sIn S' G.a := by
      rw [G.aIn_of_ne _ (by omega), hmN, sIn_add]
    obtain ⟨i, hi⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i := (vert_sOut S' _).trans hi
    rw [hA0, hAm, cut_vert_cc hS hx] at heq
    have hsec := inSec_eq_of_cut_vert hS hx heq
    apply G.hne
    rw [G.evOut_p_even hp0, G.evIn_e_even he0, G.b_eq, hmN, sIn_add, hsec]
  intro k1 k2 h
  apply Fin.ext
  rcases lt_trichotomy k1.val k2.val with h' | h' | h'
  · exact absurd h (key _ _ h' (Nat.lt_succ_iff.1 k2.isLt))
  · exact h'
  · exact absurd h.symm (key _ _ h' (Nat.lt_succ_iff.1 k1.isLt))

lemma innerFace_inj (hS' : S'.IsSimple) :
    Injective fun k : Fin G.m => S.cut.cornerFace (G.aOut k.val) := by
  have key : ∀ k1 k2 : ℕ, k1 < k2 → k2 < G.m →
      S.cut.cornerFace (G.aOut k1) ≠ S.cut.cornerFace (G.aOut k2) := by
    intro k1 k2 h12 h2 heq
    rw [G.innerFace_eq k1 (by omega), G.innerFace_eq k2 h2] at heq
    have hM := (VFCurve.cut_face_eq_iff_of_not_mem (G.nonS_face' k1 (by omega)) _).1 heq
    rw [← M.cornerFace_eq, ← M.cornerFace_eq] at hM
    have hm := G.m_le
    have := eq_of_mod_eq (mod_eq_of_face hS' hM) (by omega) (by omega)
    omega
  intro k1 k2 h
  apply Fin.ext
  rcases lt_trichotomy k1.val k2.val with h' | h' | h'
  · exact absurd h (key _ _ h' k2.isLt)
  · exact h'
  · exact absurd h.symm (key _ _ h' k1.isLt)

lemma innerFace_ne (hS : S.IsSimple) (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) ≠ G.bL ∧ S.cut.cornerFace (G.aOut k) ≠ G.bR := by
  rw [G.innerFace_eq k hk]
  have h := VFCurve.cut_face_ne_new_of_not_mem (S := S) (G.nonS_face' k hk)
  have hh : ∀ F : S.cut.Face, (F = S.hIn ∨ F = S.hOut) →
      S.cut.face (M.α (sOut S' (G.a + k))) ≠ F := by
    rintro F (rfl | rfl)
    · exact h.1
    · exact h.2
  exact ⟨hh _ (G.bL_hole hS).1, hh _ (G.bR_hole hS).1⟩

lemma isSimple (hS : S.IsSimple) (hS' : S'.IsSimple) : (G.arc hS).IsSimple :=
  ⟨G.vertex_inj hS hS', G.innerFace_inj hS', fun k => G.innerFace_ne hS k.val k.isLt,
    G.bL_ne_bR hS⟩

lemma inner' (k : ℕ) (hk0 : 0 < k) (hkm : k < G.m) :
    ∀ i, M.vert (G.aIn k) ≠ S.vertex i := by
  rw [G.aIn_of_ne k (by omega)]
  exact G.nonS_vertex k hkm.le (Or.inl (by omega)) (Or.inl (by omega))

lemma start' (hS : S.IsSimple) (i : Fin (n + 1)) (hi : M.vert (G.aIn 0) = S.vertex i) :
    G.aIn 0 = S.inC i ∨ G.aIn 0 = S.outC i ∨
      (G.m = 0 ∧ (G.aOut G.m = S.inC i ∨ G.aOut G.m = S.outC i)) := by
  by_cases hp0 : G.p % 2 = 0
  · obtain ⟨i', hi'⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i' := (vert_sOut S' _).trans hi'
    have h0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    rw [h0] at hi ⊢
    have hii : i' = i := hS.1 ((vert_cc hS hx).symm.trans hi)
    subst hii
    rcases cc_corner hS hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have h0 : G.aIn 0 = sIn S' G.a := by
      unfold aIn; rw [if_neg (fun h => hp0 h.2), add_zero]
    rw [h0] at hi
    by_cases hme : G.m = 0 ∧ G.e % 2 = 0
    · right; right
      refine ⟨hme.1, ?_⟩
      have hb : G.b = G.a := by rw [G.b_eq, hme.1, add_zero]
      have hm : G.aOut G.m = cc S (sIn S' G.b) := by
        unfold aOut; rw [if_pos ⟨rfl, hme.2⟩, ← G.b_eq]
      rw [hm, hb]
      exact cc_corner hS hi
    · exfalso
      have := G.nonS_vertex 0 (Nat.zero_le _) (Or.inr (by omega)) (by omega)
      rw [add_zero] at this
      exact this i hi

lemma stop' (hS : S.IsSimple) (i : Fin (n + 1)) (hi : M.vert (G.aOut G.m) = S.vertex i) :
    G.aOut G.m = S.inC i ∨ G.aOut G.m = S.outC i ∨
      (G.m = 0 ∧ (G.aIn 0 = S.inC i ∨ G.aIn 0 = S.outC i)) := by
  by_cases he0 : G.e % 2 = 0
  · obtain ⟨i', hi'⟩ := G.end_vertex he0
    have h0 : G.aOut G.m = cc S (sIn S' G.b) := by
      unfold aOut; rw [if_pos ⟨rfl, he0⟩, ← G.b_eq]
    rw [h0] at hi ⊢
    have hii : i' = i := hS.1 ((vert_cc hS hi').symm.trans hi)
    subst hii
    rcases cc_corner hS hi' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have h0 : G.aOut G.m = sOut S' G.b := by
      unfold aOut; rw [if_neg (fun h => he0 h.2), ← G.b_eq]
    rw [h0, vert_sOut] at hi
    by_cases hmp : G.m = 0 ∧ G.p % 2 = 0
    · right; right
      refine ⟨hmp.1, ?_⟩
      have hb : G.b = G.a := by rw [G.b_eq, hmp.1, add_zero]
      have hm : G.aIn 0 = cc S (sOut S' G.a) := by
        unfold aIn; rw [if_pos ⟨rfl, hmp.2⟩, add_zero]
      rw [hm]
      rw [hb] at hi
      exact cc_corner hS ((vert_sOut S' _).trans hi)
    · exfalso
      have := G.nonS_vertex G.m le_rfl (by omega) (Or.inr (by omega))
      rw [← G.b_eq] at this
      exact this i hi

 
noncomputable def toCylArc (hS : S.IsSimple) (hS' : S'.IsSimple) : CylArc S where
  m := G.m
  bL := G.bL
  bR := G.bR
  arc := G.arc hS
  simple := G.isSimple hS hS'
  holes := G.holes hS
  inner k hk0 hkm i := G.inner' k.val hk0 hkm i
  start i hi := G.start' hS i hi
  stop i hi := G.stop' hS i hi

 

variable {τ : M.TorusCoords} {A : Finset D}

 
lemma apos_k (hτ : τ.IsGood) (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hS : S.IsSimple) {Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c))
    (k : ℕ) (hk : k ≤ G.m) :
    (∀ d ∈ A, S.cut.vert d = S.cut.vert (G.aIn k) →
        d ∈ S.cut.sectorOf (G.aIn k) (G.aOut k)) ∧
      (∀ e ∈ A, S.cut.vert (M.α e) = S.cut.vert (G.aIn k) →
        M.α e ∉ S.cut.sectorOf (G.aIn k) (G.aOut k)) ∧
      ((∀ i, M.vert (G.aIn k) ≠ S.vertex i) → ∃ d ∈ A, S.cut.vert d = S.cut.vert (G.aIn k)) := by
  
  have hZM : ∀ {d x : D}, S.cut.vert d = S.cut.vert x → M.vert d = M.vert x :=
    fun h => VFCurve.vert_eq_of_cut_vert_eq h
  
  have noA : ∀ i d, S.cut.vert d = S.cut.vert (S.inC i) → d ∉ A := by
    intro i d hv hdA
    obtain ⟨hdv, hds⟩ := (VFCurve.cut_vert_eq_inC_iff hS i d).1 hv
    exact hds ((TorusCoords.tight_local hτ hA S hSN i).2.1 d hdA hdv)
  have hQS : ∀ i, Q (S.outC i) - Q (S.inC i) = 1 :=
    fun i => TorusCoords.potential_tight hτ hA hQ S hSN i
  have hQS' : ∀ j, Q (sOut S' j) - Q (sIn S' j) = 1 :=
    fun j => TorusCoords.potential_tight hτ hA hQ S' hS'N (j : Fin (n' + 1))
  
  have one : ∀ {K : Finset D} {x : D}, (∀ d ∈ K, M.vert d = M.vert x) →
      ∑ d ∈ K, M.flow A d = 1 →
      (∀ d ∈ A, S.cut.vert d = S.cut.vert x → d ∈ K) ∧
        (∀ e ∈ A, S.cut.vert (M.α e) = S.cut.vert x → M.α e ∉ K) := by
    intro K x hK h1
    obtain ⟨h1A, h2A⟩ := hA.of_flow_sum_one hK h1
    exact ⟨fun d hd hv => h1A d hd (hZM hv), fun e he hv => h2A e he (hZM hv)⟩
  rcases G.kind hS k hk with ⟨h1, h2, h3⟩ | ⟨-, -, h1, h2, i, hi⟩ | ⟨-, he0, h1, h2, i, hi⟩
  · 
    set j := G.a + k
    rw [h1, h2]
    have hKeq : S.cut.sectorOf (sIn S' j) (sOut S' j) = M.sectorOf (sIn S' j) (sOut S' j) :=
      VFCurve.cut_sectorOf_of_not h3 (vert_sOut S' j).symm
    have hsum : ∑ d ∈ M.sectorOf (sIn S' j) (sOut S' j), M.flow A d = 1 := by
      rw [sum_sectorOf_eq M hQ (sameCycle_sIn_sOut S' j), hQS']
    have hK : ∀ d ∈ M.sectorOf (sIn S' j) (sOut S' j), M.vert d = M.vert (sIn S' j) :=
      fun d hd => vert_of_mem_sectorOf M hd
    obtain ⟨o1, o2⟩ := one hK hsum
    rw [hKeq]
    refine ⟨o1, o2, fun _ => ?_⟩
    obtain ⟨d, hdA, hds⟩ := (TorusCoords.tight_local hτ hA S' hS'N (j : Fin (n' + 1))).1
    have hdv : M.vert d = M.vert (sIn S' j) := VFCurve.mem_sector_vert hds
    refine ⟨d, hdA, (VFCurve.cut_vert_eq_iff_of_not (by rw [hdv]; exact h3) _).2 hdv⟩
  · 
    set x := sOut S' G.a
    rw [h1, h2]
    have hvx : M.vert (sIn S' G.a) = M.vert x := (vert_sOut S' _).symm
    obtain ⟨-, hQx⟩ := hA.potential_top_bot hQ (x1 := sIn S' G.a) (y1 := x) (x2 := S.inC i)
      (y2 := S.outC i) (hvx.trans hi) hvx (hvx.trans (hi.trans (VFCurve.vert_outC S i).symm))
      (hQS' G.a) (hQS i)
    obtain ⟨hQx', -⟩ := hA.potential_top_bot hQ (x1 := sIn S' G.a) (y1 := x) (x2 := S.inC i)
      (y2 := S.outC i) (hvx.trans hi) hvx (hvx.trans (hi.trans (VFCurve.vert_outC S i).symm))
      (hQS' G.a) (hQS i)
    have hsc : ∀ y, M.vert y = S.vertex i → M.σ.SameCycle y x := fun y hy =>
      (M.vert_eq_iff _ _).1 (hy.trans hi.symm)
    by_cases hs : x ∈ S.sector i
    · rw [cc_eq hS hi, if_pos hs, VFCurve.cut_sectorOf_outC_left hS i hs]
      have hsum : ∑ d ∈ M.sectorOf (S.inC i) x, M.flow A d = 1 := by
        rw [sum_sectorOf_eq M hQ (hsc _ rfl), ← hQx', hQS' G.a]
      have hK : ∀ d ∈ M.sectorOf (S.inC i) x, M.vert d = M.vert (S.outC i) := fun d hd =>
        (vert_of_mem_sectorOf M hd).trans (VFCurve.vert_outC S i).symm
      obtain ⟨o1, o2⟩ := one hK hsum
      refine ⟨o1, o2, fun h => absurd (VFCurve.vert_outC S i) (h i)⟩
    · rw [cc_eq hS hi, if_neg hs]
      have hKeq := VFCurve.cut_sectorOf_inC_left hS i hi hs
      have hsum : ∑ d ∈ M.sectorOf (S.outC i) x, M.flow A d = 0 := by
        rw [sum_sectorOf_eq M hQ (hsc _ (VFCurve.vert_outC S i)), hQx, sub_self]
      have hKA : ∀ d ∈ M.sectorOf (S.outC i) x, d ∉ A := by
        intro d hd
        rw [← hKeq] at hd
        exact noA i d (vert_of_mem_sectorOf S.cut hd)
      refine ⟨fun d hdA hv => absurd hdA (noA i d hv), fun e he _ => ?_,
        fun h => absurd rfl (h i)⟩
      rw [hKeq]
      exact of_flow_sum_zero hKA hsum e he
  · 
    set y := sIn S' G.b
    rw [h1, h2]
    have hnc := G.end_not_corner hS he0 i
    have hvy : M.vert y = M.vert (sOut S' G.b) := (vert_sOut S' _).symm
    obtain ⟨hQy, -⟩ := hA.potential_top_bot hQ (x1 := y) (y1 := sOut S' G.b) (x2 := S.inC i)
      (y2 := S.outC i) hi hvy (hi.trans (VFCurve.vert_outC S i).symm) (hQS' G.b) (hQS i)
    have hsc : ∀ z, M.vert z = S.vertex i → M.σ.SameCycle y z := fun z hz =>
      (M.vert_eq_iff _ _).1 (hi.trans hz.symm)
    by_cases hs : y ∈ S.sector i
    · rw [cc_eq hS hi, if_pos hs, VFCurve.cut_sectorOf_outC_right hS i hs hnc.2]
      have hsum : ∑ d ∈ M.sectorOf y (S.outC i), M.flow A d = 1 := by
        rw [sum_sectorOf_eq M hQ (hsc _ (VFCurve.vert_outC S i)), hQy, hQS i]
      have hK : ∀ d ∈ M.sectorOf y (S.outC i), M.vert d = M.vert y := fun d hd =>
        vert_of_mem_sectorOf M hd
      obtain ⟨o1, o2⟩ := one hK hsum
      exact ⟨o1, o2, fun h => absurd hi (h i)⟩
    · rw [cc_eq hS hi, if_neg hs]
      have hKeq := VFCurve.cut_sectorOf_inC_right hS i hi hs hnc.1
      have hyv : S.cut.vert y = S.cut.vert (S.inC i) :=
        (VFCurve.cut_vert_eq_inC_iff hS i y).2 ⟨hi, hs⟩
      have hsum : ∑ d ∈ M.sectorOf y (S.inC i), M.flow A d = 0 := by
        rw [sum_sectorOf_eq M hQ (hsc _ rfl), hQy, sub_self]
      have hKA : ∀ d ∈ M.sectorOf y (S.inC i), d ∉ A := by
        intro d hd
        rw [← hKeq] at hd
        exact noA i d ((vert_of_mem_sectorOf S.cut hd).trans hyv)
      refine ⟨fun d hdA hv => absurd hdA (noA i d (hv.trans hyv)), fun e he _ => ?_,
        fun h => absurd hi (h i)⟩
      rw [hKeq]
      exact of_flow_sum_zero hKA hsum e he

lemma apos (hτ : τ.IsGood) (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hS : S.IsSimple) (hS' : S'.IsSimple) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) : (G.toCylArc hS hS').APos A := by
  refine ⟨fun k d hd hv => ?_, fun k e he hv => ?_, fun k hk => ?_⟩
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).1 d hd hv
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).2.1 e he hv
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).2.2 hk

end Gap

end CylArcAux

namespace TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 
theorem exists_cylArc (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : M.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ CA : CylArc S, CA.APos A := by
  obtain ⟨Q, hQ0⟩ := M.exists_sigmaPotential ((M.balanced_iff_balancedN A).1 hA.balanced)
  have hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c) := fun c => by
    rw [M.flow_eq_flowN]; exact hQ0 c
  have hsum : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) ≠ 0 := by
    rw [← CylArcAux.crossing_eq_sum S S' hS, hτ.1 n' S' S.holeSet (VFCurve.holeSet_balanced hS),
      VFCurve.cls_holeSet hS τ]
    intro h
    apply hcross
    have hanti : det (τ.curveCls S') (τ.curveCls S) = - det (τ.curveCls S) (τ.curveCls S') := by
      unfold det; ring
    rw [hanti, h, neg_zero]
  obtain ⟨p, e, hp, he, hpe, hle, hgap, hne⟩ := exists_gap (by omega) (CylArcAux.Ev S S')
    (CylArcAux.evIn S S') (CylArcAux.evOut S S') (CylArcAux.Ev_add S S')
    (CylArcAux.evIn_add S S') (CylArcAux.evOut_add S S') hsum
  let G : CylArcAux.Gap S S' := ⟨p, e, hp, he, hpe, hle, hgap, hne⟩
  exact ⟨G.toCylArc hS hS', G.apos hτ hA hSN hS'N hS hS' hQ⟩

end TorusCoords

end GNW.CMap
end Source_TorusCylArc

section Source_TorusCylDiscBasic
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 
private lemma bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

namespace VFCurve

lemma hOut_ne_hIn (hS : S.IsSimple) : S.hOut ≠ S.hIn :=
  fun h => VFCurve.cut_cornerFace_inC_ne_outC hS 0 0 h.symm

lemma holeC_true (p : Fin (n + 1)) (t : ℕ) : S.holeC true p t = S.outC (p - (t : Fin (n + 1))) := rfl

lemma holeC_false (p : Fin (n + 1)) (t : ℕ) :
    S.holeC false p t = S.inC (p + 1 + (t : Fin (n + 1))) := rfl

lemma hole_true_eq_hOut : S.hole true = S.hOut := rfl

lemma hole_false_eq_hIn : S.hole false = S.hIn := rfl

lemma hole_injective (hS : S.IsSimple) {o o' : Bool} (h : S.hole o = S.hole o') : o = o' := by
  cases o <;> cases o'
  · rfl
  · rw [hole_false_eq_hIn, hole_true_eq_hOut] at h
    exact absurd h.symm (hOut_ne_hIn hS)
  · rw [hole_true_eq_hOut, hole_false_eq_hIn] at h
    exact absurd h (hOut_ne_hIn hS)
  · rfl

lemma cut_cornerFace_inC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.hole false := by
  rw [hole_false_eq_hIn]
  exact VFCurve.cut_cornerFace_inC hS i 0

lemma cut_cornerFace_outC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.hole true := by
  rw [hole_true_eq_hOut]
  exact VFCurve.cut_cornerFace_outC hS i 0

 
lemma cornerFace_inC_eq_face_pred (i : Fin (n + 1)) : M.cornerFace (S.inC i) = S.face (i - 1) :=
  (M.cornerFace_eq _).trans (S.face_α_inC i)

 
lemma cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)

 
lemma false_of_pair_cut_vert (hS : S.IsSimple) {i : Fin (n + 1)} {y z : D}
    (hy : y = S.inC i ∨ y = S.outC i) (hz : z = S.inC i ∨ z = S.outC i) (hne : y ≠ z)
    (hv : S.cut.vert y = S.cut.vert z) : False := by
  have h := cut_vert_inC_ne_outC hS i
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact hne rfl
  · exact h hv
  · exact h hv.symm
  · exact hne rfl

 
lemma exists_face_of_cut_cornerFace_hole {x : D} {o : Bool} (h : S.cut.cornerFace x = S.hole o) :
    ∃ p, M.cornerFace x = S.face p := by
  by_contra hno
  push Not at hno
  have hz : ∀ i, M.face (M.α x) ≠ S.face i := fun i hi => hno i ((M.cornerFace_eq x).trans hi)
  have h2 := VFCurve.cut_face_ne_new_of_not_mem (S := S) hz
  have e : S.cut.face (M.α x) = S.cut.cornerFace x := (S.cut.cornerFace_eq x).symm
  rw [e, h] at h2
  cases o
  · rw [hole_false_eq_hIn] at h2
    exact h2.1 rfl
  · rw [hole_true_eq_hOut] at h2
    exact h2.2 rfl

lemma holeC_mem_S (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    ∃ j, S.holeC o p t = S.inC j ∨ S.holeC o p t = S.outC j := by
  cases o
  · exact ⟨_, Or.inl (holeC_false p t)⟩
  · exact ⟨_, Or.inr (holeC_true p t)⟩

lemma holeC_inj (hS : S.IsSimple) {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (ht : t ≤ n) (ht' : t' ≤ n)
    (h : S.holeC o p t = S.holeC o p t') : t = t' := by
  cases o
  · simp only [holeC_false] at h
    have h1 := (add_right_inj (p + 1)).1 (VFCurve.inC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1
  · simp only [holeC_true] at h
    have h1 := sub_right_inj.1 (VFCurve.outC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1

lemma holeC_ne (hS : S.IsSimple) {o o' : Bool} (ho : o ≠ o') (p p' : Fin (n + 1)) (t t' : ℕ) :
    S.holeC o p t ≠ S.holeC o' p' t' := by
  cases o <;> cases o'
  · exact absurd rfl ho
  · rw [holeC_false, holeC_true]
    exact VFCurve.inC_ne_outC hS _ _
  · rw [holeC_true, holeC_false]
    exact (VFCurve.inC_ne_outC hS _ _).symm
  · exact absurd rfl ho

 
lemma exists_holeC (o : Bool) (p i : Fin (n + 1)) :
    ∃ t ≤ n, S.holeC o p t = if o then S.outC i else S.inC i := by
  cases o
  · refine ⟨(i - p - 1).val, Nat.lt_succ_iff.1 (i - p - 1).isLt, ?_⟩
    rw [holeC_false, Fin.cast_val_eq_self]
    exact congrArg S.inC (by abel)
  · refine ⟨(p - i).val, Nat.lt_succ_iff.1 (p - i).isLt, ?_⟩
    rw [holeC_true, Fin.cast_val_eq_self, sub_sub_cancel]
    rfl

lemma cut_cornerFace_holeC (hS : S.IsSimple) (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.cut.cornerFace (S.holeC o p t) = S.hole o := by
  cases o
  · rw [holeC_false]
    exact cut_cornerFace_inC_eq_hole hS _
  · rw [holeC_true]
    exact cut_cornerFace_outC_eq_hole hS _

lemma holeC_mod (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p (t + (n + 1)) = S.holeC o p t := by
  have h : ((t + (n + 1) : ℕ) : Fin (n + 1)) = (t : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mod_right])
  simp only [holeC, h]

end VFCurve

namespace CylArc

variable (CA : CylArc S)

lemma eS_le : CA.eS ≤ 1 := by
  unfold eS; split_ifs <;> omega

lemma eE_le : CA.eE ≤ 1 := by
  unfold eE; split_ifs <;> omega

lemma exists_of_eS_eq_one (h : CA.eS = 1) :
    ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  by_contra hc
  unfold eS at h
  split_ifs at h
  all_goals first | omega | contradiction

lemma eS_eq_one_of (h : ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i) : CA.eS = 1 := by
  unfold eS
  split_ifs
  all_goals rfl

lemma not_exists_of_eS_eq_zero (h : CA.eS = 0) :
    ¬ ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  intro hc
  unfold eS at h
  split_ifs at h

lemma exists_of_eE_eq_one (h : CA.eE = 1) :
    ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  by_contra hc
  unfold eE at h
  split_ifs at h

lemma eE_eq_one_of
    (h : ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i) :
    CA.eE = 1 := by
  unfold eE
  split_ifs
  all_goals rfl

lemma not_exists_of_eE_eq_zero (h : CA.eE = 0) :
    ¬ ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  intro hc
  unfold eE at h
  split_ifs at h

lemma zero_eq_last_of_m (hm : CA.m = 0) : (0 : Fin (CA.m + 1)) = Fin.last CA.m :=
  Fin.ext (by simp [hm])

lemma bL_eq_hole (hS : S.IsSimple) : CA.bL = S.hole CA.oL := by
  rcases CA.holes with ⟨h1, -⟩ | ⟨h1, -⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, VFCurve.hole_true_eq_hOut]
    exact h1
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, VFCurve.hole_false_eq_hIn]
    exact h1

lemma bR_eq_hole (hS : S.IsSimple) : CA.bR = S.hole (!CA.oL) := by
  rcases CA.holes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, Bool.not_true, VFCurve.hole_false_eq_hIn]
    exact h2
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, Bool.not_false, VFCurve.hole_true_eq_hOut]
    exact h2

lemma oL_eq_of_bL (hS : S.IsSimple) {o : Bool} (h : CA.bL = S.hole o) : CA.oL = o :=
  VFCurve.hole_injective hS ((CA.bL_eq_hole hS).symm.trans h)

lemma oL_eq_of_bR (hS : S.IsSimple) {o : Bool} (h : CA.bR = S.hole o) : CA.oL = !o := by
  have := VFCurve.hole_injective hS ((CA.bR_eq_hole hS).symm.trans h)
  rw [← this, Bool.not_not]

lemma cornerFace_inC_zero (hS : S.IsSimple) : M.cornerFace (CA.arc.inC 0) = S.face CA.pL := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.start.trans (CA.bL_eq_hole hS))
  unfold pL
  split_ifs
  all_goals exact Classical.choose_spec h

lemma cornerFace_outC_last (hS : S.IsSimple) :
    M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face CA.pR := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.stop.trans (CA.bR_eq_hole hS))
  unfold pR
  split_ifs
  all_goals exact Classical.choose_spec h

lemma inC_zero_eq_holeC (hS : S.IsSimple) (h : CA.eS = 1) : CA.arc.inC 0 = S.holeC CA.oL CA.pL 0 := by
  have hp := CA.cornerFace_inC_zero hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eS_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pL := hp
    rw [ho, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp

lemma outC_last_eq_holeC (hS : S.IsSimple) (h : CA.eE = 1) :
    CA.arc.outC (Fin.last CA.m) = S.holeC (!CA.oL) CA.pR 0 := by
  have hp := CA.cornerFace_outC_last hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eE_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bR hS (o := false) (CA.arc.stop.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, Bool.not_true, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bR hS (o := true) (CA.arc.stop.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pR := hp
    rw [ho, Bool.not_false, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp

lemma inC_zero_not_S (h : CA.eS = 0) (i : Fin (n + 1)) :
    CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i := by
  have hc := CA.not_exists_of_eS_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩

lemma outC_last_not_S (h : CA.eE = 0) (i : Fin (n + 1)) :
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i := by
  have hc := CA.not_exists_of_eE_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩

 
lemma arc_eq_S (hS : S.IsSimple) {k : Fin (CA.m + 1)} {i : Fin (n + 1)} {x : D}
    (hx : x = CA.arc.inC k ∨ x = CA.arc.outC k) (hxS : x = S.inC i ∨ x = S.outC i) :
    (x = CA.arc.inC 0 ∧ CA.eS = 1) ∨ (x = CA.arc.outC (Fin.last CA.m) ∧ CA.eE = 1) := by
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hxv : M.vert x = S.vertex i := by
    rcases hxS with rfl | rfl
    · rfl
    · exact VFCurve.vert_outC S i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := by
    rcases hx with rfl | rfl
    · exact hxv
    · exact (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).trans hxv
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, hxS⟩⟩
    · by_cases hm : CA.m = 0
      · have hl := CA.zero_eq_last_of_m hm
        rw [hl] at hxS
        exact Or.inr ⟨by rw [hl], CA.eE_eq_one_of ⟨i, hxS⟩⟩
      · exfalso
        rcases CA.start i hkv with h1 | h1 | h1
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inl h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inr h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact hm h1.1
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    have hm : CA.m ≠ 0 := fun h => hk0 (by simp [h])
    rcases hx with rfl | rfl
    · exfalso
      rcases CA.stop i hkv' with h1 | h1 | h1
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inl h1) (CA.arc.ne _) (hZv _)
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inr h1) (CA.arc.ne _) (hZv _)
      · exact hm h1.1
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, hxS⟩⟩

 
lemma holeC_L_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC CA.oL CA.pL t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) CA.oL CA.pL t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega
  · rw [CA.outC_last_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not _) _ _ _ _ he

 
lemma holeC_R_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC (!CA.oL) CA.pR t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) (!CA.oL) CA.pR t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not _).symm _ _ _ _ he
  · rw [CA.outC_last_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega

 

lemma disc_σ_inC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.inC k) = S.cut.σ (CA.arc.outC k) :=
  VFArc.cut_σ_inC CA.simple k

lemma disc_σ_outC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.outC k) = S.cut.σ (CA.arc.inC k) :=
  VFArc.cut_σ_outC CA.simple k

lemma disc_σ_of_not_arc {x : D} (hx : ¬ CA.IsArcC x) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (A := CA.arc) fun k => ⟨fun h => hx ⟨k, Or.inl h⟩, fun h => hx ⟨k, Or.inr h⟩⟩

 
lemma disc_φ_of_not_cut {z : D} (hz : ¬ CA.IsCutC (M.α z)) : CA.disc.φ z = M.φ z := by
  have h1 : ¬ CA.IsArcC (M.α z) := fun h => hz (Or.inr h)
  have h2 : ∀ i, M.α z ≠ S.inC i ∧ M.α z ≠ S.outC i := fun i =>
    ⟨fun h => hz (Or.inl ⟨i, Or.inl h⟩), fun h => hz (Or.inl ⟨i, Or.inr h⟩)⟩
  show CA.disc.σ (M.α z) = M.σ (M.α z)
  rw [CA.disc_σ_of_not_arc h1, VFCurve.cut_σ_of_ne h2]

lemma disc_pow_eq_of_not_cut {d : D} {t : ℕ} (H : ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := fun j hj =>
  pow_apply_eq_of_agree M.φ CA.disc.φ d j (fun k hk => CA.disc_φ_of_not_cut (H k (by omega)))

lemma disc_pow_eq_of_not_cut' {d : D} {t : ℕ}
    (H : ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have e := ih (by omega)
    have hc : ¬ CA.IsCutC (M.α ((M.φ ^ j) d)) := by
      rw [← e]; exact H j (by omega)
    rw [pow_succ', Perm.mul_apply, e, CA.disc_φ_of_not_cut hc, pow_succ', Perm.mul_apply]

 
lemma walkTo_iff (d y : D) : CA.WalkTo d y ↔
    ∃ t : ℕ, (M.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d)) := by
  constructor
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut' H
    refine ⟨t, by rw [← E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [← E k hk.le]
    exact H k hk
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut H
    refine ⟨t, by rw [E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [E k hk.le]
    exact H k hk

 

 
lemma onFace_of_hole {z : D} (h : S.cut.face z = S.hOut ∨ S.cut.face z = S.hIn) :
    CA.arc.OnFace z := by
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases h with h | h
  · exact Or.inl (h.trans hL.symm)
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inl (h.trans hL.symm)

 
lemma disc_cornerFace_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) :
    CA.disc.cornerFace x = CA.disc.cornerFace (CA.arc.inC 0) := by
  rw [CA.disc.cornerFace_eq x]
  apply (VFArc.cut_face_eq_bnd_iff CA.simple _).2
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact CA.onFace_of_hole (Or.inr ((S.cut.cornerFace_eq (S.inC i)).symm.trans
      (VFCurve.cut_cornerFace_inC hS i 0)))
  · exact CA.onFace_of_hole (Or.inl ((S.cut.cornerFace_eq (S.outC i)).symm.trans
      (VFCurve.cut_cornerFace_outC hS i 0)))
  · exact VFArc.onFace_α_inC (A := CA.arc) k
  · exact VFArc.onFace_α_outC (A := CA.arc) k

lemma split_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : CA.Split x := by
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨i, VFCurve.vert_outC S i⟩
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inr ⟨k, CA.arc.vert_outC k⟩

 
lemma disc_face_of_ne (hS : S.IsSimple) {z : D}
    (hz : CA.disc.face z ≠ CA.disc.cornerFace (CA.arc.inC 0)) (w : D) :
    CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z := by
  have h1 : ¬ CA.arc.OnFace z := fun h => hz ((VFArc.cut_face_eq_bnd_iff CA.simple z).2 h)
  have h2 : ∀ i, M.face z ≠ S.face i := by
    intro i hi
    apply h1
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact CA.onFace_of_hole (Or.inr h)
    · exact CA.onFace_of_hole (Or.inl h)
  rw [eq_comm (a := CA.disc.face w), VFArc.cut_face_eq_iff_of_not_onFace CA.simple h1 w,
    VFCurve.cut_face_eq_iff_of_not_mem h2 w, eq_comm]

 

lemma UO_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UO k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = true) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = false) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq hi).trans (VFCurve.vert_outC S i)
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exfalso
      rw [h1] at hi
      exact hio hi
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bL hS (o := true)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exact (hk0 (by simp [hm])).elim

lemma UI_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UI k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = false) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = true) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := VFCurve.vert_eq_of_cut_vert_eq hi
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bL hS (o := false)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [h1] at hi
      exact hio hi.symm
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi.symm
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi.symm
    · exact (hk0 (by simp [hm])).elim

lemma UO_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = true) : CA.UO 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_true] at h
  exact ⟨_, congrArg S.cut.vert h⟩

lemma UI_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = false) : CA.UI 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_false] at h
  exact ⟨_, congrArg S.cut.vert h⟩

lemma UO_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = false) : CA.UO (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_false, VFCurve.holeC_true] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩

lemma UI_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = true) : CA.UI (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_true, VFCurve.holeC_false] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩

end CylArc

end GNW.CMap
end Source_TorusCylDiscBasic
