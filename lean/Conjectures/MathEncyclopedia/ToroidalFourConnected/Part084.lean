import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part044
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part055
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part077
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part082
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part083
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixArc
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace TorusCoords

variable {τ : M.TorusCoords}

namespace SixData

variable (E : SixData τ)

 
theorem exists_peakArc (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hM : M.IsTorus)
    {Q : Finset D} {hQ : τ.cover.Face → ℤ} (hQf : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hQpos : PosCross E.S Q) (hQh : τ.IsHeight Q hQ) (hQL : ∀ k, hQ (τ.lGap E.S k).1 = k)
    (hQR : ∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1)
    (hQlev : ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
      τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
      τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1) :
    ∃ CA : CylArc E.S, CA.bL = E.S.hOut ∧ CA.bR = E.S.hIn ∧
      ∃ p : ℕ, p < CA.m ∧ (∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k) ∧
        ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k := by
  let C : E.ArcCtx := ⟨hτ, hZ, Q, hQ, hQf, hQ1, hQpos, hQh, hQL, hQR, hQlev⟩
  obtain ⟨A⟩ := C.exists_stripArc
  exact A.exists_cylArc

end SixData

end TorusCoords

end GNW.CMap
end Source_TorusSixArc

section Source_DiscL2Top
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 
lemma l2_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := l2_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy

 
lemma exists_tight_prefix {G : PGraph V} {l : List V} {x y : V} (hl : G.IsPathFT l x y)
    (S : Set V) (hy : y ∈ S) :
    ∃ l' z, l' <+: l ∧ G.IsPathFT l' x z ∧ z ∈ S ∧ ∀ w ∈ l', w ∈ S → w = z := by
  obtain ⟨l1, a, l2, hsplit, ha, h1⟩ := l2_first_split (· ∈ S) l ⟨y, hl.last_mem, hy⟩
  subst hsplit
  refine ⟨l1 ++ [a], a, ⟨l2, by simp⟩, hl.split.1, ha, ?_⟩
  intro w hw hwS
  rcases List.mem_append.1 hw with hw | hw
  · exact absurd hwS (h1 w hw)
  · exact List.mem_singleton.1 hw

section reduceFree

variable {n : ℕ} (D : PDisc V n)

 
noncomputable def freeW : Finset V :=
  insert D.ω (D.Γ.verts.filter fun x => x ≠ D.ω ∧ ∃ i, D.ReachOff ∅ (D.t i) x)

lemma freeW_sub : D.freeW ⊆ D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact D.ω_mem
  · exact (Finset.mem_filter.1 hx).1

lemma t_ne_ω' (i : Fin n) : D.t i ≠ D.ω := fun h => D.Γ.adj_ne (D.t_adj i) h.symm

lemma freeW_t (i : Fin n) : D.t i ∈ D.freeW ↔ (i : ℕ) < n := by
  refine ⟨fun _ => i.isLt, fun _ => Finset.mem_insert_of_mem (Finset.mem_filter.2
    ⟨D.Γ.adj_mem' (D.t_adj i), D.t_ne_ω' i, i, Relation.ReflTransGen.refl⟩)⟩

 
lemma mem_freeW_of_reach {i : Fin n} {x : V} (h : D.ReachOff ∅ (D.t i) x) : x ∈ D.freeW := by
  by_cases hx : D.t i = x
  · rw [← hx]; exact (D.freeW_t i).2 i.isLt
  · obtain ⟨h1, -⟩ := D.Γ.reachIn_mem_right h hx
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1.1, h1.2.1, i, h⟩)

 
lemma freeW_hcon : ∀ x ∈ D.freeW, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < n ∧
    D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) x := by
  intro x hx hxω
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hxω
  obtain ⟨-, -, i, hr⟩ := Finset.mem_filter.1 h
  refine ⟨i, i.isLt, ?_⟩
  have key : ∀ y, D.ReachOff ∅ (D.t i) y → D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) y := by
    intro y hy
    unfold ReachOff PGraph.ReachIn at hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      refine Relation.ReflTransGen.tail ih ⟨hbc.1, ⟨D.mem_freeW_of_reach hb, hbc.2.1.2.1⟩,
        ⟨D.mem_freeW_of_reach (Relation.ReflTransGen.tail hb hbc), hbc.2.2.2.1⟩⟩
  exact key x hr

 
lemma freeW_closed {x y : V} (hx : x ∈ D.freeW) (hxω : x ≠ D.ω) (hxy : D.Γ.adj x y)
    (hyω : y ≠ D.ω) : y ∈ D.freeW := by
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hxω
  obtain ⟨-, -, i, hr⟩ := Finset.mem_filter.1 h
  exact D.mem_freeW_of_reach (Relation.ReflTransGen.tail hr
    ⟨hxy, (D.Γ.reachIn_mem_of_mem hr ⟨D.Γ.adj_mem' (D.t_adj i), D.t_ne_ω' i, by simp⟩),
      ⟨D.Γ.adj_mem' hxy, hyω, by simp⟩⟩)

 
noncomputable def freeSub (hn : 0 < n) : PDisc V n :=
  D.sub D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t

 
lemma freeW_reach {A : Set V} (hA : ∀ z ∈ A, z ≠ D.ω) {x y : V} (hx : x ∈ D.freeW)
    (hxω : x ≠ D.ω) (h : D.Γ.ReachIn A x y) : y ∈ D.freeW := by
  have key : y ∈ D.freeW ∧ y ≠ D.ω := by
    unfold PGraph.ReachIn at h
    induction h with
    | refl => exact ⟨hx, hxω⟩
    | @tail b c _ hbc ih =>
      exact ⟨D.freeW_closed ih.1 ih.2 hbc.1 (hA c hbc.2.2), hA c hbc.2.2⟩
  exact key.1

 
lemma free_att (hn : 0 < n) {S : Finset V} (hSW : S ⊆ D.freeW) (hωS : D.ω ∈ S) {u : V}
    (hu : u ∈ D.Γ.verts \ S) :
    (u ∈ D.freeW ∧ (D.freeSub hn).Γ.comp S u = D.Γ.comp S u ∧
      (D.freeSub hn).Γ.att S u = D.Γ.att S u) ∨ (u ∉ D.freeW ∧ D.Γ.att S u = ∅) := by
  have hind : (D.freeSub hn).Γ.InducedIn D.Γ :=
    sub_inducedIn D D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t
  have hA : ∀ z ∈ (↑(D.Γ.verts \ S) : Set V), z ≠ D.ω := fun z hz h =>
    (Finset.mem_sdiff.1 hz).2 (h ▸ hωS)
  have huω : u ≠ D.ω := hA u hu
  by_cases huW : u ∈ D.freeW
  · left
    have hcomp : ∀ w ∈ D.Γ.comp S u, w ∈ (D.freeSub hn).Γ.verts := fun w hw =>
      D.freeW_reach hA huW huω (D.Γ.mem_comp.1 hw).2
    obtain ⟨h1, h2⟩ := hind.comp_att_eq huW hcomp
    refine ⟨huW, h1, ?_⟩
    rw [h2]
    apply Finset.filter_true_of_mem
    intro p hp
    exact hSW (D.Γ.att_subset S u hp)
  · right
    refine ⟨huW, ?_⟩
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
    have hwW : w ∉ D.freeW := by
      intro hwW
      have hwω : w ≠ D.ω := hA w (D.Γ.comp_subset S u hw)
      exact huW (D.freeW_reach hA hwW hwω (D.Γ.reachIn_symm (D.Γ.mem_comp.1 hw).2))
    by_cases hpω : p = D.ω
    · subst hpω
      obtain ⟨i, hi⟩ := D.t_all w (D.Γ.adj_symm hwp)
      exact hwW (hi ▸ (D.freeW_t i).2 i.isLt)
    · exact hwW (D.freeW_closed (hSW hpS) hpω (D.Γ.adj_symm hwp)
        (hA w (D.Γ.comp_subset S u hw)))

end reduceFree

 
theorem reduceFree {n : ℕ} (hn : 0 < n) (D : PDisc V n) :
    ∃ D' : PDisc V n, D'.NoFree ∧ D'.Γ.InducedIn D.Γ ∧ D'.ω = D.ω ∧ (∀ i, D'.t i = D.t i) ∧
      (∀ {π : Pairing n} (L : D.Linkage π), ∃ L' : D'.Linkage π, ∀ i, L'.path i = L.path i) ∧
      (∀ {π : Pairing n} (L' : D'.Linkage π), ∃ L : D.Linkage π, (∀ i, L.path i = L'.path i) ∧
        (L'.IsTutte → L.IsTutte) ∧ (∀ c, L'.Ctrl c → L.Ctrl c)) := by
  have hind : (D.freeSub hn).Γ.InducedIn D.Γ :=
    sub_inducedIn D D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t
  have hω : (D.freeSub hn).ω = D.ω := rfl
  have ht : ∀ i, (D.freeSub hn).t i = D.t i := fun i => congrArg D.t (Fin.ext rfl)
  refine ⟨D.freeSub hn, ?_, hind, hω, ht, ?_, ?_⟩
  · 
    intro x hx hxω
    obtain ⟨i, -, hr⟩ := D.freeW_hcon x hx hxω
    refine ⟨i, ?_⟩
    show (D.freeSub hn).Γ.ReachIn _ ((D.freeSub hn).t i) x
    rw [ht i]
    have key : ∀ y, D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) y →
        (D.freeSub hn).Γ.ReachIn {z | z ∈ (D.freeSub hn).Γ.verts ∧ z ≠ (D.freeSub hn).ω ∧
          z ∉ (∅ : Set V)} (D.t i) y := by
      intro y hy
      unfold PGraph.ReachIn at hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail ih ⟨⟨hbc.1, hbc.2.1.1, hbc.2.2.1⟩,
          ⟨hbc.2.1.1, hbc.2.1.2, by simp⟩, ⟨hbc.2.2.1, hbc.2.2.2, by simp⟩⟩
    exact key x hr
  · intro π L
    refine ⟨L.restrictTo (D₁ := D.freeSub hn) hω ht hind ?_, fun i => rfl⟩
    intro i x hx
    show x ∈ D.freeW
    have hp := L.isPath i
    obtain ⟨l1, l2, hsplit, h1, -⟩ := hp.exists_split hx
    refine D.mem_freeW_of_reach (i := i) ?_
    refine h1.reachIn ?_
    intro z hz
    have hz' : z ∈ L.path i := by
      rw [hsplit]
      rcases List.mem_append.1 hz with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (by simp)
    exact ⟨hp.mem_verts hz', fun h => L.avoid i (h ▸ hz'), by simp⟩
  · intro π L'
    have hS : (L'.transfer hω ht hind).S = L'.S := L'.transfer_S hω ht hind
    have hSW : L'.S ⊆ D.freeW := fun x hx => L'.S_verts hx
    have hωS : D.ω ∈ L'.S := L'.ω_mem_S
    refine ⟨L'.transfer hω ht hind, fun i => rfl, ?_, ?_⟩
    · intro hT u hu
      rw [hS] at hu ⊢
      rcases D.free_att hn hSW hωS hu with ⟨huW, -, ha⟩ | ⟨-, ha⟩
      · rw [← ha]
        exact hT u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
      · rw [ha]; simp
    · intro c hC u hu hex
      rw [hS] at hu hex ⊢
      rcases D.free_att hn hSW hωS hu with ⟨huW, hc, ha⟩ | ⟨-, ha⟩
      · rw [← ha]
        obtain ⟨w, hw, hwc⟩ := hex
        rw [← hc] at hw
        have hwW : w ∈ D.freeW := (D.freeSub hn).Γ.mem_verts_of_mem_comp hw
        have hwc' : w ∈ (D.freeSub hn).seg c := by
          rcases Nat.lt_or_ge ((c : ℕ) + 1) n with h | h
          · have := D.sub_seg_lt D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl
              D.freeW_t D.freeW_hcon hwW c h hwc
            exact this
          · have := D.sub_seg_ge D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl
              D.freeW_t D.freeW_hcon hwW c h hwc
            have e : (⟨n - 1, by omega⟩ : Fin n) = c := Fin.ext (by have := c.isLt; simp; omega)
            rw [e] at this
            exact this
        exact hC u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩) ⟨w, hw, hwc'⟩
      · rw [ha]; simp

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

lemma mod_two_cases {a n : ℕ} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

 
def rTop (j : ℕ) : Fin (2 * (j + 2)) := ⟨(j + 4) % (2 * (j + 2)), Nat.mod_lt _ (by omega)⟩

 
abbrev eTop (j : ℕ) : Equiv.Perm (Fin (2 * (j + 2))) := finRotate (2 * (j + 2)) ^ ((rTop j : ℕ))

lemma eTop_val (j : ℕ) (x : Fin (2 * (j + 2))) :
    (eTop j x : ℕ) = ((x : ℕ) + j + 4) % (2 * (j + 2)) := by
  rw [Pairing.val_rot]
  unfold rTop
  simp only
  rw [Nat.add_mod_mod, Nat.add_assoc]

lemma foldNat_val (k : ℕ) (hk : 2 ≤ k) (x : Fin (2 * k)) :
    ((Pairing.fold k hk).π x : ℕ) = foldNat k x := rfl

set_option maxHeartbeats 2000000 in
 
lemma fold_rot (j : ℕ) (i : Fin (2 * (j + 2))) :
    eTop j ((parP j).π i) = (Pairing.fold (j + 2) (by omega)).π (eTop j i) := by
  apply Fin.ext
  rw [eTop_val, foldNat_val, eTop_val]
  have hi := i.isLt
  have hp := parP_val j i
  generalize hpv : (((parP j).π i : Fin (2 * j + 2 + 2)) : ℕ) = pv at hp
  rw [mod_two_cases (show (i : ℕ) + j + 4 < 2 * (2 * (j + 2)) by omega)]
  have hpvlt : pv < 2 * (j + 2) := by rw [← hpv]; exact ((parP j).π i).isLt
  rw [mod_two_cases (show pv + j + 4 < 2 * (2 * (j + 2)) by omega)]
  unfold foldNat
  split_ifs at hp ⊢ <;> first | contradiction | omega

lemma eTop_symm_eq (j : ℕ) {x y : Fin (2 * (j + 2))} (h : ((y : ℕ) + j + 4) % (2 * (j + 2)) = x) :
    (eTop j).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [eTop_val]; exact h.symm

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

 
theorem lemma2_aux (j : ℕ) (D : PDisc V (2 * (j + 2))) (Ld : D.Linkage (Pairing.direct (j + 2)))
    (Lf : D.Linkage (Pairing.fold (j + 2) (by omega))) :
    ∃ L : D.Linkage (Pairing.fold (j + 2) (by omega)), L.IsTutte ∧
      L.Ctrl ⟨2 * (j + 2) - 1, by omega⟩ ∧ L.Ctrl ⟨j + 2 - 1, by omega⟩ := by
  obtain ⟨D', hfree', -, -, -, hdown, hup⟩ := reduceFree (n := 2 * (j + 2)) (by omega) D
  obtain ⟨Ld', -⟩ := hdown Ld
  obtain ⟨Lf', -⟩ := hdown Lf
  have hKfree : (D'.rotate (rTop j)).NoFree := noFree_rotate _ _ hfree'
  have hKt : ∀ x, (D'.rotate (rTop j)).t x = D'.t (eTop j x) := fun x => rfl
  let Lp : (D'.rotate (rTop j)).Linkage (parP j) :=
    Lf'.relabel (D₂ := D'.rotate (rTop j)) rfl rfl (eTop j) hKt (fold_rot j)
  
  have hlast : D'.Γ.IsPathFT (Ld'.path ⟨j + 1, by omega⟩) (D'.t ⟨j + 1, by omega⟩)
      (D'.t ⟨j + 2, by omega⟩) := by
    have h := Ld'.isPath ⟨j + 1, by omega⟩
    have e : (Pairing.direct (j + 2)).π ⟨j + 1, by omega⟩ = ⟨j + 2, by omega⟩ :=
      Fin.ext (by rw [direct_val]; simp; omega)
    rw [e] at h; exact h
  have hKseg : (D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩ = D'.seg ⟨j + 2, by omega⟩ := by
    show D'.seg (eTop j ⟨2 * j + 2, by omega⟩) = _
    congr 1; apply Fin.ext; rw [eTop_val]
    rw [mod_two_cases (by simp; omega)]; simp; split_ifs <;> omega
  have hzseg0 : D'.t ⟨j + 2, by omega⟩ ∈ (D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩ := by
    rw [hKseg]; exact D'.t_mem_seg _
  obtain ⟨A'', z, hpre, hA''p, hzS, htS⟩ :=
    exists_tight_prefix hlast ((D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩) hzseg0
  let A : ℕ → List V := fun l => if l = j + 2 then A'' else
    if h : l - 1 < 2 * (j + 2) then Ld'.path ⟨l - 1, h⟩ else []
  have hsub : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 2), ∀ x ∈ A l, x ∈ Ld'.path ⟨l - 1, by omega⟩ := by
    intro l h1 h2 x hx
    by_cases hl : l = j + 2
    · subst hl
      simp only [A, ↓reduceIte] at hx
      exact hpre.subset hx
    · have hl' : l - 1 < 2 * (j + 2) := by omega
      simp only [A, hl, hl', ↓reduceIte, ↓reduceDIte] at hx
      exact hx
  have hA : AFam j (D'.rotate (rTop j)) A z := by
    refine ⟨?_, ?_, hzS, ?_, ?_, ?_⟩
    · intro l h1 h2
      have hl : l ≠ j + 2 := by omega
      have hl' : l - 1 < 2 * (j + 2) := by omega
      simp only [A, hl, hl', ↓reduceIte, ↓reduceDIte]
      have h := Ld'.isPath ⟨l - 1, hl'⟩
      have e1 : (D'.rotate (rTop j)).t ⟨aSrc j l, aSrc_lt h2⟩ = D'.t ⟨l - 1, hl'⟩ := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val]
        unfold aSrc; simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega
      have e2 : (D'.rotate (rTop j)).t ⟨aTgt j l, aTgt_lt j l⟩ =
          D'.t ((Pairing.direct (j + 2)).π ⟨l - 1, hl'⟩) := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val, direct_val]
        unfold aTgt; simp only
        split_ifs with h3
        · rw [mod_two_cases (by omega)]; split_ifs <;> omega
        · rw [mod_two_cases (by omega)]; split_ifs <;> omega
      rw [e1, e2]; exact h
    · simp only [A, ↓reduceIte]
      have e : (D'.rotate (rTop j)).t ⟨2 * j + 1, by omega⟩ = D'.t ⟨j + 1, by omega⟩ := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val]
        simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega
      rw [e]; exact hA''p
    · intro x hx hxs
      simp only [A, ↓reduceIte] at hx
      exact htS x hx hxs
    · intro l h1 h2 hω
      exact Ld'.avoid ⟨l - 1, by omega⟩ (hsub l h1 h2 _ hω)
    · intro l l' h1 h2 h1' h2' hll'
      have hd := Ld'.disj ⟨l - 1, by omega⟩ ⟨l' - 1, by omega⟩
        (fun h => hll' (by have := congrArg Fin.val h; simp at this; omega))
        (fun h => by have := congrArg Fin.val h; rw [direct_val] at this; simp at this; omega)
      exact fun x hx1 hx2 => hd (hsub l h1 h2 x hx1) (hsub l' h1' h2' x hx2)
  obtain ⟨L, hLT, hLB, hLTT⟩ := l2final_all j (D'.rotate (rTop j)) hKfree Lp A z hA
  
  have ht'' : ∀ i, D'.t i = (D'.rotate (rTop j)).t ((eTop j).symm i) := by
    intro i; rw [hKt, Equiv.apply_symm_apply]
  have hP' : ∀ i, (eTop j).symm ((Pairing.fold (j + 2) (by omega)).π i) =
      (parP j).π ((eTop j).symm i) := by
    intro i; rw [Equiv.symm_apply_eq, fold_rot, Equiv.apply_symm_apply]
  let L' : D'.Linkage (Pairing.fold (j + 2) (by omega)) :=
    L.relabel (D₂ := D') rfl rfl (eTop j).symm ht'' hP'
  have hL'T : L'.IsTutte :=
    (Linkage.relabel_isTutte (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP').2 hLT
  have hL'1 : L'.Ctrl ⟨2 * (j + 2) - 1, by omega⟩ := by
    refine (Linkage.relabel_ctrl (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP' _).2 ?_
    rw [eTop_symm_eq j (y := tIdx j) (by
      unfold tIdx; split_ifs with hj
      · subst hj; rfl
      · simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega)]
    exact hLTT
  have hL'2 : L'.Ctrl ⟨j + 2 - 1, by omega⟩ := by
    refine (Linkage.relabel_ctrl (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP' _).2 ?_
    rw [eTop_symm_eq j (y := ⟨2 * j + 1, by omega⟩) (by
      simp only
      rw [mod_two_cases (by omega)]; split_ifs <;> omega)]
    exact hLB
  obtain ⟨L'', -, hT'', hC''⟩ := hup L'
  exact ⟨L'', hT'' hL'T, hC'' _ hL'1, hC'' _ hL'2⟩

end PDisc

end GNW
end Source_DiscL2Top

section Source_TorusFiveDiscWConcrete
open Classical

namespace GNW.Five

open GNW FiveW FiveFlip

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

 
lemma wc_path {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (t : ℕ) (g : ℕ → α), g 0 = a ∧ g t = b ∧ (∀ j < t, r (g j) (g (j + 1))) ∧
      (∀ i ≤ t, ∀ j ≤ t, g i = g j → i = j) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun j hj => absurd hj (by omega),
      fun i hi j hj _ => by omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t, g, h0, ht, hs, hi⟩ := ih
    by_cases hc : ∃ i ≤ t, g i = c
    · obtain ⟨i, hit, rfl⟩ := hc
      exact ⟨i, g, h0, rfl, fun j hj => hs j (by omega),
        fun i1 h1 j1 h2 e => hi i1 (by omega) j1 (by omega) e⟩
    · push Not at hc
      refine ⟨t + 1, fun j => if j ≤ t then g j else c, by simp [h0], by simp, ?_, ?_⟩
      · intro j hj
        by_cases hj1 : j + 1 ≤ t
        · simp only [if_pos hj1, if_pos (show j ≤ t by omega)]
          exact hs j (by omega)
        · have : j = t := by omega
          subst this
          simp only [le_refl, if_true, if_neg hj1]
          rw [ht]; exact hbc
      · intro i hi' j hj e
        simp only at e
        split_ifs at e with h1 h2 h2
        · exact hi i h1 j h2 e
        · exact absurd e (hc i h1)
        · exact absurd e.symm (hc j h2)
        · omega

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

lemma wc_term_p {d : ℕ} (hd : d < Sh.h) : Sh.term (Sh.bN + d) = Sh.p (Sh.r₁ + d) := by
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hj : Sh.bN + d < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + d + 1 - Sh.bN = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = Sh.r₁ + d by push_cast; ring]
  exact Sh.refL_p (by omega) (by omega)

lemma wc_term_q {d : ℕ} (hd : d < Sh.h) : Sh.term (Sh.nT - 1 - d) = Sh.q (Sh.r₁ + d) := by
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hnT : Sh.nT = Sh.nL + Sh.h := rfl
  have hnL : Sh.nL = Sh.bN + Sh.h + Sh.tN := rfl
  have hj1 : Sh.nL ≤ Sh.nT - 1 - d := by omega
  have hj2 : Sh.nT - 1 - d < Sh.nT := by have := Sh.hh; omega
  have he := (Sh.eIdx_right hj1 hj2).1
  unfold term
  rw [if_neg (by omega), he, show Sh.nT - (Sh.nT - 1 - d) = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = Sh.r₁ + d by push_cast; ring]
  exact Sh.refR_q (by omega) (by omega)

lemma wc_term_eb (hb : Sh.bN = 1) : Sh.term 0 = Sh.eb := by
  have hj : 0 < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, hb]
  unfold mid
  rw [show Sh.r₁ - 1 + ((0 + 1 - 1 : ℕ) : ℤ) = Sh.r₁ - 1 by simp]
  exact Sh.refL_eb

lemma wc_term_et (ht : Sh.tN = 1) : Sh.term (Sh.bN + Sh.h) = Sh.et := by
  have hb := Sh.bN_le
  have hj : Sh.bN + Sh.h < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + Sh.h + 1 - Sh.bN = Sh.h + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((Sh.h + 1 : ℕ) : ℤ) = Sh.r₁ + Sh.h by push_cast; ring]
  exact Sh.refL_et

lemma wc_nT : Sh.nT = 2 * Sh.h + Sh.bN + Sh.tN := by
  unfold nT nL; ring

end Shape

namespace RowGraph

namespace JDisc

variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)

 
def jE (a c : Rg.X) : Prop := a ∈ Rg.Jset gs ge ∧ c = Rg.next a

 
lemma wc_t_p {d : ℕ} (hd : d < JD.Sh.h) :
    JD.D.t ⟨JD.Sh.bN + d, by rw [JD.Sh.wc_nT]; have := JD.Sh.tN_le; omega⟩ =
      JR.p (JR.r₁ + d) := by
  rw [JD.t_eq, JD.Sh.wc_term_p hd, JD.p_eq, JD.r₁_eq]

lemma wc_t_q {d : ℕ} (hd : d < JD.Sh.h) :
    JD.D.t ⟨JD.Sh.nT - 1 - d, by have := JD.Sh.hh; rw [JD.Sh.wc_nT]; omega⟩ =
      JR.q (JR.r₁ + d) := by
  rw [JD.t_eq, JD.Sh.wc_term_q hd, JD.q_eq, JD.r₁_eq]

lemma wc_seg_R {x : Rg.X} (hx : JR.Seg x) : x ∈ JD.Sh.R := (JD.mem_R x).2 (Or.inr (Or.inr hx))

lemma wc_mem_R {x : Rg.X} (hx : x ∈ Rg.Jset gs ge) : x ∈ JD.Sh.R := JD.wc_seg_R (JR.seg_of_mem hx)

lemma wc_next_R {x : Rg.X} (hx : x ∈ Rg.Jset gs ge) : Rg.next x ∈ JD.Sh.R :=
  JD.wc_seg_R (JR.seg_next_of_mem hx)

 
lemma wc_p_noin {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) (x : Rg.X) :
    ¬ jE (gs := gs) (ge := ge) x (JR.p i) := by
  rintro ⟨hx, he⟩
  have hx' := (JR.mem x).1 hx
  have hr : Rg.row x = i := by rw [← Rg.row_next x, ← he]; exact JR.hp i h1 h2
  rw [hr] at hx'
  have e1 : x = Rg.prv (JR.p i) := by rw [he, prv_next]
  have e2 := dist_prv (JR.p i)
  rw [← e1] at e2
  omega

 
lemma wc_q_notmem {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) :
    JR.q i ∉ Rg.Jset gs ge := by
  intro hm
  have := (JR.mem _).1 hm
  rw [JR.hq i h1 h2, dist_self] at this
  omega

 
lemma wc_q_prv {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) :
    Rg.prv (JR.q i) ∈ Rg.Jset gs ge := by
  have hpr := JR.hp i h1 h2
  have hqr := JR.hq i h1 h2
  have hpq := JR.hpq i h1 h2
  refine (JR.mem _).2 ?_
  rw [row_prv, hqr]
  have e1 := dist_add (g := JR.p i) (h := JR.q i) (h' := Rg.prv (JR.q i)) (hpr.trans hqr.symm)
    (row_prv _).symm
  have e2 := dist_antisymm (g := JR.q i) (h := Rg.prv (JR.q i)) (row_prv _).symm
  rw [dist_prv] at e1 e2
  exact ⟨h1, h2, by omega, by omega⟩

 

 
theorem wc_cover {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    (hJ : ∀ z, JR.Inner z → Rg.Inner Pm Qm z) {j : Fin JD.Sh.nT} {p : ℕ}
    (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)} (L : (JD.D.splitEnd j p hp).Linkage Q)
    (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j) := by
  set S := L.S.image (JD.D.splitProj j) with hSdef
  have hA := PDisc.splitEnd_A_mem_S hp L
  have hB := PDisc.splitEnd_B_mem_S hp L
  have hTS : JD.D.Γ.IsTutte S := PDisc.splitEnd_isTutte hp hA hB hT
  have hωL : (JD.D.splitEnd j p hp).ω ∈ L.S := by
    unfold PDisc.Linkage.S
    exact @Finset.mem_insert_self _ (fun a b => Classical.propDecidable (a = b)) _ _
  have hωS : JD.D.ω ∈ S := Finset.mem_image.2 ⟨some JD.D.ω, hωL, rfl⟩
  have htS : ∀ i, JD.D.t i ∈ S := by
    intro i
    obtain ⟨i', hi'⟩ := PDisc.ws_t_of_old (D := JD.D) (j := j) i
    have := linkage_t_mem_S L i'
    rw [PDisc.splitEnd_t, hi'] at this
    exact Finset.mem_image.2 ⟨_, this, rfl⟩
  have htermS : ∀ x, (∃ k < JD.Sh.nT, JD.Sh.term k = x) → x ∈ S := by
    rintro x ⟨k, hk, rfl⟩
    have := htS ⟨k, hk⟩
    rwa [JD.t_eq] at this
  have hR : ∀ v ∈ JD.D.Γ.verts, v ∉ S → v ∈ JD.Sh.R := by
    intro v hv hvS
    rw [JD.verts, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact absurd hωS hvS
    · exact hv
  have hinner : ∀ v ∈ JD.D.Γ.verts, v ∉ S → JR.Inner v := by
    intro v hv hvS
    rcases (JD.mem_R v).1 (hR v hv hvS) with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd (htermS _ (JD.Sh.term_eb hbe)) hvS
    · exact absurd (htermS _ (JD.Sh.term_et hte)) hvS
    · have hpr := JR.hp _ h1 h2
      have hqr := JR.hq _ h1 h2
      have h1' : JD.Sh.r₁ ≤ Rg.row v := by rw [JD.r₁_eq]; exact h1
      have h2' : Rg.row v < JD.Sh.r₁ + JD.Sh.h := by rw [JD.r₁_eq, JD.h_eq]; exact h2
      have e3 : Rg.dist (JR.p (Rg.row v)) v ≠ 0 := by
        intro h0
        have := eq_of_dist hpr h0
        obtain ⟨k, hk, hkt⟩ := JD.Sh.term_p h1' h2'
        rw [JD.p_eq] at hkt
        exact hvS (htermS _ ⟨k, hk, hkt.trans this⟩)
      have e4 : Rg.dist v (JR.q (Rg.row v)) ≠ 0 := by
        intro h0
        have := eq_of_dist hqr.symm h0
        obtain ⟨k, hk, hkt⟩ := JD.Sh.term_q h1' h2'
        rw [JD.q_eq] at hkt
        exact hvS (htermS _ ⟨k, hk, hkt.trans this.symm⟩)
      exact ⟨h1, h2, by omega, by omega⟩
  obtain ⟨T, hT4, hTout⟩ := Fr.covers_T hRP
  refine JD.D.Γ.dspans_cover G hG S hTS Fr.proj (fun v hv hvS y hy => ?_) (fun v hv hvS => ?_)
  · obtain ⟨w, hvw, hpw⟩ := Fr.lift_adj v y hy
    have hin := hinner v hv hvS
    exact ⟨w, (JD.adj v w (hR v hv hvS) (JD.inner_adj v w hin hvw)).2 hvw, hpw⟩
  · refine ⟨T, hT4, fun u hu w hw h => ?_⟩
    obtain ⟨hwv, hwS⟩ := JD.D.Γ.dspans_comp_verts hw
    exact hTout w (hJ w (hinner w hwv hwS)) (h ▸ hu)

 

section E

variable {JD}

lemma wc_hadjE (a c : Rg.X) (h : jE (gs := gs) (ge := ge) a c) : JD.D.Γ.adj a c := by
  obtain ⟨ha, rfl⟩ := h
  exact (JD.adj _ _ (JD.wc_mem_R ha) (JD.wc_next_R ha)).2 (Fr.adj_next a)

lemma wc_hωE (a : Rg.X) : ¬ jE (gs := gs) (ge := ge) a JD.D.ω := by
  rintro ⟨ha, he⟩
  exact JD.ω_not (he ▸ JD.wc_next_R ha)

lemma wc_in_iff (c : Rg.X) : (∃ x, jE (gs := gs) (ge := ge) x c) ↔ Rg.prv c ∈ Rg.Jset gs ge := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [prv_next]
  · intro h; exact ⟨_, h, (next_prv c).symm⟩

lemma wc_out_iff (a : Rg.X) : (∃ w, jE (gs := gs) (ge := ge) a w) ↔ a ∈ Rg.Jset gs ge :=
  ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

 
lemma wc_hbalE (a : Rg.X) (ha : ∀ i, JD.D.t i ≠ a) :
    (∃ x, jE (gs := gs) (ge := ge) x a) ↔ ∃ w, jE (gs := gs) (ge := ge) a w := by
  rw [wc_in_iff, wc_out_iff]
  have hh := JD.h_eq
  have hnot : ∀ d : ℕ, d < JR.h → a ≠ JR.p (JR.r₁ + d) ∧ a ≠ JR.q (JR.r₁ + d) := by
    intro d hd
    refine ⟨fun e => ha _ ((JD.wc_t_p (d := d) (by omega)).trans e.symm),
      fun e => ha _ ((JD.wc_t_q (d := d) (by omega)).trans e.symm)⟩
  constructor
  · intro hm
    obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hm
    rw [row_prv] at h1 h2 h3 h4
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = Rg.row a - JR.r₁ :=
      ⟨(Rg.row a - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hq := (hnot d (by omega)).2
    rw [show JR.r₁ + (d : ℤ) = Rg.row a by omega] at hq
    have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row a)) (h := Rg.prv a) (h' := a)
      (hpr.trans (row_prv a).symm) (row_prv a)
    have e2 := dist_add (g := Rg.prv a) (h := a) (h' := JR.q (Rg.row a)) (row_prv a) hqr.symm
    have e3 := dist_antisymm (g := a) (h := Rg.prv a) (row_prv a).symm
    rw [dist_prv] at e3
    have e4 : Rg.dist a (JR.q (Rg.row a)) ≠ 0 := fun h0 => hq (eq_of_dist hqr.symm h0)
    exact (JR.mem _).2 ⟨h1, h2, by omega, by omega⟩
  · intro hm
    obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hm
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = Rg.row a - JR.r₁ :=
      ⟨(Rg.row a - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hp' := (hnot d (by omega)).1
    rw [show JR.r₁ + (d : ℤ) = Rg.row a by omega] at hp'
    have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row a)) (h := a) (h' := Rg.prv a) hpr (row_prv a).symm
    have e2 := dist_add (g := Rg.prv a) (h := a) (h' := JR.q (Rg.row a)) (row_prv a) hqr.symm
    have e3 := dist_antisymm (g := a) (h := Rg.prv a) (row_prv a).symm
    rw [dist_prv] at e1 e3
    have e4 : Rg.dist (JR.p (Rg.row a)) a ≠ 0 := fun h0 => hp' (eq_of_dist hpr h0).symm
    refine (JR.mem _).2 ⟨by rw [row_prv]; exact h1, by rw [row_prv]; exact h2, ?_, ?_⟩
    · rw [row_prv]; omega
    · rw [row_prv]; omega

 
lemma wc_classify (i : Fin JD.Sh.nT) :
    (JD.Sh.bN ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h →
      (∃ w, jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧ ∀ x, ¬ jE (gs := gs) (ge := ge) x (JD.D.t i)) ∧
    (JD.Sh.bN + JD.Sh.h + JD.Sh.tN ≤ i.val →
      (∃ x, jE (gs := gs) (ge := ge) x (JD.D.t i)) ∧ ∀ w, ¬ jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧
    ((i.val < JD.Sh.bN ∨ (JD.Sh.bN + JD.Sh.h ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + JD.Sh.tN)) →
      (∀ w, ¬ jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧
        ∀ x, ¬ jE (gs := gs) (ge := ge) x (JD.D.t i)) := by
  have hb := JD.Sh.bN_le
  have ht := JD.Sh.tN_le
  have hnT := JD.Sh.wc_nT
  have hh := JD.h_eq
  have hiN := i.isLt
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · set d := i.val - JD.Sh.bN with hd
    have hi : i = ⟨JD.Sh.bN + d, by omega⟩ := Fin.ext (show i.val = JD.Sh.bN + d by omega)
    rw [hi, JD.wc_t_p (by omega)]
    refine ⟨⟨_, JR.p_mem (by omega) (by omega), rfl⟩, fun x => ?_⟩
    exact wc_p_noin (by omega) (by omega) x
  · set d := JD.Sh.nT - 1 - i.val with hd
    have hi : i = ⟨JD.Sh.nT - 1 - d, by omega⟩ :=
      Fin.ext (show i.val = JD.Sh.nT - 1 - d by omega)
    rw [hi, JD.wc_t_q (by omega)]
    refine ⟨⟨_, wc_q_prv (by omega) (by omega), (next_prv _).symm⟩, fun w ⟨hw, _⟩ => ?_⟩
    exact wc_q_notmem (by omega) (by omega) hw
  · have hrow : Rg.row (JD.D.t i) = JR.r₁ - 1 ∨ Rg.row (JD.D.t i) = JR.r₁ + JR.h := by
      rcases h1 with h1 | ⟨h1, h2⟩
      · have hb1 : JD.Sh.bN = 1 := by omega
        have hi : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi, JD.t_eq, JD.Sh.wc_term_eb hb1, JD.Sh.heb, JD.r₁_eq]
        left; rfl
      · have ht1 : JD.Sh.tN = 1 := by omega
        have hi : i = ⟨JD.Sh.bN + JD.Sh.h, by omega⟩ :=
          Fin.ext (show i.val = JD.Sh.bN + JD.Sh.h by omega)
        rw [hi, JD.t_eq, JD.Sh.wc_term_et ht1, JD.Sh.het, JD.r₁_eq, JD.h_eq]
        right; rfl
    refine ⟨fun w ⟨hw, _⟩ => ?_, fun x ⟨hx, he⟩ => ?_⟩
    · have := (JR.mem _).1 hw
      omega
    · have := (JR.mem _).1 hx
      have hr : Rg.row x = Rg.row (JD.D.t i) := by rw [he, Rg.row_next]
      omega

end E

 

lemma wc_path_J {gs ge : Rg.X} (h : Rg.Reach gs ge) :
    ∃ (t : ℕ) (g : ℕ → Rg.X), g 0 = gs ∧ g t = ge ∧ (∀ j < t, Rg.arc (g j) (g (j + 1))) ∧
      (∀ i ≤ t, ∀ j ≤ t, g i = g j → i = j) ∧ ∀ j ≤ t, g j ∈ Rg.Jset gs ge := by
  obtain ⟨t, g, h0, ht, hs, hi⟩ := wc_path h
  refine ⟨t, g, h0, ht, hs, hi, fun j hj => ⟨?_, ?_⟩⟩
  · have key : ∀ j, j ≤ t → Rg.Reach gs (g j) := by
      intro j
      induction j with
      | zero => intro _; rw [h0]; exact Relation.ReflTransGen.refl
      | succ j ih => intro hj1; exact (ih (by omega)).tail (hs j (by omega))
    exact key j hj
  · have key : ∀ m, ∀ j, j + m = t → Rg.Reach (g j) ge := by
      intro m
      induction m with
      | zero => intro j hj; rw [show j = t by omega, ht]; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro j hj
        exact Relation.ReflTransGen.head (hs j (by omega)) (ih (j + 1) (by omega))
    exact key (t - j) j (by omega)

 

 


theorem witness_plus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR)
    (hp0 : JR.p (Rg.row Pm) = Rg.next Pm) (hpt : JR.p (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (a b : ℕ) (hab : a < b) (hbh : b < JD.Sh.h),
      (a : ℤ) = Rg.row Pm - JR.r₁ ∧ (b : ℤ) = Rg.row Qm - JR.r₁ ∧
      ∃ p, ∃ hp : JD.D.SplitOK ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ p,
      ∃ (Q : Pairing (JD.Sh.nT + 1)) (L : (JD.D.splitEnd ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ p hp).Linkage Q),
        L.IsTutte ∧
        (∀ k (hk : k < JD.Sh.h), (Q.π ⟨if k < a then JD.Sh.bN + k else JD.Sh.bN + k + 1, by
            have := JD.Sh.wc_nT; split_ifs <;> omega⟩).val =
          JD.Sh.bN + JD.Sh.h + JD.Sh.tN + 1 + (JD.Sh.h - 1 - k)) ∧
        (∀ i : Fin (JD.Sh.nT + 1), (i.val < JD.Sh.bN ∨ i.val = JD.Sh.bN + a ∨
          (JD.Sh.bN + JD.Sh.h + 1 ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + 1 + JD.Sh.tN)) →
          Q.π i = i) ∧
        ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩) := by
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have hreach : Rg.Reach (Rg.next Pm) (Rg.next Qm) := hRP.2.2.1
  have hh := JD.h_eq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = Rg.row Pm - JR.r₁ :=
    ⟨(Rg.row Pm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = Rg.row Qm - JR.r₁ :=
    ⟨(Rg.row Qm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hab : a < b := by omega
  have hbh : b < JD.Sh.h := by omega
  obtain ⟨t, g, h0, ht, hs, hi, hJ⟩ := wc_path_J hreach
  have ht1 : 1 ≤ t := by
    by_contra h'
    have : t = 0 := by omega
    subst this
    have := congrArg Rg.row (h0.symm.trans ht)
    rw [Rg.row_next, Rg.row_next] at this
    omega
  have hcl := fun i => wc_classify (gs := Rg.next Pm) (ge := Rg.next Qm) (JD := JD) i
  have hu0 : g 0 = JD.D.t ⟨JD.Sh.bN + a, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := by
    rw [h0, JD.wc_t_p (d := a) (by omega), show JR.r₁ + (a : ℤ) = Rg.row Pm by omega, hp0]
  have hut : g t = JD.D.t ⟨JD.Sh.bN + b, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := by
    rw [ht, JD.wc_t_p (d := b) (by omega), show JR.r₁ + (b : ℤ) = Rg.row Qm by omega, hpt]
  obtain ⟨p, hp, Q, L, hπ, hfix, hnc, hleaves, -, -⟩ :=
    flip_witness_pos (V := Rg.X) (u := g) (v := fun j => Rg.next (g j)) hab hbh JD.Sh.bN_le
      JD.Sh.tN_le JD.Sh.wc_nT JD.D (jE (gs := Rg.next Pm) (ge := Rg.next Qm))
      wc_hadjE wc_hωE (fun a b c h1 h2 => h1.2.trans h2.2.symm)
      (fun a b c h1 h2 => Rg.next.injective (h1.2.symm.trans h2.2)) wc_hbalE
      (fun i h1 h2 => (hcl i).1 ⟨h1, h2⟩) (fun i h1 => (hcl i).2.1 h1)
      (fun i h1 => (hcl i).2.2 h1) ht1 (fun j hj => ⟨hJ j hj, rfl⟩) hi
      (fun j hj hne => (JD.adj _ _ (JD.wc_mem_R (hJ (j + 1) (by omega)))
        (JD.wc_next_R (hJ j (by omega)))).2 (Fr.adj_symm _ _ ((Fr.adj_iff _ _).2
          ⟨Ne.symm hne, by rw [prv_next]; exact hs j hj⟩))) hu0 hut
  obtain ⟨L', hT', -⟩ := PDisc.lemma1 _ Q hnc hleaves L
  exact ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L', hT', hπ, hfix,
    JD.wc_cover hRP hG (fun z hz => Or.inl (JR.inner_mem hz)) hp L' hT'⟩

 

theorem witness_minus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR)
    (hq0 : JR.q (Rg.row Pm) = Rg.next Pm) (hqt : JR.q (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (a b : ℕ) (hab : a < b) (hbh : b < JD.Sh.h),
      (a : ℤ) = Rg.row Pm - JR.r₁ ∧ (b : ℤ) = Rg.row Qm - JR.r₁ ∧
      ∃ p, ∃ hp : JD.D.SplitOK ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by
          have := JD.Sh.wc_nT; omega⟩ p,
      ∃ (Q : Pairing (JD.Sh.nT + 1)) (L : (JD.D.splitEnd ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN +
          (JD.Sh.h - 1 - a), by have := JD.Sh.wc_nT; omega⟩ p hp).Linkage Q),
        L.IsTutte ∧
        (∀ k (hk : k < JD.Sh.h), (Q.π ⟨JD.Sh.bN + k, by have := JD.Sh.wc_nT; omega⟩).val =
          if JD.Sh.h - 1 - k < JD.Sh.h - 1 - b then
            JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - k)
          else JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - k) + 1) ∧
        (∀ i : Fin (JD.Sh.nT + 1), (i.val < JD.Sh.bN ∨
          (JD.Sh.bN + JD.Sh.h ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + JD.Sh.tN) ∨
          i.val = JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b)) → Q.π i = i) ∧
        ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN +
          (JD.Sh.h - 1 - a), by have := JD.Sh.wc_nT; omega⟩) := by
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have hreach : Rg.Reach Pm Qm := hRP.2.1
  have hh := JD.h_eq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = Rg.row Pm - JR.r₁ :=
    ⟨(Rg.row Pm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = Rg.row Qm - JR.r₁ :=
    ⟨(Rg.row Qm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hab : a < b := by omega
  have hbh : b < JD.Sh.h := by omega
  obtain ⟨t, g, h0, ht, hs, hi, hJ⟩ := wc_path_J hreach
  have ht1 : 1 ≤ t := by
    by_contra h'
    have : t = 0 := by omega
    subst this
    have := congrArg Rg.row (h0.symm.trans ht)
    omega
  have hcl := fun i => wc_classify (gs := Pm) (ge := Qm) (JD := JD) i
  have hnT := JD.Sh.wc_nT
  have hv0 : Rg.next (g 0) = JD.D.t ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by
      omega⟩ := by
    have e : (⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by omega⟩ : Fin JD.Sh.nT) =
        ⟨JD.Sh.nT - 1 - a, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, h0, JD.wc_t_q (d := a) (by omega), show JR.r₁ + (a : ℤ) = Rg.row Pm by omega, hq0]
  have hvt : Rg.next (g t) = JD.D.t ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b), by
      omega⟩ := by
    have e : (⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b), by omega⟩ : Fin JD.Sh.nT) =
        ⟨JD.Sh.nT - 1 - b, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, ht, JD.wc_t_q (d := b) (by omega), show JR.r₁ + (b : ℤ) = Rg.row Qm by omega, hqt]
  obtain ⟨p, hp, Q, L, hπ, hfix, hnc, hleaves, -, -⟩ :=
    flip_witness_neg (V := Rg.X) (u := g) (v := fun j => Rg.next (g j)) hab hbh JD.Sh.bN_le
      JD.Sh.tN_le JD.Sh.wc_nT JD.D (jE (gs := Pm) (ge := Qm))
      wc_hadjE wc_hωE (fun a b c h1 h2 => h1.2.trans h2.2.symm)
      (fun a b c h1 h2 => Rg.next.injective (h1.2.symm.trans h2.2)) wc_hbalE
      (fun i h1 h2 => (hcl i).1 ⟨h1, h2⟩) (fun i h1 => (hcl i).2.1 h1)
      (fun i h1 => (hcl i).2.2 h1) ht1 (fun j hj => ⟨hJ j hj, rfl⟩) hi
      (fun j hj hne => (JD.adj _ _ (JD.wc_mem_R (hJ (j + 1) (by omega)))
        (JD.wc_next_R (hJ j (by omega)))).2 (Fr.adj_symm _ _ ((Fr.adj_iff _ _).2
          ⟨Ne.symm hne, by rw [prv_next]; exact hs j hj⟩))) hv0 hvt
  obtain ⟨L', hT', -⟩ := PDisc.lemma1 _ Q hnc hleaves L
  exact ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L', hT', hπ, hfix,
    JD.wc_cover hRP hG (fun z hz => Or.inr (JR.inner_mem hz)) hp L' hT'⟩

end JDisc

end RowGraph

end GNW.Five
end Source_TorusFiveDiscWConcrete
