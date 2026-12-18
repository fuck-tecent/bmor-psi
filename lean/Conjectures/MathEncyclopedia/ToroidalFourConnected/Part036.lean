import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part028
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part029
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part031
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part032
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscOuterSides
open Classical

namespace GNW

namespace OuterP

variable {V : Type*} (G : PGraph V) (ω a b : V)

 
def Free : Prop :=
  ∀ x ∈ G.verts, x ≠ ω → ∃ w, G.adj ω w ∧ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω} w x

 
structure IsSide (Q : List V) (s : V → Prop) : Prop where
  adj_iff : ∀ u w, G.adj u w → u ∉ Q → u ≠ ω → w ∉ Q → w ≠ ω → (s u ↔ s w)
  arc : ∀ p v n, Tri Q ω p v n → ∀ w, G.adj v w → w ∉ Q → w ≠ ω →
    (G.InArc v p n w → s w) ∧ (G.InArc v n p w → ¬ s w)
  at_ω : ∀ w, G.adj ω w → w ∉ Q → (G.InArc ω b a w → s w) ∧ (G.InArc ω a b w → ¬ s w)
  face : ∀ x, G.OnFace a ω x → x ∉ Q → x ≠ ω → ¬ s x

section idx

 
private lemma cycAt_eq_getD (C : List V) (h : C ≠ []) (k : ℕ) (d : V) :
    PGraph.cycAt C h k = C.getD (k % C.length) d := by
  unfold PGraph.cycAt
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil h)), Option.getD_some]
  rfl

private lemma rev_getD (Q : List V) (ω : V) {i : ℕ} (hi : i < Q.length) :
    (ω :: Q.reverse).getD (i + 1) ω = Q.getD (Q.length - 1 - i) ω := by
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse hi]

 
private lemma cyc_Q (Q : List V) (ω : V) (h : ω :: Q.reverse ≠ []) {k j : ℕ} (hj : j < Q.length)
    (hk : k % (Q.length + 1) = Q.length - j) : PGraph.cycAt (ω :: Q.reverse) h k = Q.getD j ω := by
  rw [cycAt_eq_getD _ h k ω, List.length_cons, List.length_reverse, hk]
  obtain ⟨i, hi⟩ : ∃ i, Q.length - j = i + 1 := ⟨Q.length - j - 1, by omega⟩
  rw [hi, rev_getD Q ω (by omega)]
  congr 1
  omega

 
private lemma cyc_ω (Q : List V) (ω : V) (h : ω :: Q.reverse ≠ []) {k : ℕ}
    (hk : k % (Q.length + 1) = 0) : PGraph.cycAt (ω :: Q.reverse) h k = ω := by
  rw [cycAt_eq_getD _ h k ω, List.length_cons, List.length_reverse, hk, List.getD_cons_zero]

end idx

 
theorem exists_isSide {Q : List V} (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hωa : G.adj ω a)
    (hωb : G.adj ω b) (hab : a ≠ b) : ∃ s, IsSide G ω a b Q s := by
  have hL : 2 ≤ Q.length := hQ.two_le_length hab
  have hlen : (ω :: Q.reverse).length = Q.length + 1 := by simp
  have hωr : ω ∉ Q.reverse := by rwa [List.mem_reverse]
  have hP : G.IsPathFT (ω :: Q.reverse) ω a := hQ.reverse.cons hωb hωr
  have hC : G.IsCycle (ω :: Q.reverse) :=
    ⟨hP.1, by rw [hlen]; omega, ω, a, hP.2.1, hP.2.2, G.adj_symm hωa⟩
  obtain ⟨side, h1, h2, -, h4⟩ := G.cycle_sides hC
  have notC : ∀ u, u ∉ Q → u ≠ ω → u ∉ ω :: Q.reverse := by
    intro u hu hu' hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hu' h
    · exact hu (List.mem_reverse.1 h)
  have hb1 : Q.getD (Q.length - 1) ω = b := getD_last_of_pathFT G hQ
  have ha0 : Q.getD 0 ω = a := getD_zero_of_pathFT G hQ
  refine ⟨side, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u w huw hu hu' hw hw'
    exact h1 u w huw (notC u hu hu') (notC w hw hw')
  · rintro p v n ⟨j, hj, hp, hv, hn⟩ w hvw hwQ hwω
    have ek : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length - j) = v := by
      rw [cyc_Q Q ω hC.1.1 hj (Nat.mod_eq_of_lt (by omega)), hv]
    have ek1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length - j + 1) = p := by
      rcases j with _ | j
      · rw [cyc_ω Q ω hC.1.1 (by rw [Nat.sub_zero]; exact Nat.mod_self _), ← hp,
          List.getD_cons_zero]
      · rw [cyc_Q Q ω hC.1.1 (j := j) (by omega) ((Nat.mod_eq_of_lt (by omega)).trans (by omega)),
          ← hp, List.getD_cons_succ]
    have ek2 : PGraph.cycAt (ω :: Q.reverse) hC.1.1
        (Q.length - j + (ω :: Q.reverse).length - 1) = n := by
      by_cases hjL : j + 1 = Q.length
      · rw [cyc_ω Q ω hC.1.1 (by
            rw [hlen, show Q.length - j + (Q.length + 1) - 1 = Q.length + 1 by omega]
            exact Nat.mod_self _), ← hn, hjL, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (le_refl _), Option.getD_none]
      · rw [cyc_Q Q ω hC.1.1 (j := j + 1) (by omega) (by
            rw [hlen, show Q.length - j + (Q.length + 1) - 1 = (Q.length - (j + 1)) + (Q.length + 1) by
                omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]), hn]
    have := h2 (Q.length - j) w (by rw [ek]; exact hvw) (notC w hwQ hwω)
    rw [ek, ek1, ek2] at this
    exact this
  · intro w hw hwQ
    have hwC : w ∉ ω :: Q.reverse := notC w hwQ (G.adj_ne hw).symm
    have e0 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 0 = ω := cyc_ω Q ω hC.1.1 (Nat.zero_mod _)
    have e1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (0 + 1) = b := by
      rw [cyc_Q Q ω hC.1.1 (j := Q.length - 1) (by omega)
        ((Nat.mod_eq_of_lt (by omega)).trans (by omega)), hb1]
    have e2 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (0 + (ω :: Q.reverse).length - 1) = a := by
      rw [cyc_Q Q ω hC.1.1 (j := 0) (by omega)
        (by rw [hlen]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)), ha0]
    have := h2 0 w (by rw [e0]; exact hw) hwC
    rw [e0, e1, e2] at this
    exact this
  · intro x hx hxQ hxω
    have eL : PGraph.cycAt (ω :: Q.reverse) hC.1.1 Q.length = a := by
      rw [cyc_Q Q ω hC.1.1 (j := 0) (by omega) ((Nat.mod_eq_of_lt (by omega)).trans (by omega)),
        ha0]
    have eL1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length + 1) = ω :=
      cyc_ω Q ω hC.1.1 (Nat.mod_self _)
    exact h4 Q.length x (by rw [eL, eL1]; exact hx) (notC x hxQ hxω)

 
noncomputable def sideOf (Q : List V) : V → Prop :=
  if h : ∃ s, IsSide G ω a b Q s then Classical.choose h else fun _ => True

lemma sideOf_spec {Q : List V} (h : ∃ s, IsSide G ω a b Q s) :
    IsSide G ω a b Q (sideOf G ω a b Q) := by
  unfold sideOf
  rw [dif_pos h]
  exact Classical.choose_spec h

 
noncomputable def inSet (Q : List V) (s : V → Prop) : Finset V :=
  G.verts.filter fun x => x ≠ ω ∧ x ∉ Q ∧ ¬ s x

lemma mem_inSet {Q : List V} {s : V → Prop} {x : V} :
    x ∈ inSet G ω Q s ↔ x ∈ G.verts ∧ x ≠ ω ∧ x ∉ Q ∧ ¬ s x := by
  unfold inSet
  rw [Finset.mem_filter]

section derived

variable {G ω a b} {Q : List V} {s : V → Prop}

 
lemma IsSide.omega_nbr (hs : IsSide G ω a b Q s) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) (hrot : G.rot ω a = b) (ha : a ∈ Q) (hb : b ∈ Q) {w : V} (hw : G.adj ω w)
    (hwQ : w ∉ Q) : s w := by
  have hwa : w ≠ a := fun h => hwQ (by rw [h]; exact ha)
  have hwb : w ≠ b := fun h => hwQ (by rw [h]; exact hb)
  rcases inArc_dich hωb hωa hw (Ne.symm hab) hwb hwa with h | h
  · exact (hs.at_ω w hw hwQ).1 h
  · exact absurd h (not_inArc_of_rot_eq hrot)

 
lemma IsSide.inArc_of_not (hs : IsSide G ω a b Q s) (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q)
    (hωa : G.adj ω a) (hωb : G.adj ω b) (hab : a ≠ b) {p v n w : V} (ht : Tri Q ω p v n)
    (hw : G.adj v w) (hwQ : w ∉ Q) (hwω : w ≠ ω) (hns : ¬ s w) : G.InArc v n p w := by
  obtain ⟨hvp, hvn, hpn, -, hp, hn⟩ := tri_props G hQ hQω hωa hωb hab ht
  have hwp : w ≠ p := by
    rintro rfl
    rcases hp with h | h
    · exact hwω h
    · exact hwQ h
  have hwn : w ≠ n := by
    rintro rfl
    rcases hn with h | h
    · exact hwω h
    · exact hwQ h
  rcases inArc_dich hvn hvp hw (Ne.symm hpn) hwn hwp with h | h
  · exact h
  · exact absurd ((hs.arc p v n ht w hw hwQ hwω).1 h) hns

 
lemma IsSide.iff_of_reachIn (hs : IsSide G ω a b Q s) {A : Set V} (hA : ∀ z ∈ A, z ∉ Q ∧ z ≠ ω)
    {x y : V} (h : G.ReachIn A x y) : s x ↔ s y :=
  GNW.OuterP.iff_of_reachIn G s
    (fun u w huw hu hw => hs.adj_iff u w huw (hA u hu).1 (hA u hu).2 (hA w hw).1 (hA w hw).2) h

end derived

end OuterP

end GNW
end Source_DiscOuterSides

section Source_EmbeddingBridgeContract
open Equiv Function

namespace GNW.Bridge


variable {N : ℕ} [NeZero N] {V : Type*}

 

section Forest

variable (part : GPt N → V)

 
structure FState (F : Finset (GDart N)) (τ : Perm (GDart N)) : Prop where
  τ_apply : ∀ z, τ z = gσ N (if z ∈ F then gα N z else z)
  α_mem : ∀ z ∈ F, gα N z ∈ F
  part_eq : ∀ z ∈ F, part z.1 = part (gα N z).1
  sc_base : ∀ z, τ.SameCycle z (z.1, 0)
  sc_part : ∀ z w, τ.SameCycle z w → part z.1 = part w.1
  card : F.card + 2 * numCycles τ = 2 * Nat.card (GPt N)

lemma fstate_empty : FState part ∅ (gσ N) where
  τ_apply := fun z => by simp
  α_mem := by simp
  part_eq := by simp
  sc_base := fun z => (gσ_sameCycle_iff N _ _).2 rfl
  sc_part := fun z w h => by rw [(gσ_sameCycle_iff N _ _).1 h]
  card := by rw [Finset.card_empty, numCycles_gσ]; ring

lemma fstate_step {F : Finset (GDart N)} {τ : Perm (GDart N)} (h : FState part F τ)
    {x : GDart N} (hx : part x.1 = part (gα N x).1) (hsc : ¬ τ.SameCycle x (gα N x)) :
    FState part (insert x (insert (gα N x) F)) (τ * swap x (gα N x)) ∧
      numCycles (τ * swap x (gα N x)) + 1 = numCycles τ := by
  have hxF : x ∉ F := by
    intro hxF
    apply hsc
    have h1 : τ x = gσ N (gα N x) := by rw [h.τ_apply, if_pos hxF]
    have h2 : τ.SameCycle x (τ x) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    have h3 : τ.SameCycle (gσ N (gα N x)) ((gα N x).1, 0) := h.sc_base _
    have h4 := h.sc_base (gα N x)
    rw [h1] at h2
    exact h2.trans (h3.trans h4.symm)
  have hαxF : gα N x ∉ F := by
    intro h'
    apply hxF
    have := h.α_mem _ h'
    rwa [gα_gα] at this
  have hne : x ≠ gα N x := fun e => (gridMap N).α_ne x e.symm
  have key := sameCycle_mul_swap_iff_of_not hsc
  have mem : ∀ z, z ∈ insert x (insert (gα N x) F) ↔ z = x ∨ z = gα N x ∨ z ∈ F := by simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, numCycles_mul_swap_of_not_sameCycle hsc⟩
  · intro z
    rw [Perm.mul_apply]
    by_cases h1 : z = x
    · subst h1
      rw [swap_apply_left, h.τ_apply, if_neg hαxF, if_pos ((mem _).2 (Or.inl rfl))]
    by_cases h2 : z = gα N x
    · subst h2
      rw [swap_apply_right, h.τ_apply, if_neg hxF, if_pos ((mem _).2 (Or.inr (Or.inl rfl))),
        gα_gα]
    rw [swap_apply_of_ne_of_ne h1 h2, h.τ_apply]
    by_cases h3 : z ∈ F
    · rw [if_pos h3, if_pos ((mem _).2 (Or.inr (Or.inr h3)))]
    · rw [if_neg h3, if_neg (by rw [mem]; tauto)]
  · intro z hz
    rcases (mem z).1 hz with rfl | rfl | hz
    · exact (mem _).2 (Or.inr (Or.inl rfl))
    · rw [gα_gα]; exact (mem _).2 (Or.inl rfl)
    · exact (mem _).2 (Or.inr (Or.inr (h.α_mem _ hz)))
  · intro z hz
    rcases (mem z).1 hz with rfl | rfl | hz
    · exact hx
    · rw [gα_gα]; exact hx.symm
    · exact h.part_eq _ hz
  · intro z
    exact (key z (z.1, 0)).2 (Or.inl (h.sc_base z))
  · intro z w hzw
    have hxx : part x.1 = part (gα N x).1 := hx
    have toX : ∀ u, (τ.SameCycle u x ∨ τ.SameCycle u (gα N x)) → part u.1 = part x.1 := by
      rintro u (hu | hu)
      · exact h.sc_part _ _ hu
      · rw [h.sc_part _ _ hu]; exact hxx.symm
    rcases (key z w).1 hzw with hzw | ⟨hz, hw⟩
    · exact h.sc_part _ _ hzw
    · rw [toX z hz, toX w hw]
  · have hcard : (insert x (insert (gα N x) F)).card = F.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hαxF]
      rw [Finset.mem_insert]; push Not; exact ⟨hne, hxF⟩
    have hc := numCycles_mul_swap_of_not_sameCycle hsc
    have := h.card
    rw [hcard]
    omega

lemma exists_fstate_final : ∃ F τ, FState part F τ ∧
    ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z) := by
  classical
  suffices H : ∀ n F τ, FState part F τ → numCycles τ = n → ∃ F τ, FState part F τ ∧
      ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z) from
    H _ ∅ (gσ N) (fstate_empty part) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F τ h hn
    by_cases hall : ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z)
    · exact ⟨F, τ, h, hall⟩
    push Not at hall
    obtain ⟨x, hx, hsc⟩ := hall
    obtain ⟨h', hc⟩ := fstate_step part h hx hsc
    exact ih _ (by omega) _ _ h' rfl

 
lemma fstate_sc_iff {F : Finset (GDart N)} {τ : Perm (GDart N)} (h : FState part F τ)
    (hfin : ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z))
    (hconn : ∀ p q, part p = part q →
      Relation.ReflTransGen (fun a b => gstep N a b ∧ part a = part b) p q)
    (z w : GDart N) : τ.SameCycle z w ↔ part z.1 = part w.1 := by
  refine ⟨h.sc_part z w, fun hzw => ?_⟩
  have key : ∀ p q, Relation.ReflTransGen (fun a b => gstep N a b ∧ part a = part b) p q →
      τ.SameCycle (p, 0) (q, 0) := by
    intro p q hpq
    induction hpq with
    | refl => exact Perm.SameCycle.refl _ _
    | @tail b c _ hbc ih =>
      obtain ⟨⟨k, hk⟩, hbc'⟩ := hbc
      have hα1 : (gα N (b, k)).1 = c := by rw [gα_apply, hk]
      have h1 : τ.SameCycle (b, k) (gα N (b, k)) := hfin (b, k) (by rw [hα1]; exact hbc')
      have h2 : τ.SameCycle (b, k) (b, 0) := h.sc_base (b, k)
      have h3 : τ.SameCycle (gα N (b, k)) ((gα N (b, k)).1, 0) := h.sc_base _
      rw [hα1] at h3
      exact ih.trans (h2.symm.trans (h1.trans h3))
  exact (h.sc_base z).trans ((key _ _ (hconn _ _ hzw)).trans (h.sc_base w).symm)

end Forest

 

 
structure GridModel (G : SimpleGraph V) (N : ℕ) [NeZero N] where
   
  part : GPt N → V
  surj : Surjective part
   
  conn : ∀ p q, part p = part q →
    Relation.ReflTransGen (fun a b => gstep N a b ∧ part a = part b) p q
   
  adj : ∀ u v, G.Adj u v → ∃ p k, part p = u ∧ part (p + dir N k) = v

 
def quotGraph (part : GPt N → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x : GDart N, part x.1 = u ∧ part (gα N x).1 = v
  symm := ⟨fun u v ⟨hne, x, hx1, hx2⟩ => ⟨hne.symm, gα N x, hx2, by rw [gα_gα]; exact hx1⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

 
lemma exists_exit (part : GPt N → V) (c : V) {p q : GPt N} (hp : part p = c)
    (hq : part q ≠ c) : ∃ x : GDart N, part x.1 = c ∧ part (gα N x).1 ≠ c := by
  have hr := gstep_reach N p q
  induction hr with
  | refl => exact absurd hp hq
  | @tail b d _ hbd ih =>
    obtain ⟨k, hk⟩ := hbd
    by_cases hb : part b = c
    · exact ⟨(b, k), hb, by rw [gα_apply, ← hk]; exact hq⟩
    · exact ih hb

lemma quotGraph_reachable (part : GPt N → V) {p q : GPt N} :
    (quotGraph part).Reachable (part p) (part q) := by
  have hr := gstep_reach N p q
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b d _ hbd ih =>
    obtain ⟨k, hk⟩ := hbd
    by_cases hb : part b = part d
    · rw [← hb]; exact ih
    · refine ih.trans (SimpleGraph.Adj.reachable ⟨hb, (b, k), rfl, ?_⟩)
      rw [gα_apply, ← hk]

 

 
theorem isToroidal_of_gridModel [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hN : 2 ≤ N) (hV : ∃ u v : V, u ≠ v) (Mo : GridModel G N) : G.IsToroidal := by
  classical
  set part := Mo.part with hpart
  obtain ⟨F, τ, hS, hfin⟩ := exists_fstate_final part
  have hiff := fstate_sc_iff part hS hfin Mo.conn
  set l := F.toList with hl_def
  have hl : l.Nodup := Finset.nodup_toList F
  have hmem : ∀ z, z ∈ l ↔ z ∈ F := fun z => Finset.mem_toList
  have hαF : ∀ z, z ∉ F → gα N z ∉ F := by
    intro z hz h'
    apply hz
    have := hS.α_mem _ h'
    rwa [gα_gα] at this
  
  let αFfun : GDart N → GDart N := fun z => if z ∈ F then z else gα N z
  have hαFinv : Involutive αFfun := by
    intro z
    by_cases hz : z ∈ F
    · simp only [αFfun, if_pos hz]
    · simp only [αFfun, if_neg hz, if_neg (hαF z hz), gα_gα]
  let αF : Perm (GDart N) := Function.Involutive.toPerm αFfun hαFinv
  have hαF_apply : ∀ z, αF z = if z ∈ F then z else gα N z := fun z => rfl
  have hτα : τ * αF = (gridMap N).φ := by
    refine Equiv.ext fun z => ?_
    rw [Perm.mul_apply, hαF_apply, CMap.φ_apply, gridMap_σ, gridMap_α]
    by_cases hz : z ∈ F
    · rw [if_pos hz, hS.τ_apply, if_pos hz]
    · rw [if_neg hz, hS.τ_apply, if_neg (hαF z hz)]
  have hfixF : ∀ d ∈ l, αF d = d := by
    intro d hd
    rw [hαF_apply, if_pos ((hmem d).1 hd)]
  have hrem : remL (gridMap N).φ l = remL τ l * αF := by
    rw [remL_mul τ αF l hfixF, hτα]
  
  have hface : ∀ d ∈ l, ∃ y, y ∉ l ∧ (gridMap N).φ.SameCycle d y := by
    intro d hd
    by_contra hcon
    push Not at hcon
    have hall : ∀ y, (gridMap N).φ.SameCycle d y → y ∈ F := by
      intro y hy
      by_contra hyF
      exact hcon y (fun h' => hyF ((hmem y).1 h')) hy
    have hpow : ∀ n : ℕ, (τ ^ n) d = ((gridMap N).φ ^ n) d := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply ((gridMap N).φ)]
        have hin : ((gridMap N).φ ^ n) d ∈ F := hall _ (sameCycle_iff_nat.2 ⟨n, rfl⟩)
        rw [hS.τ_apply, if_pos hin]
        rfl
    have hτφ : ∀ w, τ.SameCycle d w → (gridMap N).φ.SameCycle d w := by
      intro w hw
      obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 hw
      exact sameCycle_iff_nat.2 ⟨n, by rw [← hpow, hn]⟩
    have h0 : (gridMap N).φ.SameCycle d (d.1, 0) := hτφ _ (hS.sc_base d)
    have h1 : (gridMap N).φ.SameCycle d (d.1, 1) :=
      hτφ _ ((hS.sc_base d).trans (hS.sc_base (d.1, 1)).symm)
    exact not_φ_sameCycle_zero_one N hN d.1 (h0.symm.trans h1)
  have hcycφ : numCycles (remL (gridMap N).φ l) = numCycles (gridMap N).φ + l.length :=
    numCycles_remL _ _ hl hface
  have hlen : l.length = F.card := Finset.length_toList F
  
  have hσc : ∀ z, (remL τ l z ∉ F) ↔ z ∉ F := by
    intro z
    constructor
    · intro h1 h2
      apply h1
      rw [remL_apply_mem _ _ ((hmem z).2 h2)]
      exact h2
    · intro h1
      have := remL_apply_not_mem τ l (fun h' => h1 ((hmem z).1 h'))
      rwa [hmem] at this
  have hαc : ∀ z, (gα N z ∉ F) ↔ z ∉ F := by
    intro z
    refine ⟨fun h1 h2 => ?_, hαF z⟩
    apply h1
    exact hS.α_mem _ h2
  let Mc : CMap {z : GDart N // z ∉ F} :=
    { σ := (remL τ l).subtypePerm hσc
      α := (gα N).subtypePerm hαc
      α_α := fun z => Subtype.ext (gα_gα N z.1)
      α_ne := fun z h => (gridMap N).α_ne z.1 (congrArg Subtype.val h) }
  have hMcσ : ∀ z, ((Mc.σ z : {z : GDart N // z ∉ F}) : GDart N) = remL τ l z.1 := fun z => rfl
  have hMcα : ∀ z, ((Mc.α z : {z : GDart N // z ∉ F}) : GDart N) = gα N z.1 := fun z => rfl
  have hcomm : ∀ b : {z : GDart N // z ∉ F},
      ((Mc.φ b : {z : GDart N // z ∉ F}) : GDart N) = remL (gridMap N).φ l b.1 := by
    intro b
    rw [CMap.φ_apply, hMcσ, hMcα, hrem, Perm.mul_apply, hαF_apply, if_neg b.2]
  have hcycMc : numCycles (remL (gridMap N).φ l) = numCycles Mc.φ +
      Nat.card {z : GDart N // ¬ (z ∉ F)} :=
    numCycles_semiconj Subtype.val_injective hcomm (fun z => z ∉ F)
      (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩)
      (fun z hz => remL_apply_mem _ _ ((hmem z).2 (not_not.1 hz)))
  have hcardF : Nat.card {z : GDart N // ¬ (z ∉ F)} = F.card := by
    have e : {z : GDart N // ¬ (z ∉ F)} ≃ {z : GDart N // z ∈ F} :=
      Equiv.subtypeEquivRight (fun z => not_not)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcardDc : Nat.card {z : GDart N // z ∉ F} + F.card = Nat.card (GDart N) := by
    have e := Nat.card_congr (Equiv.sumCompl (fun z : GDart N => z ∈ F))
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := {z // z ∈ F}), Fintype.card_coe] at e
    omega
  have hφMc : numCycles Mc.φ = Nat.card (GPt N) := by
    have := numCycles_gridMap_φ N
    omega
  
  have hτV : numCycles τ ≤ Nat.card V :=
    numCycles_le_natCard_of (fun z : GDart N => part z.1) hiff
  
  obtain ⟨u0, v0, huv0⟩ := hV
  obtain ⟨pu, hpu⟩ : ∃ p, part p = u0 := Mo.surj u0
  obtain ⟨pv, hpv⟩ : ∃ p, part p = v0 := Mo.surj v0
  obtain ⟨x0, hx01, hx02⟩ := exists_exit part u0 hpu (by rw [hpv]; exact huv0.symm)
  let Q := quotGraph part
  let e0 : Q.Dart := ⟨(part x0.1, part (gα N x0).1), by
    refine ⟨?_, x0, rfl, rfl⟩
    rw [hx01]; exact fun h' => hx02 h'.symm⟩
  
  set L : Finset {z : GDart N // z ∉ F} :=
    Finset.univ.filter (fun z => part z.1.1 = part (gα N z.1).1) with hL_def
  have hmemL : ∀ z, z ∈ L ↔ part z.1.1 = part (gα N z.1).1 := by
    intro z; rw [hL_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  let κ : {z : GDart N // z ∉ F} → Q.Dart := fun z =>
    if h : part z.1.1 ≠ part (gα N z.1).1 then
      ⟨(part z.1.1, part (gα N z.1).1), ⟨h, z.1, rfl, rfl⟩⟩
    else e0
  have hκ : ∀ z, z ∉ L → (κ z).toProd = (part z.1.1, part (gα N z.1).1) := by
    intro z hz
    have hz' : part z.1.1 ≠ part (gα N z.1).1 := fun h' => hz ((hmemL z).2 h')
    simp only [κ, dif_pos hz']
  have hLα : ∀ z ∈ L, Mc.α z ∈ L := by
    intro z hz
    rw [hmemL] at hz ⊢
    rw [hMcα, gα_gα]
    exact hz.symm
  have hLα' : ∀ z, z ∉ L → Mc.α z ∉ L := by
    intro z hz h'
    apply hz
    have := hLα _ h'
    rwa [Mc.α_α] at this
  have hσsc : ∀ z w : {z : GDart N // z ∉ F}, Mc.σ.SameCycle z w ↔ part z.1.1 = part w.1.1 := by
    intro z w
    rw [← sameCycle_semiconj_iff Subtype.val_injective hMcσ,
      sameCycle_remL_iff τ l (fun h' => z.2 ((hmem _).1 h')) (fun h' => w.2 ((hmem _).1 h')),
      hiff]
  have hκα : ∀ z, z ∉ L → κ (Mc.α z) = (κ z).symm := by
    intro z hz
    apply SimpleGraph.Dart.ext
    rw [hκ _ (hLα' z hz), SimpleGraph.Dart.symm_toProd, hκ z hz, hMcα, gα_gα]
    rfl
  have hκσ : ∀ z w, z ∉ L → w ∉ L → (Mc.σ.SameCycle z w ↔ (κ z).fst = (κ w).fst) := by
    intro z w hz hw
    rw [hσsc]
    show _ ↔ (κ z).toProd.1 = (κ w).toProd.1
    rw [hκ z hz, hκ w hw]
  have hκL : ∀ z ∈ L, ∃ y, y ∉ L ∧ Mc.σ.SameCycle z y := by
    intro z _
    have hq : ∃ q, part q ≠ part z.1.1 := by
      by_cases h' : part z.1.1 = u0
      · exact ⟨pv, by rw [hpv, h']; exact huv0.symm⟩
      · exact ⟨pu, by rw [hpu]; exact fun e => h' e.symm⟩
    obtain ⟨q, hq⟩ := hq
    obtain ⟨x, hx1, hx2⟩ := exists_exit part (part z.1.1) rfl hq
    have hxF : x ∉ F := fun h' => hx2 (by rw [← hS.part_eq x h', hx1])
    refine ⟨⟨x, hxF⟩, fun h' => hx2 (by rw [← (hmemL _).1 h']; exact hx1), ?_⟩
    rw [hσsc]
    exact hx1.symm
  have hκsurj : ∀ e : Q.Dart, ∃ z, z ∉ L ∧ κ z = e := by
    intro e
    obtain ⟨hne, x, hx1, hx2⟩ := e.adj
    have hxF : x ∉ F := fun h' => hne (by rw [← hx1, ← hx2]; exact hS.part_eq x h')
    have hxL : (⟨x, hxF⟩ : {z : GDart N // z ∉ F}) ∉ L := by
      rw [hmemL]; rw [hx1, hx2]; exact hne
    refine ⟨⟨x, hxF⟩, hxL, ?_⟩
    apply SimpleGraph.Dart.ext
    rw [hκ _ hxL]
    exact Prod.ext hx1 hx2
  obtain ⟨ρ, hρ⟩ := exists_rotation_euler_of_cover' Mc L hLα κ hκα hκσ hκL hκsurj
  
  have hQconn : Q.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨u0⟩⟩
    obtain ⟨p, rfl⟩ := Mo.surj u
    obtain ⟨q, rfl⟩ := Mo.surj v
    exact quotGraph_reachable part
  have hle : G ≤ Q := by
    intro u v huv
    obtain ⟨p, k, hp, hq⟩ := Mo.adj u v huv
    exact ⟨G.ne_of_adj huv, (p, k), hp, hq⟩
  refine ⟨Q, hle, hQconn.preconnected, ρ, ?_⟩
  have hD := natCard_gDart N
  have hc := hS.card
  have e1 : (2 * (Nat.card V : ℤ) + 2 * numCycles Mc.φ - Nat.card {z : GDart N // z ∉ F}) ≥ 0 := by
    have a1 : (numCycles Mc.φ : ℤ) = Nat.card (GPt N) := by exact_mod_cast hφMc
    have a2 : (Nat.card {z : GDart N // z ∉ F} : ℤ) + F.card = 4 * Nat.card (GPt N) := by
      have := hcardDc; rw [hD] at this; exact_mod_cast this
    have a3 : (F.card : ℤ) + 2 * numCycles τ = 2 * Nat.card (GPt N) := by exact_mod_cast hc
    have a4 : (numCycles τ : ℤ) ≤ Nat.card V := by exact_mod_cast hτV
    linarith
  linarith

 
theorem isToroidal_of_subsingleton [Nonempty V] [Subsingleton V] (G : SimpleGraph V) :
    G.IsToroidal := by
  have hnoadj : ∀ u v, ¬ G.Adj u v := fun u v h => G.ne_of_adj h (Subsingleton.elim u v)
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, inferInstance⟩
    rw [Subsingleton.elim u v]
  let ρ : G.RotationSystem :=
    { σ := 1
      fst_σ := fun d => rfl
      sameCycle := fun d _ _ => absurd d.adj (hnoadj _ _) }
  refine ⟨G, le_rfl, hconn.preconnected, ρ, ?_⟩
  have hE : Nat.card G.edgeSet = 0 := by
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun e => ?_⟩
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b => exact hnoadj a b he
  unfold SimpleGraph.RotationSystem.euler
  rw [hE]
  have : (0 : ℤ) ≤ Nat.card V := by positivity
  have : (0 : ℤ) ≤ ρ.numFaces := by positivity
  push_cast
  linarith

end GNW.Bridge
end Source_EmbeddingBridgeContract

section Source_PlanarTYGroup
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

 

lemma arc_sub_S {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V} (hz : z ∈ X.arc a m) :
    z ∈ X.S := by
  obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 hz
  exact X.c_mem_S (by omega) (by omega)

lemma GComp_not_T {a m : ℕ} {z : V} (hz : z ∈ X.GComp a m) : z ∉ X.T := fun hT =>
  (Finset.mem_sdiff.1 (X.mem_GComp.1 hz).1).2 (X.mem_R.2 (Or.inr hT))

 
lemma mem_U_of_T_Wg {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V} (hT : z ∈ X.T)
    (hW : z ∈ X.Wg a m) : z ∈ X.U a m := by
  rcases X.mem_Wg.1 hW with h | h | h
  · exact absurd (X.arc_sub_S ha hm h) (X.T_not_S hT)
  · exact absurd hT (X.GComp_not_T h)
  · exact h

lemma c_mem_Wg {a m t : ℕ} (h1 : a ≤ t) (h2 : t ≤ m) : X.c t ∈ X.Wg a m :=
  X.mem_Wg.2 (Or.inl (X.c_mem_arc h1 h2))

lemma Jd_K_iff {a m : ℕ} {x y : V} :
    (X.Jd a m).K x y ↔ P.adj x y ∧ x ∈ X.Wg a m ∧ y ∈ X.Wg a m := Iff.rfl

lemma Jd_K_c {a m t : ℕ} (h1 : a ≤ t) (h2 : t < m) : (X.Jd a m).K (X.c t) (X.c (t + 1)) :=
  X.Jd_K_iff.2 ⟨X.c_adj t, X.c_mem_Wg h1 h2.le, X.c_mem_Wg (by omega) h2⟩

 
lemma mem_GComp_of_mem_comp {a m : ℕ} {w x : V} (hw : w ∈ X.GComp a m)
    (hx : x ∈ P.comp X.R w) : x ∈ X.GComp a m := by
  have h := X.mem_GComp.1 hw
  rw [X.mem_GComp, X.SAtt_eq_of_mem_comp hx]
  exact ⟨P.comp_subset _ _ hx, h.2⟩

lemma mem_Wg_of_mem_comp {a m : ℕ} {w x : V} (hw : w ∈ X.GComp a m)
    (hx : x ∈ P.comp X.R w) : x ∈ X.Wg a m :=
  X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp_of_mem_comp hw hx)))

 

 
lemma J_faceSeq {a m t : ℕ} (ht : a + t ≤ m) :
    (X.J a m).faceSeq (X.c a) (X.c (a + 1)) t = X.c (a + t) :=
  P.tyf_restrict_faceSeq_seg (X.Jd a m) X.u0 X.v0 (fun _ h1 h2 => X.Jd_K_c h1 h2) t ht

 
lemma J_reachIn_of {a m : ℕ} {x y : V} (h : P.ReachIn ↑(X.Wg a m) x y) :
    (X.J a m).ReachIn ↑(X.Wg a m) x y := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.tail ⟨X.Jd_K_iff.2 ⟨hbc.1, hbc.2.1, hbc.2.2⟩, hbc.2.1, hbc.2.2⟩

 
lemma reach_arc {a m t : ℕ} (h1 : a ≤ t) (h2 : t ≤ m) :
    P.ReachIn ↑(X.Wg a m) (X.c a) (X.c t) := by
  induction t with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact P.reachIn_refl _ _
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h]; exact P.reachIn_refl _ _
    · exact P.reachIn_trans (ih (by omega) (by omega))
        (P.reachIn_of_adj (X.c_adj t) (X.c_mem_Wg (by omega) (by omega)) (X.c_mem_Wg (by omega) h2))

 
lemma reach_U {a m : ℕ} {z : V} (hz : z ∈ X.U a m) :
    P.ReachIn ↑(X.Wg a m) (X.c a) z := by
  obtain ⟨w, hw, hzw⟩ := X.mem_U.1 hz
  obtain ⟨-, w', hw', hw'z⟩ := P.mem_att.1 (X.mem_TAtt.1 hzw).1
  have hG := X.mem_GComp.1 hw
  obtain ⟨y, hy⟩ := hG.2.2.1
  have hyI := Finset.mem_Icc.1 (hG.2.1 hy)
  obtain ⟨-, w'', hw'', hw''y⟩ := P.mem_att.1 (X.mem_SAtt.1 hy).2.2
  have hzW : z ∈ X.Wg a m := X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hsub : (↑(P.comp X.R w) : Set V) ⊆ ↑(X.Wg a m) := fun x hx => X.mem_Wg_of_mem_comp hw hx
  refine P.reachIn_trans (X.reach_arc hyI.1 hyI.2) ?_
  refine P.reachIn_trans (P.reachIn_of_adj (P.adj_symm hw''y) (X.c_mem_Wg hyI.1 hyI.2)
    (X.mem_Wg_of_mem_comp hw hw'')) ?_
  refine P.reachIn_trans (P.reachIn_mono hsub (P.reachIn_of_mem_comp hw'' hw')) ?_
  exact P.reachIn_of_adj hw'z (X.mem_Wg_of_mem_comp hw hw') hzW

 

lemma merged_c_succ (D : P.SubData) (t : ℕ) : ∃ b, P.Merged D X.u0 X.v0 b (X.c (t + 1)) :=
  ⟨_, P.merged_dartSeq D X.u0 X.v0 t⟩

lemma merged_c_zero (D : P.SubData) : ∃ b, P.Merged D X.u0 X.v0 b (X.c 0) := by
  obtain ⟨b, hb⟩ := X.merged_c_succ D (X.n - 1)
  have hn : X.n - 1 + 1 = X.n := by have := X.hC.three_le; omega
  rw [hn, X.c_n] at hb
  exact ⟨b, hb⟩

 
lemma merged_of_path (D : P.SubData) {l : List V} {x y : V} (hp : P.IsPathFT l x y)
    (hx : ∃ b, P.Merged D X.u0 X.v0 b x) (hdrop : ∀ z ∈ l.dropLast, z ∉ D.W) :
    ∃ b, P.Merged D X.u0 X.v0 b y := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨L, rfl⟩ := List.head?_eq_some_iff.1 hp.2.1
  exact P.tyf_merged_along D X.hC.1 L b x hb hp.1.isChain hdrop y hp.2.2

 
lemma merged_U {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) (hU : (X.U a m).card ≤ 2)
    {z : V} (hz : z ∈ X.U a m) : ∃ u, P.Merged (X.Jd a m) X.u0 X.v0 u z := by
  have hzT : z ∈ X.T := X.U_sub_T hz
  obtain ⟨T1, T2, hTeq, hp1, hp2⟩ := X.hT.exists_split hzT
  have hnd : (T1 ++ z :: T2).Nodup := hTeq ▸ X.hT.1.nodup
  obtain ⟨-, hnd2, hdisj⟩ := List.nodup_append.1 hnd
  have hzT2 : z ∉ T2 := (List.nodup_cons.1 hnd2).1
  have hnotW : ∀ y ∈ X.T, y ∉ X.U a m → y ∉ (X.Jd a m).W := fun y hy hyU hyW =>
    hyU (X.mem_U_of_T_Wg ha hm hy hyW)
  by_cases h1 : ∃ y ∈ T1, y ∈ X.U a m
  · 
    obtain ⟨y0, hy0T1, hy0U⟩ := h1
    refine X.merged_of_path (X.Jd a m) hp2.reverse (X.merged_c_succ (X.Jd a m) X.j) ?_
    intro y hy
    rw [List.reverse_cons, List.dropLast_concat, List.mem_reverse] at hy
    refine hnotW y (by rw [hTeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)) ?_
    intro hyU
    have hzy0 : z ≠ y0 := fun h => hdisj y0 hy0T1 z (List.mem_cons_self) h.symm
    have hzy : z ≠ y := fun h => hzT2 (h ▸ hy)
    have hy0y : y0 ≠ y := hdisj y0 hy0T1 y (List.mem_cons_of_mem _ hy)
    have h3 : ({z, y0, y} : Finset V) ⊆ X.U a m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({z, y0, y} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨z, y0, y, hzy0, hzy, hy0y, rfl⟩
    have := Finset.card_le_card h3
    omega
  · 
    refine X.merged_of_path (X.Jd a m) hp1 (X.merged_c_zero (X.Jd a m)) ?_
    intro y hy
    rw [List.dropLast_concat] at hy
    exact hnotW y (by rw [hTeq]; exact List.mem_append_left _ hy) (fun hyU => h1 ⟨y, hy, hyU⟩)

 
lemma U_onFace {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) {z : V} (hz : z ∈ X.U a m) :
    (X.J a m).OnFace (X.c a) (X.c (a + 1)) z := by
  obtain ⟨u, hu⟩ := X.merged_U ha hm hU hz
  obtain ⟨w, hw, hzw⟩ := X.mem_U.1 hz
  obtain ⟨-, w', hw', hw'z⟩ := P.mem_att.1 (X.mem_TAtt.1 hzw).1
  have hzW : z ∈ X.Wg a m := X.mem_Wg.2 (Or.inr (Or.inr hz))
  exact P.merged_onFace (X.Jd a m) X.hC.1 (X.Jd_K_c le_rfl ham)
    (P.merged_dartSeq (X.Jd a m) X.u0 X.v0 a) hu hzW
    ⟨w', X.Jd_K_iff.2 ⟨P.adj_symm hw'z, hzW, X.mem_Wg_of_mem_comp hw hw'⟩⟩
    (X.J_reachIn_of (X.reach_U hz))

 

lemma J_segInj {a m : ℕ} (ham : a ≤ m) (hm : m ≤ X.j) :
    (X.J a m).SegInj (X.c a) (X.c (a + 1)) 0 (m - a) := by
  intro s t _ hs _ ht h
  rw [X.J_faceSeq (t := s) (by omega), X.J_faceSeq (t := t) (by omega)] at h
  have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h
  omega

lemma arcSet_sub_faceSeg {a m : ℕ} (ham : a ≤ m) :
    X.ArcSet a m ⊆ (X.J a m).faceSeg (X.c a) (X.c (a + 1)) 0 (m - a) := by
  rintro z ⟨t, h1, h2, rfl⟩
  refine ⟨t - a, Nat.zero_le _, by omega, ?_⟩
  rw [X.J_faceSeq (t := t - a) (by omega)]
  congr 1; omega

lemma arcSet_sub_onFace {a m : ℕ} :
    X.ArcSet a m ⊆ {z | (X.J a m).OnFace (X.c a) (X.c (a + 1)) z} := by
  rintro z ⟨t, h1, h2, rfl⟩
  refine ⟨t - a, ?_⟩
  rw [X.J_faceSeq (t := t - a) (by omega)]
  congr 1; omega

lemma T_not_faceSeg {a m : ℕ} (ham : a ≤ m) (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V}
    (hz : z ∈ X.T) : z ∉ (X.J a m).faceSeg (X.c a) (X.c (a + 1)) 0 (m - a) := by
  rintro ⟨t, -, ht, rfl⟩
  rw [X.J_faceSeq (t := t) (by omega)] at hz
  exact X.T_not_S hz (X.c_mem_S (by omega) (by omega))

 
lemma U_eq_pair {a m : ℕ} (hU : (X.U a m).card ≤ 2) (hne : (X.U a m).Nonempty) :
    ∃ z₁ z₂, X.U a m = {z₁, z₂} := by
  obtain ⟨z₁, hz₁⟩ := hne
  by_cases h : ∃ z₂ ∈ X.U a m, z₂ ≠ z₁
  · obtain ⟨z₂, hz₂, hne⟩ := h
    refine ⟨z₁, z₂, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair_eq_two_iff.2 (Ne.symm hne)]; exact hU
  · refine ⟨z₁, z₁, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
    constructor
    · intro hx; by_contra hx'; exact h ⟨x, hx, hx'⟩
    · rintro rfl; exact hz₁

 
theorem grp_path_exists_aux0 {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) (hJ : TYIIbProp (X.J a m) ∧ TYI0Prop (X.J a m)) :
    ∃ l, (X.J a m).IsPathFT l (X.c a) (X.c m) ∧ (∀ z ∈ X.U a m, z ∉ l) ∧
      (X.J a m).IsTutte (l.toFinset ∪ X.U a m) ∧
      (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.ArcSet a m) := by
  have h0 : (X.J a m).adj (X.c a) (X.c (a + 1)) := X.Jd_K_c le_rfl ham
  have hend : (X.J a m).faceSeq (X.c a) (X.c (a + 1)) (m - a) = X.c m := by
    rw [X.J_faceSeq (t := m - a) (by omega)]; congr 1; omega
  rcases (X.U a m).eq_empty_or_nonempty with hE | hne
  · 
    have hxy : X.c a ≠ X.c m := fun h => by
      have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h
      omega
    obtain ⟨l, hl, hT, hC⟩ := hJ.2 h0 ⟨0, rfl⟩ (X.c_mem_Wg ham.le le_rfl) ⟨m - a, hend⟩ hxy
      (X.J_reachIn_of (X.reach_arc ham.le le_rfl))
    refine ⟨l, hl, ?_, ?_, ?_⟩
    · intro z hz; rw [hE] at hz; simp at hz
    · rw [hE, Finset.union_empty]; exact hT
    · rw [hE, Finset.union_empty]; exact hC.mono X.arcSet_sub_onFace
  · 
    obtain ⟨z₁, z₂, hpair⟩ := X.U_eq_pair hU hne
    have hz₁ : z₁ ∈ X.U a m := by rw [hpair]; simp
    have hz₂ : z₂ ∈ X.U a m := by rw [hpair]; simp
    obtain ⟨l, hl, hl₁, hl₂, hT, hC⟩ := hJ.1 h0 (show (0 : ℕ) < m - a by omega)
      (X.J_segInj ham.le hm) (X.U_onFace ham ha hm hU hz₁)
      (X.U_onFace ham ha hm hU hz₂) (X.T_not_faceSeg ham.le ha hm (X.U_sub_T hz₁))
      (X.T_not_faceSeg ham.le ha hm (X.U_sub_T hz₂))
    rw [hend] at hl
    refine ⟨l, hl, ?_, ?_, ?_⟩
    · intro z hz
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [hpair]; exact hT
    · rw [hpair]; exact hC.mono (X.arcSet_sub_faceSeg ham.le)

 
lemma controls_Ctl {a m : ℕ} {l : List V}
    (hEx : ∀ z ∈ X.Wg a m, z ∈ X.Ex → z ∈ X.U a m)
    (h : (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.ArcSet a m)) :
    (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.Ctl a m) := by
  unfold Ctl
  rw [controls_union]
  refine ⟨h, (X.J a m).controls_of_disjoint ?_⟩
  intro z hz hzJ
  have hzW : z ∈ X.Wg a m := (Finset.mem_sdiff.1 hzJ).1
  exact (Finset.mem_sdiff.1 hzJ).2 (Finset.mem_union_right _ (hEx z hzW hz))

 
theorem grp_path_exists_aux {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) (hJ : TYIIbProp (X.J a m) ∧ TYI0Prop (X.J a m))
    (hEx : ∀ z ∈ X.Wg a m, z ∈ X.Ex → z ∈ X.U a m) : ∃ l, X.GrpPathSpec a m l := by
  obtain ⟨l, h1, h2, h3, h4⟩ := X.grp_path_exists_aux0 ham ha hm hU hJ
  exact ⟨l, h1, h2, h3, X.controls_Ctl hEx h4⟩

 

theorem grp_path_exists {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hJ : TYIIbProp (X.J (X.nxt m) m) ∧ TYI0Prop (X.J (X.nxt m) m))
    (hEx : ∀ z ∈ X.Wg (X.nxt m) m, z ∈ X.Ex → z ∈ X.U (X.nxt m) m) :
    ∃ l, X.GrpPathSpec (X.nxt m) m l := by
  have hga := X.mem_grp.1 (X.nxt_mem_grp hg)
  exact X.grp_path_exists_aux hga.2.1 hga.1 hm.2.1 (X.U_card hm him hg) hJ hEx

end TYSet

end PGraph

end GNW
end Source_PlanarTYGroup
