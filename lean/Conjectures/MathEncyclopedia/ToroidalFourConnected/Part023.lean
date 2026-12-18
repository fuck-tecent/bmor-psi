import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part010
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part012
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part013
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part014
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscOmega
open Classical

namespace GNW

namespace FiveDisc

variable {V : Type*}

 

 
noncomputable def dlt (a v : V) : ZMod 2 := if v = a then 1 else 0

 
noncomputable def edI (b c u v : V) : ZMod 2 :=
  (if u = b ∧ v = c then 1 else 0) + (if u = c ∧ v = b then 1 else 0)

lemma sum_edI {s : Finset V} {b c : V} (hb : b ∈ s) (hc : c ∈ s) (v : V) :
    ∑ u ∈ s, edI b c v u = dlt b v + dlt c v := by
  unfold edI dlt
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hv : v = b
    · simp [hv, hc]
    · simp [hv]
  · by_cases hv : v = c
    · simp [hv, hb]
    · simp [hv]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; rfl

lemma z2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma card_filter_eq_one_cast (s : Finset V) (f : V → ZMod 2) :
    ((s.filter fun u => f u = 1).card : ZMod 2) = ∑ u ∈ s, f u := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases zmod2_eq_zero_or_one (f u) with h | h <;> simp [h]

lemma even_of_cast_zero {m : ℕ} (h : (m : ZMod 2) = 0) : Even m := by
  rw [ZMod.natCast_eq_zero_iff_even] at h; exact h

lemma cast_zero_of_even {m : ℕ} (h : Even m) : (m : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff_even]; exact h

section TJoin

variable (Q : PGraph V)

 
lemma tjoin {A : Set V} {a b : V} (h : Q.ReachIn A a b) :
    ∃ y : V → V → ZMod 2, (∀ u v, y u v = y v u) ∧
      (∀ u v, y u v ≠ 0 → Q.adj u v ∧ u ∈ A ∧ v ∈ A) ∧
      ∀ v, ∑ u ∈ Q.verts, y v u = dlt a v + dlt b v := by
  induction h with
  | refl =>
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ h => absurd rfl h, fun v => ?_⟩
    simp only [Finset.sum_const_zero]
    exact (z2_add_self _).symm
  | @tail b c _ hbc ih =>
    obtain ⟨y, hys, hysupp, hysum⟩ := ih
    have hbc' : Q.adj b c := hbc.1
    refine ⟨fun u v => y u v + edI b c u v, fun u v => ?_, fun u v huv => ?_, fun v => ?_⟩
    · show y u v + edI b c u v = y v u + edI b c v u
      rw [hys u v]; unfold edI; congr 1; rw [add_comm]; congr 1 <;> simp [and_comm]
    · change y u v + edI b c u v ≠ 0 at huv
      by_cases hy : y u v = 0
      · rw [hy, zero_add] at huv
        unfold edI at huv
        by_cases h1 : u = b ∧ v = c
        · rw [h1.1, h1.2]; exact ⟨hbc', hbc.2.1, hbc.2.2⟩
        by_cases h2 : u = c ∧ v = b
        · rw [h2.1, h2.2]; exact ⟨Q.adj_symm hbc', hbc.2.2, hbc.2.1⟩
        simp [h1, h2] at huv
      · exact hysupp u v hy
    · rw [Finset.sum_add_distrib, hysum, sum_edI (Q.adj_mem hbc') (Q.adj_mem' hbc')]
      have : dlt b v + dlt b v = 0 := z2_add_self _
      calc dlt a v + dlt b v + (dlt b v + dlt c v) = dlt a v + (dlt b v + dlt b v) + dlt c v := by
            ring
        _ = dlt a v + dlt c v := by rw [this, add_zero]

end TJoin

 

lemma side_dartOnFace (Q : PGraph V) {s : V → V → Bool}
    (hs : ∀ {u v}, Q.adj u v → s v (Q.rot v u) = s u v) {a b c d : V} (hab : Q.adj a b)
    (h : Q.DartOnFace a b c d) : s c d = s a b := by
  obtain ⟨m, hm⟩ := h
  have key : ∀ m, s (Q.dartSeq a b m).1 (Q.dartSeq a b m).2 = s a b := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show s (Q.dartSeq a b m).2 (Q.rot (Q.dartSeq a b m).2 (Q.dartSeq a b m).1) = s a b
      rw [hs (Q.dartSeq_adj hab m), ih]
  have := key m
  rw [hm] at this
  exact this

 

section Omega

variable (Q : PGraph V) (R Z : Finset V) {n : ℕ} [NeZero n] (t o : Fin n → V) (ω : V)

 
noncomputable def tIdx (v : V) : Fin n := if h : ∃ j, t j = v then Classical.choose h else 0

lemma tIdx_t (ht : Function.Injective t) (j : Fin n) : tIdx t (t j) = j := by
  have h : ∃ i, t i = t j := ⟨j, rfl⟩
  unfold tIdx; rw [dif_pos h]; exact ht (Classical.choose_spec h)

 
def adjΩ (u v : V) : Prop :=
  (u ∈ R ∧ v ∈ R ∧ Q.adj u v) ∨ (u = ω ∧ ∃ j, t j = v) ∨ (v = ω ∧ ∃ j, t j = u)

 
noncomputable def rotΩ (v u : V) : V :=
  if v = ω then (if h : ∃ j, t j = u then t (finRotate n (Classical.choose h)) else u)
  else if Q.rot v (if u = ω then o (tIdx t v) else u) ∈ Z then ω
  else Q.rot v (if u = ω then o (tIdx t v) else u)

 
structure OmegaHyp : Prop where
  verts : Q.verts = R ∪ Z
  disj : Disjoint R Z
  ωR : ω ∉ R
  t_inj : Function.Injective t
  tR : ∀ j, t j ∈ R
  oZ : ∀ j, o j ∈ Z
  t_o : ∀ j, Q.adj (t j) (o j)
  RZ : ∀ v ∈ R, ∀ u ∈ Z, Q.adj v u → ∃ j, t j = v ∧ o j = u
  face : ∀ j, Q.DartOnFace (t j) (o j) (o (finRotate n j)) (t (finRotate n j))
  reach : ∀ j, Q.ReachIn ↑Z (o j) (o (finRotate n j))

variable {Q R Z t o ω}

section Lemmas

variable (H : OmegaHyp Q R Z t o ω)
include H

lemma OmegaHyp.ωZ_ne {v : V} (hv : v ∈ R) : v ≠ ω := fun h => H.ωR (h ▸ hv)

lemma OmegaHyp.not_mem_Z {v : V} (hv : v ∈ R) : v ∉ Z :=
  fun h => Finset.disjoint_left.1 H.disj hv h

lemma OmegaHyp.mem_RZ {v u : V} (h : Q.adj v u) : u ∈ R ∨ u ∈ Z := by
  have := Q.adj_mem' h
  rw [H.verts, Finset.mem_union] at this
  exact this

 
noncomputable def OmegaHyp.toNew (_H : OmegaHyp Q R Z t o ω) (r : V) : V := if r ∈ Z then ω else r

 
noncomputable def OmegaHyp.toOld (_H : OmegaHyp Q R Z t o ω) (v u : V) : V :=
  if u = ω then o (tIdx t v) else u

lemma OmegaHyp.rotΩ_R {v : V} (hv : v ∈ R) (u : V) :
    rotΩ Q Z t o ω v u = H.toNew (Q.rot v (H.toOld v u)) := by
  unfold rotΩ OmegaHyp.toNew OmegaHyp.toOld
  rw [if_neg (H.ωZ_ne hv)]

lemma OmegaHyp.rotΩ_ω (j : Fin n) : rotΩ Q Z t o ω ω (t j) = t (finRotate n j) := by
  have h : ∃ i, t i = t j := ⟨j, rfl⟩
  unfold rotΩ
  rw [if_pos rfl, dif_pos h]
  congr 2
  exact H.t_inj (Classical.choose_spec h)

lemma OmegaHyp.adjΩ_R {u v : V} (hu : u ∈ R) (hv : v ∈ R) :
    adjΩ Q R t ω u v ↔ Q.adj u v := by
  unfold adjΩ
  constructor
  · rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (H.ωZ_ne hu)
    · exact absurd h (H.ωZ_ne hv)
  · intro h; exact Or.inl ⟨hu, hv, h⟩

lemma OmegaHyp.adjΩ_ω_iff {u : V} : adjΩ Q R t ω ω u ↔ ∃ j, t j = u := by
  unfold adjΩ
  constructor
  · rintro (⟨h1, -, -⟩ | ⟨-, h⟩ | ⟨-, j, hj⟩)
    · exact absurd h1 H.ωR
    · exact h
    · exact absurd hj (H.ωZ_ne (H.tR j))
  · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)

lemma OmegaHyp.mem_R_of_adjΩ {v u : V} (hv : v ≠ ω) (h : adjΩ Q R t ω v u) : v ∈ R := by
  rcases h with ⟨h1, -, -⟩ | ⟨h1, -⟩ | ⟨-, j, rfl⟩
  · exact h1
  · exact absurd h1 hv
  · exact H.tR j

 
lemma OmegaHyp.Z_nbr {v u : V} (hv : v ∈ R) (hu : u ∈ Z) (h : Q.adj v u) :
    v = t (tIdx t v) ∧ u = o (tIdx t v) := by
  obtain ⟨j, rfl, rfl⟩ := H.RZ v hv u hu h
  rw [tIdx_t t H.t_inj]
  exact ⟨rfl, rfl⟩

 
lemma OmegaHyp.adj_toOld {v u : V} (hv : v ∈ R) (h : adjΩ Q R t ω v u) :
    Q.adj v (H.toOld v u) := by
  unfold OmegaHyp.toOld
  rcases h with ⟨-, hu, h⟩ | ⟨h1, -⟩ | ⟨h1, j, rfl⟩
  · rw [if_neg (H.ωZ_ne hu)]; exact h
  · exact absurd h1 (H.ωZ_ne hv)
  · rw [if_pos h1, tIdx_t t H.t_inj]; exact H.t_o j

lemma OmegaHyp.adj_toNew {v r : V} (hv : v ∈ R) (h : Q.adj v r) :
    adjΩ Q R t ω v (H.toNew r) := by
  unfold OmegaHyp.toNew
  by_cases hr : r ∈ Z
  · rw [if_pos hr]
    obtain ⟨hv', -⟩ := H.Z_nbr hv hr h
    exact Or.inr (Or.inr ⟨rfl, _, hv'.symm⟩)
  · rw [if_neg hr]
    have hrR : r ∈ R := (H.mem_RZ h).resolve_right hr
    exact Or.inl ⟨hv, hrR, h⟩

lemma OmegaHyp.toOld_toNew {v r : V} (hv : v ∈ R) (h : Q.adj v r) :
    H.toOld v (H.toNew r) = r := by
  unfold OmegaHyp.toNew OmegaHyp.toOld
  by_cases hr : r ∈ Z
  · rw [if_pos hr, if_pos rfl]; exact (H.Z_nbr hv hr h).2.symm
  · rw [if_neg hr]
    have hrR : r ∈ R := (H.mem_RZ h).resolve_right hr
    rw [if_neg (H.ωZ_ne hrR)]

lemma OmegaHyp.toNew_toOld {v u : V} (hv : v ∈ R) (h : adjΩ Q R t ω v u) :
    H.toNew (H.toOld v u) = u := by
  unfold OmegaHyp.toNew OmegaHyp.toOld
  rcases h with ⟨-, hu, -⟩ | ⟨h1, -⟩ | ⟨h1, j, rfl⟩
  · rw [if_neg (H.ωZ_ne hu), if_neg (H.not_mem_Z hu)]
  · exact absurd h1 (H.ωZ_ne hv)
  · rw [if_pos h1, tIdx_t t H.t_inj, if_pos (H.oZ j), h1]

lemma OmegaHyp.rotΩ_iterate {v u : V} (hv : v ∈ R) (h : adjΩ Q R t ω v u) (k : ℕ) :
    (rotΩ Q Z t o ω v)^[k] u = H.toNew ((Q.rot v)^[k] (H.toOld v u)) := by
  induction k with
  | zero => simp [H.toNew_toOld hv h]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, H.rotΩ_R hv, Function.iterate_succ_apply',
      H.toOld_toNew hv (Q.rot_iterate_adj (H.adj_toOld hv h) k)]

end Lemmas


 

section JordanPart

lemma z2_ite_eq_one (p : Prop) [Decidable p] : ((if p then (1 : ZMod 2) else 0) = 1) ↔ p := by
  by_cases h : p
  · simp [h]
  · simp only [h, if_false, iff_false]; exact zero_ne_one

 
noncomputable def prefixPar {n : ℕ} (f : Fin n → ZMod 2) (j : Fin n) : ZMod 2 :=
  ∑ i, if i.val ≤ j.val then f i else 0

lemma prefixPar_pred {n : ℕ} [NeZero n] (f : Fin n → ZMod 2) (hf : ∑ i, f i = 0) (j : Fin n) :
    prefixPar f ((finRotate n).symm j) + prefixPar f j = f j := by
  have hn : 0 < n := Fin.pos j
  have hpv := Pairing.val_pred_cases j
  have hsplit : ∀ m : ℕ, m < n → (∑ i : Fin n, if i.val ≤ m + 1 then f i else 0) =
      (∑ i : Fin n, if i.val ≤ m then f i else 0) +
        ∑ i : Fin n, if i.val = m + 1 then f i else 0 := by
    intro m _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i.val ≤ m
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : i.val = m + 1
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  have hsingle : ∀ k : Fin n, (∑ i : Fin n, if i.val = k.val then f i else 0) = f k := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; rw [if_neg (fun h => hik (Fin.ext h))]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hpvdef : Pairing.pred j = (finRotate n).symm j := rfl
  rw [hpvdef] at hpv
  unfold prefixPar
  rcases hpv with hpv | ⟨hpv1, hj0⟩
  · set m := ((finRotate n).symm j).val with hm
    rw [← hpv, hsplit m (by omega)]
    have : (∑ i : Fin n, if i.val = m + 1 then f i else 0) = f j := by
      rw [hpv]; exact hsingle j
    rw [this, ← add_assoc, z2_add_self, zero_add]
  · have hall : (∑ i : Fin n, if i.val ≤ ((finRotate n).symm j).val then f i else 0) = 0 := by
      rw [← hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos (by have := i.isLt; omega)]
    rw [hall, zero_add]
    have : (∑ i : Fin n, if i.val ≤ j.val then f i else 0) =
        ∑ i : Fin n, if i.val = j.val then f i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val = j.val
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [this, hsingle]

variable (H : OmegaHyp Q R Z t o ω)
include H

theorem OmegaHyp.jordanΩ (E : V → V → Prop) (hEs : ∀ {u v}, E u v → E v u)
    (hEadj : ∀ {u v}, E u v → adjΩ Q R t ω u v)
    (hEv : ∀ v, Even ((insert ω R).filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, adjΩ Q R t ω u v → s v (rotΩ Q Z t o ω v u) = s u v) ∧
      (∀ {u v}, adjΩ Q R t ω u v → (s u v ≠ s v u ↔ E u v)) := by
  
  set iI : Fin n → ZMod 2 := fun j => if E (t j) ω then 1 else 0 with hiI
  have hEω : ∀ {v}, E v ω → v ∈ R ∧ t (tIdx t v) = v := by
    intro v h
    rcases hEadj h with ⟨-, h1, -⟩ | ⟨rfl, j, hj⟩ | ⟨-, j, rfl⟩
    · exact absurd h1 H.ωR
    · exact absurd hj (H.ωZ_ne (H.tR j))
    · exact ⟨H.tR j, by rw [tIdx_t t H.t_inj]⟩
  have hωω : ¬ E ω ω := fun h => H.ωR (hEω h).1
  
  have hsumE : ∀ v, ∑ u ∈ insert ω R, (if E v u then (1 : ZMod 2) else 0) = 0 := by
    intro v
    rw [← card_filter_eq_one_cast]
    have : (insert ω R).filter (fun u => (if E v u then (1 : ZMod 2) else 0) = 1) =
        (insert ω R).filter (fun u => E v u) :=
      Finset.filter_congr (fun u _ => z2_ite_eq_one _)
    rw [this]
    exact cast_zero_of_even (hEv v)
  
  have hIeven : ∑ j, iI j = 0 := by
    have h1 := hsumE ω
    rw [Finset.sum_insert H.ωR, if_neg hωω, zero_add] at h1
    rw [← h1]
    have : ∑ u ∈ R, (if E ω u then (1 : ZMod 2) else 0) =
        ∑ u ∈ Finset.univ.image t, (if E ω u then (1 : ZMod 2) else 0) := by
      symm
      apply Finset.sum_subset
      · intro u hu
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact H.tR j
      · intro u _ hu
        rw [if_neg]
        intro he
        obtain ⟨-, h2⟩ := hEω (hEs he)
        exact hu (h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [this, Finset.sum_image (fun i _ j _ h => H.t_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hiI]
    by_cases h : E (t j) ω
    · rw [if_pos h, if_pos (hEs h)]
    · rw [if_neg h, if_neg (fun h' => h (hEs h'))]
  
  choose y hys hysupp hysum using fun j => tjoin Q (H.reach j)
  set pJ : Fin n → ZMod 2 := prefixPar iI with hpJ
  
  set e : V → V → ZMod 2 := fun u v =>
    (if E u v ∧ u ∈ R ∧ v ∈ R then 1 else 0) + (∑ j, iI j * edI (t j) (o j) u v) +
      ∑ j, pJ j * y j u v with he
  have hesymm : ∀ u v, e u v = e v u := by
    intro u v
    simp only [he]
    congr 1
    · congr 1
      · by_cases h : E u v ∧ u ∈ R ∧ v ∈ R
        · rw [if_pos h, if_pos ⟨hEs h.1, h.2.2, h.2.1⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨hEs h'.1, h'.2.2, h'.2.1⟩)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold edI; congr 1; rw [add_comm]; congr 1 <;> simp [and_comm]
    · refine Finset.sum_congr rfl fun j _ => by rw [hys j u v]
  set E' : V → V → Prop := fun u v => e u v = 1 with hE'
  have hE'adj : ∀ {u v}, E' u v → Q.adj u v := by
    intro u v h
    by_contra hna
    have h1 : (if E u v ∧ u ∈ R ∧ v ∈ R then (1 : ZMod 2) else 0) = 0 := by
      rw [if_neg]
      rintro ⟨hE, hu, hv⟩
      exact hna ((H.adjΩ_R hu hv).1 (hEadj hE))
    have h2 : ∀ j, edI (t j) (o j) u v = 0 := by
      intro j
      unfold edI
      rw [if_neg, if_neg, add_zero]
      · rintro ⟨rfl, rfl⟩; exact hna (Q.adj_symm (H.t_o j))
      · rintro ⟨rfl, rfl⟩; exact hna (H.t_o j)
    have h3 : ∀ j, y j u v = 0 := by
      intro j
      by_contra h
      exact hna (hysupp j u v h).1
    have : e u v = 0 := by
      simp only [he, h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hE'] at h
    rw [this] at h
    exact zero_ne_one h
  
  have hdeg : ∀ v, ∑ u ∈ Q.verts, e v u =
      (if v ∈ R then (if E v ω then 1 else 0) else 0) +
        (∑ j, iI j * (dlt (t j) v + dlt (o j) v)) +
        ∑ j, pJ j * (dlt (o j) v + dlt (o ((finRotate n) j)) v) := by
    intro v
    simp only [he]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Q.verts)]
    congr 1
    congr 1
    · 
      by_cases hv : v ∈ R
      · rw [if_pos hv]
        have h1 := hsumE v
        rw [Finset.sum_insert H.ωR] at h1
        have h2 : ∑ u ∈ Q.verts, (if E v u ∧ v ∈ R ∧ u ∈ R then (1 : ZMod 2) else 0) =
            ∑ u ∈ R, (if E v u then (1 : ZMod 2) else 0) := by
          rw [H.verts, Finset.sum_union H.disj]
          have hz : ∑ u ∈ Z, (if E v u ∧ v ∈ R ∧ u ∈ R then (1 : ZMod 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            rw [if_neg]; rintro ⟨-, -, huR⟩; exact H.not_mem_Z huR hu
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun u hu => ?_
          by_cases h : E v u
          · rw [if_pos ⟨h, hv, hu⟩, if_pos h]
          · rw [if_neg (fun h' => h h'.1), if_neg h]
        rw [h2]
        calc ∑ u ∈ R, (if E v u then (1 : ZMod 2) else 0)
            = ((if E v ω then 1 else 0) + ∑ u ∈ R, (if E v u then (1 : ZMod 2) else 0)) +
              (if E v ω then 1 else 0) := by rw [add_comm (if E v ω then (1 : ZMod 2) else 0), add_assoc, z2_add_self, add_zero]
          _ = if E v ω then 1 else 0 := by rw [h1, zero_add]
      · rw [if_neg hv]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [if_neg]; rintro ⟨-, h, -⟩; exact hv h
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, sum_edI (by rw [H.verts]; exact Finset.mem_union_left _ (H.tR j))
        (by rw [H.verts]; exact Finset.mem_union_right _ (H.oZ j))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hysum j]
  have heven : ∀ v, Even ((Q.verts.filter fun u => E' v u).card) := by
    intro v
    apply even_of_cast_zero
    rw [card_filter_eq_one_cast, hdeg]
    
    have hre : ∑ j, pJ j * dlt (o ((finRotate n) j)) v =
        ∑ j, pJ ((finRotate n).symm j) * dlt (o j) v :=
      Fintype.sum_equiv (finRotate n) _ _ (fun j => by rw [Equiv.symm_apply_apply])
    simp only [mul_add, Finset.sum_add_distrib, hre]
    have hpair : ∑ j, pJ j * dlt (o j) v + ∑ j, pJ ((finRotate n).symm j) * dlt (o j) v =
        ∑ j, iI j * dlt (o j) v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, add_comm (pJ j), hpJ, prefixPar_pred iI hIeven j]
    have hterm : (if v ∈ R then (if E v ω then (1 : ZMod 2) else 0) else 0) =
        ∑ j, iI j * dlt (t j) v := by
      by_cases hvt : ∃ j, t j = v
      · obtain ⟨j, rfl⟩ := hvt
        rw [if_pos (H.tR j), Finset.sum_eq_single j]
        · simp [dlt, hiI]
        · intro i _ hij
          simp only [dlt]
          rw [if_neg (fun h => hij (H.t_inj h.symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      · push Not at hvt
        have h0 : ∑ j, iI j * dlt (t j) v = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [dlt, (hvt j).symm]
        rw [h0]
        split_ifs with h1 h2
        · exact absurd (hEω h2).2 (hvt _)
        · rfl
        · rfl
    rw [hterm]
    calc ∑ j, iI j * dlt (t j) v + (∑ j, iI j * dlt (t j) v + ∑ j, iI j * dlt (o j) v) +
          (∑ j, pJ j * dlt (o j) v + ∑ j, pJ ((finRotate n).symm j) * dlt (o j) v)
        = (∑ j, iI j * dlt (t j) v + ∑ j, iI j * dlt (t j) v) +
          (∑ j, iI j * dlt (o j) v + ∑ j, iI j * dlt (o j) v) := by rw [hpair]; ring
      _ = 0 := by rw [z2_add_self, z2_add_self, add_zero]
  have hE's : ∀ {u v}, E' u v → E' v u := by
    intro u v h; simp only [hE'] at h ⊢; rw [hesymm]; exact h
  obtain ⟨s, hsface, hsflip⟩ := Q.jordan E' hE's hE'adj (fun v => by convert heven v)
  
  have he_RR : ∀ {u v}, u ∈ R → v ∈ R → e u v = if E u v then 1 else 0 := by
    intro u v hu hv
    have h2 : ∀ j, edI (t j) (o j) u v = 0 := by
      intro j; unfold edI
      have c1 : ¬ (u = t j ∧ v = o j) := fun h => H.not_mem_Z hv (by rw [h.2]; exact H.oZ j)
      have c2 : ¬ (u = o j ∧ v = t j) := fun h => H.not_mem_Z hu (by rw [h.1]; exact H.oZ j)
      rw [if_neg c1, if_neg c2, add_zero]
    have h3 : ∀ j, y j u v = 0 := by
      intro j; by_contra h; exact H.not_mem_Z hu (hysupp j u v h).2.1
    simp only [he, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases h : E u v
    · rw [if_pos ⟨h, hu, hv⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  have he_to : ∀ j, e (t j) (o j) = iI j := by
    intro j
    have h1 : ¬ (E (t j) (o j) ∧ t j ∈ R ∧ o j ∈ R) := fun h => H.not_mem_Z h.2.2 (H.oZ j)
    have h2 : ∑ i, iI i * edI (t i) (o i) (t j) (o j) = iI j := by
      rw [Finset.sum_eq_single j]
      · unfold edI
        have c2 : ¬ (t j = o j ∧ o j = t j) :=
          fun h => H.not_mem_Z (H.tR j) (by rw [h.1]; exact H.oZ j)
        rw [if_pos ⟨rfl, rfl⟩, if_neg c2, add_zero, mul_one]
      · intro i _ hij
        unfold edI
        have c1 : ¬ (t j = t i ∧ o j = o i) := fun h => hij (H.t_inj h.1).symm
        have c2 : ¬ (t j = o i ∧ o j = t i) :=
          fun h => H.not_mem_Z (H.tR j) (by rw [h.1]; exact H.oZ i)
        rw [if_neg c1, if_neg c2, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h3 : ∀ i, y i (t j) (o j) = 0 := by
      intro i; by_contra h; exact H.not_mem_Z (H.tR j) (hysupp i _ _ h).2.1
    simp only [he, if_neg h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hE'_to : ∀ j, E' (t j) (o j) ↔ E (t j) ω := by
    intro j
    simp only [hE', he_to, hiI]
    exact z2_ite_eq_one _
  refine ⟨fun u v => if u = ω then s (o (tIdx t v)) v else if v = ω then s u (o (tIdx t u))
    else s u v, ?_, ?_⟩
  · 
    intro u v huv
    by_cases hvω : v = ω
    · subst hvω
      obtain ⟨j, rfl⟩ : ∃ j, t j = u := by
        rcases huv with ⟨-, h1, -⟩ | ⟨rfl, j, hj⟩ | ⟨-, h⟩
        · exact absurd h1 H.ωR
        · exact absurd hj (H.ωZ_ne (H.tR j))
        · exact h
      have hfc := side_dartOnFace Q hsface (H.t_o j) (H.face j)
      simp only [H.rotΩ_ω, if_pos rfl, tIdx_t t H.t_inj, if_neg (H.ωZ_ne (H.tR j))]
      exact hfc
    · have huv' : adjΩ Q R t ω v u := by
        rcases huv with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1, Q.adj_symm h3⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
      have hvR := H.mem_R_of_adjΩ hvω huv'
      have hu' := H.adj_toOld hvR huv'
      have hface := hsface (Q.adj_symm hu')
      rw [H.rotΩ_R hvR]
      simp only [if_neg hvω]
      have hL : (if H.toNew (Q.rot v (H.toOld v u)) = ω then s v (o (tIdx t v))
          else s v (H.toNew (Q.rot v (H.toOld v u)))) = s v (Q.rot v (H.toOld v u)) := by
        unfold OmegaHyp.toNew
        by_cases hr : Q.rot v (H.toOld v u) ∈ Z
        · rw [if_pos hr, if_pos rfl, ← (H.Z_nbr hvR hr (Q.rot_adj hu')).2]
        · rw [if_neg hr]
          have hrR : Q.rot v (H.toOld v u) ∈ R := (H.mem_RZ (Q.rot_adj hu')).resolve_right hr
          rw [if_neg (H.ωZ_ne hrR)]
      rw [hL, hface]
      unfold OmegaHyp.toOld
      by_cases huω : u = ω
      · rw [if_pos huω, if_pos huω]
      · rw [if_neg huω, if_neg huω]
  · 
    intro u v huv
    rcases huv with ⟨hu, hv, hQ⟩ | ⟨hu, j, rfl⟩ | ⟨hv, j, rfl⟩
    · simp only [if_neg (H.ωZ_ne hu), if_neg (H.ωZ_ne hv)]
      rw [hsflip hQ]
      show e u v = 1 ↔ E u v
      rw [he_RR hu hv]; exact z2_ite_eq_one _
    · rw [hu]
      simp only [if_pos rfl, ↓reduceIte, if_neg (H.ωZ_ne (H.tR j)), tIdx_t t H.t_inj]
      rw [hsflip (Q.adj_symm (H.t_o j))]
      have : E' (o j) (t j) ↔ E' (t j) (o j) := ⟨hE's, hE's⟩
      rw [this, hE'_to]
      exact ⟨hEs, hEs⟩
    · rw [hv]
      simp only [if_pos rfl, ↓reduceIte, if_neg (H.ωZ_ne (H.tR j)), tIdx_t t H.t_inj]
      rw [hsflip (H.t_o j), hE'_to]

end JordanPart

 
noncomputable def OmegaHyp.toPDisc (H : OmegaHyp Q R Z t o ω) : PDisc V n where
  Γ :=
    { verts := insert ω R
      adj := adjΩ Q R t ω
      adj_symm := fun h => by
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1, Q.adj_symm h3⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
      adj_irrefl := fun v h => by
        rcases h with ⟨-, -, h⟩ | ⟨h1, j, rfl⟩ | ⟨h1, j, rfl⟩
        · exact Q.adj_irrefl v h
        · exact H.ωZ_ne (H.tR j) h1
        · exact H.ωZ_ne (H.tR j) h1
      adj_mem := fun h => by
        rcases h with ⟨h1, -, -⟩ | ⟨rfl, -⟩ | ⟨-, j, rfl⟩
        · exact Finset.mem_insert_of_mem h1
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (H.tR j)
      rot := rotΩ Q Z t o ω
      rot_adj := fun {v u} h => by
        by_cases hv : v = ω
        · rw [hv] at h ⊢
          obtain ⟨j, rfl⟩ := H.adjΩ_ω_iff.1 h
          rw [H.rotΩ_ω]; exact H.adjΩ_ω_iff.2 ⟨_, rfl⟩
        · have hvR := H.mem_R_of_adjΩ hv h
          rw [H.rotΩ_R hvR]
          exact H.adj_toNew hvR (Q.rot_adj (H.adj_toOld hvR h))
      rot_inj := fun {v u w} hu hw h => by
        by_cases hv : v = ω
        · rw [hv] at hu hw h
          obtain ⟨j, rfl⟩ := H.adjΩ_ω_iff.1 hu
          obtain ⟨j', rfl⟩ := H.adjΩ_ω_iff.1 hw
          rw [H.rotΩ_ω, H.rotΩ_ω] at h
          exact congrArg t ((finRotate n).injective (H.t_inj h))
        · have hvR := H.mem_R_of_adjΩ hv hu
          rw [H.rotΩ_R hvR, H.rotΩ_R hvR] at h
          have h1 := congrArg (H.toOld v) h
          rw [H.toOld_toNew hvR (Q.rot_adj (H.adj_toOld hvR hu)),
            H.toOld_toNew hvR (Q.rot_adj (H.adj_toOld hvR hw))] at h1
          have h2 := Q.rot_inj (H.adj_toOld hvR hu) (H.adj_toOld hvR hw) h1
          rw [← H.toNew_toOld hvR hu, ← H.toNew_toOld hvR hw, h2]
      rot_orbit := fun {v u w} hu hw => by
        by_cases hv : v = ω
        · rw [hv] at hu hw ⊢
          obtain ⟨j, rfl⟩ := H.adjΩ_ω_iff.1 hu
          obtain ⟨j', rfl⟩ := H.adjΩ_ω_iff.1 hw
          have key : ∀ k : ℕ, (rotΩ Q Z t o ω ω)^[k] (t j) = t ((finRotate n)^[k] j) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply', ih, H.rotΩ_ω,
                Function.iterate_succ_apply']
          obtain ⟨k, hk⟩ : ∃ k : ℕ, (finRotate n ^ k) j = j' := by
            have hn : 0 < n := Fin.pos j
            refine ⟨(j'.val + (n - j.val)) % n, ?_⟩
            apply Fin.ext
            rw [Pairing.val_rot]
            rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm j.val j'.val, Nat.add_assoc,
              Nat.add_sub_cancel' j.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j'.isLt]
          refine ⟨k, ?_⟩
          rw [key, Equiv.Perm.iterate_eq_pow, hk]
        · have hvR := H.mem_R_of_adjΩ hv hu
          obtain ⟨k, hk⟩ := Q.rot_orbit (H.adj_toOld hvR hu) (H.adj_toOld hvR hw)
          refine ⟨k, ?_⟩
          rw [H.rotΩ_iterate hvR hu, hk, H.toNew_toOld hvR hw]
      jordan := fun E hEs hEadj hEv => H.jordanΩ E hEs hEadj hEv }
  ω := ω
  t := t
  ω_mem := Finset.mem_insert_self _ _
  t_adj i := Or.inr (Or.inl ⟨rfl, i, rfl⟩)
  t_all v h := H.adjΩ_ω_iff.1 h
  t_inj := H.t_inj
  t_rot i := H.rotΩ_ω i

end Omega

section OmegaApi

variable {Q : PGraph V} {R Z : Finset V} {n : ℕ} [NeZero n] {t o : Fin n → V} {ω : V}
  (H : OmegaHyp Q R Z t o ω)

@[simp] lemma OmegaHyp.toPDisc_verts : H.toPDisc.Γ.verts = insert ω R := rfl
@[simp] lemma OmegaHyp.toPDisc_ω : H.toPDisc.ω = ω := rfl
@[simp] lemma OmegaHyp.toPDisc_t : H.toPDisc.t = t := rfl
lemma OmegaHyp.toPDisc_adj : H.toPDisc.Γ.adj = adjΩ Q R t ω := rfl

lemma OmegaHyp.toPDisc_adj_R {u v : V} (hu : u ∈ R) (hv : v ∈ R) :
    H.toPDisc.Γ.adj u v ↔ Q.adj u v := H.adjΩ_R hu hv

end OmegaApi

end FiveDisc

end GNW
end Source_TorusFiveDiscOmega

section Source_TorusSixLeaves
open Equiv Function Fin.NatCast

namespace GNW.CMap

 


theorem leaves_le_three_of_layout {nK : ℕ} [NeZero nK] (P : Pairing nK) (sgn : Fin nK → ℤ)
    (hfix : ∀ j, P.π j = j ↔ sgn j = 0) (hopp : ∀ j, P.π j ≠ j → sgn j + sgn (P.π j) = 0)
    (j₀ dir : Fin nK) (hdir : dir = 1 ∨ dir = -1) (m p nR : ℕ) (hpm : p < m)
    (hsize : 2 * m + 2 + nR ≤ nK)
    (hi_up : ∀ t : ℕ, t ≤ p → sgn (j₀ + (t : Fin nK) * dir) = 1)
    (hi_down : ∀ t : ℕ, p < t → t ≤ m → sgn (j₀ + (t : Fin nK) * dir) = -1)
    (sR : ∀ t : ℕ, m < t → t ≤ m + nR → sgn (j₀ + (t : Fin nK) * dir) = -1)
    (lo_last : sgn (j₀ + ((m + 1 + nR : ℕ) : Fin nK) * dir) = 1 ∨
      sgn (j₀ + ((m + 1 + nR : ℕ) : Fin nK) * dir) = 0)
    (lo_up : ∀ t : ℕ, 0 < t → t < m - p → sgn (j₀ + ((m + 1 + nR + t : ℕ) : Fin nK) * dir) = 1)
    (lo_down : ∀ t : ℕ, m - p ≤ t → t < m → sgn (j₀ + ((m + 1 + nR + t : ℕ) : Fin nK) * dir) = -1)
    (lo_first : sgn (j₀ + ((2 * m + 1 + nR : ℕ) : Fin nK) * dir) = -1 ∨
      sgn (j₀ + ((2 * m + 1 + nR : ℕ) : Fin nK) * dir) = 0)
    (sL : ∀ t : ℕ, 2 * m + 1 + nR < t → t < nK → sgn (j₀ + (t : Fin nK) * dir) = 1)
    (hpeak : ¬ (P.π (j₀ + (p : Fin nK) * dir) = j₀ + ((p + 1 : ℕ) : Fin nK) * dir ∧
      P.π (j₀ + ((m + 1 + nR + (m - p - 1) : ℕ) : Fin nK) * dir) =
        j₀ + ((m + 1 + nR + (m - p) : ℕ) : Fin nK) * dir)) :
    P.leaves.card ≤ 3 :=
  leaves_le_three_core P sgn hfix hopp (fun t => j₀ + (t : Fin nK) * dir)
    (fun b => if dir = 1 then j₀ + (b : Fin nK) * dir
      else j₀ + (((b + 1) % nK : ℕ) : Fin nK) * dir)
    m p nR hpm hsize (layout_inj j₀ dir hdir) (layout_surj j₀ dir hdir)
    (fun i _ hl => layout_leaf P j₀ dir hdir i hl)
    hi_up hi_down sR lo_last lo_up lo_down lo_first sL hpeak

end GNW.CMap
end Source_TorusSixLeaves

section Source_TorusFiveDiscSub
open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm


variable {X : Type*} [Fintype X] [DecidableEq X]

lemma pred_pow_iff {f : Perm X} {P : X → Prop} (hf : ∀ x, P (f x) ↔ P x) (n : ℕ) (x : X) :
    P ((f ^ n) x) ↔ P x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]

lemma pred_iff_of_sameCycle {f : Perm X} {P : X → Prop} (hf : ∀ x, P (f x) ↔ P x) {a b : X}
    (h : f.SameCycle a b) : P a ↔ P b := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  exact (pred_pow_iff hf n a).symm

lemma pred_iff_of_orbRel {f g : Perm X} {P : X → Prop} (hf : ∀ x, P (f x) ↔ P x)
    (hg : ∀ x, P (g x) ↔ P x) {a b : X} (h : orbRel f g a b) : P a ↔ P b :=
  eqvGen_le (S := fun a b => (P a ↔ P b))
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun c d hcd => by
      rcases hcd with rfl | rfl
      · exact (hf c).symm
      · exact (hg c).symm) h

 

section Sigma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : X → ι)

 
abbrev cellPerm (f : Perm X) (hf : ∀ x, κ (f x) = κ x) (i : ι) : Perm {x // κ x = i} :=
  f.subtypePerm (fun x => by rw [hf])

theorem numCycles_sigma (f : Perm X) (hf : ∀ x, κ (f x) = κ x) :
    numCycles f = ∑ i, numCycles (cellPerm κ f hf i) := by
  classical
  unfold numCycles
  rw [← Nat.card_sigma]
  symm
  let Φ : (Σ i, Quotient (SameCycle.setoid (cellPerm κ f hf i))) →
      Quotient (SameCycle.setoid f) := fun s =>
    Quotient.lift (fun a => Quotient.mk (SameCycle.setoid f) a.1)
      (fun a b h => Quotient.sound (sameCycle_subtypePerm.1 h)) s.2
  apply Nat.card_eq_of_bijective Φ
  constructor
  · rintro ⟨i, q⟩ ⟨j, q'⟩ h
    induction q using Quotient.inductionOn with
    | h a =>
      induction q' using Quotient.inductionOn with
      | h b =>
        have hab : f.SameCycle a.1 b.1 := Quotient.exact h
        have hij : i = j := by
          rw [← a.2, ← b.2]
          exact ((pred_iff_of_sameCycle (P := fun x => κ x = κ a.1)
            (fun x => by rw [hf]) hab).1 rfl).symm
        subst hij
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        exact Quotient.sound (sameCycle_subtypePerm.2 hab)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨⟨κ x, Quotient.mk _ ⟨x, rfl⟩⟩, rfl⟩

lemma orbRel_cell_iff (f g : Perm X) (hf : ∀ x, κ (f x) = κ x) (hg : ∀ x, κ (g x) = κ x)
    (i : ι) (a b : {x // κ x = i}) :
    orbRel (cellPerm κ f hf i) (cellPerm κ g hg i) a b ↔ orbRel f g a.1 b.1 := by
  constructor
  · intro h
    refine eqvGen_le (S := fun a b : {x // κ x = i} => orbRel f g a.1 b.1)
      ⟨fun a => (orbRel_equivalence f g).refl _, fun h => (orbRel_equivalence f g).symm h,
        fun h1 h2 => (orbRel_equivalence f g).trans h1 h2⟩ (fun c d hcd => ?_) h
    rcases hcd with rfl | rfl
    · exact orbRel_left c.1
    · exact orbRel_right c.1
  · intro h
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only at h ⊢
    have key : ∀ x y, orbRel f g x y → ∀ (hx : κ x = i) (hy : κ y = i),
        orbRel (cellPerm κ f hf i) (cellPerm κ g hg i) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        intro hx hy
        rcases hr with rfl | rfl
        · exact orbRel_left (f := cellPerm κ f hf i) (g := cellPerm κ g hg i) ⟨x, hx⟩
        · exact orbRel_right (f := cellPerm κ f hf i) (g := cellPerm κ g hg i) ⟨x, hx⟩
      | refl x => intro hx _; exact (orbRel_equivalence _ _).refl _
      | symm x y _ ih => intro hx hy; exact (orbRel_equivalence _ _).symm (ih hy hx)
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz
        have hy : κ y = i := by
          rw [← hx]
          exact ((pred_iff_of_orbRel (P := fun w => κ w = κ x) (fun w => by rw [hf])
            (fun w => by rw [hg]) hxy).1 rfl)
        exact (orbRel_equivalence _ _).trans (ih1 hx hy) (ih2 hy hz)
    exact key a b h ha hb

theorem numOrbits_sigma (f g : Perm X) (hf : ∀ x, κ (f x) = κ x) (hg : ∀ x, κ (g x) = κ x) :
    numOrbits f g = ∑ i, numOrbits (cellPerm κ f hf i) (cellPerm κ g hg i) := by
  classical
  unfold numOrbits
  rw [← Nat.card_sigma]
  symm
  let Φ : (Σ i, Quotient (orbSetoid (cellPerm κ f hf i) (cellPerm κ g hg i))) →
      Quotient (orbSetoid f g) := fun s =>
    Quotient.lift (fun a => Quotient.mk (orbSetoid f g) a.1)
      (fun a b h => Quotient.sound ((orbRel_cell_iff κ f g hf hg _ a b).1 h)) s.2
  apply Nat.card_eq_of_bijective Φ
  constructor
  · rintro ⟨i, q⟩ ⟨j, q'⟩ h
    induction q using Quotient.inductionOn with
    | h a =>
      induction q' using Quotient.inductionOn with
      | h b =>
        have hab : orbRel f g a.1 b.1 := Quotient.exact h
        have hij : i = j := by
          rw [← a.2, ← b.2]
          exact ((pred_iff_of_orbRel (P := fun x => κ x = κ a.1) (fun x => by rw [hf])
            (fun x => by rw [hg]) hab).1 rfl).symm
        subst hij
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        exact Quotient.sound ((orbRel_cell_iff κ f g hf hg _ a b).2 hab)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨⟨κ x, Quotient.mk _ ⟨x, rfl⟩⟩, rfl⟩

theorem card_sigma_fibers : Fintype.card X = ∑ i, Fintype.card {x // κ x = i} := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv κ).symm

theorem psi_sigma (f g : Perm X) (hf : ∀ x, κ (f x) = κ x) (hg : ∀ x, κ (g x) = κ x) :
    psi f g = ∑ i, psi (cellPerm κ f hf i) (cellPerm κ g hg i) := by
  have hfg : ∀ x, κ ((f * g) x) = κ x := fun x => by rw [Perm.mul_apply, hf, hg]
  have hmul : ∀ i, cellPerm κ (f * g) hfg i = cellPerm κ f hf i * cellPerm κ g hg i := by
    intro i; ext x; rfl
  unfold psi
  rw [numCycles_sigma κ f hf, numCycles_sigma κ (f * g) hfg, numCycles_sigma κ g hg,
    numOrbits_sigma κ f g hf hg, card_sigma_fibers κ]
  simp only [hmul, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

end Sigma

 

theorem psi_le_zero (f g : Perm X) : psi f g ≤ 0 := by
  have h := numCycles_add_le f g
  unfold psi
  omega

theorem psi_even (f g : Perm X) : Even (psi f g) := by
  have hs : Perm.sign (f * g) = Perm.sign f * Perm.sign g := Perm.sign_mul _ _
  rw [sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, ← pow_add] at hs
  have hs' := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs'
  have hpar : Even (Fintype.card X + numCycles (f * g)) ↔
      Even (Fintype.card X + numCycles f + (Fintype.card X + numCycles g)) := by
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite] at hs'
    split_ifs at hs' with h1 h2 h2 <;> tauto
  unfold psi
  simp only [Nat.even_add] at hpar
  rw [Int.even_sub, Int.even_sub, Int.even_add, Int.even_add]
  simp only [Int.even_coe_nat, even_two, Even.mul_right, true_iff]
  tauto

lemma psi_one : psi (1 : Perm X) 1 = 0 := by
  have h1 := numCycles_le_numOrbits_one (1 : Perm X)
  have h2 : numOrbits (1 : Perm X) 1 ≤ Fintype.card X := by
    unfold numOrbits
    rw [← Nat.card_eq_fintype_card (α := X)]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  rw [numCycles_one] at h1
  unfold psi
  rw [mul_one, numCycles_one]
  omega

 

theorem psi_cmap {Y : Type*} [Fintype Y] [DecidableEq Y] (N : CMap Y) :
    psi N.σ N.α = N.euler - 2 * N.numComponents := by
  have h := N.two_mul_numE
  unfold psi CMap.euler
  rw [N.numV_eq, N.numE_eq, N.numF_eq]
  show _ = _ - 2 * (numOrbits N.σ N.α : ℤ)
  have : N.φ = N.σ * N.α := rfl
  rw [this, N.numE_eq] at *
  omega

 
def subMap {U : X → Prop} [DecidablePred U] (f g : Perm X) (hf : ∀ x, U (f x) ↔ U x)
    (hg : ∀ x, U (g x) ↔ U x) (hgg : ∀ x, U x → g (g x) = x) (hgne : ∀ x, U x → g x ≠ x) :
    CMap {x // U x} where
  σ := f.subtypePerm hf
  α := g.subtypePerm hg
  α_α x := Subtype.ext (by simp [hgg x.1 x.2])
  α_ne x h := hgne x.1 x.2 (congrArg Subtype.val h)

 

theorem exists_sphere (σ α : Perm X) (hαα : ∀ z, α (α z) = z) (hαne : ∀ z, α z ≠ z)
    (hloop : ∀ z, ¬ σ.SameCycle z (α z)) (hM : -2 ≤ psi σ α)
    (κ : X → Fin 3) (hκα : ∀ z, κ (α z) = κ z)
    (hκσ : ∀ a b, σ.SameCycle a b → κ a ≠ 2 → κ b ≠ 2 → κ a = κ b)
    (hconn : ∀ i : Fin 3, i ≠ 2 → ∀ a b, κ a = i → κ b = i →
      Relation.ReflTransGen (fun x y => κ y = i ∧ (σ.SameCycle x y ∨ y = α x)) a b)
    (hne : ∀ i : Fin 3, i ≠ 2 → ∃ a, κ a = i) :
    ∃ i : Fin 3, i ≠ 2 ∧ ∃ N : CMap {x // κ x = i}, N.IsSphere ∧ (∀ a, (N.α a).1 = α a.1) ∧
      ∀ a b, N.σ.SameCycle a b ↔ σ.SameCycle a.1 b.1 := by
  classical
  set T : Finset X := Finset.univ.filter fun z => κ z = 2 with hT
  have hmemT : ∀ z, z ∈ T ↔ κ z = 2 := by intro z; simp [hT]
  have hTα : ∀ z ∈ T, α z ∈ T := by
    intro z hz; rw [hmemT] at hz ⊢; rw [hκα]; exact hz
  obtain ⟨f, g, hd⟩ := exists_isDel σ α hαα hαne hloop T hTα
  
  have hfT : ∀ z, z ∉ T → f z ∉ T := by
    intro z hz hfz
    have h1 := hd.f_fix _ hfz
    have : f z = z := f.injective h1
    exact hz (this ▸ hfz)
  have hf : ∀ z, κ (f z) = κ z := by
    intro z
    by_cases hz : z ∈ T
    · rw [hd.f_fix z hz]
    · have hsc : σ.SameCycle z (f z) :=
        hd.sc_le _ _ ((Perm.SameCycle.refl f z).apply_right)
      have h1 : κ z ≠ 2 := fun h => hz ((hmemT z).2 h)
      have h2 : κ (f z) ≠ 2 := fun h => hfT z hz ((hmemT _).2 h)
      exact (hκσ _ _ hsc h1 h2).symm
  have hg : ∀ z, κ (g z) = κ z := by
    intro z
    rw [hd.g_apply]
    split_ifs
    · rfl
    · exact hκα z
  have hgα : ∀ z, κ z ≠ 2 → g z = α z := by
    intro z hz
    rw [hd.g_apply, if_neg (fun h => hz ((hmemT z).1 h))]
  
  have hsum := psi_sigma κ f g hf hg
  rw [Fin.sum_univ_three] at hsum
  have h2 : psi (cellPerm κ f hf 2) (cellPerm κ g hg 2) = 0 := by
    have e1 : cellPerm κ f hf 2 = 1 := by
      ext x; exact congrArg id (hd.f_fix x.1 ((hmemT _).2 x.2))
    have e2 : cellPerm κ g hg 2 = 1 := by
      ext x
      show g x.1 = x.1
      rw [hd.g_apply, if_pos ((hmemT _).2 x.2)]
    rw [e1, e2]; exact psi_one
  have hp0 := psi_le_zero (cellPerm κ f hf 0) (cellPerm κ g hg 0)
  have hp1 := psi_le_zero (cellPerm κ f hf 1) (cellPerm κ g hg 1)
  obtain ⟨k0, hk0⟩ := psi_even (cellPerm κ f hf 0) (cellPerm κ g hg 0)
  obtain ⟨k1, hk1⟩ := psi_even (cellPerm κ f hf 1) (cellPerm κ g hg 1)
  have hle := hd.psi_le
  
  have hzero : ∃ i : Fin 3, i ≠ 2 ∧ psi (cellPerm κ f hf i) (cellPerm κ g hg i) = 0 := by
    by_cases h0 : psi (cellPerm κ f hf 0) (cellPerm κ g hg 0) = 0
    · exact ⟨0, by decide, h0⟩
    · refine ⟨1, by decide, ?_⟩
      omega
  obtain ⟨i, hi2, hpi⟩ := hzero
  
  let N : CMap {x // κ x = i} :=
    subMap (U := fun x => κ x = i) f g (fun x => by rw [hf]) (fun x => by rw [hg])
      (fun x hx => by
        have h1 : κ x ≠ 2 := by rw [hx]; exact hi2
        have h2 : κ (α x) ≠ 2 := by rw [hκα, hx]; exact hi2
        rw [hgα x h1, hgα (α x) h2, hαα])
      (fun x hx => by
        have h1 : κ x ≠ 2 := by rw [hx]; exact hi2
        rw [hgα x h1]; exact hαne x)
  have hNσ : N.σ = cellPerm κ f hf i := rfl
  have hNα : N.α = cellPerm κ g hg i := rfl
  have hsc : ∀ a b : {x // κ x = i}, N.σ.SameCycle a b ↔ σ.SameCycle a.1 b.1 := by
    intro a b
    rw [hNσ, sameCycle_subtypePerm]
    have ha : a.1 ∉ T := fun h => hi2 (a.2.symm.trans ((hmemT _).1 h))
    have hb : b.1 ∉ T := fun h => hi2 (b.2.symm.trans ((hmemT _).1 h))
    exact ⟨hd.sc_le _ _, hd.sc_ge _ _ ha hb⟩
  have hαval : ∀ a : {x // κ x = i}, (N.α a).1 = α a.1 := by
    intro a
    rw [hNα]
    exact hgα a.1 (by rw [a.2]; exact hi2)
  
  have hNconn : N.Connected := by
    intro a b
    have hstep : ∀ x y : X, (hx : κ x = i) → κ y = i → (σ.SameCycle x y ∨ y = α x) →
        ∀ hy : κ y = i, Relation.ReflTransGen (fun u v => v = N.σ u ∨ v = N.α u)
          ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx _ hxy hy
      rcases hxy with hxy | hxy
      · have hs : N.σ.SameCycle ⟨x, hx⟩ ⟨y, hy⟩ := (hsc _ _).2 hxy
        obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 hs
        rw [← hn]
        exact N.reflTransGen_pow N.σ (fun c => Or.inl rfl) _ n
      · refine Relation.ReflTransGen.single (Or.inr ?_)
        apply Subtype.ext
        rw [hαval]; exact hxy
    have key : ∀ y, Relation.ReflTransGen (fun x y => κ y = i ∧ (σ.SameCycle x y ∨ y = α x))
        a.1 y → ∀ hy : κ y = i,
        Relation.ReflTransGen (fun u v => v = N.σ u ∨ v = N.α u) a ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail u v huv hst ih =>
        intro hv
        have hu : κ u = i := by
          rcases Relation.ReflTransGen.cases_tail huv with h | ⟨w, _, hw⟩
          · rw [h]; exact a.2
          · exact hw.1
        exact (ih hu).trans (hstep u v hu hst.1 hst.2 hv)
    exact key b.1 (hconn i hi2 a.1 b.1 a.2 b.2) b.2
  have hcomp : N.numComponents = 1 := by
    obtain ⟨a, ha⟩ := hne i hi2
    have : Nonempty {x // κ x = i} := ⟨⟨a, ha⟩⟩
    exact (N.connected_iff_numComponents_eq_one).1 hNconn
  have hψN : psi N.σ N.α = N.euler - 2 * N.numComponents := psi_cmap N
  rw [hNσ, hNα, hpi, hcomp] at hψN
  refine ⟨i, hi2, N, ⟨hNconn, by push_cast at hψN; linarith⟩, hαval, hsc⟩

end FiveDisc

end GNW
end Source_TorusFiveDiscSub
