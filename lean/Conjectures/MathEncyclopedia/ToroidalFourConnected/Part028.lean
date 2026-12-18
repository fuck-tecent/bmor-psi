import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part021
import Mathlib.Logic.Equiv.Fin.Rotate

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscFourLink
open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

include K in
 
lemma mapSimple : M.IsSimple := ⟨K.noLoop, K.noMulti⟩

lemma lnk_vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by
  simp [tDart, ω, CMap.vert_σ_pow]

lemma lnk_t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (K.lnk_vert_tDart i)

lemma lnk_t_inj : Function.Injective K.t := fun i j h => K.term_inj i j h

lemma lnk_tDart_inj : Function.Injective K.tDart :=
  fun i j h => K.term_inj i j (congrArg M.head h)

 
lemma lnk_exists_tDart {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [ω] using K.lnk_vert_tDart i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ K.lnk_tDart_inj]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩

 
lemma adj_ω_eq_t {w : M.Vertex} (h : M.Adj K.ω w) : ∃ i, w = K.t i := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨i, rfl⟩ := K.lnk_exists_tDart hd
  exact ⟨i, rfl⟩

 
lemma adj_ω_t (i : Fin K.n) : M.Adj K.ω (K.t i) := ⟨K.tDart i, K.lnk_vert_tDart i, rfl⟩

 
def linkE (P : Pairing K.n) (F : Finset D) (u v : M.Vertex) : Prop :=
  (∃ d ∈ F, M.vert d = u ∧ M.head d = v) ∨ (u = K.ω ∧ ∃ i, P.π i ≠ i ∧ v = K.t i) ∨
    (v = K.ω ∧ ∃ i, P.π i ≠ i ∧ u = K.t i)

variable {K} {P : Pairing K.n} {F : Finset D}

 

lemma lnk_degIn_pos {d : D} (hd : d ∈ F) : M.degIn F (M.vert d) ≠ 0 := by
  unfold CMap.degIn
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hd, rfl⟩)

lemma lnk_exists_of_degIn {v : M.Vertex} (h : M.degIn F v ≠ 0) : ∃ d ∈ F, M.vert d = v := by
  unfold CMap.degIn at h
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2⟩

lemma lnk_eq_of_deg_le_one {v : M.Vertex} (h : M.degIn F v ≤ 1) {d e : D} (hd : d ∈ F)
    (hdv : M.vert d = v) (he : e ∈ F) (hev : M.vert e = v) : d = e :=
  Finset.card_le_one.1 h d (Finset.mem_filter.2 ⟨hd, hdv⟩) e (Finset.mem_filter.2 ⟨he, hev⟩)

omit [Fintype D] [DecidableEq D] in
 
lemma lnk_fReach_symm (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, M.head_α d⟩ ih

 
lemma lnk_head_ne_ω (hF : K.IsLinkage P F) {d : D} (hd : d ∈ F) : M.head d ≠ K.ω :=
  hF.avoid _ (hF.α_mem d hd)

lemma lnk_degIn_ω (hF : K.IsLinkage P F) : M.degIn F K.ω = 0 := by
  unfold CMap.degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  exact hF.avoid d hd h

 
lemma not_sel_ω (hF : K.IsLinkage P F) : ¬ K.Sel F K.ω := by
  rintro (h | ⟨i, hi⟩)
  · exact h (lnk_degIn_ω hF)
  · exact K.lnk_t_ne_ω i hi.symm

lemma linkE_symm (hF : K.IsLinkage P F) {u v : M.Vertex} (h : K.linkE P F u v) :
    K.linkE P F v u := by
  rcases h with ⟨d, hd, rfl, rfl⟩ | ⟨rfl, i, hi, rfl⟩ | ⟨rfl, i, hi, rfl⟩
  · exact Or.inl ⟨M.α d, hF.α_mem d hd, rfl, M.head_α d⟩
  · exact Or.inr (Or.inr ⟨rfl, i, hi, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)

lemma linkE_adj {u v : M.Vertex} (h : K.linkE P F u v) : M.Adj u v := by
  rcases h with ⟨d, -, rfl, rfl⟩ | ⟨rfl, i, -, rfl⟩ | ⟨rfl, i, -, rfl⟩
  · exact ⟨d, rfl, rfl⟩
  · exact K.adj_ω_t i
  · exact CMap.adj_symm (K.adj_ω_t i)

 
lemma lnk_fReach_linkE {v w : M.Vertex} (h : M.FReach F v w) :
    Relation.ReflTransGen (K.linkE P F) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (Or.inl hst)

 

 
lemma lnk_nbr_ω (hF : K.IsLinkage P F) :
    (Finset.univ.filter fun u => K.linkE P F K.ω u) =
      (Finset.univ.filter fun i => P.π i ≠ i).image K.t := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (⟨d, hd, hdv, -⟩ | ⟨-, i, hi, rfl⟩ | ⟨rfl, i, -, h⟩)
    · exact absurd hdv (hF.avoid d hd)
    · exact ⟨i, hi, rfl⟩
    · exact absurd h.symm (K.lnk_t_ne_ω i)
  · rintro ⟨i, hi, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)

lemma lnk_even_ω (hF : K.IsLinkage P F) :
    Even ((Finset.univ.filter fun u => K.linkE P F K.ω u).card) := by
  rw [lnk_nbr_ω hF, Finset.card_image_of_injective _ K.lnk_t_inj]
  have h2 := Equiv.Perm.two_dvd_card_support (σ := Function.Involutive.toPerm P.π P.invol)
    (by
      refine Equiv.Perm.ext fun x => ?_
      rw [sq, Equiv.Perm.mul_apply]
      exact P.invol x)
  have hs : (Finset.univ.filter fun i => P.π i ≠ i) =
      (Function.Involutive.toPerm P.π P.invol).support := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support]
    exact Iff.rfl
  rw [hs]
  exact even_iff_two_dvd.2 h2

 
lemma lnk_card_ne_ω (hF : K.IsLinkage P F) {v : M.Vertex} (hv : v ≠ K.ω) :
    (Finset.univ.filter fun u => K.linkE P F v u).card = 0 ∨
      (Finset.univ.filter fun u => K.linkE P F v u).card = 2 := by
  by_cases ht : ∃ i, v = K.t i
  · obtain ⟨i, rfl⟩ := ht
    have hdeg := hF.deg_t i
    by_cases hπ : P.π i = i
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu
      rcases hu with ⟨d, hd, hdv, -⟩ | ⟨h, -⟩ | ⟨-, j, hj, hji⟩
      · have := lnk_degIn_pos (M := M) hd
        rw [hdv, hdeg] at this
        simp only [hπ, ↓reduceIte] at this
        exact this rfl
      · exact hv h
      · obtain rfl := K.lnk_t_inj hji
        exact hj hπ
    · right
      simp only [hπ, ↓reduceIte] at hdeg
      obtain ⟨d, hd, hdv⟩ :=
        lnk_exists_of_degIn (show M.degIn F (K.t i) ≠ 0 by rw [hdeg]; exact one_ne_zero)
      have huniq : ∀ e ∈ F, M.vert e = K.t i → e = d := fun e he hev =>
        lnk_eq_of_deg_le_one hdeg.le he hev hd hdv
      have hS : (Finset.univ.filter fun u => K.linkE P F (K.t i) u) = {M.head d, K.ω} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (⟨e, he, hev, rfl⟩ | ⟨h, -⟩ | ⟨rfl, -⟩)
          · left; rw [huniq e he hev]
          · exact absurd h (K.lnk_t_ne_ω i)
          · right; rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨d, hd, hdv, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, i, hπ, rfl⟩)
      rw [hS]
      exact Finset.card_pair_eq_two_iff.2 (lnk_head_ne_ω hF hd)
  · simp only [not_exists] at ht
    have hS : (Finset.univ.filter fun u => K.linkE P F v u) =
        (F.filter fun d => M.vert d = v).image M.head := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro (⟨d, hd, hdv, rfl⟩ | ⟨h, -⟩ | ⟨-, i, -, h⟩)
        · exact ⟨d, ⟨hd, hdv⟩, rfl⟩
        · exact absurd h hv
        · exact absurd h (ht i)
      · rintro ⟨d, ⟨hd, hdv⟩, rfl⟩
        exact Or.inl ⟨d, hd, hdv, rfl⟩
    have hc : ((F.filter fun d => M.vert d = v).image M.head).card = M.degIn F v := by
      rw [Finset.card_image_of_injOn]
      · rfl
      · intro d hd e he h
        exact K.noMulti _ _ ((Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2.trans
          (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.symm) h
    rw [hS, hc]
    have h1 := hF.deg_le v
    have h2 := hF.deg_ne_one v ht
    omega

lemma linkE_even (hF : K.IsLinkage P F) (v : M.Vertex) :
    Even ((Finset.univ.filter fun u => K.linkE P F v u).card) := by
  by_cases hv : v = K.ω
  · subst hv
    exact lnk_even_ω hF
  · rcases lnk_card_ne_ω hF hv with h | h
    · rw [h]; exact ⟨0, rfl⟩
    · rw [h]; exact ⟨1, rfl⟩

lemma linkE_sel (hF : K.IsLinkage P F) {u v : M.Vertex} (h : K.linkE P F u v) :
    K.Sel F u ∨ u = K.ω := by
  rcases h with ⟨d, hd, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, i, -, rfl⟩
  · exact Or.inl (Or.inl (lnk_degIn_pos hd))
  · exact Or.inr rfl
  · exact Or.inl (Or.inr ⟨i, rfl⟩)

lemma linkE_deg2 (hF : K.IsLinkage P F) {z : M.Vertex} (hz : z ≠ K.ω)
    (h : ∃ w, K.linkE P F z w) :
    ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, K.linkE P F z w ↔ (w = y1 ∨ w = y2) := by
  obtain ⟨w, hw⟩ := h
  have hne : (Finset.univ.filter fun u => K.linkE P F z u).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
  have h2 : (Finset.univ.filter fun u => K.linkE P F z u).card = 2 := by
    rcases lnk_card_ne_ω hF hz with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨y1, y2, hy, hS⟩ := Finset.card_eq_two.1 h2
  refine ⟨y1, y2, hy, fun x => ?_⟩
  have hm : x ∈ (Finset.univ.filter fun u => K.linkE P F z u) ↔
      x ∈ ({y1, y2} : Finset M.Vertex) := by rw [hS]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] using hm

lemma linkE_reach (hF : K.IsLinkage P F) {x : M.Vertex} (hx : K.Sel F x) :
    Relation.ReflTransGen (K.linkE P F) K.ω x ∨ M.Adj K.ω x := by
  by_cases ht : ∃ i, x = K.t i
  · obtain ⟨i, rfl⟩ := ht
    by_cases hπ : P.π i = i
    · exact Or.inr (K.adj_ω_t i)
    · exact Or.inl (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, i, hπ, rfl⟩)))
  simp only [not_exists] at ht
  have hdeg : M.degIn F x ≠ 0 := by
    rcases hx with h | ⟨i, hi⟩
    · exact h
    · exact absurd hi (ht i)
  obtain ⟨d, hd, rfl⟩ := lnk_exists_of_degIn hdeg
  obtain ⟨i, hi⟩ := hF.noCycle d hd
  rcases Relation.ReflTransGen.cases_tail hi with h | ⟨c, -, e, he, -, hec⟩
  · exact absurd h.symm (ht i)
  · have hdeg' : M.degIn F (K.t i) ≠ 0 := by
      have := lnk_degIn_pos (M := M) (hF.α_mem e he)
      rwa [CMap.vert_α, hec] at this
    have hπ : P.π i ≠ i := by
      intro hπ
      apply hdeg'
      rw [hF.deg_t i]
      simp only [hπ, ↓reduceIte]
    have hstep : K.linkE P F K.ω (K.t i) := Or.inr (Or.inl ⟨rfl, i, hπ, rfl⟩)
    exact Or.inl (Relation.ReflTransGen.head hstep
      (lnk_fReach_linkE (lnk_fReach_symm hF.α_mem hi)))

end Disc

end GNW
end Source_DiscFourLink

section Source_DiscTools
open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

 
lemma subRot_eq_of (P : PGraph V) {K : V → V → Prop} {v u : V} {k : ℕ} (hk0 : 0 < k)
    (hk : K v ((P.rot v)^[k] u)) (hmin : ∀ k', 0 < k' → k' < k → ¬ K v ((P.rot v)^[k'] u)) :
    P.subRot K v u = (P.rot v)^[k] u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨k, hk0, hk⟩
  unfold subRot
  rw [dif_pos hex]
  have : Nat.find hex = k := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hk0, hk⟩
    · rcases Nat.lt_or_ge (Nat.find hex) k with hlt | hge
      · exact absurd (Nat.find_spec hex).2 (hmin _ (Nat.find_spec hex).1 hlt)
      · exact hge
  rw [this]

end PGraph

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n)

private lemma val_finRotate_dt {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

 
def tN (hn : 0 < n) (j : ℕ) : V := D.t ⟨j % n, Nat.mod_lt _ hn⟩

lemma tN_val (hn : 0 < n) (i : Fin n) : D.tN hn i.val = D.t i := by
  unfold tN; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)

lemma tN_of_lt (hn : 0 < n) {j : ℕ} (hj : j < n) : D.tN hn j = D.t ⟨j, hj⟩ := D.tN_val hn ⟨j, hj⟩

lemma tN_eq_of_mod (hn : 0 < n) {i j : ℕ} (h : i % n = j % n) : D.tN hn i = D.tN hn j := by
  unfold tN; congr 1; exact Fin.ext h

lemma rot_tN (hn : 0 < n) (j : ℕ) : D.Γ.rot D.ω (D.tN hn j) = D.tN hn (j + 1) := by
  unfold tN
  rw [D.t_rot]
  congr 1
  apply Fin.ext
  rw [val_finRotate_dt]
  simp [Nat.mod_add_mod]

lemma rot_iterate_tN (hn : 0 < n) (j k : ℕ) :
    (D.Γ.rot D.ω)^[k] (D.tN hn j) = D.tN hn (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rot_tN, Nat.add_assoc]

 
noncomputable def subData (W : Finset V) (hW : W ⊆ D.Γ.verts) : D.Γ.SubData where
  W := W
  K := fun u v => D.Γ.adj u v ∧ u ∈ W ∧ v ∈ W
  K_symm := fun ⟨h, hu, hv⟩ => ⟨D.Γ.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := hW

 
noncomputable def sub (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) : PDisc V m where
  Γ := D.Γ.restrict (D.subData W hW)
  ω := D.ω
  t j := D.t (Fin.castLE hmn j)
  ω_mem := hω
  t_adj j := ⟨D.t_adj _, hω, (ht _).2 j.2⟩
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h.1
    have him : (i : ℕ) < m := (ht i).1 (hi ▸ h.2.2)
    exact ⟨⟨i, him⟩, by rw [← hi]; rfl⟩
  t_inj a b h := by
    have := D.t_inj h
    exact Fin.castLE_injective hmn this
  t_rot := by
    intro j
    have hn : 0 < n := by omega
    show D.Γ.subRot (D.subData W hW).K D.ω (D.t (Fin.castLE hmn j)) =
      D.t (Fin.castLE hmn (finRotate m j))
    rw [← D.tN_val hn (Fin.castLE hmn j), ← D.tN_val hn (Fin.castLE hmn (finRotate m j))]
    simp only [Fin.val_castLE]
    have hK : ∀ i, i < n → ((D.subData W hW).K D.ω (D.tN hn i) ↔ i < m) := by
      intro i hi
      rw [D.tN_of_lt hn hi]
      exact ⟨fun h => (ht _).1 h.2.2, fun h => ⟨D.t_adj _, hω, (ht _).2 h⟩⟩
    rcases Nat.lt_or_ge (j.val + 1) m with h1 | h1
    · have hv : (finRotate m j).val = j.val + 1 := by
        rw [val_finRotate_dt]; exact Nat.mod_eq_of_lt h1
      rw [hv]
      have := PGraph.subRot_eq_of D.Γ (K := (D.subData W hW).K) (v := D.ω) (u := D.tN hn j)
        (k := 1) one_pos (by rw [D.rot_iterate_tN]; exact (hK _ (by omega)).2 h1)
        (fun k' h0 h1 => by omega)
      rw [this, D.rot_iterate_tN]
    · have hjm : j.val + 1 = m := by omega
      have hv : (finRotate m j).val = 0 := by rw [val_finRotate_dt, hjm, Nat.mod_self]
      rw [hv]
      have hlast : D.tN hn (j.val + (n - m + 1)) = D.tN hn 0 :=
        D.tN_eq_of_mod hn (by rw [show j.val + (n - m + 1) = n by omega, Nat.mod_self, Nat.zero_mod])
      have := PGraph.subRot_eq_of D.Γ (K := (D.subData W hW).K) (v := D.ω) (u := D.tN hn j)
        (k := n - m + 1) (by omega)
        (by rw [D.rot_iterate_tN, hlast]; exact (hK 0 hn).2 hm)
        (fun k' h0 h1 => by rw [D.rot_iterate_tN, hK _ (by omega)]; omega)
      rw [this, D.rot_iterate_tN, hlast]

 
lemma sub_reach_of (W : Finset V) (hW : W ⊆ D.Γ.verts) {a b : V}
    (h : D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} a b) :
    (D.Γ.restrict (D.subData W hW)).ReachIn ↑W a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hab, ⟨haW, -⟩, ⟨hbW, -⟩⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨⟨hab, haW, hbW⟩, haW, hbW⟩

 
lemma sub_reach_ω (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) : (D.Γ.restrict (D.subData W hW)).ReachIn ↑W x D.ω := by
  by_cases hxω : x = D.ω
  · subst hxω; exact Relation.ReflTransGen.refl
  obtain ⟨i, him, hr⟩ := hcon x hx hxω
  have hr' := D.sub_reach_of W hW hr
  have hti : D.t i ∈ W := (ht i).2 him
  exact Relation.ReflTransGen.tail (PGraph.reachIn_symm _ hr')
    ⟨⟨D.Γ.adj_symm (D.t_adj i), hti, hω⟩, hti, hω⟩

 
lemma sub_deg (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (hxω : x ≠ D.ω) : ∃ w, (D.subData W hW).K x w := by
  have h := PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx)
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, hc⟩
  · exact absurd h hxω
  · exact ⟨c, (D.subData W hW).K_symm hc.1⟩

 

lemma sub_seg_lt (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (i : Fin n) (hi : (i : ℕ) + 1 < m) (hxi : x ∈ D.seg i) :
    x ∈ (D.sub W hW hω hm hmn ht).seg ⟨i, by omega⟩ := by
  obtain ⟨hxω, hxf⟩ := hxi
  refine ⟨hxω, ?_⟩
  have hti : D.t (Fin.castLE hmn ⟨i, by omega⟩) = D.t i := congrArg D.t (Fin.ext rfl)
  show (D.Γ.restrict (D.subData W hW)).OnFace (D.t (Fin.castLE hmn ⟨i, by omega⟩)) D.ω x
  rw [hti]
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData W hW) h0 hxf
  have hiW : D.t i ∈ W := (ht i).2 (by omega)
  exact D.Γ.merged_onFace (D.subData W hW) h0 ⟨h0, hiW, hω⟩ PGraph.Merged.base hu hx
    (D.sub_deg W hW hω ht hcon hx hxω)
    (Relation.ReflTransGen.trans (D.sub_reach_ω W hW hω ht hcon hiW)
      (PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx)))

 
lemma sub_seg_ge (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (i : Fin n) (hi : m ≤ (i : ℕ) + 1) (hxi : x ∈ D.seg i) :
    x ∈ (D.sub W hW hω hm hmn ht).seg ⟨m - 1, by omega⟩ := by
  have hn : 0 < n := by omega
  obtain ⟨hxω, hxf⟩ := hxi
  refine ⟨hxω, ?_⟩
  show (D.Γ.restrict (D.subData W hW)).OnFace (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) D.ω x
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  have hrot : D.Γ.rot D.ω (D.t i) = D.tN hn (i.val + 1) := by rw [← D.tN_val hn i, D.rot_tN]
  
  have walk : ∀ d, i.val + 1 + d ≤ n →
      D.Γ.Merged (D.subData W hW) (D.t i) D.ω D.ω (D.tN hn (i.val + 1 + d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero, ← hrot]
      exact PGraph.Merged.step PGraph.Merged.base
    | succ d ih =>
      intro hd
      have hm1 := ih (by omega)
      have hnK : ¬ (D.subData W hW).K D.ω (D.tN hn (i.val + 1 + d)) := by
        rintro ⟨-, -, hW'⟩
        rw [D.tN_of_lt hn (by omega)] at hW'
        have := (ht _).1 hW'
        simp at this
        omega
      have := PGraph.Merged.step (PGraph.Merged.cross hm1 hnK)
      rw [D.rot_tN] at this
      exact this
  have hb : D.tN hn (i.val + 1 + (n - i.val - 1)) = D.t (Fin.castLE hmn ⟨0, hm⟩) := by
    rw [← D.tN_val hn]
    apply D.tN_eq_of_mod
    rw [show i.val + 1 + (n - i.val - 1) = n by omega]
    simp
  have h1 := walk (n - i.val - 1) (by omega)
  rw [hb] at h1
  have hbW : D.t (Fin.castLE hmn ⟨0, hm⟩) ∈ W := (ht _).2 (by simpa using hm)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData W hW) h0 hxf
  have hface := D.Γ.merged_onFace (D.subData W hW) h0 ⟨D.t_adj _, hω, hbW⟩ h1 hu hx
    (D.sub_deg W hW hω ht hcon hx hxω)
    (PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx))
  
  have hrotm : (D.Γ.restrict (D.subData W hW)).rot D.ω (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) =
      D.t (Fin.castLE hmn ⟨0, hm⟩) := by
    have h := (D.sub W hW hω hm hmn ht).t_rot ⟨m - 1, by omega⟩
    have hf : finRotate m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
      apply Fin.ext
      rw [val_finRotate_dt]
      show (m - 1 + 1) % m = 0
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hf] at h
    exact h
  obtain ⟨k, hk⟩ := hface
  have hd1 : (D.Γ.restrict (D.subData W hW)).DartOnFace
      (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) D.ω D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) :=
    ⟨1, by rw [← hrotm]; rfl⟩
  have hd2 : (D.Γ.restrict (D.subData W hW)).DartOnFace D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) x
      ((D.Γ.restrict (D.subData W hW)).dartSeq D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) k).2 :=
    ⟨k, Prod.ext hk rfl⟩
  obtain ⟨N, hN⟩ := PGraph.dartOnFace_trans _ hd1 hd2
  exact ⟨N, congrArg Prod.fst hN⟩

 
def rotate (k : Fin n) : PDisc V n where
  Γ := D.Γ
  ω := D.ω
  t i := D.t ((finRotate n ^ (k : ℕ)) i)
  ω_mem := D.ω_mem
  t_adj i := D.t_adj _
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h
    exact ⟨(finRotate n ^ (k : ℕ)).symm i, by simp [hi]⟩
  t_inj a b h := by
    have := D.t_inj h
    exact (finRotate n ^ (k : ℕ)).injective this
  t_rot i := by
    show D.Γ.rot D.ω (D.t ((finRotate n ^ (k : ℕ)) i)) = D.t ((finRotate n ^ (k : ℕ)) (finRotate n i))
    rw [D.t_rot]
    congr 1
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']

lemma rotate_seg (k i : Fin n) : (D.rotate k).seg i = D.seg ((finRotate n ^ (k : ℕ)) i) := rfl

end PDisc

end GNW
end Source_DiscTools

section Source_DiscOuterRot
open Classical

namespace GNW

namespace OuterP

variable {V : Type*}

section arc

variable {G : PGraph V} {v x y : V}

 

private noncomputable def apos (G : PGraph V) (v a z : V) : ℕ :=
  if h : ∃ n, (G.rot v)^[n] a = z then Nat.find h else 0

private noncomputable def aper (G : PGraph V) (v a : V) : ℕ :=
  Function.minimalPeriod (G.rot v) a

private lemma mem_periodicPts_of_adj {a : V} (ha : G.adj v a) :
    a ∈ Function.periodicPts (G.rot v) := by
  obtain ⟨n, hn, h⟩ := G.rot_period ha
  exact Function.mk_mem_periodicPts hn h

private lemma aper_pos {a : V} (ha : G.adj v a) : 0 < aper G v a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_adj ha)

private lemma aper_eq {a b : V} (ha : G.adj v a) (hb : G.adj v b) : aper G v b = aper G v a := by
  obtain ⟨n, hn⟩ := G.rot_orbit ha hb
  unfold aper
  rw [← hn]
  exact Function.minimalPeriod_apply_iterate (mem_periodicPts_of_adj ha) n

private lemma apos_spec {a z : V} (ha : G.adj v a) (hz : G.adj v z) :
    (G.rot v)^[apos G v a z] a = z := by
  have h := G.rot_orbit ha hz
  unfold apos
  rw [dif_pos h]
  exact Nat.find_spec h

private lemma apos_le {a z : V} {n : ℕ} (h : (G.rot v)^[n] a = z) : apos G v a z ≤ n := by
  have h' : ∃ n, (G.rot v)^[n] a = z := ⟨n, h⟩
  unfold apos
  rw [dif_pos h']
  exact Nat.find_min' h' h

private lemma iter_mod_aper {a : V} (n : ℕ) :
    (G.rot v)^[n % aper G v a] a = (G.rot v)^[n] a := by
  unfold aper
  exact Function.iterate_mod_minimalPeriod_eq

private lemma apos_lt {a z : V} (ha : G.adj v a) (hz : G.adj v z) :
    apos G v a z < aper G v a := by
  have h2 : (G.rot v)^[apos G v a z % aper G v a] a = z := by
    rw [iter_mod_aper]; exact apos_spec ha hz
  exact lt_of_le_of_lt (apos_le h2) (Nat.mod_lt _ (aper_pos ha))

private lemma apos_of_iter {a z : V} (ha : G.adj v a) (hz : G.adj v z) {n : ℕ}
    (h : (G.rot v)^[n] a = z) : apos G v a z = n % aper G v a := by
  have h1 := apos_spec ha hz
  have h2 : (G.rot v)^[n % aper G v a] a = z := by rw [iter_mod_aper]; exact h
  exact Function.iterate_injOn_Iio_minimalPeriod (apos_lt ha hz) (Nat.mod_lt _ (aper_pos ha))
    (h1.trans h2.symm)

private lemma apos_self (a : V) : apos G v a a = 0 := by
  have h0 : (G.rot v)^[0] a = a := rfl
  have := apos_le (G := G) (v := v) h0
  omega

private lemma apos_inj {a z w : V} (ha : G.adj v a) (hz : G.adj v z) (hw : G.adj v w)
    (h : apos G v a z = apos G v a w) : z = w := by
  rw [← apos_spec ha hz, ← apos_spec ha hw, h]

private lemma apos_ne_zero {a z : V} (ha : G.adj v a) (hz : G.adj v z) (h : z ≠ a) :
    apos G v a z ≠ 0 := by
  intro e
  apply h
  have := apos_spec ha hz
  rw [e] at this
  exact this.symm

private lemma add_mod_cases {s t p : ℕ} (hs : s < p) (ht : t < p) :
    (t + s) % p = t + s ∨ (t + s) % p + p = t + s := by
  by_cases hlt : t + s < p
  · left; exact Nat.mod_eq_of_lt hlt
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma apos_add {a b z : V} (ha : G.adj v a) (hb : G.adj v b) (hz : G.adj v z) :
    apos G v a z = apos G v a b + apos G v b z ∨
      apos G v a z + aper G v a = apos G v a b + apos G v b z := by
  have h : (G.rot v)^[apos G v b z + apos G v a b] a = z := by
    rw [Function.iterate_add_apply, apos_spec ha hb, apos_spec hb hz]
  have e0 := apos_of_iter ha hz h
  have h1 := apos_lt ha hb
  have h2 := apos_lt hb hz
  rw [aper_eq ha hb] at h2
  rcases add_mod_cases h1 h2 with e | e
  · rw [← e0] at e; left; omega
  · rw [← e0] at e; right; omega

 
private lemma inArc_iff_apos {w : V} (hx : G.adj v x) (hy : G.adj v y) (hw : G.adj v w) :
    G.InArc v x y w ↔ 0 < apos G v x w ∧ apos G v x w < apos G v x y := by
  constructor
  · rintro ⟨j, hj, hjw, hjy⟩
    have hlt : j < apos G v x y := by
      by_contra hle
      exact hjy _ (not_lt.1 hle) (apos_spec hx hy)
    have hper := apos_lt hx hy
    have e := apos_of_iter hx hw hjw
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  · rintro ⟨h0, h1⟩
    refine ⟨apos G v x w, h0, apos_spec hx hw, fun j' hj' e => ?_⟩
    have := apos_le e
    omega

lemma inArc_adj {w : V} (hx : G.adj v x) (h : G.InArc v x y w) : G.adj v w := by
  obtain ⟨j, -, rfl, -⟩ := h
  exact G.rot_iterate_adj hx j

lemma inArc_ne_right {w : V} (h : G.InArc v x y w) : w ≠ y := by
  obtain ⟨j, -, hj, hy⟩ := h
  rw [← hj]
  exact hy j le_rfl

lemma inArc_ne_left {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : w ≠ x := by
  have hw := inArc_adj hx h
  rw [inArc_iff_apos hx hy hw] at h
  rintro rfl
  rw [apos_self] at h
  omega

lemma not_inArc_of_rot_eq {w : V} (hr : G.rot v x = y) : ¬ G.InArc v x y w := by
  rintro ⟨j, hj, -, hy⟩
  exact hy 1 (by omega) hr

 
lemma inArc_dich {w : V} (hx : G.adj v x) (hy : G.adj v y) (hw : G.adj v w) (hxy : x ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) : G.InArc v x y w ∨ G.InArc v y x w := by
  rw [inArc_iff_apos hx hy hw, inArc_iff_apos hy hx hw]
  have a1 := apos_add hx hy hw
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hw
  have l2 := apos_lt hy hx
  rw [aper_eq hx hy] at l1 l2
  have l3 := apos_lt hx hw
  have l4 := apos_lt hx hy
  have n1 := apos_ne_zero hx hw hwx
  have n2 := apos_ne_zero hx hy (Ne.symm hxy)
  have n3 := apos_ne_zero hy hw hwy
  have n4 := apos_ne_zero hy hx hxy
  have n5 : apos G v x w ≠ apos G v x y := fun e => hwy (apos_inj hx hw hy e)
  omega

lemma inArc_asymm {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : ¬ G.InArc v y x w := by
  have hw := inArc_adj hx h
  rw [inArc_iff_apos hx hy hw] at h
  rw [inArc_iff_apos hy hx hw]
  have a1 := apos_add hx hy hw
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hw
  have l2 := apos_lt hy hx
  rw [aper_eq hx hy] at l1 l2
  omega

 
lemma rot_inArc_first (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y) :
    G.rot v x = y ∨ G.InArc v x y (G.rot v x) := by
  have hr := G.rot_adj hx
  have e := apos_of_iter hx hr (n := 1) rfl
  have l := apos_lt hx hy
  have n := apos_ne_zero hx hy (Ne.symm hxy)
  rw [Nat.mod_eq_of_lt (by omega)] at e
  by_cases h1 : apos G v x y = 1
  · left; exact apos_inj hx hr hy (e.trans h1.symm)
  · right; rw [inArc_iff_apos hx hy hr]; omega

 
lemma rot_inArc_succ {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : G.rot v w = y ∨ G.InArc v x y (G.rot v w) := by
  have hw := inArc_adj hx h
  have hr := G.rot_adj hw
  rw [inArc_iff_apos hx hy hw] at h
  have hit : (G.rot v)^[apos G v x w + 1] x = G.rot v w := by
    rw [Function.iterate_succ_apply', apos_spec hx hw]
  have e := apos_of_iter hx hr hit
  have l := apos_lt hx hy
  rw [Nat.mod_eq_of_lt (by omega)] at e
  by_cases h1 : apos G v x w + 1 = apos G v x y
  · left; exact apos_inj hx hr hy (e.trans h1)
  · right; rw [inArc_iff_apos hx hy hr]; omega

 
lemma inArc_sub_left {k w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) (hw : G.InArc v x k w) : G.InArc v x y w := by
  have hka := inArc_adj hx hk
  have hwa := inArc_adj hx hw
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hx hka hwa] at hw
  rw [inArc_iff_apos hx hy hwa]
  omega

 
lemma inArc_sub_right {k w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) (hw : G.InArc v k y w) : G.InArc v x y w := by
  have hka := inArc_adj hx hk
  have hwa := inArc_adj hka hw
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hka hy hwa] at hw
  rw [inArc_iff_apos hx hy hwa]
  have a1 := apos_add hx hka hwa
  have a2 := apos_add hx hka hy
  have l1 := apos_lt hka hwa
  have l2 := apos_lt hka hy
  have l3 := apos_lt hx hy
  rw [aper_eq hx hka] at l1 l2
  omega

 
lemma inArc_rotl {k : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) : G.InArc v y k x := by
  have hka := inArc_adj hx hk
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hy hka hx]
  have a1 := apos_add hx hy hka
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hka
  have l2 := apos_lt hy hx
  have l3 := apos_lt hx hy
  rw [aper_eq hx hy] at l1 l2
  omega

 
lemma inArc_rotr {k : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) : G.InArc v k x y := by
  have hka := inArc_adj hx hk
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hka hx hy]
  have a1 := apos_add hx hka hy
  have a2 := apos_add hx hka hx
  rw [apos_self] at a2
  have l1 := apos_lt hka hy
  have l2 := apos_lt hka hx
  have l3 := apos_lt hx hy
  rw [aper_eq hx hka] at l1 l2
  omega

end arc

section subRot

variable (G : PGraph V)

private lemma subRot_eq_of' {K : V → V → Prop} {v u : V} {k : ℕ} (hk0 : 0 < k)
    (hk : K v ((G.rot v)^[k] u)) (hmin : ∀ k', 0 < k' → k' < k → ¬ K v ((G.rot v)^[k'] u)) :
    G.subRot K v u = (G.rot v)^[k] u := by
  have hex : ∃ k, 0 < k ∧ K v ((G.rot v)^[k] u) := ⟨k, hk0, hk⟩
  unfold PGraph.subRot
  rw [dif_pos hex]
  have : Nat.find hex = k := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hk0, hk⟩
    · rcases Nat.lt_or_ge (Nat.find hex) k with hlt | hge
      · exact absurd (Nat.find_spec hex).2 (hmin _ (Nat.find_spec hex).1 hlt)
      · exact hge
  rw [this]

 
lemma subRot_eq_rot (K : V → V → Prop) {v x : V} (hr : K v (G.rot v x)) :
    G.subRot K v x = G.rot v x :=
  subRot_eq_of' G (k := 1) one_pos hr (fun _ h1 h2 => absurd h2 (by omega))

 
lemma subRot_eq_of_arc (K : V → V → Prop) {v x y : V} (hx : G.adj v x) (hy : G.adj v y)
    (hxy : x ≠ y) (hKy : K v y) (harc : ∀ w, G.InArc v x y w → ¬ K v w) :
    G.subRot K v x = y := by
  have hpos : 0 < apos G v x y := Nat.pos_of_ne_zero (apos_ne_zero hx hy (Ne.symm hxy))
  have hs := apos_spec hx hy
  rw [subRot_eq_of' G hpos (by rw [hs]; exact hKy), hs]
  intro k' h1 h2
  apply harc
  refine ⟨k', h1, rfl, fun j' hj' e => ?_⟩
  have := apos_le e
  omega

end subRot

 
private def ExcInner (S : Set V) (v : V) (d : V × V) : Prop :=
  ((d.1 = v ∨ d.1 ∈ S) ∧ d.2 ∈ S) ∨ (d.1 ∈ S ∧ d.2 = v)

 


theorem excursion (G : PGraph V) {u v p : V} (S : Set V) (huv : G.adj u v) (hu : u ∉ S)
    (hv : v ∉ S) (hS : ∀ y ∈ S, ∀ z, G.adj y z → z ∈ S ∨ z = v)
    (hstep : ∀ x, (x = u ∨ (x ∈ S ∧ G.adj v x)) → G.rot v x ∈ S ∨ G.rot v x = p) :
    G.DartOnFace u v v p := by
  have key : ∀ k, G.DartOnFace u v v p ∨ ExcInner S v (G.dartSeq u v (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rcases hstep u (Or.inl rfl) with h | h
      · right; unfold ExcInner; exact Or.inl ⟨Or.inl rfl, h⟩
      · left; exact ⟨1, congrArg (Prod.mk v) h⟩
    | succ k ih =>
      rcases ih with hf | hI
      · exact Or.inl hf
      · have hadj := G.dartSeq_adj huv (k + 1)
        have hnext : G.dartSeq u v (k + 1 + 1) =
            ((G.dartSeq u v (k + 1)).2,
              G.rot (G.dartSeq u v (k + 1)).2 (G.dartSeq u v (k + 1)).1) := rfl
        rcases hd : G.dartSeq u v (k + 1) with ⟨a, b⟩
        rw [hd] at hI hadj hnext
        unfold ExcInner at hI
        rcases hI with ⟨-, hb⟩ | ⟨ha, hb⟩
        · right
          rw [hnext]
          unfold ExcInner
          have hr : G.adj b (G.rot b a) := G.rot_adj (G.adj_symm hadj)
          rcases hS b hb _ hr with h | h
          · exact Or.inl ⟨Or.inr hb, h⟩
          · exact Or.inr ⟨hb, h⟩
        · have hb' : b = v := hb
          rw [hb'] at hnext hadj
          rcases hstep a (Or.inr ⟨ha, G.adj_symm hadj⟩) with h | h
          · right; rw [hnext]; unfold ExcInner; exact Or.inl ⟨Or.inl rfl, h⟩
          · left; exact ⟨k + 1 + 1, hnext.trans (congrArg (Prod.mk v) h)⟩
  obtain ⟨N, hN, hNe⟩ := G.dartSeq_periodic huv
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rcases key k with h | h
  · exact h
  · rw [hNe] at h
    unfold ExcInner at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h hv
    · exact absurd h hu

end OuterP

end GNW
end Source_DiscOuterRot
