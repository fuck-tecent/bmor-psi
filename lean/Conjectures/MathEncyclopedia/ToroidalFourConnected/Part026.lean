import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part003
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part008
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part018
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusHomologyTree
open Equiv Function


namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

namespace TorusCoords

variable {M} (τ : M.TorusCoords)

 
def WalkSurj : Prop :=
  ∀ t : ℤ × ℤ, t ≠ 0 → ∃ (n : ℕ) (S : M.VFCurve n), ∀ m : D → ℤ,
    S.crossingN (M.flowN m) = t.1 * (τ.pairN m).1 + t.2 * (τ.pairN m).2

 
def ZeroClassBd : Prop :=
  ∀ n : D → ℤ, M.BalancedN n → τ.pairN n = 0 →
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d))

end TorusCoords

 

structure TreeCotree where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
  x : D
  y : D
  x_T : ¬ T.IsTreeDart x
  x_T' : ¬ T'.IsTreeDart x
  y_T : ¬ T.IsTreeDart y
  y_T' : ¬ T'.IsTreeDart y
  edge_ne : M.edge x ≠ M.edge y
  cover : ∀ d, T.IsTreeDart d ∨ T'.IsTreeDart d ∨ d = x ∨ d = M.α x ∨ d = y ∨ d = M.α y

 
theorem exists_treeCotree (h : M.IsTorus) [Nonempty D] : Nonempty M.TreeCotree := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  
  have hreach : ∀ v, Relation.ReflTransGen (M.AStep fun _ => True) (M.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := M.vert_surjective v
    induction h.1 d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [M.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := M.exists_bfsTree (fun _ => True) (M.vert d0) hreach
  
  have hreach' : ∀ v, Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (M.homDual.vert d0) v := by
    let R : M.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) v
    let b : M.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : M.BalancedN (fun d => b (M.face d)) := M.balancedN_face b
    have hsupp : ∀ d, M.flowN (fun d => b (M.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (M.face d) → R (M.face (M.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (M.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (M.face (M.α d)) → R (M.face d) := fun hR =>
        hR.tail ⟨M.α d, hT', rfl, by show M.face (M.α (M.α d)) = M.face d; rw [M.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (M.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (M.flowN_α _) hbal hsupp
    have hc : ∀ d, b (M.face (M.α d)) = b (M.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (M.face e) = b (M.face d0) := by
      intro e
      induction h.1 d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← M.face_α_eq_face_σ, hc]; exact ih
        · rw [hc]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := M.homDual.vert_surjective v
    have h0 : b (M.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := M.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) hreach'
  
  have hdual : ∀ d, T'.IsTreeDart d → ¬ T.IsTreeDart d := by
    rintro d ⟨u, hu, rfl | rfl⟩
    · exact T'.par_A u hu
    · exact fun h' => T'.par_A u hu ((T.isTreeDart_α).1 h')
  have hV : Fintype.card M.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.vert d0⟩
  have hF : Fintype.card M.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.homDual.vert d0⟩
  have heu : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge +
      Fintype.card M.homDual.Vertex = 0 := by
    have := h.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card M.Face = Fintype.card M.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset M.Edge := T.edges
  let E2 : Finset M.Edge := T'.edges
  have hmem1 : ∀ d, M.edge d ∈ E1 ↔ T.IsTreeDart d := T.mem_edges_edge
  have hmem2 : ∀ d, M.edge d ∈ E2 ↔ T'.IsTreeDart d := T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact hdual d ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card M.Vertex - 1 := T.card_edges
  have hc2 : E2.card = Fintype.card M.homDual.Vertex - 1 := T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 2 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  obtain ⟨e1, e2, hne, hLeq⟩ := Finset.card_eq_two.1 hL
  obtain ⟨x, rfl⟩ := M.edge_surjective e1
  obtain ⟨y, rfl⟩ := M.edge_surjective e2
  have hx : M.edge x ∈ (E1 ∪ E2)ᶜ := by rw [hLeq]; simp
  have hy : M.edge y ∈ (E1 ∪ E2)ᶜ := by rw [hLeq]; simp
  simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx hy
  refine ⟨⟨M.vert d0, T, M.homDual.vert d0, T', x, y, fun h' => hx.1 ((hmem1 x).2 h'),
    fun h' => hx.2 ((hmem2 x).2 h'), fun h' => hy.1 ((hmem1 y).2 h'),
    fun h' => hy.2 ((hmem2 y).2 h'), hne, fun d => ?_⟩⟩
  by_cases h1 : T.IsTreeDart d
  · exact Or.inl h1
  by_cases h2 : T'.IsTreeDart d
  · exact Or.inr (Or.inl h2)
  have hd : M.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd
  · rcases (M.edge_eq_edge_iff_or x d).1 hd with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases (M.edge_eq_edge_iff_or y d).1 hd with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))

namespace TreeCotree

variable {M} (K : M.TreeCotree)

lemma dual_not_tree {d : D} (h : K.T'.IsTreeDart d) : ¬ K.T.IsTreeDart d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  · exact K.T'.par_A u hu
  · exact fun h' => K.T'.par_A u hu ((K.T.isTreeDart_α).1 h')

lemma not_tree_α {d : D} (h : ¬ K.T.IsTreeDart d) : ¬ K.T.IsTreeDart (M.α d) :=
  fun h' => h ((K.T.isTreeDart_α).1 h')

lemma not_dual_α {d : D} (h : ¬ K.T'.IsTreeDart d) : ¬ K.T'.IsTreeDart (M.α d) :=
  fun h' => h ((K.T'.isTreeDart_α).1 h')

 

 
noncomputable def ωz (z : D) (d : D) : ℤ := M.flowN (K.T'.loop z) d

lemma ωz_α (z d : D) : K.ωz z (M.α d) = -K.ωz z d := M.flowN_α _ d

lemma ωz_face (z : D) (F : M.Face) :
    ∑ d ∈ Finset.univ.filter (fun d => M.face d = F), K.ωz z d = 0 :=
  K.T'.loop_balanced z F

lemma ωz_tree (z : D) {d : D} (hd : K.T.IsTreeDart d) (hz : ¬ K.T.IsTreeDart z) :
    K.ωz z d = 0 := by
  have h1 : K.T'.loop z d = 0 :=
    K.T'.loop_eq_zero z (fun h => K.dual_not_tree h hd) (fun h => hz (h ▸ hd))
  have hd' : K.T.IsTreeDart (M.α d) := (K.T.isTreeDart_α).2 hd
  have h2 : K.T'.loop z (M.α d) = 0 :=
    K.T'.loop_eq_zero z (fun h => K.dual_not_tree h hd') (fun h => hz (h ▸ hd'))
  show K.T'.loop z d - K.T'.loop z (M.α d) = 0
  rw [h1, h2, sub_zero]

lemma ωz_self {z : D} (hz : ¬ K.T'.IsTreeDart z) : K.ωz z z = 1 := by
  have h2 : K.T'.loop z (M.α z) = 0 := K.T'.loop_eq_zero z (K.not_dual_α hz) (M.α_ne z)
  show K.T'.loop z z - K.T'.loop z (M.α z) = 1
  rw [K.T'.loop_self z hz, h2, sub_zero]

lemma ωz_other {z w : D} (hw : ¬ K.T'.IsTreeDart w) (hne : M.edge w ≠ M.edge z) :
    K.ωz z w = 0 := by
  have h1 : K.T'.loop z w = 0 := K.T'.loop_eq_zero z hw (fun h => hne (by rw [h]))
  have h2 : K.T'.loop z (M.α w) = 0 :=
    K.T'.loop_eq_zero z (K.not_dual_α hw) (fun h => hne (by rw [← h, M.edge_α]))
  show K.T'.loop z w - K.T'.loop z (M.α w) = 0
  rw [h1, h2, sub_zero]

 
noncomputable def coords : M.TorusCoords where
  ω d := (K.ωz K.x d, K.ωz K.y d)
  ω_α d := by
    rw [K.ωz_α, K.ωz_α]
    rfl
  ω_face F := by
    ext
    · rw [Prod.fst_sum]; exact K.ωz_face K.x F
    · rw [Prod.snd_sum]; exact K.ωz_face K.y F

@[simp] lemma coords_ω (d : D) : K.coords.ω d = (K.ωz K.x d, K.ωz K.y d) := rfl

lemma coords_ω_tree {d : D} (hd : K.T.IsTreeDart d) : K.coords.ω d = 0 := by
  rw [coords_ω, K.ωz_tree K.x hd K.x_T, K.ωz_tree K.y hd K.y_T]
  rfl

lemma coords_ω_x : K.coords.ω K.x = (1, 0) := by
  rw [coords_ω, K.ωz_self K.x_T', K.ωz_other K.x_T' K.edge_ne]

lemma coords_ω_y : K.coords.ω K.y = (0, 1) := by
  rw [coords_ω, K.ωz_self K.y_T', K.ωz_other K.y_T' (Ne.symm K.edge_ne)]

lemma pairN_loop {z : D} (hz : ¬ K.T.IsTreeDart z) :
    K.coords.pairN (K.T.loop z) = K.coords.ω z := by
  unfold TorusCoords.pairN
  rw [Finset.sum_eq_single z]
  · rw [K.T.loop_self z hz, one_smul]
  · intro d _ hdz
    by_cases h0 : K.T.loop z d = 0
    · rw [h0, zero_smul]
    · rcases K.T.loop_supp z h0 with h | h
      · exact absurd h hdz
      · rw [K.coords_ω_tree h, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h

 

lemma sum_loop_mul {η : D → ℤ} (hηα : ∀ d, η (M.α d) = -η d) {z : D}
    (hz : ¬ K.T.IsTreeDart z) :
    ∑ e, K.T.loop z e * η e =
      η z - (K.T.pot η (M.head z) - K.T.pot η (M.vert z)) := by
  set a := K.T.pot η
  have h1 : ∑ e, K.T.loop z e * η e =
      ∑ e, K.T.loop z e * (η e - (a (M.head e) - a (M.vert e))) +
        ∑ e, K.T.loop z e * (a (M.head e) - a (M.vert e)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h1, M.sum_mul_coboundary (K.T.loop_balanced z) a, add_zero, Finset.sum_eq_single z]
  · rw [K.T.loop_self z hz, one_mul]
  · intro e _ hez
    by_cases h0 : K.T.loop z e = 0
    · rw [h0, zero_mul]
    · rcases K.T.loop_supp z h0 with h | h
      · exact absurd h hez
      · rw [K.T.eq_coboundary_of_isTreeDart η hηα h, sub_self, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h

 
noncomputable def basis : K.coords.Basis where
  nx := K.T.loop K.x
  ny := K.T.loop K.y
  nx_bal := K.T.loop_balanced K.x
  ny_bal := K.T.loop_balanced K.y
  pair_x := by rw [K.pairN_loop K.x_T, K.coords_ω_x]
  pair_y := by rw [K.pairN_loop K.y_T, K.coords_ω_y]
  decomp η hη := by
    obtain ⟨hηα, hηF⟩ := hη
    set a := K.T.pot η with ha
    rw [K.sum_loop_mul hηα K.x_T, K.sum_loop_mul hηα K.y_T, ← ha]
    refine ⟨a, fun d => ?_⟩
    set c1 := η K.x - (a (M.head K.x) - a (M.vert K.x))
    set c2 := η K.y - (a (M.head K.y) - a (M.vert K.y))
    
    let ζ : D → ℤ := fun d =>
      η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d - c2 * K.ωz K.y d
    have hζα : ∀ d, ζ (M.homDual.α d) = -ζ d := by
      intro d
      show η (M.α d) - (a (M.head (M.α d)) - a (M.vert (M.α d))) - c1 * K.ωz K.x (M.α d) -
        c2 * K.ωz K.y (M.α d) = -(η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d -
          c2 * K.ωz K.y d)
      have hh : M.head (M.α d) = M.vert d := by simp [head]
      rw [hηα, hh, K.ωz_α, K.ωz_α]
      show -η d - (a (M.vert d) - a (M.head d)) - c1 * -K.ωz K.x d - c2 * -K.ωz K.y d = _
      ring
    have hζsum : ∀ v : M.homDual.Vertex,
        ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), ζ d = 0 := by
      intro v
      have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), η d = 0 := hηF v
      have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v),
          (a (M.head d) - a (M.vert d)) = 0 := M.sum_face_coboundary a v
      have e3 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), K.ωz K.x d = 0 :=
        K.ωz_face K.x v
      have e4 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), K.ωz K.y d = 0 :=
        K.ωz_face K.y v
      simp only [ζ]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2,
        ← Finset.mul_sum, ← Finset.mul_sum, e3, e4]
      ring
    have hζx : ζ K.x = 0 := by
      show η K.x - (a (M.head K.x) - a (M.vert K.x)) - c1 * K.ωz K.x K.x - c2 * K.ωz K.y K.x = 0
      rw [K.ωz_self K.x_T', K.ωz_other K.x_T' K.edge_ne]
      ring
    have hζy : ζ K.y = 0 := by
      show η K.y - (a (M.head K.y) - a (M.vert K.y)) - c1 * K.ωz K.x K.y - c2 * K.ωz K.y K.y = 0
      rw [K.ωz_self K.y_T', K.ωz_other K.y_T' (Ne.symm K.edge_ne)]
      ring
    have hζsupp : ∀ d, ζ d ≠ 0 → K.T'.IsTreeDart d := by
      intro d hd
      rcases K.cover d with h | h | rfl | rfl | rfl | rfl
      · exfalso
        apply hd
        show η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d - c2 * K.ωz K.y d = 0
        rw [K.T.eq_coboundary_of_isTreeDart η hηα h, K.ωz_tree K.x h K.x_T,
          K.ωz_tree K.y h K.y_T]
        ring
      · exact h
      · exact absurd hζx hd
      · exact absurd ((hζα K.x).trans (by rw [hζx, neg_zero])) hd
      · exact absurd hζy hd
      · exact absurd ((hζα K.y).trans (by rw [hζy, neg_zero])) hd
    have hζ := K.T'.eq_zero_of_balanced ζ hζα hζsum hζsupp
    have := congrFun hζ d
    simp only [ζ, Pi.zero_apply] at this
    simp only [coords_ω]
    linarith

 

lemma mem_loopList_not_tree {z d : D} (hz : ¬ K.T.IsTreeDart z) (h : d ∈ K.T'.loopList z) :
    ¬ K.T.IsTreeDart d := by
  rcases K.T'.mem_loopList h with rfl | h'
  · exact hz
  · exact K.dual_not_tree h'

 
lemma sum_loopList_flowN (z : D) (m : D → ℤ) :
    ((K.T'.loopList z).map (M.flowN m)).sum = ∑ d, m d * K.ωz z d := by
  rw [K.T'.sum_loopList z (M.flowN m) (fun d => M.flowN_α m d)]
  exact M.sum_mul_flowN_comm _ _

theorem walkSurj : K.coords.WalkSurj := by
  intro t ht
  let L := M.homDual.powList (K.T'.loopList K.x) t.1 ++ M.homDual.powList (K.T'.loopList K.y) t.2
  have hw : M.homDual.IsVWalk K.r' L K.r' :=
    ((K.T'.isVWalk_loopList K.x).powList t.1).append ((K.T'.isVWalk_loopList K.y).powList t.2)
  have hL : L ≠ [] := by
    by_cases h1 : t.1 = 0
    · have h2 : t.2 ≠ 0 := fun h2 => ht (Prod.ext h1 h2)
      simp only [L, ne_eq, List.append_eq_nil_iff, not_and_or]
      exact Or.inr (M.homDual.powList_ne_nil (K.T'.loopList_ne_nil _) h2)
    · simp only [L, ne_eq, List.append_eq_nil_iff, not_and_or]
      exact Or.inl (M.homDual.powList_ne_nil (K.T'.loopList_ne_nil _) h1)
  have hσ : ∀ d ∈ L, M.σ d ≠ d := by
    intro d hd
    apply K.T.sigma_ne_of_not_isTreeDart
    simp only [L, List.mem_append] at hd
    rcases hd with hd | hd
    · rcases M.homDual.mem_powList hd with h | ⟨e, he, rfl⟩
      · exact K.mem_loopList_not_tree K.x_T h
      · exact K.not_tree_α (K.mem_loopList_not_tree K.x_T he)
    · rcases M.homDual.mem_powList hd with h | ⟨e, he, rfl⟩
      · exact K.mem_loopList_not_tree K.y_T h
      · exact K.not_tree_α (K.mem_loopList_not_tree K.y_T he)
  obtain ⟨n, S, hS⟩ := M.exists_curve_of_dualWalk hL hw hσ
  refine ⟨n, S, fun m => ?_⟩
  rw [hS, List.map_append, List.sum_append,
    M.homDual.sum_powList _ _ (fun d => M.flowN_α m d),
    M.homDual.sum_powList _ _ (fun d => M.flowN_α m d),
    K.sum_loopList_flowN, K.sum_loopList_flowN, TorusCoords.pairN_fst, TorusCoords.pairN_snd]
  rfl

 

theorem zeroClassBd : K.coords.ZeroClassBd := by
  intro n hn h0
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := K.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d =>
    M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, K.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [K.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  
  have hgz : ∀ z, ¬ K.T'.IsTreeDart z → ∑ d, n d * K.ωz z d = g z := by
    intro z hz
    show ∑ d, n d * M.flowN (K.T'.loop z) d = g z
    rw [← M.sum_mul_flowN_comm]
    have h1 : ∑ d, K.T'.loop z d * M.flowN n d = ∑ d, K.T'.loop z d * g d +
        ∑ d, K.T'.loop z d * (p (M.homDual.head d) - p (M.homDual.vert d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [h1, M.homDual.sum_mul_coboundary (K.T'.loop_balanced z) p, add_zero,
      Finset.sum_eq_single z]
    · rw [K.T'.loop_self z hz, one_mul]
    · intro e _ hez
      by_cases h0 : K.T'.loop z e = 0
      · rw [h0, zero_mul]
      · rcases K.T'.loop_supp z h0 with h | h
        · exact absurd h hez
        · rw [hg_dual e h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ z) h
  have hx0 : ∑ d, n d * K.ωz K.x d = 0 := by
    have := congrArg Prod.fst h0
    rw [TorusCoords.pairN_fst] at this
    simpa using this
  have hy0 : ∑ d, n d * K.ωz K.y d = 0 := by
    have := congrArg Prod.snd h0
    rw [TorusCoords.pairN_snd] at this
    simpa using this
  have hgx : g K.x = 0 := by rw [← hgz K.x K.x_T', hx0]
  have hgy : g K.y = 0 := by rw [← hgz K.y K.y_T', hy0]
  have hgsupp : ∀ d, g d ≠ 0 → K.T.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h | rfl | rfl | rfl | rfl
    · exact h
    · exact absurd (hg_dual d h) hd
    · exact absurd hgx hd
    · exact absurd (by rw [hgα, hgx, neg_zero]) hd
    · exact absurd hgy hd
    · exact absurd (by rw [hgα, hgy, neg_zero]) hd
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hg := K.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨fun F => -p F, fun d => ?_⟩
  have := congrFun hg d
  simp only [g, Pi.zero_apply] at this
  show M.flowN n d = -p (M.homDual.vert d) - -p (M.homDual.head d)
  linarith

end TreeCotree

 

theorem exists_torusCoords_basis (h : M.IsTorus) [Nonempty D] :
    ∃ τ : M.TorusCoords, Nonempty τ.Basis ∧ τ.WalkSurj ∧ τ.ZeroClassBd := by
  obtain ⟨K⟩ := M.exists_treeCotree h
  exact ⟨K.coords, ⟨K.basis⟩, K.walkSurj, K.zeroClassBd⟩

end CMap

end GNW
end Source_TorusHomologyTree

section Source_SphereHomology
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {N : CMap D}

 

structure SphTreeCotree (M : CMap D) where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
  cover : ∀ d, T.IsTreeDart d ∨ T'.IsTreeDart d

 
theorem IsSphere.exists_sphTreeCotree (h : N.IsSphere) [Nonempty D] :
    Nonempty N.SphTreeCotree := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  
  have hreach : ∀ v, Relation.ReflTransGen (N.AStep fun _ => True) (N.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := N.vert_surjective v
    induction h.1 d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [N.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := N.exists_bfsTree (fun _ => True) (N.vert d0) hreach
  
  have hreach' : ∀ v, Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (N.homDual.vert d0) v := by
    let R : N.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) v
    let b : N.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : N.BalancedN (fun d => b (N.face d)) := N.balancedN_face b
    have hsupp : ∀ d, N.flowN (fun d => b (N.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (N.face d) → R (N.face (N.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (N.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (N.face (N.α d)) → R (N.face d) := fun hR =>
        hR.tail ⟨N.α d, hT', rfl, by show N.face (N.α (N.α d)) = N.face d; rw [N.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (N.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (N.flowN_α _) hbal hsupp
    have hc : ∀ d, b (N.face (N.α d)) = b (N.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (N.face e) = b (N.face d0) := by
      intro e
      induction h.1 d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← N.face_α_eq_face_σ, hc]; exact ih
        · rw [hc]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := N.homDual.vert_surjective v
    have h0 : b (N.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := N.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) hreach'
  
  have hdual : ∀ d, T'.IsTreeDart d → ¬ T.IsTreeDart d := by
    rintro d ⟨u, hu, rfl | rfl⟩
    · exact T'.par_A u hu
    · exact fun h' => T'.par_A u hu ((T.isTreeDart_α).1 h')
  have hV : Fintype.card N.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.vert d0⟩
  have hF : Fintype.card N.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.homDual.vert d0⟩
  have heu : (Fintype.card N.Vertex : ℤ) - Fintype.card N.Edge +
      Fintype.card N.homDual.Vertex = 2 := by
    have := h.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card N.Face = Fintype.card N.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset N.Edge := T.edges
  let E2 : Finset N.Edge := T'.edges
  have hmem1 : ∀ d, N.edge d ∈ E1 ↔ T.IsTreeDart d := T.mem_edges_edge
  have hmem2 : ∀ d, N.edge d ∈ E2 ↔ T'.IsTreeDart d := T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := N.edge_surjective e
    exact hdual d ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card N.Vertex - 1 := T.card_edges
  have hc2 : E2.card = Fintype.card N.homDual.Vertex - 1 := T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hL' : (E1 ∪ E2)ᶜ = ∅ := Finset.card_eq_zero.1 hL
  refine ⟨⟨N.vert d0, T, N.homDual.vert d0, T', fun d => ?_⟩⟩
  by_cases h1 : T.IsTreeDart d
  · exact Or.inl h1
  by_cases h2 : T'.IsTreeDart d
  · exact Or.inr h2
  exfalso
  have hd : N.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [hL'] at hd
  simp at hd

namespace SphTreeCotree

variable {M : CMap D}

 
theorem exists_vertexPotential (K : M.SphTreeCotree) (η : D → ℤ) (hη : M.IsCocycle η) :
    ∃ P : M.Vertex → ℤ, ∀ d, η d = P (M.head d) - P (M.vert d) := by
  obtain ⟨hηα, hηF⟩ := hη
  set a := K.T.pot η with ha
  refine ⟨a, fun d => ?_⟩
  
  let ζ : D → ℤ := fun d => η d - (a (M.head d) - a (M.vert d))
  have hζα : ∀ d, ζ (M.homDual.α d) = -ζ d := by
    intro d
    show η (M.α d) - (a (M.head (M.α d)) - a (M.vert (M.α d))) =
      -(η d - (a (M.head d) - a (M.vert d)))
    have hh : M.head (M.α d) = M.vert d := by simp [head]
    have hv : M.vert (M.α d) = M.head d := rfl
    rw [hηα, hh, hv]
    ring
  have hζsum : ∀ v : M.homDual.Vertex,
      ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), ζ d = 0 := by
    intro v
    have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), η d = 0 := hηF v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v),
        (a (M.head d) - a (M.vert d)) = 0 := M.sum_face_coboundary a v
    simp only [ζ]
    rw [Finset.sum_sub_distrib, e1, e2, sub_zero]
  have hζsupp : ∀ d, ζ d ≠ 0 → K.T'.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exfalso
      apply hd
      show η d - (a (M.head d) - a (M.vert d)) = 0
      rw [K.T.eq_coboundary_of_isTreeDart η hηα h]
      ring
    · exact h
  have hζ := K.T'.eq_zero_of_balanced ζ hζα hζsum hζsupp
  have := congrFun hζ d
  simp only [ζ, Pi.zero_apply] at this
  linarith

 
theorem exists_facePotential (K : M.SphTreeCotree) (n : D → ℤ) (hn : M.BalancedN n) :
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d)) := by
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := K.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d =>
    M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, K.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [K.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  have hgsupp : ∀ d, g d ≠ 0 → K.T.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exact h
    · exact absurd (hg_dual d h) hd
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hg := K.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨fun F => -p F, fun d => ?_⟩
  have := congrFun hg d
  simp only [g, Pi.zero_apply] at this
  show M.flowN n d = -p (M.homDual.vert d) - -p (M.homDual.head d)
  linarith

end SphTreeCotree

 
theorem IsSphere.exists_vertexPotential (hs : N.IsSphere) (η : D → ℤ) (hη : N.IsCocycle η) :
    ∃ P : N.Vertex → ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_vertexPotential η hη

 
theorem IsSphere.exists_vertexPotential₂ (hs : N.IsSphere) (η : D → ℤ × ℤ)
    (hα : ∀ d, η (N.α d) = -η d)
    (hF : ∀ F : N.Face, ∑ d ∈ Finset.univ.filter (fun d => N.face d = F), η d = 0) :
    ∃ P : N.Vertex → ℤ × ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  have h1 : N.IsCocycle (fun d => (η d).1) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).1 = -(η d).1
      rw [hα]; rfl
    · rw [← Prod.fst_sum, hF F]; rfl
  have h2 : N.IsCocycle (fun d => (η d).2) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).2 = -(η d).2
      rw [hα]; rfl
    · rw [← Prod.snd_sum, hF F]; rfl
  obtain ⟨P1, hP1⟩ := hs.exists_vertexPotential _ h1
  obtain ⟨P2, hP2⟩ := hs.exists_vertexPotential _ h2
  refine ⟨fun v => (P1 v, P2 v), fun d => ?_⟩
  ext
  · exact hP1 d
  · exact hP2 d

 
theorem IsSphere.exists_facePotential (hs : N.IsSphere) (m : D → ℤ) (hm : N.BalancedN m) :
    ∃ b : N.Face → ℤ, ∀ d, N.flowN m d = b (N.face d) - b (N.face (N.α d)) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_facePotential m hm

end GNW.CMap
end Source_SphereHomology

section Source_TorusSphere
open Equiv Function


namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

 

variable {M} in
 
lemma facePot_iff (hf : M.Face → ℤ) (f : D → ℤ) :
    (∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + f (M.σ d)) ↔
      ∀ e, hf (M.face (M.α e)) = hf (M.face e) + f e := by
  constructor
  · intro H e
    have := H (M.σ.symm e)
    rw [Equiv.apply_symm_apply, M.cornerFace_eq e] at this
    have h2 : M.cornerFace (M.σ.symm e) = M.face e := by
      unfold cornerFace; rw [Equiv.apply_symm_apply]
    rwa [h2] at this
  · intro H d
    rw [M.cornerFace_eq (M.σ d), H (M.σ d)]
    rfl

 
theorem facePot_unique (hc : M.Connected) {f : D → ℤ} {h₁ h₂ : M.Face → ℤ}
    (H₁ : ∀ d, h₁ (M.cornerFace (M.σ d)) = h₁ (M.cornerFace d) + f (M.σ d))
    (H₂ : ∀ d, h₂ (M.cornerFace (M.σ d)) = h₂ (M.cornerFace d) + f (M.σ d)) :
    ∃ c : ℤ, ∀ F, h₁ F = h₂ F + c := by
  rw [facePot_iff] at H₁ H₂
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    refine ⟨h₁ (M.face d0) - h₂ (M.face d0), fun F => ?_⟩
    obtain ⟨e, rfl⟩ := M.face_surjective F
    have key : ∀ x, h₁ (M.face (M.α x)) - h₂ (M.face (M.α x)) = h₁ (M.face x) - h₂ (M.face x) :=
      fun x => by rw [H₁, H₂]; ring
    have key2 : ∀ x, h₁ (M.face (M.σ x)) - h₂ (M.face (M.σ x)) =
        h₁ (M.face x) - h₂ (M.face x) := fun x => by
      rw [← M.face_α_eq_face_σ, key]
    have : h₁ (M.face e) - h₂ (M.face e) = h₁ (M.face d0) - h₂ (M.face d0) := by
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [key2]; exact ih
        · rw [key]; exact ih
    linarith
  · refine ⟨0, fun F => ?_⟩
    obtain ⟨e, -⟩ := M.face_surjective F
    exact absurd ⟨e⟩ hD

 

lemma chainBd_smul (k : ℤ) (m : D → ℤ) (v : M.Vertex) :
    M.chainBd (k • m) v = k * M.chainBd m v := by
  simp only [chainBd, flowN, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]

lemma chainBd_sum_smul_single {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → D)
    (v : M.Vertex) :
    M.chainBd (∑ i ∈ s, c i • Pi.single (e i) 1) v =
      ∑ i ∈ s, c i * ((if M.vert (e i) = v then 1 else 0) - (if M.head (e i) = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, M.chainBd_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, M.chainBd_add, M.chainBd_smul,
      M.chainBd_single, ih]

 
lemma chainBd_ind (F : Finset D) (v : M.Vertex) :
    M.chainBd (ind F) v =
      ((F.filter fun d => M.vert d = v).card : ℤ) - (F.filter fun d => M.head d = v).card := by
  have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F d =
      ((F.filter fun d => M.vert d = v).card : ℤ) := by
    rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
  have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F (M.α d) =
      ((F.filter fun d => M.head d = v).card : ℤ) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp M.α]
    simp only [M.α_α']
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.head d = v
      · have : M.vert (M.α d) = v := h
        simp [this, h, hd, ind]
      · have : M.vert (M.α d) ≠ v := h
        simp [this, h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert (M.α d) = v <;> simp [h, hd, ind]
  simp only [chainBd, flowN, Finset.sum_sub_distrib, e1, e2]

 

 
structure TreePair where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'

 
theorem exists_treePair (hc : M.Connected) [Nonempty D] : Nonempty M.TreePair := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hreach : ∀ v, Relation.ReflTransGen (M.AStep fun _ => True) (M.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := M.vert_surjective v
    induction hc d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [M.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := M.exists_bfsTree (fun _ => True) (M.vert d0) hreach
  have hreach' : ∀ v, Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (M.homDual.vert d0) v := by
    let R : M.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) v
    let b : M.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : M.BalancedN (fun d => b (M.face d)) := M.balancedN_face b
    have hsupp : ∀ d, M.flowN (fun d => b (M.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (M.face d) → R (M.face (M.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (M.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (M.face (M.α d)) → R (M.face d) := fun hR =>
        hR.tail ⟨M.α d, hT', rfl, by show M.face (M.α (M.α d)) = M.face d; rw [M.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (M.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (M.flowN_α _) hbal hsupp
    have hcb : ∀ d, b (M.face (M.α d)) = b (M.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (M.face e) = b (M.face d0) := by
      intro e
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← M.face_α_eq_face_σ, hcb]; exact ih
        · rw [hcb]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := M.homDual.vert_surjective v
    have h0 : b (M.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := M.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) hreach'
  exact ⟨⟨_, T, _, T'⟩⟩

 
lemma nonempty_of_isSphere (hs : M.IsSphere) : Nonempty D := by
  by_contra hD
  rw [not_nonempty_iff] at hD
  have hV : IsEmpty M.Vertex :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.vert_surjective v; exact hD.false d⟩
  have hE : IsEmpty M.Edge :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.edge_surjective v; exact hD.false d⟩
  have hF : IsEmpty M.Face :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.face_surjective v; exact hD.false d⟩
  have := hs.2
  simp [euler, numV, numE, numF, Nat.card_of_isEmpty] at this

namespace TreePair

variable {M} (P : M.TreePair)

lemma dual_not_tree {d : D} (h : P.T'.IsTreeDart d) : ¬ P.T.IsTreeDart d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  · exact P.T'.par_A u hu
  · exact fun h' => P.T'.par_A u hu ((P.T.isTreeDart_α).1 h')

 
theorem cover_of_sphere (hs : M.IsSphere) (d : D) : P.T.IsTreeDart d ∨ P.T'.IsTreeDart d := by
  classical
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hV : Fintype.card M.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.vert d⟩
  have hF : Fintype.card M.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.homDual.vert d⟩
  have heu : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge +
      Fintype.card M.homDual.Vertex = 2 := by
    have := hs.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card M.Face = Fintype.card M.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset M.Edge := P.T.edges
  let E2 : Finset M.Edge := P.T'.edges
  have hmem1 : ∀ d, M.edge d ∈ E1 ↔ P.T.IsTreeDart d := P.T.mem_edges_edge
  have hmem2 : ∀ d, M.edge d ∈ E2 ↔ P.T'.IsTreeDart d := P.T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact P.dual_not_tree ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card M.Vertex - 1 := P.T.card_edges
  have hc2 : E2.card = Fintype.card M.homDual.Vertex - 1 := P.T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hd : M.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [Finset.card_eq_zero] at hL
  rw [hL] at hd
  simp at hd

end TreePair

 

 

theorem exists_facePot_of_sphere (hs : M.IsSphere) {n : D → ℤ} (hn : M.BalancedN n) :
    ∃ hf : M.Face → ℤ, ∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + M.flowN n (M.σ d) := by
  classical
  haveI := M.nonempty_of_isSphere hs
  obtain ⟨P⟩ := M.exists_treePair hs.1
  have hcov := P.cover_of_sphere hs
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := P.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d => M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, P.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [P.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hgsupp : ∀ d, g d ≠ 0 → P.T.IsTreeDart d := fun d hd =>
    (hcov d).resolve_right (fun h => hd (hg_dual d h))
  have hg := P.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨p, (facePot_iff p _).2 fun e => ?_⟩
  have := congrFun hg e
  simp only [g, Pi.zero_apply] at this
  show p (M.homDual.head e) = p (M.homDual.vert e) + M.flowN n e
  linarith

end CMap

 

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

private lemma vert_σpow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d :=
  (M.vert_eq_iff _ _).2 (Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩)

private lemma vert_tDart' (i : Fin K.n) : M.vert (K.tDart i) = K.ω := vert_σpow _ _

private lemma t_ne_ω' (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (vert_tDart' K i)

private lemma tDart_inj' {i j : Fin K.n} (h : K.tDart i = K.tDart j) : i = j :=
  K.term_inj i j (congrArg M.head h)

private lemma σpow_n : (M.σ ^ K.n) K.x0 = K.x0 := by
  classical
  set S := Finset.univ.filter (fun d => M.vert d = M.vert K.x0) with hSdef
  have hS : S.card = K.n := K.deg_ω
  have himg : Finset.univ.image K.tDart = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd
      obtain ⟨i, rfl⟩ := hd
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact vert_tDart' K i
    · rw [hS, Finset.card_image_of_injective _ (fun i j h => tDart_inj' K h), Finset.card_univ,
        Fintype.card_fin]
  have hmem : (M.σ ^ K.n) K.x0 ∈ S := by
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact vert_σpow _ _
  rw [← himg] at hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  have hlt := i.isLt
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by
      show (M.σ ^ (i : ℕ)) K.x0 = K.x0
      rw [h0, pow_zero, Perm.one_apply]
    rw [← hi, this]
  · exfalso
    have key : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
      apply (M.σ ^ (i : ℕ)).injective
      rw [← Perm.mul_apply, ← pow_add, show (i : ℕ) + (K.n - i) = K.n by omega]
      exact hi.symm
    have := tDart_inj' K (i := ⟨K.n - i, by omega⟩) (j := ⟨0, by omega⟩) (by
      show (M.σ ^ (K.n - i)) K.x0 = (M.σ ^ 0) K.x0
      rw [key, pow_zero, Perm.one_apply])
    have := congrArg Fin.val this
    simp only at this
    omega

private lemma σpow_mod (a : ℕ) : (M.σ ^ a) K.x0 = (M.σ ^ (a % K.n)) K.x0 := by
  have hq : ∀ q : ℕ, (M.σ ^ (K.n * q)) K.x0 = K.x0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, σpow_n K, ih]
  conv_lhs => rw [← Nat.mod_add_div a K.n]
  rw [pow_add, Perm.mul_apply, hq]

 
def closeChain (n : D → ℤ) (c : Fin K.n → ℤ) : D → ℤ :=
  n + ∑ i, c i • Pi.single (K.tDart i) 1

lemma closeChain_apply (n : D → ℤ) (c : Fin K.n → ℤ) (d : D) :
    K.closeChain n c d = n d + ∑ i, c i * (if d = K.tDart i then 1 else 0) := by
  simp only [closeChain, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]

private lemma corr_tDart (c : Fin K.n → ℤ) (j : Fin K.n) :
    ∑ i, c i * (if K.tDart j = K.tDart i then (1 : ℤ) else 0) = c j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg (fun h => hij (tDart_inj' K h).symm), mul_zero]
  · simp

private lemma corr_off (c : Fin K.n → ℤ) {d : D} (hd : M.vert d ≠ K.ω) :
    ∑ i, c i * (if d = K.tDart i then (1 : ℤ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (fun h => hd (by rw [h]; exact vert_tDart' K i)), mul_zero]

lemma chainBd_closeChain (n : D → ℤ) (c : Fin K.n → ℤ) (v : M.Vertex) :
    M.chainBd (K.closeChain n c) v =
      M.chainBd n v + ∑ i, c i * ((if K.ω = v then 1 else 0) - (if K.t i = v then 1 else 0)) := by
  unfold closeChain
  rw [M.chainBd_add, M.chainBd_sum_smul_single]
  simp only [vert_tDart' K]
  rfl

 
theorem balancedN_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) : M.BalancedN (K.closeChain n c) := by
  intro v
  show M.chainBd (K.closeChain n c) v = 0
  rw [K.chainBd_closeChain]
  by_cases hvω : v = K.ω
  · subst hvω
    rw [hω, zero_add]
    have : ∀ i, c i * ((if K.ω = K.ω then (1 : ℤ) else 0) - (if K.t i = K.ω then 1 else 0)) =
        c i := fun i => by rw [if_pos rfl, if_neg (t_ne_ω' K i)]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), hsum]
  · by_cases hvt : ∃ j, v = K.t j
    · obtain ⟨j, rfl⟩ := hvt
      rw [hterm, Finset.sum_eq_single j]
      · rw [if_neg (fun h => hvω h.symm), if_pos rfl]
        ring
      · intro i _ hij
        rw [if_neg (fun h => hvω h.symm),
          if_neg (show ¬ K.t i = K.t j from fun h => hij (K.term_inj i j h))]
        ring
      · simp
    · have hvt' : ∀ i, v ≠ K.t i := fun i h => hvt ⟨i, h⟩
      rw [hbal v hvω hvt', zero_add]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h => hvω h.symm), if_neg (fun h => hvt' i h.symm)]
      ring

 
abbrev prevIdx (i : Fin K.n) : Fin K.n :=
  ⟨((i : ℕ) + K.n - 1) % K.n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private lemma σ_tDart_prevIdx (i : Fin K.n) : M.σ (K.tDart (K.prevIdx i)) = K.tDart i := by
  have hlt := i.isLt
  show M.σ ((M.σ ^ (((i : ℕ) + K.n - 1) % K.n)) K.x0) = (M.σ ^ (i : ℕ)) K.x0
  rw [← Perm.mul_apply, ← pow_succ', σpow_mod K (((i : ℕ) + K.n - 1) % K.n + 1), Nat.mod_add_mod,
    show (i : ℕ) + K.n - 1 + 1 = i + K.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

 



theorem exists_facePot_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN (K.closeChain n c) (M.σ d)) ∧
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i + M.flowN n (K.tDart i)) := by
  obtain ⟨h, hh⟩ := M.exists_facePot_of_sphere K.sphere
    (K.balancedN_closeChain n c hbal hterm hω hsum)
  refine ⟨h, hh, fun d hd hd' => ?_, fun i => ?_⟩
  · rw [hh d]
    congr 1
    have hv : M.vert (M.σ d) ≠ K.ω := by rw [M.vert_σ]; exact hd
    have hv' : M.vert (M.α (M.σ d)) ≠ K.ω := hd'
    simp only [CMap.flowN, K.closeChain_apply, corr_off K c hv, corr_off K c hv']
    ring
  · have := hh (K.tDart (K.prevIdx i))
    rw [σ_tDart_prevIdx K i] at this
    rw [this]
    have hv' : M.vert (M.α (K.tDart i)) ≠ K.ω := t_ne_ω' K i
    simp only [CMap.flowN, K.closeChain_apply, corr_tDart K c i, corr_off K c hv']
    ring

 
theorem exists_facePot_disc (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i)
    (havoid : ∀ d, M.vert d = K.ω → M.flowN n d = 0) (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i) := by
  have hω : M.chainBd n K.ω = 0 :=
    Finset.sum_eq_zero fun d hd => havoid d (Finset.mem_filter.1 hd).2
  obtain ⟨h, -, h2, h3⟩ := K.exists_facePot_closeChain n c hbal hterm hω hsum
  refine ⟨h, h2, fun i => ?_⟩
  rw [h3 i, havoid _ (vert_tDart' K i), add_zero]

end Disc

end GNW
end Source_TorusSphere
