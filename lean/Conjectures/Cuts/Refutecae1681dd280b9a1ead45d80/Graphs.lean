import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
Turn compatible families into maximal cliques and transfer the estimates to finite ordinals.
-/

section

namespace E611

namespace BoardExamples

variable {H K : ℕ} {V U : Type}

abbrev Vertex (H : ℕ) (V U : Type) := Row H ⊕ V ⊕ U

def compatible (b : Board H V U) : Vertex H V U → Vertex H V U → Prop
  | .inl _, .inl _ => True
  | .inl r, .inr (.inl x) => r ∉ b.host x
  | .inl _, .inr (.inr _) => True
  | .inr (.inl x), .inl r => r ∉ b.host x
  | .inr (.inl x), .inr (.inl y) => b.ok x y
  | .inr (.inl x), .inr (.inr k) => ∃ r, b.lit k x r
  | .inr (.inr _), .inl _ => True
  | .inr (.inr k), .inr (.inl x) => ∃ r, b.lit k x r
  | .inr (.inr k), .inr (.inr l) => k = l

theorem refl {b : Board H V U} (hb : b.Usable K) : ∀ x, compatible b x x := by
  rintro (r | (x | k))
  · trivial
  · exact hb.1 x
  · rfl

theorem symm {b : Board H V U} (hb : b.Usable K) :
    ∀ x y, compatible b x y → compatible b y x := by
  rintro (r | (x | k)) (s | (y | l)) h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact hb.2.1 x y h
  · exact h
  · exact h
  · exact h
  · exact Eq.symm h

theorem count_rows (H : ℕ) : Fintype.card (Row H) = 32 * 2^H := by
  simp only [Row, Sheet, Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]

theorem many {b : Board H V U} (hb : b.Usable K) (S : Finset (Vertex H V U))
    (hf : Friendly (compatible b) S) (hc : ClosedFamily (compatible b) S) :
    2^H ≤ S.card := by
  let X := S.toRight.toLeft
  have hX : Friendly b.ok X := by
    intro x hx y hy
    exact hf _ (Finset.mem_toRight.mp (Finset.mem_toLeft.mp hx))
      _ (Finset.mem_toRight.mp (Finset.mem_toLeft.mp hy))
  have hsmall := hb.2.2.2.1 X hX
  have hsub : (X.biUnion b.host)ᶜ ⊆ S.toLeft := by
    intro r hr
    apply Finset.mem_toLeft.mpr
    apply hc
    rintro (s | (x | k)) hy
    · trivial
    · intro h
      exact Finset.mem_compl.mp hr (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_toLeft.mpr (Finset.mem_toRight.mpr hy), h⟩)
    · trivial
  have hsize := (Finset.card_le_card hsub).trans Finset.card_toLeft_le
  rw [Finset.card_compl, count_rows] at hsize
  omega

theorem avoid {b : Board H V U} (hb : b.Usable K) (T : Finset (Vertex H V U))
    (hT : K * T.card ≤ 2^H) :
    ∃ A : Finset (Vertex H V U), Friendly (compatible b) A ∧
      ∀ x ∈ T, ∃ y ∈ A, ¬ compatible b x y := by
  classical
  let X := T.toRight.toLeft
  let Y := T.toRight.toRight
  have hX : X.card ≤ T.card := Finset.card_toLeft_le.trans Finset.card_toRight_le
  have hY : Y.card ≤ T.card := Finset.card_toRight_le.trans Finset.card_toRight_le
  obtain ⟨k, hk, hw⟩ := hb.2.2.2.2 T.card hT X hX Y hY
  let L := X.filter fun x => ∃ r, b.lit k x r
  let pick : V → Row H := fun x => Classical.epsilon (b.lit k x)
  let W := T.toLeft ∪ L.image pick
  have hW : W.card ≤ 2 * T.card := by
    have hL : L.card ≤ X.card := Finset.card_filter_le _ _
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_toLeft_le (Finset.card_image_le.trans (hL.trans hX)))
  obtain ⟨S, hS, hd, hlit, hcover, hforce⟩ := hw W hW
  let label : V → Vertex H V U := fun x => .inr (.inl x)
  let ctrl : Vertex H V U := .inr (.inr k)
  let A := insert ctrl (S.image label)
  have hctrl : ctrl ∈ A := Finset.mem_insert_self _ _
  have hlabel : ∀ x ∈ S, label x ∈ A := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem label hx)
  refine ⟨A, ?_, ?_⟩
  · intro a ha c hc
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · rfl
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      exact hlit y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hlit x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact hS x hx y hy
  · intro a ha
    by_contra! hall
    rcases a with r | (x | l)
    · have hr : r ∈ W := Finset.mem_union_left _ (Finset.mem_toLeft.mpr ha)
      obtain ⟨y, hy, hry⟩ := Finset.mem_biUnion.mp (hcover hr)
      exact hall _ (hlabel y hy) hry
    · have hx : x ∈ X := Finset.mem_toLeft.mpr (Finset.mem_toRight.mpr ha)
      have he : ∃ r, b.lit k x r := hall _ hctrl
      have hL : x ∈ L := Finset.mem_filter.mpr ⟨hx, he⟩
      have hp : pick x ∈ W := Finset.mem_union_right _ (Finset.mem_image_of_mem pick hL)
      have hxS : x ∈ S := hforce _ hp x (Classical.epsilon_spec he)
        (fun y hy => hall _ (hlabel y hy))
      exact Finset.disjoint_left.mp hd hxS hx
    · have hl : l ∈ Y := Finset.mem_toRight.mpr (Finset.mem_toRight.mpr ha)
      have he : l = k := hall _ hctrl
      exact hk (he ▸ hl)

end BoardExamples

open BoardExamples in
theorem board_examples : HasBoards → HasExamples := by
  rintro ⟨B, K, hB, hK, h⟩
  refine ⟨B + 32, K, by omega, hK, ?_⟩
  intro M
  obtain ⟨H, hH, V, U, hV, hU, b, hsize, hb⟩ := h M
  refine ⟨2^H, hH, Vertex H V U, inferInstance, compatible b, ?_, ?_,
    refl hb, symm hb, many hb, avoid hb⟩
  · rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Row H), count_rows]
    omega
  · rw [Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card (α := Row H), count_rows,
      Nat.add_mul]
    omega

end E611

end

section

namespace E611

namespace Terminal

variable {V W : Type} {R : V → V → Prop}

def graph (e : W ≃ V) (hs : ∀ x y, R x y → R y x) : SimpleGraph W where
  Adj x y := x ≠ y ∧ R (e x) (e y)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, hs _ _ h.2⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

theorem friendly (e : W ≃ V) (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    {S : Finset W} (hS : (graph e hs).IsClique (S : Set W)) :
    Friendly R (S.map e.toEmbedding) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  by_cases hab : a = b
  · subst b
    exact hr _
  exact (hS ha hb hab).2

theorem closed (e : W ≃ V) (hs : ∀ x y, R x y → R y x)
    {S : Finset W} (hS : Maximal (fun U : Finset W => (graph e hs).IsClique (U : Set W)) S) :
    ClosedFamily R (S.map e.toEmbedding) := by
  classical
  intro x hx
  have h : ∀ a ∈ S, R (e (e.symm x)) (e a) := by
    intro a ha
    rw [e.apply_symm_apply]
    exact hx _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  have hi : (graph e hs).IsClique (↑(insert (e.symm x) S : Finset W) : Set W) := by
    intro a ha b hb hab
    refine ⟨hab, ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      exact h _ hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hs _ _ (h _ ha)
    exact (hS.1 ha hb hab).2
  exact Finset.mem_map_equiv.mpr
    (hS.le_of_ge hi (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))

def sizes (G : SimpleGraph W) : Set ℕ :=
  {k | ∃ T : Finset W, T.card = k ∧
    ∀ S : Finset W, 2 ≤ S.card → Maximal (fun U : Finset W => G.IsClique (U : Set W)) S →
      ∃ v ∈ S, v ∈ T}

theorem attainable [Fintype W] (G : SimpleGraph W) : sInf (sizes G) ∈ sizes G := by
  apply Nat.sInf_mem
  refine ⟨_, Finset.univ, rfl, ?_⟩
  intro S hS _
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨v, hv, Finset.mem_univ _⟩

theorem miss [Finite W] (e : W ≃ V) (hs : ∀ x y, R x y → R y x)
    {T : Finset W} {S : Finset V} (hS : Friendly R S)
    (havoid : ∀ x ∈ T.map e.toEmbedding, ∃ y ∈ S, ¬ R x y) :
    ∃ U : Finset W, Maximal (fun U : Finset W => (graph e hs).IsClique (U : Set W)) U ∧
      ∀ v ∈ U, v ∉ T := by
  classical
  have hcl : (graph e hs).IsClique (↑(S.map e.symm.toEmbedding) : Set W) := by
    intro a ha b hb hab
    exact ⟨hab, hS _ (Finset.mem_map_equiv.mp ha) _ (Finset.mem_map_equiv.mp hb)⟩
  obtain ⟨U, hsub, hU⟩ := Finite.exists_le_maximal
    (p := fun U : Finset W => (graph e hs).IsClique (U : Set W)) hcl
  refine ⟨U, hU, ?_⟩
  intro v hv hT
  obtain ⟨y, hy, hn⟩ := havoid (e v) (Finset.mem_map.mpr ⟨v, hT, rfl⟩)
  have hyU : e.symm y ∈ U := hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
  refine hn ?_
  have hne : v ≠ e.symm y := by
    intro he
    apply hn
    rw [he, e.apply_symm_apply]
    exact hS _ hy _ hy
  have h : R (e v) (e (e.symm y)) := (hU.1 hv hyU hne).2
  rwa [e.apply_symm_apply] at h

end Terminal

open Terminal in
theorem refutation : HasExamples → ¬ ((
letI := Classical.propDecidable;
let tau {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, T.card = k ∧
    ∀ S : Finset V, 2 ≤ S.card → Maximal (fun U : Finset V => G.IsClique (U : Set V)) S →
      ∃ v ∈ S, v ∈ T};
∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
  (∀ S : Finset (Fin n), Maximal (fun U : Finset (Fin n) => G.IsClique (U : Set (Fin n))) S →
    c * (n : ℝ) ≤ (S.card : ℝ)) →
  (tau G : ℝ) ≤ ε * (n : ℝ)
)) := by
  intro hex
  dsimp only
  intro hpos
  obtain ⟨B, K, hB, hK, hlarge⟩ := hex
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hpos (1 / B) (by positivity) (1 / ((B : ℝ) * K)) (by positivity))
  obtain ⟨N, hN, V, hV, R, hlow, hupp, hr, hs, hbig, havoid⟩ := hlarge (max M 2)
  let e := (Finite.equivFin V).symm
  let G := graph e hs
  have hsize : ∀ S : Finset (Fin (Nat.card V)),
      Maximal (fun U : Finset (Fin (Nat.card V)) => G.IsClique (U : Set (Fin (Nat.card V)))) S →
      N ≤ S.card := by
    intro S hS
    have h := hbig _ (friendly e hr hs hS.1) (closed e hs hS)
    rwa [Finset.card_map] at h
  have hsmall : ((sInf (sizes G) : ℕ) : ℝ) ≤ 1 / ((B : ℝ) * K) * Nat.card V := by
    apply hM _ (by omega) G
    intro S hS
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hBr, mul_comm]
    exact_mod_cast hupp.trans (Nat.mul_le_mul_left B (hsize S hS))
  obtain ⟨T, hT, hhit⟩ := attainable G
  have hbudget : K * (T.map e.toEmbedding).card ≤ N := by
    rw [Finset.card_map, hT]
    apply Nat.le_of_mul_le_mul_left _ hB
    refine le_trans ?_ hupp
    rw [← mul_assoc, mul_comm]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos hBr hKr)] at hsmall
    exact_mod_cast hsmall
  obtain ⟨S, hS, hfree⟩ := havoid _ hbudget
  obtain ⟨U, hU, hmiss⟩ := miss e hs hS hfree
  have hcard := hsize U hU
  obtain ⟨v, hv, hvT⟩ := hhit U (by omega) hU
  exact hmiss v hv hvT

end E611

end
