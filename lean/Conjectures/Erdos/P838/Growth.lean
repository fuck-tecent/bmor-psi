import Conjectures.Erdos.P838.Basic

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

variable {S T : Finset Pt} {cap : Bool}

lemma Regular.mono (h : Regular T) (hs : S ⊆ T) : Regular S where
  inj _ ha _ hb eq := h.inj (hs ha) (hs hb) eq
  neq a ha b hb c hc := h.neq a (hs ha) b (hs hb) c (hs hc)

lemma Chain.mono (h : Chain cap T) (hs : S ⊆ T) : Chain cap S := by
  intro a ha b hb c hc
  exact h a (hs ha) b (hs hb) c (hs hc)

lemma chains_mono (cap : Bool) (hs : S ⊆ T) : chains cap S ⊆ chains cap T := by
  intro A hA
  obtain ⟨ha,hne,hc⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ha).trans hs),hne,hc⟩

lemma prodCount_mono (hs : S ⊆ T) : prodCount S ≤ prodCount T :=
  Nat.mul_le_mul (card_le_card (chains_mono true hs)) (card_le_card (chains_mono false hs))

lemma chain_singleton (cap : Bool) (a : Pt) : Chain cap {a} := by
  intro x hx y hy z hz hxy
  obtain rfl := mem_singleton.mp hx
  obtain rfl := mem_singleton.mp hy
  exact (lt_irrefl _ hxy).elim

lemma chains_pos (cap : Bool) (h : S.Nonempty) : 0 < (chains cap S).card := by
  obtain ⟨a,ha⟩ := h
  exact card_pos.mpr ⟨{a}, mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), singleton_nonempty a,
     chain_singleton cap a⟩⟩

lemma prodCount_pos (h : S.Nonempty) : 0 < prodCount S :=
  Nat.mul_pos (chains_pos true h) (chains_pos false h)

lemma numConvex_mono (hs : S ⊆ T) : numConvex S ≤ numConvex T := by
  apply card_le_card
  intro A hA
  obtain ⟨ha,hc⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ha).trans hs),hc⟩

lemma numConvex_pos (S : Finset Pt) : 0 < numConvex S :=
  card_pos.mpr ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), fun _ h => (notMem_empty _ h).elim⟩⟩

lemma NonTrilinear.mono (h : NonTrilinear T) (hs : S ⊆ T) : NonTrilinear S :=
  fun A ha => h A (ha.trans hs)

lemma f_le {n : ℕ} (hc : S.card = n) (hg : NonTrilinear S) : f n ≤ numConvex S :=
  Nat.sInf_le (s := {m : ℕ | ∃ P : Finset Pt, P.card = n ∧ NonTrilinear P ∧ numConvex P = m})
    ⟨S,hc,hg,rfl⟩

lemma g_le {n : ℕ} (hc : S.card = n) (hg : Regular S) : g n ≤ prodCount S :=
  Nat.sInf_le (s := {m : ℕ | ∃ P : Finset Pt, P.card = n ∧ Regular P ∧ prodCount P = m})
    ⟨S,hc,hg,rfl⟩

lemma g_le_of_le {n : ℕ} (hc : n ≤ S.card) (hg : Regular S) : g n ≤ prodCount S := by
  obtain ⟨T,hT,he⟩ := exists_subset_card_eq hc
  exact (g_le he (hg.mono hT)).trans (prodCount_mono hT)

lemma f_le_of_le {n : ℕ} (hc : n ≤ S.card) (hg : NonTrilinear S) : f n ≤ numConvex S := by
  obtain ⟨T,hT,he⟩ := exists_subset_card_eq hc
  exact (f_le he (hg.mono hT)).trans (numConvex_mono hT)

def parab (i : ℕ) : Pt := !₂[(i : ℝ), (i : ℝ) ^ 2]

@[simp] lemma x_parab (i : ℕ) : x (parab i) = i := rfl
@[simp] lemma y_parab (i : ℕ) : y (parab i) = (i : ℝ) ^ 2 := rfl

lemma parab_slope {i j : ℕ} (h : (i : ℝ) < j) :
    slope (parab i) (parab j) = (i : ℝ) + j := by
  rw [slope, x_parab, x_parab, y_parab, y_parab, div_eq_iff (sub_pos.mpr h).ne']
  ring

lemma regular_parab (n : ℕ) : Regular ((range n).image parab) := by
  constructor
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact congrArg parab (Nat.cast_injective (R := ℝ) hab)
  · intro a ha b hb c hc hab hbc
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    obtain ⟨k, _, rfl⟩ := mem_image.mp hc
    simp only [x_parab] at hab hbc
    rw [parab_slope hab, parab_slope hbc]
    linarith

lemma regular_exists (n : ℕ) : ∃ S : Finset Pt, S.card = n ∧ Regular S :=
  ⟨(range n).image parab,
    (card_image_of_injective _ (show Function.Injective parab by
      intro i j he
      exact Nat.cast_injective (R := ℝ) (congrArg x he))).trans (card_range n),
    regular_parab n⟩

lemma g_witness (n : ℕ) : ∃ S : Finset Pt, S.card = n ∧ Regular S ∧ prodCount S = g n := by
  obtain ⟨S,hc,hR⟩ := regular_exists n
  exact Nat.sInf_mem (s := {m : ℕ | ∃ P : Finset Pt, P.card = n ∧ Regular P ∧ prodCount P = m})
    ⟨_,S,hc,hR,rfl⟩

lemma g_pos {n : ℕ} (hn : 0 < n) : 0 < g n := by
  obtain ⟨S,hc,_,he⟩ := g_witness n
  rw [← he]
  exact prodCount_pos (card_pos.mp (by omega))

lemma g_mono : Monotone g := by
  intro a b h
  obtain ⟨S,hc,hR,he⟩ := g_witness b
  exact (g_le_of_le (h.trans hc.ge) hR).trans_eq he

end Erdos838
