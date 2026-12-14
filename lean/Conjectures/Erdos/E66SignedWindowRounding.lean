import Mathlib

open Finset

set_option maxHeartbeats 2400000 in
theorem Conjectures.Erdos.E66SignedWindowRounding : (by
  classical
  exact ∀ (q m h K : ℕ) (w : ℤ) (η : ℝ) (U : Finset ℤ)
    (L R : Fin (m + 1) → ℤ) (o : Fin h → ℤ) (rows : Fin h → Finset ℤ)
    (g : Fin (m + 1) → ZMod (q + 1) → ℝ),
    0 ≤ w → 0 < η → (∀ i, L i ≤ R i) → (∀ i u, |g i u| ≤ 1) →
    (∀ a : ℤ, (U.filter (fun x => a < x ∧ x ≤ a + w)).card ≤ K) →
    (∀ j, ∀ n ∈ rows j, o j ≤ n ∧ n ≤ o j + w) →
    let Z := fun j => (rows j).image (fun n => (n : ZMod (q + 1)))
    let f := fun i (n : ℤ) (u : ZMod (q + 1)) =>
      ∑ x ∈ U, if L i ≤ n - x ∧ n - x < R i then g i (u - (x : ZMod (q + 1))) else 0
    let v := fun j (s : Bool) i u =>
      ⌊((if s then (1 : ℝ) else -1) * f i (o j) u) / η⌋
    let loss : ℝ := 2 * ((m : ℝ) + 1) * (K : ℝ)
    ∀ t : Fin (m + 1) → ZMod (q + 1),
      let rounded := fun (e : ℤ) =>
        ∀ j (s : Bool), ∀ z ∈ Z j, (∑ i, v j s i (z - t i)) ≤ e
      let physical := fun (B : ℝ) =>
        ∀ j, ∀ n ∈ rows j,
          |∑ i, f i n ((n : ZMod (q + 1)) - t i)| ≤ B
      (∀ e : ℤ, rounded e → physical (η * ((e : ℝ) + (m : ℝ) + 1) + loss)) ∧
      (∀ B : ℝ, physical B → rounded ⌊(B + loss) / η⌋)) := by
  classical
  intro q m h K w η U L R o rows g hw hη hl hg hu hr Z f v loss t rounded physical
  have dist (j : Fin h) (n : ℤ) (hn : n ∈ rows j) (i : Fin (m+1)) (u : ZMod (q+1)) :
      |f i n u - f i (o j) u| ≤ 2 * (K : ℝ) := by
    obtain ⟨h₁,h₂⟩ := hr j n hn
    let T := fun a : ℤ => U.filter (fun x => o j - a < x ∧ x ≤ o j - a + w)
    let S := T (L i) ∪ T (R i)
    have hS : S.card ≤ K + K := (card_union_le _ _).trans (Nat.add_le_add (hu _) (hu _))
    have hs : S ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
    unfold f
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans (b := ∑ x ∈ U, if x ∈ S then (1 : ℝ) else 0) (sum_le_sum ?_) ?_
    · intro x hx
      have hm : x ∈ S ↔ (o j - L i < x ∧ x ≤ o j - L i + w) ∨
          (o j - R i < x ∧ x ≤ o j - R i + w) := by simp [S,T,hx]
      have hgi := hg i (u - (x : ZMod (q+1)))
      split_ifs <;> simp only [sub_zero, zero_sub, abs_neg, sub_self, abs_zero] <;>
        first | exact hgi | (exfalso; apply ‹x ∉ S›; rw [hm]; omega) | norm_num
    · rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, nsmul_eq_mul, mul_one]
      rw [two_mul]
      exact_mod_cast hS
  have cmp (j : Fin h) (n : ℤ) (hn : n ∈ rows j) (s : Bool) :
      let σ : ℝ := if s then 1 else -1
      let y := σ * ∑ i, f i n ((n : ZMod (q+1)) - t i)
      let e := ∑ i, v j s i ((n : ZMod (q+1)) - t i)
      η * e - loss ≤ y ∧ y ≤ η * ((e : ℝ) + m + 1) + loss := by
    intro σ y e
    let z := fun i => (n : ZMod (q+1)) - t i
    have aux (i : Fin (m+1)) :
        η * v j s i (z i) - 2 * K ≤ σ * f i n (z i) ∧
        σ * f i n (z i) ≤ η * ((v j s i (z i) : ℝ) + 1) + 2 * K := by
      have ha : (v j s i (z i) : ℝ) * η ≤ σ * f i (o j) (z i) :=
        (le_div_iff₀ hη).mp (Int.floor_le _)
      have hb : σ * f i (o j) (z i) < ((v j s i (z i) : ℝ) + 1) * η :=
        (div_lt_iff₀ hη).mp (Int.lt_floor_add_one _)
      obtain ⟨hl',hr'⟩ := abs_le.mp (dist j n hn i (z i))
      cases s <;> simp only [σ, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at ha hb ⊢ <;>
        constructor <;> linarith
    have low := sum_le_sum (s := univ) (fun i _ => (aux i).1)
    have high := sum_le_sum (s := univ) (fun i _ => (aux i).2)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one] at low high
    dsimp only [y,e,loss]
    push_cast
    unfold z at low high
    constructor <;> linarith
  constructor
  · intro e he j n hn
    have aux (s : Bool) := he j s n (by simp [Z]; exact ⟨n,hn,rfl⟩)
    have hh (s : Bool) := mul_le_mul_of_nonneg_left
      (Int.cast_le (R := ℝ) |>.mpr (aux s)) hη.le
    have hp := (cmp j n hn true).2
    have hm := (cmp j n hn false).2
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hp hm
    apply abs_le.mpr
    constructor <;> linarith [hh true, hh false]
  · intro B hB j s z hz
    simp [Z] at hz
    obtain ⟨n,hn,rfl⟩ := hz
    apply Int.le_floor.mpr
    apply (le_div_iff₀ hη).mpr
    have hlow := (cmp j n hn s).1
    obtain ⟨hp,hm⟩ := abs_le.mp (hB j n hn)
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hlow ⊢ <;> linarith
