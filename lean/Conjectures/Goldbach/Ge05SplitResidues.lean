import Mathlib

open Finset

private theorem graphCount {A B : Type} [DecidableEq B] (s : Finset A) (t : Finset B)
    (f : A → B) :
    (↑((s ×ˢ t).filter fun u => u.2 ≠ f u.1).card : ℤ) =
      (s.card : ℤ) * t.card - (s.filter fun a => f a ∈ t).card := by
  have h : ((s ×ˢ t).filter fun u => ¬u.2 ≠ f u.1).card =
      (s.filter fun a => f a ∈ t).card := by
    refine card_bij' (fun u _ => u.1) (fun a _ => (a, f a)) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hb
      simp at hb ⊢
      exact ⟨hb.1.1, hb.2 ▸ hb.1.2⟩
    · simp
    · rintro ⟨a,b⟩ hb
      simp at hb ⊢
      exact hb.2.symm
    · simp
  have e := card_filter_add_card_filter_not (s := s ×ˢ t) (fun u => u.2 ≠ f u.1)
  rw [h, card_product] at e
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, e, Nat.cast_mul]

private theorem tripleCount {p : ℕ} [NeZero p] :
    let s := (univ : Finset (ZMod p)).erase 0
    let t := ((s ×ˢ s) ×ˢ s).filter fun u => u.2 ≠ u.1.1 + u.1.2
    (t.card : ℤ) = (p-1 : ℤ)*(p^2-3*p+3 : ℤ) := by
  intro s t
  have hs : (s.card : ℤ) = (p : ℤ)-1 := by
    simp [s, card_erase_of_mem, ZMod.card, Nat.cast_sub (NeZero.one_le : 1 ≤ p)]
  have he : ((s ×ˢ s).filter fun a => a.1 + a.2 ∈ s) =
      ((s ×ˢ s).filter fun u => u.2 ≠ -u.1) := by
    ext u
    simp [s, add_eq_zero_iff_neg_eq, ne_comm]
  have hn : (s.filter fun a => -a ∈ s) = s := by
    ext a
    simp [s]
  unfold t
  rw [graphCount (s ×ˢ s) s (fun a => a.1 + a.2), he, graphCount s s Neg.neg, hn,
    card_product, Nat.cast_mul, hs]
  ring


set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Ge05SplitResidues : (by
  classical
  exact
    let good := fun (p : ℕ) (x : Fin 6 → ZMod p) =>
      let nz := fun a b : ZMod p => a^2 + b^2 ≠ 0
      nz (x 0) (x 1) ∧ nz (x 2) (x 3) ∧ nz (x 4) (x 5) ∧
      nz (x 0+x 2-x 4) (x 1+x 3-x 5)
    ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ [NeZero p],
      let q : ℤ := p
      (((Finset.univ : Finset (Fin 6 → ZMod p)).filter (good p)).card : ℤ)
        = ((q-1)*(q^2-3*q+3))^2 ∧
      (((Finset.univ : Finset (Fin 2 → ZMod p)).filter
        (fun x => x 0 ^ 2 + x 1 ^ 2 ≠ 0)).card : ℤ) = (q-1)^2) := by
  dsimp only
  intro p hp hm inst
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := ZMod p)).mpr
    (by rw [ZMod.card, hm]; decide)
  have hi2 : i^2 = -1 := by rw [sq, ← hi]
  have hn : i ≠ 0 := by
    intro h
    simp [h] at hi2
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := hp.two_le
    have he : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp he
  have inj (a b c d : ZMod p) (u : a+i*b=c+i*d) (v : a-i*b=c-i*d) :
      a = c ∧ b = d := by
    constructor
    · apply mul_left_cancel₀ h2
      linear_combination u + v
    · apply mul_left_cancel₀ (mul_ne_zero h2 hn)
      linear_combination u - v
  have nz (a b : ZMod p) : a^2+b^2 ≠ 0 ↔ a+i*b ≠ 0 ∧ a-i*b ≠ 0 := by
    rw [show a^2+b^2 = (a+i*b)*(a-i*b) by
      rw [← sq_sub_sq, mul_pow, hi2]; ring, mul_ne_zero_iff]
  let s := (univ : Finset (ZMod p)).erase 0
  let t := ((s ×ˢ s) ×ˢ s).filter fun u => u.2 ≠ u.1.1 + u.1.2
  constructor
  · let f := fun x : Fin 6 → ZMod p =>
      (((x 0+i*x 1, x 2+i*x 3), x 4+i*x 5), ((x 0-i*x 1, x 2-i*x 3), x 4-i*x 5))
    have hf : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card f).mpr
      refine ⟨?_, by simp; ring⟩
      intro x y h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨a,b⟩ := inj _ _ _ _ h.1.1.1 h.2.1.1
      obtain ⟨c,d⟩ := inj _ _ _ _ h.1.1.2 h.2.1.2
      obtain ⟨e,g⟩ := inj _ _ _ _ h.1.2 h.2.2
      funext j
      fin_cases j <;> assumption
    have ht : (t.card : ℤ) = (p-1 : ℤ)*(p^2-3*p+3 : ℤ) := tripleCount
    rw [← ht, sq, ← Nat.cast_mul, ← card_product]
    congr 1
    apply card_equiv (Equiv.ofBijective f hf)
    intro x
    have plus : x 0+x 2-x 4+i*(x 1+x 3-x 5) = x 0+i*x 1+(x 2+i*x 3)-(x 4+i*x 5) := by ring
    have minus : x 0+x 2-x 4-i*(x 1+x 3-x 5) = x 0-i*x 1+(x 2-i*x 3)-(x 4-i*x 5) := by ring
    simp only [t, s, Equiv.ofBijective_apply, f, mem_filter, mem_univ, true_and, mem_product, mem_erase, and_true, nz, plus, minus]
    simp only [sub_ne_zero]
    simp only [ne_comm]
    tauto
  · let f := fun x : Fin 2 → ZMod p => (x 0+i*x 1, x 0-i*x 1)
    have hf : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card f).mpr
      refine ⟨?_, by simp [sq]⟩
      intro x y h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨a,b⟩ := inj _ _ _ _ h.1 h.2
      funext j
      fin_cases j <;> assumption
    have hs : (s.card : ℤ) = (p : ℤ)-1 := by
      simp [s, card_erase_of_mem, ZMod.card, Nat.cast_sub (NeZero.one_le : 1 ≤ p)]
    rw [← hs, sq, ← Nat.cast_mul, ← card_product]
    congr 1
    apply card_equiv (Equiv.ofBijective f hf)
    intro x
    simp [s, Equiv.ofBijective, f, nz]
