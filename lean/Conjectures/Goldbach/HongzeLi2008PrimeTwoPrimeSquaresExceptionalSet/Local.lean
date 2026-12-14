import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Defs

/-! Counting sums of two squares in the reduced residue classes. -/
namespace HLi

open Finset
open scoped Classical

noncomputable section

theorem rho_one (n : ℕ) : rho 1 n = 1 := by
  simp [rho, res, Nat.mod_one]

private def sol (d : ℕ) [NeZero d] (n : ℕ) : Finset (ZMod d × ZMod d) :=
  univ.filter fun z => IsUnit z.1 ∧ IsUnit z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = (n : ZMod d)

private lemma rho_eq_sol (d : ℕ) [NeZero d] (n : ℕ) : rho d n = ((sol d n).card : ℝ) := by
  unfold rho
  congr 1
  refine Finset.card_bij' (fun z _ => ((z.1 : ZMod d), (z.2 : ZMod d)))
    (fun z _ => (z.1.val, z.2.val)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [res, mem_filter, mem_product, mem_range] at hz
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at hz
    exact mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime _ _).mpr hz.1.1.2,
      (ZMod.isUnit_iff_coprime _ _).mpr hz.1.2.2, hz.2⟩
  · intro z hz
    obtain ⟨hu, hv, he⟩ := (mem_filter.mp hz).2
    simp only [res, mem_filter, mem_product, mem_range, ← ZMod.isUnit_iff_coprime,
      ← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val]
    exact ⟨⟨⟨z.1.val_lt, hu⟩, ⟨z.2.val_lt, hv⟩⟩, he⟩
  · intro z hz
    simp only [res, mem_filter, mem_product, mem_range] at hz
    exact Prod.ext (ZMod.val_natCast_of_lt hz.1.1.1) (ZMod.val_natCast_of_lt hz.1.2.1)
  · intro z _
    exact Prod.ext (ZMod.natCast_zmod_val z.1) (ZMod.natCast_zmod_val z.2)

theorem rho_mul {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    rho (a*b) n = rho a n * rho b n := by
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  let e := ZMod.chineseRemainder hab
  rw [rho_eq_sol, rho_eq_sol, rho_eq_sol, ← Nat.cast_mul, ← card_product]
  congr 1
  refine card_equiv ((e.toEquiv.prodCongr e.toEquiv).trans
    (Equiv.prodProdProdComm _ _ _ _)) ?_
  rintro ⟨x,y⟩
  change (x,y) ∈ sol (a*b) n ↔
    (((e x).1, (e y).1), ((e x).2, (e y).2)) ∈ (sol a n) ×ˢ (sol b n)
  simp only [sol, mem_filter_univ, mem_product]
  rw [← MulEquiv.isUnit_map e (x := x), ← MulEquiv.isUnit_map e (x := y),
    Prod.isUnit_iff, Prod.isUnit_iff, ← e.injective.eq_iff, map_add, map_pow, map_pow,
    map_natCast, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, sq, Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast,
    Prod.snd_natCast]
  tauto

private lemma sq_fiber_bound {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (univ.filter fun x : ZMod p => x ^ 2 = a).card ≤ 2 := by
  by_cases h : ∃ z : ZMod p, z ^ 2 = a
  · obtain ⟨z, rfl⟩ := h
    refine le_trans (card_le_card ?_) (card_le_two (a := z) (b := -z))
    intro x hx
    simpa only [mem_insert, mem_singleton, ← sq_eq_sq_iff_eq_or_eq_neg] using
      (mem_filter.mp hx).2
  · have he : (univ.filter fun x : ZMod p => x ^ 2 = a) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x, (mem_filter.mp hx).2⟩)
    simp [he]

theorem rho_prime {p : ℕ} (hp : p.Prime) (n : ℕ) : rho p n ≤ 2 * ((p:ℝ)-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (sol p n).card ≤ 2 * (p - 1) := by
    let T := fun x : ZMod p => (univ.filter fun y : ZMod p =>
      IsUnit x ∧ IsUnit y ∧ x ^ 2 + y ^ 2 = (n : ZMod p)).card
    have he : (sol p n).card = ∑ x : ZMod p, T x := by
      simp only [sol, T, card_filter, Fintype.sum_prod_type]
    have hz : T 0 = 0 := by simp [T]
    rw [he, ← sum_erase_add _ _ (mem_univ (0 : ZMod p)), hz, add_zero]
    calc
      _ ≤ ∑ _ ∈ (univ : Finset (ZMod p)).erase 0, 2 := by
        refine sum_le_sum ?_
        intro x _
        refine le_trans (card_le_card ?_) (sq_fiber_bound ((n : ZMod p) - x^2))
        intro y hy
        exact mem_filter.mpr ⟨mem_univ _, eq_sub_of_add_eq' (mem_filter.mp hy).2.2.2⟩
      _ = 2 * (p - 1) := by simp [card_erase_of_mem, ZMod.card, mul_comm]
  rw [rho_eq_sol]
  have h1 := hp.one_lt.le
  exact_mod_cast ht

private def graph {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    Finset (ZMod p × ZMod p) :=
  univ.filter fun z => z.2 ^ 2 = f z.1

private lemma graph_card {p : ℕ} [Fact p.Prime] (hchar : ringChar (ZMod p) ≠ 2)
    (f : ZMod p → ZMod p) :
    ((graph f).card : ℤ) = (∑ x : ZMod p, quadraticChar (ZMod p) (f x)) + (p : ℤ) := by
  have h : (graph f).card =
      ∑ x : ZMod p, (univ.filter fun y : ZMod p => y ^ 2 = f x).card := by
    simp only [graph, card_filter, Fintype.sum_prod_type]
  rw [h, Nat.cast_sum]
  calc
    _ = ∑ x : ZMod p, (quadraticChar (ZMod p) (f x) + 1) := by
      refine sum_congr rfl ?_
      intro x _
      simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar (f x)
    _ = _ := by simp [sum_add_distrib, ZMod.card]

/-- The invertible linear change of variables (x,y) ↦ (x-y,x+y) reduces the
    hyperbola to the graph of t ↦ a/t on nonzero residues. -/
private lemma hyperbola_card {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {a : ZMod p} (ha : a ≠ 0) :
    (graph fun x : ZMod p => x ^ 2 - a).card = p - 1 := by
  have hprod : ∀ z ∈ (graph fun x : ZMod p => x ^ 2 - a),
      (z.1 - z.2) * (z.1 + z.2) = a := by
    intro z hz
    have he : z.2 ^ 2 = z.1 ^ 2 - a := (mem_filter.mp hz).2
    linear_combination -he
  have hne : ∀ z ∈ (graph fun x : ZMod p => x ^ 2 - a), z.1 - z.2 ≠ 0 := by
    intro z hz h
    exact ha ((hprod z hz).symm.trans (by rw [h, zero_mul]))
  have hc : ((univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    simp [card_erase_of_mem, ZMod.card]
  rw [← hc]
  refine card_bij (fun z _ => z.1 - z.2) ?_ ?_ ?_
  · intro z hz
    exact mem_erase.mpr ⟨hne z hz, mem_univ _⟩
  · intro z hz w hw he
    change z.1 - z.2 = w.1 - w.2 at he
    have hh : z.1 + z.2 = w.1 + w.2 := by
      apply mul_left_cancel₀ (hne z hz)
      rw [hprod z hz, he, hprod w hw]
    apply Prod.ext
    · apply mul_left_cancel₀ h2
      linear_combination he + hh
    · apply mul_left_cancel₀ h2
      linear_combination hh - he
  · intro t ht
    have ht0 : t ≠ 0 := (mem_erase.mp ht).1
    refine ⟨((t + a / t) / 2, (a / t - t) / 2), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change ((a / t - t) / 2) ^ 2 = ((t + a / t) / 2) ^ 2 - a
      field_simp
      ring
    · change (t + a / t) / 2 - (a / t - t) / 2 = t
      field_simp
      ring

/-- For nonzero a the number of points of x²+y²=a, including the axes,
    is p minus the quadratic character of -1. -/
private lemma circle_card {p : ℕ} [Fact p.Prime] (hchar : ringChar (ZMod p) ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    ((graph fun x : ZMod p => a - x ^ 2).card : ℤ) =
      (p : ℤ) - quadraticChar (ZMod p) (-1) := by
  have hs := graph_card hchar (fun x : ZMod p => x ^ 2 - a)
  rw [hyperbola_card (Ring.two_ne_zero hchar) ha, Nat.cast_sub (Fact.out : p.Prime).one_lt.le,
    Nat.cast_one] at hs
  have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - a) = -1 := by linarith only [hs]
  rw [graph_card hchar]
  have hflip : ∀ x : ZMod p, quadraticChar (ZMod p) (a - x ^ 2) =
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (x ^ 2 - a) := by
    intro x
    rw [← map_mul, neg_one_mul, neg_sub]
  simp only [hflip, ← mul_sum, hS]
  ring

theorem rho_close {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hn : ¬p ∣ n) :
    |rho p n - (p:ℝ)| ≤ 5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let T := graph fun x : ZMod p => (n : ZMod p) - x ^ 2
  let R := univ.filter fun x : ZMod p => x ^ 2 = (n : ZMod p)
  have hc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hodd.ne'
  have hnz : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
  have he : (T.card : ℤ) = (p : ℤ) - quadraticChar (ZMod p) (-1) := circle_card hc hnz
  have hside : (p : ℤ) - 1 ≤ (T.card : ℤ) ∧ (T.card : ℤ) ≤ (p : ℤ) + 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) with h|h <;>
      rw [h] at he <;> omega
  have hsub : sol p n ⊆ T := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, eq_sub_of_add_eq' (mem_filter.mp hz).2.2.2⟩
  have hcover : T ⊆ (sol p n ∪ ({0} ×ˢ R)) ∪ (R ×ˢ {0}) := by
    rintro ⟨x,y⟩ hxy
    have heq : y ^ 2 = (n : ZMod p) - x ^ 2 := (mem_filter.mp hxy).2
    by_cases hx : x = 0
    · subst x
      apply mem_union_left
      apply mem_union_right
      simp [R, show y ^ 2 = (n : ZMod p) by simpa using heq]
    by_cases hy : y = 0
    · subst y
      apply mem_union_right
      have hs : x ^ 2 = (n : ZMod p) := by
        simpa using (add_eq_of_eq_sub' heq)
      simp [R, hs]
    apply mem_union_left
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_univ _, isUnit_iff_ne_zero.mpr hx, isUnit_iff_ne_zero.mpr hy,
      (add_eq_of_eq_sub' heq)⟩
  have hT : T.card ≤ (sol p n).card + R.card + R.card := by
    refine (card_le_card hcover).trans ?_
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
    simp
  have hr : R.card ≤ 2 := sq_fiber_bound (n : ZMod p)
  have hub := card_le_card hsub
  have hlo : p ≤ (sol p n).card + 5 := by omega
  have hhi : (sol p n).card ≤ p + 5 := by omega
  rw [rho_eq_sol, abs_le]
  constructor
  · linarith only [show (p : ℝ) ≤ ((sol p n).card : ℝ) + 5 by exact_mod_cast hlo]
  · linarith only [show ((sol p n).card : ℝ) ≤ (p : ℝ) + 5 by exact_mod_cast hhi]

end
end HLi
