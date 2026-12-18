import Mathlib

open Finset

namespace U4DigitAux

open Classical

noncomputable section

/-! ### Part 1: Exact 3rd-difference carry count on `Fin N` -/

private lemma mod_add_cancel {N c a1 a2 : ℕ} (hN : 0 < N) (ha1 : a1 < N) (ha2 : a2 < N)
    (h : (c + a1) % N = (c + a2) % N) : a1 = a2 := by
  have hc : c % N < N := Nat.mod_lt c hN
  have h1 : (c % N + a1) % N = (c % N + a2) % N := by
    simpa [Nat.add_mod] using h
  by_cases hlt1 : c % N + a1 < N <;> by_cases hlt2 : c % N + a2 < N
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have h2 : (c % N + a2) % N = c % N + a2 - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hlt1, h2] at h1; omega
  · have h2 : (c % N + a1) % N = c % N + a1 - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have h2 : (c % N + a1) % N = c % N + a1 - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : (c % N + a2) % N = c % N + a2 - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, h3] at h1; omega

private def carry2 (N u x y : ℕ) : ℤ :=
  (((u + x + y) / N : ℕ) : ℤ) - (((u + x) / N : ℕ) : ℤ) - (((u + y) / N : ℕ) : ℤ)

private def carry3 (N a x y z : ℕ) : ℤ :=
  (((a + x + y + z) / N : ℕ) : ℤ) - (((a + x + y) / N : ℕ) : ℤ) -
    (((a + x + z) / N : ℕ) : ℤ) - (((a + y + z) / N : ℕ) : ℤ) +
    (((a + x) / N : ℕ) : ℤ) + (((a + y) / N : ℕ) : ℤ) +
    (((a + z) / N : ℕ) : ℤ) - ((a / N : ℕ) : ℤ)

private lemma carry3_eq_sub_carry2 {N a x y z : ℕ} (hN : 0 < N) (ha : a < N) :
    carry3 N a x y z = carry2 N ((a + z) % N) x y - carry2 N a x y := by
  unfold carry3 carry2
  set q := (a + z) / N
  set v := (a + z) % N
  have hv : a + z = v + q * N := by
    have h := Nat.mod_add_div (a + z) N
    have hmul : N * q = q * N := mul_comm N q
    dsimp only [v, q] at hmul ⊢
    omega
  have ha0 : a / N = 0 := Nat.div_eq_of_lt ha
  have h1 : (a + x + y + z) / N = (v + x + y) / N + q := by
    have : a + x + y + z = (v + x + y) + q * N := by omega
    rw [this, Nat.add_mul_div_right _ _ hN]
  have h2 : (a + x + z) / N = (v + x) / N + q := by
    have : a + x + z = (v + x) + q * N := by omega
    rw [this, Nat.add_mul_div_right _ _ hN]
  have h3 : (a + y + z) / N = (v + y) / N + q := by
    have : a + y + z = (v + y) + q * N := by omega
    rw [this, Nat.add_mul_div_right _ _ hN]
  rw [ha0, h1, h2, h3]
  push_cast
  ring

private lemma carry2_symm (N u x y : ℕ) : carry2 N u x y = carry2 N u y x := by
  unfold carry2
  have : u + x + y = u + y + x := by omega
  rw [this]
  ring

private lemma div_cases_three {N m : ℕ} (hN : 0 < N) (hm : m < 3 * N) :
    (m / N = 0 ↔ m < N) ∧ (m / N = 1 ↔ N ≤ m ∧ m < 2 * N) ∧ (m / N = 2 ↔ 2 * N ≤ m) := by
  refine ⟨⟨fun h => ?_, Nat.div_eq_of_lt⟩,
    ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := Nat.lt_mul_div_succ m hN; rw [h] at this; omega
  · have a := Nat.div_mul_le_self m N
    have b := Nat.lt_mul_div_succ m hN
    rw [h] at a b; omega
  · exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr (by omega)))
      ((Nat.le_div_iff_mul_le hN).mpr (by omega))
  · have a := Nat.div_mul_le_self m N; rw [h] at a; omega
  · exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr (by omega)))
      ((Nat.le_div_iff_mul_le hN).mpr (by omega))

private lemma carry2_mem_range {N u x y : ℕ} (hu : u < N) (hx : x < N) (hy : y < N) :
    carry2 N u x y = 1 ∨ carry2 N u x y = -1 ∨ carry2 N u x y = 0 := by
  have hN : 0 < N := by omega
  have dux := div_cases_three hN (by omega : u + x < 3 * N)
  have duy := div_cases_three hN (by omega : u + y < 3 * N)
  have duxy := div_cases_three hN (by omega : u + x + y < 3 * N)
  unfold carry2
  by_cases h1 : u + x < N <;> by_cases h2 : u + y < N <;>
    by_cases h3 : u + x + y < N <;> by_cases h4 : u + x + y < 2 * N
  · rw [dux.1.mpr h1, duy.1.mpr h2, duxy.1.mpr h3]; right; right; norm_num
  · omega
  · rw [dux.1.mpr h1, duy.1.mpr h2, duxy.2.1.mpr ⟨by omega, h4⟩]; left; norm_num
  · omega
  · omega
  · omega
  · rw [dux.1.mpr h1, duy.2.1.mpr ⟨by omega, by omega⟩, duxy.2.1.mpr ⟨by omega, h4⟩]
    right; right; norm_num
  · rw [dux.1.mpr h1, duy.2.1.mpr ⟨by omega, by omega⟩, duxy.2.2.mpr (by omega)]
    left; norm_num
  · omega
  · omega
  · rw [dux.2.1.mpr ⟨by omega, by omega⟩, duy.1.mpr h2, duxy.2.1.mpr ⟨by omega, h4⟩]
    right; right; norm_num
  · rw [dux.2.1.mpr ⟨by omega, by omega⟩, duy.1.mpr h2, duxy.2.2.mpr (by omega)]
    left; norm_num
  · omega
  · omega
  · rw [dux.2.1.mpr ⟨by omega, by omega⟩, duy.2.1.mpr ⟨by omega, by omega⟩,
      duxy.2.1.mpr ⟨by omega, h4⟩]
    right; left; norm_num
  · rw [dux.2.1.mpr ⟨by omega, by omega⟩, duy.2.1.mpr ⟨by omega, by omega⟩,
      duxy.2.2.mpr (by omega)]
    right; right; norm_num

private def shellT (N x y : ℕ) : ℕ :=
  min (min x y) (min (N - x) (N - y))

private lemma carry2_eq_one_iff_of_le {N u x y : ℕ} (hu : u < N) (hx : x < N) (hy : y < N)
    (hxy : x ≤ y) :
    carry2 N u x y = 1 ↔
      (if x + y < N then N - x - y ≤ u ∧ u < N - y else u < N - y) := by
  have hN : 0 < N := by omega
  have dux := div_cases_three hN (by omega : u + x < 3 * N)
  have duy := div_cases_three hN (by omega : u + y < 3 * N)
  have duxy := div_cases_three hN (by omega : u + x + y < 3 * N)
  unfold carry2
  split_ifs with hlt
  · constructor
    · intro heq
      by_contra hnot
      have hcases : u < N - x - y ∨ N - y ≤ u := by omega
      rcases hcases with h1 | h2
      · rw [duxy.1.mpr (by omega), dux.1.mpr (by omega), duy.1.mpr (by omega)] at heq; omega
      · rw [duy.2.1.mpr ⟨by omega, by omega⟩, duxy.2.1.mpr ⟨by omega, by omega⟩] at heq; omega
    · rintro ⟨h1, h2⟩
      rw [duxy.2.1.mpr ⟨by omega, by omega⟩, dux.1.mpr (by omega), duy.1.mpr (by omega)]
      norm_num
  · constructor
    · intro heq
      by_contra hnot
      have h2 : N - y ≤ u := by omega
      rw [duy.2.1.mpr ⟨by omega, by omega⟩] at heq
      by_cases h3 : u + x < N
      · rw [dux.1.mpr h3, duxy.2.1.mpr ⟨by omega, by omega⟩] at heq; omega
      · rw [dux.2.1.mpr ⟨by omega, by omega⟩] at heq
        by_cases h4 : u + x + y < 2 * N
        · rw [duxy.2.1.mpr ⟨by omega, h4⟩] at heq; omega
        · rw [duxy.2.2.mpr (by omega)] at heq; omega
    · intro h1
      rw [duxy.2.1.mpr ⟨by omega, by omega⟩, dux.1.mpr (by omega), duy.1.mpr (by omega)]
      norm_num

private lemma carry2_eq_neg_one_iff_of_le {N u x y : ℕ} (hu : u < N) (hx : x < N) (hy : y < N)
    (hxy : x ≤ y) :
    carry2 N u x y = -1 ↔
      (if x + y < N then N - x ≤ u else N - x ≤ u ∧ u < 2 * N - x - y) := by
  have hN : 0 < N := by omega
  have dux := div_cases_three hN (by omega : u + x < 3 * N)
  have duy := div_cases_three hN (by omega : u + y < 3 * N)
  have duxy := div_cases_three hN (by omega : u + x + y < 3 * N)
  unfold carry2
  split_ifs with hlt
  · constructor
    · intro heq
      by_contra hnot
      rw [dux.1.mpr (by omega)] at heq
      have hle : (u + y) / N ≤ (u + x + y) / N := Nat.div_le_div_right (by omega)
      omega
    · intro h1
      rw [dux.2.1.mpr ⟨by omega, by omega⟩, duy.2.1.mpr ⟨by omega, by omega⟩,
        duxy.2.1.mpr ⟨by omega, by omega⟩]
      norm_num
  · constructor
    · intro heq
      by_contra hnot
      have hcases : u < N - x ∨ 2 * N - x - y ≤ u := by omega
      rcases hcases with h1 | h2
      · rw [dux.1.mpr (by omega)] at heq
        have hle : (u + y) / N ≤ (u + x + y) / N := Nat.div_le_div_right (by omega)
        omega
      · rw [duxy.2.2.mpr (by omega)] at heq
        have a2 : (u + x) / N ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr (by omega))
        have a3 : (u + y) / N ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr (by omega))
        omega
    · rintro ⟨h1, h2⟩
      rw [dux.2.1.mpr ⟨by omega, by omega⟩, duy.2.1.mpr ⟨by omega, by omega⟩,
        duxy.2.1.mpr ⟨by omega, by omega⟩]
      norm_num

private lemma card_carry2_eq_one {N : ℕ} (x y : Fin N) :
    (Finset.univ.filter (fun u : Fin N => carry2 N u.val x.val y.val = 1)).card =
      shellT N x.val y.val := by
  have hsym : ∀ a b : Fin N, a.val ≤ b.val →
      (Finset.univ.filter (fun u : Fin N => carry2 N u.val a.val b.val = 1)).card =
        shellT N a.val b.val := by
    intro a b hab
    have hcard :
        (Finset.univ.filter (fun u : Fin N => carry2 N u.val a.val b.val = 1)).card =
        ((Finset.range N).filter (fun u =>
          if a.val + b.val < N then N - a.val - b.val ≤ u ∧ u < N - b.val
          else u < N - b.val)).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_univ, true_and, mem_range] at hu ⊢
        exact ⟨u.isLt, (carry2_eq_one_iff_of_le u.isLt a.isLt b.isLt hab).mp hu⟩
      · intro u1 _ u2 _ h; exact Fin.ext h
      · intro u hu
        simp only [mem_filter, mem_range, mem_univ, true_and] at hu ⊢
        exact ⟨⟨u, hu.1⟩, (carry2_eq_one_iff_of_le hu.1 a.isLt b.isLt hab).mpr hu.2, rfl⟩
    rw [hcard]
    unfold shellT
    split_ifs with hlt
    · have heq : (Finset.range N).filter (fun u => N - a.val - b.val ≤ u ∧ u < N - b.val) =
          Finset.Ico (N - a.val - b.val) (N - b.val) := by
        ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [heq, Nat.card_Ico]; omega
    · have heq : (Finset.range N).filter (fun u => u < N - b.val) =
          Finset.range (N - b.val) := by
        ext u; simp only [mem_filter, mem_range]; omega
      rw [heq, Finset.card_range]; omega
  rcases le_total x.val y.val with h | h
  · exact hsym x y h
  · have h1 : (Finset.univ.filter (fun u : Fin N => carry2 N u.val x.val y.val = 1)) =
        Finset.univ.filter (fun u : Fin N => carry2 N u.val y.val x.val = 1) := by
      ext u; simp [carry2_symm]
    have h2 : shellT N x.val y.val = shellT N y.val x.val := by unfold shellT; omega
    rw [h1, h2]; exact hsym y x h

private lemma card_carry2_eq_neg_one {N : ℕ} (x y : Fin N) :
    (Finset.univ.filter (fun u : Fin N => carry2 N u.val x.val y.val = -1)).card =
      shellT N x.val y.val := by
  have hsym : ∀ a b : Fin N, a.val ≤ b.val →
      (Finset.univ.filter (fun u : Fin N => carry2 N u.val a.val b.val = -1)).card =
        shellT N a.val b.val := by
    intro a b hab
    have hcard :
        (Finset.univ.filter (fun u : Fin N => carry2 N u.val a.val b.val = -1)).card =
        ((Finset.range N).filter (fun u =>
          if a.val + b.val < N then N - a.val ≤ u
          else N - a.val ≤ u ∧ u < 2 * N - a.val - b.val)).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_univ, true_and, mem_range] at hu ⊢
        exact ⟨u.isLt, (carry2_eq_neg_one_iff_of_le u.isLt a.isLt b.isLt hab).mp hu⟩
      · intro u1 _ u2 _ h; exact Fin.ext h
      · intro u hu
        simp only [mem_filter, mem_range, mem_univ, true_and] at hu ⊢
        exact ⟨⟨u, hu.1⟩, (carry2_eq_neg_one_iff_of_le hu.1 a.isLt b.isLt hab).mpr hu.2, rfl⟩
    rw [hcard]
    unfold shellT
    split_ifs with hlt
    · have heq : (Finset.range N).filter (fun u => N - a.val ≤ u) =
          Finset.Ico (N - a.val) N := by
        ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [heq, Nat.card_Ico]; omega
    · have heq : (Finset.range N).filter (fun u => N - a.val ≤ u ∧ u < 2 * N - a.val - b.val) =
          Finset.Ico (N - a.val) (2 * N - a.val - b.val) := by
        ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [heq, Nat.card_Ico]; omega
  rcases le_total x.val y.val with h | h
  · exact hsym x y h
  · have h1 : (Finset.univ.filter (fun u : Fin N => carry2 N u.val x.val y.val = -1)) =
        Finset.univ.filter (fun u : Fin N => carry2 N u.val y.val x.val = -1) := by
      ext u; simp [carry2_symm]
    have h2 : shellT N x.val y.val = shellT N y.val x.val := by unfold shellT; omega
    rw [h1, h2]; exact hsym y x h

private lemma card_carry3_eq_for_xy {N : ℕ} (hN : 0 < N) (x y : Fin N) :
    ((Finset.univ.filter (fun p : Fin N × Fin N =>
        carry3 N p.1.val x.val y.val p.2.val = 0)).card : ℤ) =
      (N : ℤ) ^ 2 - 4 * (N : ℤ) * (shellT N x.val y.val : ℤ) +
        6 * (shellT N x.val y.val : ℤ) ^ 2 := by
  let S1 := Finset.univ.filter (fun u : Fin N => carry2 N u.val x.val y.val = 1)
  let Sm := Finset.univ.filter (fun u : Fin N => carry2 N u.val x.val y.val = -1)
  let S0 := Finset.univ.filter (fun u : Fin N => carry2 N u.val x.val y.val = 0)
  have hcard_bij :
      (Finset.univ.filter (fun p : Fin N × Fin N =>
          carry3 N p.1.val x.val y.val p.2.val = 0)).card =
      (Finset.univ.filter (fun p : Fin N × Fin N =>
          carry2 N p.1.val x.val y.val = carry2 N p.2.val x.val y.val)).card := by
    refine Finset.card_bij
      (fun p _ => (p.1, (⟨(p.1.val + p.2.val) % N, Nat.mod_lt _ hN⟩ : Fin N))) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rw [carry3_eq_sub_carry2 hN p.1.isLt] at hp
      omega
    · intro p1 _ p2 _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hmod : (p1.1.val + p1.2.val) % N = (p2.1.val + p2.2.val) % N := congrArg Fin.val h2
      rw [h1] at hmod
      exact Prod.ext h1 (Fin.ext (mod_add_cancel hN p1.2.isLt p2.2.isLt hmod))
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      let z : Fin N := ⟨(q.2.val + N - q.1.val) % N, Nat.mod_lt _ hN⟩
      have hmod : (q.1.val + z.val) % N = q.2.val := by
        have a1 := q.1.isLt; have a2 := q.2.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : q.1.val + (q.2.val + N - q.1.val) = q.2.val + 1 * N := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a2]
      refine ⟨(q.1, z), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [carry3_eq_sub_carry2 hN q.1.isLt, hmod, hq, sub_self]
      · exact Prod.ext rfl (Fin.ext hmod)
  rw [hcard_bij]
  have hpart :
      Finset.univ.filter (fun p : Fin N × Fin N =>
          carry2 N p.1.val x.val y.val = carry2 N p.2.val x.val y.val) =
      (S1 ×ˢ S1) ∪ ((Sm ×ˢ Sm) ∪ (S0 ×ˢ S0)) := by
    ext p
    simp only [S1, Sm, S0, mem_filter, mem_univ, true_and, mem_union, mem_product]
    constructor
    · intro h
      rcases carry2_mem_range p.1.isLt x.isLt y.isLt with h1 | h1 | h1
      · left; exact ⟨h1, h.symm.trans h1⟩
      · right; left; exact ⟨h1, h.symm.trans h1⟩
      · right; right; exact ⟨h1, h.symm.trans h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  have hd1 : Disjoint (S1 ×ˢ S1) ((Sm ×ˢ Sm) ∪ (S0 ×ˢ S0)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, Sm, S0, mem_product, mem_union, mem_filter, mem_univ, true_and] at hp1 hp2
    rcases hp2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hd2 : Disjoint (Sm ×ˢ Sm) (S0 ×ˢ S0) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Sm, S0, mem_product, mem_filter, mem_univ, true_and] at hp1 hp2
    omega
  rw [hpart, card_union_of_disjoint hd1, card_union_of_disjoint hd2,
    card_product, card_product, card_product]
  have hS1 : S1.card = shellT N x.val y.val := card_carry2_eq_one x y
  have hSm : Sm.card = shellT N x.val y.val := card_carry2_eq_neg_one x y
  have hsum : S1.card + Sm.card + S0.card = N := by
    have hu : (Finset.univ : Finset (Fin N)) = S1 ∪ (Sm ∪ S0) := by
      ext u
      simp only [S1, Sm, S0, mem_univ, mem_union, mem_filter, true_and, true_iff]
      exact carry2_mem_range u.isLt x.isLt y.isLt
    have hd1' : Disjoint S1 (Sm ∪ S0) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [S1, Sm, S0, mem_union, mem_filter, mem_univ, true_and] at h1 h2
      rcases h2 with h | h <;> omega
    have hd2' : Disjoint Sm S0 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Sm, S0, mem_filter, mem_univ, true_and] at h1 h2; omega
    have := congrArg Finset.card hu
    rw [Finset.card_univ, Fintype.card_fin, card_union_of_disjoint hd1',
      card_union_of_disjoint hd2'] at this
    omega
  have hS0 : (S0.card : ℤ) = (N : ℤ) - 2 * (shellT N x.val y.val : ℤ) := by omega
  push_cast
  rw [hS1, hSm, hS0]
  ring

private lemma shell_poly_sum (N : ℤ) (M : ℕ) :
    12 * (∑ k ∈ Finset.Icc 1 M, (-4 * N + 12 * (k : ℤ) - 6) * (N + 1 - 2 * (k : ℤ)) ^ 2) =
      12 * (-4 * (N + 1) ^ 3 - 2 * (N + 1) ^ 2) * (M : ℤ) +
      6 * (28 * (N + 1) ^ 2 + 8 * (N + 1)) * (M : ℤ) * ((M : ℤ) + 1) +
      2 * (-64 * (N + 1) - 8) * (M : ℤ) * ((M : ℤ) + 1) * (2 * (M : ℤ) + 1) +
      144 * (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, sum_insert hnot, mul_add, ih]
    push_cast
    ring

private lemma shell_telescoping (N : ℤ) (t : ℕ) :
    N ^ 2 - 4 * N * (t : ℤ) + 6 * (t : ℤ) ^ 2 =
      N ^ 2 + ∑ k ∈ Finset.Icc 1 t, (-4 * N + 12 * (k : ℤ) - 6) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, sum_insert hnot]
    have h1 := ih
    push_cast at h1 ⊢
    linarith

private lemma card_shellT_ge {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N / 2) :
    ((Finset.univ.filter (fun p : Fin N × Fin N => k ≤ shellT N p.1.val p.2.val)).card : ℤ) =
      ((N : ℤ) + 1 - 2 * (k : ℤ)) ^ 2 := by
  let I : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => k ≤ x.val ∧ x.val ≤ N - k)
  have hprod :
      Finset.univ.filter (fun p : Fin N × Fin N => k ≤ shellT N p.1.val p.2.val) = I ×ˢ I := by
    ext p
    simp only [I, mem_filter, mem_univ, true_and, mem_product, shellT, le_min_iff]
    omega
  have hI : I.card = N + 1 - 2 * k := by
    have hbij : I.card = (Finset.Icc k (N - k)).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; simp only [I, mem_filter, mem_univ, true_and, mem_Icc] at hx ⊢; exact hx
      · intro x1 _ x2 _ h; exact Fin.ext h
      · intro m hm
        simp only [mem_Icc] at hm
        have hmN : m < N := by omega
        exact ⟨⟨m, hmN⟩, by simp [I, hm], rfl⟩
    rw [hbij, Nat.card_Icc]
    omega
  rw [hprod, card_product, hI]
  have hle : 2 * k ≤ N + 1 := by omega
  push_cast [Nat.cast_sub hle]
  ring

private lemma sum_carry3_ge (N : ℕ) (hN : 0 < N) :
    7 * (N : ℤ) ^ 4 ≤
      12 * ((Finset.univ.filter (fun z : Fin N × (Fin 3 → Fin N) =>
        carry3 N z.1.val (z.2 0).val (z.2 1).val (z.2 2).val = 0)).card : ℤ) := by
  have hcard_eq :
      ((Finset.univ.filter (fun z : Fin N × (Fin 3 → Fin N) =>
        carry3 N z.1.val (z.2 0).val (z.2 1).val (z.2 2).val = 0)).card : ℤ) =
      ∑ p : Fin N × Fin N, ((N : ℤ) ^ 2 - 4 * (N : ℤ) * (shellT N p.1.val p.2.val : ℤ) +
        6 * (shellT N p.1.val p.2.val : ℤ) ^ 2) := by
    have hbij :
        (Finset.univ.filter (fun z : Fin N × (Fin 3 → Fin N) =>
          carry3 N z.1.val (z.2 0).val (z.2 1).val (z.2 2).val = 0)).card =
        ∑ p : Fin N × Fin N, (Finset.univ.filter (fun q : Fin N × Fin N =>
          carry3 N q.1.val p.1.val p.2.val q.2.val = 0)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun z _ => (⟨(z.2 0, z.2 1), (z.1, z.2 2)⟩ : Σ _ : Fin N × Fin N, Fin N × Fin N))
        ?_ ?_ ?_
      · intro z hz
        simp only [mem_filter, mem_univ, true_and, mem_sigma] at hz ⊢
        exact hz
      · intro z1 _ z2 _ heq
        obtain ⟨hp0, hp1⟩ := Prod.mk.inj (congrArg Sigma.fst heq)
        obtain ⟨hq0, hq1⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)
        refine Prod.ext hq0 ?_
        funext i
        fin_cases i
        · exact hp0
        · exact hp1
        · exact hq1
      · intro w hw
        simp only [mem_sigma, mem_univ, true_and, mem_filter] at hw
        refine ⟨(w.2.1, ![w.1.1, w.1.2, w.2.2]), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
          exact hw
        · ext <;> simp
    rw [hbij, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact card_carry3_eq_for_xy hN p.1 p.2
  rw [hcard_eq]
  have hswap :
      ∑ p : Fin N × Fin N, ((N : ℤ) ^ 2 - 4 * (N : ℤ) * (shellT N p.1.val p.2.val : ℤ) +
          6 * (shellT N p.1.val p.2.val : ℤ) ^ 2) =
      (N : ℤ) ^ 4 + ∑ k ∈ Finset.Icc 1 (N / 2),
        (-4 * (N : ℤ) + 12 * (k : ℤ) - 6) * ((N : ℤ) + 1 - 2 * (k : ℤ)) ^ 2 := by
    have h1 : ∀ p : Fin N × Fin N,
        (N : ℤ) ^ 2 - 4 * (N : ℤ) * (shellT N p.1.val p.2.val : ℤ) +
          6 * (shellT N p.1.val p.2.val : ℤ) ^ 2 =
        (N : ℤ) ^ 2 + ∑ k ∈ Finset.Icc 1 (N / 2),
          if k ≤ shellT N p.1.val p.2.val then (-4 * (N : ℤ) + 12 * (k : ℤ) - 6) else 0 := by
      intro p
      rw [shell_telescoping (N : ℤ) (shellT N p.1.val p.2.val)]
      congr 1
      have hle : shellT N p.1.val p.2.val ≤ N / 2 := by unfold shellT; omega
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [mem_Icc, mem_filter]
      omega
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    have hN4 : ((N * N : ℕ) : ℤ) * (N : ℤ) ^ 2 = (N : ℤ) ^ 4 := by push_cast; ring
    rw [hN4]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp only [mem_Icc] at hk
    rw [card_shellT_ge hk.1 hk.2]
  rw [hswap, mul_add, shell_poly_sum (N : ℤ) (N / 2)]
  set M := N / 2
  have hpar : N = 2 * M ∨ N = 2 * M + 1 := by omega
  rcases hpar with hN2 | hN2
  · have hN2z : (N : ℤ) = 2 * (M : ℤ) := by exact_mod_cast hN2
    rw [hN2z]
    nlinarith [sq_nonneg (M : ℤ)]
  · have hN2z : (N : ℤ) = 2 * (M : ℤ) + 1 := by exact_mod_cast hN2
    rw [hN2z]
    have hM : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
    nlinarith [sq_nonneg (M : ℤ)]

private def marginSafe (N b : ℕ) (z : Fin N × (Fin 3 → Fin N)) : Prop :=
  let a := z.1.val
  let x := (z.2 0).val
  let y := (z.2 1).val
  let w := (z.2 2).val
  carry3 N a x y w = 0 ∧
  (b ≤ a % N ∧ a % N + b ≤ N) ∧
  (b ≤ (a + x) % N ∧ (a + x) % N + b ≤ N) ∧
  (b ≤ (a + y) % N ∧ (a + y) % N + b ≤ N) ∧
  (b ≤ (a + w) % N ∧ (a + w) % N + b ≤ N) ∧
  (b ≤ (a + x + y) % N ∧ (a + x + y) % N + b ≤ N) ∧
  (b ≤ (a + x + w) % N ∧ (a + x + w) % N + b ≤ N) ∧
  (b ≤ (a + y + w) % N ∧ (a + y + w) % N + b ≤ N) ∧
  (b ≤ (a + x + y + w) % N ∧ (a + x + y + w) % N + b ≤ N)

private lemma card_bad_shift {N b : ℕ} (hN : 0 < N) (c : ℕ) :
    (Finset.univ.filter (fun a : Fin N =>
      ¬ (b ≤ (a.val + c) % N ∧ (a.val + c) % N + b ≤ N))).card ≤ 2 * b := by
  have hbij :
      (Finset.univ.filter (fun a : Fin N =>
        ¬ (b ≤ (a.val + c) % N ∧ (a.val + c) % N + b ≤ N))).card =
      (Finset.univ.filter (fun r : Fin N => ¬ (b ≤ r.val ∧ r.val + b ≤ N))).card := by
    refine Finset.card_bij
      (fun a _ => (⟨(a.val + c) % N, Nat.mod_lt _ hN⟩ : Fin N)) ?_ ?_ ?_
    · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha
    · intro a1 _ a2 _ heq
      have hmod : (c + a1.val) % N = (c + a2.val) % N := by
        have := congrArg Fin.val heq
        simpa [add_comm] using this
      exact Fin.ext (mod_add_cancel hN a1.isLt a2.isLt hmod)
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      let c' := c % N
      let a : Fin N := ⟨(r.val + N - c') % N, Nat.mod_lt _ hN⟩
      have hmod : (a.val + c) % N = r.val := by
        have h1 := r.isLt; have h2 := Nat.mod_lt c hN
        have hstep : ((r.val + N - c') % N + c') % N = r.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : r.val + N - c' + c' = r.val + 1 * N := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
        have hstep2 : (a.val + c) % N = ((r.val + N - c') % N + c') % N := by
          simp only [a, c']; rw [Nat.add_mod, Nat.mod_mod]
        rw [hstep2, hstep]
      exact ⟨a, by simp only [mem_filter, mem_univ, true_and, hmod]; exact hr, Fin.ext hmod⟩
  rw [hbij]
  have hsub :
      Finset.univ.filter (fun r : Fin N => ¬ (b ≤ r.val ∧ r.val + b ≤ N)) ⊆
      (Finset.univ.filter (fun r : Fin N => r.val < b)) ∪
      (Finset.univ.filter (fun r : Fin N => N - b < r.val)) := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and, mem_union] at hr ⊢
    omega
  have hc1 : (Finset.univ.filter (fun r : Fin N => r.val < b)).card ≤ b := by
    have : (Finset.univ.filter (fun r : Fin N => r.val < b)).card ≤ (Finset.range b).card := by
      refine Finset.card_le_card_of_injOn (fun r => r.val) ?_ ?_
      · intro r hr; simp only [mem_coe, mem_filter, mem_univ, true_and, mem_range] at hr ⊢; exact hr
      · intro r1 _ r2 _ h; exact Fin.ext h
    simpa [Finset.card_range] using this
  have hc2 : (Finset.univ.filter (fun r : Fin N => N - b < r.val)).card ≤ b := by
    have : (Finset.univ.filter (fun r : Fin N => N - b < r.val)).card ≤
        (Finset.Ioc (N - b) N).card := by
      refine Finset.card_le_card_of_injOn (fun r => r.val) ?_ ?_
      · intro r hr
        simp only [mem_coe, mem_filter, mem_univ, true_and, mem_Ioc] at hr ⊢
        exact ⟨hr, le_of_lt r.isLt⟩
      · intro r1 _ r2 _ h; exact Fin.ext h
    have hIoc : (Finset.Ioc (N - b) N).card ≤ b := by rw [Nat.card_Ioc]; omega
    exact le_trans this hIoc
  calc
    (Finset.univ.filter (fun r : Fin N => ¬ (b ≤ r.val ∧ r.val + b ≤ N))).card
        ≤ ((Finset.univ.filter (fun r : Fin N => r.val < b)) ∪
            (Finset.univ.filter (fun r : Fin N => N - b < r.val))).card := card_le_card hsub
    _ ≤ (Finset.univ.filter (fun r : Fin N => r.val < b)).card +
        (Finset.univ.filter (fun r : Fin N => N - b < r.val)).card := card_union_le _ _
    _ ≤ b + b := add_le_add hc1 hc2
    _ = 2 * b := by omega

private lemma card_bad_tuple {N b : ℕ} (hN : 0 < N) (f : (Fin 3 → Fin N) → ℕ) :
    (Finset.univ.filter (fun z : Fin N × (Fin 3 → Fin N) =>
      ¬ (b ≤ (z.1.val + f z.2) % N ∧ (z.1.val + f z.2) % N + b ≤ N))).card ≤
      2 * b * N ^ 3 := by
  have heq :
      (Finset.univ.filter (fun z : Fin N × (Fin 3 → Fin N) =>
        ¬ (b ≤ (z.1.val + f z.2) % N ∧ (z.1.val + f z.2) % N + b ≤ N))).card =
      ∑ h : Fin 3 → Fin N,
        (Finset.univ.filter (fun a : Fin N =>
          ¬ (b ≤ (a.val + f h) % N ∧ (a.val + f h) % N + b ≤ N))).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun z _ => ⟨z.2, z.1⟩) ?_ ?_ ?_
    · intro z hz; simp only [mem_filter, mem_univ, true_and, mem_sigma] at hz ⊢; exact hz
    · intro z1 _ z2 _ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := eq_of_heq (Sigma.mk.inj heq).2
      exact Prod.ext h2 h1
    · intro w hw
      simp only [mem_sigma, mem_univ, true_and, mem_filter] at hw
      exact ⟨(w.2, w.1), by simp only [mem_filter, mem_univ, true_and]; exact hw, rfl⟩
  rw [heq]
  calc
    ∑ h : Fin 3 → Fin N,
        (Finset.univ.filter (fun a : Fin N =>
          ¬ (b ≤ (a.val + f h) % N ∧ (a.val + f h) % N + b ≤ N))).card
        ≤ ∑ _h : Fin 3 → Fin N, (2 * b) := Finset.sum_le_sum fun h _ => card_bad_shift hN (f h)
    _ = 2 * b * N ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_marginSafe_ge {N b : ℕ} (hN : 0 < N) :
    (7 / 12 : ℝ) * (N : ℝ) ^ 4 - 16 * (b : ℝ) * (N : ℝ) ^ 3 ≤
      ((Finset.univ.filter (marginSafe N b)).card : ℝ) := by
  let Z := Finset.univ.filter (fun z : Fin N × (Fin 3 → Fin N) =>
    carry3 N z.1.val (z.2 0).val (z.2 1).val (z.2 2).val = 0)
  let M := Finset.univ.filter (marginSafe N b)
  let B (f : (Fin 3 → Fin N) → ℕ) :=
    Finset.univ.filter (fun z : Fin N × (Fin 3 → Fin N) =>
      ¬ (b ≤ (z.1.val + f z.2) % N ∧ (z.1.val + f z.2) % N + b ≤ N))
  let B0 := B (fun _ => 0)
  let B1 := B (fun h => (h 0).val)
  let B2 := B (fun h => (h 1).val)
  let B3 := B (fun h => (h 2).val)
  let B12 := B (fun h => (h 0).val + (h 1).val)
  let B13 := B (fun h => (h 0).val + (h 2).val)
  let B23 := B (fun h => (h 1).val + (h 2).val)
  let B123 := B (fun h => (h 0).val + (h 1).val + (h 2).val)
  have hcov : Z ⊆ M ∪ (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B12 ∪ B13 ∪ B23 ∪ B123) := by
    intro z hz
    simp only [Z, M, B0, B1, B2, B3, B12, B13, B23, B123, B, marginSafe,
      mem_filter, mem_univ, true_and, mem_union, add_zero] at hz ⊢
    by_cases h0 : b ≤ z.1.val % N ∧ z.1.val % N + b ≤ N
    · by_cases h1 : b ≤ (z.1.val + (z.2 0).val) % N ∧ (z.1.val + (z.2 0).val) % N + b ≤ N
      · by_cases h2 : b ≤ (z.1.val + (z.2 1).val) % N ∧ (z.1.val + (z.2 1).val) % N + b ≤ N
        · by_cases h3 : b ≤ (z.1.val + (z.2 2).val) % N ∧ (z.1.val + (z.2 2).val) % N + b ≤ N
          · by_cases h12 : b ≤ (z.1.val + (z.2 0).val + (z.2 1).val) % N ∧
                (z.1.val + (z.2 0).val + (z.2 1).val) % N + b ≤ N
            · by_cases h13 : b ≤ (z.1.val + (z.2 0).val + (z.2 2).val) % N ∧
                  (z.1.val + (z.2 0).val + (z.2 2).val) % N + b ≤ N
              · by_cases h23 : b ≤ (z.1.val + (z.2 1).val + (z.2 2).val) % N ∧
                    (z.1.val + (z.2 1).val + (z.2 2).val) % N + b ≤ N
                · by_cases h123 :
                      b ≤ (z.1.val + (z.2 0).val + (z.2 1).val + (z.2 2).val) % N ∧
                      (z.1.val + (z.2 0).val + (z.2 1).val + (z.2 2).val) % N + b ≤ N
                  · left; exact ⟨hz, h0, h1, h2, h3, h12, h13, h23, h123⟩
                  · right; right; simpa [add_assoc] using h123
                · right; left; right; simpa [add_assoc] using h23
              · right; left; left; right; simpa [add_assoc] using h13
            · right; left; left; left; right; simpa [add_assoc] using h12
          · right; left; left; left; left; right; exact h3
        · right; left; left; left; left; left; right; exact h2
      · right; left; left; left; left; left; left; right; exact h1
    · right; left; left; left; left; left; left; left; exact h0
  have hbad : (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B12 ∪ B13 ∪ B23 ∪ B123).card ≤ 16 * b * N ^ 3 := by
    have c0 : B0.card ≤ 2 * b * N ^ 3 := card_bad_tuple (b := b) hN (fun _ => 0)
    have c1 : B1.card ≤ 2 * b * N ^ 3 := card_bad_tuple (b := b) hN (fun h => (h 0).val)
    have c2 : B2.card ≤ 2 * b * N ^ 3 := card_bad_tuple (b := b) hN (fun h => (h 1).val)
    have c3 : B3.card ≤ 2 * b * N ^ 3 := card_bad_tuple (b := b) hN (fun h => (h 2).val)
    have c12 : B12.card ≤ 2 * b * N ^ 3 := card_bad_tuple (b := b) hN (fun h => (h 0).val + (h 1).val)
    have c13 : B13.card ≤ 2 * b * N ^ 3 := card_bad_tuple (b := b) hN (fun h => (h 0).val + (h 2).val)
    have c23 : B23.card ≤ 2 * b * N ^ 3 := card_bad_tuple (b := b) hN (fun h => (h 1).val + (h 2).val)
    have c123 : B123.card ≤ 2 * b * N ^ 3 :=
      card_bad_tuple (b := b) hN (fun h => (h 0).val + (h 1).val + (h 2).val)
    have u1 := card_union_le (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B12 ∪ B13 ∪ B23) B123
    have u2 := card_union_le (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B12 ∪ B13) B23
    have u3 := card_union_le (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B12) B13
    have u4 := card_union_le (B0 ∪ B1 ∪ B2 ∪ B3) B12
    have u5 := card_union_le (B0 ∪ B1 ∪ B2) B3
    have u6 := card_union_le (B0 ∪ B1) B2
    have u7 := card_union_le B0 B1
    linarith
  have hZ : Z.card ≤ M.card + 16 * b * N ^ 3 :=
    le_trans (card_le_card hcov) (le_trans (card_union_le _ _) (Nat.add_le_add_left hbad _))
  have hZ7 : (7 : ℝ) * (N : ℝ) ^ 4 ≤ 12 * (Z.card : ℝ) := by
    exact_mod_cast sum_carry3_ge N hN
  have hZr : (Z.card : ℝ) ≤ (M.card : ℝ) + 16 * (b : ℝ) * (N : ℝ) ^ 3 := by
    exact_mod_cast hZ
  linarith

/-! ### Part 2: 1D digit map on `ZMod p` and single-coordinate success lower bound -/

private def digitMap (p : ℕ) (x : ZMod p) : ZMod p :=
  ((Nat.sqrt p * x.val / p : ℕ) : ZMod p)

private def phiNat (p q j : ℕ) : ℕ :=
  (q * p + Nat.sqrt p - 1) / Nat.sqrt p + j

private def phi (p : ℕ) (q : Fin (Nat.sqrt p)) (j : Fin (p / Nat.sqrt p)) : ZMod p :=
  (phiNat p q.val j.val : ZMod p)

private lemma phiNat_props {p : ℕ} (hp : 4 ≤ p) (q : Fin (Nat.sqrt p))
    (j : Fin (p / Nat.sqrt p)) :
    phiNat p q.val j.val < p ∧
    Nat.sqrt p * phiNat p q.val j.val / p = q.val ∧
    Nat.sqrt p * j.val ≤ Nat.sqrt p * phiNat p q.val j.val % p ∧
    Nat.sqrt p * phiNat p q.val j.val % p < Nat.sqrt p * (j.val + 1) := by
  unfold phiNat
  let K := Nat.sqrt p
  let L := p / K
  have hKpos : 2 ≤ K := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ p)
  have hKL : K * L ≤ p := Nat.mul_div_le p K
  let u0 := (q.val * p + K - 1) / K
  have hu0_lo : q.val * p ≤ K * u0 := by
    have h1 : q.val * p + K - 1 < K * (u0 + 1) := Nat.lt_mul_div_succ (q.val * p + K - 1) (by omega)
    have h2 : K * (u0 + 1) = K * u0 + K := by ring
    omega
  have hu0_hi : K * u0 ≤ q.val * p + K - 1 := Nat.mul_div_le (q.val * p + K - 1) K
  let u := u0 + j.val
  have hKu_eq : K * u = K * u0 + K * j.val := by ring
  have hKu_lo : q.val * p + K * j.val ≤ K * u := by linarith
  have hKu_hi : K * u < q.val * p + K * (j.val + 1) := by
    have : K * (j.val + 1) = K * j.val + K := by ring
    omega
  have hKu_lt : K * u < (q.val + 1) * p := by
    have h1 : K * (j.val + 1) ≤ K * L := Nat.mul_le_mul_left K j.isLt
    have h2 : (q.val + 1) * p = q.val * p + p := by ring
    linarith
  have hu_lt : u < p := by
    have h1 : (q.val + 1) * p ≤ K * p := Nat.mul_le_mul_right p q.isLt
    have h2 : K * u < K * p := lt_of_lt_of_le hKu_lt h1
    exact lt_of_mul_lt_mul_left h2 (Nat.zero_le K)
  have hdiv : K * u / p = q.val := by
    have hp0 : 0 < p := by omega
    have hqp_le : q.val * p ≤ K * u := le_trans (Nat.le_add_right _ _) hKu_lo
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [Nat.succ_eq_add_one] using hKu_lt)))
      ((Nat.le_div_iff_mul_le hp0).mpr hqp_le)
  have hmod_add : p * (K * u / p) + K * u % p = K * u := Nat.div_add_mod (K * u) p
  rw [hdiv] at hmod_add
  have hmod : q.val * p + K * u % p = K * u := by linarith [mul_comm p q.val]
  refine ⟨hu_lt, hdiv, ?_, ?_⟩
  · change K * j.val ≤ K * u % p; omega
  · change K * u % p < K * (j.val + 1); omega

private lemma phi_injective {p : ℕ} (hp : 4 ≤ p) :
    Function.Injective (fun w : Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p) => phi p w.1 w.2) := by
  intro w1 w2 heq
  dsimp only at heq
  have hp1 := phiNat_props hp w1.1 w1.2
  have hp2 := phiNat_props hp w2.1 w2.2
  have hv1 : (phi p w1.1 w1.2).val = phiNat p w1.1.val w1.2.val :=
    ZMod.val_natCast_of_lt hp1.1
  have hv2 : (phi p w2.1 w2.2).val = phiNat p w2.1.val w2.2.val :=
    ZMod.val_natCast_of_lt hp2.1
  have hnat : phiNat p w1.1.val w1.2.val = phiNat p w2.1.val w2.2.val := by
    rw [← hv1, ← hv2, heq]
  have hq : w1.1 = w2.1 := by
    apply Fin.ext
    rw [← hp1.2.1, ← hp2.2.1, hnat]
  have hj : w1.2 = w2.2 := by
    apply Fin.ext
    unfold phiNat at hnat
    rw [hq] at hnat
    omega
  exact Prod.ext hq hj

private lemma foldr_diff3 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (a : G → H) (h : Fin 3 → G) (x : G) :
    (List.ofFn h).foldr (fun u g y => g (y + u) - g y) a x =
      a (x + h 0 + h 1 + h 2) - a (x + h 0 + h 1) - a (x + h 0 + h 2) - a (x + h 1 + h 2) +
        a (x + h 0) + a (x + h 1) + a (x + h 2) - a x := by
  have hlist : List.ofFn h = [h 0, h 1, h 2] := by
    simp [List.ofFn_succ]
  rw [hlist]
  simp only [List.foldr_cons, List.foldr_nil]
  have e2 : x + h 1 + h 0 + h 2 = x + h 0 + h 1 + h 2 := by abel
  have e3 : x + h 1 + h 0 = x + h 0 + h 1 := by abel
  have e4 : x + h 2 + h 0 = x + h 0 + h 2 := by abel
  have e5 : x + h 2 + h 1 = x + h 1 + h 2 := by abel
  have e6 : x + h 0 + h 2 + h 1 = x + h 0 + h 1 + h 2 := by abel
  have e7 : x + h 2 + h 1 + h 0 = x + h 0 + h 1 + h 2 := by abel
  abel_nf

private lemma subset_digit_formula {p : ℕ} (hp : 4 ≤ p) (v Q J R : ℕ)
    (hKQ : Nat.sqrt p * v = Q * p + R)
    (hR_lo : Nat.sqrt p * J ≤ R) (hR_hi : R < Nat.sqrt p * (J + 4))
    (hR4 : R < 4 * p)
    (hQ_margin : Q % Nat.sqrt p + 4 ≤ Nat.sqrt p)
    (hJ_lo : 4 ≤ J % (p / Nat.sqrt p))
    (hJ_hi : J % (p / Nat.sqrt p) + 4 ≤ p / Nat.sqrt p)
    (hJ_lt : J < 4 * (p / Nat.sqrt p)) :
    ((Nat.sqrt p * (v % p) / p : ℕ) : ℤ) =
      (Q : ℤ) - (Nat.sqrt p : ℤ) * ((Q / Nat.sqrt p : ℕ) : ℤ) +
        ((J / (p / Nat.sqrt p) : ℕ) : ℤ) := by
  set K := Nat.sqrt p
  set L := p / K
  have hKpos : 2 ≤ K := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ p)
  have hKL_le : K * L ≤ p := Nat.mul_div_le p K
  have hKL_gt : p < K * (L + 1) := by
    have := Nat.lt_mul_div_succ p (by omega : 0 < K)
    simpa [L] using this
  have hvp : v / p = Q / K := by
    have h1 : (Q / K) * (K * p) ≤ K * v := by
      have hdm : (Q / K) * K ≤ Q := by rw [mul_comm]; exact Nat.mul_div_le Q K
      calc (Q / K) * (K * p) = ((Q / K) * K) * p := by ring
        _ ≤ Q * p := Nat.mul_le_mul_right p hdm
        _ ≤ Q * p + R := Nat.le_add_right _ _
        _ = K * v := hKQ.symm
    have h2 : K * v < (Q / K + 1) * (K * p) := by
      have hdm := Nat.div_add_mod Q K
      have hQ4 : Q + 4 ≤ (Q / K + 1) * K := by
        have : (Q / K + 1) * K = K * (Q / K) + K := by ring
        omega
      calc K * v = Q * p + R := hKQ
        _ < Q * p + 4 * p := Nat.add_lt_add_left hR4 _
        _ = (Q + 4) * p := by ring
        _ ≤ ((Q / K + 1) * K) * p := Nat.mul_le_mul_right p hQ4
        _ = (Q / K + 1) * (K * p) := by ring
    have h1' : (Q / K) * p ≤ v := by
      have : K * ((Q / K) * p) ≤ K * v := by linarith
      exact le_of_mul_le_mul_left this (by omega)
    have h2' : v < (Q / K + 1) * p := by
      have : K * v < K * ((Q / K + 1) * p) := by linarith
      exact lt_of_mul_lt_mul_left this (Nat.zero_le K)
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2'))
      ((Nat.le_div_iff_mul_le (by omega)).mpr h1')
  have hRp : R / p = J / L := by
    have hJL3 : J / L ≤ 3 := by
      have hL0 : 0 < L := by
        by_contra hc
        have : L = 0 := by omega
        rw [this] at hJ_hi; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hL0).mpr (by omega))
    have h1 : (J / L) * p ≤ R := by
      have hdm := Nat.div_add_mod J L
      have hJL_ge : (J / L) * (L + 1) ≤ J := by
        have : (J / L) * (L + 1) = L * (J / L) + (J / L) := by ring
        omega
      calc (J / L) * p ≤ (J / L) * (K * (L + 1)) := Nat.mul_le_mul_left _ (le_of_lt hKL_gt)
        _ = K * ((J / L) * (L + 1)) := by ring
        _ ≤ K * J := Nat.mul_le_mul_left K hJL_ge
        _ ≤ R := hR_lo
    have h2 : R < (J / L + 1) * p := by
      have hdm := Nat.div_add_mod J L
      have hJ4 : J + 4 ≤ (J / L + 1) * L := by
        have : (J / L + 1) * L = L * (J / L) + L := by ring
        omega
      calc R < K * (J + 4) := hR_hi
        _ ≤ K * ((J / L + 1) * L) := Nat.mul_le_mul_left K hJ4
        _ = (J / L + 1) * (K * L) := by ring
        _ ≤ (J / L + 1) * p := Nat.mul_le_mul_left _ hKL_le
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2))
      ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
  have hmod_eq : K * (v % p) = (Q % K) * p + R := by
    have hvdm := Nat.div_add_mod v p
    have hQdm := Nat.div_add_mod Q K
    have : K * (p * (v / p) + v % p) = K * v := congrArg (K * ·) hvdm
    rw [hvp] at this
    have h1 : (K * (Q / K)) * p + K * (v % p) = (K * (Q / K) + Q % K) * p + R := by
      calc (K * (Q / K)) * p + K * (v % p) = K * (p * (Q / K) + v % p) := by ring
        _ = K * v := this
        _ = Q * p + R := hKQ
        _ = (K * (Q / K) + Q % K) * p + R := by rw [hQdm]
    have h2 : (K * (Q / K) + Q % K) * p = (K * (Q / K)) * p + (Q % K) * p := by ring
    linarith
  have hdiv_final : K * (v % p) / p = Q % K + J / L := by
    rw [hmod_eq, ← hRp, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), add_comm]
  rw [hdiv_final]
  have hQz : ((K * (Q / K) + Q % K : ℕ) : ℤ) = (Q : ℤ) := by
    exact_mod_cast Nat.div_add_mod Q K
  push_cast at hQz ⊢
  linarith

private lemma eval_digit_sum {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p) (z : ZMod p) (v Q J R : ℕ)
    (hz : z = (v : ZMod p))
    (hKQ : Nat.sqrt p * v = Q * p + R)
    (hR_lo : Nat.sqrt p * J ≤ R) (hR_hi : R < Nat.sqrt p * (J + 4)) (hR4 : R < 4 * p)
    (hQ_margin : Q % Nat.sqrt p + 4 ≤ Nat.sqrt p)
    (hJ_lo : 4 ≤ J % (p / Nat.sqrt p))
    (hJ_hi : J % (p / Nat.sqrt p) + 4 ≤ p / Nat.sqrt p)
    (hJ_lt : J < 4 * (p / Nat.sqrt p)) :
    digitMap p z =
      (((Q : ℤ) - (Nat.sqrt p : ℤ) * ((Q / Nat.sqrt p : ℕ) : ℤ) +
        ((J / (p / Nat.sqrt p) : ℕ) : ℤ)) : ZMod p) := by
  have hform := subset_digit_formula hp v Q J R hKQ hR_lo hR_hi hR4 hQ_margin hJ_lo hJ_hi hJ_lt
  unfold digitMap
  rw [hz, ZMod.val_natCast]
  exact_mod_cast congrArg (Int.cast (R := ZMod p)) hform

private lemma eval_digit_list {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p)
    (l : List (Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p))) (hl : l.length ≤ 4)
    (hQ : (l.map (fun w => w.1.val)).sum % Nat.sqrt p + 4 ≤ Nat.sqrt p)
    (hJ1 : 4 ≤ (l.map (fun w => w.2.val)).sum % (p / Nat.sqrt p))
    (hJ2 : (l.map (fun w => w.2.val)).sum % (p / Nat.sqrt p) + 4 ≤ p / Nat.sqrt p) :
    digitMap p ((l.map (fun w => phi p w.1 w.2)).sum) =
      ((((l.map (fun w => w.1.val)).sum : ℕ) : ℤ) -
        (Nat.sqrt p : ℤ) * (((l.map (fun w => w.1.val)).sum / Nat.sqrt p : ℕ) : ℤ) +
        (((l.map (fun w => w.2.val)).sum / (p / Nat.sqrt p) : ℕ) : ℤ) : ZMod p) := by
  let K := Nat.sqrt p
  let L := p / K
  have hcast_all : ∀ l' : List (Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p)),
      (l'.map (fun w => phi p w.1 w.2)).sum =
      ((l'.map (fun w => phiNat p w.1.val w.2.val)).sum : ZMod p) := by
    intro l'
    induction l' with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add]; rw [ih]; rfl
  have hprops_all : ∀ l' : List (Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p)),
      K * (l'.map (fun w => phiNat p w.1.val w.2.val)).sum =
        (l'.map (fun w => w.1.val)).sum * p + (l'.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum ∧
      K * (l'.map (fun w => w.2.val)).sum ≤ (l'.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum ∧
      (l'.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum ≤
        K * (l'.map (fun w => w.2.val)).sum + K * l'.length ∧
      (l'.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum ≤ l'.length * p ∧
      (0 < l'.length → (l'.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum <
        K * ((l'.map (fun w => w.2.val)).sum + l'.length)) ∧
      (0 < l'.length → (l'.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum < l'.length * p) ∧
      (0 < l'.length → (l'.map (fun w => w.2.val)).sum < l'.length * L) := by
    intro l'
    induction l' with
    | nil => simp
    | cons a t ih =>
      obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := ih
      have ha := phiNat_props hp a.1 a.2
      have hdm := Nat.div_add_mod (K * phiNat p a.1.val a.2.val) p
      rw [ha.2.1, mul_comm p] at hdm
      have hmod_lt : K * phiNat p a.1.val a.2.val % p < p := Nat.mod_lt _ (by omega)
      have ha_hi : K * phiNat p a.1.val a.2.val % p < K * a.2.val + K := by
        have := ha.2.2.2; rwa [mul_add, mul_one] at this
      have haj : a.2.val < L := a.2.isLt
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have m1 : K * (phiNat p a.1.val a.2.val + (t.map (fun w => phiNat p w.1.val w.2.val)).sum) =
            K * phiNat p a.1.val a.2.val + K * (t.map (fun w => phiNat p w.1.val w.2.val)).sum :=
          mul_add _ _ _
        have m2 : (a.1.val + (t.map (fun w => w.1.val)).sum) * p =
            a.1.val * p + (t.map (fun w => w.1.val)).sum * p := add_mul _ _ _
        omega
      · have m1 : K * (a.2.val + (t.map (fun w => w.2.val)).sum) =
            K * a.2.val + K * (t.map (fun w => w.2.val)).sum := mul_add _ _ _
        have ha_lo : K * a.2.val ≤ K * phiNat p a.1.val a.2.val % p := ha.2.2.1
        omega
      · have m1 : K * (a.2.val + (t.map (fun w => w.2.val)).sum) + K * (t.length + 1) =
            (K * a.2.val + K) + (K * (t.map (fun w => w.2.val)).sum + K * t.length) := by ring
        omega
      · have m1 : (t.length + 1) * p = p + t.length * p := by ring
        omega
      · intro _
        have m1 : K * (a.2.val + (t.map (fun w => w.2.val)).sum + (t.length + 1)) =
            (K * a.2.val + K) + (K * (t.map (fun w => w.2.val)).sum + K * t.length) := by ring
        omega
      · intro _
        have m1 : (t.length + 1) * p = p + t.length * p := by ring
        omega
      · intro _
        have m1 : (t.length + 1) * L = L + t.length * L := by ring
        cases t with
        | nil => simp; exact haj
        | cons b t' =>
          have htpos : 0 < (b :: t').length := Nat.succ_pos _
          have htlt := h8 htpos
          simp only [List.length_cons] at htlt m1 ⊢
          omega
  have hlpos : 0 < l.length := by
    by_contra h0
    have hl0 : l.length = 0 := by omega
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hl0
    subst hnil
    simp at hJ1
  have hprops := hprops_all l
  have hR_hi : (l.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum <
      K * ((l.map (fun w => w.2.val)).sum + 4) :=
    lt_of_lt_of_le (hprops.2.2.2.2.1 hlpos) (Nat.mul_le_mul_left K (by omega))
  have hR4 : (l.map (fun w => K * phiNat p w.1.val w.2.val % p)).sum < 4 * p :=
    lt_of_lt_of_le (hprops.2.2.2.2.2.1 hlpos) (Nat.mul_le_mul_right p hl)
  have hJlt : (l.map (fun w => w.2.val)).sum < 4 * L :=
    lt_of_lt_of_le (hprops.2.2.2.2.2.2 hlpos) (Nat.mul_le_mul_right L hl)
  exact eval_digit_sum hp _ _ _ _ _ (hcast_all l) hprops.1 hprops.2.1 hR_hi hR4 hQ hJ1 hJ2 hJlt

private lemma int_diff3_cancel (K : ℤ)
    (a0 a1 a2 a3 a12 a13 a23 a123 q0 q1 q2 q3 q12 q13 q23 q123 j0 j1 j2 j3 j12 j13 j23 j123 : ℤ)
    (ha : a123 - a12 - a13 - a23 + a1 + a2 + a3 - a0 = 0)
    (hq : q123 - q12 - q13 - q23 + q1 + q2 + q3 - q0 = 0)
    (hj : j123 - j12 - j13 - j23 + j1 + j2 + j3 - j0 = 0) :
    (a123 - K * q123 + j123) - (a12 - K * q12 + j12) - (a13 - K * q13 + j13) -
      (a23 - K * q23 + j23) + (a1 - K * q1 + j1) + (a2 - K * q2 + j2) +
      (a3 - K * q3 + j3) - (a0 - K * q0 + j0) = 0 := by
  linear_combination ha - K * hq + hj

private lemma digitMap_diff3_zero_of_marginSafe {p : ℕ} [Fact p.Prime] (hp : 100 ≤ p)
    (zq : Fin (Nat.sqrt p) × (Fin 3 → Fin (Nat.sqrt p)))
    (zj : Fin (p / Nat.sqrt p) × (Fin 3 → Fin (p / Nat.sqrt p)))
    (hq : marginSafe (Nat.sqrt p) 4 zq) (hj : marginSafe (p / Nat.sqrt p) 4 zj) :
    let u := phi p zq.1 zj.1
    let h : Fin 3 → ZMod p := fun i => phi p (zq.2 i) (zj.2 i)
    (List.ofFn h).foldr (fun s g x => g (x + s) - g x) (digitMap p) u = 0 := by
  have hp4 : 4 ≤ p := by omega
  obtain ⟨hcq, hq0, hq1, hq2, hq3, hq12, hq13, hq23, hq123⟩ := hq
  obtain ⟨hcj, hj0, hj1, hj2, hj3, hj12, hj13, hj23, hj123⟩ := hj
  let w0 : Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p) := (zq.1, zj.1)
  let w1 : Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p) := (zq.2 0, zj.2 0)
  let w2 : Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p) := (zq.2 1, zj.2 1)
  let w3 : Fin (Nat.sqrt p) × Fin (p / Nat.sqrt p) := (zq.2 2, zj.2 2)
  have e0 := eval_digit_list hp4 [w0] (by simp)
    (by simpa [w0] using hq0.2) (by simpa [w0] using hj0.1) (by simpa [w0] using hj0.2)
  have e1 := eval_digit_list hp4 [w0, w1] (by simp)
    (by simpa [w0, w1] using hq1.2) (by simpa [w0, w1] using hj1.1) (by simpa [w0, w1] using hj1.2)
  have e2 := eval_digit_list hp4 [w0, w2] (by simp)
    (by simpa [w0, w2] using hq2.2) (by simpa [w0, w2] using hj2.1) (by simpa [w0, w2] using hj2.2)
  have e3 := eval_digit_list hp4 [w0, w3] (by simp)
    (by simpa [w0, w3] using hq3.2) (by simpa [w0, w3] using hj3.1) (by simpa [w0, w3] using hj3.2)
  have e12 := eval_digit_list hp4 [w0, w1, w2] (by simp)
    (by simpa [w0, w1, w2, add_assoc] using hq12.2)
    (by simpa [w0, w1, w2, add_assoc] using hj12.1)
    (by simpa [w0, w1, w2, add_assoc] using hj12.2)
  have e13 := eval_digit_list hp4 [w0, w1, w3] (by simp)
    (by simpa [w0, w1, w3, add_assoc] using hq13.2)
    (by simpa [w0, w1, w3, add_assoc] using hj13.1)
    (by simpa [w0, w1, w3, add_assoc] using hj13.2)
  have e23 := eval_digit_list hp4 [w0, w2, w3] (by simp)
    (by simpa [w0, w2, w3, add_assoc] using hq23.2)
    (by simpa [w0, w2, w3, add_assoc] using hj23.1)
    (by simpa [w0, w2, w3, add_assoc] using hj23.2)
  have e123 := eval_digit_list hp4 [w0, w1, w2, w3] (by simp)
    (by simpa [w0, w1, w2, w3, add_assoc] using hq123.2)
    (by simpa [w0, w1, w2, w3, add_assoc] using hj123.1)
    (by simpa [w0, w1, w2, w3, add_assoc] using hj123.2)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc,
    w0, w1, w2, w3] at e0 e1 e2 e3 e12 e13 e23 e123
  dsimp only
  rw [foldr_diff3, e0, e1, e2, e3, e12, e13, e23, e123]
  unfold carry3 at hcq hcj
  have hlin :
      (((zq.1.val + (zq.2 0).val + (zq.2 1).val + (zq.2 2).val : ℕ) : ℤ) -
        ((zq.1.val + (zq.2 0).val + (zq.2 1).val : ℕ) : ℤ) -
        ((zq.1.val + (zq.2 0).val + (zq.2 2).val : ℕ) : ℤ) -
        ((zq.1.val + (zq.2 1).val + (zq.2 2).val : ℕ) : ℤ) +
        ((zq.1.val + (zq.2 0).val : ℕ) : ℤ) +
        ((zq.1.val + (zq.2 1).val : ℕ) : ℤ) +
        ((zq.1.val + (zq.2 2).val : ℕ) : ℤ) -
        (zq.1.val : ℤ)) = 0 := by push_cast; ring
  have hzero := int_diff3_cancel (Nat.sqrt p : ℤ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hlin hcq hcj
  have hcast := congrArg (Int.cast (R := ZMod p)) hzero
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
    Nat.cast_add] using hcast

private def ok1 (p : ℕ) (z : ZMod p × (Fin 3 → ZMod p)) : Prop :=
  (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) (digitMap p) z.1 = 0

private lemma card_ok1_ge {p : ℕ} [Fact p.Prime] (hp : 40000 ≤ p) :
    ((7 / 12 : ℝ) * (Nat.sqrt p : ℝ) ^ 4 - 64 * (Nat.sqrt p : ℝ) ^ 3) *
      ((7 / 12 : ℝ) * ((p / Nat.sqrt p : ℕ) : ℝ) ^ 4 - 64 * ((p / Nat.sqrt p : ℕ) : ℝ) ^ 3) ≤
    ((Finset.univ.filter (ok1 p)).card : ℝ) := by
  let K := Nat.sqrt p
  let L := p / K
  have hK200 : 200 ≤ K := Nat.le_sqrt.mpr (by omega : 200 * 200 ≤ p)
  have hKpos : 0 < K := by omega
  have hL200 : 200 ≤ L := by
    have : K * K ≤ p := Nat.sqrt_le p
    have hKL : K ≤ L := (Nat.le_div_iff_mul_le hKpos).mpr this
    omega
  have hLpos : 0 < L := by omega
  let Sq := Finset.univ.filter (marginSafe K 4)
  let Sj := Finset.univ.filter (marginSafe L 4)
  have hle : Sq.card * Sj.card ≤ (Finset.univ.filter (ok1 p)).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun w : (Fin K × (Fin 3 → Fin K)) × (Fin L × (Fin 3 → Fin L)) =>
        (phi p w.1.1 w.2.1, fun i => phi p (w.1.2 i) (w.2.2 i))) ?_ ?_
    · intro w hw
      simp only [mem_coe, mem_product, Sq, Sj, mem_filter, mem_univ, true_and] at hw ⊢
      exact digitMap_diff3_zero_of_marginSafe (by omega) w.1 w.2 hw.1 hw.2
    · intro w1 _ w2 _ heq
      have hinj := phi_injective (by omega : 4 ≤ p)
      obtain ⟨h0_raw, hi_raw⟩ := Prod.mk.inj heq
      obtain ⟨hq0, hj0⟩ := Prod.mk.inj (hinj h0_raw)
      have hi : ∀ i : Fin 3, w1.1.2 i = w2.1.2 i ∧ w1.2.2 i = w2.2.2 i := fun i =>
        Prod.mk.inj (hinj (congrFun hi_raw i))
      refine Prod.ext (Prod.ext hq0 (funext fun i => (hi i).1))
        (Prod.ext hj0 (funext fun i => (hi i).2))
  have hq_ge : (7 / 12 : ℝ) * (K : ℝ) ^ 4 - 64 * (K : ℝ) ^ 3 ≤ (Sq.card : ℝ) := by
    have := card_marginSafe_ge (b := 4) hKpos
    push_cast at this
    linarith
  have hj_ge : (7 / 12 : ℝ) * (L : ℝ) ^ 4 - 64 * (L : ℝ) ^ 3 ≤ (Sj.card : ℝ) := by
    have := card_marginSafe_ge (b := 4) hLpos
    push_cast at this
    linarith
  have hleR : (Sq.card : ℝ) * (Sj.card : ℝ) ≤ ((Finset.univ.filter (ok1 p)).card : ℝ) := by
    exact_mod_cast hle
  have hK200R : (200 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK200
  have hL200R : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL200
  have h1 : 0 ≤ (7 / 12 : ℝ) * (K : ℝ) ^ 4 - 64 * (K : ℝ) ^ 3 := by
    have hK3 : 0 ≤ (K : ℝ) ^ 3 := by positivity
    nlinarith
  have h2 : 0 ≤ (7 / 12 : ℝ) * (L : ℝ) ^ 4 - 64 * (L : ℝ) ^ 3 := by
    have hL3 : 0 ≤ (L : ℝ) ^ 3 := by positivity
    nlinarith
  exact le_trans (mul_le_mul hq_ge hj_ge h2 (le_trans h1 hq_ge)) hleR

/-! ### Part 3: Tensorization of `success` -/

private def tensorMap (p n : ℕ) (x : Fin n → ZMod p) (i : Fin n) : ZMod p :=
  digitMap p (x i)

private lemma card_ok_tensor {p n : ℕ} [Fact p.Prime] :
    (Finset.univ.filter (fun z : (Fin n → ZMod p) × (Fin 3 → (Fin n → ZMod p)) =>
      (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) (tensorMap p n) z.1 = 0)).card =
    (Finset.univ.filter (ok1 p)).card ^ n := by
  have hiff : ∀ z : (Fin n → ZMod p) × (Fin 3 → (Fin n → ZMod p)),
      ((List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) (tensorMap p n) z.1 = 0) ↔
      (∀ i : Fin n, ok1 p (z.1 i, fun j => z.2 j i)) := by
    intro z
    rw [foldr_diff3, funext_iff]
    refine forall_congr' fun i => ?_
    unfold ok1
    rw [foldr_diff3]
    simp only [tensorMap, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  have hbij :
      (Finset.univ.filter (fun z : (Fin n → ZMod p) × (Fin 3 → (Fin n → ZMod p)) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) (tensorMap p n) z.1 = 0)).card =
      (Fintype.piFinset (fun _ : Fin n => Finset.univ.filter (ok1 p))).card := by
    refine Finset.card_bij
      (fun z _ i => (z.1 i, fun j => z.2 j i)) ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset] at hz ⊢
      exact (hiff z).mp hz
    · intro z1 _ z2 _ heq
      refine Prod.ext (funext fun i => congrArg Prod.fst (congrFun heq i))
        (funext fun j => funext fun i => congrFun (congrArg Prod.snd (congrFun heq i)) j)
    · intro f hf
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hf
      let z0 : (Fin n → ZMod p) × (Fin 3 → (Fin n → ZMod p)) :=
        (fun i => (f i).1, fun j i => (f i).2 j)
      have hz0 : (List.ofFn z0.2).foldr (fun u g x => g (x + u) - g x) (tensorMap p n) z0.1 = 0 :=
        (hiff z0).mpr fun i => by
          have hi := hf i
          exact hi
      refine ⟨z0, mem_filter.mpr ⟨mem_univ _, hz0⟩, ?_⟩
      funext i
      exact Prod.ext rfl rfl
  rw [hbij, Fintype.card_piFinset_const]

/-! ### Part 4: Polynomial restriction space bound on `hit` -/

private lemma card_digitMap_fiber {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p) (y : ZMod p) :
    (Finset.univ.filter (fun t : ZMod p => digitMap p t = y)).card ≤ p / Nat.sqrt p + 1 := by
  let K := Nat.sqrt p
  let L := p / K
  have hKpos : 0 < K := by have : 2 ≤ K := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ p); omega
  have hKlt : K < p := Nat.sqrt_lt_self (by omega : 1 < p)
  by_cases hy : y.val < K
  · set S := Finset.univ.filter (fun t : ZMod p => digitMap p t = y)
    by_cases hne : S.Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      let u0 := (S.image ZMod.val).min' (Finset.image_nonempty.mpr ⟨t0, ht0⟩)
      have hu0_mem : u0 ∈ S.image ZMod.val := Finset.min'_mem _ _
      obtain ⟨s0, hs0, hs0_eq⟩ := Finset.mem_image.mp hu0_mem
      have hK_s0 : K * s0.val / p = y.val := by
        have hs0' : digitMap p s0 = y := (Finset.mem_filter.mp hs0).2
        unfold digitMap at hs0'
        have hlt : K * s0.val / p < p := by
          have : K * s0.val / p < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr
            (Nat.mul_lt_mul_of_pos_left s0.val_lt hKpos)
          omega
        have := congrArg ZMod.val hs0'
        rwa [ZMod.val_natCast_of_lt hlt] at this
      have hsub : S.card ≤ (Finset.Icc u0 (u0 + L)).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ ?_
        · intro t ht
          simp only [mem_coe, mem_Icc] at ht ⊢
          have hlo : u0 ≤ t.val := Finset.min'_le _ _ (Finset.mem_image_of_mem _ ht)
          have hK_t : K * t.val / p = y.val := by
            have ht' : digitMap p t = y := (Finset.mem_filter.mp ht).2
            unfold digitMap at ht'
            have hlt : K * t.val / p < p := by
              have : K * t.val / p < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr
                (Nat.mul_lt_mul_of_pos_left t.val_lt hKpos)
              omega
            have := congrArg ZMod.val ht'
            rwa [ZMod.val_natCast_of_lt hlt] at this
          have hhi : t.val ≤ u0 + L := by
            by_contra hc
            have h1 : K * (L + 1) > p := Nat.lt_mul_div_succ p hKpos
            have h2 : K * s0.val ≥ y.val * p := by
              have := Nat.div_mul_le_self (K * s0.val) p; rw [hK_s0] at this; exact this
            have h3 : K * t.val < (y.val + 1) * p := by
              have := Nat.lt_mul_div_succ (K * t.val) (by omega : 0 < p)
              rw [hK_t] at this; linarith
            have h4 : s0.val + (L + 1) ≤ t.val := by omega
            have h5 : K * s0.val + K * (L + 1) ≤ K * t.val := by
              calc K * s0.val + K * (L + 1) = K * (s0.val + (L + 1)) := by ring
                _ ≤ K * t.val := Nat.mul_le_mul_left K h4
            linarith
          exact ⟨hlo, hhi⟩
        · intro t1 _ t2 _ h; exact ZMod.val_injective p h
      have hIcc : (Finset.Icc u0 (u0 + L)).card = L + 1 := by
        rw [Nat.card_Icc]; exact Nat.add_sub_cancel_left u0 (L + 1)
      exact le_trans hsub (le_of_eq hIcc)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  · have hemp : Finset.univ.filter (fun t : ZMod p => digitMap p t = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ heq
      unfold digitMap at heq
      have hlt : K * t.val / p < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (Nat.mul_lt_mul_of_pos_left t.val_lt hKpos)
      have hltp : K * t.val / p < p := lt_trans hlt hKlt
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hltp] at this
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private def expSet (n D : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (D + 1))).filter (fun e => ∑ i, e i ≤ D)

private lemma card_expSet (n D : ℕ) : (expSet n D).card = Nat.choose (D + n) n := by
  induction n generalizing D with
  | zero =>
    simp [expSet]
  | succ n ih =>
    induction D with
    | zero =>
      have hsub : expSet (n + 1) 0 = {fun _ => 0} := by
        ext e
        simp only [expSet, mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩
          funext i
          have := Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (mem_univ i)
          omega
        · rintro rfl
          simp
      rw [hsub, card_singleton, zero_add, Nat.choose_self]
    | succ d ihd =>
      have hpart :
          expSet (n + 1) (d + 1) =
            (expSet (n + 1) (d + 1)).filter (fun e => e 0 = 0) ∪
            (expSet (n + 1) (d + 1)).filter (fun e => e 0 ≠ 0) := by
        ext e; simp only [mem_union, mem_filter]; tauto
      have hdisj : Disjoint
          ((expSet (n + 1) (d + 1)).filter (fun e => e 0 = 0))
          ((expSet (n + 1) (d + 1)).filter (fun e => e 0 ≠ 0)) := by
        rw [Finset.disjoint_left]; intro e h1 h2; simp only [mem_filter] at h1 h2; exact h2.2 h1.2
      rw [hpart, card_union_of_disjoint hdisj]
      have hc0 : ((expSet (n + 1) (d + 1)).filter (fun e => e 0 = 0)).card =
          (expSet n (d + 1)).card := by
        refine Finset.card_bij (fun e _ i => e i.succ) ?_ ?_ ?_
        · intro e he
          simp only [expSet, mem_filter, Fintype.mem_piFinset, mem_range] at he ⊢
          refine ⟨fun i => he.1.1 i.succ, ?_⟩
          have hs := he.1.2
          rw [Fin.sum_univ_succ, he.2, zero_add] at hs
          exact hs
        · intro e1 he1 e2 he2 heq
          simp only [mem_filter] at he1 he2
          funext i
          refine Fin.cases ?_ (fun j => congrFun heq j) i
          rw [he1.2, he2.2]
        · intro e he
          simp only [expSet, mem_filter, Fintype.mem_piFinset, mem_range] at he ⊢
          refine ⟨Fin.cons 0 e, ⟨⟨fun i => ?_, ?_⟩, rfl⟩, ?_⟩
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp
            · simpa using he.1 j
          · rw [Fin.sum_univ_succ]; simpa using he.2
          · funext i; simp
      have hc1 : ((expSet (n + 1) (d + 1)).filter (fun e => e 0 ≠ 0)).card =
          (expSet (n + 1) d).card := by
        refine Finset.card_bij
          (fun e _ i => Fin.cases (e 0 - 1) (fun j => e j.succ) i) ?_ ?_ ?_
        · intro e he
          simp only [expSet, mem_filter, Fintype.mem_piFinset, mem_range] at he ⊢
          have hs := he.1.2
          rw [Fin.sum_univ_succ] at hs
          have h0pos : 1 ≤ e 0 := Nat.pos_of_ne_zero he.2
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cases_zero]; have := he.1.1 0; omega
            · simp only [Fin.cases_succ]
              have hle := Finset.single_le_sum (fun k _ => Nat.zero_le (e k.succ)) (mem_univ j)
              omega
          · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]; omega
        · intro e1 he1 e2 he2 heq
          simp only [mem_filter] at he1 he2
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h0 := congrFun heq 0; simp only [Fin.cases_zero] at h0; omega
          · have hj := congrFun heq j.succ; simpa using hj
        · intro e he
          simp only [expSet, mem_filter, Fintype.mem_piFinset, mem_range] at he ⊢
          refine ⟨Fin.cons (e 0 + 1) (fun j => e j.succ), ⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero]; have := he.1 0; omega
            · simp only [Fin.cons_succ]; have := he.1 j.succ; omega
          · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
            have hs := he.2; rw [Fin.sum_univ_succ] at hs; omega
          · simp
          · funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp
            · simp
      rw [hc0, hc1, ih (d + 1), ihd]
      have h1 : d + 1 + n = d + n + 1 := by omega
      have h2 : d + 1 + (n + 1) = d + n + 1 + 1 := by omega
      have h3 : d + (n + 1) = d + n + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (d + n + 1) n]

private lemma totalDegree_prod_le {σ R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma card_hit_le_choose {p n : ℕ} [Fact p.Prime] (hp : 4 ≤ p)
    (Q : Fin n → MvPolynomial (Fin n) (ZMod p)) (hQ : ∀ i, (Q i).totalDegree ≤ 2) :
    (Finset.univ.filter (fun x : Fin n → ZMod p =>
      ∀ i, digitMap p (x i) = MvPolynomial.eval x (Q i))).card ≤
      Nat.choose (n * (2 * Nat.sqrt p + (p / Nat.sqrt p) + 2)) n := by
  let K := Nat.sqrt p
  let L := p / K
  have hKpos : 0 < K := by have : 2 ≤ K := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ p); omega
  let E := Finset.univ.filter (fun x : Fin n → ZMod p =>
    ∀ i, digitMap p (x i) = MvPolynomial.eval x (Q i))
  let Y : Finset (ZMod p) := (Finset.range K).image (fun q : ℕ => (q : ZMod p))
  have hY_card : Y.card ≤ K := le_trans Finset.card_image_le (by simp)
  have hY_mem : ∀ t : ZMod p, digitMap p t ∈ Y := by
    intro t
    unfold digitMap Y
    refine Finset.mem_image.mpr ⟨K * t.val / p, Finset.mem_range.mpr ?_, rfl⟩
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left t.val_lt hKpos)
  let F : ZMod p → Finset (ZMod p) := fun y => Finset.univ.filter (fun t => digitMap p t = y)
  have hF_card : ∀ y : ZMod p, (F y).card ≤ L + 1 := fun y => card_digitMap_fiber hp y
  let P : (Fin n → ZMod p) → MvPolynomial (Fin n) (ZMod p) := fun z =>
    ∏ i : Fin n,
      ((∏ y ∈ Y.erase (digitMap p (z i)), (Q i - MvPolynomial.C y)) *
       (∏ u ∈ (F (digitMap p (z i))).erase (z i), (MvPolynomial.X i - MvPolynomial.C u)))
  set D := n * (2 * K + L + 1)
  have hdeg : ∀ z : Fin n → ZMod p, (P z).totalDegree ≤ D := by
    intro z
    calc (P z).totalDegree
        ≤ ∑ i : Fin n,
            ((∏ y ∈ Y.erase (digitMap p (z i)), (Q i - MvPolynomial.C y)) *
             (∏ u ∈ (F (digitMap p (z i))).erase (z i),
               (MvPolynomial.X i - MvPolynomial.C u))).totalDegree := totalDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, (2 * K + L + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hd1 : (∏ y ∈ Y.erase (digitMap p (z i)), (Q i - MvPolynomial.C y)).totalDegree ≤
              2 * K := by
            calc (∏ y ∈ Y.erase (digitMap p (z i)), (Q i - MvPolynomial.C y)).totalDegree
                ≤ ∑ y ∈ Y.erase (digitMap p (z i)), (Q i - MvPolynomial.C y).totalDegree :=
                  totalDegree_prod_le _ _
              _ ≤ ∑ _y ∈ Y.erase (digitMap p (z i)), 2 := by
                  refine Finset.sum_le_sum fun y _ => ?_
                  calc (Q i - MvPolynomial.C y).totalDegree
                      ≤ max (Q i).totalDegree (MvPolynomial.C y).totalDegree :=
                        MvPolynomial.totalDegree_sub _ _
                    _ ≤ 2 := by simp [hQ i]
              _ = (Y.erase (digitMap p (z i))).card * 2 := by simp
              _ ≤ K * 2 := Nat.mul_le_mul_right 2 (le_trans Finset.card_erase_le hY_card)
              _ = 2 * K := mul_comm _ _
          have hd2 : (∏ u ∈ (F (digitMap p (z i))).erase (z i),
              (MvPolynomial.X i - MvPolynomial.C u)).totalDegree ≤ L + 1 := by
            calc (∏ u ∈ (F (digitMap p (z i))).erase (z i),
                    (MvPolynomial.X i - MvPolynomial.C u)).totalDegree
                ≤ ∑ u ∈ (F (digitMap p (z i))).erase (z i),
                    (MvPolynomial.X i - MvPolynomial.C u).totalDegree := totalDegree_prod_le _ _
              _ ≤ ∑ _u ∈ (F (digitMap p (z i))).erase (z i), 1 := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  calc (MvPolynomial.X i - MvPolynomial.C u).totalDegree
                      ≤ max (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree
                          (MvPolynomial.C u).totalDegree := MvPolynomial.totalDegree_sub _ _
                    _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]
              _ = ((F (digitMap p (z i))).erase (z i)).card := by simp
              _ ≤ L + 1 := le_trans Finset.card_erase_le (hF_card _)
          have hmul := MvPolynomial.totalDegree_mul
            (∏ y ∈ Y.erase (digitMap p (z i)), (Q i - MvPolynomial.C y))
            (∏ u ∈ (F (digitMap p (z i))).erase (z i), (MvPolynomial.X i - MvPolynomial.C u))
          omega
      _ = D := by simp [D]
  have heval_self : ∀ z ∈ E, MvPolynomial.eval z (P z) ≠ 0 := by
    intro z hz
    simp only [E, mem_filter, mem_univ, true_and] at hz
    simp only [P, map_prod, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ ?_
    · refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
      rw [← hz i]
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
    · refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm
  have heval_ne : ∀ z ∈ E, ∀ x ∈ E, x ≠ z → MvPolynomial.eval x (P z) = 0 := by
    intro z _ x hx hxz
    simp only [E, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ z i := by
      by_contra hc; exact hxz (funext fun i => not_not.mp fun h => hc ⟨i, h⟩)
    simp only [P, map_prod, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.prod_eq_zero (mem_univ i) ?_
    by_cases hf : digitMap p (x i) = digitMap p (z i)
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := x i) ?_ (sub_self _))
      exact Finset.mem_erase.mpr ⟨hi, by simp [F, hf]⟩
    · refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := digitMap p (x i)) ?_ ?_) _
      · exact Finset.mem_erase.mpr ⟨hf, hY_mem (x i)⟩
      · rw [← hx i, sub_self]
  let mon : (Fin n → ℕ) → MvPolynomial (Fin n) (ZMod p) := fun e =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (1 : ZMod p)
  let S : Finset (MvPolynomial (Fin n) (ZMod p)) := (expSet n D).image mon
  let W : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)) :=
    Submodule.span (ZMod p) (S : Set (MvPolynomial (Fin n) (ZMod p)))
  have : Module.Finite (ZMod p) W := Module.Finite.span_of_finite (ZMod p) S.finite_toSet
  have hmemW : ∀ z : Fin n → ZMod p, P z ∈ W := by
    intro z
    rw [(P z).as_sum]
    refine Submodule.sum_mem W fun d hd => ?_
    have hsum : ∑ i : Fin n, d i ≤ D := by
      have h1 : d.sum (fun _ k => k) ≤ (P z).totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd
      have h2 : d.sum (fun _ k => k) = ∑ i : Fin n, d i := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have h3 := hdeg z
      omega
    have hexp : (fun i => d i) ∈ expSet n D := by
      simp only [expSet, mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun i => ?_, hsum⟩
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ i)
      omega
    have hmon_eq : MvPolynomial.monomial d ((P z).coeff d) =
        ((P z).coeff d) • mon (fun i => d i) := by
      simp only [mon, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      congr 1
      ext i
      simp
    rw [hmon_eq]
    exact Submodule.smul_mem W _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem mon hexp)))
  let v : E → W := fun z => ⟨P z.1, hmemW z.1⟩
  have hli : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc w
    have h0 : MvPolynomial.eval w.1 (∑ z : E, c z • P z.1) = 0 := by
      have hval : (∑ z : E, c z • P z.1) = 0 := by
        have := congrArg Subtype.val hc
        simpa [v] using this
      rw [hval, map_zero]
    rw [map_sum] at h0
    have hterm : ∑ z : E, MvPolynomial.eval w.1 (c z • P z.1) =
        c w * MvPolynomial.eval w.1 (P w.1) := by
      rw [Finset.sum_eq_single w]
      · simp [Algebra.smul_def]
      · intro z _ hzw
        have hne : w.1 ≠ z.1 := fun h => hzw (Subtype.ext h.symm)
        simp [Algebra.smul_def, heval_ne z.1 z.2 w.1 w.2 hne]
      · intro h; exact absurd (mem_univ w) h
    rw [hterm] at h0
    exact (mul_eq_zero.mp h0).resolve_right (heval_self w.1 w.2)
  have hcard1 : Fintype.card E ≤ Module.finrank (ZMod p) W := hli.fintype_card_le_finrank
  have hcard2 : Module.finrank (ZMod p) W ≤ S.card := by
    simpa [W] using finrank_span_le_card (R := ZMod p) (S : Set (MvPolynomial (Fin n) (ZMod p)))
  have hfin : E.card ≤ (expSet n D).card := by
    have hS : S.card ≤ (expSet n D).card := Finset.card_image_le
    have h12 := le_trans hcard1 (le_trans hcard2 hS)
    simpa only [Fintype.card_coe] using h12
  have hDn : D + n = n * (2 * K + L + 2) := by ring
  rw [card_expSet, hDn] at hfin
  exact hfin

/-! ### Part 5: Elementary real bounds and final asymptotic assembly -/

private lemma choose_le_exp_pow (m n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (n * m) n : ℝ) ≤ (Real.exp 1 * (m : ℝ)) ^ n := by
  have hdesc : ∀ k a : ℕ, (Nat.descFactorial a k : ℝ) ≤ (a : ℝ) ^ k := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      have h1 : ((a - k : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a k
      rw [mul_comm ((a : ℝ) ^ k) (a : ℝ)]
      exact mul_le_mul h1 ih (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfac : (Nat.choose (n * m) n : ℝ) * (n.factorial : ℝ) ≤ ((n * m : ℕ) : ℝ) ^ n := by
    have h : Nat.choose (n * m) n * n.factorial = Nat.descFactorial (n * m) n := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (n * m) n).symm
    have hR : (Nat.choose (n * m) n : ℝ) * (n.factorial : ℝ) =
        (Nat.descFactorial (n * m) n : ℝ) := by
      exact_mod_cast h
    rw [hR]
    exact hdesc n (n * m)
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact le_trans hle h
  have hexp_pow : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 : (Nat.choose (n * m) n : ℝ) ≤ ((n : ℝ) ^ n / (n.factorial : ℝ)) * (m : ℝ) ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]
    calc (Nat.choose (n * m) n : ℝ) * (n.factorial : ℝ)
        ≤ ((n * m : ℕ) : ℝ) ^ n := hfac
      _ = (n : ℝ) ^ n * (m : ℝ) ^ n := by push_cast; rw [mul_pow]
  calc (Nat.choose (n * m) n : ℝ)
      ≤ ((n : ℝ) ^ n / (n.factorial : ℝ)) * (m : ℝ) ^ n := h1
    _ ≤ (Real.exp 1) ^ n * (m : ℝ) ^ n := by
        rw [← hexp_pow]
        exact mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 1 * (m : ℝ)) ^ n := by rw [mul_pow]

end

end U4DigitAux

theorem Conjectures.BenGreen.U4Digit : (by
  classical
  exact
    ∀ A : ℝ, 0 < A → A < 1 / (4 * Real.log (12 / 7)) →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ c : ℝ, 0 < c →
    let success := fun (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p) =>
      let V := Fin n → ZMod p
      let ok := fun z : V × (Fin 3 → V) =>
        (List.ofFn z.2).foldr (fun u g x => g (x+u) - g x) a z.1 = 0
      ((Finset.univ.filter ok).card : ℝ) / (p : ℝ)^(4*n)
    let hit := fun (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p)
        (Q : Fin m → MvPolynomial (Fin n) (ZMod p)) =>
      ((Finset.univ.filter (fun x => ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) / (p : ℝ)^n
    ∃ (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p),
      ∀ Q : Fin m → MvPolynomial (Fin n) (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) →
        hit n m a Q < c * (success n m a)^(A * Real.log p)) := by
  classical
  intro A hA_pos hA_lt
  have hlog127 : 0 < Real.log (12 / 7 : ℝ) := Real.log_pos (by norm_num)
  have hα_lt : 2 * A * Real.log (12 / 7 : ℝ) < 1 / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (12 / 7 : ℝ))).mp hA_lt
    linarith
  set ε : ℝ := (1 / 2 - 2 * A * Real.log (12 / 7 : ℝ)) / (4 * A) with hε_def
  have hε_pos : 0 < ε := by positivity
  set s : ℝ := (7 / 12 : ℝ) * Real.exp (-ε) with hs_def
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 7 / 12 := by
    have h1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hs_def]; nlinarith
  set s' : ℝ := (7 / 12 + s) / 2 with hs'_def
  have hs_lt_s' : s < s' := by rw [hs'_def]; linarith
  have hs'_lt : s' < 7 / 12 := by rw [hs'_def]; linarith
  have hs'_pos : 0 < s' := by rw [hs'_def]; linarith
  have hlog_inv_s : 2 * A * Real.log (1 / s) = 2 * A * Real.log (12 / 7 : ℝ) + 2 * A * ε := by
    have h1 : 1 / s = (12 / 7 : ℝ) * Real.exp ε := by
      rw [hs_def, one_div, mul_inv, Real.exp_neg, inv_inv]
      norm_num
    rw [h1, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  set γ : ℝ := 1 / 2 - 2 * A * Real.log (1 / s) with hγ_def
  have hγ_pos : 0 < γ := by
    have h2 : 2 * A * ε = (1 / 2 - 2 * A * Real.log (12 / 7 : ℝ)) / 2 := by
      rw [hε_def]; field_simp; ring
    rw [hγ_def]; linarith
  set K1 : ℕ := max 200 (⌈64 / (7 / 12 - s')⌉₊ + 1)
  have hgap_pos : 0 < 1 - (s / s') ^ 2 := by
    have h1 : s / s' < 1 := (div_lt_one hs'_pos).mpr hs_lt_s'
    have h2 : 0 ≤ s / s' := div_nonneg hs_pos.le hs'_pos.le
    nlinarith
  set K2 : ℕ := ⌈4 / (1 - (s / s') ^ 2)⌉₊ + 1
  set K0 : ℕ := max K1 K2
  set P1 : ℕ := ⌈Real.exp (Real.log 24 / γ)⌉₊ + 1
  refine ⟨max (K0 * K0) (max P1 40000), ?_⟩
  intro p hp hp_ge c hc
  have hp40k : 40000 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  have hp4 : 4 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let K := Nat.sqrt p
  let L := p / K
  have hK_ge_K0 : K0 ≤ K := Nat.le_sqrt.mpr (le_trans (le_max_left _ _) hp_ge)
  have hK_ge_200 : 200 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_ge_K0
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge_K : K ≤ L := by
    have : K * K ≤ p := Nat.sqrt_le p
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_fac : s' ≤ (7 / 12 : ℝ) - 64 / (K : ℝ) := by
    have h1 : 64 / (7 / 12 - s') ≤ (K : ℝ) := by
      have hK1 : ⌈64 / (7 / 12 - s')⌉₊ ≤ K :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) hK_ge_K0))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hK1)
    have h2 : 64 / (K : ℝ) ≤ 7 / 12 - s' := by
      rw [div_le_iff₀ hK_posR]
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 7 / 12 - s')).mp h1
      linarith
    linarith
  have hL_fac : s' ≤ (7 / 12 : ℝ) - 64 / (L : ℝ) := by
    have h1 : 64 / (L : ℝ) ≤ 64 / (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hK_posR (by exact_mod_cast hL_ge_K)
    linarith
  have hKL_ratio : (s / s') ^ 2 ≤ ((K : ℝ) * (L : ℝ) / (p : ℝ)) ^ 4 := by
    have hKL_ge : (p : ℝ) - (K : ℝ) ≤ (K : ℝ) * (L : ℝ) := by
      have h1 : p < K * (L + 1) := Nat.lt_mul_div_succ p (by omega)
      have h2 : (p : ℝ) ≤ (K : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast le_of_lt h1
      linarith
    have h1_sub : 1 - 1 / (K : ℝ) ≤ (K : ℝ) * (L : ℝ) / (p : ℝ) := by
      have hK_le_p : (K : ℝ) ^ 2 ≤ (p : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le p
      have hKp : (K : ℝ) / (p : ℝ) ≤ 1 / (K : ℝ) := by
        rw [div_le_div_iff₀ hp_pos hK_posR]
        linarith
      have : 1 - (K : ℝ) / (p : ℝ) ≤ (K : ℝ) * (L : ℝ) / (p : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, one_le_div hp_pos]
        linarith
      linarith
    have hpow4 : 1 - 4 / (K : ℝ) ≤ (1 - 1 / (K : ℝ)) ^ 4 := by
      have hdiff : (1 - 1 / (K : ℝ)) ^ 4 - (1 - 4 / (K : ℝ)) =
          (1 / (K : ℝ)) ^ 2 * (2 + (2 - 1 / (K : ℝ)) ^ 2) := by ring
      have hnn : 0 ≤ (1 / (K : ℝ)) ^ 2 * (2 + (2 - 1 / (K : ℝ)) ^ 2) := by positivity
      linarith
    have hK2_le : 4 / (K : ℝ) ≤ 1 - (s / s') ^ 2 := by
      have h1 : 4 / (1 - (s / s') ^ 2) ≤ (K : ℝ) := by
        have hK2 : ⌈4 / (1 - (s / s') ^ 2)⌉₊ ≤ K :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hK_ge_K0)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hK2)
      rw [div_le_iff₀ hK_posR]
      have := (div_le_iff₀ hgap_pos).mp h1
      linarith
    have hnonneg : 0 ≤ 1 - 1 / (K : ℝ) := by
      have : 1 / (K : ℝ) ≤ 1 := by
        rw [div_le_one hK_posR]; exact_mod_cast (by omega : 1 ≤ K)
      linarith
    have hpow_mono : (1 - 1 / (K : ℝ)) ^ 4 ≤ ((K : ℝ) * (L : ℝ) / (p : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hnonneg h1_sub 4
    linarith
  have hsuc1 : s ^ 2 ≤ ((Finset.univ.filter (U4DigitAux.ok1 p)).card : ℝ) / (p : ℝ) ^ 4 := by
    have hcard := U4DigitAux.card_ok1_ge (p := p) hp40k
    have hK4 : s' * (K : ℝ) ^ 4 ≤ (7 / 12 : ℝ) * (K : ℝ) ^ 4 - 64 * (K : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hK_fac (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 4)
      have hsim : (64 / (K : ℝ)) * (K : ℝ) ^ 4 = 64 * (K : ℝ) ^ 3 := by field_simp
      linarith
    have hL4 : s' * (L : ℝ) ^ 4 ≤ (7 / 12 : ℝ) * (L : ℝ) ^ 4 - 64 * (L : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hL_fac (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 4)
      have hsim : (64 / (L : ℝ)) * (L : ℝ) ^ 4 = 64 * (L : ℝ) ^ 3 := by field_simp
      linarith
    have hprod : (s' * (K : ℝ) ^ 4) * (s' * (L : ℝ) ^ 4) ≤
        ((Finset.univ.filter (U4DigitAux.ok1 p)).card : ℝ) :=
      le_trans (mul_le_mul hK4 hL4 (by positivity) (by linarith [mul_pos hs'_pos (pow_pos hK_posR 4)]))
        hcard
    have hdiv : s' ^ 2 * ((K : ℝ) * (L : ℝ) / (p : ℝ)) ^ 4 ≤
        ((Finset.univ.filter (U4DigitAux.ok1 p)).card : ℝ) / (p : ℝ) ^ 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 4)]
      have hlhs : s' ^ 2 * ((K : ℝ) * (L : ℝ) / (p : ℝ)) ^ 4 * (p : ℝ) ^ 4 =
          (s' * (K : ℝ) ^ 4) * (s' * (L : ℝ) ^ 4) := by field_simp
      linarith
    have hss' : s ^ 2 = s' ^ 2 * (s / s') ^ 2 := by field_simp
    rw [hss']
    exact le_trans (mul_le_mul_of_nonneg_left hKL_ratio (by positivity)) hdiv
  have hbase_hit : Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ) / (p : ℝ) ≤ 12 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hK_le : (K : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le p
    have hsqrt_ge : (200 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hp40k
    have hL_le : (L : ℝ) ≤ Real.sqrt (p : ℝ) + 2 := by
      have hK_gt : Real.sqrt (p : ℝ) - 1 < (K : ℝ) := by
        have hlt : p < (K + 1) * (K + 1) := Nat.lt_succ_sqrt p
        have hltR : (p : ℝ) < ((K : ℝ) + 1) ^ 2 := by
          rw [sq]; exact_mod_cast hlt
        have hsq : Real.sqrt (p : ℝ) < (K : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity)]; exact hltR
        linarith
      have hKL_le : (K : ℝ) * (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.mul_div_le p K
      have hsq_eq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      have h1 : (Real.sqrt (p : ℝ) - 1) * (L : ℝ) ≤ (K : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right hK_gt.le (Nat.cast_nonneg L)
      have h2 : (p : ℝ) ≤ (Real.sqrt (p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 2) := by
        have hdiff : (Real.sqrt (p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 2) -
            Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) - 2 := by ring
        linarith
      exact le_of_mul_le_mul_left (le_trans (le_trans h1 hKL_le) h2) (by linarith)
    have hsum_le : ((2 * K + L + 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt (p : ℝ) := by
      push_cast; linarith
    have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hnum : Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ) ≤ 12 * Real.sqrt (p : ℝ) := by
      calc Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ)
          ≤ 3 * (4 * Real.sqrt (p : ℝ)) :=
            mul_le_mul hexp_lt.le hsum_le (Nat.cast_nonneg _) (by norm_num)
        _ = 12 * Real.sqrt (p : ℝ) := by ring
    have hrpow : Real.sqrt (p : ℝ) / (p : ℝ) = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hp_pos.le]
      have h1 : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      have hpos : (0 : ℝ) < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      rw [div_eq_iff hp_pos.ne']
      calc (p : ℝ) ^ (1 / 2 : ℝ) = ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp
        _ = ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (p : ℝ) := by rw [h1]
    calc Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ) / (p : ℝ)
        ≤ 12 * Real.sqrt (p : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hnum hp_pos.le
      _ = 12 * (Real.sqrt (p : ℝ) / (p : ℝ)) := by ring
      _ = 12 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow]
  have hgap_base : 12 * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (1 / 2 : ℝ) * (s ^ 2) ^ (A * Real.log (p : ℝ)) := by
    have hspow : (s ^ 2) ^ (A * Real.log (p : ℝ)) =
        (p : ℝ) ^ (-(2 * A * Real.log (1 / s))) := by
      have hs2_pos : 0 < s ^ 2 := by positivity
      rw [Real.rpow_def_of_pos hs2_pos, Real.rpow_def_of_pos hp_pos]
      congr 1
      have hlog_s2 : Real.log (s ^ 2) = -(2 * Real.log (1 / s)) := by
        rw [Real.log_pow, one_div, Real.log_inv]; ring
      rw [hlog_s2]; ring
    rw [hspow]
    have h24 : (24 : ℝ) ≤ (p : ℝ) ^ γ := by
      have hpP1 : (P1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge
      have hexp_le : Real.exp (Real.log 24 / γ) ≤ (p : ℝ) := by
        have h1 : Real.exp (Real.log 24 / γ) ≤ (⌈Real.exp (Real.log 24 / γ)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈Real.exp (Real.log 24 / γ)⌉₊ : ℝ) ≤ (P1 : ℝ) := by
          exact_mod_cast Nat.le_succ _
        linarith
      have hlog_le : Real.log 24 / γ ≤ Real.log (p : ℝ) := by
        rw [← Real.log_exp (Real.log 24 / γ)]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hmul : Real.log 24 ≤ Real.log (p : ℝ) * γ := by
        have := (div_le_iff₀ hγ_pos).mp hlog_le
        linarith
      rw [Real.rpow_def_of_pos hp_pos]
      calc (24 : ℝ) = Real.exp (Real.log 24) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (Real.log (p : ℝ) * γ) := Real.exp_le_exp.mpr hmul
    have hmul_rpow : (p : ℝ) ^ γ * (p : ℝ) ^ (-(1 / 2 : ℝ)) =
        (p : ℝ) ^ (-(2 * A * Real.log (1 / s))) := by
      rw [← Real.rpow_add hp_pos]
      congr 1
      rw [hγ_def]; ring
    have hpos_rpow : (0 : ℝ) < (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have h24' := mul_le_mul_of_nonneg_right h24 hpos_rpow.le
    rw [hmul_rpow] at h24'
    linarith
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
  let n := max n0 1
  have hn1 : 1 ≤ n := le_max_right n0 1
  have hhalf_lt : (1 / 2 : ℝ) ^ n < c := by
    have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left n0 1)
    exact lt_of_le_of_lt hle hn0
  refine ⟨n, n, U4DigitAux.tensorMap p n, ?_⟩
  intro Q hQ
  dsimp only
  have hhit_le :
      ((Finset.univ.filter (fun x : Fin n → ZMod p =>
          ∀ i, U4DigitAux.tensorMap p n x i = MvPolynomial.eval x (Q i))).card : ℝ) / (p : ℝ) ^ n ≤
        (Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ) / (p : ℝ)) ^ n := by
    have hc_le := U4DigitAux.card_hit_le_choose hp4 Q hQ
    have hR : ((Finset.univ.filter (fun x : Fin n → ZMod p =>
        ∀ i, U4DigitAux.tensorMap p n x i = MvPolynomial.eval x (Q i))).card : ℝ) ≤
        (Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ)) ^ n := by
      refine le_trans (by exact_mod_cast hc_le) (U4DigitAux.choose_le_exp_pow (2 * K + L + 2) n hn1)
    rw [div_pow]
    exact div_le_div_of_nonneg_right hR (by positivity)
  have hsuc_eq :
      ((Finset.univ.filter (fun z : (Fin n → ZMod p) × (Fin 3 → (Fin n → ZMod p)) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) (U4DigitAux.tensorMap p n) z.1 = 0)).card : ℝ) /
        (p : ℝ) ^ (4 * n) =
      (((Finset.univ.filter (U4DigitAux.ok1 p)).card : ℝ) / (p : ℝ) ^ 4) ^ n := by
    rw [U4DigitAux.card_ok_tensor, Nat.cast_pow, div_pow, ← pow_mul]
  have hsuc_ge :
      ((s ^ 2) ^ (A * Real.log (p : ℝ))) ^ n ≤
        (((Finset.univ.filter (fun z : (Fin n → ZMod p) × (Fin 3 → (Fin n → ZMod p)) =>
          (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x)
            (U4DigitAux.tensorMap p n) z.1 = 0)).card : ℝ) / (p : ℝ) ^ (4 * n)) ^
          (A * Real.log (p : ℝ)) := by
    rw [hsuc_eq]
    have hexp_pos : 0 ≤ A * Real.log (p : ℝ) := by
      have : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm (A * Real.log (p : ℝ)) (n : ℝ),
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) hsuc1 n) hexp_pos
  have hcomb :
      (Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ) / (p : ℝ)) ^ n ≤
        (1 / 2 : ℝ) ^ n * ((s ^ 2) ^ (A * Real.log (p : ℝ))) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_trans hbase_hit hgap_base) n
  have hpos_rhs : 0 < ((s ^ 2) ^ (A * Real.log (p : ℝ))) ^ n :=
    pow_pos (Real.rpow_pos_of_pos (by positivity) _) n
  calc ((Finset.univ.filter (fun x : Fin n → ZMod p =>
          ∀ i, U4DigitAux.tensorMap p n x i = MvPolynomial.eval x (Q i))).card : ℝ) / (p : ℝ) ^ n
      ≤ (Real.exp 1 * ((2 * K + L + 2 : ℕ) : ℝ) / (p : ℝ)) ^ n := hhit_le
    _ ≤ (1 / 2 : ℝ) ^ n * ((s ^ 2) ^ (A * Real.log (p : ℝ))) ^ n := hcomb
    _ < c * ((s ^ 2) ^ (A * Real.log (p : ℝ))) ^ n := mul_lt_mul_of_pos_right hhalf_lt hpos_rhs
    _ ≤ c * (((Finset.univ.filter (fun z : (Fin n → ZMod p) × (Fin 3 → (Fin n → ZMod p)) =>
          (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x)
            (U4DigitAux.tensorMap p n) z.1 = 0)).card : ℝ) / (p : ℝ) ^ (4 * n)) ^
          (A * Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hsuc_ge hc.le
