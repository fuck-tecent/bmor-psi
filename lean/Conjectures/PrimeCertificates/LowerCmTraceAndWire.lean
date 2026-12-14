import Mathlib

-- Independent proof of the Prime Certificates desk's CM trace and wire bounds.
-- The encoding, Hasse window and signed-chain cost model follow the frozen task
-- L-prime-certificates-lower-cm-trace-and-wire.

namespace CmTrace
open Finset

private lemma chain_length {q : ℕ} {v : List ℤ} (hc : v.head? = some 1 ∧ (q : ℤ) ∈ v ∧
    ∀ (i : ℕ) (z : ℤ), 0 < i → v[i]? = some z →
      ∃ x ∈ v.take i, ∃ y ∈ v.take i, z = x+y ∨ z = x-y) :
    q.size ≤ v.length := by
  have h : ∀ (i : ℕ) (z : ℤ), v[i]? = some z → z.natAbs ≤ 2 ^ i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro z hz
      cases i with
      | zero =>
        rw [← List.head?_eq_getElem?, hc.1] at hz
        cases hz
        simp
      | succ i =>
        have bound : ∀ x ∈ v.take (i + 1), x.natAbs ≤ 2 ^ i := by
          intro x hx
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
          rw [List.getElem?_take] at hj
          split at hj
          · rename_i hj'
            exact (ih j hj' x hj).trans (Nat.pow_le_pow_right (by decide) (by omega))
          · contradiction
        obtain ⟨x, hx, y, hy, rfl | rfl⟩ := hc.2.2 _ _ (by omega) hz
        · rw [pow_succ, Nat.mul_two]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (bound _ hx) (bound _ hy))
        · rw [pow_succ, Nat.mul_two]
          exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (bound _ hx) (bound _ hy))
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc.2.1
  have hq : q ≤ 2 ^ i := by simpa using h i _ hi
  have hi' := (List.getElem?_eq_some_iff.mp hi).choose
  exact (Nat.size_le_size hq).trans (by rw [Nat.size_pow]; exact hi')

private lemma path_bounds (b : ℕ) (xs : List ℕ)
    (h : ∀ e ∈ (b :: xs).zip xs, 64 < e.1 ∧ e.1 / 2 + 2 ≤ e.2 ∧ e.2 < e.1) :
    xs.length ≤ b ∧ ∀ i < xs.length,
      ((b :: xs)[i]?).getD 0 ≤ b ∧ 0 < (xs[i]?).getD 0 := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.zip_cons_cons] at h
    have hh := h (b, x) (by simp)
    change 64 < b ∧ b / 2 + 2 ≤ x ∧ x < b at hh
    obtain ⟨hl, he⟩ := ih x (fun e he => h e (List.mem_cons_of_mem _ he))
    constructor
    · rw [List.length_cons]; omega
    intro i hi
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.getD_some]; omega
    | succ i =>
      rw [List.length_cons] at hi
      have ht := he i (by omega)
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ⟨ht.1.trans hh.2.2.le, ht.2⟩

private lemma edge_sum (b : ℕ) (xs : List ℕ) (k : ℕ) :
    (((b :: xs).zip xs).map (fun e => e.1 * (e.2 - 1 + k))).sum =
      ∑ i ∈ range xs.length, ((b :: xs)[i]?).getD 0 * ((xs[i]?).getD 0 - 1 + k) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih x,
      List.length_cons, sum_range_succ', Nat.add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private lemma bits_le_dec (n : ℕ) : n.size ≤ 8 * (Nat.log 10 n + 1) := by
  apply Nat.size_le.mpr
  rw [pow_mul]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 10) n).trans_le
    (Nat.pow_le_pow_left (by decide) _)

private lemma decimal_bounds {b N q s : ℕ} {t : ℤ} (hN : N.size ≤ b) (hq : 0 < q.size)
    (ht : t ^ 2 ≤ 4 * (N : ℤ)) (hs : (N : ℤ) + 1 - t = (s : ℤ) * (q : ℤ)) :
    ∀ n : ℕ, n ≤ N ∨ n = t.natAbs ∨ n = s → Nat.log 10 n + 1 ≤ b + 2 := by
  have hN' := Nat.size_le.mp hN
  have hq' := Nat.size_pos.mp hq
  have hab : t.natAbs ≤ N + 1 := by
    have hsq : (t.natAbs : ℤ) ^ 2 ≤ 4 * (N : ℤ) := by rw [Int.natAbs_sq]; exact ht
    have hb : (t.natAbs : ℤ) ≤ N + 1 := by
      nlinarith only [hsq, sq_nonneg ((N : ℤ) - 1), Int.natCast_nonneg N]
    omega
  have hs' : (s : ℤ) ≤ (s : ℤ) * (q : ℤ) :=
    le_mul_of_one_le_right (by positivity) (by omega)
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
  apply Nat.log_lt_of_lt_pow hn0
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (show 2 ≤ 10 by decide) (b+2))
  rw [pow_add]
  omega

end CmTrace

open CmTrace Finset

theorem Conjectures.PrimeCertificates.LowerCmTraceAndWire : (by
  classical
  exact
    let edges := fun (b : ℕ) (xs : List ℕ) => (b::xs).zip xs
    let path := fun (b : ℕ) (xs : List ℕ) =>
      ((b::xs).getLast?.getD b) ≤ 64 ∧
      ∀ e ∈ edges b xs, 64 < e.1 ∧ e.1 / 2 + 2 ≤ e.2 ∧ e.2 < e.1
    let bill := fun (b : ℕ) (xs : List ℕ) (k : ℕ) =>
      ((edges b xs).map (fun e => e.1 * (e.2 - 1 + k))).sum
    let budget := fun b : ℕ => 8 * (3 + b * (6 * (b + 2) + 20))
    let chain := fun (q : ℕ) (v : List ℤ) => v.head? = some 1 ∧ (q : ℤ) ∈ v ∧
      ∀ (i : ℕ) (z : ℤ), 0 < i → v[i]? = some z →
        ∃ x ∈ v.take i, ∃ y ∈ v.take i, z = x+y ∨ z = x-y
    let dec := fun n : ℕ => Nat.log 10 n + 1
    ∀ (b : ℕ) (xs : List ℕ), path b xs →
      ∀ (N q a x y s : ℕ → ℕ) (t : ℕ → ℤ) (gen ver : ℕ → List ℤ),
        let I := Finset.range xs.length
        let row := fun i => 8*(14 + dec (N i) + dec (t i).natAbs +
          (if t i < 0 then 1 else 0) + dec (s i) + dec (a i) + dec (x i) + dec (y i))
        let wire := 8*(3+2*(xs.length-1)) + I.sum row
        (∀ i ∈ I, (N i).size = ((b::xs)[i]?).getD 0 ∧ (q i).size = (xs[i]?).getD 0 ∧
          (t i)^2 ≤ 4*(N i : ℤ) ∧ 0 < s i ∧
          (N i : ℤ)+1-t i = (s i : ℤ)*(q i : ℤ) ∧
          a i < N i ∧ x i < N i ∧ y i < N i ∧ chain (q i) (gen i) ∧ chain (q i) (ver i)) →
        wire ≤ budget b ∧
        bill b xs 0 ≤ I.sum (fun i => (N i).size*((ver i).length-1)) ∧
        bill b xs 1 ≤ wire + I.sum (fun i => (N i).size*((gen i).length-1))) := by
  intro edges path bill budget chain dec b xs hp N q a x y s t gen ver I row wire h
  obtain ⟨hlen, hwidth⟩ := path_bounds b xs hp.2
  have row_bounds : ∀ i ∈ I, (N i).size ≤ row i ∧ row i ≤ 8 * (6 * (b + 2) + 15) := by
    intro i hi
    obtain ⟨hN, hq, ht, _, hs, ha, hx, hy, _, _⟩ := h i hi
    obtain ⟨hu, hj⟩ := hwidth i (mem_range.mp hi)
    have hd := decimal_bounds (hN.le.trans hu) (hj.trans_eq hq.symm) ht hs
    have h₁ := hd (N i) (Or.inl le_rfl)
    have h₂ := hd (t i).natAbs (Or.inr (Or.inl rfl))
    have h₃ := hd (s i) (Or.inr (Or.inr rfl))
    have h₄ := hd (a i) (Or.inl ha.le)
    have h₅ := hd (x i) (Or.inl hx.le)
    have h₆ := hd (y i) (Or.inl hy.le)
    have hbits := bits_le_dec (N i)
    dsimp only [row, dec]
    split <;> omega
  have hsum (k : ℕ) : bill b xs k = ∑ i ∈ I, (N i).size * ((q i).size - 1 + k) := by
    dsimp only [bill, edges]
    rw [edge_sum]
    exact sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2.1]
  refine ⟨?_, ?_, ?_⟩
  · have hr : I.sum row ≤ xs.length * (8 * (6 * (b + 2) + 15)) := by
      refine (sum_le_sum (s := I) (fun i hi => (row_bounds i hi).2)).trans_eq ?_
      simp [I]
    have hm := Nat.mul_le_mul_right (6 * (b + 2) + 20) hlen
    dsimp only [wire, budget]
    have hsub : xs.length - 1 ≤ xs.length := Nat.sub_le _ _
    linarith only [hr, hm, hsub, Nat.zero_le xs.length]
  · rw [hsum]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have hv : (q i).size ≤ (ver i).length := chain_length (h i hi).2.2.2.2.2.2.2.2.2
    omega
  · rw [hsum]
    have hr : ∑ i ∈ I, (N i).size ≤ wire := by
      exact (sum_le_sum fun i hi => (row_bounds i hi).1).trans (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.add_le_add_right hr _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hg : (q i).size ≤ (gen i).length := chain_length (h i hi).2.2.2.2.2.2.2.2.1
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hg _)) _
