import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Pack
open Finset OC OC.Grid

namespace Wedge717.Pack

theorem code_spec (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    code b f n = ∑ j ∈ range n, f j * b^j := by
  induction n with
  | zero => simp [code]
  | succ n ih => rw [code, ih, sum_range_succ]

private theorem digit {ι : Type*} (s : Finset ι) (a t : ι → ℕ)
    {b n : ℕ} (hn : 0 < n) (hb : ∑ i ∈ s, a i < b) :
    (∑ i ∈ s, if t i = n then a i else 0) =
    ((∑ i ∈ s, a i * b^(t i)) / b^n) % b := by
  let x := fun i => if t i < n then a i * b^(t i) else 0
  let y := fun i => if t i = n then a i else 0
  let z := fun i => if n < t i then a i * b^(t i - (n+1)) else 0
  have bp : 0 < b := Nat.zero_lt_of_lt hb
  have eq : (∑ i ∈ s, a i * b^(t i)) =
      (∑ i ∈ s, x i) + b^n * ((∑ i ∈ s, y i) + b * ∑ i ∈ s, z i) := by
    rw [mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (t i) n with h|h|h
    · simp [x,y,z,h,h.ne,not_lt.mpr h.le]
    · simp [x,y,z,h,mul_comm]
    · simp only [x,y,z,if_pos h,if_neg h.ne',if_neg (not_lt.mpr h.le),zero_add]
      conv => lhs; rw [← Nat.add_sub_of_le h, pow_add, pow_succ]
      ring
  have hy : ∑ i ∈ s, y i < b := lt_of_le_of_lt (sum_le_sum (fun i _ => by
    dsimp [y]; split <;> simp)) hb
  have hx : ∑ i ∈ s, x i < b^n := by
    calc
      _ ≤ ∑ i ∈ s, a i * b^(n-1) := by
        apply sum_le_sum
        intro i _
        dsimp [x]
        split
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (by omega))
        · exact Nat.zero_le _
      _ < b*b^(n-1) := by rw [← sum_mul]; exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = b^n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [eq,Nat.add_mul_div_left _ _ (pow_pos bp n),Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]

variable {d : ℕ}
def packed (n : ℕ) (g : Fin (d+1) → ℕ) :=
  (∏ j : Fin d, block d n (g j.castSucc)) * tailBlock d n (g (Fin.last d))
def indexSum (i : Fin d → ℕ) := ∑ j, i j
def pay (n : ℕ) (g : Fin (d+1) → ℕ) (i : Fin d → ℕ) :=
  if indexSum i ≤ n then
    (∏ j, w n (g j.castSucc) (i j)) * lastW d n (g (Fin.last d)) (n-indexSum i)
  else 0

theorem packed_spec {n : ℕ} (hn : 0 < n) (hu : n ≤ 3000) (g : Fin (d+1) → ℕ) :
    ∑ i ∈ cells d n, pay n g i = extract d n (packed n g) := by
  let s := cells d n ×ˢ range (n+1)
  let a := fun p : (Fin d → ℕ) × ℕ =>
    (∏ j, w n (g j.castSucc) (p.1 j)) * lastW d n (g (Fin.last d)) p.2
  let t := fun p : (Fin d → ℕ) × ℕ => indexSum p.1 + p.2
  have eq : packed n g = ∑ p ∈ s, a p * base d ^ t p := by
    simp only [packed,block,tailBlock,code_spec]
    rw [prod_univ_sum,sum_mul,sum_product]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [a,t,indexSum,prod_mul_distrib,← prod_pow_eq_pow_sum,pow_add]
    ring
  have hcap : ∑ p ∈ s, a p < base d := by
    have hw (j : ℕ) : (∑ i ∈ range n, w n j i) < 2^50 := by
      refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => S+1) fun i _ => ?_) ?_
      · unfold w
        split
        · exact Nat.succ_le_succ (Nat.div_le_self _ _)
        · exact Nat.zero_le _
      · rw [sum_const,smul_eq_mul,card_range]
        unfold S
        omega
    have hl : (∑ i ∈ range (n+1), lastW d n (g (Fin.last d)) i) < 2^50 := by
      refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 3000*S+1) fun i _ => ?_) ?_
      · unfold lastW
        split
        · exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hu))
        · exact Nat.zero_le _
      · rw [sum_const,smul_eq_mul,card_range]
        unfold S
        omega
    unfold s a cells base
    rw [sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul,← prod_univ_sum,pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < (2^50:ℕ)^d))
    apply Nat.mul_le_mul_right
    exact (Finset.prod_le_prod' (fun j _ => (hw (g j.castSucc)).le)).trans_eq (by simp)
  rw [extract,eq,← digit s a t hn hcap,sum_product]
  apply sum_congr rfl
  intro i _
  dsimp only [pay,t,a]
  split
  next h =>
    rw [sum_eq_single_of_mem (n-indexSum i) (mem_range.mpr (by omega))]
    · rw [if_pos (Nat.add_sub_of_le h)]
    · intro k _ hne
      rw [if_neg (by omega)]
  next h =>
    symm
    exact sum_eq_zero fun k _ => if_neg (by omega)

end Wedge717.Pack
