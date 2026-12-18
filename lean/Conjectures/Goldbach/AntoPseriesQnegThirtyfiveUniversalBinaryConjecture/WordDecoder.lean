import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Parameters

namespace Disc35.Grid

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def encodeWord (p : List ℕ) := p.foldr (fun a n => a+32*n) 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def canonical (x : ℕ) : Bool :=
  let p := decode x
  encodeWord p == x && p.all (fun i => 1 ≤ i && i ≤ 22) &&
    (p.zipWith (fun a b => decide (a ≤ b)) p.tail).all id

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem decode_canonical :
    Cert.terms.all (fun r => canonical r.code) = true ∧
    (List.range 23).all canonical = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem decodeAux_encode (n : ℕ) (p : List ℕ) (hl : p.length ≤ n)
    (hc : ∀ j ∈ p, 1 ≤ j ∧ j < 32) : decodeAux n (encodeWord p) = p := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [decodeAux]
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons j p =>
      obtain ⟨hj,hk⟩ := hc j (by simp)
      change decodeAux (n+1) (j+32*encodeWord p) = _
      rw [decodeAux,ite_eq_right (by omega), Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hk,zero_add,ih]
      · simpa using hl
      exact fun k h => hc k (List.mem_cons_of_mem _ h)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def chooseAux (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 1 (fun i p => Nat.div (Nat.mul p (Nat.sub n i)) (Nat.add i 1))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def bc (n k : ℕ) := bif Nat.beq k 1 then n else chooseAux n k

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem bc_eq (n k : ℕ) : bc n k = n.choose k := by
  have h : chooseAux n k = n.choose k := by
    induction k with
    | zero => simp [chooseAux]
    | succ k ih =>
      change chooseAux n k * (n-k) / (k+1) = _
      rw [ih]
      have hmul : n.choose k * (n-k) = n.choose (k+1)*(k+1) := by
        cases n with
        | zero => simp
        | succ n => rw [← Nat.choose_mul_succ_eq, mul_comm, Nat.add_one_mul_choose_eq]
      rw [hmul,Nat.mul_div_cancel _ (by omega)]
  unfold bc
  cases h' : Nat.beq k 1
  · exact h
  have he := Nat.eq_of_beq_eq_true h'
  simp [he]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
abbrev Power := List (ℕ × ℕ)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def get (u j : ℕ) := Nat.mod (Nat.shiftRight u (Nat.mul 5 j)) 32

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def mon (u : ℕ) : Power → ℕ
  | [] => 1
  | [(j,r)] => bc (get u j) r
  | (j,r)::b::l => Nat.mul (bc (get u j) r) (mon u (b::l))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem mon_eq (u : ℕ) (a : Power) :
    mon u a = (a.map fun jr => (get u jr.1).choose jr.2).prod := by
  induction a with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp [mon,bc_eq]
    | cons b p =>
      cases a
      rw [mon,bc_eq,ih,List.map_cons,List.prod_cons];rfl

end Disc35.Grid
