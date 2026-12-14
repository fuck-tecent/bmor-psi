import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Subdivide

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

/- In a packed list each base-65536 digit consists of a row index
and a multiplier. Vertex coordinates have forty bits each. All identities
are checked after decoding, so truncation cannot certify a false result. -/

def indexAt (u j : ℕ) := Nat.mod (u / 65536^j) 256
def weightAt (u j : ℕ) := Nat.mod (u / 65536^j / 256) 256
def coordinate (m v i j : ℕ) := Nat.mod (v / 1099511627776^(m*i+j)) 1099511627776
def plane (q : ℕ) : Row :=
  ⟨fun i => Nat.mod (q / 1000000 / 4^i) 4, Nat.mod q 1000000⟩

inductive ProofTree where
  | fork (k : ℕ) (left right : ProofTree)
  | part (p q : ℕ) (left right : ProofTree)
  | noneHere (r u : ℕ)
  | free
  | bill (z B P b u v : ℕ)

open ProofTree

def valueBound : ProofTree → ℕ
  | .fork _ x y => valueBound x + valueBound y
  | .part _ _ x y => valueBound x + valueBound y
  | .noneHere _ _ => 0
  | .free => 0
  | .bill _ _ _ b _ _ => b

def checks (m : ℕ) : ProofTree → List Row → ℕ → ℕ → Bool
  | .fork k x y, R, l, h =>
    decide (k < 2^m) &&
      checks m x (branchRow k true :: R) (extendRecord l k) h &&
      checks m y (branchRow k false :: R) l (extendRecord h k)
  | .part a b x y, R, l, h =>
    twoWays m (plane a) (plane b) &&
      checks m x (plane a :: R) l h && checks m y (plane b :: R) l h
  | .noneHere r u, R, _, _ => collapsed m r (weightAt u) (selectR R (indexAt u))
  | .free, _, l, h => fixedLoss m l h 0
  | .bill z B P b u v, R, l, h =>
    fixedLoss m l h z && simplexCheck m B P z b (weightAt u) (selectR R (indexAt u))
      (coordinate m v)

theorem checks_spec {R : List Row} {l h : ℕ} {t : ProofTree} (hm : 0<m)
    (ht : checks m t R l h = true) : covers m R l h (valueBound t) := by
  induction t generalizing R l h with
  | fork k x y ix iy =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact covers_union (fun _ _ a => fork_state a ht.1.1) (ix ht.1.2) (iy ht.2)
  | part a b x y ix iy =>
    simp only [checks,Bool.and_eq_true] at ht
    exact covers_union (fun _ _ e => part_state e ht.1.1) (ix ht.1.2) (iy ht.2)
  | noneHere r u =>
    rw [checks] at ht
    intro s f hs
    have he : s = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h' := hs x hx
      exact collapsed_false (fun j => stage_pick h'.2.2.1 (indexAt u j)) h'.1 ht
    simp [budget,he]
  | free =>
    rw [checks] at ht
    intro s f hs
    have he : ∑ x ∈ s, f x ≤ 0 := by
      refine sum_nonpos fun x hx => ?_
      have h' := hs x hx
      have e := bounded_cell h'.2.2.2 ht
      simp only [zero_mul, Nat.cast_zero] at e
      exact nonpos_of_mul_nonpos_left e
        (Nat.cast_pos.mpr (prod_pos fun i _ => h'.2.1 i))
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he).trans (Nat.cast_nonneg _)
  | bill z B P b u v =>
    rw [checks,Bool.and_eq_true] at ht
    intro s f hs
    exact simplex_spec hm (fun x hx j => stage_pick (hs x hx).2.2.1 (indexAt u j))
      (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1)
      (fun x hx => bounded_cell (hs x hx).2.2.2 ht.1) ht.2

end
end RadicalSieve.Mesh
