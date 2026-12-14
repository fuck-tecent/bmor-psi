import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongWords

/-!
We count from the cut itself, so all cumulative discrepancies start at zero.
A scan accumulates exact counts across consecutive pages.  At a boundary
between larger runs, a stored count is checked at the end of one run and
then used as the starting count in the next.  The two checks of tagged
inequalities follow the page method of Task2ad0eab4fc1ead57a1ac07f4,
Sources16 and Sources121.
-/

namespace QuadAP.Words

open PrimePowerAP.Packing PrimePowerAP.WordOps

def pageOK (n den num lo hi u : ℕ) : Bool :=
  let cnt := den * prefixW 64 n u
  let op := ones 64 n
  let target := num * prefixW 64 n op
  let tag := op * 2^63
  decide (((tag + (cnt + op*lo) - target) &&& tag) = tag) &&
    decide (((tag + (target + op*hi) - cnt) &&& tag) = tag)

def scan (n off den num err : ℕ) (ps : List ℕ) (last : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => c == last
  | j+1, i, c =>
    let lo := err*den+den*c-num*i
    let hi := err*den+num*i-den*c
    let u := count n (flags (off+64*i) (64*n) ps)
    decide (num*i ≤ err*den+den*c ∧ den*c ≤ err*den+num*i ∧
      den*(64*n)+lo < 2^63 ∧ num*n+hi < 2^63) &&
      pageOK n den num lo hi u &&
      scan n off den num err ps last j (i+n) (c + Nat.mod u ((1 <<< 64)-1))

abbrev cap : ℕ := 1000000000
abbrev width : ℕ := 65536
abbrev top : ℕ := 1000999999999

def level (q : ℕ) : ℕ := if q = 24 ∨ q = 48 then 57 else 73
def cutoff (q : ℕ) : ℕ := if q = 24 ∨ q = 48 then 43 else 67

structure Plan where
  ps : List ℕ
  den : ℕ
  num : ℕ
  inverse : ℕ
  pages : ℕ
  runs : ℕ
  counts : ℕ

def first (q a : ℕ) := cap + 1 + (a + q - (cap+1) % q) % q
def Plan.off (P : Plan) (q a : ℕ) := (first q a * P.inverse) % P.ps.prod

def Plan.boundary (P : Plan) (a j : ℕ) :=
  if j = 0 then 0 else lane 32 (a*P.runs + (j-1)) P.counts

def Plan.check (P : Plan) (q i : ℕ) : Bool :=
  let a := i / P.runs
  let j := i % P.runs
  !decide (a.Coprime q) ||
    scan width (P.off q a) P.den P.num (level q) P.ps (P.boundary a (j+1))
      P.pages (j*P.pages*width) (P.boundary a j)

def Batch (P : Plan) (q start len : ℕ) : Prop :=
  ∀ i : Fin len, P.check q (start+i.val) = true

instance (P : Plan) (q start len : ℕ) : Decidable (Batch P q start len) := by
  unfold Batch
  infer_instance

theorem join {P : Plan} {q start m n : ℕ} (left : Batch P q start m)
    (right : Batch P q (start + m) n) : Batch P q start (m+n) := by
  intro i
  by_cases h : i.val < m
  · exact left ⟨i.val,h⟩
  · simpa only [show start+m+(i.val-m) = start+i.val by omega] using
      right ⟨i.val-m,by omega⟩

theorem one_run {P : Plan} {q a j : ℕ} (full : Batch P q 0 (q*P.runs))
    (ha : a < q) (hc : a.Coprime q) (hj : j < P.runs) :
    scan width (P.off q a) P.den P.num (level q) P.ps (P.boundary a (j+1))
      P.pages (j*P.pages*width) (P.boundary a j) = true := by
  have hi : j+P.runs*a < q*P.runs := by
    have h := Nat.mul_le_mul_left P.runs ha
    rw [Nat.mul_succ, Nat.mul_comm P.runs q] at h
    omega
  have step := full ⟨j+P.runs*a,hi⟩
  simpa only [Plan.check, Nat.zero_add, Nat.add_mul_div_left _ _ (show 0<P.runs by omega),
    Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, decide_eq_true hc,
    Bool.not_true, Bool.false_or] using step

end QuadAP.Words
