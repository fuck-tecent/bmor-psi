import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Polyhedron

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

/- Small evaluators used by the kernel. The proofs below identify each
of them with the corresponding quantified formula or finite sum. -/
def addN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => addN n f + f n

def mulN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | n+1, f => mulN n f * f n

def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => allN n f && f n

theorem addN_spec (n : ℕ) (f : ℕ → ℕ) : addN n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [addN]
  | succ n ih => rw [addN,ih,Fin.sum_univ_castSucc];rfl

theorem mulN_spec (n : ℕ) (f : ℕ → ℕ) : mulN n f = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp [mulN]
  | succ n ih => rw [mulN,ih,Fin.prod_univ_castSucc];rfl

theorem allN_spec {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) :
    ∀ i : Fin n, f i = true := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    intro i
    exact Fin.lastCases h.2 (fun k => ih h.1 k) i

structure Row where
  coef : ℕ → ℕ
  rhs : ℕ

def value (r : Row) (x : Fin m → ℕ) := ∑ i : Fin m, r.coef i * x i

def accepts (r : Row) (x : Fin m → ℕ) := r.rhs * stepCount ≤ value r x
def slack (r : Row) (x : Fin m → ℕ) := value r x - r.rhs * stepCount

def stage (R : List Row) (x : Fin m → ℕ) := ∀ r ∈ R, accepts r x
def pick : List Row → ℕ → Row
  | [], _ => ⟨fun _ => 0, 0⟩
  | r::_, 0 => r
  | _::rs, n+1 => pick rs n

theorem stage_pick {R : List Row} {x : Fin m → ℕ} (h : stage R x) (j : ℕ) :
    accepts (pick R j) x := by
  induction R generalizing j with
  | nil => simp [pick,accepts]
  | cons r R ih =>
    cases j with
    | zero => exact h r (List.mem_cons_self ..)
    | succ j => exact ih (fun a ha => h a (List.mem_cons_of_mem r ha)) _

def selectR (R : List Row) (e : ℕ → ℕ) (j : ℕ) := pick R (e j)
def combo (r : ℕ) (a : ℕ → ℕ) (p : ℕ → Row) : Row where
  coef i := addN r fun j => a j * (p j).coef i
  rhs := addN r fun j => a j * (p j).rhs

theorem combo_slack {r : ℕ} {a : ℕ → ℕ} {p : ℕ → Row} {x : Fin m → ℕ}
    (hp : ∀ j, accepts (p j) x) :
    (∑ j : Fin r, a j * slack (p j) x) + (combo r a p).rhs * stepCount =
      value (combo r a p) x := by
  simp only [combo, value, addN_spec, sum_mul, ← sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i : Fin m => fun j : Fin r =>
    a j * (p j).coef i * x i)]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← mul_sum, ← mul_add]
  exact congrArg (a j * ·) (Nat.sub_add_cancel (hp j))

def collapsed (m r : ℕ) (a : ℕ → ℕ) (p : ℕ → Row) :=
  let t := combo r a p
  allN m (fun i => decide (t.coef i * whole < t.rhs))

theorem collapsed_false {r : ℕ} {a : ℕ → ℕ} {p : ℕ → Row} {x : Fin m → ℕ}
    (hp : ∀ j, accepts (p j) x) (hx : ∑ i, x i = whole*stepCount)
    (h : collapsed m r a p = true) : False := by
  let t := combo r a p
  obtain ⟨i,hi⟩ : ∃ i, 0<x i := by
    by_contra! hm
    have he := sum_eq_zero (s:=univ) (f:=x) fun i _ => Nat.eq_zero_of_le_zero (hm i)
    rw [hx] at he
    exact (by decide : whole*stepCount ≠ 0) he
  have hc (j : Fin m) : t.coef j * whole < t.rhs := of_decide_eq_true (allN_spec h j)
  have hh : whole * value t x < t.rhs * ∑ i, x i := by
    rw [value,mul_sum,mul_sum]
    apply sum_lt_sum
    · intro j _
      rw [← mul_assoc, mul_comm whole]
      exact Nat.mul_le_mul_right _ (hc j).le
    · refine ⟨i,mem_univ i,?_⟩
      rw [← mul_assoc,mul_comm whole]
      exact Nat.mul_lt_mul_of_pos_right (hc i) hi
  have he := combo_slack (r:=r) (a:=a) hp
  change _ + t.rhs*stepCount = value t x at he
  rw [hx,←he] at hh
  nlinarith only [hh,Nat.zero_le (whole * ∑ j : Fin r, a j*slack (p j) x)]

end
end RadicalSieve.Mesh
