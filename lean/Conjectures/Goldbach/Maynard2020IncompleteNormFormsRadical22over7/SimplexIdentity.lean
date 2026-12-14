import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Rows

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def identifies (m : ℕ) (a : ℕ → ℕ) (p : ℕ → Row) (g : ℕ → ℕ) :=
  let t := combo m a p
  allN m (fun k => t.coef k * whole == t.rhs + g k)

theorem identify {x : Fin m → ℕ} {a g : ℕ → ℕ} {p : ℕ → Row}
    (hp : ∀ j, accepts (p j) x) (hx : ∑ i, x i = whole*stepCount)
    (h : identifies m a p g = true) :
    (∑ i : Fin m, a i * slack (p i) x) * whole = ∑ i : Fin m, g i*x i := by
  let t := combo m a p
  have hc (i : Fin m) : t.coef i*whole = t.rhs+g i := eq_of_beq (allN_spec h i)
  have he := combo_slack (r:=m) (a:=a) hp
  change _ + t.rhs*stepCount = value t x at he
  apply add_right_cancel (b:=t.rhs*stepCount*whole)
  rw [← add_mul,he,value,sum_mul]
  have hh : t.rhs*stepCount*whole = ∑ i : Fin m, t.rhs*x i := by
    rw [← mul_sum,hx];ring
  rw [hh,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, hc, add_mul, add_comm]

def inverts (m B P : ℕ) (a : ℕ → ℕ) (p : ℕ → Row) (V : ℕ → ℕ → ℕ) :=
  allN m fun i => identifies m (fun j => a j * V i j) p
    (fun k => if k=i then B*P*whole else 0)

theorem total_eq {x : Fin m → ℕ} {a : ℕ → ℕ} {p : ℕ → Row} {B : ℕ}
    (hp : ∀ j, accepts (p j) x) (hx : ∑ i, x i = whole*stepCount)
    (h : identifies m a p (fun _ => B) = true) :
    ∑ j : Fin m, a j * slack (p j) x = stepCount*B := by
  apply Nat.eq_of_mul_eq_mul_right (show 0<whole by decide)
  rw [identify hp hx h, ← mul_sum, hx]
  ring

theorem vertex_eq {x : Fin m → ℕ} {a : ℕ → ℕ} {p : ℕ → Row} {V : ℕ → ℕ → ℕ} {B P : ℕ}
    (hp : ∀ j, accepts (p j) x) (hx : ∑ i, x i = whole*stepCount)
    (h : inverts m B P a p V = true) (i : Fin m) :
    ∑ j : Fin m, a j * slack (p j) x * V i j = B*P*x i := by
  have e := identify hp hx (allN_spec h i)
  simp only [Fin.val_inj,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at e
  apply Nat.eq_of_mul_eq_mul_right (show 0<whole by decide)
  rw [mul_right_comm (B*P),← e]
  exact congrArg (· * whole) (sum_congr rfl fun j _ => mul_right_comm ..)

theorem inverse_inj {s : Finset (Fin m → ℕ)} {a : ℕ → ℕ} {p : ℕ → Row}
    {V : ℕ → ℕ → ℕ} {B P : ℕ} (hB : 0<B) (hP : 0<P)
    (hp : ∀ x ∈ s, ∀ j, accepts (p j) x)
    (hx : ∀ x ∈ s, ∑ i, x i = whole*stepCount) (h : inverts m B P a p V = true) :
    Set.InjOn (fun x : Fin m → ℕ => fun j : Fin m => slack (p j) x) s := by
  intro x h₁ y h₂ he
  funext i
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hB hP)
  rw [← vertex_eq (hp _ h₁) (hx x h₁) h i,← vertex_eq (hp _ h₂) (hx y h₂) h i]
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (fun q => a j*q*V i j) (congrFun he j)

end
end RadicalSieve.Mesh
