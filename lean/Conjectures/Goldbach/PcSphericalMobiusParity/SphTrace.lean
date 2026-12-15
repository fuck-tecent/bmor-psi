import Conjectures.Goldbach.PcSphericalMobiusParity.SphSlice

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type}

theorem avg_mul (s : Finset α) (a : ℝ) (f : α → ℝ) :
    mean s (fun x => a * f x) = a * mean s f := by
  rw [mean,← mul_sum,mul_left_comm,mean]

theorem avg_mul' (s : Finset α) (a : ℝ) (f : α → ℝ) :
    mean s (fun x => f x * a) = mean s f * a := by
  rw [mean,← sum_mul,← mul_assoc,mean]

theorem avg_swap (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    mean s (fun x => mean t (f x)) = mean t (fun y => mean s (fun x => f x y)) := by
  simp only [mean,← mul_sum]
  rw [sum_comm,mul_left_comm]

theorem avg_congr {s : Finset α} {f g : α → ℝ} (he : ∀ a ∈ s, f a = g a) :
    mean s f = mean s g := congrArg (_ * ·) (sum_congr rfl he)

theorem avgsq {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    (mean s f)^2 ≤ mean s (fun a => f a^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [mean,mean,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),sq (s.card:ℝ),mul_assoc,
    mul_inv_cancel_left₀ hn.ne']
  exact h

theorem avgsq_mul {s : Finset α} (hs : s.Nonempty) {g : α → ℝ}
    (hg : ∀ x ∈ s, |g x| ≤ 1) (f : α → ℝ) :
    (mean s (fun x => f x*g x))^2 ≤ mean s (fun x => f x^2) := by
  refine (avgsq hs _).trans (mean_le (fun x hx => ?_))
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by have := abs_le.mp (hg x hx); nlinarith)

def kernel (t : Finset β) (A : α → β → ℝ) (x y : α) :=
  mean t fun z => A x z * A y z

def path (s : Finset α) (D : α → α → ℝ) : ℕ → α → α → ℝ
| 0 => D
| n+1 => fun x y => mean s fun z => D x z * path s D n z y

theorem path_add (s : Finset α) (D : α → α → ℝ) (m n : ℕ) (x y : α) :
    path s D (m+n+1) x y = mean s (fun z => path s D m x z * path s D n z y) := by
  induction m generalizing x with
  | zero => simp only [zero_add,path]
  | succ m ih =>
    rw [Nat.succ_add,path]
    simp only [ih,← avg_mul]
    rw [avg_swap]
    simp only [path]
    refine avg_congr fun z _ => ?_
    rw [← avg_mul']
    exact avg_congr fun _ _ => (mul_assoc ..).symm

theorem path_symm (s : Finset α) {D : α → α → ℝ} (h : ∀ x y, D x y = D y x)
    (n : ℕ) (x y : α) : path s D n x y = path s D n y x := by
  induction n generalizing x y with
  | zero => exact h _ _
  | succ n ih =>
    calc
      _ = mean s (fun z => path s D n y z * path s D 0 z x) := by
        rw [path]
        refine avg_congr fun z _ => ?_
        change D x z * path s D n z y = path s D n y z * D z x
        rw [ih z y,h x z,mul_comm]
      _ = _ := (path_add s D n 0 y x).symm

def form (s : Finset α) (f : α → ℝ) (D : α → α → ℝ) :=
  mean s fun x => (mean s fun y => D x y * f y) * f x

theorem form_kernel (s : Finset α) (t : Finset β) (f : α → ℝ) (A : α → β → ℝ) :
    form s f (kernel t A) = mean t (fun z => (mean s fun x => A x z * f x)^2) := by
  unfold form kernel
  simp only [← avg_mul']
  have he (x : α) : mean s (fun y => mean t fun z => A x z * A y z * f y * f x) =
      mean t (fun z => mean s fun y => A x z * A y z * f y * f x) :=
    avg_swap s t (fun y z => A x z * A y z * f y * f x)
  simp only [he]
  rw [avg_swap]
  refine avg_congr fun z _ => ?_
  rw [sq]
  simp only [← avg_mul',← avg_mul]
  exact avg_congr fun x _ => avg_congr fun y _ => by ring

end CheckDD
