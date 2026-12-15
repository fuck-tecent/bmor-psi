import Conjectures.Goldbach.PcSphericalMobiusParity.Tests

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} [DecidableEq β]

def fiber (s : Finset α) (k : α → β) (x : α) := s.filter fun y => k y = k x
def pr (s : Finset α) (k : α → β) (f : α → ℝ) (x : α) := mean (fiber s k x) f
def stable (s : Finset α) (k : α → β) (f : α → ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, k y = k x → f y = f x
def en (s : Finset α) (f : α → ℝ) := ∑ x ∈ s, f x ^ 2
def tst (s : Finset α) (f g : α → ℝ) := ∑ x ∈ s, (2*f x*g x - g x ^ 2)

variable {s : Finset α} {k : α → β} {f g : α → ℝ}

theorem pr_same (s : Finset α) (k : α → β) (f : α → ℝ) {x y : α} (h : k y = k x) :
    pr s k f y = pr s k f x := by simp only [pr,fiber,h]

theorem pr_st (s : Finset α) (k : α → β) (f : α → ℝ) : stable s k (pr s k f) :=
  fun _ _ _ _ => pr_same _ _ _

theorem st_eq (h : stable s k f) {x} (hx : x ∈ s) : pr s k f x = f x := by
  have hne : (fiber s k x).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine Eq.trans ?_ (mean_const hne (f x))
  exact congrArg (_ * ·) (sum_congr rfl fun y hy => h x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2)

theorem pr_cancel (s : Finset α) (k : α → β) (f : α → ℝ) (v : β) :
    ∑ y ∈ s.filter (fun y => k y = v), (f y - pr s k f y) = 0 := by
  let t := s.filter (fun y => k y = v)
  by_cases he : t.Nonempty
  · rw [sum_sub_distrib,sub_eq_zero]
    have h (y) (hy : y ∈ t) : pr s k f y = mean t f := by
      simp only [pr,fiber,(mem_filter.mp hy).2,t]
    rw [sum_congr (g := fun _ => mean t f) rfl h,sum_const,nsmul_eq_mul,mean,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr he.card_pos.ne')]
  exact sum_eq_zero (fun y hy => False.elim (he ⟨y,hy⟩))

theorem perp (f : α → ℝ) (hg : stable s k g) :
    ∑ x ∈ s, (f x - pr s k f x) * g x = 0 := by
  rw [← partition_sum s k]
  refine sum_eq_zero ?_
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  have he (x) (hx : x ∈ s.filter (fun y => k y = k a)) :
      (f x - pr s k f x) * g x = (f x - pr s k f x) * g a := by
    rw [hg a ha x (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  rw [sum_congr rfl he,← sum_mul,pr_cancel,zero_mul]

theorem pyth (s : Finset α) (k : α → β) (f : α → ℝ) :
    en s (fun x => f x - pr s k f x) + en s (pr s k f) = en s f := by
  have h := perp f (pr_st s k f)
  unfold en
  rw [← sum_add_distrib,← sub_zero (∑ x ∈ s, f x ^ 2),← mul_zero (2:ℝ),← h,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem tst_eq (s : Finset α) (f g : α → ℝ) :
    tst s f g = 2*(∑ x ∈ s, f x * g x) - en s g := by
  simp only [tst,en,sum_sub_distrib,mul_assoc,mul_sum]

theorem tst_self (s : Finset α) (f : α → ℝ) : tst s f f = en s f := by
  exact sum_congr rfl fun _ _ => by ring

theorem tst_le (s : Finset α) (f g : α → ℝ) : tst s f g ≤ en s f := by
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x-g x)]

theorem tst_pr (s : Finset α) (k : α → β) (f g : α → ℝ) :
    tst s (pr s k f) g ≤ tst s f (pr s k g) ∧
    tst s (fun x => f x - pr s k f x) g ≤ tst s f (fun x => g x - pr s k g x) := by
  have h1 := perp f (pr_st s k g)
  have h2 := perp g (pr_st s k f)
  simp only [sub_mul,sum_sub_distrib,mul_comm (g _) (pr s k f _),
    mul_comm (pr s k g _) (pr s k f _)] at h1 h2
  have ha := pyth s k g
  have hn (v : α → ℝ) : 0 ≤ en s v := sum_nonneg fun _ _ => sq_nonneg _
  simp only [tst_eq,sub_mul,mul_sub,sum_sub_distrib]
  constructor <;> linarith only [h1,h2,ha,hn (pr s k g),hn (fun x => g x - pr s k g x)]

theorem tst_split (s : Finset α) (k : α → β) (f g : α → ℝ) :
    tst s (pr s k f) (pr s k g) +
    tst s (fun x => f x - pr s k f x) (fun x => g x - pr s k g x) = tst s f g := by
  have h1 := perp f (pr_st s k g)
  have h2 := perp g (pr_st s k f)
  simp only [sub_mul,sum_sub_distrib,mul_comm (g _) (pr s k f _),
    mul_comm (pr s k g _) (pr s k f _)] at h1 h2
  simp only [tst_eq,sub_mul,mul_sub,sum_sub_distrib]
  linarith only [h1,h2,pyth s k g]

theorem tst_move (f : α → ℝ) (hg : stable s k g) : tst s (pr s k f) g = tst s f g := by
  have h := perp f hg
  rw [tst_eq,tst_eq]
  simp only [sub_mul,sum_sub_distrib] at h
  rw [sub_eq_zero.mp h]

end CheckDD
