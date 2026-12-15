import Conjectures.Goldbach.PcSphericalMobiusParity.SphTrace

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
  {D : α → α → ℝ}

def pairing (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ) (A : α → β → ℝ) :=
  mean t (fun z => (mean s fun x => A x z * f x) * g z)

theorem path_double (s : Finset α) (h : ∀ x y, D x y = D y x) (n : ℕ) :
    path s D (n+n+1) = kernel s (path s D n) := by
  funext x y
  rw [path_add,kernel]
  exact avg_congr fun z _ => congrArg (_ * ·) (path_symm s h n z y)

theorem form_sq {D : α → α → ℝ} (h : ∀ x y, D x y = D y x)
    (hs : s.Nonempty) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    (form s f D)^2 ≤ form s f (kernel s D) := by
  rw [form_kernel]
  refine le_trans (avgsq_mul hs hf (fun x => mean s fun y => D x y * f y)) ?_
  exact (avg_congr fun x _ => congrArg (· ^ 2)
    (avg_congr fun y _ => congrArg (· * f y) (h x y))).le

theorem form_diag {D : α → α → ℝ} (hs : s.Nonempty) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    (form s f D)^2 ≤ mean s (fun x => kernel s D x x) := by
  refine le_trans (avgsq_mul hs hf (fun x => mean s fun y => D x y * f y)) ?_
  refine mean_le fun x _ => (avgsq_mul hs hf (D x)).trans_eq ?_
  exact avg_congr fun y _ => sq _

theorem pwr (A : α → β → ℝ) (hs : s.Nonempty) (ht : t.Nonempty)
    (hf : ∀ x ∈ s, |f x| ≤ 1) (hg : ∀ z ∈ t, |g z| ≤ 1) (k : ℕ) :
    (pairing s t f g A ^ 2)^(2^k) ≤ form s f (path s (kernel t A) (2^k-1)) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_one,Nat.sub_self,path,form_kernel]
    exact avgsq_mul ht hg _
  | succ k ih =>
    have he : 2^(k+1)-1 = 2^k-1 + (2^k-1) + 1 := by
      have h : 0 < (2:ℕ)^k := by positivity
      rw [pow_succ]
      omega
    have he' (x y) : kernel t A x y = kernel t A y x :=
      avg_congr fun _ _ => mul_comm ..
    rw [he,path_double _ he',pow_succ (2:ℕ) k,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (form_sq (path_symm s he' _) hs hf)

def cube (s : Finset α) (n : ℕ) := grid (fun _ : Fin n => s)

theorem cons_mean (s : Finset α) (n : ℕ) (u : (Fin (n+1) → α) → ℝ) :
    mean (cube s (n+1)) u = mean s (fun x => mean (cube s n) fun z => u (Fin.cons x z)) := by
  have hu (z : Fin (n+1) → α) (hz : z ∈ cube s (n+1)) :
      (z 0,Fin.tail z) ∈ s ×ˢ cube s n :=
    mem_product.mpr ⟨mem.mp hz 0,mem.mpr fun j => mem.mp hz j.succ⟩
  have hv (w : α × (Fin n → α)) (hw : w ∈ s ×ˢ cube s n) :
      (Fin.cons w.1 w.2 : Fin (n+1) → α) ∈ cube s (n+1) := by
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    refine mem.mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => exact h1
    | succ j => simpa using mem.mp h2 j
  have he : (∑ z ∈ cube s (n+1), u z) =
      ∑ w ∈ s ×ˢ cube s n, u (Fin.cons w.1 w.2) :=
    sum_bij' (fun z _ => (z 0,Fin.tail z)) (fun w _ => Fin.cons w.1 w.2) hu hv
      (fun z _ => Fin.cons_self_tail z) (fun w _ => by simp) (fun z _ => by simp)
  have hc : (cube s n).card = s.card^n := by simp [cube,grid,Fintype.card_piFinset]
  have hc' : (cube s (n+1)).card = s.card * (cube s n).card := by
    rw [hc]; simp [cube,grid,Fintype.card_piFinset,pow_succ',mul_comm]
  rw [mean,he,hc',sum_product,mean]
  simp only [mean,← mul_sum,Nat.cast_mul,mul_inv, mul_assoc]

def cycMean (s : Finset α) (D : α → α → ℝ) (r : ℕ) :=
  mean (cube s r) fun z => ∏ j, D (z j) (z (finRotate r j))

theorem path_prod (s : Finset α) (D : α → α → ℝ) (n) (x y : α) :
    path s D n x y = mean (cube s n) fun z =>
      ∏ j : Fin (n+1), D (@Fin.cons n (fun _ => α) x z j) (@Fin.snoc n (fun _ => α) z y j) := by
  induction n generalizing x with
  | zero =>
    have he : (cube s 0).Nonempty := ⟨Fin.elim0,mem.mpr fun i => Fin.elim0 i⟩
    simp only [path,Fin.prod_univ_succ,Fin.cons_zero,Finset.univ_eq_empty,
      prod_empty,mul_one,show (0 : Fin (0+1)) = Fin.last 0 from rfl,Fin.snoc_last]
    exact (mean_const he _).symm
  | succ n ih =>
    rw [path,cons_mean]
    refine avg_congr fun w _ => ?_
    rw [ih,← avg_mul]
    refine avg_congr fun z _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ,← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem cycle_trace (s : Finset α) (D : α → α → ℝ) (n) :
    cycMean s D (n+1) = mean s fun x => path s D n x x := by
  rw [cycMean,cons_mean]
  exact avg_congr fun x _ => by rw [path_prod]; simp only [Fin.snoc_eq_cons_rotate]

theorem cyclic (A : α → β → ℝ) (hs : s.Nonempty) (ht : t.Nonempty)
    (hf : ∀ x ∈ s, |f x| ≤ 1) (hg : ∀ z ∈ t, |g z| ≤ 1) (k : ℕ) :
    (pairing s t f g A ^ 2)^(2^(k+1)) ≤ cycMean s (kernel t A) (2^(k+1)) := by
  have h (x y) : kernel t A x y = kernel t A y x := avg_congr fun _ _ => mul_comm ..
  have he : 2^(k+1) = 2^k-1 + (2^k-1) + 1 + 1 := by
    have h : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]; omega
  conv_rhs => rw [he,cycle_trace]
  simp only [path_double _ h]
  rw [pow_succ (2:ℕ) k,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (pwr A hs ht hf hg k) 2).trans (form_diag hs hf)

end CheckDD
