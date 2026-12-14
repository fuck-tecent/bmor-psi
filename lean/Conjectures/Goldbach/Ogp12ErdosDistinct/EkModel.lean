import Mathlib

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Finset Real
noncomputable section

def good (P : Finset ℕ) (w : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1
def wt (P : Finset ℕ) (w : ℕ → ℝ) (A : Finset ℕ) := (∏ p ∈ A, w p) * ∏ p ∈ P \ A, (1-w p)
def avg (P : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℝ) := ∑ A ∈ P.powerset, wt P w A * F A.card
def mu (P : Finset ℕ) (w : ℕ → ℝ) := ∑ p ∈ P, w p
def squareSum (P : Finset ℕ) (w : ℕ → ℝ) := ∑ p ∈ P, w p ^ 2

variable {P : Finset ℕ} {w : ℕ → ℝ}

lemma good.sub (hw : good P w) {A : Finset ℕ} (ha : A ⊆ P) : good A w := fun p hp => hw p (ha hp)
lemma wt_nn (hw : good P w) {A : Finset ℕ} (ha : A ∈ P.powerset) : 0 ≤ wt P w A :=
  mul_nonneg (prod_nonneg fun p hp => (hw p (mem_powerset.mp ha hp)).1)
    (prod_nonneg fun p hp => sub_nonneg.mpr (hw p (mem_sdiff.mp hp).1).2)

lemma wt_sum (P : Finset ℕ) (w : ℕ → ℝ) : ∑ A ∈ P.powerset, wt P w A = 1 := by
  unfold wt
  rw [← prod_add w (fun p => 1 - w p)]
  simp

@[simp] lemma avg_const (P : Finset ℕ) (w : ℕ → ℝ) (c : ℝ) : avg P w (fun _ => c) = c := by
  rw [avg, ← sum_mul, wt_sum, one_mul]

lemma avg_mono (hw : good P w) {F G : ℕ → ℝ} (h : ∀ n, F n ≤ G n) : avg P w F ≤ avg P w G :=
  sum_le_sum fun _ hA => mul_le_mul_of_nonneg_left (h _) (wt_nn hw hA)

lemma avg_sub (P : Finset ℕ) (w : ℕ → ℝ) (F G : ℕ → ℝ) :
    avg P w (fun n => F n - G n) = avg P w F - avg P w G := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_add (P : Finset ℕ) (w : ℕ → ℝ) (F G : ℕ → ℝ) :
    avg P w (fun n => F n + G n) = avg P w F + avg P w G := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_mul (P : Finset ℕ) (w : ℕ → ℝ) (c : ℝ) (F : ℕ → ℝ) :
    avg P w (fun n => c * F n) = c * avg P w F := by
  rw [avg,avg,mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma avg_le (hw : good P w) {F : ℕ → ℝ} {C : ℝ} (h : ∀ n, |F n| ≤ C) : |avg P w F| ≤ C := by
  rw [abs_le]
  constructor
  · simpa only [avg_const] using avg_mono hw (F := fun _ => -C) (G := F) fun n => (abs_le.mp (h n)).1
  · simpa only [avg_const] using avg_mono hw (F := F) (G := fun _ => C) fun n => (abs_le.mp (h n)).2

lemma wt_insert {p : ℕ} (hp : p ∉ P) {A : Finset ℕ} (hA : A ∈ P.powerset) :
    wt (insert p P) w A = (1-w p)*wt P w A ∧ wt (insert p P) w (insert p A) = w p * wt P w A := by
  have ha := notMem_mono (mem_powerset.mp hA) hp
  unfold wt
  rw [insert_sdiff_of_notMem _ ha,prod_insert (notMem_mono sdiff_subset hp),prod_insert ha,
    insert_sdiff_insert,sdiff_insert_of_notMem hp]
  constructor <;> ring

lemma wt_step {p : ℕ} (hp : p ∉ P) (w : ℕ → ℝ) (F : Finset ℕ → ℝ) :
    (∑ A ∈ (insert p P).powerset, wt (insert p P) w A * F A) =
    (1-w p) * (∑ A ∈ P.powerset, wt P w A * F A) +
      w p * (∑ A ∈ P.powerset, wt P w A * F (insert p A)) := by
  rw [sum_powerset_insert hp,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun A hA => by rw [(wt_insert (w:=w) hp hA).1,mul_assoc]
  · exact sum_congr rfl fun A hA => by rw [(wt_insert (w:=w) hp hA).2,mul_assoc]

lemma wt_joint {T : Finset ℕ} (hT : T ⊆ P) (w : ℕ → ℝ) :
    (∑ A ∈ P.powerset, wt P w A * (if T ⊆ A then 1 else 0)) = ∏ p ∈ T, w p := by
  induction P using Finset.induction_on generalizing T with
  | empty => simp [subset_empty.mp hT,wt]
  | @insert p P hp ih =>
    rw [wt_step hp w (fun A => if T ⊆ A then 1 else 0)]
    by_cases ht : p ∈ T
    · have hs : T.erase p ⊆ P := by grind
      have he : ∀ A : Finset ℕ, T ⊆ insert p A ↔ T.erase p ⊆ A := by intro; grind
      rw [sum_eq_zero (s := P.powerset) (f := fun A => wt P w A * (if T ⊆ A then 1 else 0))
        (fun A hA => by rw [ite_eq_right (fun h => hp ((mem_powerset.mp hA) (h ht))),mul_zero])]
      simp_rw [he]
      rw [ih hs,mul_zero,zero_add,mul_prod_erase _ _ ht]
    · have hs : T ⊆ P := by grind
      have he : ∀ A : Finset ℕ, T ⊆ insert p A ↔ T ⊆ A := by intro; grind
      simp_rw [he, ih hs]; ring

lemma avg_insert {p : ℕ} (hp : p ∉ P) (w : ℕ → ℝ) (F : ℕ → ℝ) :
    avg (insert p P) w F = (1-w p)* avg P w F + w p * avg P w (fun n => F (n+1)) := by
  unfold avg
  rw [wt_step hp w (fun A => F A.card)]
  congr 2
  exact sum_congr rfl fun A hA => by rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hp)]

lemma avg_size (P : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℝ) :
    avg P w (fun n => (n : ℝ) * F n) = ∑ p ∈ P, w p * avg (P.erase p) w (fun n => F (n+1)) := by
  calc
    _ = ∑ A ∈ P.powerset, ∑ p ∈ P, wt P w A * (if p ∈ A then F A.card else 0) := by
      refine sum_congr rfl fun A hA => ?_
      have hu : P.filter (· ∈ A) = A := by ext; simp only [mem_filter]; have := mem_powerset.mp hA; grind
      rw [← mul_sum,← sum_filter,hu,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hh := wt_step (notMem_erase p P) w (fun A => if p ∈ A then F A.card else 0)
      rw [insert_erase hp] at hh
      rw [hh,sum_eq_zero (s := (P.erase p).powerset) (f := fun A => wt (P.erase p) w A *
        (if p ∈ A then F A.card else 0)) (fun A hA => by
          rw [ite_eq_right (notMem_mono (mem_powerset.mp hA) (notMem_erase p P)),mul_zero]),
        mul_zero,zero_add]
      congr 1
      exact sum_congr rfl fun A hA => by
        rw [ite_eq_left (mem_insert_self ..),card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) (notMem_erase p P))]

lemma avg_mean (P : Finset ℕ) (w : ℕ → ℝ) : avg P w (fun n => (n : ℝ)) = mu P w := by
  simpa [mu] using avg_size P w (fun _ => 1)

lemma avg_variance (hw : good P w) :
    avg P w (fun n => ((n : ℝ)-mu P w)^2) ≤ mu P w := by
  have hsec : avg P w (fun n => (n : ℝ)*n) ≤ mu P w * (mu P w+1) := by
    rw [avg_size P w (fun n => (n : ℝ))]
    conv_rhs => lhs; unfold mu
    rw [sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw p hp).1
    simp only [Nat.cast_add,Nat.cast_one, avg_add,avg_const,avg_mean]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun q hq _ => (hw q hq).1)) _
  simp_rw [show ∀ n : ℕ, ((n : ℝ)-mu P w)^2 = (n : ℝ)*n - 2*mu P w*n + (mu P w)^2 by intro; ring]
  rw [avg_add, avg_sub, avg_const, avg_mul, avg_mean]
  nlinarith

lemma avg_bias (hw : good P w) {F : ℕ → ℝ} {C : ℝ} (hf : ∀ n, |F n| ≤ C) :
    |avg P w (fun n => (n : ℝ) * F n) - mu P w * avg P w (fun n => F (n+1))| ≤
      2 * C * squareSum P w := by
  rw [avg_size, mu, sum_mul, ← sum_sub_distrib, squareSum, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
  let A := avg (P.erase p) w (fun n => F (n+1))
  let B := avg (P.erase p) w (fun n => F (n+1+1))
  have hh := avg_insert (notMem_erase p P) w (fun n => F (n+1))
  rw [insert_erase hp] at hh
  rw [hh]
  change |w p * A - w p * ((1-w p)*A + w p * B)| ≤ _
  rw [show w p * A - w p * ((1-w p)*A + w p * B) = (A-B)*w p^2 by ring,
    abs_mul,abs_of_nonneg (sq_nonneg (w p))]
  refine mul_le_mul_of_nonneg_right ((abs_sub ..).trans ?_) (sq_nonneg _)
  rw [two_mul]
  exact add_le_add (avg_le (hw.sub (erase_subset _ _)) fun n => hf (n+1))
    (avg_le (hw.sub (erase_subset _ _)) fun n => hf (n+1+1))

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
