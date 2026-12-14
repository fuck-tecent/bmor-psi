import Mathlib

/-! Grouping a second moment by the difference of two members of a finite set. -/
noncomputable section
namespace ShortAP.Decouple

open Finset
open scoped BigOperators

def pairs (E : Finset ℤ) (h : ℤ) := E.filter fun n => n+h ∈ E

theorem mem_pairs {E : Finset ℤ} {n h : ℤ} :
    n ∈ pairs E h ↔ n ∈ E ∧ n+h ∈ E := mem_filter

theorem pairs_subset (E : Finset ℤ) (h : ℤ) : pairs E h ⊆ E :=
  filter_subset _ _

/-- Counting the total on a difference fibre. -/
theorem sum_pairs (E H : Finset ℤ) (hH : ∀ n ∈ E, ∀ m ∈ E, m-n ∈ H)
    (f : ℤ → ℤ → ℝ) :
    (∑ n ∈ E, ∑ m ∈ E, f n (m-n)) = ∑ h ∈ H, ∑ n ∈ pairs E h, f n h := by
  simp only [pairs, sum_filter]
  rw [sum_comm (s := H)]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter]
  refine sum_bij (fun m _ => m-n) ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨hH n hn m hm, by simpa using hm⟩
  · exact fun i _ j _ hij => by omega
  · intro h hh
    exact ⟨n+h,(mem_filter.mp hh).2,by ring⟩
  · exact fun _ _ => rfl

theorem expect_pairs (E : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    (𝔼 n ∈ E, 𝔼 m ∈ E, f n (m-n)) =
      𝔼 n ∈ E, 𝔼 m ∈ E, 𝔼 a ∈ pairs E (m-n), f a (m-n) := by
  let H := E.biUnion fun n => E.image fun m => m-n
  have hH : ∀ n ∈ E, ∀ m ∈ E, m-n ∈ H :=
    fun n hn m hm => mem_biUnion.mpr ⟨n,hn,mem_image_of_mem _ hm⟩
  simp only [expect_eq_sum_div_card, ← sum_div]
  rw [sum_pairs E H hH f, sum_pairs E H hH
    (fun _ h => (∑ a ∈ pairs E h, f a h) / ((pairs E h).card : ℝ))]
  congr 2
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨n,hn,hm⟩ := mem_biUnion.mp hh
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hm
  have hp : (pairs E (m-n)).Nonempty := ⟨n,mem_pairs.mpr ⟨hn,by simpa using hm⟩⟩
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hp.card_pos.ne')]

def restricted (J : Finset ℤ) (g : ℤ → ℝ) (x : ℤ) :=
  if x ∈ J then g x else 0

def row (E J : Finset ℤ) (g : ℤ → ℝ) (y : ℤ) : ℝ :=
  𝔼 n ∈ E, restricted J g (n-y)

variable {E J Y : Finset ℤ}

theorem reflect_sum {n : ℤ} (hY : ∀ x ∈ J, n-x ∈ Y) (g B : ℤ → ℝ) :
    (∑ y ∈ Y, restricted J g (n-y) * B y) = ∑ x ∈ J, g x * B (n-x) := by
  simp only [restricted, ite_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun y _ => n-y) ?_ ?_ ?_ ?_
  · exact fun y hy => (mem_filter.mp hy).2
  · exact fun i _ j _ hij => by omega
  · intro x hx
    exact ⟨n-x,mem_filter.mpr ⟨hY x hx,by simpa using hx⟩,by ring⟩
  · intro y _
    simp

theorem row_sum (hY : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) (g B : ℤ → ℝ) :
    (𝔼 n ∈ E, ∑ x ∈ J, g x * B (n-x)) = ∑ y ∈ Y, row E J g y * B y := by
  simp only [row, expect_mul, ← expect_sum_comm]
  refine expect_congr rfl fun n hn => ?_
  exact (reflect_sum (hY n hn) g B).symm

private theorem reflect_double {n m : ℤ} (hY : ∀ x ∈ J, n-x ∈ Y)
    (g U : ℤ → ℝ) :
    (∑ y ∈ Y, U y * (restricted J g (n-y) * restricted J g (m-y))) =
      ∑ x ∈ pairs J (m-n), g x * g (x+(m-n)) * U (n-x) := by
  simp_rw [show ∀ y, U y * (restricted J g (n-y) * restricted J g (m-y)) =
    restricted J g (n-y) * (restricted J g (m-y) * U y) from fun y => by ring]
  rw [reflect_sum hY g (fun y => restricted J g (m-y)*U y)]
  simp only [pairs, sum_filter, restricted]
  refine sum_congr rfl fun x _ => ?_
  rw [show m-(n-x) = x+(m-n) by ring]
  split <;> ring

theorem row_sq_sum (hY : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) (g U : ℤ → ℝ) :
    (∑ y ∈ Y, U y * row E J g y ^ 2) =
      𝔼 n ∈ E, 𝔼 m ∈ E,
        ∑ x ∈ pairs J (m-n), g x * g (x+(m-n)) * (𝔼 a ∈ pairs E (m-n), U (a-x)) := by
  let F := fun n h => ∑ x ∈ pairs J h, g x * g (x+h) * U (n-x)
  calc
    _ = 𝔼 n ∈ E, 𝔼 m ∈ E,
        ∑ y ∈ Y, U y * (restricted J g (n-y) * restricted J g (m-y)) := by
      simp only [expect_sum_comm, ← mul_expect, ← expect_mul, row, sq]
    _ = 𝔼 n ∈ E, 𝔼 m ∈ E, F n (m-n) := by
      refine expect_congr rfl fun n hn => expect_congr rfl fun m _ => ?_
      exact reflect_double (hY n hn) g U
    _ = _ := by
      rw [expect_pairs E F]
      simp only [F, expect_sum_comm, ← mul_expect]

end ShortAP.Decouple
