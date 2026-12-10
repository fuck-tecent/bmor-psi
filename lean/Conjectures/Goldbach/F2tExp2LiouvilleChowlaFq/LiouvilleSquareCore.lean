import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.Order.Ring.Abs

namespace LiouvilleSquare

open Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {K : Type*} [Field K]

noncomputable def lambda (f : K[X]) : ℤ :=
  if f = 0 then 0 else (-1 : ℤ) ^ (normalizedFactors f).card

noncomputable def mu (f : K[X]) : ℤ :=
  if Squarefree f then (-1 : ℤ) ^ (normalizedFactors f).card else 0

/-- The monic square root of the largest square factor, for a monic input. -/
noncomputable def root (f : K[X]) : K[X] :=
  normalize (Classical.choose (exists_sq_mul_squarefree f))

private theorem root_data {f : K[X]} (hf : f.Monic) :
    (root f).Monic ∧ ∃ s : K[X], s.Monic ∧ Squarefree s ∧ f = root f ^ 2 * s := by
  let e := Classical.choose (exists_sq_mul_squarefree f)
  obtain ⟨s, he, hs⟩ := Classical.choose_spec (exists_sq_mul_squarefree f)
  change e ^ 2 * s = f at he
  have he₀ : e ≠ 0 := by
    intro hz
    exact hf.ne_zero (by simpa [hz] using he.symm)
  have hs₀ : s ≠ 0 := hs.ne_zero
  refine ⟨monic_normalize he₀, normalize s, monic_normalize hs₀,
    (associated_normalize s).squarefree_iff.mp hs, ?_⟩
  change f = normalize e ^ 2 * normalize s
  rw [← hf.normalize_eq_self]
  conv_lhs => rw [← he, sq, normalize_mul, normalize_mul]
  rw [sq]

theorem root_monic {f : K[X]} (hf : f.Monic) : (root f).Monic := (root_data hf).1

theorem root_sq_dvd {f : K[X]} (hf : f.Monic) : root f ^ 2 ∣ f := by
  obtain ⟨s, _, _, he⟩ := (root_data hf).2
  exact ⟨s, he⟩

private theorem div_spec {f : K[X]} (hf : f.Monic) :
    (f / root f ^ 2).Monic ∧ Squarefree (f / root f ^ 2) ∧ f = root f ^ 2 * (f / root f ^ 2) := by
  obtain ⟨s, hsm, hsf, he⟩ := (root_data hf).2
  have hq : f / root f ^ 2 = s := by
    conv_lhs => lhs; rw [he]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (root_monic hf).ne_zero)
  rw [hq]
  exact ⟨hsm, hsf, he⟩

theorem div_root_sq_monic {f : K[X]} (hf : f.Monic) : (f / root f ^ 2).Monic := (div_spec hf).1

theorem div_root_sq_squarefree {f : K[X]} (hf : f.Monic) : Squarefree (f / root f ^ 2) :=
  (div_spec hf).2.1

private theorem sq_dvd_sq_mul_squarefree {d r s : K[X]} (hd : d ≠ 0) (hr : r ≠ 0)
    (hs : Squarefree s) (h : d ^ 2 ∣ r ^ 2 * s) : d ∣ r := by
  classical
  apply (dvd_iff_normalizedFactors_le_normalizedFactors hd hr).2
  rw [Multiset.le_iff_count]
  have hh := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hd)
    (mul_ne_zero (pow_ne_zero _ hr) hs.ne_zero)).1 h
  rw [normalizedFactors_mul (pow_ne_zero _ hr) hs.ne_zero, normalizedFactors_pow,
    normalizedFactors_pow, Multiset.le_iff_count] at hh
  intro p
  have hle := hh p
  have hsle := (Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hs.ne_zero).mp hs)) p
  simp only [two_nsmul, Multiset.count_add] at hle
  omega

theorem sq_dvd_iff_dvd_root {f d : K[X]} (hf : f.Monic) (hd : d.Monic) :
    d ^ 2 ∣ f ↔ d ∣ root f := by
  constructor
  · intro h
    obtain ⟨s, _, hsf, he⟩ := (root_data hf).2
    rw [he] at h
    exact sq_dvd_sq_mul_squarefree hd.ne_zero (root_monic hf).ne_zero hsf h
  · intro h
    exact (pow_dvd_pow_of_dvd h 2).trans (root_sq_dvd hf)

theorem eq_root_of_sq_mul_squarefree {f d s : K[X]} (hf : f.Monic) (hd : d.Monic)
    (hs : Squarefree s) (he : f = d ^ 2 * s) : d = root f := by
  apply eq_of_monic_of_associated hd (root_monic hf)
  apply dvd_dvd_iff_associated.mp
  refine ⟨(sq_dvd_iff_dvd_root hf hd).1 ⟨s, he⟩, ?_⟩
  exact sq_dvd_sq_mul_squarefree (root_monic hf).ne_zero hd.ne_zero hs
    (he ▸ root_sq_dvd hf)

theorem existsUnique_squarefree_quotient {f : K[X]} (hf : f.Monic) :
    ∃! d : K[X], d.Monic ∧ d ^ 2 ∣ f ∧ Squarefree (f / d ^ 2) := by
  refine ⟨root f, ⟨root_monic hf, root_sq_dvd hf, div_root_sq_squarefree hf⟩, ?_⟩
  rintro d ⟨hd, hv, hs⟩
  exact eq_root_of_sq_mul_squarefree hf hd hs
    (EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hd.ne_zero) hv).symm

theorem lambda_eq_mu_div_root_sq {f : K[X]} (hf : f.Monic) :
    lambda f = mu (f / root f ^ 2) := by
  obtain ⟨hq, hsf, he⟩ := div_spec hf
  simp only [lambda, hf.ne_zero, ite_false, mu, hsf, ite_true]
  conv_lhs => rw [he, normalizedFactors_mul (pow_ne_zero _ (root_monic hf).ne_zero) hq.ne_zero,
    Multiset.card_add, normalizedFactors_pow, two_nsmul, Multiset.card_add, pow_add, pow_add]
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem abs_lambda_le_one (f : K[X]) : |lambda f| ≤ 1 := by
  by_cases h : f = 0 <;> simp [lambda, h, abs_pow]

noncomputable def truncated (B : ℕ) (f : K[X]) : ℤ :=
  if (root f).natDegree ≤ B then lambda f else 0

theorem abs_truncated_le_one (B : ℕ) (f : K[X]) : |truncated B f| ≤ 1 := by
  unfold truncated
  split <;> simp [abs_lambda_le_one]

theorem truncated_eq_lambda {f : K[X]} {B : ℕ} (h : (root f).natDegree ≤ B) :
    truncated B f = lambda f := by simp [truncated, h]

theorem truncated_eq_zero {f : K[X]} {B : ℕ} (h : B < (root f).natDegree) :
    truncated B f = 0 := by simp [truncated, not_le.mpr h]

/-- All square-divisor terms except the canonical root vanish separately. -/
theorem mu_div_sq_eq_zero_of_ne_root {f d : K[X]} (hf : f.Monic) (hd : d.Monic)
    (hv : d ^ 2 ∣ f) (hne : d ≠ root f) : mu (f / d ^ 2) = 0 := by
  have hns : ¬ Squarefree (f / d ^ 2) := fun hs => hne
    (eq_root_of_sq_mul_squarefree hf hd hs
      (EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hd.ne_zero) hv).symm)
  simp [mu, hns]

/-- The cutoff by the degree of the canonical root equals the truncated Möbius expansion. -/
theorem truncated_eq_squareDivisor_sum {f : K[X]} (hf : f.Monic) (B : ℕ)
    (S : Finset K[X]) (hS : ∀ d, d ∈ S ↔ d.Monic ∧ d.natDegree ≤ B) :
    truncated B f = ∑ d ∈ S, if d ^ 2 ∣ f then mu (f / d ^ 2) else 0 := by
  have hoff (d : K[X]) (hd : d ∈ S) (hne : d ≠ root f) :
      (if d ^ 2 ∣ f then mu (f / d ^ 2) else 0) = 0 := by
    split
    · rename_i hv
      exact mu_div_sq_eq_zero_of_ne_root hf ((hS d).mp hd).1 hv hne
    · rfl
  by_cases h : (root f).natDegree ≤ B
  · have hm := (hS _).2 ⟨root_monic hf, h⟩
    rw [truncated_eq_lambda h, Finset.sum_eq_single_of_mem _ hm hoff]
    simp [root_sq_dvd hf, lambda_eq_mu_div_root_sq hf]
  · rw [truncated_eq_zero (lt_of_not_ge h)]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    exact hoff d hd (fun he => h (he ▸ ((hS d).mp hd).2))

end LiouvilleSquare
