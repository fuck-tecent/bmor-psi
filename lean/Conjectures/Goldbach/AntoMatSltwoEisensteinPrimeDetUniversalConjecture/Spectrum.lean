import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Coef

/-!
The support of the restricted coefficients splits into a part killed
by m and a part supported on the primes not dividing m.
-/
open NumberField CMGold CMGold.MajorMethod Finset
open scoped Classical
noncomputable section
namespace SLEis
variable {m n Q : ℕ} {A : O} {r s b : Fr K}

lemma coeff_tors (hm : 0 < m) (ha : IsUnit (qModMk (m:O) A)) (hr : r ∈ tors K m) :
    coeff m A r = (density m : ℂ)*wave r A := by
  rw [← coeff_origin hm ha,coeff,coeff,← sum_tors_add hr (fun s => ram (0+s)*wave s (-A)),sum_mul]
  apply sum_congr rfl
  intro t _
  rw [zero_add,add_comm t r,wave_add_left]
  have hw : wave r (-A) * wave r A = 1 := by rw [← wave_add,neg_add_cancel,wave_zero]
  linear_combination -(ram (r+t) * wave t (-A)) * hw

lemma coeff_decomp (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    (ha : IsUnit (qModMk (m:O) A)) (hr : r ∈ tors K m) (hb : b ∈ tors K n) :
    coeff m A (r+b) = (density m : ℂ)*wave r A*ram b := by
  rw [← coeff_tors hm ha hr,coeff,coeff,sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [add_right_comm r b s,ram_mul_tors hm hn h _ _ (add_mem_tors hr hs) hb]
  ring

def missing (m Q : ℕ) := (range (Q+1)).filter fun p => Nat.Prime p ∧ ¬ p ∣ m
def modulus (m Q : ℕ) := ∏ p ∈ missing m Q, p

lemma missing_prime {p : ℕ} (hp : p ∈ missing m Q) : p.Prime := (mem_filter.mp hp).2.1

lemma modulus_pos (m Q : ℕ) : 0 < modulus m Q :=
  prod_pos fun _ hp => (missing_prime hp).pos

lemma modulus_coprime (m Q : ℕ) : m.Coprime (modulus m Q) :=
  Nat.coprime_prod_right_iff.mpr fun _ hp =>
    ((missing_prime hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm

lemma modulus_large {W : ℕ} (hw : W.factorial ∣ m) {p : ℕ} (hp : p ∈ missing m Q) :
    W < p := by
  by_contra! h
  exact (mem_filter.mp hp).2.2 ((Nat.dvd_factorial (missing_prime hp).pos h).trans hw)

lemma tors_mono (hn : 0 < n) (h : m ∣ n) : tors K m ⊆ tors K n :=
  fun _ ht => (mem_tors_iff_dvd hn).mpr
    (((mem_tors_iff_dvd (Nat.pos_of_dvd_of_pos h hn)).mp ht).trans h)

lemma coeff_support (hm : 0 < m) (hr : r ∈ centers K Q) (hc : coeff m A r ≠ 0) :
    r ∈ tors K (m * modulus m Q) := by
  obtain ⟨s,hs,hs'⟩ : ∃ s ∈ tors K m, ram (r+s) ≠ 0 := by
    by_contra! hh
    exact hc (sum_eq_zero fun s hs => by rw [hh _ hs,zero_mul])
  obtain ⟨hp,hq⟩ := mem_centers.mp hr
  have h₁ := mul_pos hp hm
  have h₂ := mul_pos hm (modulus_pos m Q)
  have hd : addOrderOf (r+s) ∣ addOrderOf r * m := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [smul_add,mul_comm,mul_smul,addOrderOf_nsmul_eq_zero,smul_zero,
      mul_comm,mul_smul,(mem_tors hm).mp hs,smul_zero,zero_add]
  have hsf := ram_sqfree (Nat.pos_of_dvd_of_pos hd h₁) hs'
  have hsub : (addOrderOf (r+s)).primeFactors ⊆ (m * modulus m Q).primeFactors := by
    intro p hp'
    have h := Nat.prime_of_mem_primeFactors hp'
    refine (Nat.mem_primeFactors.mpr ⟨h,?_,h₂.ne'⟩)
    have h₃ := (Nat.dvd_of_mem_primeFactors hp').trans hd
    by_cases hpm : p ∣ m
    · exact dvd_mul_of_dvd_left hpm _
    have hpr := (h.dvd_mul.mp h₃).resolve_right hpm
    have hle := (Nat.le_of_dvd hp hpr).trans hq
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),h,hpm⟩)) _
  have hs₁ : r+s ∈ tors K (m * modulus m Q) := by
    rw [mem_tors_iff_dvd h₂,← Nat.prod_primeFactors_of_squarefree hsf]
    exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  simpa using sub_mem_tors hs₁ (tors_mono h₂ (dvd_mul_right _ _) hs)

end SLEis
end
