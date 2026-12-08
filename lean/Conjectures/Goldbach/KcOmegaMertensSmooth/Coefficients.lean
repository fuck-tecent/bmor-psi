import Mathlib
import Conjectures.Goldbach.KcOmegaSieveMoment

open Finset Real
open scoped BigOperators

noncomputable section
namespace KcSmooth

def tp (b : ℤ) (p : ℕ) : ℝ :=
  if p = 2 then (if Odd b then 1/2 else 0)
  else if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
    ((p : ℝ)-1)/((p : ℝ)*((p : ℝ)-2)) else 0

def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

def rwgt (b : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d b.natAbs ∧ Even (b * (d : ℤ)) then rho d else 0

def fwgt (b : ℤ) (d : ℕ) : ℝ := (if Squarefree d then 1 else 0) * rwgt b d

def weight (flat : Bool) (b : ℤ) : ℕ → ℝ := if flat then fwgt b else rwgt b

def mr (flat : Bool) (b : ℤ) (r : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then weight flat b d / d else 0

def vp (b : ℤ) : ℕ := if Even b then 0 else 1

lemma rho_nonneg (d : ℕ) : 0 ≤ rho d := by
  apply Finset.prod_nonneg
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h
  exact div_nonneg (by linarith) (by linarith)

lemma weight_nonneg (flat : Bool) (b : ℤ) (d : ℕ) : 0 ≤ weight flat b d := by
  have h := rho_nonneg d
  cases flat <;> simp only [weight, Bool.false_eq_true, ↓reduceIte]
  · unfold rwgt
    split_ifs <;> positivity
  · unfold fwgt rwgt
    split_ifs <;> positivity

lemma factorization_sum (d : ℕ) :
    ArithmeticFunction.cardFactors d = ∑ p ∈ d.primeFactors, d.factorization p := by
  simpa [Finsupp.sum, Nat.support_factorization] using
    (ArithmeticFunction.cardFactors_eq_sum_factorization (n := d))

lemma smooth_le (E : Finset ℕ) (r d : ℕ) (hd : d ≠ 0)
    (hE : ∀ p ∈ E, Nat.Prime p)
    (hs : ∀ p ∈ d.primeFactors, p ∈ E)
    (hr : ArithmeticFunction.cardFactors d = r) : d ≤ ∏ p ∈ E, p^r := by
  have hdprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hd).symm
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hdprod
    _ ≤ ∏ p ∈ d.primeFactors, p^r := by
      apply Finset.prod_le_prod
      intro p hp
      have he : d.factorization p ≤ ∑ q ∈ d.primeFactors, d.factorization q :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
      have he' : d.factorization p ≤ r := by rwa [← factorization_sum, hr] at he
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos he'
    _ ≤ ∏ p ∈ E, p^r := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · exact hs
      · intro p hp _
        exact Nat.one_le_pow _ _ (hE p hp).pos

lemma power_factorial_bound (m a z R : ℝ) (r : ℕ)
    (hm : 0 < m) (ha : 0 ≤ a) (hz : z ≤ 1) (hr : (r : ℝ) ≤ R*m) :
    ((1-z)*m+a)^r / (r.factorial : ℝ) ≤
      Real.exp (R*a) * Real.exp (-z*(r : ℝ)) * (m^r / (r.factorial : ℝ)) := by
  have hq : 0 ≤ 1 + (a/m-z) := by
    have h := div_nonneg ha hm.le
    linarith
  have hbase : 1+(a/m-z) ≤ Real.exp (a/m-z) := by linarith [Real.add_one_le_exp (a/m-z)]
  have hpow := pow_le_pow_left₀ hq hbase r
  have hpow' : ((1-z)*m+a)^r ≤ m^r * Real.exp ((a/m-z)*(r : ℝ)) := by
    calc
      ((1-z)*m+a)^r = m^r * (1+(a/m-z))^r := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring
      _ ≤ m^r * (Real.exp (a/m-z))^r := mul_le_mul_of_nonneg_left hpow (pow_nonneg hm.le _)
      _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring
  have hexp : Real.exp ((a/m-z)*(r : ℝ)) ≤ Real.exp (R*a-z*(r : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hr (div_nonneg ha hm.le)
    have he : R*m*(a/m) = R*a := by field_simp
    nlinarith
  calc ((1-z)*m+a)^r / (r.factorial : ℝ)
      ≤ (m^r * Real.exp (R*a-z*(r : ℝ))) / (r.factorial : ℝ) := by
        gcongr
        exact hpow'.trans (mul_le_mul_of_nonneg_left hexp (pow_nonneg hm.le _))
    _ = _ := by
      rw [show -z*(r : ℝ) = -(z*(r : ℝ)) by ring, Real.exp_sub, Real.exp_neg]
      ring

lemma moment_bound (flat : Bool) (b : ℤ) (E : Finset ℕ) (κ : ℕ → ℝ)
    (n υ Θ : ℝ) (r' : ℕ) (hb : b ≠ 0)
    (hE : ∀ p ∈ E, Nat.Prime p) (h2 : Odd b → 2 ∈ E)
    (hκ : ∀ p ∈ E, 1 ≤ κ p) (hn : 0 < n)
    (hs : ∑ p ∈ E, tp b p * κ p ≤ n)
    (hord : flat = false → 0 < υ ∧ 0 < Θ ∧ Θ < 1 ∧ (r' : ℝ) ≤ υ*n ∧
      ∀ p ∈ E, tp b p ≠ 0 → κ p*υ ≤ Θ*(p : ℝ)) :
    let r := r' + vp b
    let D := ∑ d ∈ Finset.range ((∏ p ∈ E, p^r)+1),
      if ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) then
        weight flat b d / d * ∏ p ∈ d.primeFactors, κ p ^ d.factorization p else 0
    D ≤ (if Even b then 1 else κ 2/2) * (n^r'/(r'.factorial : ℝ)) *
      (if flat then 1 else Real.exp (υ^2/(1-Θ)*∑ p ∈ E, κ p^2/(p : ℝ)^2)) := by
  have h := Conjectures.Goldbach.KcOmegaSieveMoment b E κ n υ Θ r' hb hE h2 hκ hn hs
  cases flat
  · obtain ⟨hυ, hΘ, hΘ1, hr, hgap⟩ := hord rfl
    simpa only [weight, Bool.false_eq_true, ite_false, vp, tp, rwgt, rho, mul_div_assoc] using
      h.2 hυ hΘ hΘ1 hr hgap
  · simpa only [weight, ite_true, vp, tp, fwgt, rwgt, rho, mul_div_assoc, mul_one] using h.1

lemma transfer (flat : Bool) (b : ℤ) (E S : Finset ℕ) (κ : ℕ → ℝ)
    (r : ℕ) (B : ℝ) (hB : 0 < B)
    (hE : ∀ p ∈ E, Nat.Prime p) (hκ : ∀ p ∈ E, 1 ≤ κ p)
    (hs : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r →
      weight flat b d ≠ 0 → ∀ p ∈ d.primeFactors, p ∈ E)
    (hprod : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r →
      weight flat b d ≠ 0 → B ≤ ∏ p ∈ d.primeFactors, κ p ^ d.factorization p) :
    B * mr flat b r S ≤ ∑ d ∈ Finset.range ((∏ p ∈ E, p^r)+1),
      if ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) then
        weight flat b d / d * ∏ p ∈ d.primeFactors, κ p ^ d.factorization p else 0 := by
  let T := S.filter (fun d => 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r ∧ weight flat b d ≠ 0)
  have hsub : T ⊆ Finset.range ((∏ p ∈ E, p^r)+1) := by
    intro d hd
    obtain ⟨hdS, hd1, hdr, hdw⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (smooth_le E r d (by omega) hE (hs d hdS hd1 hdr hdw) hdr))
  have heq : mr flat b r S = ∑ d ∈ T, weight flat b d / d := by
    simp only [mr, T, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp_all
  rw [heq, Finset.mul_sum]
  calc ∑ d ∈ T, B * (weight flat b d / d)
      ≤ ∑ d ∈ T, if ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) then
          weight flat b d / d * ∏ p ∈ d.primeFactors, κ p ^ d.factorization p else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hdS, hd1, hdr, hdw⟩ := Finset.mem_filter.mp hd
        rw [if_pos ⟨hdr, hs d hdS hd1 hdr hdw⟩, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hprod d hdS hd1 hdr hdw)
          (div_nonneg (weight_nonneg ..) (Nat.cast_nonneg _))
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d _ _
      split_ifs with hd
      · apply mul_nonneg (div_nonneg (weight_nonneg ..) (Nat.cast_nonneg _))
        exact Finset.prod_nonneg fun p hp => pow_nonneg (le_trans (by norm_num) (hκ p (hd.2 p hp))) _
      · rfl

end KcSmooth
