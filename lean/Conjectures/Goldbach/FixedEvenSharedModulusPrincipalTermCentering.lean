import Mathlib

open Finset



theorem Conjectures.Goldbach.FixedEvenSharedModulusPrincipalTermCentering : (by
  classical
  exact ∀ (q r n : ℕ) (a : ℤ) (B : ℝ), 0 < q → 0 < r → 2 ≤ B →
    (∀ p ∈ r.primeFactors, B ≤ (p : ℝ)) →
    let I := fun d : ℕ => if (d : ℤ) ∣ (n : ℤ)-a then (1 : ℝ) else 0
    let C := fun d : ℕ => if n.Coprime d then (1 : ℝ) else 0
    let D := fun d : ℕ => I d - C d/(d.totient : ℝ)
    let V := I (q*r) - I q/(r : ℝ)
    let E := D (q*r) - V - D q/(r : ℝ)
    let P := r.primeFactors.filter (fun p => ¬p ∣ q)
    let K := ∏ p ∈ P, (1 - 1/(p : ℝ))⁻¹
    E = C q/((r : ℝ)*(q.totient : ℝ)) * (1-C r*K) ∧
    |E| ≤ (if n.Coprime r then ((1 - 1/B)⁻¹)^r.primeFactors.card - 1 else 1) /
      ((r : ℝ)*(q.totient : ℝ))) := by
  classical
  intro q r n a B hq hr hB hp I C D V E P K
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < 1 - 1/B := sub_pos.mpr ((div_lt_one hB0).mpr (by linarith))
  have hB2 : 1 ≤ (1 - 1/B)⁻¹ :=
    (one_le_inv₀ hB1).mpr (sub_le_self _ (by positivity))
  have hloc (p : ℕ) (h : p ∈ P) : 1 - 1/B ≤ 1 - 1/(p : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hB0 (hp p (mem_filter.mp h).1)) _
  have hlo (p : ℕ) (h : p ∈ P) : 1 ≤ (1 - 1/(p : ℝ))⁻¹ :=
    (one_le_inv₀ (hB1.trans_le (hloc p h))).mpr (sub_le_self _ (by positivity))
  have hK : 1 ≤ K := one_le_prod₀ hlo
  have hK' : K ≤ ((1 - 1/B)⁻¹)^r.primeFactors.card := by
    calc
      K ≤ ∏ _p ∈ P, (1 - 1/B)⁻¹ := by
        apply prod_le_prod₀ (fun p h => zero_le_one.trans (hlo p h))
        exact fun p h => (inv_le_inv₀ (hB1.trans_le (hloc p h)) hB1).mpr (hloc p h)
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hB2 (card_filter_le _ _)
  have he (d : ℕ) : (d.totient : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1/(p : ℝ)) := by
    have hv := congrArg (fun s : ℚ => (s : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
      Rat.cast_one,Rat.cast_inv,one_div] using hv
  have hu : (q*r).primeFactors = q.primeFactors ∪ P := by
    rw [Nat.primeFactors_mul hq.ne' hr.ne']
    ext p
    simp only [P,mem_union,mem_filter,Nat.mem_primeFactors]
    have hq0 : q ≠ 0 := hq.ne'
    by_cases heq : p ∣ q <;> tauto
  have hd : Disjoint q.primeFactors P := disjoint_left.mpr (fun _ hi hj =>
    (mem_filter.mp hj).2 (Nat.dvd_of_mem_primeFactors hi))
  have hk : (∏ p ∈ P, (1 - 1/(p : ℝ))) * K = 1 := by
    dsimp only [K]
    rw [← prod_mul_distrib]
    exact prod_eq_one (fun p h => mul_inv_cancel₀ (hB1.trans_le (hloc p h)).ne')
  have hphi : ((q*r).totient : ℝ) * K = (r : ℝ) * (q.totient : ℝ) := by
    rw [he,he,hu,prod_union hd,Nat.cast_mul,mul_assoc,mul_assoc,mul_assoc,hk]
    ring
  have hq' : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hs : 0 < ((q*r).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq hr)
  have hh : C (q*r) = C q * C r := by
    simp only [C,Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all only [zero_mul,mul_zero,mul_one] <;> tauto
  have hid : E = C q/((r : ℝ)*(q.totient : ℝ)) * (1-C r*K) := by
    have he' : C (q*r)/((q*r).totient : ℝ) =
        C q * C r * K / ((r : ℝ)*(q.totient : ℝ)) := by
      rw [hh,div_eq_div_iff (by positivity) (by positivity),← hphi]
      ring
    dsimp only [E,V,D]
    rw [he']
    field_simp
    <;> ring
  refine ⟨hid,?_⟩
  have hC : 0 ≤ C q ∧ C q ≤ 1 := by dsimp only [C]; split_ifs <;> norm_num
  have hn : 0 < (r : ℝ)*(q.totient : ℝ) := by positivity
  rw [hid,abs_mul,abs_of_nonneg (div_nonneg hC.1 hn.le),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hn.le
  apply (mul_le_of_le_one_left (abs_nonneg _) hC.2).trans
  dsimp only [C]
  split_ifs
  · rw [one_mul,abs_of_nonpos (sub_nonpos.mpr hK)]
    linarith only [hK']
  · norm_num
