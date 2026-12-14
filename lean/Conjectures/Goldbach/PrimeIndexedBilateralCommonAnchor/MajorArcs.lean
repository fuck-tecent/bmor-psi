import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PrimeArcs

open Finset

namespace BilateralAnchor

private theorem abel_step {j n d : ℕ} (h : j < n) (he : j % d = n % d) : j + d ≤ n := by
  have hd : d ∣ n - j := (Nat.modEq_iff_dvd' h.le).mp he
  have := Nat.le_of_dvd (by omega : 0 < n - j) hd
  omega

/-- Summation by parts along the residue classes modulo d. The final incomplete
steps contribute at most one boundary term per class. -/
theorem near_interval (a b d L : ℕ) [NeZero L] (hd : 0 < d) (_h : a ≤ b)
    (r : ZMod L) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ x ∈ Icc a b, ∀ y ∈ range d, |∑ n ∈ Icc a x with n % d = y, f n| ≤ B) :
    ‖∑ n ∈ Icc a b, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * r)‖ ≤
      ((d : ℝ) + ((b + 1 - a : ℕ) : ℝ) * ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖) * B := by
  let χ := fun n : ℕ => ZMod.stdAddChar ((n : ZMod L) * r)
  let S := fun n : ℕ => ∑ j ∈ Icc a n with j % d = n % d, f j
  let P := fun n : ℕ => ∑ j ∈ Ico a n with j % d = n % d, f j
  let A := Icc a b
  let U := A.filter (fun n => n + d ≤ b)
  let V := A.filter (fun n => a + d ≤ n)
  let W := A.filter (fun n => ¬n + d ≤ b)
  have hS (n : ℕ) (hn : n ∈ A) : ‖(S n : ℂ) * χ n‖ ≤ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖χ n‖ = 1 from AddChar.norm_apply _ _,
      mul_one]
    exact ha n hn _ (mem_range.mpr (Nat.mod_lt n hd))
  have hχ (n : ℕ) : χ (n + d) = χ n * χ d := by
    unfold χ
    rw [Nat.cast_add, add_mul, AddChar.map_add_eq_mul]
  have hsplit (n : ℕ) (hn : n ∈ A) : f n = S n - P n := by
    unfold S P
    rw [← insert_right_Ico (mem_Icc.mp hn).1, filter_insert, ite_eq_left rfl,
      sum_insert (by simp), add_sub_cancel_right]
  have hshift (n : ℕ) : P (n + d) = S n := by
    unfold P S
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_Ico, mem_Icc, Nat.add_mod_right]
    constructor
    · rintro ⟨⟨ha', hn'⟩, he⟩
      have := abel_step hn' (show j % d = (n + d) % d by simpa using he)
      exact ⟨⟨ha', by omega⟩, he⟩
    · rintro ⟨⟨ha', hn'⟩, he⟩
      exact ⟨⟨ha', by omega⟩, he⟩
  have hp : (∑ n ∈ A, (P n : ℂ) * χ n) = ∑ n ∈ U, (S n : ℂ) * χ (n + d) := by
    rw [← sum_subset (show V ⊆ A from filter_subset _ _) (by
      intro n hn hv
      have hnd : ¬a + d ≤ n := fun he => hv (mem_filter.mpr ⟨hn, he⟩)
      have hzero : P n = 0 := by
        refine sum_eq_zero fun j hj => ?_
        obtain ⟨hj', he⟩ := mem_filter.mp hj
        obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj'
        have := abel_step hj2 he
        omega
      rw [hzero, Complex.ofReal_zero, zero_mul])]
    symm
    refine sum_bij (fun n _ => n + d) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn', he⟩ := mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, he⟩, by omega⟩
    · intro n _ m _ he
      omega
    · intro n hn
      obtain ⟨hn', he⟩ := mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn'
      exact ⟨n - d, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro n _
      rw [hshift]
  have htotal : (∑ n ∈ A, (f n : ℂ) * χ n) =
      (∑ n ∈ A, (S n : ℂ) * χ n) * (1 - χ d) +
      ∑ n ∈ W, (S n : ℂ) * χ (n + d) := by
    have hpart : (∑ n ∈ U, (S n : ℂ) * χ (n + d)) +
        (∑ n ∈ W, (S n : ℂ) * χ (n + d)) = (∑ n ∈ A, (S n : ℂ) * χ n) * χ d := by
      unfold U W
      rw [sum_filter_add_sum_filter_not, sum_mul]
      exact sum_congr rfl fun n _ => by rw [hχ, mul_assoc]
    calc
      _ = (∑ n ∈ A, (S n : ℂ) * χ n) - ∑ n ∈ A, (P n : ℂ) * χ n := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun n hn => by rw [hsplit n hn, Complex.ofReal_sub, sub_mul]
      _ = _ := by rw [hp, mul_sub, mul_one, ← hpart]; abel
  have hcard : W.card ≤ d := by
    have hw : W ⊆ Icc (b + 1 - d) b := by
      intro n hn
      obtain ⟨hn', he⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp hn').2⟩
    refine (card_le_card hw).trans ?_
    rw [Nat.card_Icc]
    omega
  have hmain : ‖∑ n ∈ A, (S n : ℂ) * χ n‖ ≤ ((b + 1 - a : ℕ) : ℝ) * B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hS).trans ?_)
    rw [sum_const, nsmul_eq_mul, show A.card = b + 1 - a from Nat.card_Icc _ _]
  have htail : ‖∑ n ∈ W, (S n : ℂ) * χ (n + d)‖ ≤ (d : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ W, B := by
        refine sum_le_sum fun n hn => ?_
        rw [hχ, ← mul_assoc, norm_mul, show ‖χ d‖ = 1 from AddChar.norm_apply _ _, mul_one]
        exact hS n (mem_filter.mp hn).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  rw [htotal]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hmain (norm_nonneg _)) htail).trans ?_
  unfold χ
  exact le_of_eq (by ring)

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable section

/-- Density of the truncated sieve in a reduced residue class modulo the product of D. -/
def sieveDensity (M k d : ℕ) (D : Finset ℕ) : ℝ :=
  scaleM M * ∑ T ∈ (primesTo M \ D).powerset.filter (fun T => T.card ≤ k),
    (-1 : ℝ) ^ T.card / ((d : ℝ) * ∏ p ∈ T, (p : ℝ))

theorem arc_residue (a b m z : ℕ) (hm : 0 < m) :
    |(((Icc a b).filter (fun n => n ≡ z [MOD m])).card : ℝ) -
      ((Icc a b).card : ℝ) / m| ≤ 1 := by
  by_cases hab : a ≤ b
  · rw [show Icc a b = Ico a (b + 1) by ext; simp]
    let x := ((a : ℚ) - z) / m
    let y := ((↑(b + 1 : ℕ) : ℚ) - z) / m
    have hxy : x ≤ y := by unfold x y; gcongr; omega
    have h := Nat.Ico_filter_modEq_card a (b + 1) hm z
    rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hxy))] at h
    have h' : (((Ico a (b + 1)).filter (fun n => n ≡ z [MOD m])).card : ℚ) =
        (↑⌈y⌉ : ℚ) - (↑⌈x⌉ : ℚ) := by exact_mod_cast h
    have hn : ((Ico a (b + 1)).card : ℚ) / m = y - x := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega : a ≤ b + 1)]
      unfold x y
      ring
    have ht : |(((Ico a (b + 1)).filter (fun n => n ≡ z [MOD m])).card : ℚ) -
        ((Ico a (b + 1)).card : ℚ) / m| ≤ 1 := by
      rw [h', hn, abs_le]
      constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x, Int.le_ceil y, Int.ceil_lt_add_one y]
    rw [← Rat.cast_le (K := ℝ)] at ht
    push_cast at ht
    exact ht
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

private theorem arc_joint (a b d y q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hy : y < d) (hc : d.Coprime q) :
    |((((Icc a b).filter (fun n => n % d = y)).filter (fun n => q ∣ n)).card : ℝ) -
      ((Icc a b).card : ℝ) / (d * (q : ℝ))| ≤ 1 := by
  let z := Nat.chineseRemainder hc y 0
  have hz : ((Icc a b).filter (fun n => n % d = y)).filter (fun n => q ∣ n) =
      (Icc a b).filter (fun n => n ≡ z.val [MOD d * q]) := by
    ext n
    simp only [mem_filter, and_assoc, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    have h₁ : n ≡ z.val [MOD d] ↔ n % d = y := by
      change n % d = z.val % d ↔ _
      rw [show z.val % d = y % d from z.prop.1, Nat.mod_eq_of_lt hy]
    have h₂ : n ≡ z.val [MOD q] ↔ q ∣ n := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => h.trans z.prop.2, fun h => h.trans z.prop.2.symm⟩
    rw [h₁, h₂]
  rw [hz, ← Nat.cast_mul]
  exact arc_residue _ _ _ _ (Nat.mul_pos hd hq)

private theorem arc_sieve_restrict (M k d y : ℕ) (D : Finset ℕ)
    (hD : D ⊆ primesTo M) (hd : d = ∏ p ∈ D, p) (hc : y.Coprime d)
    (n : ℕ) (hn : n % d = y) :
    truncWeight M k n = scaleM M *
      ∑ T ∈ (primesTo M \ D).powerset.filter (fun T => T.card ≤ k),
        (-1 : ℝ)^T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0) := by
  have hcop : d.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hn, hc.gcd_eq_one]
  unfold truncWeight
  congr 1
  symm
  apply sum_subset (filter_subset_filter _ (powerset_mono.mpr sdiff_subset))
  intro T hT hx
  have hn' : ¬ (∏ p ∈ T, p) ∣ n := by
    intro hdv
    apply hx
    obtain ⟨hp, hk⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun p h => ?_), hk⟩
    refine mem_sdiff.mpr ⟨mem_powerset.mp hp h, fun hD' => ?_⟩
    have hd' : p ∣ d := hd.symm ▸ dvd_prod_of_mem (fun p => p) hD'
    have hpn : p ∣ n := (dvd_prod_of_mem (fun p => p) h).trans hdv
    exact (mem_filter.mp (hD hD')).2.ne_one ((Nat.Coprime.of_dvd_left hd' hcop).eq_one_of_dvd hpn)
  rw [ite_eq_right hn', mul_zero]

/-- Counting truncated sieve weights costs at most one rounding error per divisor. -/
theorem trunc_progression (M k a b d y : ℕ) (hM : 3 ≤ M)
    (D : Finset ℕ) (hD : D ⊆ primesTo M) (hd : d = ∏ p ∈ D, p)
    (hy : y < d) (hc : y.Coprime d) :
    |(∑ n ∈ Icc a b with n % d = y, truncWeight M k n) -
      ((Icc a b).card : ℝ) * sieveDensity M k d D| ≤ (M : ℝ)^k * M := by
  let S := (primesTo M \ D).powerset.filter (fun T => T.card ≤ k)
  let E := (Icc a b).filter (fun n => n % d = y)
  let count := fun T : Finset ℕ => (E.filter (fun n => (∏ p ∈ T, p) ∣ n)).card
  let main := fun T : Finset ℕ =>
    ((Icc a b).card : ℝ) / ((d : ℝ) * ∏ p ∈ T, (p : ℝ))
  have hs : (S.card : ℝ) ≤ (M : ℝ)^k := by
    have hsm : S ⊆ (primesTo M).powerset.filter (fun T => T.card ≤ k) :=
      filter_subset_filter _ (powerset_mono.mpr sdiff_subset)
    exact_mod_cast (card_le_card hsm).trans (subset_bound M k hM)
  have he : (∑ n ∈ E, truncWeight M k n) =
      scaleM M * ∑ T ∈ S, (-1 : ℝ)^T.card * count T := by
    rw [sum_congr (s₂ := E) rfl (fun n hn =>
      arc_sieve_restrict M k d y D hD hd hc n (mem_filter.mp hn).2)]
    rw [← mul_sum, sum_comm]
    refine congrArg (scaleM M * ·) (sum_congr rfl fun T _ => ?_)
    rw [← mul_sum, sum_boole]
  have hm : ((Icc a b).card : ℝ) * sieveDensity M k d D =
      scaleM M * ∑ T ∈ S, (-1 : ℝ)^T.card * main T := by
    unfold sieveDensity
    rw [mul_left_comm, mul_sum]
    refine congrArg (scaleM M * ·) (sum_congr rfl fun T _ => ?_)
    unfold main
    ring
  rw [he, hm, ← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans (scaleM_bound M hM).1),
    ← sum_sub_distrib, mul_comm (scaleM M)]
  refine mul_le_mul ?_ (scaleM_bound M hM).2 (zero_le_one.trans (scaleM_bound M hM).1)
    (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs)
  calc
    _ ≤ ∑ _T ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro T hT
      have ht : T ⊆ primesTo M \ D := mem_powerset.mp (mem_filter.mp hT).1
      have hpr (p : ℕ) (hp : p ∈ T) : p.Prime :=
        (mem_filter.mp (mem_sdiff.mp (ht hp)).1).2
      have hq : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hpr p hp).pos
      have hco : d.Coprime (∏ p ∈ T, p) := by
        rw [hd, Nat.coprime_prod_left_iff]
        intro p hp
        rw [Nat.coprime_prod_right_iff]
        intro q hq'
        refine (Nat.coprime_primes (mem_filter.mp (hD hp)).2 (hpr q hq')).mpr ?_
        intro hpq
        exact (mem_sdiff.mp (ht hq')).2 (hpq ▸ hp)
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      unfold count main E
      rw [← Nat.cast_prod]
      exact arc_joint a b d y _ (by omega) hq hy hco
    _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]

private theorem arc_euler (M : ℕ) (hM : 3 ≤ M) (A : Finset ℕ) (hA : A ⊆ primesTo M) :
    (∏ p ∈ A, (1 + 2 / (p : ℝ))) ≤ (M : ℝ)^2 := by
  have hs := scaleM_bound M hM
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hs.1) hs.2 2)
  rw [scaleM, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ primesTo M, (1 + 2 / (p : ℝ)) :=
      prod_le_prod_of_subset_of_one_le₀ hA (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    _ ≤ _ := by
      refine prod_le_prod₀ (fun p hp => by positivity) ?_
      intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have h0 : (0 : ℝ) < p := by linarith
      have h1 : 0 < (p : ℝ) - 1 := by linarith
      field_simp
      ring_nf
      linarith

private theorem arc_euler_tail (M k : ℕ) (hM : 3 ≤ M) (A : Finset ℕ) (hA : A ⊆ primesTo M) :
    |(∑ T ∈ A.powerset.filter (fun T => T.card ≤ k),
        (-1 : ℝ)^T.card / ∏ p ∈ T, (p : ℝ)) -
      ∏ p ∈ A, (1 - (p : ℝ)⁻¹)| ≤ (M : ℝ)^2 / 2^k := by
  let f := fun T : Finset ℕ => (-1 : ℝ)^T.card / ∏ p ∈ T, (p : ℝ)
  have h : (∏ p ∈ A, (1 - (p : ℝ)⁻¹)) = ∑ T ∈ A.powerset, f T := by
    simp only [sub_eq_add_neg (1 : ℝ), prod_one_add, prod_neg, prod_inv_distrib, f,
      div_eq_mul_inv]
  rw [h, ← sum_filter_add_sum_filter_not A.powerset (fun T => T.card ≤ k) f]
  change |(∑ T ∈ A.powerset.filter (fun T => T.card ≤ k), f T) - _| ≤ _
  rw [sub_add_cancel_left, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (div_le_div_of_nonneg_right (arc_euler M hM A hA) (by positivity)))
  rw [prod_one_add, sum_div]
  refine le_trans (sum_le_sum (g := fun T : Finset ℕ => (∏ p ∈ T, 2 / (p : ℝ)) / 2^k) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
  intro T hT
  have hk : k ≤ T.card := (lt_of_not_ge (mem_filter.mp hT).2).le
  unfold f
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity),
    prod_div_distrib, prod_const, div_right_comm]
  exact div_le_div_of_nonneg_right
    ((one_le_div (by positivity : (0 : ℝ) < 2^k)).mpr
      (pow_le_pow_right₀ (by norm_num) hk)) (by positivity)

private theorem arc_euler_full (M d : ℕ) (D : Finset ℕ)
    (hD : D ⊆ primesTo M) (hd : d = ∏ p ∈ D, p) :
    scaleM M * (∏ p ∈ primesTo M \ D, (1 - (p : ℝ)⁻¹)) / d =
      1 / (Nat.totient d : ℝ) := by
  have hd' : 0 < d := hd.symm ▸ prod_pos fun p hp => (mem_filter.mp (hD hp)).2.pos
  have ht : 0 < Nat.totient d := Nat.totient_pos.mpr hd'
  have hpf : d.primeFactors = D := by
    rw [hd]
    exact Nat.primeFactors_prod fun p hp => (mem_filter.mp (hD hp)).2
  have htot : (Nat.totient d : ℝ) = d * ∏ p ∈ D, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    rw [hpf] at h
    push_cast at h
    exact h
  have hc : scaleM M * (∏ p ∈ primesTo M, (1 - (p : ℝ)⁻¹)) = 1 := by
    rw [scaleM, ← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have h0 : (0 : ℝ) < p := by linarith
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    field_simp
  rw [div_eq_div_iff (by positivity) (by positivity), htot, one_mul]
  rw [← prod_sdiff hD (f := fun p : ℕ => 1 - (p : ℝ)⁻¹)] at hc
  linear_combination (d : ℝ) * hc

/-- The missing Euler factors in the density retain a factor of the inverse modulus. -/
theorem sieveDensity_error (M k d : ℕ) (hM : 3 ≤ M) (D : Finset ℕ)
    (hD : D ⊆ primesTo M) (hd : d = ∏ p ∈ D, p) :
    |sieveDensity M k d D - 1 / (Nat.totient d : ℝ)| ≤ (M : ℝ)^3 / 2^k / d := by
  let A := primesTo M \ D
  have he : sieveDensity M k d D = scaleM M *
      (∑ T ∈ A.powerset.filter (fun T => T.card ≤ k),
        (-1 : ℝ)^T.card / ∏ p ∈ T, (p : ℝ)) / d := by
    unfold sieveDensity
    rw [mul_div_assoc, sum_div]
    refine congrArg (scaleM M * ·) (sum_congr rfl fun T _ => ?_)
    rw [div_div, mul_comm (d : ℝ)]
  have hs := scaleM_bound M hM
  rw [he, ← arc_euler_full M d D hD hd, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_nonneg (zero_le_one.trans hs.1), abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mul_le_mul hs.2 (arc_euler_tail M k hM A sdiff_subset)
    (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

/-- The approximation error is measured only on the chosen progression, while
the density tail is divided by the modulus. -/
theorem smooth_progression (M k a b d y : ℕ) (hM : 3 ≤ M)
    (D : Finset ℕ) (hD : D ⊆ primesTo M) (hd : d = ∏ p ∈ D, p)
    (hy : y < d) (hc : y.Coprime d) :
    |(∑ n ∈ Icc a b with n % d = y, roughWeight M n) -
      ((Icc a b).card : ℝ) / (Nat.totient d : ℝ)| ≤
      (∑ n ∈ Icc a b with n % d = y, |roughWeight M n - truncWeight M k n|) +
      (M : ℝ)^k * M + ((Icc a b).card : ℝ) * (M : ℝ)^3 / 2^k / d := by
  refine (abs_sub_le _ (((Icc a b).card : ℝ) * sieveDensity M k d D) _).trans
    (add_le_add ?_ ?_)
  · refine (abs_sub_le _ (∑ n ∈ Icc a b with n % d = y, truncWeight M k n) _).trans
      (add_le_add ?_ (trunc_progression M k a b d y hM D hD hd hy hc))
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  · rw [show ((Icc a b).card : ℝ) / (Nat.totient d : ℝ) =
        ((Icc a b).card : ℝ) * (1 / (Nat.totient d : ℝ)) by ring,
      ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (sieveDensity_error M k d hM D hD hd)
      (Nat.cast_nonneg (α := ℝ) (Icc a b).card)).trans (le_of_eq (by ring))

end

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable section

private def majorPart (M k d : ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  if (n % d).Coprime d then w n - truncWeight M k n - C else 0

private theorem major_prefix (M k a x d y : ℕ) (hM : 3 ≤ M)
    (D : Finset ℕ) (hD : D ⊆ primesTo M) (hd : d = ∏ p ∈ D, p)
    (hy : y < d) (B C : ℝ) (hB : 0 ≤ B)
    (hC : C = d * (1 / (d.totient : ℝ) - sieveDensity M k d D))
    (hsize : |C| ≤ (M : ℝ)^3 / 2^k)
    (hap : y.Coprime d →
      |(∑ n ∈ Icc a x with n % d = y, w n) - ((Icc a x).card : ℝ) / d.totient| ≤ B) :
    |∑ n ∈ Icc a x with n % d = y, majorPart M k d C n| ≤
      B + (M : ℝ)^k * M + (M : ℝ)^3 / 2^k := by
  let E := (Icc a x).filter (fun n => n % d = y)
  let N : ℝ := (Icc a x).card
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  by_cases hc : y.Coprime d
  · have he : (∑ n ∈ E, majorPart M k d C n) =
        ((∑ n ∈ E, w n) - N / d.totient) -
        ((∑ n ∈ E, truncWeight M k n) - N * sieveDensity M k d D) -
        ((E.card : ℝ) - N / d) * C := by
      have hv : (∑ n ∈ E, majorPart M k d C n) =
          ∑ n ∈ E, (w n - truncWeight M k n - C) := by
        refine sum_congr rfl fun n hn => ?_
        rw [majorPart, (mem_filter.mp hn).2, ite_eq_left hc]
      rw [hv, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hC,
        ← mul_assoc ((E.card : ℝ) - N / d), sub_mul, div_mul_cancel₀ N hd']
      ring
    have hcnt : |(E.card : ℝ) - N / d| ≤ 1 := by
      have hE : E = (Icc a x).filter (fun n => n ≡ y [MOD d]) := by
        ext n
        simp only [E, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hy]
      rw [hE]
      exact arc_residue a x d y (by omega)
    rw [he]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sub _ _).trans (add_le_add (hap hc)
        (trunc_progression M k a x d y hM D hD hd hy hc))
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hcnt).trans hsize
  · have hzero : (∑ n ∈ E, majorPart M k d C n) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      rw [majorPart, (mem_filter.mp hn).2, ite_eq_right hc]
    rw [hzero, abs_zero]
    positivity

private theorem major_outside (M d n : ℕ) (D : Finset ℕ) (hD : D ⊆ primesTo M)
    (hd : d = ∏ p ∈ D, p) (hd' : 0 < d) (hn : ¬ (n % d).Coprime d) :
    roughWeight M n = 0 ∧ w n ≤ if n ∈ Icc 1 d then Real.log d else 0 := by
  have hnc : ¬d.Coprime n := by
    rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · unfold roughWeight
    apply ite_eq_right
    intro h
    apply hnc
    rw [hd, Nat.coprime_prod_left_iff]
    intro p hp
    apply (mem_filter.mp (hD hp)).2.coprime_iff_not_dvd.mpr
    exact fun hpn => h p (hD hp) ((ZMod.natCast_eq_zero_iff n p).mpr hpn)
  · have hlog := Real.log_nonneg (by exact_mod_cast hd' : (1 : ℝ) ≤ d)
    unfold w
    split
    next hp =>
      have hv : n ∣ d := by
        by_contra h
        exact hnc (hp.coprime_iff_not_dvd.mpr h).symm
      have hle := Nat.le_of_dvd hd' hv
      rw [ite_eq_left (mem_Icc.mpr ⟨hp.one_le, hle⟩)]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hle)
    next => split <;> simp [hlog]

private theorem major_remainder (M k a b d : ℕ) (D : Finset ℕ) (hD : D ⊆ primesTo M)
    (hd : d = ∏ p ∈ D, p) (hd' : 0 < d) (C : ℝ) (hsize : |C| ≤ (M : ℝ)^3 / 2^k) :
    (∑ n ∈ Icc a b, |w n - truncWeight M k n - majorPart M k d C n|) ≤
      ((Icc a b).card : ℝ) * ((M : ℝ)^3 / 2^k) +
      (∑ n ∈ Icc a b, |roughWeight M n - truncWeight M k n|) + (d : ℝ) * Real.log d := by
  have hlog := Real.log_nonneg (by exact_mod_cast hd' : (1 : ℝ) ≤ d)
  calc
    _ ≤ ∑ n ∈ Icc a b, ((M : ℝ)^3 / 2^k + |roughWeight M n - truncWeight M k n| +
        (if n ∈ Icc 1 d then Real.log d else 0)) := by
      refine sum_le_sum fun n _ => ?_
      unfold majorPart
      split
      next h =>
        rw [sub_sub_cancel]
        refine hsize.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
          (le_add_of_nonneg_right ?_))
        split <;> simp [hlog]
      next h =>
        obtain ⟨hz, hw⟩ := major_outside M d n D hD hd hd' h
        rw [hz, zero_sub, abs_neg, sub_zero]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (w_nonneg _)]
        linarith [show (0 : ℝ) ≤ (M : ℝ) ^ 3 / (2 : ℝ) ^ k by positivity]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
      apply add_le_add (le_refl _)
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hlog
      have hcard : ((Icc a b).filter (fun n => n ∈ Icc 1 d)).card ≤ d := by
        have hs : (Icc a b).filter (fun n => n ∈ Icc 1 d) ⊆ Icc 1 d :=
          fun n hn => (mem_filter.mp hn).2
        simpa [Nat.card_Icc] using card_le_card hs
      exact_mod_cast hcard

/-- A progression estimate for the prime weights controls the Fourier error near
a rational frequency whose denominator is supported on the sieve primes. -/
theorem major_sum (M k a b d L : ℕ) [NeZero L] (hM : 3 ≤ M)
    (D : Finset ℕ) (hD : D ⊆ primesTo M) (hd : d = ∏ p ∈ D, p)
    (r : ZMod L) (B : ℝ) (hB : 0 ≤ B)
    (hap : ∀ x ∈ Icc a b, ∀ y < d, y.Coprime d →
      |(∑ n ∈ Icc a x with n % d = y, w n) - ((Icc a x).card : ℝ) / d.totient| ≤ B) :
    ‖∑ n ∈ Icc a b, ((w n - truncWeight M k n : ℝ) : ℂ) *
      ZMod.stdAddChar ((n : ZMod L) * r)‖ ≤
      ((d : ℝ) + ((Icc a b).card : ℝ) * ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖) *
        (B + (M : ℝ)^k * M + (M : ℝ)^3 / 2^k) +
      ((Icc a b).card : ℝ) * ((M : ℝ)^3 / 2^k) +
      (∑ n ∈ Icc a b, |roughWeight M n - truncWeight M k n|) + (d : ℝ) * Real.log d := by
  have hd' : 0 < d := hd.symm ▸ prod_pos fun p hp => (mem_filter.mp (hD hp)).2.pos
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd'
  by_cases hab : a ≤ b
  · let C : ℝ := d * (1 / (d.totient : ℝ) - sieveDensity M k d D)
    have hsize : |C| ≤ (M : ℝ)^3 / 2^k := by
      unfold C
      rw [abs_mul, abs_of_nonneg hdR.le, abs_sub_comm, mul_comm]
      exact (le_div_iff₀ hdR).mp (sieveDensity_error M k d hM D hD hd)
    let χ := fun n : ℕ => ZMod.stdAddChar ((n : ZMod L) * r)
    let f := majorPart M k d C
    let g := fun n => w n - truncWeight M k n - f n
    have hf := near_interval a b d L hd' hab r f (B + (M : ℝ)^k * M + (M : ℝ)^3 / 2^k)
      (by positivity) (fun x hx y hy =>
        major_prefix M k a x d y hM D hD hd (mem_range.mp hy) B C hB rfl hsize
          (hap x hx y (mem_range.mp hy)))
    rw [← Nat.card_Icc a b] at hf
    have hg : ‖∑ n ∈ Icc a b, (g n : ℂ) * χ n‖ ≤
        ((Icc a b).card : ℝ) * ((M : ℝ)^3 / 2^k) +
        (∑ n ∈ Icc a b, |roughWeight M n - truncWeight M k n|) + (d : ℝ) * Real.log d := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, χ, AddChar.norm_apply, mul_one]
      exact major_remainder M k a b d D hD hd hd' C hsize
    have he : (∑ n ∈ Icc a b, ((w n - truncWeight M k n : ℝ) : ℂ) * χ n) =
        (∑ n ∈ Icc a b, (f n : ℂ) * χ n) + ∑ n ∈ Icc a b, (g n : ℂ) * χ n := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [← add_mul, ← Complex.ofReal_add]
      unfold g
      rw [add_sub_cancel]
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hf hg).trans (le_of_eq (by ring)))
  · have hlog := Real.log_nonneg (by exact_mod_cast hd' : (1 : ℝ) ≤ d)
    simp only [Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty, norm_zero, card_empty,
      Nat.cast_zero, zero_mul, add_zero]
    positivity

end

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem windows_card (N L t : ℕ) (hh : 1 ≤ H N) (hu : L ≤ 50 * H N) :
    (windows N L t).card ≤ 65 * H N := by
  unfold windows
  refine (card_union_le _ _).trans ?_
  rw [outerWindow, innerWindow, Nat.card_Icc, Nat.card_Icc]
  omega

/-- A near frequency admits a single block bound uniform over every subinterval
of its two windows, using a common cost for all possible denominators. -/
theorem near_block (N L M k j t : ℕ) [NeZero L] (hM : 3 ≤ M) (hn : 2 ≤ N)
    (hh : 1 ≤ H N) (hu : L ≤ 50 * H N) (hj : 0 < j)
    (r : ZMod L) (δ : ℝ) (hd : 0 < δ) (hr : ¬ Far M k r δ)
    (a b : ℕ) (hsub : Icc a b ⊆ windows N L t) :
    let D := M^k
    let g := (M : ℝ)^3 / 2^k
    ‖arcSum r (fun n => w n - truncWeight M k n) a b‖ ≤
      ((D : ℝ) + 65 * H N * δ) * (apCost N L D j t + (D : ℝ) * M + g) +
      65 * (H N : ℝ) * g + (∑ n ∈ windows N L t, |roughWeight M n - truncWeight M k n|) +
      (D : ℝ) * Real.log D := by
  let D := M^k
  let g := (M : ℝ)^3 / 2^k
  unfold Far at hr
  push Not at hr
  obtain ⟨T, hT, hk, hnear⟩ := hr
  have ht : T ⊆ primesTo M := mem_powerset.mp hT
  let d := ∏ p ∈ T, p
  have hd₁ : 1 ≤ d := by
    change 0 < ∏ p ∈ T, p
    exact prod_pos fun p hp => (mem_filter.mp (ht hp)).2.pos
  have hd₂ : d ≤ D := by
    calc
      d ≤ ∏ _p ∈ T, M := by
        refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
        exact fun p hp => (mem_Icc.mp (mem_filter.mp (ht hp)).1).2
      _ = M^T.card := prod_const _
      _ ≤ D := Nat.pow_le_pow_right (by omega : 0 < M) hk
  have hap (x : ℕ) (hx : x ∈ Icc a b) (y : ℕ) (hy : y < d) (hc : y.Coprime d) :
      |(∑ n ∈ Icc a x with n % d = y, w n) - ((Icc a x).card : ℝ) / d.totient| ≤
        apCost N L D j t :=
    apCost_spec N L D j t d y a x hn hj (mem_Icc.mpr ⟨hd₁, hd₂⟩) hy hc
      ((Icc_subset_Icc le_rfl (mem_Icc.mp hx).2).trans hsub)
  have hcost := apCost_nonneg N L D j t
  have hmaj := major_sum M k a b d L hM T ht rfl r _ hcost hap
  have he : (M : ℝ)^k = (D : ℝ) := (Nat.cast_pow M k).symm
  rw [he] at hmaj
  have hlen : ((Icc a b).card : ℝ) ≤ 65 * H N := by
    exact_mod_cast (card_le_card hsub).trans (windows_card N L t hh hu)
  have hD : (d : ℝ) ≤ D := by exact_mod_cast hd₂
  have hdlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd₁)
  have hg : 0 ≤ g := by unfold g; positivity
  have hδ : ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖ ≤ δ := hnear.le
  refine hmaj.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · exact mul_le_mul_of_nonneg_right
      (add_le_add hD ((mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hlen hd.le))) (by positivity)
  · exact mul_le_mul_of_nonneg_right hlen hg
  · exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  · exact mul_le_mul hD (Real.log_le_log (Nat.cast_pos.mpr hd₁) hD) hdlog (Nat.cast_nonneg _)

end BilateralAnchor
