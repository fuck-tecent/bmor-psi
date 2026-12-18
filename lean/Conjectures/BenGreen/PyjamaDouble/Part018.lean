import Conjectures.BenGreen.PyjamaDouble.Part017

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)











namespace OMA.Port25

open Complex ComplexConjugate



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rpow_neg_hundred {ε : ℝ} (hε : 0 < ε) : ε ^ (-(100 : ℝ)) = (1 / ε) ^ 100 := by
  rw [Real.rpow_neg hε.le, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div, inv_pow]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ηKL_hundred {ε : ℝ} (hε : 0 < ε) : ηKL 100 ε = (5 : ℝ) ^ (-((1 / ε) ^ 100)) := by
  unfold ηKL; rw [rpow_neg_hundred hε]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ηKL_rpow_neg_five {ε : ℝ} (hε : 0 < ε) :
    ηKL 100 ε ^ (-5 : ℝ) = (5 : ℝ) ^ (5 * (1 / ε) ^ 100) := by
  rw [ηKL_hundred hε, ← Real.rpow_mul (by norm_num)]
  congr 1; ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pn_small {p : ℕ} (hp5 : 5 ≤ p) (hp13 : p ≤ 13) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) :
    ((pn p ⌈1 / ε⌉₊ : ℕ) : ℝ) + 4 ≤ 5 / 2 * (1 / ε) ^ 100 := by
  set u := 1 / ε with hu
  have hu10 : 10 < u := by rw [hu, lt_div_iff₀ hε]; linarith
  set K := ⌈u⌉₊ with hK
  have hK1 : (1 : ℝ) < K := lt_of_lt_of_le (by linarith) (Nat.le_ceil u)
  have hK2 : 2 ≤ K := by
    have : 1 < K := by exact_mod_cast hK1
    omega
  have hKu : (K : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ u)
    linarith
  have hnat := pn_add_four_le p K hp5 hK2
  have h1 : ((pn p K + 4 : ℕ) : ℝ) ≤ ((25 * (p ^ 40 * K ^ 24) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at h1
  have hp' : (p : ℝ) ≤ 13 := by exact_mod_cast hp13
  have h2 : (p : ℝ) ^ 40 ≤ 13 ^ 40 := pow_le_pow_left₀ (by positivity) hp' 40
  have h3 : (K : ℝ) ^ 24 ≤ (2 * u) ^ 24 := pow_le_pow_left₀ (by positivity) hKu 24
  have hu76 : (10 : ℝ) ^ 76 ≤ u ^ 76 := pow_le_pow_left₀ (by norm_num) hu10.le 76
  have hnum : (25 : ℝ) * 13 ^ 40 * 2 ^ 24 ≤ 5 / 2 * 10 ^ 76 := by norm_num
  have hu24 : (0 : ℝ) ≤ u ^ 24 := by positivity
  calc ((pn p K : ℕ) : ℝ) + 4 ≤ 25 * ((p : ℝ) ^ 40 * (K : ℝ) ^ 24) := h1
    _ ≤ 25 * ((13 : ℝ) ^ 40 * (2 * u) ^ 24) := by gcongr
    _ = 25 * 13 ^ 40 * 2 ^ 24 * u ^ 24 := by ring
    _ ≤ 5 / 2 * 10 ^ 76 * u ^ 24 := by gcongr
    _ ≤ 5 / 2 * u ^ 76 * u ^ 24 := by gcongr
    _ = 5 / 2 * u ^ 100 := by ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sqrt_two_mul_le {g ε : ℝ} (hg0 : 0 ≤ g) (hε : 0 < ε) (h : g ^ 2 ≤ ε ^ 2 / 125) :
    Real.sqrt 2 * g ≤ ε / 2 := by
  have h2 : (Real.sqrt 2 * g) ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sqrt_pow_sq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (Real.sqrt x ^ k) ^ 2 = x ^ k := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_cellGen_sq {π ρ : GaussianInt} {p : ℕ} (hπ : DigitPrime π p) (n α β : ℕ) :
    ‖cellGen π ρ n α β‖ ^ 2 = (p : ℝ) ^ α * (ρ.norm : ℝ) ^ β / (p : ℝ) ^ n := by
  have hρn : ‖((star ρ : GaussianInt) : ℂ)‖ = Real.sqrt (ρ.norm : ℝ) := by
    rw [norm_toComplex, Zsqrtd.norm_conj]
  unfold cellGen
  rw [norm_div, norm_mul, Complex.norm_pow, Complex.norm_pow, Complex.norm_pow,
    hπ.norm_toComplex_star_π, hπ.norm_toComplex_π, hρn, div_pow, mul_pow,
    sqrt_pow_sq (Nat.cast_nonneg p), sqrt_pow_sq (Nat.cast_nonneg p),
    sqrt_pow_sq (by exact_mod_cast GaussianInt.norm_nonneg ρ)]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_cellGen_sq' {π ρ : GaussianInt} {p : ℕ} (hπ : DigitPrime π p) {n α β A : ℕ}
    (hnA : α + A = n) :
    ‖cellGen π ρ n α β‖ ^ 2 = (ρ.norm : ℝ) ^ β / (p : ℝ) ^ A := by
  rw [norm_cellGen_sq hπ, ← hnA, pow_add]
  have hp0 : (p : ℝ) ^ α ≠ 0 := pow_ne_zero _ (by exact_mod_cast hπ.prime.ne_zero)
  field_simp


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_cellGen_sq_le {π ρ : GaussianInt} {p : ℕ} (hπ : DigitPrime π p) (hp5 : 5 ≤ p)
    (hρn : (ρ.norm : ℝ) ≤ (p : ℝ) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ‖cellGen π ρ (pn p ⌈1 / ε⌉₊) (pα p ⌈1 / ε⌉₊) (pS p ⌈1 / ε⌉₊)‖ ^ 2 ≤ ε ^ 2 / 125 := by
  set K := ⌈1 / ε⌉₊ with hK
  rw [norm_cellGen_sq' hπ (A := pA p K) (by unfold pα; have := pA_le_pn p K; omega)]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hπ.prime.pos
  have hpc : (K : ℝ) ≤ (p : ℝ) ^ pc p K := by exact_mod_cast le_pow_pc p K (by omega)
  have hKe : 1 / ε ≤ K := Nat.le_ceil _
  have hA : (p : ℝ) ^ pA p K = ((p : ℝ) ^ 2) ^ pS p K * ((p : ℝ) ^ pc p K) ^ 2 * (p : ℝ) ^ 3 := by
    unfold pA; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
  rw [hA, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (ρ.norm : ℝ) ^ pS p K ≤ ((p : ℝ) ^ 2) ^ pS p K :=
    pow_le_pow_left₀ (by exact_mod_cast GaussianInt.norm_nonneg ρ) hρn _
  have h2 : (125 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    nlinarith
  have h3 : 1 ≤ ε ^ 2 * ((p : ℝ) ^ pc p K) ^ 2 := by
    have : 1 ≤ ε * (p : ℝ) ^ pc p K := by
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp
        _ ≤ ε * K := by gcongr
        _ ≤ ε * (p : ℝ) ^ pc p K := by gcongr
    nlinarith
  have hq : (0 : ℝ) ≤ ((p : ℝ) ^ 2) ^ pS p K := by positivity
  calc (ρ.norm : ℝ) ^ pS p K * 125 ≤ ((p : ℝ) ^ 2) ^ pS p K * 125 := by gcongr
    _ ≤ ((p : ℝ) ^ 2) ^ pS p K * ((p : ℝ) ^ 3 * (ε ^ 2 * ((p : ℝ) ^ pc p K) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hq; nlinarith
    _ = ε ^ 2 * (((p : ℝ) ^ 2) ^ pS p K * ((p : ℝ) ^ pc p K) ^ 2 * (p : ℝ) ^ 3) := by ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_cellGen_ge {π ρ : GaussianInt} {p : ℕ} (hπ : DigitPrime π p) (hp13 : p ≤ 13)
    (hρ1 : 1 ≤ (ρ.norm : ℝ)) {n α β A : ℕ} (hnA : α + A = n) :
    (1 / 5 : ℝ) ^ A ≤ ‖cellGen π ρ n α β‖ := by
  have hsq := norm_cellGen_sq' hπ (ρ := ρ) (β := β) hnA
  have hpr : (0 : ℝ) < p := by exact_mod_cast hπ.prime.pos
  have h1 : ((1 / 5 : ℝ) ^ A) ^ 2 ≤ ‖cellGen π ρ n α β‖ ^ 2 := by
    rw [hsq, ← pow_mul, le_div_iff₀ (by positivity)]
    have hp' : (p : ℝ) ≤ 25 := by have : (p : ℝ) ≤ 13 := by exact_mod_cast hp13
                                  linarith
    have h2 : (p : ℝ) ^ A ≤ 25 ^ A := pow_le_pow_left₀ hpr.le hp' A
    have h3 : (1 : ℝ) ≤ (ρ.norm : ℝ) ^ β := one_le_pow₀ hρ1
    have h4 : (1 / 5 : ℝ) ^ (A * 2) * 25 ^ A = 1 := by
      rw [mul_comm A 2, pow_mul, ← mul_pow]; norm_num
    calc (1 / 5 : ℝ) ^ (A * 2) * (p : ℝ) ^ A ≤ (1 / 5 : ℝ) ^ (A * 2) * 25 ^ A := by gcongr
      _ = 1 := h4
      _ ≤ (ρ.norm : ℝ) ^ β := h3
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h1




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_n4_lt {p : ℕ} (hp5 : 5 ≤ p) (hp13 : p ≤ 13) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) :
    ((p ^ (pn p ⌈1 / ε⌉₊ + 4) : ℕ) : ℝ) < 100 * ηKL 100 ε ^ (-5 : ℝ) := by
  set n := pn p ⌈1 / ε⌉₊
  have hsmall := pn_small hp5 hp13 hε hε1
  rw [ηKL_rpow_neg_five hε]
  have hp' : (p : ℝ) ≤ 25 := by
    have : (p : ℝ) ≤ 13 := by exact_mod_cast hp13
    linarith
  have h1 : ((p ^ (n + 4) : ℕ) : ℝ) ≤ (25 : ℝ) ^ (n + 4) := by
    push_cast; exact pow_le_pow_left₀ (by positivity) hp' _
  have h2 : (25 : ℝ) ^ (n + 4) = (5 : ℝ) ^ ((2 * (n + 4) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]; norm_num
  have h3 : (5 : ℝ) ^ ((2 * (n + 4) : ℕ) : ℝ) ≤ (5 : ℝ) ^ (5 * (1 / ε) ^ 100) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have h4 : (0 : ℝ) < (5 : ℝ) ^ (5 * (1 / ε) ^ 100) := by positivity
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma budget_A {p K : ℕ} (hp5 : 5 ≤ p) : pA p K + 4 + pn p K ≤ p ^ (pn p K + 4) := by
  have hA := pA_le_pn p K
  have h1 : pn p K + 4 < 2 ^ (pn p K + 4) := Nat.lt_two_pow_self
  have h2 : 2 ^ (pn p K + 4) * 2 ≤ p ^ (pn p K + 4) := by
    calc 2 ^ (pn p K + 4) * 2 ≤ 2 ^ (pn p K + 4) * 2 ^ (pn p K + 4) := by
          apply Nat.mul_le_mul_left; exact Nat.le_self_pow (by omega) 2
      _ = 4 ^ (pn p K + 4) := by rw [← mul_pow]; norm_num
      _ ≤ p ^ (pn p K + 4) := Nat.pow_le_pow_left (by omega) _
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma budget_T {p K : ℕ} (hp5 : 5 ≤ p) :
    (p - 1) * p ^ (pn p K + 3) + pS p K ≤ p ^ (pn p K + 4) := by
  have hS := pS_le p K
  have hℓ : pℓ p K ≤ pn p K + 3 := by unfold pn; omega
  have h1 : p ^ pℓ p K ≤ p ^ (pn p K + 3) := Nat.pow_le_pow_right (by omega) hℓ
  have h2 : p ^ (pn p K + 4) = (p - 1) * p ^ (pn p K + 3) + p ^ (pn p K + 3) := by
    set X := p ^ (pn p K + 3) with hX
    have h3 : p ^ (pn p K + 4) = p * X := by rw [hX, ← pow_succ']
    have h4 : (p - 1) * X + X = ((p - 1) + 1) * X := by ring
    rw [h3, h4, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ηKL_le_five_pow_neg {p : ℕ} (hp5 : 5 ≤ p) (hp13 : p ≤ 13) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 / 10) : ηKL 100 ε ≤ (1 / 5 : ℝ) ^ pA p ⌈1 / ε⌉₊ := by
  have hsmall := pn_small hp5 hp13 hε hε1
  have hA : (pA p ⌈1 / ε⌉₊ : ℝ) * 8 ≤ pn p ⌈1 / ε⌉₊ := by
    have : pA p ⌈1 / ε⌉₊ * 8 ≤ pn p ⌈1 / ε⌉₊ := by unfold pn; omega
    exact_mod_cast this
  have h5 : (1 / 5 : ℝ) ^ pA p ⌈1 / ε⌉₊ = (5 : ℝ) ^ (-(pA p ⌈1 / ε⌉₊ : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [ηKL_hundred hε, h5]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hu : (0 : ℝ) ≤ (1 / ε) ^ 100 := by positivity
  linarith



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem case_core {π ρ : GaussianInt} {p : ℕ} (hπ : DigitPrime π p) (hp5 : 5 ≤ p) (hp13 : p ≤ 13)
    (hρ1 : ¬ π ∣ ρ) (hρ2 : ¬ π ∣ star ρ) (hρ4 : ¬ star π ∣ star ρ)
    (hρ0 : ((star ρ : GaussianInt) : ℂ) ≠ 0) (hρn : (ρ.norm : ℝ) ≤ (p : ℝ) ^ 2)
    (hρn1 : 1 ≤ (ρ.norm : ℝ))
    (hordA : ∀ k, 2 ≤ k → orderOf (hπ.mult (star ρ) k) = (p - 1) * p ^ (k - 1))
    (hordB : ∀ n ℓ, 2 ≤ n → 1 ≤ ℓ →
      orderOf (((hπ.mult ρ n).val : ℕ) : ZMod (p ^ ℓ)) = (p - 1) * p ^ (ℓ - 1))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) (w : ℂ) (q : GaussianInt) {N₀ a₁ b₁ a₂ b₂ v : ℕ}
    (ha₁ : a₁ ≤ N₀) (hb₁ : b₁ ≤ N₀) (ha₂ : a₂ ≤ N₀) (hb₂ : b₂ ≤ N₀)
    (hdiv : ∀ E : ℕ, (E : ℝ) < 100 * ηKL 100 ε ^ (-5 : ℝ) →
      ∃ q₂ : GaussianInt, ¬ star π ∣ q₂ ∧ q = star π ^ v * star ρ ^ E * q₂)
    (hclose : ‖(q : ℂ) - (((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a₁ *
          ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b₁ -
        ((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a₂ *
          ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b₂) * w‖ ≤ ηKL 100 ε / 10) :
    ∃ a b : ℕ, (a : ℝ) ≤ N₀ + v + 100 * ηKL 100 ε ^ (-5 : ℝ) ∧
      (b : ℝ) ≤ N₀ + 100 * ηKL 100 ε ^ (-5 : ℝ) ∧
      ∃ k : ℤ, |(((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a *
        ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b * w).re - k| < ε := by
  set K := ⌈1 / ε⌉₊ with hK
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) (Nat.le_ceil (1 / ε))
    exact_mod_cast this
  have hn2 : 2 ≤ pn p K := by unfold pn; have := pℓ_ge p K; omega
  have hℓ1 : 1 ≤ pℓ p K := by have := pℓ_ge p K; omega
  set E := (p - 1) * p ^ (pn p K + 3) + pS p K with hE
  have hM := pow_n4_lt hp5 hp13 hε hε1
  have hEM : E ≤ p ^ (pn p K + 4) := budget_T hp5
  have hAM : pA p K + 4 + pn p K ≤ p ^ (pn p K + 4) := budget_A hp5
  have hEreal : (E : ℝ) < 100 * ηKL 100 ε ^ (-5 : ℝ) := by
    have : (E : ℝ) ≤ ((p ^ (pn p K + 4) : ℕ) : ℝ) := by exact_mod_cast hEM
    linarith
  obtain ⟨q₂, hq₂, hqeq⟩ := hdiv E hEreal
  
  set g := cellGen π ρ (pn p K) (pα p K) (pS p K) with hg
  have hαA : pα p K + pA p K = pn p K := by unfold pα; have := pA_le_pn p K; omega
  have hglow : (1 / 5 : ℝ) ^ pA p K ≤ ‖g‖ := norm_cellGen_ge hπ hp13 hρn1 hαA
  have hηA := ηKL_le_five_pow_neg hp5 hp13 hε hε1
  have hgpos : 0 < ‖g‖ := lt_of_lt_of_le (by positivity) hglow
  have he' : ‖(((star π) ^ v * (star ρ) ^ E * q₂ : GaussianInt) : ℂ) -
      (((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a₁ *
          ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b₁ -
        ((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a₂ *
          ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b₂) * w‖ < 21 / 50 * ‖g‖ := by
    rw [← hqeq]
    have hη0 : 0 < ηKL 100 ε := ηKL_pos 100 ε
    linarith
  have hgε : Real.sqrt 2 * ‖g‖ ≤ ε / 2 :=
    sqrt_two_mul_le (norm_nonneg _) hε (norm_cellGen_sq_le hπ hp5 hρn hε)
  have hH : 2 ≤ (pH K : ℝ) * ε ^ 2 := by
    have hKe : 1 / ε ≤ K := Nat.le_ceil _
    have h1 : 1 ≤ (K : ℝ) * ε := by
      calc (1 : ℝ) = (1 / ε) * ε := by field_simp
        _ ≤ K * ε := by gcongr
    unfold pH; push_cast; nlinarith
  have hHL : 25 * pH K ^ 3 < 4 * p ^ pL p K := pH_cube_lt p K hp5 hK1
  have hA4 := hordA (pn p K + 4) (by omega)
  rw [show pn p K + 4 - 1 = pn p K + 3 by omega] at hA4
  obtain ⟨a, b, ha, hb, k, hk⟩ := hπ.minor_arc_core hp5 hρ1 hρ2 hρ4 hρ0
    (n := pn p K) (α := pα p K) (β := pS p K) (A := pA p K) (L := pL p K) (ℓ := pℓ p K)
    (S := pS p K) (H := pH K) (pL_pos p K) rfl rfl le_rfl rfl rfl hA4
    (hordB (pn p K) (pℓ p K) hn2 hℓ1) hε hH hHL hgε w ha₁ hb₁ ha₂ hb₂ le_rfl hq₂ he'
  refine ⟨a, b, ?_, ?_, k, hk⟩
  · have h1 : (a : ℝ) ≤ N₀ + v + ((pA p K + 4 + pn p K : ℕ) : ℝ) := by
      have : a ≤ N₀ + v + (pA p K + 4 + pn p K) := by omega
      exact_mod_cast this
    have h2 : ((pA p K + 4 + pn p K : ℕ) : ℝ) ≤ ((p ^ (pn p K + 4) : ℕ) : ℝ) := by
      exact_mod_cast hAM
    linarith
  · have h1 : (b : ℝ) ≤ N₀ + (E : ℝ) := by
      have : b ≤ N₀ + E := by omega
      exact_mod_cast this
    have h2 : (E : ℝ) ≤ ((p ^ (pn p K + 4) : ℕ) : ℝ) := by exact_mod_cast hEM
    linarith



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma decomp_pow {a b q : GaussianInt} (ha : Prime a) (hcop : IsCoprime a b) (hq : q ≠ 0)
    {E : ℕ} (hE : b ^ E ∣ q) : ∃ q₂, ¬ a ∣ q₂ ∧ q = a ^ multiplicity a q * b ^ E * q₂ := by
  have hf : FiniteMultiplicity a q := FiniteMultiplicity.of_not_isUnit ha.not_isUnit hq
  set v := multiplicity a q with hv
  have hdvd : a ^ v ∣ q := pow_multiplicity_dvd a q
  obtain ⟨q₁, hq₁⟩ := hdvd
  have hnd : ¬ a ∣ q₁ := by
    rintro ⟨c, hc⟩
    apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self v)
    exact ⟨c, by rw [hq₁, hc, pow_succ]; ring⟩
  have hb : b ^ E ∣ q₁ := by
    have h1 : b ^ E ∣ a ^ v * q₁ := hq₁ ▸ hE
    exact (hcop.symm.pow).dvd_of_dvd_mul_left h1
  obtain ⟨q₂, hq₂⟩ := hb
  refine ⟨q₂, fun h => hnd (by rw [hq₂]; exact dvd_mul_of_dvd_right h _), ?_⟩
  rw [hq₁, hq₂]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma size5_eq {q : GaussianInt} (hq : q ≠ 0) :
    size5 q = (5 : ℝ) ^ (-(multiplicity gPb q : ℝ)) := by
  unfold size5; rw [if_neg hq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma size13_eq {q : GaussianInt} (hq : q ≠ 0) :
    size13 q = (13 : ℝ) ^ (-(multiplicity gQb q : ℝ)) := by
  unfold size13; rw [if_neg hq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma le_logb_of_rpow_neg {b ϖ : ℝ} (hb : 1 < b) (hϖ : 0 < ϖ) {v : ℕ}
    (h : ϖ ≤ b ^ (-(v : ℝ))) : (v : ℝ) ≤ Real.logb b ϖ⁻¹ := by
  rw [Real.le_logb_iff_rpow_le hb (inv_pos.mpr hϖ)]
  rw [Real.rpow_neg (by linarith)] at h
  have hpos : 0 < b ^ (v : ℝ) := by positivity
  rw [le_inv_comm₀ hϖ hpos] at h
  exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gPb_not_dvd_gQb : ¬ gPb ∣ gQb := by
  rintro ⟨c, hc⟩
  apply gP_not_dvd_gQ
  refine ⟨star c, ?_⟩
  have := congrArg star hc
  rwa [star_gQb, star_mul, star_gPb, mul_comm] at this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQb_not_dvd_gPb : ¬ gQb ∣ gPb := by
  rintro ⟨c, hc⟩
  apply gQ_not_dvd_gP
  refine ⟨star c, ?_⟩
  have := congrArg star hc
  rwa [star_gPb, star_mul, star_gQb, mul_comm] at this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma natCast_val_eq {m : ℕ} [NeZero m] (a : ZMod m) : ((a.val : ℕ) : ZMod m) = a :=
  ZMod.natCast_zmod_val a




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem kl57With_100 : KL57With 100 := by
  intro ε ϖ hε0 hε1 hϖ0 hϖ1 N₀ s₁ t₁ s₂ t₂ w q hs₁ ht₁ hs₂ ht₂ hlow hup hclose
  have h5n := size5_nonneg q
  have h13n := size13_nonneg q
  have hq : q ≠ 0 := by
    rintro rfl
    simp only [size5, size13, ite_true] at hlow
    linarith
  have hlog0 : 0 ≤ Real.logb 5 ϖ⁻¹ :=
    Real.logb_nonneg (by norm_num) (by rw [le_inv_comm₀ one_pos hϖ0]; linarith)
  set X := 100 * ηKL 100 ε ^ (-5 : ℝ) with hX
  have hX0 : 0 ≤ X := mul_nonneg (by norm_num) (Real.rpow_nonneg (ηKL_pos 100 ε).le _)
  have hδ : δKL 100 ε = (13 : ℝ) ^ (-X) := rfl
  by_cases h513 : size13 q ≤ size5 q
  · 
    set v := multiplicity gPb q with hv
    have hvϖ : (v : ℝ) ≤ Real.logb 5 ϖ⁻¹ := by
      apply le_logb_of_rpow_neg (by norm_num) hϖ0
      rw [← size5_eq hq]; linarith
    have hdiv : ∀ E : ℕ, (E : ℝ) < X →
        ∃ q₂ : GaussianInt, ¬ star gP ∣ q₂ ∧ q = star gP ^ v * star gQ ^ E * q₂ := by
      intro E hE
      have hlt : size13 q < 1 / (13 : ℝ) ^ E := by
        have h1 : (13 : ℝ) ^ (-X) < (13 : ℝ) ^ (-(E : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        have hE' : (13 : ℝ) ^ (-(E : ℝ)) = 1 / (13 : ℝ) ^ E := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
        rw [hE', ← hδ] at h1
        linarith
      exact decomp_pow prime_gPb isCoprime_gPb_gQb hq (dvd_of_size13_lt hlt)
    have hordA : ∀ k, 2 ≤ k → orderOf (digitPrime_P.mult (star gQ) k) = (5 - 1) * 5 ^ (k - 1) := by
      intro k hk
      have : NeZero (5 ^ k) := ⟨by positivity⟩
      have := orderOf_mult_P_Qb (n := k) (k := k) hk (by omega)
      rwa [natCast_val_eq] at this
    have hordB : ∀ n ℓ, 2 ≤ n → 1 ≤ ℓ →
        orderOf (((digitPrime_P.mult gQ n).val : ℕ) : ZMod (5 ^ ℓ)) = (5 - 1) * 5 ^ (ℓ - 1) :=
      fun n ℓ hn hℓ => orderOf_mult_P_Q hn hℓ
    obtain ⟨a, b, ha, hb, k, hk⟩ := case_core digitPrime_P le_rfl (by norm_num) gP_not_dvd_gQ
      gP_not_dvd_gQb gPb_not_dvd_gQb gQb_ne_zero (by rw [norm_gQ]; norm_num)
      (by rw [norm_gQ]; norm_num) hordA hordB hε0 hε1 w q hs₁ ht₁ hs₂ ht₂ hdiv hclose
    exact ⟨a, b, by linarith, by linarith, k, hk⟩
  · 
    push Not at h513
    set v := multiplicity gQb q with hv
    have hvϖ : (v : ℝ) ≤ Real.logb 5 ϖ⁻¹ := by
      apply le_logb_of_rpow_neg (by norm_num) hϖ0
      have h1 : ϖ ≤ size13 q := by linarith
      rw [size13_eq hq] at h1
      have h2 : (13 : ℝ) ^ (-(v : ℝ)) ≤ (5 : ℝ) ^ (-(v : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
        apply inv_anti₀ (by positivity)
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (Nat.cast_nonneg _)
      linarith
    have hdiv : ∀ E : ℕ, (E : ℝ) < X →
        ∃ q₂ : GaussianInt, ¬ star gQ ∣ q₂ ∧ q = star gQ ^ v * star gP ^ E * q₂ := by
      intro E hE
      have hlt : size5 q < 1 / (5 : ℝ) ^ E := by
        have h1 : (13 : ℝ) ^ (-X) ≤ (5 : ℝ) ^ (-X) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
          apply inv_anti₀ (by positivity)
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) hX0
        have h2 : (5 : ℝ) ^ (-X) < (5 : ℝ) ^ (-(E : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        have hE' : (5 : ℝ) ^ (-(E : ℝ)) = 1 / (5 : ℝ) ^ E := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
        rw [hE'] at h2
        rw [← hδ] at h1
        linarith
      exact decomp_pow prime_gQb isCoprime_gPb_gQb.symm hq (dvd_of_size5_lt hlt)
    have hordA : ∀ k, 2 ≤ k →
        orderOf (digitPrime_Q.mult (star gP) k) = (13 - 1) * 13 ^ (k - 1) := by
      intro k hk
      have : NeZero (13 ^ k) := ⟨by positivity⟩
      have := orderOf_mult_Q_Pb (n := k) (k := k) hk (by omega)
      rwa [natCast_val_eq] at this
    have hordB : ∀ n ℓ, 2 ≤ n → 1 ≤ ℓ →
        orderOf (((digitPrime_Q.mult gP n).val : ℕ) : ZMod (13 ^ ℓ)) =
          (13 - 1) * 13 ^ (ℓ - 1) :=
      fun n ℓ hn hℓ => orderOf_mult_Q_P hn hℓ
    have hrot : ∀ s t : ℕ, rot s t = ((gQ : ℂ) / ((star gQ : GaussianInt) : ℂ)) ^ t *
        ((gP : ℂ) / ((star gP : GaussianInt) : ℂ)) ^ s := by
      intro s t; unfold rot θ5 θ13; rw [star_gP, star_gQ]; ring
    rw [hrot s₁ t₁, hrot s₂ t₂] at hclose
    obtain ⟨a, b, ha, hb, k, hk⟩ := case_core digitPrime_Q (by norm_num) le_rfl gQ_not_dvd_gP
      gQ_not_dvd_gPb gQb_not_dvd_gPb gPb_ne_zero (by rw [norm_gP]; norm_num)
      (by rw [norm_gP]; norm_num) hordA hordB hε0 hε1 w q ht₁ hs₁ ht₂ hs₂ hdiv hclose
    refine ⟨b, a, by linarith, by linarith, k, ?_⟩
    rw [hrot b a]
    exact hk


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem kl57 : KL57 := ⟨100, by norm_num, kl57With_100⟩

end OMA.Port25
