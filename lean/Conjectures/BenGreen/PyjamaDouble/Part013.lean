import Conjectures.BenGreen.PyjamaDouble.Part012

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)













namespace OMA.Port25

open Complex ComplexConjugate



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gaussFloor_add_intCast (m : GaussianInt) (z : ℂ) :
    gaussFloor ((m : ℂ) + z) = m + gaussFloor z := by
  have hre : ((m : ℂ) + z).re = ((m.re : ℤ) : ℝ) + z.re := by
    rw [add_re, ← GaussianInt.intCast_re]
  have him : ((m : ℂ) + z).im = ((m.im : ℤ) : ℝ) + z.im := by
    rw [add_im, ← GaussianInt.intCast_im]
  ext
  · simp only [gaussFloor, Zsqrtd.re_add]; rw [hre, Int.floor_intCast_add]
  · simp only [gaussFloor, Zsqrtd.im_add]; rw [him, Int.floor_intCast_add]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gaussFloor_half_add {u : ℂ} (hu : ‖u‖ < 1 / 2) : gaussFloor ((1 + I) / 2 + u) = 0 := by
  have h1 : |u.re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm u) hu
  have h2 : |u.im| < 1 / 2 := lt_of_le_of_lt (Complex.abs_im_le_norm u) hu
  rw [abs_lt] at h1 h2
  ext
  · simp only [gaussFloor, Zsqrtd.re_zero]
    rw [Int.floor_eq_zero_iff]
    simp only [add_re, div_re, one_re, I_re, normSq_ofNat, Set.mem_Ico]
    norm_num; constructor <;> linarith
  · simp only [gaussFloor, Zsqrtd.im_zero]
    rw [Int.floor_eq_zero_iff]
    simp only [add_im, div_im, one_im, I_im, normSq_ofNat, Set.mem_Ico]
    norm_num; constructor <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_sub_gRound_lt_one (x : ℂ) : ‖x - gRound x‖ < 1 := by
  have h1 := frac_mem x.re
  have h2 := frac_mem x.im
  rw [Complex.norm_def, Complex.normSq_apply]
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  simp only [sub_re, sub_im, gRound_re, gRound_im]
  apply Real.sqrt_lt_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  nlinarith

namespace DigitPrime

variable {π : GaussianInt} {p : ℕ} (hπ : DigitPrime π p)
include hπ


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exists_coprime_near (c : ℂ) : ∃ W : GaussianInt, ¬ star π ∣ W ∧ ‖c - W‖ < 2 := by
  have h1 := norm_sub_gRound_lt_one c
  by_cases hdvd : star π ∣ gRound c
  · refine ⟨gRound c + 1, ?_, ?_⟩
    · intro h
      have h1' : star π ∣ (1 : GaussianInt) := (dvd_add_right hdvd).mp h
      have hu : IsUnit (star π) := isUnit_of_dvd_one h1'
      have : IsUnit π := by simpa using hu.star
      exact hπ.prime_π.not_isUnit this
    · calc ‖c - ((gRound c + 1 : GaussianInt) : ℂ)‖ = ‖(c - gRound c) - 1‖ := by
            rw [map_add, map_one]; ring_nf
        _ ≤ ‖c - gRound c‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ < 2 := by rw [norm_one]; linarith
  · exact ⟨gRound c, hdvd, by linarith⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_toComplex_π : ‖(π : ℂ)‖ = Real.sqrt p := by
  rw [norm_toComplex, hπ.norm]; norm_cast

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_toComplex_star_π : ‖((star π : GaussianInt) : ℂ)‖ = Real.sqrt p := by
  rw [GaussianInt.toComplex_star, Complex.norm_conj, hπ.norm_toComplex_π]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_sigma : ‖(π : ℂ) / ((star π : GaussianInt) : ℂ)‖ = 1 := by
  rw [norm_div, hπ.norm_toComplex_π, hπ.norm_toComplex_star_π,
    div_self (Real.sqrt_pos.mpr (by exact_mod_cast hπ.prime.pos)).ne']


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_shift_mul_norm_cellGen {ρ : GaussianInt} (hρ0 : ((star ρ : GaussianInt) : ℂ) ≠ 0)
    {n α β D : ℕ} (hD : D + α = n + 4) :
    ‖((star π : GaussianInt) : ℂ) ^ D / ((star ρ : GaussianInt) : ℂ) ^ β‖ *
      ‖cellGen π ρ n α β‖ = (p : ℝ) ^ 2 := by
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hπ.prime.pos)).ne'
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
  have h1 : ‖((star π : GaussianInt) : ℂ) ^ D‖ = Real.sqrt p ^ D := by
    rw [Complex.norm_pow, hπ.norm_toComplex_star_π]
  have h2 : ‖((star π : GaussianInt) : ℂ) ^ α‖ = Real.sqrt p ^ α := by
    rw [Complex.norm_pow, hπ.norm_toComplex_star_π]
  have h3 : ‖(π : ℂ) ^ n‖ = Real.sqrt p ^ n := by rw [Complex.norm_pow, hπ.norm_toComplex_π]
  set X := ‖((star ρ : GaussianInt) : ℂ) ^ β‖ with hX
  have hX0 : X ≠ 0 := by rw [hX, Complex.norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hρ0)
  have hsn : Real.sqrt p ^ n ≠ 0 := pow_ne_zero _ hsp
  unfold cellGen
  rw [norm_div, norm_div, norm_mul, h1, h2, h3, ← hX]
  calc Real.sqrt p ^ D / X * (Real.sqrt p ^ α * X / Real.sqrt p ^ n)
      = Real.sqrt p ^ (D + α) / Real.sqrt p ^ n := by rw [pow_add]; field_simp
    _ = (p : ℝ) ^ 2 := by
      rw [hD, pow_add, show Real.sqrt p ^ 4 = (Real.sqrt p ^ 2) ^ 2 by ring, hsq]
      field_simp



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ψ_natCast_val (n : ℕ) (l : ZMod (p ^ n)) : hπ.ψ n ((l.val : ℕ) : GaussianInt) = l := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hπ.prime.ne_zero⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma not_star_dvd_self : ¬ star π ∣ π := by
  rintro ⟨y, hy⟩
  apply hπ.not_dvd_star
  refine ⟨star y, ?_⟩
  have h := congrArg star hy
  rw [star_mul, star_star] at h
  rw [h, mul_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma prime_star_π : Prime (star π) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [Zsqrtd.norm_conj, hπ.norm]; simpa using hπ.prime))



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem stepA (hp5 : 5 ≤ p) {ρ : GaussianInt} (hρ1 : ¬ π ∣ ρ)
    (hρ4 : ¬ star π ∣ star ρ) (hρ0 : ((star ρ : GaussianInt) : ℂ) ≠ 0)
    {n α β : ℕ} (hα : α ≤ n)
    (hord : orderOf (hπ.mult (star ρ) (n + 4)) = (p - 1) * p ^ (n + 3))
    {v E : ℕ} (hE : (p - 1) * p ^ (n + 3) + β ≤ E) {q₂ : GaussianInt} (hq₂ : ¬ star π ∣ q₂)
    {e' : ℂ} (he' : ‖e'‖ < 21 / 50 * ‖cellGen π ρ n α β‖) (l : ZMod (p ^ n)) :
    ∃ t < (p - 1) * p ^ (n + 3),
      hπ.label ρ n α β (((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ (v + (n - α + 4)) *
        ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ t *
        ((((star π) ^ v * (star ρ) ^ E * q₂ : GaussianInt) : ℂ) + e')) = l := by
  set D := n - α + 4 with hD
  set T := (p - 1) * p ^ (n + 3) with hT
  set g := cellGen π ρ n α β with hg
  have hπ0 := hπ.toComplex_ne_zero
  have hπb0 := hπ.toComplex_star_ne_zero
  have hg0 : g ≠ 0 := by
    simp only [hg, cellGen]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hπb0) (pow_ne_zero _ hρ0)) (pow_ne_zero _ hπ0)
  have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hk0 : 0 < n + 4 := by omega
  
  set m₀ : GaussianInt := ((l.val : ℕ) : GaussianInt) with hm₀
  set c₀ : ℂ := g * ((m₀ : ℂ) + (1 + I) / 2) with hc₀
  set h : ℂ := ((star π : GaussianInt) : ℂ) ^ D / ((star ρ : GaussianInt) : ℂ) ^ β with hh
  have hh0 : h ≠ 0 := div_ne_zero (pow_ne_zero _ hπb0) (pow_ne_zero _ hρ0)
  have hhg : ‖h‖ * ‖g‖ = (p : ℝ) ^ 2 := hπ.norm_shift_mul_norm_cellGen hρ0 (by omega)
  obtain ⟨W, hW, hWnear⟩ := hπ.exists_coprime_near (h * c₀)
  
  set W₀ : GaussianInt := π ^ (v + D) * star ρ ^ (E - β) * q₂ with hW₀
  have hW₀u : IsUnit (hπ.ψbar (n + 4) W₀) := by
    rw [hπ.isUnit_ψbar_iff hk0]
    intro hdvd
    have hprime : Prime (star π) := hπ.prime_star_π
    rcases hprime.dvd_or_dvd hdvd with h1 | h1
    · rcases hprime.dvd_or_dvd h1 with h2 | h2
      · exact hπ.not_star_dvd_self (hprime.dvd_of_dvd_pow h2)
      · exact hρ4 (hprime.dvd_of_dvd_pow h2)
    · exact hq₂ h1
  have hWu : IsUnit (hπ.ψbar (n + 4) W) := (hπ.isUnit_ψbar_iff hk0 W).mpr hW
  set c := hπ.ψbar (n + 4) W * (hπ.ψbar (n + 4) W₀)⁻¹ with hc
  have hinv : hπ.ψbar (n + 4) W₀ * (hπ.ψbar (n + 4) W₀)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hW₀u
  have hcu : IsUnit c := hWu.mul (IsUnit.of_mul_eq_one_right _ hinv)
  have : NeZero (p ^ (n + 4)) := ⟨pow_ne_zero _ hπ.prime.ne_zero⟩
  have hcard : orderOf (hπ.mult (star ρ) (n + 4)) = Nat.card (ZMod (p ^ (n + 4)))ˣ := by
    rw [hord, card_units_prime_pow hπ.prime hk0, hT, show n + 4 - 1 = n + 3 by omega]
  obtain ⟨t, htlt, hteq⟩ := exists_pow_eq_of_orderOf_eq_card _ hcard c hcu
  rw [hord] at htlt
  refine ⟨t, htlt, ?_⟩
  
  set Wt : GaussianInt := π ^ (v + D) * ρ ^ t * star ρ ^ (E - β - t) * q₂ with hWt
  have hρu : IsUnit (hπ.ψ (n + 4) ρ) := (hπ.isUnit_ψ_iff hk0 ρ).mpr hρ1
  have hρinv : hπ.ψ (n + 4) ρ * (hπ.ψ (n + 4) ρ)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hρu
  have hψWt : hπ.ψbar (n + 4) Wt = hπ.ψbar (n + 4) W₀ * hπ.mult (star ρ) (n + 4) ^ t := by
    obtain ⟨e, he⟩ : ∃ e, E - β = e + t := ⟨E - β - t, by omega⟩
    have he2 : E - β - t = e := by omega
    rw [hWt, hW₀, he2, he]
    simp only [ψbar_apply, mult, star_star, map_mul, map_pow]
    rw [pow_add (hπ.ψ (n + 4) ρ) e t, mul_pow (hπ.ψ (n + 4) (star ρ))]
    have hone : hπ.ψ (n + 4) ρ ^ t * ((hπ.ψ (n + 4) ρ)⁻¹) ^ t = 1 := by
      rw [← mul_pow, hρinv, one_pow]
    linear_combination (-(hπ.ψ (n + 4) (star π) ^ (v + D) * hπ.ψ (n + 4) ρ ^ e *
      hπ.ψ (n + 4) (star q₂) * hπ.ψ (n + 4) (star ρ) ^ t)) * hone
  have hdiff : star π ^ (n + 4) ∣ Wt - W := by
    rw [← hπ.ψbar_eq_zero_iff, map_sub, hψWt, hteq, hc]
    rw [mul_comm (hπ.ψbar (n + 4) W), ← mul_assoc, hinv, one_mul, sub_self]
  obtain ⟨Δ, hΔ⟩ := hdiff
  
  set σt : ℂ := ((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ (v + D) *
    ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ t with hσt
  have hcx : σt * (((star π) ^ v * (star ρ) ^ E * q₂ : GaussianInt) : ℂ) = (Wt : ℂ) / h := by
    have hEsplit : ((star ρ : GaussianInt) : ℂ) ^ E = ((star ρ : GaussianInt) : ℂ) ^ (E - β - t) *
        ((star ρ : GaussianInt) : ℂ) ^ β * ((star ρ : GaussianInt) : ℂ) ^ t := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    simp only [hσt, hWt, hh, map_mul, map_pow, div_pow]
    rw [hEsplit, pow_add, pow_add]
    field_simp
    ring
  have hWt' : (Wt : ℂ) = (W : ℂ) + ((star π : GaussianInt) : ℂ) ^ (n + 4) * (Δ : ℂ) := by
    have hWW : Wt = W + star π ^ (n + 4) * Δ := by rw [← hΔ]; ring
    rw [hWW, map_add, map_mul, map_pow]
  have hgπ : ((star π : GaussianInt) : ℂ) ^ (n + 4) / h = g * (π : ℂ) ^ n := by
    simp only [hh, hg, cellGen]
    have hn4 : n + 4 = α + D := by omega
    rw [hn4, pow_add]
    field_simp
  have hkey : σt * ((((star π) ^ v * (star ρ) ^ E * q₂ : GaussianInt) : ℂ) + e') =
      (W : ℂ) / h + g * (π : ℂ) ^ n * Δ + σt * e' := by
    rw [mul_add, hcx, hWt', ← hgπ]
    ring
  set u : ℂ := ((W : ℂ) / h - c₀ + σt * e') / g with hu
  have hy : (σt * ((((star π) ^ v * (star ρ) ^ E * q₂ : GaussianInt) : ℂ) + e')) / g =
      (((m₀ + π ^ n * Δ : GaussianInt) : ℂ)) + ((1 + I) / 2 + u) := by
    rw [hkey, hu, hc₀]
    simp only [map_add, map_mul, map_pow]
    field_simp
    ring
  have hunorm : ‖u‖ < 1 / 2 := by
    have hρn : ‖((star ρ : GaussianInt) : ℂ)‖ = ‖(ρ : ℂ)‖ := by
      rw [GaussianInt.toComplex_star, Complex.norm_conj]
    have hρ0' : ‖(ρ : ℂ)‖ ≠ 0 := by rw [← hρn]; exact norm_ne_zero_iff.mpr hρ0
    have hτ : ‖σt * e'‖ = ‖e'‖ := by
      rw [hσt, norm_mul, norm_mul, Complex.norm_pow, Complex.norm_pow, hπ.norm_sigma, norm_div, hρn,
        div_self hρ0']
      simp
    have hW1 : ‖(W : ℂ) / h - c₀‖ = ‖h * c₀ - W‖ / ‖h‖ := by
      rw [norm_sub_rev (h * c₀), ← norm_div]; congr 1; field_simp
    have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hW2 : ‖(W : ℂ) / h - c₀‖ < 2 / 25 * ‖g‖ := by
      rw [hW1, div_lt_iff₀ hhpos]
      have hp2 : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        nlinarith
      nlinarith [hhg]
    rw [hu, norm_div, div_lt_iff₀ hgpos]
    calc ‖(W : ℂ) / h - c₀ + σt * e'‖ ≤ ‖(W : ℂ) / h - c₀‖ + ‖σt * e'‖ := norm_add_le _ _
      _ < 1 / 2 * ‖g‖ := by rw [hτ]; linarith
  simp only [label]
  rw [← hg, hy, gaussFloor_add_intCast, gaussFloor_half_add hunorm, add_zero, map_add,
    map_mul, hπ.ψ_pow_self, zero_mul, add_zero, hm₀, hπ.ψ_natCast_val]

end DigitPrime

end OMA.Port25
