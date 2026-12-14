import Main
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005

section PartPrimeLow

noncomputable section
namespace Chen1715.Prime

open Filter Finset
open Goldbach.Dyadic2k.HighModulus

def residue (q : ℕ) := 2 * q - 2

theorem dvd_shift_iff {n q : ℕ} (hq : 0 < q) :
    q ∣ n + 2 ↔ n % q = residue q % q := by
  have hmod : Nat.ModEq q (2 * q) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left q 2)
  have hres : residue q + 2 = 2 * q := by unfold residue; omega
  change q ∣ n + 2 ↔ Nat.ModEq q n (residue q)
  constructor
  · intro h
    have hh := (Nat.modEq_zero_iff_dvd.mpr h).trans hmod.symm
    apply Nat.ModEq.add_right_cancel' 2
    simpa only [hres] using hh
  · intro h
    have hh := h.add (Nat.ModEq.refl 2)
    rw [hres] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans hmod)

theorem residue_coprime {q : ℕ} (hq : Odd q) : (residue q).Coprime q := by
  have hmod := Nat.odd_iff.mp hq
  have h₂ : q.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      have hz := Nat.dvd_iff_mod_eq_zero.mp h
      omega)).symm
  rcases eq_or_ne q 1 with rfl | hq₁
  · simp
  have hq₃ : 3 ≤ q := by obtain ⟨k, hk⟩ := hq; omega
  have hm : q - 2 + 2 = q := by omega
  have hd : (q - 2).Coprime 2 := (Nat.coprime_sub_self_left (by omega)).mpr h₂
  have hc : (q - 2).Coprime q := by
    rw [← Nat.coprime_self_add_right (m := q - 2) (n := 2)] at hd
    simpa only [hm] using hd
  have he : residue q = q - 2 + q := by unfold residue; omega
  rw [he]
  simpa [Nat.coprime_add_self_left] using hc

def logPrimeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0

def logMass (X q : ℕ) : ℝ :=
  ∑ n ∈ (range (X + 1)).filter (fun n => q ∣ n + 2), logPrimeWeight n

def logError (X q : ℕ) : ℝ := logMass X q - (X : ℝ) / q.totient

private def mangoldtMass (X q : ℕ) : ℝ :=
  ∑ n ∈ (range (X + 1)).filter (fun n => q ∣ n + 2), ArithmeticFunction.vonMangoldt n

private theorem log_weight_le_mangoldt (n : ℕ) :
    logPrimeWeight n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n.Prime
  · simp [logPrimeWeight, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [logPrimeWeight, hn]

private theorem prime_power_correction {X : ℕ} (hX : 1 ≤ X) (q : ℕ) :
    |logMass X q - mangoldtMass X q| ≤ 2 * Real.sqrt (X : ℝ) * Real.log X := by
  have hsum : ∑ n ∈ range (X+1), (ArithmeticFunction.vonMangoldt n - logPrimeWeight n) =
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [sum_sub_distrib, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, Nat.range_succ_eq_Icc_zero, sum_filter]
    rfl
  rw [abs_sub_comm, logMass, mangoldtMass, ← sum_sub_distrib,
    abs_of_nonneg (sum_nonneg fun n _ => sub_nonneg.mpr (log_weight_le_mangoldt n))]
  calc
    _ ≤ ∑ n ∈ range (X+1), (ArithmeticFunction.vonMangoldt n - logPrimeWeight n) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
        sub_nonneg.mpr (log_weight_le_mangoldt n)
    _ ≤ _ := by rw [hsum]; exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)

 
theorem logError_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y q : ℕ, 2 ≤ Y → Y ≤ X → 0 < q → q ≤ X → Odd q →
      1 ≤ Real.log X → |logError Y q| ≤ C * Real.sqrt X * Real.log X ^ 2 := by
  obtain ⟨C, hC, h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨9 * C + 2, by positivity, ?_⟩
  intro X Y q hY hYX hq hqX hodd hL
  have hY' : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hYX' : (Y : ℝ) ≤ X := by exact_mod_cast hYX
  have hX' := hY'.trans hYX'
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqX' : (q : ℝ) ≤ X := by exact_mod_cast hqX
  have hΛ : |mangoldtMass Y q - (Y : ℝ) / q.totient| ≤
      C * Real.sqrt Y * Real.log (2 * (q : ℝ) * Y) ^ 2 := by
    simpa only [mangoldtMass, dvd_shift_iff hq] using h q (residue q) Y hq
      (residue_coprime hodd) hY
  have hlog : Real.log (2 * (q : ℝ) * Y) ≤ 3 * Real.log X := by
    rw [← show Real.log ((X : ℝ)^3) = 3 * Real.log X by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ (X : ℝ) * X * X := by gcongr
      _ = _ := by ring
  have hlog₀ : 0 ≤ Real.log (2 * (q : ℝ) * Y) := Real.log_nonneg (by nlinarith)
  have hΛ' := hΛ.trans (show C * Real.sqrt Y * Real.log (2 * (q : ℝ) * Y) ^ 2 ≤
      C * Real.sqrt X * (3 * Real.log X) ^ 2 by gcongr)
  calc
    |logError Y q| ≤ |logMass Y q - mangoldtMass Y q| +
        |mangoldtMass Y q - (Y : ℝ) / q.totient| := abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt Y * Real.log Y + C * Real.sqrt X * (3 * Real.log X) ^ 2 :=
      (add_le_add) (prime_power_correction (by omega) q) hΛ'
    _ ≤ 2 * Real.sqrt X * Real.log X + C * Real.sqrt X * (3 * Real.log X) ^ 2 := by
      gcongr
    _ ≤ 2 * Real.sqrt X * Real.log X ^ 2 + C * Real.sqrt X * (3 * Real.log X) ^ 2 := by
      gcongr
      nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
    _ = _ := by ring

private theorem log_power_absorb (J : ℕ) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, C * Real.log t ^ J ≤ t ^ δ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (J : ℝ) hδ).bound (inv_pos.mpr hC),
    eventually_ge_atTop (1 : ℝ)] with t ht h₁
  have h : Real.log t ^ J ≤ C⁻¹ * t ^ δ := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg h₁) _),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h₁) _), ← Real.rpow_natCast] using ht
  simpa only [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] using
    mul_le_mul_of_nonneg_left h hC.le

 
theorem distributionBelowHalf (A J : ℕ) {σ : ℝ} (hσ : σ < 1/2)
    {E : ℕ → ℕ → ℝ} (hE : ∃ C : ℝ, 0 < C ∧ ∀ X q : ℕ,
      2 ≤ X → 0 < q → q ≤ X → Odd q → 1 ≤ Real.log X →
      |E X q| ≤ C * Real.sqrt X * Real.log X ^ 2) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ q ∈ S, Odd q ∧ (q : ℝ) ≤ (X : ℝ) ^ σ) →
      (∀ q ∈ S, |w q| ≤ (q.divisors.card : ℝ) ^ J) →
      ∑ q ∈ S, |w q| * |E X q| ≤ (X : ℝ) / Real.log X ^ A := by
  let δ : ℝ := (1/2 - σ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hσ)
  obtain ⟨B, hB⟩ := exists_nat_gt ((J:ℝ) / δ)
  have hB₀ : (0 : ℝ) < B := (div_nonneg (by positivity) hδ.le).trans_lt hB
  have hsmall : (1 / (B : ℝ)) * J ≤ δ := by
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hB₀).mpr
    simpa only [mul_comm] using ((div_lt_iff₀ hδ).mp hB).le
  let M : ℝ := ((B : ℝ) ^ (2 ^ B : ℕ)) ^ J
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨C,hC,herr⟩ := hE
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
      ht.eventually (log_power_absorb (2 + A) (mul_pos hM hC) hδ)]
    with X hX hlog hp S w hS hw
  have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hcap (q : ℕ) (hq : q ∈ S) : q ≤ X := by
    exact_mod_cast ((hS q hq).2.trans ((Real.rpow_le_rpow_of_exponent_le hX'.le
      (by linarith : σ ≤ 1)).trans_eq (Real.rpow_one _)))
  have hcard : (S.card : ℝ) ≤ (X : ℝ) ^ σ := by
    have hs : S ⊆ Ioc 0 ⌊(X : ℝ) ^ σ⌋₊ := by
      intro q hq
      refine mem_Ioc.mpr ⟨(hS q hq).1.pos, Nat.le_floor ((hS q hq).2)⟩
    have h := card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hcoef (q : ℕ) (hq : q ∈ S) : |w q| ≤ M * (X : ℝ) ^ δ := by
    have hd := card_divisors_le_rpow B q (Nat.cast_pos.mp hB₀) (hS q hq).1.pos.ne'
    have hd' : (q.divisors.card : ℝ) ≤ (B:ℝ) ^ (2 ^ B : ℕ) *
        (X:ℝ) ^ (1 / (B:ℝ)) := hd.trans (by gcongr; exact_mod_cast hcap q hq)
    calc
      _ ≤ ((B:ℝ) ^ (2 ^ B : ℕ) * (X:ℝ) ^ (1 / (B:ℝ))) ^ J :=
        (hw q hq).trans (by gcongr)
      _ = M * (X : ℝ) ^ ((1 / (B:ℝ)) * J) := by
        rw [mul_pow, ← Real.rpow_natCast ((X:ℝ) ^ (1/(B:ℝ))), ← Real.rpow_mul (zero_le_one.trans hX'.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX'.le hsmall) hM.le
  calc
    _ ≤ ∑ _q ∈ S, (M * (X : ℝ) ^ δ) * (C * Real.sqrt X * Real.log X ^ 2) :=
      sum_le_sum fun q hq => mul_le_mul (hcoef q hq)
        (herr X q hX (hS q hq).1.pos (hcap q hq) (hS q hq).1 hlog)
        (abs_nonneg _) (by positivity)
    _ ≤ (X : ℝ) ^ σ * ((M * (X : ℝ) ^ δ) * (C * Real.sqrt X * Real.log X ^ 2)) := by
      rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (M * C * Real.log X ^ 2) * (X : ℝ) ^ (1 - δ) := by
      rw [Real.sqrt_eq_rpow, show (1 - δ : ℝ) = σ + δ + 1/2 by unfold δ; ring,
        Real.rpow_add (by positivity : (0 : ℝ) < X), Real.rpow_add (by positivity : (0 : ℝ) < X)]
      ring
    _ ≤ _ := by
      rw [le_div_iff₀ (pow_pos (Real.log_pos hX') _)]
      calc
        _ = (M * C * Real.log X ^ (2 + A)) * (X : ℝ) ^ (1-δ) := by rw [pow_add]; ring
        _ ≤ (X : ℝ) ^ δ * (X : ℝ) ^ (1-δ) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        _ = _ := by rw [← Real.rpow_add (by positivity : (0 : ℝ) < X)]; simp

 
theorem logDistributionBelowHalf (A J : ℕ) {σ : ℝ} (hσ : σ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ q ∈ S, Odd q ∧ (q : ℝ) ≤ (X : ℝ) ^ σ) →
      (∀ q ∈ S, |w q| ≤ (q.divisors.card : ℝ) ^ J) →
      ∑ q ∈ S, |w q| * |logError X q| ≤ (X : ℝ) / Real.log X ^ A := by
  obtain ⟨C,hC,h⟩ := logError_bound
  exact distributionBelowHalf A J hσ
    ⟨C,hC,fun X q hX hq hqX hodd hlog => h X X q hX le_rfl hq hqX hodd hlog⟩

end Chen1715.Prime
end

end PartPrimeLow

section PartPrimeMark

noncomputable section
namespace Chen1715.Prime

open Finset Filter

def productModuli (R D : Finset ℕ) : Finset ℕ :=
  (R ×ˢ D).image (fun a => a.1 * a.2)

def markCoefficient (R D : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ (R ×ˢ D).filter (fun a => a.1 * a.2 = q), w a.2

theorem sum_markCoefficient (R D : Finset ℕ) (w f : ℕ → ℝ) :
    ∑ q ∈ productModuli R D, markCoefficient R D w q * f q =
      ∑ r ∈ R, ∑ d ∈ D, w d * f (r * d) := by
  classical
  unfold markCoefficient productModuli
  simp_rw [sum_mul]
  have he (q : ℕ) (a : ℕ × ℕ) (ha : a ∈ (R ×ˢ D).filter (fun a => a.1 * a.2 = q)) :
      w a.2 * f q = w a.2 * f (a.1 * a.2) := by
    rw [(mem_filter.mp ha).2]
  simp_rw [sum_congr rfl (he _)]
  rw [sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (fun a => a.1 * a.2) ha),
    sum_product]

theorem abs_markCoefficient_le (R D : Finset ℕ) (w : ℕ → ℝ) (J : ℕ) {q : ℕ}
    (hq : 0 < q) (hw : ∀ d ∈ D, |w d| ≤ (d.divisors.card : ℝ) ^ J) :
    |markCoefficient R D w q| ≤ (q.divisors.card : ℝ) ^ (J+1) := by
  classical
  let S := (R ×ˢ D).filter (fun a => a.1 * a.2 = q)
  have hcard : S.card ≤ q.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      have hm := (mem_filter.mp ha).2
      exact Nat.mem_divisors.mpr ⟨⟨a.2, hm.symm⟩, hq.ne'⟩
    · intro a ha b hb hab
      have hm := (mem_filter.mp ha).2
      have hm' := (mem_filter.mp hb).2
      have ha₁ : 0 < a.1 := by
        by_contra! h
        have hz : a.1 = 0 := Nat.eq_zero_of_le_zero h
        simp [hz, hq.ne'.symm] at hm
      apply Prod.ext hab
      apply Nat.eq_of_mul_eq_mul_left ha₁
      rw [hm, hab, hm']
  unfold markCoefficient
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ S, (q.divisors.card : ℝ) ^ J := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      have hd : a.2 ∣ q := ⟨a.1, he.symm.trans (Nat.mul_comm _ _)⟩
      have hsub : a.2.divisors ⊆ q.divisors := fun n hn =>
        Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hn).trans hd, hq.ne'⟩
      exact (hw _ (mem_product.mp ha).2).trans (by gcongr)
    _ = (S.card : ℝ) * (q.divisors.card : ℝ) ^ J := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hcast : (S.card : ℝ) ≤ q.divisors.card := by exact_mod_cast hcard
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hcast
        (by positivity : 0 ≤ (q.divisors.card : ℝ)^J)).trans_eq (mul_comm _ _)

def markedLogSieve (X : ℕ) (R D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ range (X + 1), logPrimeWeight n *
    ∑ r ∈ R, ∑ d ∈ D, if r ∣ n + 2 ∧ d ∣ n + 2 then w d else 0

 
theorem markedLogSieve_expansion (X : ℕ) (R D : Finset ℕ) (w : ℕ → ℝ)
    (hc : ∀ r ∈ R, ∀ d ∈ D, r.Coprime d) :
    markedLogSieve X R D w =
      (X : ℝ) * (∑ r ∈ R, (r.totient : ℝ)⁻¹) * (∑ d ∈ D, w d / d.totient) +
        ∑ q ∈ productModuli R D, markCoefficient R D w q * logError X q := by
  classical
  have hsum : markedLogSieve X R D w =
      ∑ r ∈ R, ∑ d ∈ D, w d * logMass X (r*d) := by
    unfold markedLogSieve
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [logMass, sum_filter, mul_sum]
    apply sum_congr rfl
    intro n _
    have hiff : r*d ∣ n+2 ↔ r ∣ n+2 ∧ d ∣ n+2 :=
      ⟨fun h => ⟨(dvd_mul_right r d).trans h, (dvd_mul_left d r).trans h⟩,
        fun h => (hc r hr d hd).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h : r*d ∣ n+2 <;> simp [h, ← hiff, mul_comm]
  have hm : (X : ℝ) * (∑ r ∈ R, (r.totient : ℝ)⁻¹) * (∑ d ∈ D, w d / d.totient) =
      ∑ r ∈ R, ∑ d ∈ D, (X : ℝ) * (r.totient : ℝ)⁻¹ * (w d / d.totient) := by
    calc
      _ = (∑ r ∈ R, (X : ℝ) * (r.totient : ℝ)⁻¹) * (∑ d ∈ D, w d / d.totient) := by
        rw [← mul_sum]
      _ = ∑ r ∈ R, ((X : ℝ) * (r.totient : ℝ)⁻¹) * (∑ d ∈ D, w d / d.totient) := by
        rw [sum_mul]
      _ = _ := by simp_rw [mul_sum]
  rw [hsum, sum_markCoefficient, hm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro d hd
  unfold logError
  rw [Nat.totient_mul (hc r hr d hd), Nat.cast_mul]
  ring

 
theorem markedBelowHalf (A J : ℕ) {σ : ℝ} {E : ℕ → ℕ → ℝ}
    (hE : ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ q ∈ S, Odd q ∧ (q : ℝ) ≤ (X : ℝ) ^ σ) →
      (∀ q ∈ S, |w q| ≤ (q.divisors.card : ℝ) ^ (J+1)) →
      ∑ q ∈ S, |w q| * |E X q| ≤ (X : ℝ) / Real.log X ^ A) :
    ∀ᶠ X : ℕ in atTop, ∀ (R D : Finset ℕ) (w : ℕ → ℝ),
      (∀ r ∈ R, Odd r) → (∀ d ∈ D, Odd d ∧ |w d| ≤ (d.divisors.card : ℝ)^J) →
      |∑ r ∈ R, ∑ d ∈ D,
        if ((r * d : ℕ) : ℝ) ≤ (X : ℝ) ^ σ then w d * E X (r * d) else 0| ≤
        (X : ℝ) / Real.log X ^ A := by
  classical
  filter_upwards [hE] with X he R D w hR hD
  let Q : Finset ℕ := (productModuli R D).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ)^σ)
  have ho : ∀ q ∈ Q, Odd q ∧ (q : ℝ) ≤ (X : ℝ) ^ σ := by
    intro q hq
    obtain ⟨hqProd, hqCap⟩ := mem_filter.mp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hqProd
    obtain ⟨hr, hd⟩ := mem_product.mp ha
    exact ⟨(hR _ hr).mul (hD _ hd).1,hqCap⟩
  have hs := he Q (markCoefficient R D w) ho (by
    intro q hq
    exact abs_markCoefficient_le R D w J (ho _ hq).1.pos (fun d hd => (hD _ hd).2))
  have heq := sum_markCoefficient R D w
    (fun q => if (q : ℝ) ≤ (X : ℝ)^σ then E X q else 0)
  simp only [mul_ite, mul_zero, ← sum_filter] at heq
  simp only [← sum_filter]
  rw [← heq]
  exact (abs_sum_le_sum_abs (fun q => markCoefficient R D w q * E X q) Q).trans
    (by simpa only [abs_mul] using hs)

 
theorem logMarkedBelowHalf (A J : ℕ) {σ : ℝ} (hσ : σ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ (R D : Finset ℕ) (w : ℕ → ℝ),
      (∀ r ∈ R, Odd r) → (∀ d ∈ D, Odd d ∧ |w d| ≤ (d.divisors.card : ℝ)^J) →
      |∑ r ∈ R, ∑ d ∈ D,
        if ((r * d : ℕ) : ℝ) ≤ (X : ℝ) ^ σ then w d * logError X (r * d) else 0| ≤
        (X : ℝ) / Real.log X ^ A :=
  markedBelowHalf A J (logDistributionBelowHalf A (J+1) hσ)

end Chen1715.Prime
end

end PartPrimeMark
