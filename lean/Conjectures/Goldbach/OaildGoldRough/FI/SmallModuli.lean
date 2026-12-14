import Conjectures.Goldbach.OaildGoldRough.FI.HighDefs
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/SmallModuli.lean, Apache-2.0. -/

/-!
# Weighted progression errors below the square root

The divisor and dyadic normalization arguments follow logtrusoul's
Dyadic2kLitHighModulusGhClosure.Part005, revision
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
The target L may be any even number in the given dyadic block.
The coprimality restriction makes the doubled residue class reduced.
-/

noncomputable section
namespace FIGold
open Goldbach.Dyadic2k.HighModulus Filter Finset

private theorem grh_even_progression (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H L d : ℕ}, 2 ≤ L → L ≤ H → Even L → 0 < d → Odd d →
      Nat.Coprime L d → d ≤ H →
      |progressionError L d| ≤ C * Real.sqrt H * (Real.log H)^2 := by
  obtain ⟨A, hA, hrow⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨16 * A, by positivity, ?_⟩
  intro H L d hL hLH he hd ho hc hdH
  rw [progressionError_doubled_modulus he ho]
  apply (hrow (2 * d) (L + d) L (by positivity) (coprime_doubled_modulus he ho hc) hL).trans
  have hH' : 2 ≤ (H : ℝ) := by exact_mod_cast hL.trans hLH
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hLH' : (L : ℝ) ≤ H := by exact_mod_cast hLH
  have hlog : Real.log (2 * ((2 * d : ℕ) : ℝ) * L) ≤ 4 * Real.log H := by
    rw [← show Real.log ((H : ℝ)^4) = 4 * Real.log H by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    push_cast
    calc
      _ ≤ (H : ℝ) * (H * (H : ℝ)) * H := by gcongr
      _ = _ := by ring
  have hl0 : 0 ≤ Real.log (2 * ((2 * d : ℕ) : ℝ) * L) := by
    apply Real.log_nonneg
    push_cast
    calc
      _ ≤ 2 * (2 * (1 : ℝ)) * 2 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ A * Real.sqrt H * (4 * Real.log H)^2 := by gcongr
    _ = _ := by ring

/-- Any fixed power of the divisor bound costs arbitrarily little in the exponent. -/
private theorem divisor_weight_cap (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {H d : ℕ}, 0 < d → d ≤ H →
      (J + 1 : ℝ) * (d.divisors.card : ℝ)^J ≤ M * (H : ℝ)^η := by
  obtain ⟨B, hB'⟩ := exists_nat_gt ((J : ℝ) / η)
  have hB : 0 < B := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg J) hη.le).trans_lt hB'
  let M : ℝ := (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ J
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M, hM, ?_⟩
  intro H d hd hdH
  have hH : 1 ≤ (H : ℝ) := by exact_mod_cast hd.trans_le hdH
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hJ : 1 / (B : ℝ) * (J : ℝ) ≤ η := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < B), mul_comm]
    exact ((div_lt_iff₀ hη).mp hB').le
  calc
    _ ≤ (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ) * (H : ℝ) ^ (1 / (B : ℝ))) ^ J := by
      gcongr
      exact (card_divisors_le_rpow B d hB hd.ne').trans (by gcongr)
    _ = M * (H : ℝ) ^ (1 / (B : ℝ) * (J : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ (1 / (B : ℝ))),
        ← Real.rpow_mul (Nat.cast_nonneg _), ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hJ) hM.le

private theorem dyadic_power_log_small (C : ℝ) {α : ℝ} (hα : α < 1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ)^α * (Real.log (2 ^ k : ℕ)) ^ m ≤ ε * scale k := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((m + 1 : ℕ) : ℝ)
    (sub_pos.mpr hα)).const_mul_left C).bound hε
  have h2 : Tendsto (fun k : ℕ => 2 ^ k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h2.eventually (tendsto_natCast_atTop_atTop.eventually h),
    eventually_gt_atTop 0] with k hX hk
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 1 < H := by
    dsimp only [H]
    exact_mod_cast Nat.one_lt_pow hk.ne' (by decide : 1 < 2)
  have h0 := zero_lt_one.trans hH
  have hl := Real.log_pos hH
  change ‖C * Real.log H ^ ((m + 1 : ℕ) : ℝ)‖ ≤ ε * ‖H ^ (1 - α)‖ at hX
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos h0 (1 - α))] at hX
  change C * H ^ α * Real.log H ^ m ≤ ε * (H / Real.log H)
  rw [← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = C * Real.log H ^ (m + 1) * H ^ α := by rw [pow_succ]; ring
    _ ≤ ε * H ^ (1 - α) * H ^ α :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hX) (Real.rpow_nonneg h0.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]

/-- A single bound covers the small moduli and the transition range up to hbT. -/
theorem small_error : DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ),
        (∀ r ∈ S, 0 < r ∧ Odd r ∧ Nat.Coprime L r ∧ r ≤ hbT k) →
        (∀ r ∈ S, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
        |weightedError S c (progressionError L)| ≤ ε * scale k := by
  intro hGRH J ε hε
  let σ : ℝ := 49999 / 100000
  let η : ℝ := 1 / 200000
  have hη : 0 < η := by norm_num [η]
  have hexp : σ + η + 1 / 2 < 1 := by norm_num [σ, η]
  obtain ⟨A, hA, hrow⟩ := grh_even_progression hGRH
  obtain ⟨M, hM, hweight⟩ := divisor_weight_cap J hη
  filter_upwards [dyadic_power_log_small (M * A) hexp 2 hε, eventually_gt_atTop 0]
    with k hsmall hk
  intro L he hLo hHi S c hr hc
  let H : ℕ := 2 ^ k
  have hH : 2 ≤ H := Nat.one_lt_pow hk.ne' (by decide)
  have hL : 2 ≤ L := by
    have hev := Nat.even_iff.mp he
    change H ≤ 2 * L at hLo
    omega
  have hH' : 1 < (H : ℝ) := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH'
  have hT : (hbT k : ℝ) ≤ (H : ℝ)^σ := Nat.floor_le (Real.rpow_nonneg hH0.le _)
  have hcard : (S.card : ℝ) ≤ (H : ℝ)^σ := by
    have hs : S ⊆ Ioc 0 (hbT k) := fun d hd =>
      mem_Ioc.mpr ⟨(hr d hd).1, (hr d hd).2.2.2⟩
    have h := card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact (Nat.cast_le.mpr h).trans hT
  have hterm (d : ℕ) (hd : d ∈ S) :
      |c d * progressionError L d| ≤ M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) := by
    obtain ⟨hd', ho, hcop, hle⟩ := hr d hd
    have hcap : d ≤ H := by
      have h := Real.rpow_le_rpow_of_exponent_le hH'.le (by norm_num [σ] : σ ≤ 1)
      exact Nat.cast_le.mp (((Nat.cast_le.mpr hle).trans hT).trans (h.trans_eq (Real.rpow_one _)))
    rw [abs_mul]
    exact mul_le_mul ((hc d hd).trans (hweight hd' hcap)) (hrow hL hHi he hd' ho hcop hcap)
      (abs_nonneg _) (by positivity)
  unfold weightedError
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ S, M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) :=
      sum_le_sum hterm
    _ ≤ (H : ℝ)^σ * (M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M * A * (H : ℝ)^(σ + η + 1/2) * (Real.log H)^2 := by
      rw [Real.rpow_add hH0, Real.rpow_add hH0, Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := hsmall

theorem low_estimate : LowStatement := by
  intro hGRH J ε hε
  filter_upwards [small_error hGRH J ε hε] with k hk
  intro L he hl hu c hc
  refine hk L he hl hu (smallMods k L) c ?_ hc
  intro r hr
  obtain ⟨hO, hcop⟩ := mem_filter.mp hr
  obtain ⟨hI, ho⟩ := mem_filter.mp hO
  obtain ⟨hr0, hlo⟩ := mem_Ioc.mp hI
  refine ⟨hr0, ho, hcop, hlo.trans ?_⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))

end FIGold
