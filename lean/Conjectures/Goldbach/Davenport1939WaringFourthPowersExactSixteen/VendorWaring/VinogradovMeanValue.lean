import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorWaring.MeanValueBase
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorWaring.HuaMoment


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/HardyLittlewood1922WaringAsymptoticMajorMinor/VinogradovMeanValue.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
/- Adapted from the analytic number theory library by lixiang90 (Apache-2.0), as vendored in goldbach-proofs. -/
noncomputable section
open Complex Finset
open scoped BigOperators
namespace AnalyticNumberTheory.ExponentialSums


/-- Complete exponential sum `S(q, a, k) = ∑_{x mod q} exp (2πi a x^k / q)`. -/
def completeExpSum (q a k : ℕ) : ℂ :=
  ∑ x ∈ Finset.range q, Complex.exp (2 * Real.pi * ((a : ℝ) * (x : ℝ) ^ k / (q : ℝ)) * Complex.I)

private lemma completeExpSum_eq_sum_vmvE (q a k : ℕ) :
    completeExpSum q a k = ∑ x ∈ Finset.range q, hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ k / (q : ℝ)) := by
  unfold completeExpSum
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [hlWaring_vmvE]
  push_cast
  rfl

private lemma completeExpSum_eq_of_modEq {q a₁ a₂ k : ℕ} (hq : 1 ≤ q) (hmod : a₁ ≡ a₂ [MOD q]) :
    completeExpSum q a₁ k = completeExpSum q a₂ k := by
  simp only [completeExpSum_eq_sum_vmvE]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdvd : (q : ℤ) ∣ ((a₁ : ℤ) - (a₂ : ℤ)) * (x : ℤ) ^ k :=
    dvd_mul_of_dvd_left (dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod))) _
  rcases hdvd with ⟨m, hm⟩
  refine hlWaring_vmvE_eq_of_int_sub (m := m) ?_
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hmR : ((a₁ : ℝ) - (a₂ : ℝ)) * (x : ℝ) ^ k = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
  rw [← sub_div, ← sub_mul, hmR, mul_div_cancel_left₀ _ hq0]

/-- Linear complete exponential sum: `S(q, a, 1) = q` if `q ∣ a`, and `0` otherwise. -/
theorem completeExpSum_linear_eq {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    completeExpSum q a 1 = if q ∣ a then (q : ℂ) else 0 := by
  rw [completeExpSum_eq_sum_vmvE]
  have hrew : ∀ x : ℕ, hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ 1 / (q : ℝ)) = hlWaring_vmvE ((a : ℤ) * (x : ℝ) / q) := by
    intro x
    simp
  simp_rw [hrew, hlWaring_completeExpSum_linear_int_eq q hq a]
  congr 1
  exact propext (by exact_mod_cast Int.natCast_dvd_natCast)

/-- Chinese Remainder Theorem multiplicativity of complete exponential sums: for `Coprime q₁ q₂`
and `1 ≤ k`, `S(q₁ * q₂, a, k) = S(q₁, a * q₂^(k - 1), k) * S(q₂, a * q₁^(k - 1), k)`. -/
theorem completeExpSum_mul_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (a : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    completeExpSum (q₁ * q₂) a k =
      completeExpSum q₁ (a * q₂ ^ (k - 1)) k * completeExpSum q₂ (a * q₁ ^ (k - 1)) k := by
  by_cases hq₁ : q₁ = 0
  · subst hq₁; simp [completeExpSum]
  by_cases hq₂ : q₂ = 0
  · subst hq₂; simp [completeExpSum]
  have hq₁_pos : 0 < q₁ := Nat.pos_of_ne_zero hq₁
  have hq₂_pos : 0 < q₂ := Nat.pos_of_ne_zero hq₂
  have hq₁₂_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_pos hq₂_pos
  let φ : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hφ_mem : ∀ p ∈ Finset.range q₁ ×ˢ Finset.range q₂, φ p ∈ Finset.range (q₁ * q₂) := by
    intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq₁₂_pos)
  have hφ_inj : Set.InjOn φ ↑(Finset.range q₁ ×ˢ Finset.range q₂) := by
    intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have h1 : φ p₁ % q₁ = φ p₂ % q₁ := congrArg (· % q₁) h
    have h2 : φ p₁ % q₂ = φ p₂ % q₂ := congrArg (· % q₂) h
    have hm1 : ∀ p : ℕ × ℕ, φ p % q₁ = (p.1 * q₂) % q₁ := fun p => by
      dsimp only [φ]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q₁ q₂), Nat.add_mul_mod_self_right]
    have hm2 : ∀ p : ℕ × ℕ, φ p % q₂ = (p.2 * q₁) % q₂ := fun p => by
      dsimp only [φ]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q₂ q₁), add_comm, Nat.add_mul_mod_self_right]
    rw [hm1, hm1] at h1
    rw [hm2, hm2] at h2
    have heq1 : p₁.1 = p₂.1 := by
      rcases le_total p₁.1 p₂.1 with hle | hle
      · have hdvd : q₁ ∣ (p₂.1 - p₁.1) * q₂ := by
          have hmod_nat : p₁.1 * q₂ % q₁ = p₂.1 * q₂ % q₁ := h1
          have hdvd_z : (q₁ : ℤ) ∣ ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (q₂ : ℤ) := by
            have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_nat)
            simpa [sub_mul] using this
          have hdvd_n : (q₁ : ℤ) ∣ (((p₂.1 - p₁.1) * q₂ : ℕ) : ℤ) := by
            simpa [Nat.cast_mul, Nat.cast_sub hle] using hdvd_z
          exact Int.natCast_dvd_natCast.mp hdvd_n
        have hsub_dvd : q₁ ∣ p₂.1 - p₁.1 := hcop.dvd_of_dvd_mul_right hdvd
        have hsub_eq : p₂.1 - p₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd (by omega)
        omega
      · have hdvd : q₁ ∣ (p₁.1 - p₂.1) * q₂ := by
          have hmod_nat : p₂.1 * q₂ % q₁ = p₁.1 * q₂ % q₁ := h1.symm
          have hdvd_z : (q₁ : ℤ) ∣ ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (q₂ : ℤ) := by
            have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_nat)
            simpa [sub_mul] using this
          have hdvd_n : (q₁ : ℤ) ∣ (((p₁.1 - p₂.1) * q₂ : ℕ) : ℤ) := by
            simpa [Nat.cast_mul, Nat.cast_sub hle] using hdvd_z
          exact Int.natCast_dvd_natCast.mp hdvd_n
        have hsub_dvd : q₁ ∣ p₁.1 - p₂.1 := hcop.dvd_of_dvd_mul_right hdvd
        have hsub_eq : p₁.1 - p₂.1 = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd (by omega)
        omega
    have heq2 : p₁.2 = p₂.2 := by
      rcases le_total p₁.2 p₂.2 with hle | hle
      · have hdvd : q₂ ∣ (p₂.2 - p₁.2) * q₁ := by
          have hmod_nat : p₁.2 * q₁ % q₂ = p₂.2 * q₁ % q₂ := h2
          have hdvd_z : (q₂ : ℤ) ∣ ((p₂.2 : ℤ) - (p₁.2 : ℤ)) * (q₁ : ℤ) := by
            have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_nat)
            simpa [sub_mul] using this
          have hdvd_n : (q₂ : ℤ) ∣ (((p₂.2 - p₁.2) * q₁ : ℕ) : ℤ) := by
            simpa [Nat.cast_mul, Nat.cast_sub hle] using hdvd_z
          exact Int.natCast_dvd_natCast.mp hdvd_n
        have hsub_dvd : q₂ ∣ p₂.2 - p₁.2 := hcop.symm.dvd_of_dvd_mul_right hdvd
        have hsub_eq : p₂.2 - p₁.2 = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd (by omega)
        omega
      · have hdvd : q₂ ∣ (p₁.2 - p₂.2) * q₁ := by
          have hmod_nat : p₂.2 * q₁ % q₂ = p₁.2 * q₁ % q₂ := h2.symm
          have hdvd_z : (q₂ : ℤ) ∣ ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * (q₁ : ℤ) := by
            have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_nat)
            simpa [sub_mul] using this
          have hdvd_n : (q₂ : ℤ) ∣ (((p₁.2 - p₂.2) * q₁ : ℕ) : ℤ) := by
            simpa [Nat.cast_mul, Nat.cast_sub hle] using hdvd_z
          exact Int.natCast_dvd_natCast.mp hdvd_n
        have hsub_dvd : q₂ ∣ p₁.2 - p₂.2 := hcop.symm.dvd_of_dvd_mul_right hdvd
        have hsub_eq : p₁.2 - p₂.2 = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd (by omega)
        omega
    exact Prod.ext heq1 heq2
  have hφ_img : (Finset.range q₁ ×ˢ Finset.range q₂).image φ = Finset.range (q₁ * q₂) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact hφ_mem p hp
    · rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product,
        Finset.card_range, Finset.card_range, Finset.card_range]
  rw [completeExpSum_eq_sum_vmvE, ← hφ_img, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj hp₁ hp₂ h)]
  rw [Finset.sum_product, completeExpSum_eq_sum_vmvE, completeExpSum_eq_sum_vmvE,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [← hlWaring_vmvE_add]
  have hmod_pow : (φ (x₁, x₂) : ℤ) ^ k ≡ (x₁ * q₂ + x₂ * q₁ : ℤ) ^ k [ZMOD (q₁ * q₂ : ℤ)] := by
    refine Int.ModEq.pow k ?_
    change ((φ (x₁, x₂) : ℕ) : ℤ) ≡ ((x₁ * q₂ + x₂ * q₁ : ℕ) : ℤ) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have hcross : ((x₁ * q₂ + x₂ * q₁ : ℤ) ^ k - ((x₁ * q₂ : ℤ) ^ k + (x₂ * q₁ : ℤ) ^ k)) ≡
      0 [ZMOD (q₁ * q₂ : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    have hbin : (x₁ * q₂ + x₂ * q₁ : ℤ) ^ k - ((x₁ * q₂ : ℤ) ^ k + (x₂ * q₁ : ℤ) ^ k) =
        ∑ j ∈ Finset.range (k - 1),
          (k.choose (j + 1) : ℤ) * (x₁ * q₂ : ℤ) ^ (j + 1) * (x₂ * q₁ : ℤ) ^ (k - (j + 1)) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
      have hk1 : k = k' + 1 := hk'
      rw [hk1, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.choose_self,
        Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.add_sub_cancel]
      have hsum_eq :
          ∑ j ∈ Finset.range k', (x₁ * q₂ : ℤ) ^ (j + 1) * (x₂ * q₁ : ℤ) ^ (k' + 1 - (j + 1)) *
              ((k' + 1).choose (j + 1) : ℤ) =
            ∑ j ∈ Finset.range k', ((k' + 1).choose (j + 1) : ℤ) * (x₁ * q₂ : ℤ) ^ (j + 1) *
              (x₂ * q₁ : ℤ) ^ (k' + 1 - (j + 1)) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq]
      ring
    rw [hbin]
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hpow1 : (q₁ : ℤ) ∣ (x₂ * q₁ : ℤ) ^ (k - (j + 1)) := by
      have hexp : k - (j + 1) = (k - (j + 1) - 1) + 1 := by omega
      rw [hexp, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hpow2 : (q₂ : ℤ) ∣ (x₁ * q₂ : ℤ) ^ (j + 1) := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hmul : (q₁ * q₂ : ℤ) ∣ (x₁ * q₂ : ℤ) ^ (j + 1) * (x₂ * q₁ : ℤ) ^ (k - (j + 1)) := by
      rw [mul_comm (q₁ : ℤ) (q₂ : ℤ)]
      exact mul_dvd_mul hpow2 hpow1
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hmul _
  have hdvd_tot : (q₁ * q₂ : ℤ) ∣
      (a : ℤ) * ((φ (x₁, x₂) : ℤ) ^ k - ((x₁ * q₂ : ℤ) ^ k + (x₂ * q₁ : ℤ) ^ k)) := by
    refine dvd_mul_of_dvd_right ?_ _
    have hd1 : (q₁ * q₂ : ℤ) ∣ (φ (x₁, x₂) : ℤ) ^ k - (x₁ * q₂ + x₂ * q₁ : ℤ) ^ k :=
      dvd_sub_comm.mp (Int.modEq_iff_dvd.mp hmod_pow)
    have hd2 : (q₁ * q₂ : ℤ) ∣ (x₁ * q₂ + x₂ * q₁ : ℤ) ^ k - ((x₁ * q₂ : ℤ) ^ k + (x₂ * q₁ : ℤ) ^ k) :=
      Int.modEq_zero_iff_dvd.mp hcross
    have hsum := dvd_add hd1 hd2
    simpa [sub_add_sub_cancel] using hsum
  rcases hdvd_tot with ⟨m, hm⟩
  refine hlWaring_vmvE_eq_of_int_sub (m := m) ?_
  have hq₁0 : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁
  have hq₂0 : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq₂
  have hq₁₂0 : ((q₁ * q₂ : ℕ) : ℝ) ≠ 0 := by positivity
  have hmR : (a : ℝ) * (((φ (x₁, x₂) : ℕ) : ℝ) ^ k -
      (((x₁ : ℝ) * q₂) ^ k + ((x₂ : ℝ) * q₁) ^ k)) = (q₁ : ℝ) * q₂ * (m : ℝ) := by
    exact_mod_cast hm
  have hpow_split1 : ((x₁ : ℝ) * q₂) ^ k = (q₂ : ℝ) * (q₂ : ℝ) ^ (k - 1) * (x₁ : ℝ) ^ k := by
    rw [mul_pow, mul_comm ((x₁ : ℝ) ^ k) _]
    congr 1
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hpow_split2 : ((x₂ : ℝ) * q₁) ^ k = (q₁ : ℝ) * (q₁ : ℝ) ^ (k - 1) * (x₂ : ℝ) ^ k := by
    rw [mul_pow, mul_comm ((x₂ : ℝ) ^ k) _]
    congr 1
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  push_cast
  field_simp [hq₁0, hq₂0]
  rw [hpow_split1, hpow_split2] at hmR
  linarith only [hmR]

/-- Quadratic complete exponential sum bound: for `q ≥ 1` and `Coprime a q`,
`‖S(q, a, 2)‖ ≤ √(2 q)`. -/
theorem completeExpSum_quadratic_bound {q : ℕ} (hq : 1 ≤ q) {a : ℕ} (hcop : Nat.Coprime a q) :
    ‖completeExpSum q a 2‖ ≤ Real.sqrt (2 * (q : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : 0 < q := hq
  have hsq : ‖completeExpSum q a 2‖ ^ 2 ≤ 2 * (q : ℝ) := by
    have hnorm : ((‖completeExpSum q a 2‖ ^ 2 : ℝ) : ℂ) =
        completeExpSum q a 2 * star (completeExpSum q a 2) :=
      hlWaring_vmv_norm_sq_eq_mul_star _
    have hmul : completeExpSum q a 2 * star (completeExpSum q a 2) =
        ∑ h ∈ Finset.range q, hlWaring_vmvE ((a : ℝ) * (h : ℝ) ^ 2 / (q : ℝ)) *
          ∑ y ∈ Finset.range q, hlWaring_vmvE (((a * (2 * h) : ℤ) : ℝ) * (y : ℝ) / q) := by
      rw [completeExpSum_eq_sum_vmvE, star_sum, Finset.sum_mul_sum]
      have hswap : ∀ y ∈ Finset.range q,
          ∑ x ∈ Finset.range q,
            hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ 2 / q) * star (hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ 2 / q)) =
          ∑ h ∈ Finset.range q,
            hlWaring_vmvE ((a : ℝ) * (((y + h) % q : ℕ) : ℝ) ^ 2 / q) *
              star (hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ 2 / q)) := by
        intro y _
        let ψ : ℕ → ℕ := fun h => (y + h) % q
        have hψ_inj : Set.InjOn ψ (Finset.range q : Set ℕ) := by
          intro h₁ hh₁ h₂ hh₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at hh₁ hh₂
          have hmod : y + h₁ ≡ y + h₂ [MOD q] := heq
          have hmod' : h₁ ≡ h₂ [MOD q] := Nat.ModEq.add_left_cancel' y hmod
          exact Nat.ModEq.eq_of_lt_of_lt hmod' hh₁ hh₂
        have hψ_img : (Finset.range q).image ψ = Finset.range q := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨h, _, rfl⟩
            exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pos)
          · rw [Finset.card_image_of_injOn hψ_inj]
        conv_lhs => rw [← hψ_img, Finset.sum_image (fun h₁ hh₁ h₂ hh₂ h => hψ_inj hh₁ hh₂ h)]
      calc ∑ x ∈ Finset.range q, ∑ y ∈ Finset.range q,
              hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ 2 / q) * star (hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ 2 / q))
          = ∑ y ∈ Finset.range q, ∑ x ∈ Finset.range q,
              hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ 2 / q) * star (hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ 2 / q)) :=
              Finset.sum_comm
        _ = ∑ y ∈ Finset.range q, ∑ h ∈ Finset.range q,
              hlWaring_vmvE ((a : ℝ) * (((y + h) % q : ℕ) : ℝ) ^ 2 / q) *
                star (hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ 2 / q)) := Finset.sum_congr rfl hswap
        _ = ∑ h ∈ Finset.range q, ∑ y ∈ Finset.range q,
              hlWaring_vmvE ((a : ℝ) * (((y + h) % q : ℕ) : ℝ) ^ 2 / q) *
                star (hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ 2 / q)) := Finset.sum_comm
        _ = ∑ h ∈ Finset.range q, hlWaring_vmvE ((a : ℝ) * (h : ℝ) ^ 2 / q) *
              ∑ y ∈ Finset.range q, hlWaring_vmvE (((a * (2 * h) : ℤ) : ℝ) * (y : ℝ) / q) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hlWaring_star_vmvE, ← hlWaring_vmvE_add, ← hlWaring_vmvE_add]
            have hmod : (((y + h) % q : ℕ) : ℤ) ^ 2 ≡ (y + h : ℤ) ^ 2 [ZMOD (q : ℤ)] :=
              Int.ModEq.pow 2 (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _))
            have hdvd : (q : ℤ) ∣
                (a : ℤ) * ((((y + h) % q : ℕ) : ℤ) ^ 2 - (y : ℤ) ^ 2) -
                  ((a : ℤ) * (h : ℤ) ^ 2 + (a * (2 * h) : ℤ) * (y : ℤ)) := by
              have hd : (q : ℤ) ∣ (((y + h) % q : ℕ) : ℤ) ^ 2 - (y + h : ℤ) ^ 2 :=
                dvd_sub_comm.mp (Int.modEq_iff_dvd.mp hmod)
              have hmul_d : (q : ℤ) ∣ (a : ℤ) * ((((y + h) % q : ℕ) : ℤ) ^ 2 - (y + h : ℤ) ^ 2) :=
                dvd_mul_of_dvd_right hd _
              convert hmul_d using 1
              ring
            rcases hdvd with ⟨m, hm⟩
            refine hlWaring_vmvE_eq_of_int_sub (m := m) ?_
            have hqR0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
            have hmR : (a : ℝ) * ((((y + h) % q : ℕ) : ℝ) ^ 2 - (y : ℝ) ^ 2) -
                ((a : ℝ) * (h : ℝ) ^ 2 + ((a * (2 * h) : ℤ) : ℝ) * (y : ℝ)) =
                (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
            field_simp [hqR0]
            linarith only [hmR]
    have hre : ‖completeExpSum q a 2‖ ^ 2 =
        (∑ h ∈ Finset.range q, hlWaring_vmvE ((a : ℝ) * (h : ℝ) ^ 2 / q) *
          (if (q : ℤ) ∣ (a * (2 * h) : ℤ) then (q : ℂ) else 0)).re := by
      have hc := congrArg Complex.re (hnorm.trans hmul)
      simp only [Complex.ofReal_re] at hc
      rw [hc]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hlWaring_completeExpSum_linear_int_eq q hq (a * (2 * h))]
    rw [hre, Complex.re_sum]
    have hfilt_sub : (Finset.range q).filter (fun h : ℕ => (q : ℤ) ∣ (a * (2 * h) : ℤ)) ⊆
        ({0, q / 2} : Finset ℕ) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_range] at hh
      have hdvd_N : q ∣ a * (2 * h) := by exact_mod_cast hh.2
      have hdvd_2h : q ∣ 2 * h := (hcop.symm.dvd_of_dvd_mul_left hdvd_N)
      rcases hdvd_2h with ⟨m, hm⟩
      have hm_lt : m < 2 := by
        by_contra hm2
        have h1 : 2 ≤ m := not_lt.mp hm2
        have h2 : 2 * q ≤ q * m := by nlinarith only [hq_pos, h1]
        linarith only [hm, h2, hh.1]
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · have h0 : h = 0 := by omega
        simp [h0]
      · have hq2 : h = q / 2 := by omega
        simp [hq2]
    calc ∑ h ∈ Finset.range q,
            (hlWaring_vmvE ((a : ℝ) * (h : ℝ) ^ 2 / q) *
              (if (q : ℤ) ∣ (a * (2 * h) : ℤ) then (q : ℂ) else 0)).re
        ≤ ∑ h ∈ Finset.range q,
            if (q : ℤ) ∣ (a * (2 * h) : ℤ) then (q : ℝ) else 0 := by
          refine Finset.sum_le_sum fun h _ => ?_
          split_ifs with hd
          · refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, hlWaring_norm_vmvE, one_mul, Complex.norm_natCast]
          · simp
      _ = ∑ _h ∈ (Finset.range q).filter (fun h : ℕ => (q : ℤ) ∣ (a * (2 * h) : ℤ)), (q : ℝ) := by
          rw [Finset.sum_filter]
      _ = (((Finset.range q).filter (fun h : ℕ => (q : ℤ) ∣ (a * (2 * h) : ℤ))).card : ℝ) * (q : ℝ) := by
          simp
      _ ≤ (({0, q / 2} : Finset ℕ).card : ℝ) * (q : ℝ) := by
          gcongr
      _ ≤ 2 * (q : ℝ) := by
          have hcard2 : ({0, q / 2} : Finset ℕ).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (Nat.cast_nonneg q)
  exact Real.le_sqrt_of_sq_le hsq

/-- Complete exponential sum bound modulo a prime `p`: for prime `p`, `p ∤ a`, and `k ≥ 1`,
`‖S(p, a, k)‖ ≤ k * √p`. -/
theorem completeExpSum_prime_bound {p : ℕ} (hp : p.Prime) {a : ℕ} (hpa : ¬ p ∣ a)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖completeExpSum p a k‖ ≤ (k : ℝ) * Real.sqrt (p : ℝ) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hk_pos : 0 < k := hk
  have hsum_sq_le :
      ∑ c ∈ (Finset.range p).erase 0, ‖completeExpSum p c k‖ ^ 2 ≤
        (p : ℝ) * ((p : ℝ) - 1) * ((k : ℝ) - 1) := by
    have hnorm_sum :
        ∑ c ∈ Finset.range p, ‖completeExpSum p c k‖ ^ 2 =
          (∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
            if (p : ℤ) ∣ (x : ℤ) ^ k - (y : ℤ) ^ k then (p : ℝ) else 0) := by
      have hre_c : ∀ c : ℕ, ‖completeExpSum p c k‖ ^ 2 =
          (completeExpSum p c k * star (completeExpSum p c k)).re := fun c => by
        have h1 : ((‖completeExpSum p c k‖ ^ 2 : ℝ) : ℂ) =
            completeExpSum p c k * star (completeExpSum p c k) :=
          hlWaring_vmv_norm_sq_eq_mul_star _
        simpa only [Complex.ofReal_re] using congrArg Complex.re h1
      simp_rw [hre_c, ← Complex.re_sum]
      have hswap :
          ∑ c ∈ Finset.range p, completeExpSum p c k * star (completeExpSum p c k) =
            ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
              ∑ c ∈ Finset.range p, hlWaring_vmvE ((((x : ℤ) ^ k - (y : ℤ) ^ k : ℤ) : ℝ) * (c : ℝ) / p) := by
        have hexp : ∀ c : ℕ, completeExpSum p c k * star (completeExpSum p c k) =
            ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
              hlWaring_vmvE ((((x : ℤ) ^ k - (y : ℤ) ^ k : ℤ) : ℝ) * (c : ℝ) / p) := by
          intro c
          rw [completeExpSum_eq_sum_vmvE, star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hlWaring_star_vmvE, ← hlWaring_vmvE_add]
          congr 1
          push_cast
          ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hswap]
      simp_rw [hlWaring_completeExpSum_linear_int_eq p hp_pos]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
    have hcount_sols :
        ((Finset.range p ×ˢ Finset.range p).filter
          (fun xy : ℕ × ℕ => (p : ℤ) ∣ (xy.1 : ℤ) ^ k - (xy.2 : ℤ) ^ k)).card ≤
          1 + (p - 1) * k := by
      have hdvd_iff : ∀ x y : ℕ,
          (p : ℤ) ∣ (x : ℤ) ^ k - (y : ℤ) ^ k ↔ (x : ZMod p) ^ k = (y : ZMod p) ^ k := by
        intro x y
        rw [dvd_sub_comm, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
        push_cast
        rfl
      have hzero : ∀ y ∈ Finset.range p, y = 0 →
          ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) ^ k - (y : ℤ) ^ k)).card ≤ 1 := by
        intro y _ hy
        subst hy
        have hsub : (Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) ^ k - (0 : ℤ) ^ k) ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hx ⊢
          have hz : (x : ZMod p) ^ k = 0 := by
            have := (hdvd_iff x 0).mp hx.2
            simpa [zero_pow (by omega : k ≠ 0)] using this
          have hpow_z : ∀ n : ℕ, 1 ≤ n → (x : ZMod p) ^ n = 0 → (x : ZMod p) = 0 := by
            intro n hn hzn
            induction n with
            | zero => omega
            | succ n' ih =>
                by_cases hn' : n' = 0
                · subst hn'; simpa using hzn
                · rw [pow_succ] at hzn
                  rcases mul_eq_zero.mp hzn with h0 | h0
                  · exact ih (by omega) h0
                  · exact h0
          have hx0 : (x : ZMod p) = 0 := hpow_z k hk hz
          have hdvd_x : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0
          exact Nat.eq_zero_of_dvd_of_lt hdvd_x hx.1
        exact (Finset.card_le_card hsub).trans (by simp)
      have hnz : ∀ y ∈ (Finset.range p).erase 0,
          ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) ^ k - (y : ℤ) ^ k)).card ≤ k := by
        intro y _
        let P : Polynomial (ZMod p) := Polynomial.X ^ k - Polynomial.C ((y : ZMod p) ^ k)
        let S := (Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) ^ k - (y : ℤ) ^ k)
        let f : ℕ → ZMod p := fun x => (x : ZMod p)
        have hf_inj : Set.InjOn f (S : Set ℕ) := by
          intro x₁ hx₁ x₂ hx₂ h
          have hx₁_lt : x₁ < p := (Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1)
          have hx₂_lt : x₂ < p := (Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1)
          have : NeZero p := ⟨hp.ne_zero⟩
          have hv := congrArg ZMod.val h
          simp only [f] at hv
          rw [ZMod.val_natCast_of_lt hx₁_lt, ZMod.val_natCast_of_lt hx₂_lt] at hv
          exact hv
        have hsub : (S.image f).val ⊆ P.roots := by
          intro z hz
          rw [Finset.mem_val, Finset.mem_image] at hz
          rcases hz with ⟨x, hx, rfl⟩
          have hx' := (Finset.mem_filter.mp hx).2
          have hpow := (hdvd_iff x y).mp hx'
          refine (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hk_pos _)).mpr ?_
          simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, hpow, sub_self]
        have hle : (S.image f).val ≤ P.roots := (Multiset.le_iff_subset (S.image f).nodup).mpr hsub
        calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ Multiset.card P.roots := Multiset.card_le_card hle
          _ ≤ k := Polynomial.card_roots_X_pow_sub_C hk_pos ((y : ZMod p) ^ k)
      have hcard_prod :
          ((Finset.range p ×ˢ Finset.range p).filter
            (fun xy : ℕ × ℕ => (p : ℤ) ∣ (xy.1 : ℤ) ^ k - (xy.2 : ℤ) ^ k)).card =
            ∑ y ∈ Finset.range p,
              ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) ^ k - (y : ℤ) ^ k)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_filter]
      rw [hcard_prod, ← Finset.add_sum_erase (Finset.range p) _ (Finset.mem_range.mpr hp_pos)]
      have h0_le : ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) ^ k - (0 : ℤ) ^ k)).card ≤ 1 :=
        hzero 0 (Finset.mem_range.mpr hp_pos) rfl
      have h1_le : ∑ y ∈ (Finset.range p).erase 0,
            ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) ^ k - (y : ℤ) ^ k)).card ≤
          (p - 1) * k := by
        calc _ ≤ ∑ _y ∈ (Finset.range p).erase 0, k := Finset.sum_le_sum hnz
          _ = ((Finset.range p).erase 0).card * k := by simp
          _ = (p - 1) * k := by
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos), Finset.card_range]
      exact Nat.add_le_add h0_le h1_le
    have hsum_all_le :
        ∑ c ∈ Finset.range p, ‖completeExpSum p c k‖ ^ 2 ≤
          (p : ℝ) * (1 + ((p : ℝ) - 1) * (k : ℝ)) := by
      rw [hnorm_sum, ← Finset.sum_product']
      have heq :
          (∑ xy ∈ Finset.range p ×ˢ Finset.range p,
              if (p : ℤ) ∣ (xy.1 : ℤ) ^ k - (xy.2 : ℤ) ^ k then (p : ℝ) else 0) =
            (((Finset.range p ×ˢ Finset.range p).filter
              (fun xy : ℕ × ℕ => (p : ℤ) ∣ (xy.1 : ℤ) ^ k - (xy.2 : ℤ) ^ k)).card : ℝ) *
              (p : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [heq, mul_comm _ (p : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p)
      have hcast : ((1 + (p - 1) * k : ℕ) : ℝ) = 1 + ((p : ℝ) - 1) * (k : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hcount_sols
    have hc0 : ‖completeExpSum p 0 k‖ ^ 2 = (p : ℝ) ^ 2 := by
      have h0 : completeExpSum p 0 k = (p : ℂ) := by
        simp [completeExpSum]
      rw [h0, Complex.norm_natCast]
    rw [← Finset.add_sum_erase (Finset.range p) (fun c => ‖completeExpSum p c k‖ ^ 2)
      (Finset.mem_range.mpr hp_pos), hc0] at hsum_all_le
    linarith only [hsum_all_le]
  let T := (Finset.range p).erase 0
  let orbMap : ℕ → ℕ := fun t => (a * t ^ k) % p
  let Orb := T.image orbMap
  have hOrb_sub : Orb ⊆ T := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨t, ht, rfl⟩
    simp only [T, Finset.mem_erase, Finset.mem_range] at ht ⊢
    refine ⟨?_, Nat.mod_lt _ hp_pos⟩
    intro h0
    have hdvd : p ∣ a * t ^ k := Nat.dvd_of_mod_eq_zero h0
    rcases hp.dvd_mul.mp hdvd with ha | htk
    · exact hpa ha
    · have hpt : p ∣ t := hp.dvd_of_dvd_pow htk
      exact ht.1 (Nat.eq_zero_of_dvd_of_lt hpt ht.2)
  have hOrb_eq : ∀ c ∈ Orb, completeExpSum p c k = completeExpSum p a k := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_erase.mp ht
    have hpt : ¬ p ∣ t := fun hd => ht'.1 (Nat.eq_zero_of_dvd_of_lt hd (Finset.mem_range.mp ht'.2))
    rw [completeExpSum_eq_of_modEq hp_pos (Nat.mod_modEq (a * t ^ k) p)]
    let mulT : ℕ → ℕ := fun x => (t * x) % p
    have hmulT_inj : Set.InjOn mulT (Finset.range p : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hx₁ hx₂
      rcases le_total x₁ x₂ with hle | hle
      · have hdvd : p ∣ (x₂ - x₁) * t := by
          have hmod_nat : t * x₁ % p = t * x₂ % p := heq
          have hdvd_z : (p : ℤ) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) * (t : ℤ) := by
            have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_nat)
            simpa [mul_sub, sub_mul, mul_comm] using this
          have hdvd_n : (p : ℤ) ∣ (((x₂ - x₁) * t : ℕ) : ℤ) := by
            simpa [Nat.cast_mul, Nat.cast_sub hle] using hdvd_z
          exact Int.natCast_dvd_natCast.mp hdvd_n
        have hsub_dvd : p ∣ x₂ - x₁ :=
          (hp.coprime_iff_not_dvd.mpr hpt).dvd_of_dvd_mul_right hdvd
        have hsub_eq : x₂ - x₁ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd (by omega)
        omega
      · have hdvd : p ∣ (x₁ - x₂) * t := by
          have hmod_nat : t * x₂ % p = t * x₁ % p := heq.symm
          have hdvd_z : (p : ℤ) ∣ ((x₁ : ℤ) - (x₂ : ℤ)) * (t : ℤ) := by
            have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_nat)
            simpa [mul_sub, sub_mul, mul_comm] using this
          have hdvd_n : (p : ℤ) ∣ (((x₁ - x₂) * t : ℕ) : ℤ) := by
            simpa [Nat.cast_mul, Nat.cast_sub hle] using hdvd_z
          exact Int.natCast_dvd_natCast.mp hdvd_n
        have hsub_dvd : p ∣ x₁ - x₂ :=
          (hp.coprime_iff_not_dvd.mpr hpt).dvd_of_dvd_mul_right hdvd
        have hsub_eq : x₁ - x₂ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd (by omega)
        omega
    have hmulT_img : (Finset.range p).image mulT = Finset.range p := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
      · rw [Finset.card_image_of_injOn hmulT_inj]
    conv_rhs => rw [completeExpSum_eq_sum_vmvE, ← hmulT_img,
      Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h => hmulT_inj hx₁ hx₂ h)]
    rw [completeExpSum_eq_sum_vmvE]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmod_pow : ((a * (mulT x) ^ k : ℕ) : ℤ) ≡ ((a * t ^ k * x ^ k : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      refine Int.natCast_modEq_iff.mpr ?_
      have hx : mulT x ≡ t * x [MOD p] := Nat.mod_modEq (t * x) p
      have hxk := hx.pow k
      calc a * (mulT x) ^ k ≡ a * (t * x) ^ k [MOD p] := Nat.ModEq.mul_left a hxk
        _ = a * t ^ k * x ^ k := by rw [mul_pow, mul_assoc]
    rcases Int.modEq_iff_dvd.mp hmod_pow.symm with ⟨m, hm⟩
    symm
    refine hlWaring_vmvE_eq_of_int_sub (m := m) ?_
    have hp0R : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmR : (a : ℝ) * ((mulT x : ℕ) : ℝ) ^ k - ((a * t ^ k : ℕ) : ℝ) * (x : ℝ) ^ k =
        (p : ℝ) * (m : ℝ) := by
      have hm' : (a : ℤ) * ((mulT x : ℕ) : ℤ) ^ k - ((a * t ^ k : ℕ) : ℤ) * (x : ℤ) ^ k =
          (p : ℤ) * m := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hm
      exact_mod_cast hm'
    field_simp [hp0R]
    linarith only [hmR]
  have hOrb_card : p - 1 ≤ Orb.card * k := by
    have hfiber : ∀ c ∈ Orb, (T.filter (fun t => orbMap t = c)).card ≤ k := by
      intro c _
      let S := T.filter (fun t => orbMap t = c)
      let f : ℕ → ZMod p := fun t => (t : ZMod p)
      let P : Polynomial (ZMod p) := Polynomial.X ^ k - Polynomial.C ((c : ZMod p) * (a : ZMod p)⁻¹)
      have hf_inj : Set.InjOn f (S : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ h
        have ht₁_lt : t₁ < p := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ht₁).1).2
        have ht₂_lt : t₂ < p := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ht₂).1).2
        have : NeZero p := ⟨hp.ne_zero⟩
        have hv := congrArg ZMod.val h
        simp only [f] at hv
        rw [ZMod.val_natCast_of_lt ht₁_lt, ZMod.val_natCast_of_lt ht₂_lt] at hv
        exact hv
      have hsub : (S.image f).val ⊆ P.roots := by
        intro z hz
        rw [Finset.mem_val, Finset.mem_image] at hz
        rcases hz with ⟨t, ht, rfl⟩
        have ht' := (Finset.mem_filter.mp ht).2
        have ha0 : (a : ZMod p) ≠ 0 := by
          intro h0
          exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
        have hmod : ((a * t ^ k : ℕ) : ZMod p) = (c : ZMod p) := by
          dsimp only [orbMap] at ht'
          rw [← ht', ZMod.natCast_mod]
        have hpow : (t : ZMod p) ^ k = (c : ZMod p) * (a : ZMod p)⁻¹ := by
          have ha_mul : (a : ZMod p) * (t : ZMod p) ^ k = (c : ZMod p) := by
            simpa [Nat.cast_mul, Nat.cast_pow] using hmod
          rw [← ha_mul, mul_comm (a : ZMod p), mul_assoc, mul_inv_cancel₀ ha0, mul_one]
        refine (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hk_pos _)).mpr ?_
        simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, hpow, sub_self]
      have hle : (S.image f).val ≤ P.roots := (Multiset.le_iff_subset (S.image f).nodup).mpr hsub
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ Multiset.card P.roots := Multiset.card_le_card hle
        _ ≤ k := Polynomial.card_roots_X_pow_sub_C hk_pos _
    calc p - 1 = T.card := by
          dsimp only [T]
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos), Finset.card_range]
      _ = ∑ c ∈ Orb, (T.filter (fun t => orbMap t = c)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext t
            simp only [Finset.mem_biUnion, Finset.mem_filter, Orb, Finset.mem_image]
            constructor
            · intro ht
              exact ⟨orbMap t, ⟨t, ht, rfl⟩, ht, rfl⟩
            · rintro ⟨_, _, ht, _⟩
              exact ht
          · intro c₁ _ c₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro t ht₁ ht₂
            exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
      _ ≤ ∑ _c ∈ Orb, k := Finset.sum_le_sum hfiber
      _ = Orb.card * k := by simp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith only [this]
  have hsq_bound : ‖completeExpSum p a k‖ ^ 2 ≤ (k : ℝ) ^ 2 * (p : ℝ) := by
    have hsum_orb : (Orb.card : ℝ) * ‖completeExpSum p a k‖ ^ 2 ≤
        ∑ c ∈ T, ‖completeExpSum p c k‖ ^ 2 := by
      have heq_orb : (Orb.card : ℝ) * ‖completeExpSum p a k‖ ^ 2 =
          ∑ c ∈ Orb, ‖completeExpSum p c k‖ ^ 2 := by
        rw [Finset.sum_congr rfl fun c hc => by rw [hOrb_eq c hc]]
        simp
      rw [heq_orb]
      exact Finset.sum_le_sum_of_subset_of_nonneg hOrb_sub fun _ _ _ => sq_nonneg _
    have h1 : ((p : ℝ) - 1) * ‖completeExpSum p a k‖ ^ 2 ≤
        (k : ℝ) * ((Orb.card : ℝ) * ‖completeExpSum p a k‖ ^ 2) := by
      have hOrbR : (p : ℝ) - 1 ≤ (Orb.card : ℝ) * (k : ℝ) := by
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hOrb_card
      calc ((p : ℝ) - 1) * ‖completeExpSum p a k‖ ^ 2
          ≤ ((Orb.card : ℝ) * (k : ℝ)) * ‖completeExpSum p a k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hOrbR (sq_nonneg _)
        _ = (k : ℝ) * ((Orb.card : ℝ) * ‖completeExpSum p a k‖ ^ 2) := by ring
    have h2 : (k : ℝ) * ((Orb.card : ℝ) * ‖completeExpSum p a k‖ ^ 2) ≤
        (k : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * ((k : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (hsum_orb.trans hsum_sq_le) (Nat.cast_nonneg k)
    have h3 : ((p : ℝ) - 1) * ‖completeExpSum p a k‖ ^ 2 ≤
        ((p : ℝ) - 1) * ((k : ℝ) ^ 2 * (p : ℝ)) := by
      have hk1 : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith only [hk0]
      calc ((p : ℝ) - 1) * ‖completeExpSum p a k‖ ^ 2
          ≤ (k : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * ((k : ℝ) - 1)) := h1.trans h2
        _ = ((p : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) * (p : ℝ)) := by ring
        _ ≤ ((p : ℝ) - 1) * ((k : ℝ) ^ 2 * (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hp1_pos.le
            exact mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg p)
    exact le_of_mul_le_mul_left h3 hp1_pos
  have hsqrt : ‖completeExpSum p a k‖ ≤ Real.sqrt ((k : ℝ) ^ 2 * (p : ℝ)) :=
    Real.le_sqrt_of_sq_le hsq_bound
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)] at hsqrt
  exact hsqrt

private lemma vmv_two_mul_le_two_pow (τ : ℕ) : 2 * τ ≤ 2 ^ τ := by
  induction τ with
  | zero => norm_num
  | succ t ih =>
      rcases t with _ | t'
      · norm_num
      · rw [pow_succ']
        omega

/-- Intermediate prime-power complete exponential sum evaluation: for prime `p`, `p ∤ a`, `p ∤ k`,
and `2 ≤ α ≤ k`, `S(p^α, a, k) = p^(α - 1)`. -/
theorem completeExpSum_prime_pow_intermediate {p : ℕ} (hp : p.Prime) {a : ℕ} (hpa : ¬ p ∣ a)
    {k : ℕ} (hpk : ¬ p ∣ k) {α : ℕ} (hα2 : 2 ≤ α) (hαk : α ≤ k) :
    completeExpSum (p ^ α) a k = (p : ℂ) ^ (α - 1) := by
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hp_pos : 0 < p := hp.pos
  let S := Finset.range (p ^ α)
  let S_div := S.filter (fun x => p ∣ x)
  let S_ndiv := S.filter (fun x => ¬ p ∣ x)
  rw [completeExpSum_eq_sum_vmvE, ← Finset.sum_filter_add_sum_filter_not S (fun x => p ∣ x)]
  have hpart1 : ∑ x ∈ S_div, hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ k / (p ^ α : ℕ)) = (p : ℂ) ^ (α - 1) := by
    have hbij : ((Finset.range (p ^ (α - 1))).image (fun u => p * u)) = S_div := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, S_div, Finset.mem_filter, S]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨?_, dvd_mul_right p u⟩
        calc p * u < p * p ^ (α - 1) := Nat.mul_lt_mul_of_pos_left hu hp_pos
          _ = p ^ α := by
              conv_rhs => rw [show α = (α - 1) + 1 by omega, pow_succ']
      · rintro ⟨hx, ⟨u, rfl⟩⟩
        refine ⟨u, ?_, rfl⟩
        have hmul : p * u < p * p ^ (α - 1) := by
          calc p * u < p ^ α := hx
            _ = p * p ^ (α - 1) := by conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ']
        exact Nat.lt_of_mul_lt_mul_left hmul
    have hinj : Set.InjOn (fun u => p * u) (Finset.range (p ^ (α - 1)) : Set ℕ) := fun u₁ _ u₂ _ h =>
      Nat.eq_of_mul_eq_mul_left hp_pos h
    rw [← hbij, Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h => hinj hu₁ hu₂ h)]
    have hone : ∀ u ∈ Finset.range (p ^ (α - 1)),
        hlWaring_vmvE ((a : ℝ) * ((p * u : ℕ) : ℝ) ^ k / (p ^ α : ℕ)) = 1 := by
      intro u _
      refine (hlWaring_vmvE_eq_one_iff_int _).mpr ⟨(a * p ^ (k - α) * u ^ k : ℤ), ?_⟩
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hsplit : (p : ℝ) ^ k = (p : ℝ) ^ α * (p : ℝ) ^ (k - α) := by
        rw [← pow_add, Nat.add_sub_cancel' hαk]
      push_cast
      rw [mul_pow, hsplit]
      field_simp [hp0]
    rw [Finset.sum_congr rfl hone]
    simp [Nat.cast_pow]
  have hpart2 : ∑ x ∈ S_ndiv, hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ k / (p ^ α : ℕ)) = 0 := by
    let Y := (Finset.range (p ^ (α - 1))).filter (fun y => ¬ p ∣ y)
    let φ : ℕ × ℕ → ℕ := fun yz => yz.1 + p ^ (α - 1) * yz.2
    have hφ_img : (Y ×ˢ Finset.range p).image φ = S_ndiv := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Y, Finset.mem_filter, Finset.mem_range,
        S_ndiv, S, φ]
      constructor
      · rintro ⟨⟨y, z⟩, ⟨⟨hy, hpy⟩, hz⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · calc y + p ^ (α - 1) * z
              < p ^ (α - 1) + p ^ (α - 1) * z := by omega
            _ = p ^ (α - 1) * (z + 1) := by ring
            _ ≤ p ^ (α - 1) * p := Nat.mul_le_mul_left _ hz
            _ = p ^ α := by conv_rhs => rw [show α = (α - 1) + 1 by omega, pow_succ]
        · intro hdvd
          have hd_pow : p ∣ p ^ (α - 1) := dvd_pow_self p (by omega)
          have hd_mul : p ∣ p ^ (α - 1) * z := dvd_mul_of_dvd_left hd_pow z
          exact hpy ((Nat.dvd_add_left hd_mul).mp hdvd)
      · rintro ⟨hx, hpx⟩
        refine ⟨⟨x % p ^ (α - 1), x / p ^ (α - 1)⟩, ⟨⟨Nat.mod_lt _ (pow_pos hp_pos _), ?_⟩, ?_⟩,
          Nat.mod_add_div x (p ^ (α - 1))⟩
        · intro hdvd
          have hd_pow : p ∣ p ^ (α - 1) := dvd_pow_self p (by omega)
          have hd_mul : p ∣ p ^ (α - 1) * (x / p ^ (α - 1)) := dvd_mul_of_dvd_left hd_pow _
          have hsum_dvd : p ∣ x % p ^ (α - 1) + p ^ (α - 1) * (x / p ^ (α - 1)) :=
            dvd_add hdvd hd_mul
          rw [Nat.mod_add_div] at hsum_dvd
          exact hpx hsum_dvd
        · have hx' : x < p ^ (α - 1) * p := by
            calc x < p ^ α := hx
              _ = p ^ (α - 1) * p := by conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ]
          exact Nat.div_lt_of_lt_mul ((mul_comm (p ^ (α - 1)) p) ▸ hx')
    have hφ_inj : Set.InjOn φ ↑(Y ×ˢ Finset.range p) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have hp1_lt : p₁.1 < p ^ (α - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hp₁.1).1
      have hp2_lt : p₂.1 < p ^ (α - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hp₂.1).1
      have h1 : p₁.1 = p₂.1 := by
        have hm1 : φ p₁ % p ^ (α - 1) = p₁.1 := by
          dsimp only [φ]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hp1_lt
        have hm2 : φ p₂ % p ^ (α - 1) = p₂.1 := by
          dsimp only [φ]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hp2_lt
        rw [← hm1, ← hm2, heq]
      have h2 : p₁.2 = p₂.2 := by
        have hd1 : φ p₁ / p ^ (α - 1) = p₁.2 := by
          dsimp only [φ]
          rw [Nat.add_mul_div_left _ _ (pow_pos hp_pos _), Nat.div_eq_of_lt hp1_lt, zero_add]
        have hd2 : φ p₂ / p ^ (α - 1) = p₂.2 := by
          dsimp only [φ]
          rw [Nat.add_mul_div_left _ _ (pow_pos hp_pos _), Nat.div_eq_of_lt hp2_lt, zero_add]
        rw [← hd1, ← hd2, heq]
      exact Prod.ext h1 h2
    rw [← hφ_img, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj hp₁ hp₂ h), Finset.sum_product]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hpy : ¬ p ∣ y := (Finset.mem_filter.mp hy).2
    have hbin : ∀ z : ℕ, ∃ m : ℤ,
        ((y + p ^ (α - 1) * z : ℕ) : ℤ) ^ k -
          ((y : ℤ) ^ k + (k : ℤ) * (y : ℤ) ^ (k - 1) * ((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ)) =
          ((p ^ α : ℕ) : ℤ) * m := by
      intro z
      have hpow_z : ((y + p ^ (α - 1) * z : ℕ) : ℤ) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℤ) * (y : ℤ) ^ (k - j) * (((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ)) ^ j := by
        push_cast
        rw [add_comm (y : ℤ) _, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hpow_z, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
      have hsucc : ∑ j ∈ Finset.range k,
          ((k.choose (j + 1) : ℤ) * (y : ℤ) ^ (k - (j + 1)) *
            (((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ)) ^ (j + 1)) =
          (k : ℤ) * (y : ℤ) ^ (k - 1) * ((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ) +
            ∑ j ∈ Finset.range k',
              (((k' + 1).choose (j + 2) : ℤ) * (y : ℤ) ^ ((k' + 1) - (j + 2)) *
                (((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ)) ^ (j + 2)) := by
        have hk1 : k = k' + 1 := hk'
        rw [hk1, Finset.sum_range_succ']
        have hterm0 :
            ((k' + 1).choose (0 + 1) : ℤ) * (y : ℤ) ^ ((k' + 1) - (0 + 1)) *
                (((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ)) ^ (0 + 1) =
              ((k' + 1 : ℕ) : ℤ) * (y : ℤ) ^ ((k' + 1) - 1) * ((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ) := by
          simp only [zero_add, Nat.choose_one_right, pow_one]
          ring
        rw [hterm0, add_comm]
      rw [hsucc]
      have hdvd : ((p ^ α : ℕ) : ℤ) ∣
          ∑ j ∈ Finset.range k',
            (((k' + 1).choose (j + 2) : ℤ) * (y : ℤ) ^ ((k' + 1) - (j + 2)) *
              (((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ)) ^ (j + 2)) := by
        refine Finset.dvd_sum fun j _ => ?_
        rw [mul_pow]
        push_cast
        rw [← pow_mul]
        have hexp : α ≤ (α - 1) * (j + 2) := by
          calc α ≤ (α - 1) * 2 := by omega
            _ ≤ (α - 1) * (j + 2) := Nat.mul_le_mul_left _ (by omega)
        have hp_dvd : (p : ℤ) ^ α ∣ (p : ℤ) ^ ((α - 1) * (j + 2)) := by
          exact_mod_cast Nat.pow_dvd_pow p hexp
        have hdvd1 : (p : ℤ) ^ α ∣ (p : ℤ) ^ ((α - 1) * (j + 2)) * (z : ℤ) ^ (j + 2) :=
          dvd_mul_of_dvd_left hp_dvd _
        exact dvd_mul_of_dvd_right hdvd1 _
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      linarith only [hm]
    have hsplit_sum :
        ∑ z ∈ Finset.range p, hlWaring_vmvE ((a : ℝ) * ((φ (y, z) : ℕ) : ℝ) ^ k / (p ^ α : ℕ)) =
          hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ k / (p ^ α : ℕ)) *
            ∑ z ∈ Finset.range p, hlWaring_vmvE (((a * k * y ^ (k - 1) : ℤ) : ℝ) * (z : ℝ) / p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hlWaring_vmvE_add]
      rcases hbin z with ⟨m, hm⟩
      refine hlWaring_vmvE_eq_of_int_sub (m := (a : ℤ) * m) ?_
      have hp0R : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpa0R : ((p ^ α : ℕ) : ℝ) ≠ 0 := by positivity
      have hmR : ((a : ℝ) * ((φ (y, z) : ℕ) : ℝ) ^ k -
          ((a : ℝ) * (y : ℝ) ^ k + (a * k * y ^ (k - 1) : ℝ) * ((p ^ (α - 1) : ℕ) : ℝ) * (z : ℝ))) =
          ((p ^ α : ℕ) : ℝ) * ((a : ℤ) * m : ℤ) := by
        have hm' : (a : ℤ) * (((φ (y, z) : ℕ) : ℤ) ^ k -
            ((y : ℤ) ^ k + (k : ℤ) * (y : ℤ) ^ (k - 1) * ((p ^ (α - 1) : ℕ) : ℤ) * (z : ℤ))) =
            ((p ^ α : ℕ) : ℤ) * ((a : ℤ) * m) := by
          dsimp only [φ]
          rw [hm]
          ring
        have := congrArg (Int.cast (R := ℝ)) hm'
        push_cast at this
        push_cast
        linarith only [this]
      have hdiv : (p : ℝ) ^ α = (p : ℝ) * (p : ℝ) ^ (α - 1) := by
        conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ']
      push_cast at hmR ⊢
      rw [hdiv] at hmR ⊢
      field_simp [hp0R, pow_ne_zero (α - 1) hp0R]
      linarith only [hmR]
    rw [hsplit_sum, hlWaring_completeExpSum_linear_int_eq p hp_pos]
    have hndvd : ¬ (p : ℤ) ∣ (a * k * y ^ (k - 1) : ℤ) := by
      intro hd
      have hdN : p ∣ a * k * y ^ (k - 1) := by exact_mod_cast hd
      rcases hp.dvd_mul.mp hdN with hak | hyk
      · rcases hp.dvd_mul.mp hak with ha | hk'
        · exact hpa ha
        · exact hpk hk'
      · exact hpy (hp.dvd_of_dvd_pow hyk)
    simp only [hndvd, ↓reduceIte, mul_zero]
  rw [hpart1, hpart2, add_zero]

/-- Prime-power reduction identity for complete exponential sums: for prime `p`, `p ∤ a`,
`k ≥ 1`, `p^τ ∣ k`, `¬ p^(τ+1) ∣ k`, and `α ≥ max k (2 τ + 2)`,
`S(p^α, a, k) = p^(k - 1) * S(p^(α - k), a, k)`. -/
theorem completeExpSum_prime_pow_reduction {p : ℕ} (hp : p.Prime) {a : ℕ} (hpa : ¬ p ∣ a)
    {k : ℕ} (hk : 1 ≤ k) {τ : ℕ} (hτ1 : p ^ τ ∣ k) (hτ2 : ¬ p ^ (τ + 1) ∣ k)
    {α : ℕ} (hαk : k ≤ α) (hατ : 2 * τ + 2 ≤ α) :
    completeExpSum (p ^ α) a k = (p : ℂ) ^ (k - 1) * completeExpSum (p ^ (α - k)) a k := by
  have hp_pos : 0 < p := hp.pos
  have hα2 : 2 ≤ α := by omega
  let S := Finset.range (p ^ α)
  let S_div := S.filter (fun x => p ∣ x)
  let S_ndiv := S.filter (fun x => ¬ p ∣ x)
  rw [completeExpSum_eq_sum_vmvE, ← Finset.sum_filter_add_sum_filter_not S (fun x => p ∣ x)]
  have hpart1 :
      ∑ x ∈ S_div, hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ k / (p ^ α : ℕ)) =
        (p : ℂ) ^ (k - 1) * completeExpSum (p ^ (α - k)) a k := by
    let U := Finset.range (p ^ (α - k)) ×ˢ Finset.range (p ^ (k - 1))
    let ψ : ℕ × ℕ → ℕ := fun uq => p * (uq.1 + p ^ (α - k) * uq.2)
    have hψ_img : U.image ψ = S_div := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, U, S_div, Finset.mem_filter,
        S, ψ]
      constructor
      · rintro ⟨⟨u₀, q₀⟩, ⟨hu₀, hq₀⟩, rfl⟩
        refine ⟨?_, dvd_mul_right p _⟩
        have hlt_in : u₀ + p ^ (α - k) * q₀ < p ^ (α - 1) := by
          calc u₀ + p ^ (α - k) * q₀
              < p ^ (α - k) + p ^ (α - k) * q₀ := by omega
            _ = p ^ (α - k) * (q₀ + 1) := by ring
            _ ≤ p ^ (α - k) * p ^ (k - 1) := Nat.mul_le_mul_left _ hq₀
            _ = p ^ (α - 1) := by rw [← pow_add]; congr 1; omega
        calc p * (u₀ + p ^ (α - k) * q₀) < p * p ^ (α - 1) := Nat.mul_lt_mul_of_pos_left hlt_in hp_pos
          _ = p ^ α := by conv_rhs => rw [show α = (α - 1) + 1 by omega, pow_succ']
      · rintro ⟨hx, ⟨u, rfl⟩⟩
        have hu_lt : u < p ^ (α - 1) := by
          have h1 : p * u < p * p ^ (α - 1) := by
            calc p * u < p ^ α := hx
              _ = p * p ^ (α - 1) := by conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ']
          exact Nat.lt_of_mul_lt_mul_left h1
        refine ⟨⟨u % p ^ (α - k), u / p ^ (α - k)⟩,
          ⟨Nat.mod_lt _ (pow_pos hp_pos _), ?_⟩, ?_⟩
        · have h1 : u < p ^ (α - k) * p ^ (k - 1) := by
            rw [← pow_add]
            convert hu_lt using 2
            omega
          exact Nat.div_lt_of_lt_mul ((mul_comm (p ^ (α - k)) (p ^ (k - 1))) ▸ h1)
        · rw [Nat.mod_add_div]
    have hψ_inj : Set.InjOn ψ ↑U := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, U] at hp₁ hp₂
      have heq' : p₁.1 + p ^ (α - k) * p₁.2 = p₂.1 + p ^ (α - k) * p₂.2 :=
        Nat.eq_of_mul_eq_mul_left hp_pos heq
      have h1 : p₁.1 = p₂.1 := by
        have hm1 : (p₁.1 + p ^ (α - k) * p₁.2) % p ^ (α - k) = p₁.1 := by
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hp₁.1
        have hm2 : (p₂.1 + p ^ (α - k) * p₂.2) % p ^ (α - k) = p₂.1 := by
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hp₂.1
        rw [← hm1, ← hm2, heq']
      have h2 : p₁.2 = p₂.2 := by
        have hd1 : (p₁.1 + p ^ (α - k) * p₁.2) / p ^ (α - k) = p₁.2 := by
          rw [Nat.add_mul_div_left _ _ (pow_pos hp_pos _), Nat.div_eq_of_lt hp₁.1, zero_add]
        have hd2 : (p₂.1 + p ^ (α - k) * p₂.2) / p ^ (α - k) = p₂.2 := by
          rw [Nat.add_mul_div_left _ _ (pow_pos hp_pos _), Nat.div_eq_of_lt hp₂.1, zero_add]
        rw [← hd1, ← hd2, heq']
      exact Prod.ext h1 h2
    rw [← hψ_img, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hψ_inj hp₁ hp₂ h), Finset.sum_product]
    have hterm : ∀ u₀ ∈ Finset.range (p ^ (α - k)), ∀ q₀ ∈ Finset.range (p ^ (k - 1)),
        hlWaring_vmvE ((a : ℝ) * ((ψ (u₀, q₀) : ℕ) : ℝ) ^ k / (p ^ α : ℕ)) =
          hlWaring_vmvE ((a : ℝ) * (u₀ : ℝ) ^ k / (p ^ (α - k) : ℕ)) := by
      intro u₀ _ q₀ _
      have hmod_pow : ((u₀ + p ^ (α - k) * q₀ : ℕ) : ℤ) ^ k ≡ (u₀ : ℤ) ^ k [ZMOD ((p ^ (α - k) : ℕ) : ℤ)] := by
        refine Int.ModEq.pow k ?_
        rw [Int.natCast_modEq_iff, Nat.ModEq, Nat.add_mul_mod_self_left]
      rcases Int.modEq_iff_dvd.mp hmod_pow with ⟨m, hm⟩
      refine hlWaring_vmvE_eq_of_int_sub (m := -(a : ℤ) * m) ?_
      have hmR : (u₀ : ℝ) ^ k - ((u₀ : ℝ) + ((p ^ (α - k) : ℕ) : ℝ) * q₀) ^ k =
          ((p ^ (α - k) : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hm
      have hp0R : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hsplit : (p : ℝ) ^ α = (p : ℝ) ^ k * (p : ℝ) ^ (α - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hαk]
      dsimp only [ψ]
      push_cast
      rw [mul_pow, hsplit]
      have hpow_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp0R
      have hsub_ne : (p : ℝ) ^ (α - k) ≠ 0 := pow_ne_zero (α - k) hp0R
      rw [mul_comm ((p : ℝ) ^ k) (((u₀ : ℝ) + (p : ℝ) ^ (α - k) * q₀) ^ k),
        ← mul_assoc (a : ℝ), mul_comm ((p : ℝ) ^ k) ((p : ℝ) ^ (α - k)),
        mul_div_mul_right _ _ hpow_ne, ← sub_div, ← mul_sub]
      push_cast at hmR
      have hmR' : ((u₀ : ℝ) + (p : ℝ) ^ (α - k) * (q₀ : ℝ)) ^ k - (u₀ : ℝ) ^ k =
          (p : ℝ) ^ (α - k) * (-m : ℝ) := by
        linarith only [hmR]
      rw [hmR']
      have hcancel : (a : ℝ) * ((p : ℝ) ^ (α - k) * (-m : ℝ)) / (p : ℝ) ^ (α - k) =
          -((a : ℝ) * (m : ℝ)) := by
        rw [mul_comm ((p : ℝ) ^ (α - k)) _, ← mul_assoc, mul_div_cancel_right₀ _ hsub_ne]
        ring
      rw [hcancel]
      ring
    calc ∑ u₀ ∈ Finset.range (p ^ (α - k)), ∑ q₀ ∈ Finset.range (p ^ (k - 1)),
            hlWaring_vmvE ((a : ℝ) * ((ψ (u₀, q₀) : ℕ) : ℝ) ^ k / (p ^ α : ℕ))
        = ∑ u₀ ∈ Finset.range (p ^ (α - k)), ∑ _q₀ ∈ Finset.range (p ^ (k - 1)),
            hlWaring_vmvE ((a : ℝ) * (u₀ : ℝ) ^ k / (p ^ (α - k) : ℕ)) := by
            refine Finset.sum_congr rfl fun u₀ hu₀ => Finset.sum_congr rfl fun q₀ hq₀ =>
              hterm u₀ hu₀ q₀ hq₀
      _ = ∑ u₀ ∈ Finset.range (p ^ (α - k)),
            (p : ℂ) ^ (k - 1) * hlWaring_vmvE ((a : ℝ) * (u₀ : ℝ) ^ k / (p ^ (α - k) : ℕ)) := by
            refine Finset.sum_congr rfl fun u₀ _ => ?_
            simp [Nat.cast_pow]
      _ = (p : ℂ) ^ (k - 1) * completeExpSum (p ^ (α - k)) a k := by
            rw [← Finset.mul_sum, completeExpSum_eq_sum_vmvE]
  have hpart2 : ∑ x ∈ S_ndiv, hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ k / (p ^ α : ℕ)) = 0 := by
    let t := α - τ - 1
    have ht1 : 1 ≤ t := by omega
    have ht_lt : t < α := by omega
    have hα_split : t + (τ + 1) = α := by omega
    let Y := (Finset.range (p ^ t)).filter (fun y => ¬ p ∣ y)
    let φ : ℕ × ℕ → ℕ := fun yz => yz.1 + p ^ t * yz.2
    have hφ_img : (Y ×ˢ Finset.range (p ^ (τ + 1))).image φ = S_ndiv := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Y, Finset.mem_filter, Finset.mem_range,
        S_ndiv, S, φ]
      constructor
      · rintro ⟨⟨y, z⟩, ⟨⟨hy, hpy⟩, hz⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · calc y + p ^ t * z < p ^ t + p ^ t * z := by omega
            _ = p ^ t * (z + 1) := by ring
            _ ≤ p ^ t * p ^ (τ + 1) := Nat.mul_le_mul_left _ hz
            _ = p ^ α := by rw [← pow_add, hα_split]
        · intro hdvd
          have hd_pow : p ∣ p ^ t := dvd_pow_self p (by omega)
          have hd_mul : p ∣ p ^ t * z := dvd_mul_of_dvd_left hd_pow z
          exact hpy ((Nat.dvd_add_left hd_mul).mp hdvd)
      · rintro ⟨hx, hpx⟩
        refine ⟨⟨x % p ^ t, x / p ^ t⟩, ⟨⟨Nat.mod_lt _ (pow_pos hp_pos _), ?_⟩, ?_⟩,
          Nat.mod_add_div x (p ^ t)⟩
        · intro hdvd
          have hd_pow : p ∣ p ^ t := dvd_pow_self p (by omega)
          have hd_mul : p ∣ p ^ t * (x / p ^ t) := dvd_mul_of_dvd_left hd_pow _
          have hsum_dvd : p ∣ x % p ^ t + p ^ t * (x / p ^ t) := dvd_add hdvd hd_mul
          rw [Nat.mod_add_div] at hsum_dvd
          exact hpx hsum_dvd
        · have hx' : x < p ^ t * p ^ (τ + 1) := by
            calc x < p ^ α := hx
              _ = p ^ t * p ^ (τ + 1) := by rw [← pow_add, hα_split]
          exact Nat.div_lt_of_lt_mul ((mul_comm (p ^ t) (p ^ (τ + 1))) ▸ hx')
    have hφ_inj : Set.InjOn φ ↑(Y ×ˢ Finset.range (p ^ (τ + 1))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have hp1_lt : p₁.1 < p ^ t := Finset.mem_range.mp (Finset.mem_filter.mp hp₁.1).1
      have hp2_lt : p₂.1 < p ^ t := Finset.mem_range.mp (Finset.mem_filter.mp hp₂.1).1
      have h1 : p₁.1 = p₂.1 := by
        have hm1 : φ p₁ % p ^ t = p₁.1 := by
          dsimp only [φ]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hp1_lt
        have hm2 : φ p₂ % p ^ t = p₂.1 := by
          dsimp only [φ]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hp2_lt
        rw [← hm1, ← hm2, heq]
      have h2 : p₁.2 = p₂.2 := by
        have hd1 : φ p₁ / p ^ t = p₁.2 := by
          dsimp only [φ]
          rw [Nat.add_mul_div_left _ _ (pow_pos hp_pos _), Nat.div_eq_of_lt hp1_lt, zero_add]
        have hd2 : φ p₂ / p ^ t = p₂.2 := by
          dsimp only [φ]
          rw [Nat.add_mul_div_left _ _ (pow_pos hp_pos _), Nat.div_eq_of_lt hp2_lt, zero_add]
        rw [← hd1, ← hd2, heq]
      exact Prod.ext h1 h2
    rcases hτ1 with ⟨m, hm_k⟩
    have hpm : ¬ p ∣ m := by
      intro hpm
      apply hτ2
      rcases hpm with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hm_k, hr, pow_succ]
      ring
    rw [← hφ_img, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj hp₁ hp₂ h), Finset.sum_product]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hpy : ¬ p ∣ y := (Finset.mem_filter.mp hy).2
    have hbin : ∀ z : ℕ, ∃ q₀ : ℤ,
        ((φ (y, z) : ℕ) : ℤ) ^ k -
          ((y : ℤ) ^ k + (k : ℤ) * (y : ℤ) ^ (k - 1) * ((p ^ t : ℕ) : ℤ) * (z : ℤ)) =
          ((p ^ α : ℕ) : ℤ) * q₀ := by
      intro z
      dsimp only [φ]
      have hpow_z : ((y + p ^ t * z : ℕ) : ℤ) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℤ) * (y : ℤ) ^ (k - j) * (((p ^ t : ℕ) : ℤ) * (z : ℤ)) ^ j := by
        push_cast
        rw [add_comm (y : ℤ) _, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hpow_z, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
      have hsucc : ∑ j ∈ Finset.range k,
          ((k.choose (j + 1) : ℤ) * (y : ℤ) ^ (k - (j + 1)) *
            (((p ^ t : ℕ) : ℤ) * (z : ℤ)) ^ (j + 1)) =
          (k : ℤ) * (y : ℤ) ^ (k - 1) * ((p ^ t : ℕ) : ℤ) * (z : ℤ) +
            ∑ j ∈ Finset.range k',
              (((k' + 1).choose (j + 2) : ℤ) * (y : ℤ) ^ ((k' + 1) - (j + 2)) *
                (((p ^ t : ℕ) : ℤ) * (z : ℤ)) ^ (j + 2)) := by
        have hk1 : k = k' + 1 := hk'
        rw [hk1, Finset.sum_range_succ']
        have hterm0 :
            ((k' + 1).choose (0 + 1) : ℤ) * (y : ℤ) ^ ((k' + 1) - (0 + 1)) *
                (((p ^ t : ℕ) : ℤ) * (z : ℤ)) ^ (0 + 1) =
              ((k' + 1 : ℕ) : ℤ) * (y : ℤ) ^ ((k' + 1) - 1) * ((p ^ t : ℕ) : ℤ) * (z : ℤ) := by
          simp only [zero_add, Nat.choose_one_right, pow_one]
          ring
        rw [hterm0, add_comm]
      rw [hsucc]
      have hdvd : ((p ^ α : ℕ) : ℤ) ∣
          ∑ j ∈ Finset.range k',
            (((k' + 1).choose (j + 2) : ℤ) * (y : ℤ) ^ ((k' + 1) - (j + 2)) *
              (((p ^ t : ℕ) : ℤ) * (z : ℤ)) ^ (j + 2)) := by
        refine Finset.dvd_sum fun j _ => ?_
        rw [mul_pow]
        have hexp : α ≤ t * (j + 2) := by
          have ht2 : α ≤ t * 2 := by dsimp only [t]; omega
          exact ht2.trans (Nat.mul_le_mul_left t (by omega))
        have hp_dvd : (p ^ α : ℤ) ∣ (p : ℤ) ^ (t * (j + 2)) := by
          exact_mod_cast Nat.pow_dvd_pow p hexp
        have hdvd1 : ((p ^ α : ℕ) : ℤ) ∣ (((p ^ t : ℕ) : ℤ) ^ (j + 2)) * (z : ℤ) ^ (j + 2) := by
          push_cast
          rw [← pow_mul]
          exact dvd_mul_of_dvd_left hp_dvd _
        exact dvd_mul_of_dvd_right hdvd1 _
      rcases hdvd with ⟨q₀, hq₀⟩
      refine ⟨q₀, ?_⟩
      linarith only [hq₀]
    have hsplit_sum :
        ∑ z ∈ Finset.range (p ^ (τ + 1)), hlWaring_vmvE ((a : ℝ) * ((φ (y, z) : ℕ) : ℝ) ^ k / (p ^ α : ℕ)) =
          hlWaring_vmvE ((a : ℝ) * (y : ℝ) ^ k / (p ^ α : ℕ)) *
            ∑ z ∈ Finset.range (p ^ (τ + 1)),
              hlWaring_vmvE (((a * m * y ^ (k - 1) * p ^ τ : ℤ) : ℝ) * (z : ℝ) / (p ^ (τ + 1) : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hlWaring_vmvE_add]
      rcases hbin z with ⟨q₀, hq₀⟩
      refine hlWaring_vmvE_eq_of_int_sub (m := (a : ℤ) * q₀) ?_
      have hp0R : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hdiv : (p : ℝ) ^ α = (p : ℝ) ^ t * (p : ℝ) ^ (τ + 1) := by
        rw [← pow_add, hα_split]
      have hkR : (k : ℝ) = (p : ℝ) ^ τ * (m : ℝ) := by exact_mod_cast hm_k
      have hmR : (a : ℝ) * ((φ (y, z) : ℕ) : ℝ) ^ k -
          ((a : ℝ) * (y : ℝ) ^ k +
            ((a : ℝ) * m * (y : ℝ) ^ (k - 1) * (p : ℝ) ^ τ) * ((p ^ t : ℕ) : ℝ) * (z : ℝ)) =
          ((p ^ α : ℕ) : ℝ) * ((a : ℤ) * q₀ : ℤ) := by
        have hm' : (a : ℤ) * (((φ (y, z) : ℕ) : ℤ) ^ k -
            ((y : ℤ) ^ k + (k : ℤ) * (y : ℤ) ^ (k - 1) * ((p ^ t : ℕ) : ℤ) * (z : ℤ))) =
            ((p ^ α : ℕ) : ℤ) * ((a : ℤ) * q₀) := by
          rw [hq₀]
          ring
        have := congrArg (Int.cast (R := ℝ)) hm'
        push_cast at this
        rw [hkR] at this
        push_cast
        linarith only [this]
      push_cast at hmR ⊢
      rw [hdiv] at hmR ⊢
      field_simp [hp0R, pow_ne_zero t hp0R, pow_ne_zero (τ + 1) hp0R]
      linarith only [hmR]
    rw [hsplit_sum, hlWaring_completeExpSum_linear_int_eq (p ^ (τ + 1)) (pow_pos hp_pos _)]
    have hndvd : ¬ ((p ^ (τ + 1) : ℕ) : ℤ) ∣ (a * m * y ^ (k - 1) * p ^ τ : ℤ) := by
      intro hd
      have hdN : p ^ (τ + 1) ∣ a * m * y ^ (k - 1) * p ^ τ := by exact_mod_cast hd
      have hd' : p * p ^ τ ∣ (a * m * y ^ (k - 1)) * p ^ τ := by
        simpa [pow_succ', mul_comm] using hdN
      have hpdvd : p ∣ a * m * y ^ (k - 1) :=
        (Nat.mul_dvd_mul_iff_right (pow_pos hp_pos τ)).mp hd'
      rcases hp.dvd_mul.mp hpdvd with ham | hyk
      · rcases hp.dvd_mul.mp ham with ha | hm'
        · exact hpa ha
        · exact hpm hm'
      · exact hpy (hp.dvd_of_dvd_pow hyk)
    simp only [hndvd, ↓reduceIte, mul_zero]
  rw [hpart1, hpart2, add_zero]

private lemma completeExpSum_prime_pow_bound {k : ℕ} (hk3 : 3 ≤ k) {p : ℕ} (hp : p.Prime) :
    ∀ (α a : ℕ), 1 ≤ α → ¬ p ∣ a →
      ‖completeExpSum (p ^ α) a k‖ ≤
        (if p < k ^ 6 then (k : ℝ) ^ 18 else 1) * ((p ^ α : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  have hk_pos : 0 < k := by omega
  have hk0R : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  have hp_pos : 0 < p := hp.pos
  have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hexp_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk_pos) (by positivity)
    linarith only [this]
  have hstep_alg : ∀ α₀ : ℕ, k ≤ α₀ →
      (p : ℝ) ^ (k - 1) * ((p ^ (α₀ - k) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) =
        ((p ^ α₀ : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    intro α₀ hαk
    push_cast
    rw [← Real.rpow_natCast (p : ℝ) (k - 1), ← Real.rpow_natCast (p : ℝ) (α₀ - k),
      ← Real.rpow_natCast (p : ℝ) α₀, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
      ← Real.rpow_add (by positivity : (0 : ℝ) < p)]
    congr 1
    have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h2 : ((α₀ - k : ℕ) : ℝ) = (α₀ : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hαk]
    rw [h1, h2]
    field_simp [hk0R]
    ring
  intro α
  induction α using Nat.strongRecOn with
  | ind α ih =>
      intro a hα hpa
      by_cases hpl : k ^ 6 ≤ p
      · simp only [not_lt.mpr hpl, ↓reduceIte, one_mul]
        have hpk : ¬ p ∣ k := by
          apply Nat.not_dvd_of_pos_of_lt hk_pos
          have hk2 : k < k ^ 6 := by
            calc k = k * 1 := (mul_one k).symm
              _ < k * k ^ 5 := Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow (by omega) (by omega)) hk_pos
              _ = k ^ 6 := by ring
          exact hk2.trans_le hpl
        rcases Nat.eq_or_lt_of_le hα with rfl | hα2
        · rw [pow_one]
          have hp_prime_bd := completeExpSum_prime_bound hp hpa (by omega : 1 ≤ k)
          have hk6R : (k : ℝ) ^ 6 ≤ (p : ℝ) := by exact_mod_cast hpl
          have hk_rpow : (k : ℝ) ≤ (p : ℝ) ^ (1 / 6 : ℝ) := by
            calc (k : ℝ) = ((k : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
                  rw [← Real.rpow_natCast (k : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg k)]
                  norm_num
              _ ≤ (p : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hk6R (by norm_num)
          have hsqrt : Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow p
          have h23 : (2 / 3 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
            have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
            have h1k : 1 / (k : ℝ) ≤ 1 / 3 :=
              one_div_le_one_div_of_le (by norm_num) hk3R
            linarith only [h1k]
          calc ‖completeExpSum p a k‖ ≤ (k : ℝ) * Real.sqrt (p : ℝ) := hp_prime_bd
            _ ≤ (p : ℝ) ^ (1 / 6 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by
                rw [hsqrt]
                exact mul_le_mul_of_nonneg_right hk_rpow (by positivity)
            _ = (p : ℝ) ^ (2 / 3 : ℝ) := by
                rw [← Real.rpow_add (by positivity : (0 : ℝ) < p)]
                norm_num
            _ ≤ (p : ℝ) ^ (1 - 1 / (k : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hp1R h23
        · by_cases hαk : α ≤ k
          · rw [completeExpSum_prime_pow_intermediate hp hpa hpk hα2 hαk, norm_pow,
              Complex.norm_natCast]
            push_cast
            rw [← Real.rpow_natCast (p : ℝ) (α - 1), ← Real.rpow_natCast (p : ℝ) α,
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
            refine Real.rpow_le_rpow_of_exponent_le hp1R ?_
            have h1 : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ α), Nat.cast_one]
            rw [h1]
            have hα_div : (α : ℝ) / (k : ℝ) ≤ 1 :=
              (div_le_one (by exact_mod_cast hk_pos)).mpr (by exact_mod_cast hαk)
            have heq : (α : ℝ) * (1 - 1 / (k : ℝ)) = (α : ℝ) - (α : ℝ) / (k : ℝ) := by ring
            linarith only [hα_div, heq]
          · have hα_gt : k < α := not_le.mp hαk
            have hτ1 : p ^ 0 ∣ k := by simp
            have hτ2 : ¬ p ^ (0 + 1) ∣ k := by simpa using hpk
            have hred := completeExpSum_prime_pow_reduction hp hpa (by omega : 1 ≤ k) hτ1 hτ2
              hα_gt.le (by omega : 2 * 0 + 2 ≤ α)
            rw [hred, norm_mul, norm_pow, Complex.norm_natCast]
            have ih' := ih (α - k) (by omega) a (by omega) hpa
            simp only [not_lt.mpr hpl, ↓reduceIte, one_mul] at ih'
            calc (p : ℝ) ^ (k - 1) * ‖completeExpSum (p ^ (α - k)) a k‖
                ≤ (p : ℝ) ^ (k - 1) * ((p ^ (α - k) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) :=
                    mul_le_mul_of_nonneg_left ih' (by positivity)
              _ = ((p ^ α : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := hstep_alg α hα_gt.le
      · have hlt : p < k ^ 6 := not_le.mp hpl
        simp only [hlt, ↓reduceIte]
        let τ := k.factorization p
        have hτ1 : p ^ τ ∣ k := Nat.ordProj_dvd k p
        have hτ2 : ¬ p ^ (τ + 1) ∣ k := by
          rw [hp.pow_dvd_iff_le_factorization hk_pos.ne']
          exact Nat.not_succ_le_self τ
        have h2τ_le : 2 ^ τ ≤ p ^ τ := Nat.pow_le_pow_left hp.two_le τ
        have hpτ_le : p ^ τ ≤ k := Nat.le_of_dvd hk_pos hτ1
        have h2τ_bd : 2 * τ + 2 ≤ 3 * k := by
          have := vmv_two_mul_le_two_pow τ
          omega
        by_cases hsmall : α < max k (2 * τ + 2)
        · have hα_lt : α < 3 * k := lt_of_lt_of_le hsmall (max_le (by omega) h2τ_bd)
          have htriv : ‖completeExpSum (p ^ α) a k‖ ≤ ((p ^ α : ℕ) : ℝ) := by
            rw [completeExpSum_eq_sum_vmvE]
            calc ‖∑ x ∈ Finset.range (p ^ α), hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ k / (p ^ α : ℕ))‖
                ≤ ∑ x ∈ Finset.range (p ^ α), ‖hlWaring_vmvE ((a : ℝ) * (x : ℝ) ^ k / (p ^ α : ℕ))‖ :=
                    norm_sum_le _ _
              _ = ∑ _x ∈ Finset.range (p ^ α), (1 : ℝ) := by
                    refine Finset.sum_congr rfl fun _ _ => hlWaring_norm_vmvE _
              _ = ((p ^ α : ℕ) : ℝ) := by simp
          have hsplit : ((p ^ α : ℕ) : ℝ) =
              ((p ^ α : ℕ) : ℝ) ^ (1 / (k : ℝ)) * ((p ^ α : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            have hpos : (0 : ℝ) < ((p ^ α : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_pos α
            rw [← Real.rpow_add hpos]
            simp
          have hfac : ((p ^ α : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ (k : ℝ) ^ 18 := by
            push_cast
            rw [← Real.rpow_natCast (p : ℝ) α, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
            have hexp_le : (α : ℝ) * (1 / (k : ℝ)) ≤ 3 := by
              have hαR : (α : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hα_lt.le
              calc (α : ℝ) * (1 / (k : ℝ)) = (α : ℝ) / (k : ℝ) := by ring
                _ ≤ (3 * (k : ℝ)) / (k : ℝ) :=
                    div_le_div_of_nonneg_right hαR (Nat.cast_nonneg k)
                _ = 3 := by field_simp [hk0R]
            have hp_ltR : (p : ℝ) ≤ (k : ℝ) ^ 6 := by exact_mod_cast hlt.le
            calc (p : ℝ) ^ ((α : ℝ) * (1 / (k : ℝ)))
                ≤ (p : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1R hexp_le
              _ = (p : ℝ) ^ (3 : ℕ) := Real.rpow_natCast (p : ℝ) 3
              _ ≤ ((k : ℝ) ^ (6 : ℕ)) ^ (3 : ℕ) :=
                  pow_le_pow_left₀ (by positivity) hp_ltR 3
              _ = (k : ℝ) ^ 18 := by ring
          calc ‖completeExpSum (p ^ α) a k‖ ≤ ((p ^ α : ℕ) : ℝ) := htriv
            _ = ((p ^ α : ℕ) : ℝ) ^ (1 / (k : ℝ)) * ((p ^ α : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := hsplit
            _ ≤ (k : ℝ) ^ 18 * ((p ^ α : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hfac (by positivity)
        · have hbig : max k (2 * τ + 2) ≤ α := not_lt.mp hsmall
          have hαk : k ≤ α := (le_max_left _ _).trans hbig
          have hατ : 2 * τ + 2 ≤ α := (le_max_right _ _).trans hbig
          have hred := completeExpSum_prime_pow_reduction hp hpa (by omega : 1 ≤ k) hτ1 hτ2
            hαk hατ
          rw [hred, norm_mul, norm_pow, Complex.norm_natCast]
          rcases Nat.eq_or_lt_of_le hαk with hα_eq | hα_gt
          · have hs1 : completeExpSum (p ^ (α - k)) a k = 1 := by
              rw [← hα_eq, Nat.sub_self, pow_zero]
              simp [completeExpSum, show k ≠ 0 by omega]
            have hk18 : 1 ≤ (k : ℝ) ^ 18 := by
              have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
              exact one_le_pow₀ hk1R
            have hnorm_eq : (p : ℝ) ^ (k - 1) = ((p ^ α : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
              have hstep0 := hstep_alg α hαk
              rw [show α - k = 0 by omega, pow_zero, Nat.cast_one, Real.one_rpow, mul_one] at hstep0
              exact hstep0
            rw [hs1, norm_one, mul_one, hnorm_eq]
            exact le_mul_of_one_le_left (by positivity) hk18
          · have ih' := ih (α - k) (by omega) a (by omega) hpa
            simp only [hlt, ↓reduceIte] at ih'
            calc (p : ℝ) ^ (k - 1) * ‖completeExpSum (p ^ (α - k)) a k‖
                ≤ (p : ℝ) ^ (k - 1) * ((k : ℝ) ^ 18 * ((p ^ (α - k) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) :=
                    mul_le_mul_of_nonneg_left ih' (by positivity)
              _ = (k : ℝ) ^ 18 * ((p : ℝ) ^ (k - 1) * ((p ^ (α - k) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by
                    ring
              _ = (k : ℝ) ^ 18 * ((p ^ α : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
                    rw [hstep_alg α hαk]

/-- Sharp complete exponential sum bound: for `k ≥ 1`, there exists `C > 0` (depending only on
`k`) such that for all `q ≥ 1` and `Coprime a q`, `‖S(q, a, k)‖ ≤ C * q^(1 - 1/k)`. -/
theorem completeExpSum_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ), 1 ≤ q → Nat.Coprime a q →
      ‖completeExpSum q a k‖ ≤ C * (q : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, zero_lt_one, fun q a hq hcop => ?_⟩
    simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one]
    rw [completeExpSum_linear_eq hq a]
    by_cases hq1 : q = 1
    · subst hq1
      simp
    · have hndvd : ¬ q ∣ a := by
        intro hd
        have : q ∣ Nat.gcd a q := Nat.dvd_gcd hd dvd_rfl
        rw [hcop.gcd_eq_one] at this
        exact hq1 (Nat.dvd_one.mp this)
      simp only [hndvd, ↓reduceIte, norm_zero, zero_le_one]
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two, fun q a hq hcop => ?_⟩
    calc ‖completeExpSum q a 2‖ ≤ Real.sqrt (2 * (q : ℝ)) :=
          completeExpSum_quadratic_bound hq hcop
      _ = Real.sqrt 2 * Real.sqrt (q : ℝ) := Real.sqrt_mul zero_le_two q
      _ = Real.sqrt 2 * (q : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) := by
          congr 1
          rw [Real.sqrt_eq_rpow]
          congr 1
          norm_num
  have hk3 : 3 ≤ k := by omega
  let B : ℝ := (k : ℝ) ^ 18
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB1 : 1 ≤ B := one_le_pow₀ hk1R
  have hmain : ∀ (q a : ℕ), 1 ≤ q → Nat.Coprime a q →
      ‖completeExpSum q a k‖ ≤
        (∏ _p ∈ q.primeFactors.filter (· < k ^ 6), B) * (q : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ih =>
        intro a hq hcop
        by_cases hq1 : q = 1
        · subst hq1
          simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty,
            Nat.cast_one, Real.one_rpow, mul_one]
          rw [completeExpSum_eq_sum_vmvE, Finset.range_one, Finset.sum_singleton]
          exact (hlWaring_norm_vmvE _).le
        · have hq2 : 2 ≤ q := by omega
          let p := q.minFac
          have hp : p.Prime := Nat.minFac_prime hq1
          let q₁ := p ^ q.factorization p
          let q₂ := q / q₁
          have hq_mul : q₁ * q₂ = q := Nat.ordProj_mul_ordCompl_eq_self q p
          have hq0 : q ≠ 0 := by omega
          have hcop_p : Nat.Coprime p q₂ := Nat.coprime_ordCompl hp hq0
          have hcop12 : Nat.Coprime q₁ q₂ := hcop_p.pow_left (q.factorization p)
          have hq₂_pos : 1 ≤ q₂ := Nat.ordCompl_pos p hq0
          have hp_dvd : p ∣ q := Nat.minFac_dvd q
          have hfac_pos : 1 ≤ q.factorization p := (hp.dvd_iff_one_le_factorization hq0).mp hp_dvd
          have hp_le_q₁ : p ≤ q₁ := by
            have h1 : p ^ 1 ≤ p ^ (q.factorization p) := Nat.pow_le_pow_right hp.pos hfac_pos
            simpa [q₁] using h1
          have hq₂_lt : q₂ < q := by
            calc q₂ = 1 * q₂ := (one_mul q₂).symm
              _ < p * q₂ := Nat.mul_lt_mul_of_pos_right hp.one_lt hq₂_pos
              _ ≤ q₁ * q₂ := Nat.mul_le_mul_right q₂ hp_le_q₁
              _ = q := hq_mul
          have hmul := completeExpSum_mul_coprime hcop12 a hk
          rw [hq_mul] at hmul
          have hpa : ¬ p ∣ a := by
            intro h
            have hd : p ∣ Nat.gcd a q := Nat.dvd_gcd h hp_dvd
            rw [hcop.gcd_eq_one] at hd
            exact hp.ne_one (Nat.dvd_one.mp hd)
          have hpq₂ : ¬ p ∣ q₂ := Nat.not_dvd_ordCompl hp hq0
          have hpa1 : ¬ p ∣ a * q₂ ^ (k - 1) := by
            intro hd
            rcases hp.dvd_mul.mp hd with ha | hq₂'
            · exact hpa ha
            · exact hpq₂ (hp.dvd_of_dvd_pow hq₂')
          have hcop_a2 : Nat.Coprime a q₂ := by
            have hq₂_dvd : q₂ ∣ q := Nat.ordCompl_dvd q p
            exact hcop.coprime_dvd_right hq₂_dvd
          have hcop2 : Nat.Coprime (a * q₁ ^ (k - 1)) q₂ :=
            hcop_a2.mul_left (hcop12.pow_left (k - 1))
          have hbd1 := completeExpSum_prime_pow_bound hk3 hp (q.factorization p) (a * q₂ ^ (k - 1))
            hfac_pos hpa1
          have hbd2 := ih q₂ hq₂_lt (a * q₁ ^ (k - 1)) hq₂_pos hcop2
          have hq₁0 : q₁ ≠ 0 := (Nat.ordProj_pos q p).ne'
          have hq₂0 : q₂ ≠ 0 := by omega
          have hpf : q.primeFactors = insert p q₂.primeFactors := by
            rw [← hq_mul, Nat.primeFactors_mul hq₁0 hq₂0]
            have hq₁_pf : q₁.primeFactors = {p} := Nat.primeFactors_prime_pow (by omega : q.factorization p ≠ 0) hp
            rw [hq₁_pf, Finset.singleton_union]
          have hp_not_mem : p ∉ q₂.primeFactors := fun hm =>
            hpq₂ (Nat.dvd_of_mem_primeFactors hm)
          have hfilt :
              q.primeFactors.filter (· < k ^ 6) =
                if p < k ^ 6 then insert p (q₂.primeFactors.filter (· < k ^ 6))
                else q₂.primeFactors.filter (· < k ^ 6) := by
            rw [hpf]
            ext r
            simp only [Finset.mem_filter, Finset.mem_insert]
            split_ifs with hlt <;> simp only [Finset.mem_insert, Finset.mem_filter]
            · constructor
              · rintro ⟨rfl | hr, hrlt⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hr, hrlt⟩
              · rintro (rfl | ⟨hr, hrlt⟩)
                · exact ⟨Or.inl rfl, hlt⟩
                · exact ⟨Or.inr hr, hrlt⟩
            · constructor
              · rintro ⟨rfl | hr, hrlt⟩
                · exact False.elim (hlt hrlt)
                · exact ⟨hr, hrlt⟩
              · rintro ⟨hr, hrlt⟩
                exact ⟨Or.inr hr, hrlt⟩
          have hp_not_filt : p ∉ q₂.primeFactors.filter (· < k ^ 6) := fun h =>
            hp_not_mem (Finset.mem_filter.mp h).1
          have hprod_eq :
              ∏ _r ∈ q.primeFactors.filter (· < k ^ 6), B =
                (if p < k ^ 6 then B else 1) *
                  ∏ _r ∈ q₂.primeFactors.filter (· < k ^ 6), B := by
            rw [hfilt]
            split_ifs with hlt
            · rw [Finset.prod_insert hp_not_filt]
            · rw [one_mul]
          have hqrpow : (q : ℝ) ^ (1 - 1 / (k : ℝ)) =
              (q₁ : ℝ) ^ (1 - 1 / (k : ℝ)) * (q₂ : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [← hq_mul]
            push_cast
            exact Real.mul_rpow (Nat.cast_nonneg q₁) (Nat.cast_nonneg q₂)
          rw [hmul, norm_mul, hprod_eq, hqrpow]
          have hbd1' : ‖completeExpSum q₁ (a * q₂ ^ (k - 1)) k‖ ≤
              (if p < k ^ 6 then B else 1) * (q₁ : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            simpa [q₁, B] using hbd1
          calc ‖completeExpSum q₁ (a * q₂ ^ (k - 1)) k‖ * ‖completeExpSum q₂ (a * q₁ ^ (k - 1)) k‖
              ≤ ((if p < k ^ 6 then B else 1) * (q₁ : ℝ) ^ (1 - 1 / (k : ℝ))) *
                  ((∏ _r ∈ q₂.primeFactors.filter (· < k ^ 6), B) *
                    (q₂ : ℝ) ^ (1 - 1 / (k : ℝ))) :=
                  mul_le_mul hbd1' hbd2 (norm_nonneg _) (by positivity)
            _ = _ := by ring
  let U : Finset ℕ := (Finset.range (k ^ 6)).filter Nat.Prime
  let C : ℝ := ∏ _p ∈ U, B
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one hB1
  refine ⟨C, hC_pos, fun q a hq hcop => ?_⟩
  have hsub : q.primeFactors.filter (· < k ^ 6) ⊆ U := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
  have hprod_le : ∏ _p ∈ q.primeFactors.filter (· < k ^ 6), B ≤ C :=
    hlWaring_prod_const_le_of_subset_of_one_le hsub hB1
  exact (hmain q a hq hcop).trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-- Epsilon-relaxed complete exponential sum bound: for `k ≥ 1` and `ε ≥ 0`, there exists `C > 0`
such that for all `q ≥ 1` and `Coprime a q`, `‖S(q, a, k)‖ ≤ C * q^(1 - 1/k + ε)`. -/
theorem completeExpSum_bound_rpow {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ), 1 ≤ q → Nat.Coprime a q →
      ‖completeExpSum q a k‖ ≤ C * (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := completeExpSum_bound hk
  refine ⟨C, hC_pos, fun q a hq hcop => ?_⟩
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrpow : (q : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hq1R (by linarith only [hε])
  exact (hC q a hq hcop).trans (mul_le_mul_of_nonneg_left hrpow hC_pos.le)

end AnalyticNumberTheory.ExponentialSums
