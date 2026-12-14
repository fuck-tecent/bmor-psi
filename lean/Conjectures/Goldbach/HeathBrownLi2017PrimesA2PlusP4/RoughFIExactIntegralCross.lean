import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPsiMod
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModel
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralAux
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralTiling
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralL2

/-!
# Exact Cross-Term Cancellation for `dispModelE` against `gaussPosWeight`

Proves `dispModelE_cross_sum_sub_main_le`: for `G₀ < z₀`, the cross-sum
`∑ z ∈ zBox X M, dispModelE X z₀ H M G₀ z * (∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z)`
matches `dispMainTerm X z₀ H M G₀` up to explicit diagonal and boundary/AP errors.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section DispCross

/-- Existence of a base solution `z_base` to `(w₂ * z_base).im = b₂^2` and `2 ∣ (w₂ * z_base).re`. -/
private lemma exists_base_sol_im_eq_sq {w₂ : GaussianInt} (hpri : IsPrimary w₂) (hprim : IsPrimitive w₂)
    (b₂ : ℕ) : ∃ z₀ : GaussianInt, (w₂ * z₀).im = (b₂ : ℤ) ^ 2 ∧ (2 : ℤ) ∣ (w₂ * z₀).re := by
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hprim with ⟨u, v, huv⟩
  set z₁ : GaussianInt := ⟨v * (b₂ : ℤ) ^ 2, u * (b₂ : ℤ) ^ 2⟩
  have him1 : (w₂ * z₁).im = (b₂ : ℤ) ^ 2 := by
    rw [gmul_im]; dsimp only [z₁]; linear_combination (b₂ : ℤ) ^ 2 * huv
  have hwn_odd : Odd w₂.norm := by
    rw [gnorm_eq]; rcases hpri with ⟨hr, hi, _⟩
    have hr' : Odd w₂.re := Int.odd_iff.mpr hr
    have hi' : Even w₂.im := Int.even_iff.mpr hi
    rcases hr' with ⟨a, ha⟩; rcases hi' with ⟨c, hc⟩
    exact ⟨2 * a ^ 2 + 2 * a + 2 * c ^ 2, by rw [ha, hc]; ring⟩
  rcases Int.even_or_odd (w₂ * z₁).re with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨z₁, him1, ⟨t, by linarith⟩⟩
  · refine ⟨z₁ + star w₂, ?_, ?_⟩
    · rw [mul_add, mul_star_eq_norm]; simp [him1]
    · rw [mul_add, mul_star_eq_norm]
      have hre : (w₂ * z₁ + (w₂.norm : GaussianInt)).re = (w₂ * z₁).re + w₂.norm := by simp
      rw [hre]; rcases hwn_odd with ⟨s, hs⟩; exact ⟨t + s + 1, by linarith⟩

/-- All solutions `z` to `(w₂ * z).im = b₂^2 ∧ 2 ∣ (w₂ * z).re` form a single AP `z₀ + 2 t · star w₂`. -/
private lemma sol_im_eq_sq_iff_ap {w₂ z₀ : GaussianInt} (hpri : IsPrimary w₂) (hprim : IsPrimitive w₂)
    {b₂ : ℕ} (h0 : (w₂ * z₀).im = (b₂ : ℤ) ^ 2 ∧ (2 : ℤ) ∣ (w₂ * z₀).re) (z : GaussianInt) :
    ((w₂ * z).im = (b₂ : ℤ) ^ 2 ∧ (2 : ℤ) ∣ (w₂ * z).re) ↔
      ∃ t : ℤ, z = z₀ + (⟨2 * t, 0⟩ : GaussianInt) * star w₂ := by
  have hwn_odd : Odd w₂.norm := by
    rw [gnorm_eq]; rcases hpri with ⟨hr, hi, _⟩
    rcases Int.odd_iff.mpr hr with ⟨a, ha⟩; rcases Int.even_iff.mpr hi with ⟨c, hc⟩
    exact ⟨2 * a ^ 2 + 2 * a + 2 * c ^ 2, by rw [ha, hc]; ring⟩
  constructor
  · rintro ⟨him, hre⟩
    set δ := z - z₀
    have hδ_im : w₂.re * δ.im + w₂.im * δ.re = 0 := by
      have : (w₂ * δ).im = 0 := by rw [mul_sub]; simp [him, h0.1]
      rwa [gmul_im] at this
    have hcop : IsCoprime w₂.re w₂.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim
    have hd_re : w₂.re ∣ δ.re := hcop.dvd_of_dvd_mul_left ⟨-δ.im, by linarith⟩
    rcases hd_re with ⟨s, hs⟩
    have hre_ne : w₂.re ≠ 0 := by rcases hpri with ⟨hr, _, _⟩; omega
    have hδ_im_eq : δ.im = -s * w₂.im := by
      apply mul_left_cancel₀ hre_ne; rw [hs] at hδ_im; linarith
    have hδ_eq : δ = (⟨s, 0⟩ : GaussianInt) * star w₂ := by
      ext
      · simp [hs, mul_comm]
      · simp [hδ_im_eq]
    have h2s : (2 : ℤ) ∣ s := by
      have h2δ : (2 : ℤ) ∣ (w₂ * δ).re := by
        rw [mul_sub]; exact dvd_sub hre h0.2
      have hre_eq : (w₂ * δ).re = s * w₂.norm := by
        rw [hδ_eq, ← mul_assoc, mul_comm w₂, mul_assoc, mul_star_eq_norm]; simp
      rw [hre_eq] at h2δ
      rcases Int.even_or_odd s with ⟨t, ht⟩ | ho
      · exact ⟨t, by linarith⟩
      · exfalso; rcases ho.mul hwn_odd with ⟨u, hu⟩; rcases h2δ with ⟨v, hv⟩; omega
    rcases h2s with ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    calc z = z₀ + δ := by dsimp only [δ]; ring
      _ = z₀ + (⟨2 * t, 0⟩ : GaussianInt) * star w₂ := by rw [hδ_eq]
  · rintro ⟨t, rfl⟩
    have hmul : w₂ * (z₀ + (⟨2 * t, 0⟩ : GaussianInt) * star w₂) =
        w₂ * z₀ + (⟨2 * t * w₂.norm, 0⟩ : GaussianInt) := by
      calc _ = w₂ * z₀ + (⟨2 * t, 0⟩ : GaussianInt) * (w₂ * star w₂) := by ring
        _ = w₂ * z₀ + (⟨2 * t, 0⟩ : GaussianInt) * (w₂.norm : GaussianInt) := by rw [mul_star_eq_norm]
        _ = _ := by ext <;> simp
    rw [hmul]
    exact ⟨by simp [h0.1], by simpa using dvd_add h0.2 ⟨t * w₂.norm, by ring⟩⟩

/-- Block averaging of `psiMod g w₁ (z₀ + 2 t · star w₂)` over ANY contiguous integer interval `Ico t_lo t_hi`. -/
private lemma cross_ap_interval_sum_approx {g : ℕ} (hg : 1 ≤ g) (hodd : Odd g) (hsqf : Squarefree g)
    {w₁ w₂ z₀ : GaussianInt} (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂)
    {b₂ : ℕ} (hcop_b : Nat.Coprime b₂ g) (him : (w₂ * z₀).im = (b₂ : ℤ) ^ 2)
    (t_lo t_hi : ℤ) (hle : t_lo ≤ t_hi) :
    let N : ℕ := (t_hi - t_lo).toNat
    |(∑ t ∈ Finset.Ico t_lo t_hi, psiMod g w₁ (z₀ + (⟨2 * t, 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)) -
      (if (g : ℤ) ∣ detIm w₁ w₂ then (N : ℝ) / (Nat.totient g : ℝ) else 0)| ≤ 2 * (g : ℝ) := by
  dsimp only
  set N : ℕ := (t_hi - t_lo).toNat
  set m := N / g; set r := N % g
  have hN_eq : N = m * g + r := by dsimp only [m, r]; rw [mul_comm]; exact (Nat.div_add_mod N g).symm
  have hr_lt : r < g := Nat.mod_lt N (by omega)
  have hshift : ∀ k : ℕ, (∑ t ∈ Finset.Ico t_lo t_hi, psiMod g w₁ (z₀ + (⟨2 * t, 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)) =
      ∑ s ∈ Finset.range N, psiMod g w₁ (z₀ + (⟨2 * (t_lo + (s : ℤ)), 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ) := by
    intro _
    refine Finset.sum_bij (fun t _ => (t - t_lo).toNat) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
    · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
    · intro s hs; simp only [Finset.mem_range] at hs
      exact ⟨t_lo + (s : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_Ico] at ht
      have : t_lo + (((t - t_lo).toNat : ℕ) : ℤ) = t := by omega
      rw [this]
  rw [hshift 0, hN_eq, Finset.sum_range_add]
  -- Evaluate the `m * g` part in `m` blocks of length `g`
  have hblocks : (∑ s ∈ Finset.range (m * g),
      psiMod g w₁ (z₀ + (⟨2 * (t_lo + (s : ℤ)), 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)) =
      if (g : ℤ) ∣ detIm w₁ w₂ then ((m * g : ℕ) : ℝ) / (Nat.totient g : ℝ) else 0 := by
    clear hN_eq hr_lt hshift
    induction m with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * g = k * g + g := by ring
      rw [hmul, Finset.sum_range_add, ih]
      set z_k : GaussianInt := z₀ + (⟨2 * (t_lo + ((k * g : ℕ) : ℤ)), 0⟩ : GaussianInt) * star w₂
      have him_k : (w₂ * z_k).im = (b₂ : ℤ) ^ 2 := by
        dsimp only [z_k]
        calc (w₂ * (z₀ + (⟨2 * (t_lo + ((k * g : ℕ) : ℤ)), 0⟩ : GaussianInt) * star w₂)).im
            = (w₂ * z₀ + (⟨2 * (t_lo + ((k * g : ℕ) : ℤ)), 0⟩ : GaussianInt) * (w₂ * star w₂)).im := by ring_nf
          _ = (w₂ * z₀).im := by rw [mul_star_eq_norm]; simp
          _ = (b₂ : ℤ) ^ 2 := him
      have hblock_eq : (∑ x ∈ Finset.range g,
            psiMod g w₁ (z₀ + (⟨2 * (t_lo + ((k * g + x : ℕ) : ℤ)), 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)) =
          (∑ x ∈ Finset.range g, psiMod g w₁ (z_k + (⟨2 * (x : ℤ), 0⟩ : GaussianInt) * star w₂)) / (Nat.totient g : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
        congr 2; dsimp only [z_k]; ext <;> simp <;> ring
      rw [hblock_eq]
      have havg := psiMod_cross_avg hg hodd hsqf hprim₁ hprim₂ hcop_b him_k
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      have hsum_g : (∑ x ∈ Finset.range g, psiMod g w₁ (z_k + (⟨2 * (x : ℤ), 0⟩ : GaussianInt) * star w₂)) =
          if (g : ℤ) ∣ detIm w₁ w₂ then (g : ℝ) else 0 := by
        have h1 := congrArg (fun v => (g : ℝ) * v) havg
        rw [← mul_assoc, mul_one_div_cancel hg_ne, one_mul] at h1
        rw [h1]; split_ifs <;> ring
      rw [hsum_g]; split_ifs <;> (push_cast; ring)
  rw [hblocks]
  have hrem_bd : |∑ x ∈ Finset.range r,
      psiMod g w₁ (z₀ + (⟨2 * (t_lo + ((m * g + x : ℕ) : ℤ)), 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)| ≤ (r : ℝ) := by
    calc _ ≤ ∑ x ∈ Finset.range r,
            |psiMod g w₁ (z₀ + (⟨2 * (t_lo + ((m * g + x : ℕ) : ℤ)), 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun _ _ => abs_psiMod_div_totient_le_one hg hsqf _ _
      _ = (r : ℝ) := by simp
  have hr_R : (r : ℝ) ≤ (g : ℝ) := by exact_mod_cast hr_lt.le
  by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hphi1 : (1 : ℝ) ≤ (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < g)
    have hdiff : ((m * g : ℕ) : ℝ) / (Nat.totient g : ℝ) + (∑ x ∈ Finset.range r,
          psiMod g w₁ (z₀ + (⟨2 * (t_lo + ((m * g + x : ℕ) : ℤ)), 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)) -
        ((m * g + r : ℕ) : ℝ) / (Nat.totient g : ℝ) =
        (∑ x ∈ Finset.range r,
          psiMod g w₁ (z₀ + (⟨2 * (t_lo + ((m * g + x : ℕ) : ℤ)), 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ)) -
        (r : ℝ) / (Nat.totient g : ℝ) := by push_cast; ring
    rw [hdiff]
    have hr_div : |(r : ℝ) / (Nat.totient g : ℝ)| ≤ (r : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self (Nat.cast_nonneg _) hphi1
    exact (abs_sub _ _).trans (by linarith)
  · rw [ite_eq_right hd, ite_eq_right hd, zero_add, sub_zero]
    linarith

/-- Integer count of `t ∈ ℤ` with `L² < u₀ + 2 * t * Δ ≤ R²` approximates `(R² - L²) / (2 |Δ|)` within `1`. -/
private lemma card_int_ap_in_Ioc_approx (u₀ Δ : ℤ) (hΔ : Δ ≠ 0) (a b : ℝ) (hab : a ≤ b) :
    ∃ t_lo t_hi : ℤ, t_lo ≤ t_hi ∧
      (∀ t : ℤ, t ∈ Finset.Ico t_lo t_hi ↔ a < (u₀ : ℝ) + 2 * (t : ℝ) * (Δ : ℝ) ∧ (u₀ : ℝ) + 2 * (t : ℝ) * (Δ : ℝ) ≤ b) ∧
      |(((t_hi - t_lo).toNat : ℕ) : ℝ) - (b - a) / (2 * (Δ.natAbs : ℝ))| ≤ 1 := by
  have hq_pos : (0 : ℝ) < (Δ.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hΔ)
  by_cases hpos : 0 < Δ
  · have hΔ_eq : (Δ : ℝ) = (Δ.natAbs : ℝ) := by
      have h1 : (Δ : ℤ) = (Δ.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
      simpa using congrArg (Int.cast (R := ℝ)) h1
    set s : ℝ := 2 * (Δ : ℝ)
    have hs_pos : 0 < s := by dsimp only [s]; rw [hΔ_eq]; positivity
    set lo : ℤ := ⌊(a - (u₀ : ℝ)) / s⌋ + 1
    set hi : ℤ := ⌊(b - (u₀ : ℝ)) / s⌋ + 1
    have hle : lo ≤ hi := by
      have : (a - (u₀ : ℝ)) / s ≤ (b - (u₀ : ℝ)) / s := div_le_div_of_nonneg_right (by linarith) hs_pos.le
      have := Int.floor_mono this; omega
    refine ⟨lo, hi, hle, fun t => ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (a - (u₀ : ℝ)) / s < (t : ℝ) := by
          have := Int.lt_floor_add_one ((a - (u₀ : ℝ)) / s)
          have hlo : (lo : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
          dsimp only [lo] at hlo; push_cast at hlo; linarith
        have h2' : (t : ℝ) ≤ (b - (u₀ : ℝ)) / s := by
          have := Int.floor_le ((b - (u₀ : ℝ)) / s)
          have hhi : (t : ℝ) ≤ ((⌊(b - (u₀ : ℝ)) / s⌋ : ℤ) : ℝ) := by exact_mod_cast (by omega : t ≤ ⌊(b - (u₀ : ℝ)) / s⌋)
          linarith
        have ha := (div_lt_iff₀ hs_pos).mp h1'
        have hb := (le_div_iff₀ hs_pos).mp h2'
        dsimp only [s] at ha hb; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have ha : (a - (u₀ : ℝ)) / s < (t : ℝ) := (div_lt_iff₀ hs_pos).mpr (by dsimp only [s]; linarith)
        have hb : (t : ℝ) ≤ (b - (u₀ : ℝ)) / s := (le_div_iff₀ hs_pos).mpr (by dsimp only [s]; linarith)
        have h1' : ⌊(a - (u₀ : ℝ)) / s⌋ < t := Int.floor_lt.mpr ha
        have h2' : t ≤ ⌊(b - (u₀ : ℝ)) / s⌋ := Int.le_floor.mpr hb
        dsimp only [lo, hi]; omega
    · have hN : (((hi - lo).toNat : ℕ) : ℝ) = ((⌊(b - (u₀ : ℝ)) / s⌋ : ℤ) : ℝ) - ((⌊(a - (u₀ : ℝ)) / s⌋ : ℤ) : ℝ) := by
        have h1 : (((hi - lo).toNat : ℕ) : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
        have h2 : (((hi - lo).toNat : ℕ) : ℝ) = ((hi - lo : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; dsimp only [hi, lo]; push_cast; ring
      have hba : (b - a) / (2 * (Δ.natAbs : ℝ)) = (b - (u₀ : ℝ)) / s - (a - (u₀ : ℝ)) / s := by
        dsimp only [s]; rw [hΔ_eq]; ring
      rw [hN, hba, abs_le]
      have fa1 := Int.floor_le ((a - (u₀ : ℝ)) / s); have fa2 := Int.lt_floor_add_one ((a - (u₀ : ℝ)) / s)
      have fb1 := Int.floor_le ((b - (u₀ : ℝ)) / s); have fb2 := Int.lt_floor_add_one ((b - (u₀ : ℝ)) / s)
      constructor <;> linarith
  · have hneg : Δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hΔ
    have hΔ_eq : -(Δ : ℝ) = (Δ.natAbs : ℝ) := by
      have h1 : (-Δ : ℤ) = (Δ.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hneg.le).symm
      simpa using congrArg (Int.cast (R := ℝ)) h1
    set s : ℝ := 2 * (-(Δ : ℝ))
    have hs_pos : 0 < s := by dsimp only [s]; rw [hΔ_eq]; positivity
    set lo : ℤ := ⌈((u₀ : ℝ) - b) / s⌉
    set hi : ℤ := ⌈((u₀ : ℝ) - a) / s⌉
    have hle : lo ≤ hi := Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hs_pos.le)
    refine ⟨lo, hi, hle, fun t => ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : ((u₀ : ℝ) - b) / s ≤ (t : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast h1)
        have h2' : (t : ℝ) < ((u₀ : ℝ) - a) / s := by
          by_contra hge; push Not at hge
          have : hi ≤ t := Int.ceil_le.mpr hge
          omega
        have hb := (div_le_iff₀ hs_pos).mp h1'
        have ha := (lt_div_iff₀ hs_pos).mp h2'
        dsimp only [s] at ha hb; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have hb : ((u₀ : ℝ) - b) / s ≤ (t : ℝ) := (div_le_iff₀ hs_pos).mpr (by dsimp only [s]; linarith)
        have ha : (t : ℝ) < ((u₀ : ℝ) - a) / s := (lt_div_iff₀ hs_pos).mpr (by dsimp only [s]; linarith)
        exact ⟨Int.ceil_le.mpr hb, Int.lt_ceil.mpr ha⟩
    · have hN : (((hi - lo).toNat : ℕ) : ℝ) = ((⌈((u₀ : ℝ) - a) / s⌉ : ℤ) : ℝ) - ((⌈((u₀ : ℝ) - b) / s⌉ : ℤ) : ℝ) := by
        have h1 : (((hi - lo).toNat : ℕ) : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
        have h2 : (((hi - lo).toNat : ℕ) : ℝ) = ((hi - lo : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; dsimp only [hi, lo]; push_cast; ring
      have hba : (b - a) / (2 * (Δ.natAbs : ℝ)) = ((u₀ : ℝ) - a) / s - ((u₀ : ℝ) - b) / s := by
        dsimp only [s]; rw [hΔ_eq]; ring
      rw [hN, hba, abs_le]
      have ca1 := Int.le_ceil (((u₀ : ℝ) - a) / s); have ca2 := Int.ceil_lt_add_one (((u₀ : ℝ) - a) / s)
      have cb1 := Int.le_ceil (((u₀ : ℝ) - b) / s); have cb2 := Int.ceil_lt_add_one (((u₀ : ℝ) - b) / s)
      constructor <;> linarith

/-- Per-`b₂` contiguous AP interval parametrization and `psiMod_cross_avg` estimate. -/
private lemma dispCross_inner_b2 {X z₀ H M G₀ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H) (hM : 1 ≤ M) (hG₀z₀ : G₀ < z₀)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0)
    {g j₁ j₂ b₂ : ℕ} (hg : g ∈ oddSqfUpTo G₀) (hj₂ : j₂ ∈ Finset.range H)
    (hb₂ : b₂ ∈ subRoughs X z₀ H j₂) :
    let q := (detIm w₁ w₂).natAbs
    ∃ N_t : ℕ,
      (N_t : ℝ) ≤ subSqLen X H j₁ / (2 * (q : ℝ)) + 1 ∧
      (isRectInterior X H w₁ w₂ j₁ j₂ → |(N_t : ℝ) - subSqLen X H j₁ / (2 * (q : ℝ))| ≤ 1) ∧
      |(∑ z ∈ zBox X M,
          if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
             (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
             imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
             (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
            psiMod g w₁ z / (Nat.totient g : ℝ) else 0) -
        (if (g : ℤ) ∣ detIm w₁ w₂ then (N_t : ℝ) / (Nat.totient g : ℝ) else 0)| ≤ 2 * (g : ℝ) := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
  have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
  have hg' := mem_oddSqfUpTo_iff.mp hg
  have hcop_b : ∀ b ∈ subRoughs X z₀ H j₂, Nat.Coprime b g := fun b hb => by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpg' : p ∣ g := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp_lt : p < z₀ := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpg') (lt_of_le_of_lt hg'.2.1 hG₀z₀)
    have hb_box : b ∈ boxRoughs X z₀ := by rw [← biUnion_subRoughs_eq hX hH]; exact Finset.mem_biUnion.mpr ⟨j₂, hj₂, hb⟩
    exact (mem_boxRoughs_iff.mp hb_box).2 p hp hp_lt hpb
  have hstar_ne : star w₂ ≠ 0 := by
    intro h0; have : w₂ = 0 := by simpa using congrArg star h0
    rw [this] at hpp2; simp [Zsqrtd.norm] at hpp2; omega
  obtain ⟨zb, hzb_im, hzb_re⟩ := exists_base_sol_im_eq_sq hpp2.2.2.1 hpp2.2.2.2 b₂
  have hL1_le_R1 : (subLeft X H j₁ : ℝ) ^ 2 ≤ (subRight X H j₁ : ℝ) ^ 2 := by
    have := subSqLen_nonneg X H j₁; unfold subSqLen at this; linarith
  obtain ⟨t_lo0, t_hi0, hle0, hiff0, hcard0⟩ :=
    card_int_ap_in_Ioc_approx (w₁ * zb).im (detIm w₁ w₂) hdet
      ((subLeft X H j₁ : ℝ) ^ 2) ((subRight X H j₁ : ℝ) ^ 2) hL1_le_R1
  have him_ap : ∀ t : ℤ, imProdR w₁ (((zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂).re : ℝ),
      ((zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂).im : ℝ)) =
      ((w₁ * zb).im : ℝ) + 2 * (t : ℝ) * (detIm w₁ w₂ : ℝ) := fun t => by
    rw [imProdR_intCast]; unfold detIm; simp; ring
  have hre1_ap : ∀ t : ℤ, reProdR w₁ (((zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂).re : ℝ),
      ((zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂).im : ℝ)) =
      ((w₁ * zb).re : ℝ) + 2 * (t : ℝ) * (dotRe w₁ w₂ : ℝ) := fun t => by
    rw [reProdR_intCast]; unfold dotRe; simp; ring
  have hre2_ap : ∀ t : ℤ, reProdR w₂ (((zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂).re : ℝ),
      ((zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂).im : ℝ)) =
      ((w₂ * zb).re : ℝ) + 2 * (t : ℝ) * (w₂.norm : ℝ) := fun t => by
    rw [reProdR_intCast, gnorm_eq]; simp; ring
  -- Valid t's form a convex subset of Finset.Ico t_lo0 t_hi0, hence a Finset.Ico t_lo t_hi!
  set Tvalid := (Finset.Ico t_lo0 t_hi0).filter (fun t =>
    let z := zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂
    (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
    (2 : ℝ) ≤ reProdR w₂ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₂ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ))
  have hT_conv : ∀ t₁ ∈ Tvalid, ∀ t₂ ∈ Tvalid, ∀ t : ℤ, t₁ ≤ t → t ≤ t₂ → t ∈ Tvalid := by
    intro t₁ ht₁ t₂ ht₂ t h1t ht2
    rcases Finset.mem_filter.mp ht₁ with ⟨hI1, h1a, h1b, h1c, h1d⟩
    rcases Finset.mem_filter.mp ht₂ with ⟨hI2, h2a, h2b, h2c, h2d⟩
    simp only [Finset.mem_Ico] at hI1 hI2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only; rw [hre1_ap, hre2_ap]
    rw [hre1_ap] at h1a h1b h2a h2b
    rw [hre2_ap] at h1c h1d h2c h2d
    have h1R : (t₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1t
    have h2R : (t : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht2
    have hlin : ∀ (α β L U : ℝ), L ≤ α + β * (t₁ : ℝ) → α + β * (t₁ : ℝ) ≤ U →
        L ≤ α + β * (t₂ : ℝ) → α + β * (t₂ : ℝ) ≤ U → L ≤ α + β * (t : ℝ) ∧ α + β * (t : ℝ) ≤ U := by
      intro α β L U a1 b1 a2 b2
      by_cases hβ : 0 ≤ β <;> constructor <;> nlinarith
    have c1 := hlin ((w₁ * zb).re : ℝ) (2 * (dotRe w₁ w₂ : ℝ)) 2 (2 * (boxK X : ℝ))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have c2 := hlin ((w₂ * zb).re : ℝ) (2 * (w₂.norm : ℝ)) 2 (2 * (boxK X : ℝ))
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hT_ico : ∃ t_lo t_hi : ℤ, t_lo ≤ t_hi ∧ Tvalid = Finset.Ico t_lo t_hi := by
    by_cases hne : Tvalid.Nonempty
    · refine ⟨Tvalid.min' hne, Tvalid.max' hne + 1,
        by have := Finset.min'_le Tvalid _ (Finset.max'_mem Tvalid hne); omega, ?_⟩
      ext t; simp only [Finset.mem_Ico]
      exact ⟨fun ht => ⟨Finset.min'_le Tvalid t ht, by have := Finset.le_max' Tvalid t ht; omega⟩,
        fun ⟨h1, h2⟩ => hT_conv _ (Finset.min'_mem Tvalid hne) _ (Finset.max'_mem Tvalid hne) t h1 (by omega)⟩
    · exact ⟨0, 0, le_rfl, by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; rfl⟩
  rcases hT_ico with ⟨t_lo, t_hi, hle_t, hT_eq⟩
  -- Bijection between valid z ∈ zBox and t ∈ Tvalid
  have hsum_eq_T : (∑ z ∈ zBox X M,
      if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
         (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
         imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
         (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
        psiMod g w₁ z / (Nat.totient g : ℝ) else 0) =
      ∑ t ∈ Finset.Ico t_lo t_hi, psiMod g w₁ (zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂) / (Nat.totient g : ℝ) := by
    rw [← hT_eq, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun t _ => zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht0, hr1a, hr1b, hr2a, hr2b⟩
      set z := zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂
      have hsol := (sol_im_eq_sq_iff_ap hpp2.2.2.1 hpp2.2.2.2 ⟨hzb_im, hzb_re⟩ z).mpr ⟨t, rfl⟩
      rcases hsol.2 with ⟨k2z, hk2z⟩
      have hk2_bounds : 1 ≤ k2z ∧ k2z ≤ (boxK X : ℤ) := by
        rw [reProdR_intCast, hk2z] at hr2a hr2b
        have h1 : (2 : ℤ) ≤ 2 * k2z := by exact_mod_cast hr2a
        have h2 : 2 * k2z ≤ 2 * (boxK X : ℤ) := by exact_mod_cast hr2b
        omega
      let k₂ : ℕ := k2z.toNat
      have hk₂_mem : k₂ ∈ Finset.Icc 1 (boxK X) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hw2z : w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt) :=
        Zsqrtd.ext (by rw [hk2z]; dsimp [k₂]; omega) hsol.1
      have him1_r := (hiff0 t).mp ht0
      rw [← him_ap t] at him1_r
      have hz_mem : z ∈ zBox X M := by
        have hb₂_box : b₂ ∈ boxRoughs X z₀ := by rw [← biUnion_subRoughs_eq hX hH]; exact Finset.mem_biUnion.mpr ⟨j₂, hj₂, hb₂⟩
        have hbnd := box_pair_bounds_and_odd hX hz₀ hk₂_mem hb₂_box
        have hnp : w₂.norm * z.norm = ((2 * k₂) ^ 2 + b₂ ^ 4 : ℕ) := by
          rw [← Zsqrtd.norm_mul, hw2z, gnorm_eq]; push_cast; ring
        have hz_nn : 0 ≤ z.norm := by rw [gnorm_eq]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hz_pos : 1 ≤ z.norm := by
          by_contra h0; have : z.norm = 0 := by omega
          rw [this, mul_zero] at hnp; have : 0 < (2 * k₂) ^ 2 + b₂ ^ 4 := by have := hbnd.1; omega
          omega
        have hle : z.norm.natAbs ≤ X / M := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
          have hwM : M ≤ w₂.norm.natAbs := by
            have : (M : ℤ) ≤ (w₂.norm.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg (by omega)]; exact hpp2.1
            exact_mod_cast this
          have hmul : w₂.norm.natAbs * z.norm.natAbs = (2 * k₂) ^ 2 + b₂ ^ 4 := by
            have : ((w₂.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = ((2 * k₂) ^ 2 + b₂ ^ 4 : ℕ) := by
              rw [Nat.cast_mul, Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg hz_nn, hnp]
            exact_mod_cast this
          calc z.norm.natAbs * M = M * z.norm.natAbs := mul_comm _ _
            _ ≤ w₂.norm.natAbs * z.norm.natAbs := Nat.mul_le_mul_right _ hwM
            _ ≤ X := by omega
        exact mem_zBox_iff.mpr ⟨hz_pos, by rw [← Int.natAbs_of_nonneg hz_nn]; exact_mod_cast hle⟩
      exact Finset.mem_filter.mpr ⟨hz_mem, hr1a, hr1b, him1_r.1, him1_r.2, k₂, hk₂_mem, hw2z⟩
    · intro t₁ _ t₂ _ heq
      have h1 : (⟨2 * t₁, 0⟩ : GaussianInt) * star w₂ = (⟨2 * t₂, 0⟩ : GaussianInt) * star w₂ := by
        have := congrArg (fun u => u - zb) heq; simpa using this
      have h2 := mul_right_cancel₀ hstar_ne h1
      have h3 := congrArg Zsqrtd.re h2; dsimp only at h3; omega
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨_, hr1a, hr1b, him1a, him1b, k₂, hk₂, hw2z⟩
      have hsol : (w₂ * z).im = (b₂ : ℤ) ^ 2 ∧ (2 : ℤ) ∣ (w₂ * z).re :=
        ⟨by rw [hw2z], ⟨(k₂ : ℤ), by rw [hw2z]⟩⟩
      rcases (sol_im_eq_sq_iff_ap hpp2.2.2.1 hpp2.2.2.2 ⟨hzb_im, hzb_re⟩ z).mp hsol with ⟨t, rfl⟩
      have ht0 : t ∈ Finset.Ico t_lo0 t_hi0 := (hiff0 t).mpr (by rw [← him_ap t]; exact ⟨him1a, him1b⟩)
      set zt := zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂
      have hr2 : (2 : ℝ) ≤ reProdR w₂ ((zt.re : ℝ), (zt.im : ℝ)) ∧
          reProdR w₂ ((zt.re : ℝ), (zt.im : ℝ)) ≤ 2 * (boxK X : ℝ) := by
        rw [reProdR_intCast, hw2z]; dsimp only; have := Finset.mem_Icc.mp hk₂
        exact ⟨by exact_mod_cast (by omega : 2 ≤ 2 * k₂), by exact_mod_cast (by omega : 2 * k₂ ≤ 2 * boxK X)⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨ht0, hr1a, hr1b, hr2.1, hr2.2⟩, rfl⟩
  refine ⟨(t_hi - t_lo).toNat, ?_, ?_, ?_⟩
  · have hle_card : (t_hi - t_lo).toNat ≤ (t_hi0 - t_lo0).toNat := by
      have hc : (Finset.Ico t_lo t_hi).card ≤ (Finset.Ico t_lo0 t_hi0).card := by
        rw [← hT_eq]; exact Finset.card_filter_le _ _
      rwa [Int.card_Ico, Int.card_Ico] at hc
    have hle_R : (((t_hi - t_lo).toNat : ℕ) : ℝ) ≤ (((t_hi0 - t_lo0).toNat : ℕ) : ℝ) := by exact_mod_cast hle_card
    have hup := (abs_le.mp hcard0).2
    unfold subSqLen; linarith
  · intro hint
    have hT_all : Tvalid = Finset.Ico t_lo0 t_hi0 := by
      apply Finset.filter_true_of_mem; intro t ht0
      set z := zb + (⟨2 * t, 0⟩ : GaussianInt) * star w₂
      have him1_r := (hiff0 t).mp ht0; rw [← him_ap t] at him1_r
      have hsol := (sol_im_eq_sq_iff_ap hpp2.2.2.1 hpp2.2.2.2 ⟨hzb_im, hzb_re⟩ z).mpr ⟨t, rfl⟩
      have him2_r : imProdR w₂ ((z.re : ℝ), (z.im : ℝ)) = (b₂ : ℝ) ^ 2 := by rw [imProdR_intCast, hsol.1]; push_cast; rfl
      rw [subRoughs, mem_roughInterval_iff] at hb₂
      have hin := hint _ ⟨him1_r.1.le, him1_r.2⟩ _
        ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : subLeft X H j₂ ≤ b₂)) 2,
         pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb₂.2.1) 2⟩
      rw [← him2_r] at hin
      exact (inKBoxR_imProd_iff hdet ((z.re : ℝ), (z.im : ℝ))).mpr hin
    have heq_card : (t_hi - t_lo).toNat = (t_hi0 - t_lo0).toNat := by
      have hc := congrArg Finset.card (hT_eq.symm.trans hT_all)
      rwa [Int.card_Ico, Int.card_Ico] at hc
    rw [heq_card]; exact hcard0
  · rw [hsum_eq_T]
    exact cross_ap_interval_sum_approx hg'.1 hg'.2.2.1 hg'.2.2.2 hpp1.2.2.2 hpp2.2.2.2 (hcop_b b₂ hb₂) hzb_im t_lo t_hi hle_t

/-- Per-triple `(g, j₁, j₂)` AP-interval bound for the cross term when `c8(w₁, w₂) = 4`. -/
private lemma dispCross_per_gj_bound {X z₀ H M G₀ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hG₀z₀ : G₀ < z₀)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0)
    {g j₁ j₂ : ℕ} (hg : g ∈ oddSqfUpTo G₀) (_hj₁ : j₁ ∈ Finset.range H) (hj₂ : j₂ ∈ Finset.range H) :
    let q := (detIm w₁ w₂).natAbs
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(∑ b₂ ∈ subRoughs X z₀ H j₂,
        8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
          ∑ z ∈ zBox X M,
            if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
               (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
               imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
               (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
              psiMod g w₁ z / (Nat.totient g : ℝ) else 0) -
      (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) *
        ((if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
          ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ))| ≤
    (if isRectBoundary X H w₁ w₂ j₁ j₂ then
      (if (g : ℤ) ∣ detIm w₁ w₂ then 8 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) else 0) +
    24 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (g : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
  have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hg' := mem_oddSqfUpTo_iff.mp hg
  have hL1_pos : 0 < subSqLen X H j₁ := subSqLen_pos hH hH4
  have hc1_nn : 0 ≤ ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ := div_nonneg (Nat.cast_nonneg _) hL1_pos.le
  have hphi1 : (1 : ℝ) ≤ (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < g)
  have hR1_le : ((subRoughs X z₀ H j₁).card : ℝ) ≤ (W : ℝ) := by
    exact_mod_cast (card_subRoughs_le_sub_endpoints X z₀ H j₁).trans (subRight_sub_subLeft_le (j := j₁) hH)
  have hR2_le : ((subRoughs X z₀ H j₂).card : ℝ) ≤ (W : ℝ) := by
    exact_mod_cast (card_subRoughs_le_sub_endpoints X z₀ H j₂).trans (subRight_sub_subLeft_le (j := j₂) hH)
  by_cases hext : isRectExterior X H w₁ w₂ j₁ j₂
  · -- Exterior box: BOTH sides are 0!
    have hzeroL : ∀ b₂ ∈ subRoughs X z₀ H j₂, ∀ z ∈ zBox X M,
        ¬ ((2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
           (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
           imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
           (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt))) := by
      rintro b₂ hb₂ z _ ⟨h1, h2, h3, h4, k₂, hk₂, heq⟩
      have hre2 : (2 : ℝ) ≤ reProdR w₂ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₂ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) := by
        rw [reProdR_intCast, heq]; dsimp only; have := Finset.mem_Icc.mp hk₂
        exact ⟨by exact_mod_cast (by omega : 2 ≤ 2 * k₂), by exact_mod_cast (by omega : 2 * k₂ ≤ 2 * boxK X)⟩
      have him2 : imProdR w₂ ((z.re : ℝ), (z.im : ℝ)) = (b₂ : ℝ) ^ 2 := by rw [imProdR_intCast, heq]; simp
      have hin := (inKBoxR_imProd_iff hdet ((z.re : ℝ), (z.im : ℝ))).mp ⟨h1, h2, hre2.1, hre2.2⟩
      rw [him2] at hin
      rw [subRoughs, mem_roughInterval_iff] at hb₂
      exact hext _ ⟨h3.le, h4⟩ _ ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : subLeft X H j₂ ≤ b₂)) 2,
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb₂.2.1) 2⟩ hin
    have hL0 : (∑ b₂ ∈ subRoughs X z₀ H j₂, 8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
        ∑ z ∈ zBox X M, if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
          (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
          imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
          (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
          psiMod g w₁ z / (Nat.totient g : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun b₂ hb₂ => by
        rw [Finset.sum_eq_zero fun z hz => ite_eq_right (hzeroL b₂ hb₂ z hz), mul_zero]
    have hR0 : (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) = 0 := by
      by_cases hi : isInteriorBox X z₀ H w₁ w₂ j₁ j₂
      · rw [ite_eq_left hi]
        by_cases h1 : (subRoughs X z₀ H j₁).Nonempty
        · by_cases h2 : (subRoughs X z₀ H j₂).Nonempty
          · rcases h1 with ⟨b₁, hb₁⟩; rcases h2 with ⟨b₂, hb₂⟩
            exact absurd (hi b₁ hb₁ b₂ hb₂) (isExteriorBox_of_isRectExterior hext b₁ hb₁ b₂ hb₂)
          · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; simp
      · exact ite_eq_right hi
    rw [hL0, hR0, zero_div, mul_zero, sub_zero, abs_zero]
    have h1 : 0 ≤ (if isRectBoundary X H w₁ w₂ j₁ j₂ then
        (if (g : ℤ) ∣ detIm w₁ w₂ then 8 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) else 0) := by
      split_ifs <;> positivity
    have h2 : 0 ≤ 24 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (g : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) := by positivity
    linarith
  · -- Non-exterior: either isRectInterior or isRectBoundary
    have hinner_b2 : ∀ b₂ ∈ subRoughs X z₀ H j₂, _ := fun b₂ hb₂ => dispCross_inner_b2 (j₁ := j₁) hX hz₀ hH hM hG₀z₀ hw₁ hw₂ hdet hg hj₂ hb₂
    by_cases hint : isRectInterior X H w₁ w₂ j₁ j₂
    · rw [ite_eq_right (fun h : isRectBoundary X H w₁ w₂ j₁ j₂ => h.1 hint), zero_add,
        ite_eq_left (isInteriorBox_of_isRectInterior hint)]
      have hmain_split : (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) *
          (((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) / (q : ℝ)) =
          ∑ _b₂ ∈ subRoughs X z₀ H j₂,
            8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
              (if (g : ℤ) ∣ detIm w₁ w₂ then (subSqLen X H j₁ / (2 * (q : ℝ))) / (Nat.totient g : ℝ) else 0) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        split_ifs
        · field_simp [hL1_pos.ne', hq_pos.ne']; ring
        · ring
      rw [hmain_split, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ b₂ ∈ subRoughs X z₀ H j₂, (24 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (g : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₂ hb₂ => ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
            obtain ⟨N_t, _, hNt_in, hNt_sum⟩ := hinner_b2 b₂ hb₂
            have hNt_ap := hNt_in hint
            have hdiff : |(if (g : ℤ) ∣ detIm w₁ w₂ then (N_t : ℝ) / (Nat.totient g : ℝ) else 0) -
                (if (g : ℤ) ∣ detIm w₁ w₂ then (subSqLen X H j₁ / (2 * (q : ℝ))) / (Nat.totient g : ℝ) else 0)| ≤ 1 := by
              split_ifs
              · rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (Nat.totient g : ℝ))]
                exact (div_le_self (abs_nonneg _) hphi1).trans hNt_ap
              · rw [sub_self, abs_zero]; norm_num
            set S_z := ∑ z ∈ zBox X M,
              if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
                 (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                 imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
                 (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
                psiMod g w₁ z / (Nat.totient g : ℝ) else 0
            have htri : |S_z -
                (if (g : ℤ) ∣ detIm w₁ w₂ then (subSqLen X H j₁ / (2 * (q : ℝ))) / (Nat.totient g : ℝ) else 0)| ≤ 3 * (g : ℝ) := by
              have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg'.1
              have := (abs_sub_le S_z (if (g : ℤ) ∣ detIm w₁ w₂ then (N_t : ℝ) / (Nat.totient g : ℝ) else 0) _).trans
                (add_le_add hNt_sum hdiff)
              linarith
            calc _ ≤ (8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁)) * (3 * (g : ℝ)) :=
                  mul_le_mul_of_nonneg_left htri (by positivity)
              _ = _ := by ring
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    · -- Boundary box (¬ isRectInterior ∧ ¬ isRectExterior)
      have hbd : isRectBoundary X H w₁ w₂ j₁ j₂ := ⟨hint, hext⟩
      rw [ite_eq_left hbd]
      have hL_bd : |∑ b₂ ∈ subRoughs X z₀ H j₂, 8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
          ∑ z ∈ zBox X M, if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
            (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
            imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
            (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
            psiMod g w₁ z / (Nat.totient g : ℝ) else 0| ≤
          (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) +
          24 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (g : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) := by
        calc _ ≤ ∑ b₂ ∈ subRoughs X z₀ H j₂,
            ((if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) * (((subRoughs X z₀ H j₁).card : ℝ) / (q : ℝ)) +
             24 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (g : ℝ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₂ hb₂ => ?_)
              rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hc1_nn)]
              obtain ⟨N_t, hNt_le, _, hNt_sum⟩ := hinner_b2 b₂ hb₂
              have hphi_pos : (0 : ℝ) < (Nat.totient g : ℝ) := by linarith
              have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg'.1
              have h1 := (abs_sub_abs_le_abs_sub _ _).trans hNt_sum
              have h2 : |if (g : ℤ) ∣ detIm w₁ w₂ then (N_t : ℝ) / (Nat.totient g : ℝ) else 0| ≤
                  (if (g : ℤ) ∣ detIm w₁ w₂ then (subSqLen X H j₁ / (2 * (q : ℝ))) / (Nat.totient g : ℝ) else 0) + 1 := by
                by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
                · rw [ite_eq_left hd, ite_eq_left hd, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hphi_pos.le)]
                  have hle1 : (N_t : ℝ) / (Nat.totient g : ℝ) ≤ (subSqLen X H j₁ / (2 * (q : ℝ)) + 1) / (Nat.totient g : ℝ) :=
                    div_le_div_of_nonneg_right hNt_le hphi_pos.le
                  have h1div : (1 : ℝ) / (Nat.totient g : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 hphi_pos.le
                  rw [add_div] at hle1; linarith
                · rw [ite_eq_right hd, ite_eq_right hd, abs_zero]; norm_num
              refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤
                  (if (g : ℤ) ∣ detIm w₁ w₂ then (subSqLen X H j₁ / (2 * (q : ℝ))) / (Nat.totient g : ℝ) else 0) + 3 * (g : ℝ))
                  (mul_nonneg (by norm_num) hc1_nn)).trans_eq ?_
              by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
              · rw [ite_eq_left hd, ite_eq_left hd]; field_simp [hL1_pos.ne', hq_pos.ne']; ring
              · rw [ite_eq_right hd, ite_eq_right hd]; ring
          _ = (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) *
                ((((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)) / (q : ℝ)) +
              24 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (g : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := by
              have hprod : ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) / (q : ℝ) ≤ (W : ℝ) ^ 2 / (q : ℝ) :=
                div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul hR1_le hR2_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hq_pos.le
              have hnn : 0 ≤ (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) := by
                by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
                · rw [ite_eq_left hd]; exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
                · rw [ite_eq_right hd]
              linarith [mul_le_mul_of_nonneg_left hprod hnn]
      have hR_bd : |(if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) *
          ((if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ))| ≤
          (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) := by
        have hnn1 : 0 ≤ (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) := by
          by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
          · rw [ite_eq_left hd]; exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
          · rw [ite_eq_right hd]
        have hnn2 : 0 ≤ (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ) := by
          refine div_nonneg ?_ hq_pos.le
          by_cases hi : isInteriorBox X z₀ H w₁ w₂ j₁ j₂
          · rw [ite_eq_left hi]; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · rw [ite_eq_right hi]
        rw [abs_of_nonneg (mul_nonneg hnn1 hnn2)]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hq_pos.le) hnn1
        by_cases hi : isInteriorBox X z₀ H w₁ w₂ j₁ j₂
        · rw [ite_eq_left hi, sq]; exact mul_le_mul hR1_le hR2_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · rw [ite_eq_right hi]; exact sq_nonneg _
      have h44 : (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) +
          (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) =
          (if (g : ℤ) ∣ detIm w₁ w₂ then 8 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) := by
        by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
        · simp only [ite_eq_left hd]; ring
        · simp only [ite_eq_right hd]; ring
      exact (abs_sub _ _).trans (by linarith)

/-- **Theorem 2b**: Exact cross-term identity matching `dispMainTerm X z₀ H M G₀` for `G₀ < z₀`. -/
theorem dispModelE_cross_sum_sub_main_le {X z₀ H M G₀ : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) (hG₀z₀ : G₀ < z₀) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(∑ z ∈ zBox X M, dispModelE X z₀ H M G₀ z *
        (∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z)) - dispMainTerm X z₀ H M G₀| ≤
      432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) +
      23040 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
        (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) +
      23328 * (M : ℝ) ^ 2 * (H : ℝ) * (G₀ : ℝ) ^ 2 := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set Pset := primaryPrimitiveSet M
  set Gset := oddSqfUpTo G₀
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hP2_le : boxP2 X ≤ 3 * boxP1 X := by
    have hN : 16 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by unfold boxP1 at hP1; omega
    unfold boxP1 boxP2; omega
  have hR_le_3P1 : ((boxRoughs X z₀).card : ℝ) ≤ 3 * (boxP1 X : ℝ) := by
    have h1 : (boxRoughs X z₀).card ≤ (Finset.Icc (boxP1 X) (boxP2 X)).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : (boxRoughs X z₀).card ≤ 3 * boxP1 X)
  have hGset_card : (Gset.card : ℝ) ≤ (G₀ : ℝ) := by
    have : Gset.card ≤ (Finset.Icc 1 G₀).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this; exact_mod_cast (by omega : Gset.card ≤ G₀)
  have hsum_G : (∑ g ∈ Gset, (g : ℝ)) ≤ (G₀ : ℝ) ^ 2 := by
    calc _ ≤ ∑ _g ∈ Gset, (G₀ : ℝ) := Finset.sum_le_sum fun g hg => by exact_mod_cast (mem_oddSqfUpTo_iff.mp hg).2.1
      _ = (Gset.card : ℝ) * (G₀ : ℝ) := by simp
      _ ≤ (G₀ : ℝ) * (G₀ : ℝ) := mul_le_mul_of_nonneg_right hGset_card (Nat.cast_nonneg _)
      _ = (G₀ : ℝ) ^ 2 := by ring
  let termW : GaussianInt → GaussianInt → ℝ := fun w z =>
    if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ ((w * z).im : ZMod 8) = 1 then
      8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
        ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ) else 0
  have hdisp_eq : ∀ z, dispModelE X z₀ H M G₀ z = ∑ w ∈ Pset, termW w z := by
    intro z; unfold dispModelE
    by_cases hpar : (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im
    · rw [ite_eq_left hpar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_; dsimp only [termW]
      by_cases him : ((w * z).im : ZMod 8) = 1
      · rw [ite_eq_left him, ite_eq_left ⟨hpar.1, hpar.2, him⟩]; ring
      · rw [ite_eq_right him, ite_eq_right (fun h => him h.2.2), mul_zero]
    · rw [ite_eq_right hpar]; symm
      exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => hpar ⟨h.1, h.2.1⟩)
  -- Split into diagonal (w₁ = w₂) + off-diagonal (detIm w₁ w₂ ≠ 0)
  have hsplit : (∑ z ∈ zBox X M, dispModelE X z₀ H M G₀ z * ∑ w ∈ Pset, gaussPosWeight X z₀ w z) =
      (∑ w ∈ Pset, ∑ z ∈ zBox X M, termW w z * gaussPosWeight X z₀ w z) +
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        ∑ z ∈ zBox X M, termW w₁ z * gaussPosWeight X z₀ w₂ z) := by
    have h1 : ∀ z ∈ zBox X M, dispModelE X z₀ H M G₀ z * (∑ w ∈ Pset, gaussPosWeight X z₀ w z) =
        (∑ w ∈ Pset, termW w z * gaussPosWeight X z₀ w z) +
        ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), termW w₁ z * gaussPosWeight X z₀ w₂ z := by
      intro z _; rw [hdisp_eq z, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      have h2 : (∑ w₂ ∈ Pset, termW w₁ z * gaussPosWeight X z₀ w₂ z) =
          (∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ = 0), termW w₁ z * gaussPosWeight X z₀ w₂ z) +
          (∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), termW w₁ z * gaussPosWeight X z₀ w₂ z) := by
        simpa only [ne_eq] using (Finset.sum_filter_add_sum_filter_not Pset (fun w₂ => detIm w₁ w₂ = 0) _).symm
      rw [h2]; congr 1
      have hfilt_eq : Pset.filter (fun w₂ => detIm w₁ w₂ = 0) = {w₁} := by
        ext w₂; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hw₂, hd⟩ => ((detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₂).mp hd).symm,
               fun h => h.symm ▸ ⟨hw₁, (detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₁).mpr rfl⟩⟩
      rw [hfilt_eq, Finset.sum_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1; exact Finset.sum_comm
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  -- Diagonal bound: ≤ 432 * G₀ * (boxK X + M)
  have hdiag : |∑ w ∈ Pset, ∑ z ∈ zBox X M, termW w z * gaussPosWeight X z₀ w z| ≤
      432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) := by
    have hper_w : ∀ w ∈ Pset, (∑ z ∈ zBox X M, gaussPosWeight X z₀ w z) ≤
        ((boxRoughs X z₀).card : ℝ) * ((boxK X : ℝ) / (M : ℝ) + 1) := by
      intro w hw
      have hpp := mem_primaryPrimitiveSet_iff.mp hw
      have hw_ne : w ≠ 0 := fun h0 => by rw [h0] at hpp; simp [Zsqrtd.norm] at hpp; omega
      have hwn_ge : M ≤ w.norm.natAbs := by
        have h1 : (M : ℤ) ≤ (w.norm.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg (by omega)]; exact hpp.1
        exact_mod_cast h1
      have hswap : (∑ z ∈ zBox X M, gaussPosWeight X z₀ w z) =
          ∑ b ∈ boxRoughs X z₀, ∑ k ∈ Finset.Icc 1 (boxK X),
            ∑ z ∈ zBox X M, if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
        unfold gaussPosWeight
        calc _ = ∑ k ∈ Finset.Icc 1 (boxK X), ∑ z ∈ zBox X M, ∑ b ∈ boxRoughs X z₀,
                  if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := Finset.sum_comm
          _ = ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀, ∑ z ∈ zBox X M,
                  if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      have hper_b : ∀ b ∈ boxRoughs X z₀,
          (∑ k ∈ Finset.Icc 1 (boxK X), ∑ z ∈ zBox X M,
            if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤
          (boxK X : ℝ) / (M : ℝ) + 1 := by
        intro b _
        set S : Finset ℕ := (Finset.Icc 1 (boxK X)).filter (fun k : ℕ => ∃ z ∈ zBox X M, w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt))
        have hle_card : (∑ k ∈ Finset.Icc 1 (boxK X), ∑ z ∈ zBox X M,
            if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤ (S.card : ℝ) := by
          dsimp only [S]; rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hex : ∃ z ∈ zBox X M, w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt)
          · rw [ite_eq_left hex, Nat.cast_one]
            rcases hex with ⟨z0, hz0, heq⟩
            rw [Finset.sum_eq_single z0]
            · rw [ite_eq_left heq]
            · intro z _ hne; exact ite_eq_right fun h => hne (mul_left_cancel₀ hw_ne (h.trans heq.symm))
            · intro hnot; exact absurd hz0 hnot
          · rw [ite_eq_right hex, Nat.cast_zero]
            exact le_of_eq (Finset.sum_eq_zero fun z hz => ite_eq_right fun h => hex ⟨z, hz, h⟩)
        -- Elements of S are spaced by ≥ w.norm.natAbs ≥ M (since w*(z₁-z₂) = 2*(k₁-k₂) => N_w | k₁ - k₂)
        have hScard : S.card ≤ boxK X / M + 1 := by
          by_cases hne : S.Nonempty
          · set k0 := S.min' hne
            rcases (Finset.mem_filter.mp (Finset.min'_mem S hne)).2 with ⟨z0, _, hz0⟩
            have hstep : ∀ k ∈ S, w.norm.natAbs ∣ (k - k0) := by
              intro k hk
              have hk0 : k0 ≤ k := Finset.min'_le S k hk
              rcases (Finset.mem_filter.mp hk).2 with ⟨zk, _, hzk⟩
              have hdiff : w * (zk - z0) = (⟨(2 * (k - k0 : ℕ) : ℤ), 0⟩ : GaussianInt) := by
                rw [mul_sub, hzk, hz0]; ext <;> simp [Nat.cast_sub hk0]; ring
              have h2d : w.norm.natAbs ∣ 2 * (k - k0) := by
                have h1 := congrArg (fun u => (star w * u).re) hdiff
                have h2 : star w * (w * (zk - z0)) = (w.norm : GaussianInt) * (zk - z0) := by
                  rw [← mul_assoc, mul_comm (star w) w, mul_star_eq_norm]
                rw [h2] at h1
                have h3 : ((w.norm : GaussianInt) * (zk - z0)).re = w.norm * (zk - z0).re := by simp
                have h4 : (star w * (⟨(2 * (k - k0 : ℕ) : ℤ), 0⟩ : GaussianInt)).re = w.re * (2 * ((k - k0 : ℕ) : ℤ)) := by simp
                rw [h3, h4] at h1
                have hcop_re : Nat.Coprime w.re.natAbs w.norm.natAbs := by
                  have hcop_ri := hpp.2.2.2
                  rw [Nat.coprime_iff_gcd_eq_one]
                  by_contra hne1
                  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
                  have hpr : p ∣ w.re.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
                  have hpn : p ∣ w.norm.natAbs := dvd_trans hpg (Nat.gcd_dvd_right _ _)
                  have hpi : p ∣ w.im.natAbs := by
                    have h1' : (p : ℤ) ∣ w.re ^ 2 + w.im ^ 2 := by rw [← gnorm_eq]; exact Int.natCast_dvd.mpr hpn
                    have h2' : (p : ℤ) ∣ w.re ^ 2 := dvd_pow (Int.natCast_dvd.mpr hpr) (by norm_num)
                    have h3' : (p : ℤ) ∣ w.im ^ 2 := by
                      have : w.im ^ 2 = (w.re ^ 2 + w.im ^ 2) - w.re ^ 2 := by ring
                      rw [this]; exact dvd_sub h1' h2'
                    exact hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h3')
                  have hd : p ∣ Int.gcd w.re w.im := Nat.dvd_gcd hpr hpi
                  rw [hcop_ri] at hd; exact hp.not_dvd_one hd
                have hd1 : w.norm.natAbs ∣ w.re.natAbs * (2 * (k - k0)) := by
                  have : (w.norm : ℤ) ∣ w.re * (2 * ((k - k0 : ℕ) : ℤ)) := ⟨(zk - z0).re, by linarith⟩
                  have hnat_d := Int.natCast_dvd.mp (by rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ w.norm)] :
                    (w.norm.natAbs : ℤ) ∣ w.re * (2 * ((k - k0 : ℕ) : ℤ)))
                  simpa [Int.natAbs_mul] using hnat_d
                exact hcop_re.symm.dvd_of_dvd_mul_left hd1
              have hwn_odd : Odd w.norm.natAbs := by
                have h1 : (w.norm.natAbs : ℤ) = w.re ^ 2 + w.im ^ 2 := by
                  rw [← gnorm_eq, Int.natAbs_of_nonneg (by omega : 0 ≤ w.norm)]
                rcases hpp.2.2.1 with ⟨hr, hi, _⟩
                rcases Int.odd_iff.mpr hr with ⟨a, ha⟩; rcases Int.even_iff.mpr hi with ⟨c, hc⟩
                have : (w.norm.natAbs : ℤ) = 2 * (2 * a ^ 2 + 2 * a + 2 * c ^ 2) + 1 := by rw [h1, ha, hc]; ring
                rw [Nat.odd_iff]; omega
              exact (Nat.coprime_two_right.mpr hwn_odd).dvd_of_dvd_mul_left h2d
            have hinj : Set.InjOn (fun k => (k - k0) / w.norm.natAbs) (S : Set ℕ) := by
              intro k₁ hk₁ k₂ hk₂ heq
              have h1 := Nat.mul_div_cancel' (hstep k₁ hk₁); have h2 := Nat.mul_div_cancel' (hstep k₂ hk₂)
              have hk1 := Finset.min'_le S k₁ hk₁; have hk2 := Finset.min'_le S k₂ hk₂
              dsimp only at heq; rw [heq] at h1; omega
            have himg : ∀ k ∈ S, (k - k0) / w.norm.natAbs ∈ Finset.Icc 0 (boxK X / M) := by
              intro k hk
              have hk_le : k ≤ boxK X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
              exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,
                (Nat.div_le_div_right (Nat.sub_le k k0)).trans
                  ((Nat.div_le_div_right hk_le).trans (Nat.div_le_div_left hwn_ge (by omega)))⟩
            calc S.card ≤ (Finset.Icc 0 (boxK X / M)).card := Finset.card_le_card_of_injOn _ himg hinj
              _ = boxK X / M + 1 := by simp [Nat.card_Icc]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        calc _ ≤ (S.card : ℝ) := hle_card
          _ ≤ ((boxK X / M : ℕ) : ℝ) + 1 := by exact_mod_cast hScard
          _ ≤ (boxK X : ℝ) / (M : ℝ) + 1 := by linarith [Nat.cast_div_le (m := boxK X) (n := M) (α := ℝ)]
      calc _ ≤ ∑ _b ∈ boxRoughs X z₀, ((boxK X : ℝ) / (M : ℝ) + 1) := Finset.sum_le_sum hper_b
        _ = ((boxRoughs X z₀).card : ℝ) * ((boxK X : ℝ) / (M : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have htw_bd : ∀ w z, |termW w z| ≤ 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := by
      intro w z; dsimp only [termW]; split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
          abs_of_nonneg (boxDensityF_nonneg X z₀ H w ((z.re : ℝ), (z.im : ℝ)))]
        have hpsi : |∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ≤ (G₀ : ℝ) := by
          calc _ ≤ ∑ g ∈ Gset, |psiMod g w z / (Nat.totient g : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _g ∈ Gset, (1 : ℝ) := Finset.sum_le_sum fun g hg =>
                abs_psiMod_div_totient_le_one (mem_oddSqfUpTo_iff.mp hg).1 (mem_oddSqfUpTo_iff.mp hg).2.2.2 w z
            _ = (Gset.card : ℝ) := by simp
            _ ≤ (G₀ : ℝ) := hGset_card
        calc _ ≤ 8 * (1 / (boxP1 X : ℝ)) * (G₀ : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (boxDensityF_le hX w _) (by norm_num)) hpsi (abs_nonneg _) (by positivity)
          _ = 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := by ring
      · rw [abs_zero]; positivity
    calc _ ≤ ∑ w ∈ Pset, ∑ z ∈ zBox X M, |termW w z * gaussPosWeight X z₀ w z| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ w ∈ Pset, (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) * ∑ z ∈ zBox X M, gaussPosWeight X z₀ w z :=
          Finset.sum_le_sum fun w _ => by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg (gaussPosWeight_nonneg X z₀ w z)]
            exact mul_le_mul_of_nonneg_right (htw_bd w z) (gaussPosWeight_nonneg X z₀ w z)
      _ ≤ ∑ _w ∈ Pset, (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) * ((3 * (boxP1 X : ℝ)) * ((boxK X : ℝ) / (M : ℝ) + 1)) :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
            ((hper_w w hw).trans (mul_le_mul_of_nonneg_right hR_le_3P1 (by positivity))) (by positivity)
      _ = (Pset.card : ℝ) * (24 * (G₀ : ℝ) * ((boxK X : ℝ) / (M : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1; field_simp [hP1_pos.ne']; ring
      _ ≤ (18 * (M : ℝ)) * (24 * (G₀ : ℝ) * ((boxK X : ℝ) / (M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_primaryPrimitiveSet_le hM) (by positivity)
      _ = 432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) := by
          have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          field_simp [hM_ne]; ring
  -- Off-diagonal bound per pair (w₁, w₂)
  have hoff_pair : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      let q := (detIm w₁ w₂).natAbs
      let q_odd := q / 2 ^ (q.factorization 2)
      |(∑ z ∈ zBox X M, termW w₁ z * gaussPosWeight X z₀ w₂ z) -
        dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
          (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))| ≤
      128 * (H : ℝ) * (W : ℝ) ^ 2 *
        ((∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) / (q : ℝ)) +
      72 * (H : ℝ) * (G₀ : ℝ) ^ 2 := by
    intro w₁ hw₁ w₂ hw₂; dsimp only
    set q := (detIm w₁ w₂).natAbs; set q_odd := q / 2 ^ (q.factorization 2)
    have hw₂P := (Finset.mem_filter.mp hw₂).1; have hdet := (Finset.mem_filter.mp hw₂).2
    have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁; have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂P
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
    have hc8_val : dispC8 w₁ w₂ = if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 then (4 : ℝ) else 0 :=
      c8_count_primary hpp1.2.2.1 hpp2.2.2.1
    -- Any z with gaussPosWeight X z₀ w₂ z ≠ 0 has 2 ∣ z.re, ¬ 2 ∣ z.im, and ((w₂*z).im : ZMod 8) = 1
    have hgw_mod8 : ∀ z, gaussPosWeight X z₀ w₂ z ≠ 0 →
        (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₂ * z).im : ZMod 8) = 1) := by
      intro z hne
      unfold gaussPosWeight at hne
      have hex : ∃ k ∈ Finset.Icc 1 (boxK X), ∃ b ∈ boxRoughs X z₀, w₂ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) := by
        by_contra hall; push Not at hall
        exact hne (Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun b hb => ite_eq_right (hall k hk b hb))
      rcases hex with ⟨k, _, b, hb, heq⟩
      have hre_ev : (2 : ℤ) ∣ (w₂ * z).re := ⟨(k : ℤ), by rw [heq]⟩
      have hodd_b : Odd b := odd_of_mem_boxRoughs hz₀ hb
      have hb2_mod8 : (((b : ℤ) ^ 2 : ℤ) : ZMod 8) = 1 := by
        rcases hodd_b with ⟨t, rfl⟩
        have hev : Even ((t : ℤ) * ((t : ℤ) + 1)) := by
          rcases Int.even_or_odd (t : ℤ) with ⟨u, hu⟩ | ⟨u, hu⟩
          · exact ⟨u * ((t : ℤ) + 1), by rw [hu]; ring⟩
          · exact ⟨(t : ℤ) * (u + 1), by rw [hu]; ring⟩
        have h8 : (8 : ℤ) ∣ (((2 * t + 1 : ℕ) : ℤ) ^ 2 - 1) := by
          rcases hev with ⟨s, hs⟩
          exact ⟨s, by push_cast; linear_combination 4 * hs⟩
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
        push_cast at h0; exact sub_eq_zero.mp (by push_cast; exact h0)
      have him1 : ((w₂ * z).im : ZMod 8) = 1 := by rw [heq]; exact hb2_mod8
      have hzre_ev : (2 : ℤ) ∣ z.re := by
        rcases hpp2.2.2.1 with ⟨hr, hi, _⟩; rw [gmul_re] at hre_ev
        rcases hre_ev with ⟨s, hs⟩; rcases Int.dvd_of_emod_eq_zero hi with ⟨c, hc⟩
        rcases Int.even_or_odd z.re with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact ⟨u, by linarith⟩
        · exfalso; rcases Int.odd_iff.mpr hr with ⟨v, hv⟩
          have hlin : (2 * v + 1) * (2 * u + 1) - (2 * c) * z.im = 2 * s := by rw [← hv, ← hu, ← hc]; exact hs
          have hlin2 : 2 * (2 * v * u + v + u - c * z.im - s) + 1 = 0 := by linarith
          omega
      have hzim_odd : ¬ (2 : ℤ) ∣ z.im := by
        intro ⟨u, hu⟩; rcases hpp2.2.2.1 with ⟨_, hi, _⟩
        have h1 : (2 : ℤ) ∣ (w₂ * z).im := by
          rw [gmul_im]; exact dvd_add (dvd_mul_of_dvd_right ⟨u, hu⟩ _) (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hi) _)
        rw [heq] at h1; dsimp only at h1
        rcases hodd_b with ⟨t, rfl⟩; rcases h1 with ⟨s, hs⟩
        have hsq : ((2 * t + 1 : ℕ) : ℤ) ^ 2 = 2 * (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ)) + 1 := by push_cast; ring
        omega
      exact ⟨hzre_ev, hzim_odd, him1⟩
    by_cases hc8 : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4
    · -- Case c8 = 4: Im(w₁*z) ≡ 1 (mod 8) holds automatically whenever gaussPosWeight w₂ z ≠ 0!
      rw [hc8_val, ite_eq_left hc8]
      have him1_auto : ∀ z, (2 : ℤ) ∣ z.re → ¬ (2 : ℤ) ∣ z.im → (((w₂ * z).im : ZMod 8) = 1) →
          (((w₁ * z).im : ZMod 8) = 1) := by
        intro z ⟨a, ha⟩ _ h2
        have hdiff : ((w₁ * z).im : ZMod 8) - ((w₂ * z).im : ZMod 8) = 0 := by
          rw [gmul_im, gmul_im]; push_cast
          have h1 : (w₁.re : ZMod 8) * (z.im : ZMod 8) - (w₂.re : ZMod 8) * (z.im : ZMod 8) = 0 := by rw [hc8.1, sub_self]
          have h8 : (8 : ℤ) ∣ ((w₁.im - w₂.im) * z.re) := by
            have h4 : (4 : ℤ) ∣ (w₁.im - w₂.im) := Int.dvd_of_emod_eq_zero (by omega)
            rcases h4 with ⟨t, ht⟩; exact ⟨t * a, by rw [ht, ha]; ring⟩
          have h2' : ((w₁.im : ZMod 8) - (w₂.im : ZMod 8)) * (z.re : ZMod 8) = 0 := by
            simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
          linear_combination h1 + h2'
        linear_combination hdiff + h2
      -- Rewrite cross sum as sum over g ∈ Gset, j₁, j₂ ∈ range H, b₂ ∈ subRoughs j₂, and t ∈ AP!
      have hLHS_eq : (∑ z ∈ zBox X M, termW w₁ z * gaussPosWeight X z₀ w₂ z) =
          ∑ g ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
            8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
              ∑ z ∈ zBox X M,
                if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
                   (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                   imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
                   (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
                  psiMod g w₁ z / (Nat.totient g : ℝ) else 0 := by
        have hstep1 : ∀ z ∈ zBox X M, termW w₁ z * gaussPosWeight X z₀ w₂ z =
            ∑ g ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
              8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
                (if (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
                    (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                    imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 ∧
                    (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) then
                  psiMod g w₁ z / (Nat.totient g : ℝ) else 0) := by
          intro z _
          by_cases hgw0 : gaussPosWeight X z₀ w₂ z = 0
          · rw [hgw0, mul_zero]; symm
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun j₂ hj₂ => Finset.sum_eq_zero fun b₂ hb₂ => ?_
            have hnot : ¬ (∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)) := by
              rintro ⟨k₂, hk₂, heq⟩
              have hb₂_box : b₂ ∈ boxRoughs X z₀ := by
                rw [← biUnion_subRoughs_eq hX hH]; exact Finset.mem_biUnion.mpr ⟨j₂, hj₂, hb₂⟩
              have hge1 : (1 : ℝ) ≤ gaussPosWeight X z₀ w₂ z := by
                unfold gaussPosWeight
                have h1 : (1 : ℝ) ≤ ∑ b ∈ boxRoughs X z₀,
                    if w₂ * z = (⟨(2 * k₂ : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
                  have := Finset.single_le_sum (f := fun b : ℕ => if w₂ * z = (⟨(2 * k₂ : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hb₂_box
                  rwa [ite_eq_left heq] at this
                exact h1.trans (Finset.single_le_sum (f := fun k : ℕ => ∑ b ∈ boxRoughs X z₀, if w₂ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hk₂)
              linarith
            rw [ite_eq_right (fun h => hnot h.2.2.2.2), mul_zero]
          · have hm8 := hgw_mod8 z hgw0
            have hm1 := him1_auto z hm8.1 hm8.2.1 hm8.2.2
            dsimp only [termW]; rw [ite_eq_left ⟨hm8.1, hm8.2.1, hm1⟩]
            have hgw_rew : gaussPosWeight X z₀ w₂ z =
                ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
                  if ∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
              unfold gaussPosWeight; rw [Finset.sum_comm, ← biUnion_subRoughs_eq hX hH, Finset.sum_biUnion (subRoughs_pairwiseDisjoint X z₀ H)]
              refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
              by_cases hex : ∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)
              · rw [ite_eq_left hex]; rcases hex with ⟨k₂, hk₂, heq⟩
                rw [Finset.sum_eq_single k₂]
                · exact ite_eq_left heq
                · intro k _ hne; refine ite_eq_right fun h => hne ?_
                  have := congrArg Zsqrtd.re (h.symm.trans heq); dsimp only at this; omega
                · intro hnot; exact absurd hk₂ hnot
              · rw [ite_eq_right hex]; exact Finset.sum_eq_zero fun k hk => ite_eq_right fun h => hex ⟨k, hk, h⟩
            rw [hgw_rew]; unfold boxDensityF
            by_cases hre : (2 : ℝ) ≤ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ)
            · rw [ite_eq_left hre]
              calc _ = (∑ g ∈ Gset, (psiMod g w₁ z / (Nat.totient g : ℝ))) *
                        (∑ j₁ ∈ Finset.range H,
                          if (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                             imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 then
                            8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) else 0) *
                        (∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
                          if ∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt) then (1 : ℝ) else 0) := by
                      have h8j : 8 * (∑ j₁ ∈ Finset.range H,
                          if (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                             imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 then
                            ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ else 0) =
                          ∑ j₁ ∈ Finset.range H,
                          if (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                             imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 then
                            8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) else 0 := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
                      rw [h8j]; ring
                _ = _ := by
                      rw [Finset.sum_mul, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun g _ => ?_
                      have hreord : (psiMod g w₁ z / (Nat.totient g : ℝ)) *
                          (∑ j₁ ∈ Finset.range H,
                            if (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                               imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 then
                              8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) else 0) *
                          (∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
                            if ∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt) then (1 : ℝ) else 0) =
                          (∑ j₁ ∈ Finset.range H,
                            if (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                               imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 then
                              8 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) else 0) *
                          ((psiMod g w₁ z / (Nat.totient g : ℝ)) *
                            ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
                              if ∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt) then (1 : ℝ) else 0) := by ring
                      rw [hreord, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun j₁ _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j₂ _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun b₂ _ => ?_
                      by_cases him : (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ∧
                          imProdR w₁ ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j₁ : ℝ) ^ 2 <;>
                      by_cases hk : ∃ k₂ ∈ Finset.Icc (1 : ℕ) (boxK X), w₂ * z = (⟨(2 * (k₂ : ℤ)), ((b₂ : ℤ) ^ 2)⟩ : GaussianInt)
                      · rw [ite_eq_left him, ite_eq_left hk, ite_eq_left ⟨hre.1, hre.2, him.1, him.2, hk⟩]; ring
                      · rw [ite_eq_left him, ite_eq_right hk, ite_eq_right (fun h => hk h.2.2.2.2)]; ring
                      · rw [ite_eq_right him, ite_eq_left hk, ite_eq_right (fun h => him ⟨h.2.2.1, h.2.2.2.1⟩)]; ring
                      · rw [ite_eq_right him, ite_eq_right hk, ite_eq_right (fun h => hk h.2.2.2.2)]; ring
            · rw [ite_eq_right hre]; simp only [mul_zero, zero_mul]; symm
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (fun h => hre ⟨h.1, h.2.1⟩), mul_zero]
        rw [Finset.sum_congr rfl hstep1]
        calc _ = ∑ g ∈ Gset, ∑ z ∈ zBox X M, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂, _ := Finset.sum_comm
          _ = ∑ g ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ z ∈ zBox X M, ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ g ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ z ∈ zBox X M, ∑ b₂ ∈ subRoughs X z₀ H j₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ g ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂, ∑ z ∈ zBox X M, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      -- Expand target RHS over g ∈ Gset, j₁, j₂ ∈ range H
      have hRHS_eq : 4 * (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
          (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) =
          ∑ g ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) *
            ((if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
              ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0) / (q : ℝ)) := by
        unfold pairInteriorSum; rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hiff := odd_dvd_qOdd_iff_dvd_detIm (w₁ := w₁) (w₂ := w₂) (mem_oddSqfUpTo_iff.mp hg).2.2.1
        dsimp only at hiff
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
        · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]; ring
        · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd]; ring
      rw [hLHS_eq, hRHS_eq]
      -- Sum hper_gj over g ∈ Gset, j₁, j₂ ∈ range H
      simp_rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ g ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              ((if isRectBoundary X H w₁ w₂ j₁ j₂ then
                (if (g : ℤ) ∣ detIm w₁ w₂ then 8 / (Nat.totient g : ℝ) else 0) * ((W : ℝ) ^ 2 / (q : ℝ)) else 0) +
               24 * (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) * (g : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ hj₁ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ hj₂ => dispCross_per_gj_bound hX hz₀ hH hH4 hM hG₀z₀ hw₁ hw₂P hdet hg hj₁ hj₂)))
        _ = (∑ g ∈ Gset, (if (g : ℤ) ∣ detIm w₁ w₂ then 8 / (Nat.totient g : ℝ) else 0) *
              (((Finset.range H ×ˢ Finset.range H).filter (fun jj => isRectBoundary X H w₁ w₂ jj.1 jj.2)).card : ℝ) *
              ((W : ℝ) ^ 2 / (q : ℝ))) +
            (24 * (∑ g ∈ Gset, (g : ℝ)) * (∑ j₁ ∈ Finset.range H, ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
              (∑ j₂ ∈ Finset.range H, ((subRoughs X z₀ H j₂).card : ℝ))) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun g _ => ?_
              rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
            · calc _ = ∑ g ∈ Gset, (24 * (g : ℝ)) *
                        (∑ j₁ ∈ Finset.range H, (((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
                          ∑ j₂ ∈ Finset.range H, ((subRoughs X z₀ H j₂).card : ℝ)) :=
                      Finset.sum_congr rfl fun g _ => by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
                        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ => by ring
                _ = _ := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ 128 * (H : ℝ) * (W : ℝ) ^ 2 * ((∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) / (q : ℝ)) +
            72 * (H : ℝ) * (G₀ : ℝ) ^ 2 := by
            refine add_le_add ?_ ?_
            · have hbd_card : (((Finset.range H ×ˢ Finset.range H).filter (fun jj => isRectBoundary X H w₁ w₂ jj.1 jj.2)).card : ℝ) ≤
                  16 * (H : ℝ) := by exact_mod_cast card_rectBoundary_le w₁ w₂ hX hH hH4
              calc _ ≤ ∑ g ∈ Gset, (if (g : ℤ) ∣ detIm w₁ w₂ then 8 / (Nat.totient g : ℝ) else 0) * (16 * (H : ℝ)) * ((W : ℝ) ^ 2 / (q : ℝ)) :=
                    Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hbd_card (by split_ifs <;> positivity)) (by positivity)
                _ = 128 * (H : ℝ) * (W : ℝ) ^ 2 * ((∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) / (q : ℝ)) := by
                    rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun g hg => ?_
                    have hiff := odd_dvd_qOdd_iff_dvd_detIm (w₁ := w₁) (w₂ := w₂) (mem_oddSqfUpTo_iff.mp hg).2.2.1
                    dsimp only at hiff
                    by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
                    · rw [ite_eq_left hd, ite_eq_left (hiff.mpr hd)]; ring
                    · rw [ite_eq_right hd, ite_eq_right (fun h => hd (hiff.mp h))]; ring
            · have hsum_c1 : (∑ j₁ ∈ Finset.range H, ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) ≤ (H : ℝ) / (boxP1 X : ℝ) := by
                calc _ ≤ ∑ _j₁ ∈ Finset.range H, (1 / (boxP1 X : ℝ)) :=
                      Finset.sum_le_sum fun j₁ _ => subCoeff_le_inv_boxP1 hX (by have := subLeft_lt_subRight_of_hH4 (j := j₁) hH hH4; omega)
                  _ = (H : ℝ) / (boxP1 X : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
              have hsum_R2 : (∑ j₂ ∈ Finset.range H, ((subRoughs X z₀ H j₂).card : ℝ)) ≤ 3 * (boxP1 X : ℝ) := by
                have h1 : (∑ j₂ ∈ Finset.range H, (subRoughs X z₀ H j₂).card) = (boxRoughs X z₀).card :=
                  sum_card_subRoughs_eq hX hH
                rw [← Nat.cast_sum, h1]; exact hR_le_3P1
              calc _ ≤ 24 * (G₀ : ℝ) ^ 2 * ((H : ℝ) / (boxP1 X : ℝ)) * (3 * (boxP1 X : ℝ)) :=
                    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsum_G (by norm_num)) hsum_c1
                      (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg _ _ _)) (by positivity))
                      hsum_R2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
                _ = 72 * (H : ℝ) * (G₀ : ℝ) ^ 2 := by field_simp [hP1_pos.ne']; ring
    · -- Case c8 = 0: BOTH sides are identically 0!
      rw [hc8_val, ite_eq_right hc8, zero_mul, zero_mul, sub_zero]
      have h0 : (∑ z ∈ zBox X M, termW w₁ z * gaussPosWeight X z₀ w₂ z) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hgw0 : gaussPosWeight X z₀ w₂ z = 0
        · rw [hgw0, mul_zero]
        · have hm8 := hgw_mod8 z hgw0
          have hnot1 : ¬ (((w₁ * z).im : ZMod 8) = 1) := by
            intro h1
            set z₈ : ZMod 8 × ZMod 8 := ((z.re : ZMod 8), (z.im : ZMod 8))
            have hz8_mem : z₈ ∈ z8EvenOdd := by
              unfold z8EvenOdd; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · rcases hm8.1 with ⟨a, ha⟩
                have : (z₈.1.val : ℤ) = z.re % 8 := by
                  have hnn := Int.emod_nonneg z.re (by norm_num : (8 : ℤ) ≠ 0)
                  have hlt := Int.emod_lt_of_pos z.re (by norm_num : (0 : ℤ) < 8)
                  have h1' : (z.re : ZMod 8) = ((z.re % 8).toNat : ZMod 8) := by
                    calc (z.re : ZMod 8) = ((z.re % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod z.re 8).symm
                      _ = (((z.re % 8).toNat : ℤ) : ZMod 8) := by rw [Int.toNat_of_nonneg hnn]
                      _ = ((z.re % 8).toNat : ZMod 8) := Int.cast_natCast _
                  dsimp only [z₈]; rw [h1', ZMod.val_natCast_of_lt (by omega), Int.toNat_of_nonneg hnn]
                omega
              · have hodd_im : z.im % 2 = 1 := (Int.emod_two_eq_zero_or_one z.im).resolve_left fun h0 => hm8.2.1 (Int.dvd_of_emod_eq_zero h0)
                have : (z₈.2.val : ℤ) = z.im % 8 := by
                  have hnn := Int.emod_nonneg z.im (by norm_num : (8 : ℤ) ≠ 0)
                  have hlt := Int.emod_lt_of_pos z.im (by norm_num : (0 : ℤ) < 8)
                  have h1' : (z.im : ZMod 8) = ((z.im % 8).toNat : ZMod 8) := by
                    calc (z.im : ZMod 8) = ((z.im % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod z.im 8).symm
                      _ = (((z.im % 8).toNat : ℤ) : ZMod 8) := by rw [Int.toNat_of_nonneg hnn]
                      _ = ((z.im % 8).toNat : ZMod 8) := Int.cast_natCast _
                  dsimp only [z₈]; rw [h1', ZMod.val_natCast_of_lt (by omega), Int.toNat_of_nonneg hnn]
                omega
            have hp1 : imMod8Pred w₁ z₈ := by unfold imMod8Pred; rw [gmul_im] at h1; push_cast at h1; dsimp [z₈]; linear_combination h1
            have hp2 : imMod8Pred w₂ z₈ := by unfold imMod8Pred; have := hm8.2.2; rw [gmul_im] at this; push_cast at this; dsimp [z₈]; linear_combination this
            have hge1 : (1 : ℝ) ≤ dispC8 w₁ w₂ := by
              unfold dispC8
              have := Finset.single_le_sum (f := fun z => (if imMod8Pred w₁ z then (1 : ℝ) else 0) * (if imMod8Pred w₂ z then (1 : ℝ) else 0))
                (fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) hz8_mem
              rwa [ite_eq_left hp1, ite_eq_left hp2, mul_one] at this
            rw [hc8_val, ite_eq_right hc8] at hge1; linarith
          dsimp only [termW]; rw [ite_eq_right (fun h => hnot1 h.2.2), zero_mul]
      rw [h0, abs_zero]
      have h1 : 0 ≤ 128 * (H : ℝ) * (W : ℝ) ^ 2 * ((∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) / (q : ℝ)) :=
        mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
      linarith [show 0 ≤ 72 * (H : ℝ) * (G₀ : ℝ) ^ 2 by positivity]
  -- Combine diagonal + summed off-diagonal
  rw [hsplit]
  set S_diag := ∑ w ∈ Pset, ∑ z ∈ zBox X M, termW w z * gaussPosWeight X z₀ w z
  set S_off := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), ∑ z ∈ zBox X M, termW w₁ z * gaussPosWeight X z₀ w₂ z
  have hoff_sum : |S_off - dispMainTerm X z₀ H M G₀| ≤
      23040 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) +
      23328 * (M : ℝ) ^ 2 * (H : ℝ) * (G₀ : ℝ) ^ 2 := by
    dsimp only [S_off]; unfold dispMainTerm; dsimp only [Pset, Gset]; simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              (128 * (H : ℝ) * (W : ℝ) ^ 2 *
                ((∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                  (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ)) +
               72 * (H : ℝ) * (G₀ : ℝ) ^ 2) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ hw₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ hw₂ => hoff_pair w₁ hw₁ w₂ hw₂))
      _ = (128 * (H : ℝ) * (W : ℝ) ^ 2) * ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) +
            ∑ w₁ ∈ Pset, ∑ _w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), 72 * (H : ℝ) * (G₀ : ℝ) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (128 * (H : ℝ) * (W : ℝ) ^ 2) * (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1)) +
            (18 * (M : ℝ)) ^ 2 * (72 * (H : ℝ) * (G₀ : ℝ) ^ 2) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (sum_inv_detIm_div_totient_le hM hG₀) (by positivity)) ?_
            calc _ ≤ ∑ _w₁ ∈ Pset, ∑ _w₂ ∈ Pset, 72 * (H : ℝ) * (G₀ : ℝ) ^ 2 :=
                  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
              _ = (Pset.card : ℝ) ^ 2 * (72 * (H : ℝ) * (G₀ : ℝ) ^ 2) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_primaryPrimitiveSet_le hM) 2) (by positivity)
      _ = _ := by ring
  have hid : S_diag + S_off - dispMainTerm X z₀ H M G₀ = S_diag + (S_off - dispMainTerm X z₀ H M G₀) := by ring
  rw [hid]; linarith [abs_add_le S_diag (S_off - dispMainTerm X z₀ H M G₀)]

end DispCross

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
