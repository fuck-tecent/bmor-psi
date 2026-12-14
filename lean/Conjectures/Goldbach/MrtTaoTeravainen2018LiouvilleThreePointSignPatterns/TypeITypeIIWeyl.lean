import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIWeylAux

/-!
# Quadratic Weyl Major-Arc Theorem and Bohr-Localized Weyl Bounds

Combines 2-step Weyl differencing with Dirichlet approximation to prove the log-free
quadratic Weyl major-arc theorem on intervals and its Fourier-L1 / Bohr-localized
extensions along arithmetic progressions in ZMod P.
-/

namespace MrtTt2018

open Finset

noncomputable section

private lemma weyl_div_sq_sum_le_inv {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    {a : ℤ} {θ : ℝ} (happrox : |(q : ℝ) * θ - (a : ℝ)| ≤ 1 / (4 * (M : ℝ)))
    (hu : 0 < |(q : ℝ) * θ - (a : ℝ)|) :
    ∑ h ∈ (Icc 1 M).filter (fun h => q ∣ h), weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 ≤
      (3 / 2 : ℝ) * (M : ℝ) / |(q : ℝ) * θ - (a : ℝ)| := by
  set u : ℝ := |(q : ℝ) * θ - (a : ℝ)|
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbij : ∑ h ∈ (Icc 1 M).filter (fun h => q ∣ h), weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 =
      ∑ k ∈ Icc 1 (M / q), weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2 := by
    refine Finset.sum_nbij (fun h => h / q)
      (fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hI, hd⟩
        have hpos : 1 ≤ h / q := by
          obtain ⟨c, rfl⟩ := hd; rw [Nat.mul_div_cancel_left c (by omega)]
          exact Nat.pos_of_ne_zero fun h0 => by have := (mem_Icc.mp hI).1; subst h0; omega
        exact mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (mem_Icc.mp hI).2⟩)
      (fun h₁ hh₁ h₂ hh₂ hEq => by
        dsimp only at hEq
        rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hh₁).2,
          ← Nat.div_mul_cancel (Finset.mem_filter.mp hh₂).2, hEq])
      (fun k hk => by
        have hkI := mem_Icc.mp hk
        have hkq : k * q ≤ M := (Nat.mul_le_mul_right q hkI.2).trans (Nat.div_mul_le_self M q)
        exact ⟨k * q, Finset.mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hkq⟩, dvd_mul_left q k⟩,
          Nat.mul_div_cancel k (by omega)⟩)
      (fun h hh => by rw [Nat.div_mul_cancel (Finset.mem_filter.mp hh).2])
  rw [hbij]
  have htd_k : ∀ k ∈ Icc 1 (M / q), torusDist (θ * ((k * q : ℕ) : ℝ)) = (k : ℝ) * u := by
    intro k hk
    have hkq : (k : ℝ) * (q : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right q (mem_Icc.mp hk).2).trans (Nat.div_mul_le_self M q)
    have hku_le : (k : ℝ) * u ≤ 1 / 4 := by
      have h1 : (q : ℝ) * ((k : ℝ) * u) = ((k : ℝ) * (q : ℝ)) * u := by ring
      have h2 : ((k : ℝ) * (q : ℝ)) * u ≤ (M : ℝ) * (1 / (4 * (M : ℝ))) :=
        mul_le_mul hkq happrox hu.le hMR.le
      have h3 : (M : ℝ) * (1 / (4 * (M : ℝ))) = 1 / 4 := by field_simp [hMR.ne']
      have h4 : (k : ℝ) * u ≤ (q : ℝ) * ((k : ℝ) * u) := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hu.le]
      linarith
    have heq : θ * ((k * q : ℕ) : ℝ) = (k : ℝ) * ((q : ℝ) * θ - (a : ℝ)) + ((k * a : ℤ) : ℝ) := by
      push_cast; ring
    rw [heq, torusDist_add_int]
    rcases le_or_gt 0 ((q : ℝ) * θ - (a : ℝ)) with hnn | hneg
    · have hu_eq : u = (q : ℝ) * θ - (a : ℝ) := abs_of_nonneg hnn
      rw [← hu_eq]; exact torusDist_of_nonneg_of_le_half (by positivity) (by linarith)
    · have hu_eq : u = -((q : ℝ) * θ - (a : ℝ)) := abs_of_neg hneg
      rw [← torusDist_neg,
        show -((k : ℝ) * ((q : ℝ) * θ - (a : ℝ))) = (k : ℝ) * u by rw [hu_eq]; ring]
      exact torusDist_of_nonneg_of_le_half (by positivity) (by linarith)
  have hterm_inv : ∀ k ∈ Icc 1 (M / q),
      weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2 ≤
        1 / (4 * u ^ 2) * (1 / ((k : ℝ) ^ 2)) := by
    intro k hk
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hk).1
    have htd := htd_k k hk
    have hwb := weylLinearBound_le_inv (M := (M : ℝ)) (by rw [htd]; positivity)
    rw [htd] at hwb
    calc weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2
        ≤ (1 / (2 * ((k : ℝ) * u))) ^ 2 :=
          pow_le_pow_left₀ (weylLinearBound_nonneg hMR.le _) hwb 2
      _ = 1 / (4 * u ^ 2) * (1 / ((k : ℝ) ^ 2)) := by ring
  set K : ℕ := ⌊1 / (2 * (M : ℝ) * u)⌋₊
  by_cases hK : K = 0
  · have h2Mu : 1 < 2 * (M : ℝ) * u := by
      by_contra hle; push Not at hle
      have h1 : (1 : ℝ) ≤ 1 / (2 * (M : ℝ) * u) := (one_le_div (by positivity)).mpr hle
      have hlt := Nat.lt_floor_add_one (1 / (2 * (M : ℝ) * u))
      rw [show ⌊1 / (2 * (M : ℝ) * u)⌋₊ = 0 from hK, Nat.cast_zero, zero_add] at hlt
      linarith
    calc ∑ k ∈ Icc 1 (M / q), weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2
        ≤ ∑ k ∈ Icc 1 (M / q), 1 / (4 * u ^ 2) * (1 / ((k : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm_inv
      _ = 1 / (4 * u ^ 2) * ∑ k ∈ Icc 1 (M / q), 1 / ((k : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ 1 / (4 * u ^ 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two _) (by positivity)
      _ = 1 / (2 * u ^ 2) := by ring
      _ ≤ (3 / 2 : ℝ) * (M : ℝ) / u := by
          rw [div_le_div_iff₀ (by positivity) hu]; nlinarith
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    have hK_le : (K : ℝ) ≤ 1 / (2 * (M : ℝ) * u) := Nat.floor_le (by positivity)
    have hK_gt : 1 / (4 * (M : ℝ) * u) ≤ (K : ℝ) := by
      have hlt : 1 / (2 * (M : ℝ) * u) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hhalf : 1 / (4 * (M : ℝ) * u) = (1 / 2) * (1 / (2 * (M : ℝ) * u)) := by ring
      linarith
    have hsplit : ∑ k ∈ Icc 1 (M / q), weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2 =
        (∑ k ∈ (Icc 1 (M / q)).filter (· ≤ K), weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2) +
        (∑ k ∈ (Icc 1 (M / q)).filter (fun k => ¬ k ≤ K),
          weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpart1 : ∑ k ∈ (Icc 1 (M / q)).filter (· ≤ K),
        weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2 ≤ (M : ℝ) / (2 * u) := by
      have hcard : ((Icc 1 (M / q)).filter (· ≤ K)).card ≤ K :=
        (Finset.card_le_card fun k hk =>
          mem_Icc.mpr ⟨(mem_Icc.mp (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩).trans_eq
          (by simp)
      calc _ ≤ ∑ _k ∈ (Icc 1 (M / q)).filter (· ≤ K), (M : ℝ) ^ 2 :=
            Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (weylLinearBound_nonneg hMR.le _)
              (weylLinearBound_le_self _ _) 2
        _ ≤ (K : ℝ) * (M : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
        _ ≤ (1 / (2 * (M : ℝ) * u)) * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
        _ = (M : ℝ) / (2 * u) := by field_simp [hMR.ne', hu.ne']
    have hpart2 : ∑ k ∈ (Icc 1 (M / q)).filter (fun k => ¬ k ≤ K),
        weylLinearBound (M : ℝ) (θ * ((k * q : ℕ) : ℝ)) ^ 2 ≤ (M : ℝ) / u := by
      have hsub : (Icc 1 (M / q)).filter (fun k => ¬ k ≤ K) ⊆ Icc (K + 1) (M / q) := by
        intro k hk; rcases Finset.mem_filter.mp hk with ⟨hI, hgt⟩
        exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp hI).2⟩
      calc _ ≤ ∑ k ∈ (Icc 1 (M / q)).filter (fun k => ¬ k ≤ K),
              1 / (4 * u ^ 2) * (1 / ((k : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun k hk => hterm_inv k (Finset.mem_filter.mp hk).1
        _ ≤ ∑ k ∈ Icc (K + 1) (M / q), 1 / (4 * u ^ 2) * (1 / ((k : ℝ) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 / (4 * u ^ 2) * ∑ k ∈ Icc (K + 1) (M / q), 1 / ((k : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ 1 / (4 * u ^ 2) * (1 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K hK1 (M / q)) (by positivity)
        _ ≤ 1 / (4 * u ^ 2) * (4 * (M : ℝ) * u) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / (4 * (M : ℝ) * u)) hK_gt
            rwa [one_div_one_div] at this
        _ = (M : ℝ) / u := by field_simp [hu.ne']
    rw [hsplit]
    have hsum : (M : ℝ) / (2 * u) + (M : ℝ) / u = (3 / 2 : ℝ) * (M : ℝ) / u := by ring
    linarith

/-- Log-free quadratic Weyl major-arc theorem on `[1, M]`:
if `|∑_{m=1}^M e(α m² + β m)| ≥ δ M`, then `∃ 1 ≤ q ≤ 1280 δ⁻⁴` with
`‖q α‖_{ℝ/ℤ} ≤ 1280 / (δ⁴ M²)`. -/
theorem quad_phase_major_arc {M : ℕ} (hM : 1 ≤ M) {α β δ : ℝ} (hδ : 0 < δ)
    (hsum : δ * (M : ℝ) ≤ ‖∑ m ∈ Icc 1 M, eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 / δ ^ 4 ∧
      torusDist ((q : ℝ) * α) ≤ 1280 / (δ ^ 4 * (M : ℝ) ^ 2) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htriv : ‖∑ m ∈ Icc 1 M, eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))‖ ≤ (M : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [norm_eR])
  have hδ1 : δ ≤ 1 := by nlinarith
  by_cases hMsmall : (M : ℝ) ≤ 1280 / δ ^ 4
  · obtain ⟨q, a, hq1, hqM, _, happrox⟩ := dirichlet_approx α hM
    refine ⟨q, hq1, (by exact_mod_cast hqM : (q : ℝ) ≤ (M : ℝ)).trans hMsmall, ?_⟩
    have htd : torusDist ((q : ℝ) * α) ≤ 1 / (M : ℝ) :=
      (torusDist_le_abs_sub_int _ a).trans happrox
    have h1 : 1 / (M : ℝ) = (M : ℝ) / (M : ℝ) ^ 2 := by field_simp [hMR.ne']
    have h2 : (M : ℝ) / (M : ℝ) ^ 2 ≤ (1280 / δ ^ 4) / (M : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hMsmall (sq_nonneg _)
    rw [show (1280 / δ ^ 4) / (M : ℝ) ^ 2 = 1280 / (δ ^ 4 * (M : ℝ) ^ 2) by ring] at h2
    exact htd.trans (h1 ▸ h2)
  · push Not at hMsmall
    have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ 4
    have hδ4M : 1280 < δ ^ 4 * (M : ℝ) := by linarith [(div_lt_iff₀ hδ4_pos).mp hMsmall]
    have hδ2M : 2 < δ ^ 2 * (M : ℝ) := by
      have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
      have hδ42 : δ ^ 4 ≤ δ ^ 2 := by
        calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
          _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hδ2_le (sq_nonneg δ)
          _ = δ ^ 2 := mul_one _
      nlinarith
    have hweyl := weyl_diff_quad_Icc M α β
    have hsq : δ ^ 2 * (M : ℝ) ^ 2 ≤
        (M : ℝ) + 2 * ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) := by
      have h1 : (δ * (M : ℝ)) ^ 2 ≤ ‖∑ m ∈ Icc 1 M, eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
      linarith [show (δ * (M : ℝ)) ^ 2 = δ ^ 2 * (M : ℝ) ^ 2 by ring]
    have hlin : (δ ^ 2 / 4) * (M : ℝ) ^ 2 ≤
        ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) := by nlinarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 M) (fun _ => (1 : ℝ))
      (fun h => weylLinearBound (M : ℝ) (2 * α * (h : ℝ)))
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hcs
    have hL2 : (δ ^ 4 / 16) * (M : ℝ) ^ 3 ≤
        ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) ^ 2 := by
      have hsq2 : ((δ ^ 2 / 4) * (M : ℝ) ^ 2) ^ 2 ≤
          (∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      have hcomb : (δ ^ 4 / 16) * (M : ℝ) ^ 4 ≤
          (M : ℝ) * ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) ^ 2 := by
        linarith [show ((δ ^ 2 / 4) * (M : ℝ) ^ 2) ^ 2 = (δ ^ 4 / 16) * (M : ℝ) ^ 4 by ring]
      nlinarith [show (M : ℝ) ^ 4 = (M : ℝ) * (M : ℝ) ^ 3 by ring]
    set θ : ℝ := 2 * α
    obtain ⟨q, a, hq1, hq4M, hcop, happrox⟩ := dirichlet_approx θ (Q := 4 * M) (by omega)
    have happrox' : |(q : ℝ) * θ - (a : ℝ)| ≤ 1 / (4 * (M : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using happrox
    have hsplit : ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 =
        (∑ h ∈ (Icc 1 M).filter (fun h => q ∣ h), weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2) +
        (∑ h ∈ (Icc 1 M).filter (fun h => ¬ q ∣ h), weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hndiv : ∑ h ∈ (Icc 1 M).filter (fun h => ¬ q ∣ h),
        weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 ≤ 40 * (M : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le hq1 with rfl | hq2
      · have hemp : (Icc 1 M).filter (fun h => ¬ 1 ∣ h) = ∅ := by ext; simp
        rw [hemp, Finset.sum_empty]; positivity
      · exact weyl_ndiv_sq_sum_le hq2 hq4M hcop happrox'
    have hdiv_lb : (δ ^ 4 / 32) * (M : ℝ) ^ 3 ≤
        ∑ h ∈ (Icc 1 M).filter (fun h => q ∣ h), weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 := by
      have h40 : 40 * (M : ℝ) ^ 2 ≤ (δ ^ 4 / 32) * (M : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (M : ℝ)]
      linarith
    have hdiv_card : ((Icc 1 M).filter (fun h => q ∣ h)).card ≤ M / q := by
      have hcard_eq : ((Icc 1 M).filter (fun h => q ∣ h)).card = (Icc 1 (M / q)).card :=
        Finset.card_bij (fun h _ => h / q)
          (fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hI, hd⟩
            obtain ⟨c, rfl⟩ := hd
            rw [Nat.mul_div_cancel_left c (by omega)]
            exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by have := (mem_Icc.mp hI).1; subst h0; omega,
              Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact (mem_Icc.mp hI).2)⟩)
          (fun h₁ hh₁ h₂ hh₂ hEq => by
            rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hh₁).2,
              ← Nat.div_mul_cancel (Finset.mem_filter.mp hh₂).2, hEq])
          (fun k hk => by
            have hkI := mem_Icc.mp hk
            have hkq : k * q ≤ M := (Nat.mul_le_mul_right q hkI.2).trans (Nat.div_mul_le_self M q)
            exact ⟨k * q, Finset.mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hkq⟩, dvd_mul_left q k⟩,
              Nat.mul_div_cancel k (by omega)⟩)
      rw [hcard_eq]; simp
    have hdiv_ub1 : ∑ h ∈ (Icc 1 M).filter (fun h => q ∣ h),
        weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 ≤ (M : ℝ) ^ 3 / (q : ℝ) := by
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      calc _ ≤ ∑ _h ∈ (Icc 1 M).filter (fun h => q ∣ h), (M : ℝ) ^ 2 :=
            Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (weylLinearBound_nonneg hMR.le _)
              (weylLinearBound_le_self _ _) 2
        _ = (((Icc 1 M).filter (fun h => q ∣ h)).card : ℝ) * (M : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((M / q : ℕ) : ℝ) * (M : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_card) (sq_nonneg _)
        _ ≤ ((M : ℝ) / (q : ℝ)) * (M : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              ((le_div_iff₀ hqR).mpr (by exact_mod_cast Nat.div_mul_le_self M q)) (sq_nonneg _)
        _ = (M : ℝ) ^ 3 / (q : ℝ) := by ring
    have hq_ub : (q : ℝ) ≤ 32 / δ ^ 4 := by
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have h1 : (δ ^ 4 / 32) * (M : ℝ) ^ 3 * (q : ℝ) ≤ (M : ℝ) ^ 3 := by
        have := (le_div_iff₀ hqR).mp (hdiv_lb.trans hdiv_ub1); linarith
      have hM3 : (0 : ℝ) < (M : ℝ) ^ 3 := pow_pos hMR 3
      have h2 : (δ ^ 4 / 32) * (q : ℝ) ≤ 1 := by nlinarith
      rw [le_div_iff₀ hδ4_pos]; linarith
    have hu_ub : |(q : ℝ) * θ - (a : ℝ)| ≤ 48 / (δ ^ 4 * (M : ℝ) ^ 2) := by
      by_cases hu0 : |(q : ℝ) * θ - (a : ℝ)| = 0
      · rw [hu0]; positivity
      · have hu_pos : 0 < |(q : ℝ) * θ - (a : ℝ)| :=
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm hu0)
        have hdiv_ub2 := weyl_div_sq_sum_le_inv hM hq1 happrox' hu_pos
        have h1 : (δ ^ 4 / 32) * (M : ℝ) ^ 3 * |(q : ℝ) * θ - (a : ℝ)| ≤ (3 / 2 : ℝ) * (M : ℝ) :=
          (le_div_iff₀ hu_pos).mp (hdiv_lb.trans hdiv_ub2)
        have h2 : (δ ^ 4 * (M : ℝ) ^ 2) * |(q : ℝ) * θ - (a : ℝ)| ≤ 48 := by
          nlinarith [show (M : ℝ) ^ 3 = (M : ℝ) * (M : ℝ) ^ 2 by ring]
        rw [le_div_iff₀ (by positivity)]; linarith
    refine ⟨2 * q, by omega, ?_, ?_⟩
    · have h2q : ((2 * q : ℕ) : ℝ) ≤ 64 / δ ^ 4 := by
        push_cast; linarith [show 2 * (32 / δ ^ 4) = 64 / δ ^ 4 by ring]
      exact h2q.trans (div_le_div_of_nonneg_right (by norm_num) hδ4_pos.le)
    · have hEq : ((2 * q : ℕ) : ℝ) * α = (q : ℝ) * θ := by dsimp [θ]; push_cast; ring
      rw [hEq]
      exact (torusDist_le_abs_sub_int _ a).trans (hu_ub.trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

/-- Quadratic Weyl major-arc theorem on any nonempty interval `[a, b]`. -/
theorem quad_phase_major_arc_Icc {a b : ℕ} (hab : a ≤ b) {α β δ : ℝ} (hδ : 0 < δ)
    (hsum : δ * ((Icc a b).card : ℝ) ≤ ‖∑ m ∈ Icc a b, eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 / δ ^ 4 ∧
      torusDist ((q : ℝ) * α) ≤ 1280 / (δ ^ 4 * ((Icc a b).card : ℝ) ^ 2) := by
  set L : ℕ := b + 1 - a
  have hL : 1 ≤ L := by omega
  have hcard : (Icc a b).card = L := by simp [L]
  let c : ℝ := (a : ℝ) - 1
  have hshift : ∑ m ∈ Icc a b, eR (α * (m : ℝ) ^ 2 + β * (m : ℝ)) =
      eR (α * c ^ 2 + β * c) *
        ∑ j ∈ Icc 1 L, eR (α * (j : ℝ) ^ 2 + (2 * α * c + β) * (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun m => m + 1 - a)
      (fun m hm => mem_Icc.mpr (by have := mem_Icc.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ hEq => by
        dsimp only at hEq; have := mem_Icc.mp hm₁; have := mem_Icc.mp hm₂; omega)
      (fun j hj => ⟨a + j - 1, mem_Icc.mpr (by have := mem_Icc.mp hj; omega),
        by dsimp only; have := mem_Icc.mp hj; omega⟩)
      (fun m hm => by
        have hma := (mem_Icc.mp hm).1
        rw [← eR_add]; congr 1
        have hcast : ((m + 1 - a : ℕ) : ℝ) = (m : ℝ) - c := by
          dsimp [c]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]; ring)
  rw [hshift, norm_mul, norm_eR, one_mul, hcard] at hsum
  simpa [hcard] using quad_phase_major_arc hL hδ hsum

/-! ## Fourier-L1 and Bohr-Localized Weyl Major-Arc Bounds -/

lemma fourierL1_conj (P : ℕ) [NeZero P] (f : ZMod P → ℂ) :
    fourierL1 P (fun x => starRingEnd ℂ (f x)) = fourierL1 P f := by
  unfold fourierL1
  have hneg : ∀ ξ : ZMod P, dft P (fun x => starRingEnd ℂ (f x)) ξ = starRingEnd ℂ (dft P f (-ξ)) := by
    intro ξ; rw [star_dft]; unfold dft; congr 1
  simp_rw [hneg, starRingEnd_apply, norm_star]
  exact Fintype.sum_equiv (Equiv.neg (ZMod P)) _ _ fun _ => rfl

lemma fourierL1_comp_affine_le (P : ℕ) [NeZero P] (f : ZMod P → ℂ) (x₀ d : ZMod P) :
    fourierL1 P (fun m => f (x₀ + d * m)) ≤ fourierL1 P f := by
  have hdft : ∀ ζ : ZMod P, dft P (fun m => f (x₀ + d * m)) ζ =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod P => ξ * d = ζ), dft P f ξ * eP P (ξ * x₀) := by
    intro ζ
    have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
    conv_lhs => unfold dft
    have h1 : ∑ m : ZMod P, f (x₀ + d * m) * eP P (-ζ * m) =
        ∑ ξ : ZMod P, dft P f ξ * eP P (ξ * x₀) * ∑ m : ZMod P, eP P ((ξ * d - ζ) * m) := by
      calc ∑ m : ZMod P, f (x₀ + d * m) * eP P (-ζ * m)
          = ∑ m : ZMod P, ∑ ξ : ZMod P,
              dft P f ξ * eP P (ξ * x₀) * eP P ((ξ * d - ζ) * m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [fourier_inversion P f (x₀ + d * m), Finset.sum_mul]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            have he : eP P (ξ * (x₀ + d * m)) * eP P (-ζ * m) =
                eP P (ξ * x₀) * eP P ((ξ * d - ζ) * m) := by
              rw [← eP_add, ← eP_add]; congr 1; ring
            linear_combination dft P f ξ * he
        _ = ∑ ξ : ZMod P, ∑ m : ZMod P,
              dft P f ξ * eP P (ξ * x₀) * eP P ((ξ * d - ζ) * m) := Finset.sum_comm
        _ = ∑ ξ : ZMod P, dft P f ξ * eP P (ξ * x₀) *
              ∑ m : ZMod P, eP P ((ξ * d - ζ) * m) :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    rw [h1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [sum_eP_mul]
    by_cases hEq : ξ * d = ζ
    · simp only [hEq, sub_self, ↓reduceIte]
      rw [mul_comm (P : ℂ)⁻¹, mul_assoc, mul_inv_cancel₀ hP, mul_one]
    · have hsub : ξ * d - ζ ≠ 0 := sub_ne_zero.mpr hEq
      simp only [hsub, hEq, ↓reduceIte, mul_zero]
  unfold fourierL1
  calc ∑ ζ : ZMod P, ‖dft P (fun m => f (x₀ + d * m)) ζ‖
      ≤ ∑ ζ : ZMod P, ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod P => ξ * d = ζ), ‖dft P f ξ‖ := by
        refine Finset.sum_le_sum fun ζ _ => ?_
        rw [hdft ζ]
        exact (norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun ξ _ => by rw [norm_mul, norm_eP, mul_one])
    _ = ∑ ξ : ZMod P, ‖dft P f ξ‖ :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Fourier-L1 Weyl major-arc theorem along an arithmetic progression `x₀ + d * m` in `ZMod P`. -/
theorem weyl_quad_fourierL1_ap_major_arc {P : ℕ} [NeZero P] (ψ : ZMod P → ℂ)
    {M₁ : ℝ} (hM₁ : 0 < M₁) (hψ : fourierL1 P ψ ≤ M₁)
    (x₀ d : ZMod P) {a b : ℕ} (hab : a ≤ b) {α β δ : ℝ} (hδ : 0 < δ)
    (hsum : δ * ((Icc a b).card : ℝ) ≤
      ‖∑ m ∈ Icc a b, ψ (x₀ + d * (m : ZMod P)) * eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * M₁ ^ 4 / δ ^ 4 ∧
      torusDist ((q : ℝ) * α) ≤ 1280 * M₁ ^ 4 / (δ ^ 4 * ((Icc a b).card : ℝ) ^ 2) := by
  let g : ZMod P → ℂ := fun ξ =>
    ∑ m ∈ Icc a b, eR (α * (m : ℝ) ^ 2 + (β + (((ξ * d).val : ℝ) / (P : ℝ))) * (m : ℝ))
  have hexpand : ∑ m ∈ Icc a b, ψ (x₀ + d * (m : ZMod P)) * eR (α * (m : ℝ) ^ 2 + β * (m : ℝ)) =
      ∑ ξ : ZMod P, dft P ψ ξ * eP P (ξ * x₀) * g ξ := by
    calc ∑ m ∈ Icc a b, ψ (x₀ + d * (m : ZMod P)) * eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))
        = ∑ m ∈ Icc a b, ∑ ξ : ZMod P,
            dft P ψ ξ * eP P (ξ * x₀) *
              eR (α * (m : ℝ) ^ 2 + (β + (((ξ * d).val : ℝ) / (P : ℝ))) * (m : ℝ)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [fourier_inversion P ψ (x₀ + d * (m : ZMod P)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          have h1 : eP P (ξ * (x₀ + d * (m : ZMod P))) * eR (α * (m : ℝ) ^ 2 + β * (m : ℝ)) =
              eP P (ξ * x₀) *
                eR (α * (m : ℝ) ^ 2 + (β + (((ξ * d).val : ℝ) / (P : ℝ))) * (m : ℝ)) := by
            have ha : eP P (ξ * (x₀ + d * (m : ZMod P))) =
                eP P (ξ * x₀) * eP P ((ξ * d) * (m : ZMod P)) := by
              rw [← eP_add]; congr 1; ring
            rw [ha, eP_nat_mul_eq_eR, mul_assoc, ← eR_add]
            congr 1; congr 1; ring
          linear_combination dft P ψ ξ * h1
      _ = ∑ ξ : ZMod P, ∑ m ∈ Icc a b,
            dft P ψ ξ * eP P (ξ * x₀) *
              eR (α * (m : ℝ) ^ 2 + (β + (((ξ * d).val : ℝ) / (P : ℝ))) * (m : ℝ)) :=
          Finset.sum_comm
      _ = ∑ ξ : ZMod P, dft P ψ ξ * eP P (ξ * x₀) * g ξ :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  have hsup : ∃ ξ₀ : ZMod P, (δ / M₁) * ((Icc a b).card : ℝ) ≤ ‖g ξ₀‖ := by
    by_contra hno; push Not at hno
    have hcard_pos : (0 : ℝ) < ((Icc a b).card : ℝ) := by
      rw [Nat.card_Icc]; exact Nat.cast_pos.mpr (by omega)
    have hlt : ‖∑ ξ : ZMod P, dft P ψ ξ * eP P (ξ * x₀) * g ξ‖ < δ * ((Icc a b).card : ℝ) := by
      have h1 : ‖∑ ξ : ZMod P, dft P ψ ξ * eP P (ξ * x₀) * g ξ‖ ≤
          ∑ ξ : ZMod P, ‖dft P ψ ξ‖ * ‖g ξ‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ξ _ => by
          rw [norm_mul, norm_mul, norm_eP, mul_one])
      by_cases hL1 : fourierL1 P ψ = 0
      · have hzero : ∀ ξ : ZMod P, ‖dft P ψ ξ‖ = 0 := fun ξ =>
          le_antisymm
            ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ξ)).trans_eq hL1)
            (norm_nonneg _)
        have hsum0 : ∑ ξ : ZMod P, ‖dft P ψ ξ‖ * ‖g ξ‖ = 0 :=
          Finset.sum_eq_zero fun ξ _ => by rw [hzero ξ, zero_mul]
        linarith [mul_pos hδ hcard_pos]
      · have hne : ∃ ξ : ZMod P, 0 < ‖dft P ψ ξ‖ := by
          by_contra hall; push Not at hall
          exact hL1 (Finset.sum_eq_zero fun ξ _ => le_antisymm (hall ξ) (norm_nonneg _))
        obtain ⟨ξ₁, hξ₁⟩ := hne
        have hstrict : ∑ ξ : ZMod P, ‖dft P ψ ξ‖ * ‖g ξ‖ <
            ∑ ξ : ZMod P, ‖dft P ψ ξ‖ * ((δ / M₁) * ((Icc a b).card : ℝ)) :=
          Finset.sum_lt_sum (fun ξ _ => mul_le_mul_of_nonneg_left (hno ξ).le (norm_nonneg _))
            ⟨ξ₁, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno ξ₁) hξ₁⟩
        rw [← Finset.sum_mul] at hstrict
        have h2 : (∑ i : ZMod P, ‖dft P ψ i‖) * ((δ / M₁) * ((Icc a b).card : ℝ)) ≤
            M₁ * ((δ / M₁) * ((Icc a b).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hψ (by positivity)
        have h3 : M₁ * ((δ / M₁) * ((Icc a b).card : ℝ)) = δ * ((Icc a b).card : ℝ) := by
          field_simp [hM₁.ne']
        linarith
    rw [hexpand] at hsum; linarith
  obtain ⟨ξ₀, hξ₀⟩ := hsup
  obtain ⟨q, hq1, hq_le, htd_le⟩ := quad_phase_major_arc_Icc hab (div_pos hδ hM₁) hξ₀
  refine ⟨q, hq1, ?_, ?_⟩
  · simpa [div_pow, div_div_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hq_le
  · have heq : 1280 / ((δ / M₁) ^ 4 * ((Icc a b).card : ℝ) ^ 2) =
        1280 * M₁ ^ 4 / (δ ^ 4 * ((Icc a b).card : ℝ) ^ 2) := by
      field_simp [hM₁.ne', hδ.ne']
    rwa [heq] at htd_le

/-- Bohr-localized quadratic Weyl major-arc theorem via `fourierL1_bohrCutoff_le`. -/
theorem weyl_quad_bohr {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (x₀ d : ZMod P) {a b : ℕ} (hab : a ≤ b) {α β δ : ℝ} (hδ : 0 < δ)
    (hsum : δ * ((Icc a b).card : ℝ) ≤
      ‖∑ m ∈ Icc a b, (bohrCutoff S ρ κ (x₀ + d * (m : ZMod P)) : ℂ) *
        eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * ((3 / κ) ^ S.card) ^ 4 / δ ^ 4 ∧
      torusDist ((q : ℝ) * α) ≤
        1280 * ((3 / κ) ^ S.card) ^ 4 / (δ ^ 4 * ((Icc a b).card : ℝ) ^ 2) :=
  weyl_quad_fourierL1_ap_major_arc (fun x => (bohrCutoff S ρ κ x : ℂ))
    (pow_pos (div_pos (by norm_num) hκ₀) S.card)
    (fourierL1_bohrCutoff_le S hρ hκ₀ hκ₁) x₀ d hab hδ hsum

end

end MrtTt2018
