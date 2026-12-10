import Mathlib
import Main
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.DefsAndAFacts
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.LocalTypeIEdgeHelpers
import Conjectures.Goldbach.GrhProgressionError

namespace KcRadWAsym

open Complex Finset Filter
open scoped BigOperators Classical

noncomputable section

private theorem reindex_FcB (B η : ℝ) (N k : ℕ) (c : ℕ → ℂ) (x : ℂ) (m : ℕ) :
    x * FcB B η N k c m = (1 / ((VnB B N k : ℝ) : ℂ)) *
      ∑ a ∈ AsetB B N k,
        (if (KcSieveInterior.u0 η N ≤ m ∧ m ≤ KcSieveInterior.v0 η N) ∧ a ∣ N - m then
          x * c ((N - m) / a) else 0) := by
  unfold FcB
  rw [GfB_eq_sum_AsetB, Finset.sum_filter]
  by_cases hm : KcSieveInterior.u0 η N ≤ m ∧ m ≤ KcSieveInterior.v0 η N
  · rw [ite_eq_left hm, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hd : a ∣ N - m
    · rw [ite_eq_left hd, ite_eq_left ⟨hm, hd⟩]
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2), mul_zero]
  · rw [ite_eq_right hm, mul_zero]
    symm; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hm h.1)

private theorem T1_reindex_B (ζ B η : ℝ) (N k : ℕ) (c : ℕ → ℂ)
    (hu : 1 ≤ KcSieveInterior.u0 η N) (hv : KcSieveInterior.v0 η N < N) :
    KcSieveInterior.T1 ζ N (FcB B η N k c) = (1 / ((VnB B N k : ℝ) : ℂ)) *
      ∑ a ∈ AsetB B N k, ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
        KcSieveInterior.nu (KcSieveInterior.zz ζ N) d * KcSieveInterior.S1 ζ η N a d c := by
  unfold KcSieveInterior.T1 KcSieveInterior.S1
  have h1 : ∀ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
      ∑ g ∈ Finset.Icc 1 N, KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
        KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) *
        FcB B η N k c (d * g) =
      (1 / ((VnB B N k : ℝ) : ℂ)) * ∑ a ∈ AsetB B N k,
        KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
          ∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a),
            if d ∣ N - a * n then
              KcSieveInterior.Rz (KcSieveInterior.zz ζ N) ((N - a * n) / d) *
                ((Real.log (((N - a * n) / d : ℕ) : ℝ)) : ℂ) * c n else 0 := by
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
    have hstep : ∑ g ∈ Finset.Icc 1 N, KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
        KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) *
        FcB B η N k c (d * g) =
      (1 / ((VnB B N k : ℝ) : ℂ)) * ∑ a ∈ AsetB B N k,
        KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
          ∑ g ∈ Finset.Icc 1 N,
            if (KcSieveInterior.u0 η N ≤ d * g ∧ d * g ≤ KcSieveInterior.v0 η N) ∧ a ∣ N - d * g then
              (KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ)) *
                c ((N - d * g) / a) else 0 := by
      simp_rw [reindex_FcB B η N k c]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hstep]; congr 1; refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    exact KcRadWAsym.Loc.reindex_core N (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N)
      a d c (fun g => KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ))
      hu hv (AsetB_pos ha) hd1
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]

private theorem T2_reindex_B (ζ B η : ℝ) (N k : ℕ) (c : ℕ → ℂ)
    (hu : 1 ≤ KcSieveInterior.u0 η N) (hv : KcSieveInterior.v0 η N < N) :
    KcSieveInterior.T2 ζ N (FcB B η N k c) = (1 / ((VnB B N k : ℝ) : ℂ)) *
      ∑ a ∈ AsetB B N k, ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
        ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
            KcSieveInterior.S2 ζ η N a (d * l) c := by
  unfold KcSieveInterior.T2 KcSieveInterior.S2
  have hinner : ∀ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N), ∀ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
      ∑ g ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * FcB B η N k c (d * l * g) =
      (1 / ((VnB B N k : ℝ) : ℂ)) * ∑ a ∈ AsetB B N k,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          ∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a),
            if d * l ∣ N - a * n then
              KcSieveInterior.Rz (KcSieveInterior.zz ζ N) ((N - a * n) / (d * l)) * c n else 0 := by
    intro d hd l hl
    have hdl : 0 < d * l := Nat.mul_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hl).1
    have hstep : ∑ g ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * FcB B η N k c (d * l * g) =
      (1 / ((VnB B N k : ℝ) : ℂ)) * ∑ a ∈ AsetB B N k,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          ∑ g ∈ Finset.Icc 1 N,
            if (KcSieveInterior.u0 η N ≤ d * l * g ∧ d * l * g ≤ KcSieveInterior.v0 η N) ∧
                a ∣ N - d * l * g then
              KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * c ((N - d * l * g) / a) else 0 := by
      simp_rw [reindex_FcB B η N k c]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hstep]; congr 1; refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    exact KcRadWAsym.Loc.reindex_core N (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N)
      a (d * l) c (fun g => KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g) hu hv (AsetB_pos ha) hdl
  have hswap1 : ∀ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
      ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N), ∑ g ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * FcB B η N k c (d * l * g) =
      (1 / ((VnB B N k : ℝ) : ℂ)) * ∑ a ∈ AsetB B N k,
        ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
            ∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a),
              if d * l ∣ N - a * n then
                KcSieveInterior.Rz (KcSieveInterior.zz ζ N) ((N - a * n) / (d * l)) * c n else 0 := by
    intro d hd
    rw [Finset.sum_congr rfl (hinner d hd), ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl hswap1, ← Finset.mul_sum, Finset.sum_comm]

private theorem compare_density_B {ζ B : ℝ} {N k : ℕ} (hA : ABGood ζ B N k) (a : ℕ)
    (ha : a ∈ AsetB B N k) :
    KcSieveInterior.kappa ζ N * KcSieveInterior.V2 ζ N a =
      KcSieveInterior.V1 ζ N a * ∏ l ∈ a.primeFactors, KcSieveInterior.tw l := by
  have hsub : a.primeFactors ⊆ KcSieveInterior.PN ζ N := by
    intro l hl
    obtain ⟨hlp, hla, _⟩ := Nat.mem_primeFactors.mp hl
    exact (KcSieveInterior.compare_mem_PN N l).mpr
      ⟨hlp, fun hlN => Nat.not_coprime_of_dvd_of_dvd hlp.one_lt hla hlN (hA.cop a ha), hA.pf_hi a ha l hl⟩
  have hPA : KcSieveInterior.PA ζ N a = KcSieveInterior.PN ζ N \ a.primeFactors := by
    ext l
    simp only [Finset.mem_sdiff, KcSieveInterior.compare_mem_PA, KcSieveInterior.compare_mem_PN,
      Nat.mem_primeFactors, ne_eq]
    have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp (AsetB_pos ha)
    tauto
  have h1 : (∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1))) *
      (∏ l ∈ N.primeFactors, (1 - 1 / (l : ℝ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l hl => ?_
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).two_le
    have h1' : (l : ℝ) - 1 ≠ 0 := by linarith
    have h0' : (l : ℝ) ≠ 0 := by linarith
    field_simp
  have h2 : (∏ l ∈ KcSieveInterior.PA ζ N a, KcSieveInterior.tw l) *
      ∏ l ∈ a.primeFactors, KcSieveInterior.tw l = ∏ l ∈ KcSieveInterior.PN ζ N, KcSieveInterior.tw l := by
    rw [hPA]; exact Finset.prod_sdiff hsub
  have h3 : (∏ l ∈ KcSieveInterior.PA ζ N a, KcSieveInterior.tw l) *
      ∏ l ∈ KcSieveInterior.PA ζ N a, (1 - 1 / (l : ℝ)) = KcSieveInterior.V1 ζ N a := by
    unfold KcSieveInterior.V1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast ((KcSieveInterior.compare_mem_PA N a l).mp hl).1.two_le
    have h1' : (l : ℝ) - 1 ≠ 0 := by linarith
    have h0' : (l : ℝ) ≠ 0 := by linarith
    unfold KcSieveInterior.tw; field_simp; ring
  have alg : ∀ X T R Y W : ℝ, R * W = 1 → (X * T * R) * (Y * W) = (X * Y) * T :=
    fun X T R Y W hRW => by linear_combination (X * T * Y) * hRW
  unfold KcSieveInterior.kappa KcSieveInterior.V2
  rw [← h2, ← h3]; exact alg _ _ _ _ _ h1

private theorem compare_T_bounds_B {ζ B : ℝ} {N k : ℕ} (hN : Even N) (hA : ABGood ζ B N k) (a : ℕ)
    (ha : a ∈ AsetB B N k) (hy2 : 2 ≤ (Real.log (N : ℝ)) ^ B) :
    1 - (k : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2 ≤
        ∏ l ∈ a.primeFactors, KcSieveInterior.tw l ∧
      ∏ l ∈ a.primeFactors, KcSieveInterior.tw l ≤ 1 := by
  let y₀ : ℝ := (Real.log (N : ℝ)) ^ B
  have hl3 : ∀ l ∈ a.primeFactors, 3 ≤ l := by
    intro l hl
    obtain ⟨hlp, hla, -⟩ := Nat.mem_primeFactors.mp hl
    exact KcSieveInterior.compare_three_le N l hN hlp
      (fun hlN => Nat.not_coprime_of_dvd_of_dvd hlp.one_lt hla hlN (hA.cop a ha))
  have hpos : (0 : ℝ) < (y₀ - 1) ^ 2 := pow_pos (by linarith) 2
  have hx : ∀ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤ 1 / (y₀ - 1) ^ 2 := fun l hl =>
    one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by linarith) (by linarith [hA.pf_lo a ha l hl]) 2)
  constructor
  · have h1 : 1 - ∑ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤
        ∏ l ∈ a.primeFactors, (1 - 1 / ((l : ℝ) - 1) ^ 2) :=
      KcSieveInterior.compare_prod_one_sub_ge a.primeFactors (fun l => 1 / ((l : ℝ) - 1) ^ 2)
        (fun _ _ => by positivity)
        (fun l hl => by have h4 := (KcSieveInterior.compare_tw_bounds l (hl3 l hl)).1; unfold KcSieveInterior.tw at h4; linarith)
    have h2 : ∑ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤ (k : ℝ) / (y₀ - 1) ^ 2 := by
      calc ∑ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2
          ≤ ∑ _l ∈ a.primeFactors, 1 / (y₀ - 1) ^ 2 := Finset.sum_le_sum hx
        _ = (k : ℝ) / (y₀ - 1) ^ 2 := by
            rw [Finset.sum_const, AsetB_card_pf ha, nsmul_eq_mul, mul_one_div]
    have h3 : ∏ l ∈ a.primeFactors, KcSieveInterior.tw l =
        ∏ l ∈ a.primeFactors, (1 - 1 / ((l : ℝ) - 1) ^ 2) := Finset.prod_congr rfl fun _ _ => rfl
    rw [h3]; linarith
  · exact Finset.prod_le_one₀ (fun l hl => (KcSieveInterior.compare_tw_bounds l (hl3 l hl)).1)
      (fun l hl => (KcSieveInterior.compare_tw_bounds l (hl3 l hl)).2)

private theorem compare_PM_B (ζ B : ℝ) (k N : ℕ) (hN : Even N) (hN1 : 1 ≤ N)
    (hA : ABGood ζ B N k) (a : ℕ) (ha : a ∈ AsetB B N k) (h : ℕ) (hh : 1 ≤ h)
    (hhN : (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50))
    (hz : ∀ p ∈ h.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ))
    (hL18 : 18 ≤ Real.log (N : ℝ)) (hZ : Real.log (N : ℝ) ^ 22 ≤ KcSieveInterior.zz ζ N)
    (hY : (2 * (k : ℝ) + 2) * Real.log (N : ℝ) ^ 10 ≤ (Real.log (N : ℝ)) ^ B)
    (cnt P M : ℝ) (hc0 : 0 ≤ cnt) (hcnt : cnt ≤ (N : ℝ) / (a : ℝ))
    (hP : |P - cnt / (Nat.totient h : ℝ) * KcSieveInterior.V1 ζ N a| ≤
      cnt / (Nat.totient h : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) + (N : ℝ) ^ ((51 : ℝ) / 100))
    (hM : |M - cnt / (h : ℝ) * KcSieveInterior.V2 ζ N a| ≤
      cnt / (h : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) + (N : ℝ) ^ ((1 : ℝ) / 50)) :
    |P / Real.log (N : ℝ) - KcSieveInterior.kappa ζ N / Real.log (N : ℝ) * M| ≤
      (N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ + 4 * (N : ℝ) ^ ((51 : ℝ) / 100) := by
  have hL : 1 ≤ Real.log (N : ℝ) := by linarith
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have e22 : (Real.log (N : ℝ)) ^ (-(22 : ℝ)) = (Real.log (N : ℝ) ^ 22)⁻¹ := by
    rw [Real.rpow_neg hL0.le]; congr 1; exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 22
  have hEu : 18 * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) ≤ (Real.log (N : ℝ) ^ 21)⁻¹ := by
    rw [e22, show Real.log (N : ℝ) ^ 22 = Real.log (N : ℝ) ^ 21 * Real.log (N : ℝ) by ring, mul_inv]
    calc _ = (Real.log (N : ℝ) ^ 21)⁻¹ * (18 / Real.log (N : ℝ)) := by ring
      _ ≤ (Real.log (N : ℝ) ^ 21)⁻¹ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hL0).mpr hL18) (by positivity)
      _ = _ := mul_one _
  obtain ⟨hy2, hys⟩ := KcSieveInterior.compare_small_y (Real.log (N : ℝ)) ((Real.log (N : ℝ)) ^ B) k hL hY
  have hE0 : 0 ≤ (Real.log (N : ℝ)) ^ (-(22 : ℝ)) := Real.rpow_nonneg hL0.le _
  have huL : (Real.log (N : ℝ) ^ 21)⁻¹ * Real.log (N : ℝ) = (Real.log (N : ℝ) ^ 20)⁻¹ := by
    rw [show Real.log (N : ℝ) ^ 21 = Real.log (N : ℝ) ^ 20 * Real.log (N : ℝ) by ring,
      mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
  have h20 : (Real.log (N : ℝ) ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hx2 : 2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hEu hL0.le; nlinarith
  have hEz : Real.exp (-(Real.log (N : ℝ) ^ ζ)) ≤ (Real.log (N : ℝ)) ^ (-(22 : ℝ)) := by
    rw [e22, Real.exp_neg]; exact inv_anti₀ (by positivity) hZ
  have hxZ := mul_le_mul_of_nonneg_left hEz (by positivity : 0 ≤ 2 * Real.log (N : ℝ))
  obtain ⟨hρ1, hρ2Z⟩ := KcSieveInterior.compare_rho_bounds N h hN1 hh hhN hz _ rfl (hxZ.trans hx2)
  have hρ2 : (h : ℝ) / (Nat.totient h : ℝ) ≤
      1 + 2 * (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ))) :=
    hρ2Z.trans (by linarith [hxZ])
  obtain ⟨hV0, hV1⟩ := KcSieveInterior.compare_V1_bounds (ζ := ζ) N a hN
  obtain ⟨hκ0, hκ1⟩ := KcSieveInterior.compare_kappa_bounds (ζ := ζ) N hN hN1
  obtain ⟨hT0, hT1⟩ := compare_T_bounds_B hN hA a ha hy2
  have key := compare_density_B hA a ha
  have e1 : cnt / (Nat.totient h : ℝ) = cnt / (h : ℝ) * ((h : ℝ) / (Nat.totient h : ℝ)) := by field_simp
  rw [e1] at hP
  have hr0 : 0 ≤ cnt / (h : ℝ) := div_nonneg hc0 hh0.le
  have hr : cnt / (h : ℝ) ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hcnt hh0.le
  have hcomb := KcSieveInterior.compare_combine P M (cnt / (h : ℝ)) ((h : ℝ) / (Nat.totient h : ℝ))
    (KcSieveInterior.V1 ζ N a) (KcSieveInterior.V2 ζ N a) (KcSieveInterior.kappa ζ N)
    (∏ l ∈ a.primeFactors, KcSieveInterior.tw l)
    ((Real.log (N : ℝ)) ^ (-(22 : ℝ))) (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)))
    ((k : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2)
    ((N : ℝ) ^ ((51 : ℝ) / 100)) ((N : ℝ) ^ ((1 : ℝ) / 50))
    hP hM key hV0 hV1 hκ0 hT0 hT1 hρ1 hρ2 hx2 hr0 hE0
  have hys' : 2 * ((k : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2) ≤
      (Real.log (N : ℝ) ^ 21)⁻¹ * Real.log (N : ℝ) := by rw [huL]; exact hys
  have hnum := KcSieveInterior.compare_numeric (Real.log (N : ℝ)) (cnt / (h : ℝ))
    ((N : ℝ) / ((a : ℝ) * (h : ℝ))) (KcSieveInterior.kappa ζ N)
    ((Real.log (N : ℝ)) ^ (-(22 : ℝ))) (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)))
    ((k : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2)
    ((N : ℝ) ^ ((51 : ℝ) / 100)) ((N : ℝ) ^ ((1 : ℝ) / 50)) ((Real.log (N : ℝ) ^ 21)⁻¹)
    hL hr0 hr hκ1 hE0 rfl hEu hys' (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num))
  have e2 : P / Real.log (N : ℝ) - KcSieveInterior.kappa ζ N / Real.log (N : ℝ) * M =
      (P - KcSieveInterior.kappa ζ N * M) / Real.log (N : ℝ) := by ring
  rw [e2, abs_div, abs_of_pos hL0]
  exact (div_le_div_of_nonneg_right hcomb hL0.le).trans hnum

private theorem compare_initial_B (B : ℝ) (hB : 12 ≤ B) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : KcSieveInterior.ProgressionEstimate C) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k → ∀ a ∈ AsetB B N k, ∀ h : ℕ,
      1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ)) →
      ∀ m : ℕ, KcSieveInterior.nlo η N a ≤ m → m ≤ KcSieveInterior.nhi η N a →
      |∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) m, KcSieveInterior.compare_dl (99 / 100) N a h n| ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ + 4 * (N : ℝ) ^ ((51 : ℝ) / 100) := by
  obtain ⟨N₁, hN₁⟩ := KcSieveInterior.eventually_sieveP (ζ := 99 / 100) (by norm_num) (by norm_num) 22 C hC0 hC
  obtain ⟨N₂, hN₂⟩ := KcSieveInterior.eventually_sieveM (ζ := 99 / 100) (by norm_num) (by norm_num) (ν := 1 / 50) (by norm_num) 22
  obtain ⟨N₃, hN₃⟩ := KcSieveInterior.compare_ev_log_ge 18
  obtain ⟨N₄, hN₄⟩ := KcSieveInterior.compare_ev_exp (99 / 100) (by norm_num) 22 1
  obtain ⟨N₅, hN₅⟩ := KcRadWAsym.Loc.aFacts_eventually_const_rpow_le (2 * (k : ℝ) + 2) 10 B (by linarith)
  refine ⟨max 1 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))),
    fun N hN hNe hA a ha h hh hhN hz m hm1 hm2 => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hNN₁, hNN₂, hNN₃, hNN₄, hNN₅⟩ := hN
  have hL18 := hN₃ N hNN₃
  have ha1 := AsetB_pos ha
  have haN := hA.cop a ha
  have hη1 : η ≤ 1 := by linarith
  have hB0 := KcSieveInterior.compare_B_nonneg N a h (by linarith)
  have ham : a * m + KcSieveInterior.u0 η N ≤ N := KcSieveInterior.compare_range η hη1 N a m hm2
  rw [KcSieveInterior.compare_sum_eq η hη hη1 N a h m hN1 ha1 haN hz hm2]
  by_cases hcop : Nat.Coprime h N
  · have hP := hN₁ N hNN₁ a h (KcSieveInterior.nlo η N a) m ha1 (hA.pf_hi a ha) hh hhN hcop hz
      (by omega) (by omega)
    have hM := hN₂ N hNN₂ a h (KcSieveInterior.nlo η N a) m ha1 (hA.pf_hi a ha) hh hcop hz
      (by omega) (by omega)
    have hcnt : ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      have h1 := KcSieveInterior.compare_nlo_pos η hη hη1 N hN1 a ha1
      have h3 : ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m + 1 - KcSieveInterior.nlo η N a ≤ m)
      have h4 : (a : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : a * m ≤ N)
      rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < a)]; nlinarith
    have hY : (2 * (k : ℝ) + 2) * Real.log (N : ℝ) ^ 10 ≤ (Real.log (N : ℝ)) ^ B := by
      simpa [Real.rpow_natCast] using hN₅ N hNN₅
    exact compare_PM_B (99 / 100) B k N hNe hN1 hA a ha h hh hhN hz hL18
      (by simpa [KcSieveInterior.zz, KcSieveParameters.cutoff] using hN₄ N hNN₄) hY _ _ _
      (Nat.cast_nonneg _) hcnt hP hM
  · have hf1 : (Finset.Icc (KcSieveInterior.nlo η N a) m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧
        h ∣ N - a * q ∧ ∀ l ∈ KcSieveInterior.PA (99 / 100) N a, ¬ l ∣ N - a * q) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr; intro q hq hP
      obtain ⟨-, hlt, -⟩ := KcSieveInterior.compare_range_facts η hη hη1 N a m q hN1 ha1 hm2 hq
      exact KcSieveInterior.compare_not_dvd N a h q haN ((Nat.Prime.coprime_iff_not_dvd hP.1).mpr hP.2.1)
        hlt hcop hP.2.2.1
    have hf2 : (Finset.Icc (KcSieveInterior.nlo η N a) m).filter (fun n => Nat.Coprime n N ∧
        h ∣ N - a * n ∧ ∀ l ∈ KcSieveInterior.PA (99 / 100) N a, ¬ l ∣ N - a * n) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr; intro q hq hP
      obtain ⟨-, hlt, -⟩ := KcSieveInterior.compare_range_facts η hη hη1 N a m q hN1 ha1 hm2 hq
      exact KcSieveInterior.compare_not_dvd N a h q haN hP.1 hlt hcop hP.2.1
    rw [hf1, hf2, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero,
      sub_zero, abs_zero]
    exact hB0

theorem typeI_main_B (B : ℝ) (hB : 12 ≤ B) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      ‖(KcSieveInterior.T1 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N)) -
          KcSieveInterior.T2 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))) -
          ((KcSieveInterior.kappa (99 / 100) N / Real.log (N : ℝ) : ℝ) : ℂ) *
            (KcSieveInterior.T1 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N)) -
              KcSieveInterior.T2 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N)))‖ ≤
        (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
  have hGRH : Goldbach.GRH := fun q _ χ s hs0 hs1 hz => LFunction_eq_zero_re q χ s hs0 hs1 hz
  obtain ⟨C, hC, hAP⟩ := KcRadWAsym.Loc.progressionEstimate_of_psi
    (Conjectures.Goldbach.GrhProgressionError hGRH)
  obtain ⟨N₁, hN₁⟩ := compare_initial_B B hB C hC.le hAP k η hη hη4
  obtain ⟨N₂, hN₂⟩ := KcSieveInterior.compare_ev_log_ge 1
  obtain ⟨N₃, hN₃⟩ := KcSieveInterior.compare_ev_log_le_rpow ((1 : ℝ) / 100) (by norm_num) 4
  obtain ⟨N₄, hN₄⟩ := KcRadWAsym.Loc.typeI_final k
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ 1)), fun N hN hev hG => ?_⟩
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNN₃ : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNN₄ : N₄ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN1 : 1 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hL := hN₂ N hNN₂
  have h4 := hN₃ N hNN₃
  have hu : 1 ≤ KcSieveInterior.u0 η N := by
    unfold KcSieveInterior.u0; rw [Nat.one_le_ceil_iff]; exact mul_pos hη hN0
  have hv : KcSieveInterior.v0 η N < N := by
    unfold KcSieveInterior.v0; rw [Nat.floor_lt (mul_nonneg (by linarith) hN0.le)]; nlinarith [mul_pos hη hN0]
  have hS1 : ∀ a ∈ AsetB B N k, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ)) →
      ‖KcSieveInterior.S1 (99 / 100) η N a h (KcSieveInterior.c1 N) -
          ((KcSieveInterior.kappa (99 / 100) N / Real.log (N : ℝ) : ℝ) : ℂ) *
            KcSieveInterior.S1 (99 / 100) η N a h (KcSieveInterior.c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) + (N : ℝ) ^ ((13 : ℝ) / 25) := by
    intro a ha h hh hhN hz
    have hB0 := KcSieveInterior.compare_B_nonneg N a h (by linarith)
    obtain ⟨-, hfin⟩ := KcSieveInterior.compare_target N a h hN1 hL h4
    rw [KcSieveInterior.compare_S1_eq, Complex.norm_real, Real.norm_eq_abs]
    have hab := KcSieveInterior.compare_abel (fun n => KcSieveInterior.compare_dl (99 / 100) N a h n)
      (fun n => Real.log (((N - a * n) / h : ℕ) : ℝ)) _
      (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a)
      (fun _ => Real.log_natCast_nonneg _)
      (fun n => KcSieveInterior.compare_log_mono _ _ (Nat.div_le_div_right
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left a (Nat.le_succ n)) N))) hB0
      (fun m hm1 hm2 => hN₁ N hNN₁ hev hG a ha h hh hhN hz m hm1 hm2)
    have hw : Real.log (((N - a * KcSieveInterior.nlo η N a) / h : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      KcSieveInterior.compare_log_mono _ _ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    exact hab.trans ((mul_le_mul_of_nonneg_right hw hB0).trans hfin)
  have hS2 : ∀ a ∈ AsetB B N k, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ)) →
      ‖KcSieveInterior.S2 (99 / 100) η N a h (KcSieveInterior.c1 N) -
          ((KcSieveInterior.kappa (99 / 100) N / Real.log (N : ℝ) : ℝ) : ℂ) *
            KcSieveInterior.S2 (99 / 100) η N a h (KcSieveInterior.c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) + (N : ℝ) ^ ((13 : ℝ) / 25) := by
    intro a ha h hh hhN hz
    have hB0 := KcSieveInterior.compare_B_nonneg N a h (by linarith)
    obtain ⟨hfin, -⟩ := KcSieveInterior.compare_target N a h hN1 hL h4
    rw [KcSieveInterior.compare_S2_eq, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.lt_or_ge (KcSieveInterior.nhi η N a) (KcSieveInterior.nlo η N a) with hlt | hle
    · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, abs_zero]; exact hB0.trans hfin
    · exact (hN₁ N hNN₁ hev hG a ha h hh hhN hz (KcSieveInterior.nhi η N a) hle le_rfl).trans hfin
  have hdecomp : (KcSieveInterior.T1 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N)) -
        KcSieveInterior.T2 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))) -
      ((KcSieveInterior.kappa (99 / 100) N / Real.log (N : ℝ) : ℝ) : ℂ) *
        (KcSieveInterior.T1 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N)) -
          KcSieveInterior.T2 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N))) =
      (1 / ((VnB B N k : ℝ) : ℂ)) * ∑ a ∈ AsetB B N k,
        ((∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N), KcSieveInterior.nu (KcSieveInterior.zz (99 / 100) N) d *
          (KcSieveInterior.S1 (99 / 100) η N a d (KcSieveInterior.c1 N) -
            ((KcSieveInterior.kappa (99 / 100) N / Real.log (N : ℝ) : ℝ) : ℂ) *
              KcSieveInterior.S1 (99 / 100) η N a d (KcSieveInterior.c2 N))) -
        ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N), ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            KcSieveInterior.Rz (KcSieveInterior.zz (99 / 100) N) (d * l) *
            (KcSieveInterior.S2 (99 / 100) η N a (d * l) (KcSieveInterior.c1 N) -
              ((KcSieveInterior.kappa (99 / 100) N / Real.log (N : ℝ) : ℝ) : ℂ) *
                KcSieveInterior.S2 (99 / 100) η N a (d * l) (KcSieveInterior.c2 N))) := by
    rw [T1_reindex_B _ B η N k _ hu hv, T1_reindex_B _ B η N k _ hu hv,
      T2_reindex_B _ B η N k _ hu hv, T2_reindex_B _ B η N k _ hu hv]
    exact KcRadWAsym.Loc.typeI_alg_sum (AsetB B N k) (Finset.Icc 1 (KcSieveInterior.D0 N))
      (Finset.Icc 1 (KcSieveInterior.R0 N)) (1 / ((VnB B N k : ℝ) : ℂ)) _
      (fun d => KcSieveInterior.nu (KcSieveInterior.zz (99 / 100) N) d)
      (fun d l => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
        KcSieveInterior.Rz (KcSieveInterior.zz (99 / 100) N) (d * l))
      (fun a d => KcSieveInterior.S1 (99 / 100) η N a d (KcSieveInterior.c1 N))
      (fun a d => KcSieveInterior.S1 (99 / 100) η N a d (KcSieveInterior.c2 N))
      (fun a h => KcSieveInterior.S2 (99 / 100) η N a h (KcSieveInterior.c1 N))
      (fun a h => KcSieveInterior.S2 (99 / 100) η N a h (KcSieveInterior.c2 N))
  have hVpos : 0 < VnB B N k := lt_of_lt_of_le (by positivity) hG.V_lo
  have h2k : 1 / VnB B N k ≤ (2 : ℝ) ^ k := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k) hG.V_lo
    rwa [one_div_pow, one_div_one_div] at h
  have hnV : ‖(1 / ((VnB B N k : ℝ) : ℂ))‖ = 1 / VnB B N k := by
    rw [norm_div, norm_one, Complex.norm_of_nonneg hVpos.le]
  rw [hdecomp, norm_mul, hnV]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
      KcRadWAsym.Loc.typeI_per_a η N a _ (Real.log (N : ℝ) ^ (-(20 : ℝ))) ((N : ℝ) ^ ((13 : ℝ) / 25))
        hN1 (AsetB_pos ha) (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hN0.le _)
        (fun h hh1 hh2 hh3 => hS1 a ha h hh1 hh2 hh3)
        (fun h hh1 hh2 hh3 => hS2 a ha h hh1 hh2 hh3))) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hG.sum_inv, Finset.sum_const, nsmul_eq_mul]
  exact KcRadWAsym.Loc.typeI_combine _ _ _ _ _ _ _ hVpos (by positivity) (Nat.cast_nonneg _)
    hG.card_le h2k (hN₄ N hNN₄)

/-! ### Model sum evaluation (`Phi` on `c2`) and link to `TmidB` (`Phi` on `c1`) -/

private theorem eventually_zz99_lt_eta (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → KcSieveInterior.zz (99 / 100) N < η * (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdec := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hlog
  have hev : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 / 2 ∧
      2 * (|Real.log η| + 1) ≤ Real.log (N : ℝ) := by
    filter_upwards [hlog.eventually (eventually_gt_atTop (1 : ℝ)),
      hdec.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hlog.eventually (eventually_ge_atTop (2 * (|Real.log η| + 1)))] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  obtain ⟨hL1, hLneg, hLbig⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have h99 : Real.log (N : ℝ) ^ ((99 : ℝ) / 100) ≤ Real.log (N : ℝ) / 2 := by
    have heq : Real.log (N : ℝ) ^ ((99 : ℝ) / 100) = Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 100 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one (Real.log (N : ℝ))]
      rw [← Real.rpow_add hL0]; congr 1; norm_num
    rw [heq]; nlinarith
  have hlt : Real.log (N : ℝ) ^ ((99 : ℝ) / 100) < Real.log η + Real.log (N : ℝ) := by
    have := neg_abs_le (Real.log η); linarith
  unfold KcSieveInterior.zz KcSieveParameters.cutoff
  calc Real.exp (Real.log (N : ℝ) ^ ((99 : ℝ) / 100))
      < Real.exp (Real.log η + Real.log (N : ℝ)) := Real.exp_lt_exp.mpr hlt
    _ = Real.exp (Real.log η) * Real.exp (Real.log (N : ℝ)) := Real.exp_add _ _
    _ = η * (N : ℝ) := by rw [Real.exp_log hη, Real.exp_log hNpos]

private theorem eventually_N_pow_35 (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 9 / 100)).bound
    (by positivity : (0 : ℝ) < 1 / (|K| + 1))
  have h2 := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h2.and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hlog, hN1⟩ := hN₀ N hN
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), Real.rpow_two] at hlog
  have h4 : (|K| + 1) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((9 : ℝ) / 100) := by
    calc (|K| + 1) * Real.log (N : ℝ) ^ 2
        ≤ (|K| + 1) * (1 / (|K| + 1) * (N : ℝ) ^ ((9 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left hlog hK.le
      _ = (N : ℝ) ^ ((9 : ℝ) / 100) := by field_simp
  have h5 : (N : ℝ) ^ ((3 : ℝ) / 5) =
      (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 100)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
  rw [h5]
  calc K * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2))
      ≤ (|K| + 1) * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
    _ = (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * ((|K| + 1) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hNpos.le _)

theorem phi2_eval_B (B : ℝ) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      ‖KcSieveInterior.Phi (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N)) -
          (((1 / VnB B N k) * ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) *
            ∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ) : ℝ) : ℂ)‖ ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  obtain ⟨C, hC, hAP⟩ := KcRadWAsym.Loc.theta_ap_interval
  obtain ⟨N₁, hN₁⟩ := eventually_zz99_lt_eta η hη
  obtain ⟨N₂, hN₂⟩ := eventually_N_pow_35 ((2 : ℝ) ^ k * (C + 5))
  refine ⟨max 3 (max N₁ N₂), fun N hN _ hG => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hz : KcSieveInterior.zz (99 / 100) N < η * (N : ℝ) := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hfin := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hu1 : 1 ≤ KcSieveInterior.u0 η N := by
    unfold KcSieveInterior.u0; rw [Nat.one_le_ceil_iff]; exact mul_pos hη hNpos
  have hvN : KcSieveInterior.v0 η N < N := by
    unfold KcSieveInterior.v0; rw [Nat.floor_lt (mul_nonneg (by linarith) hNpos.le)]; nlinarith
  have huv : KcSieveInterior.u0 η N ≤ KcSieveInterior.v0 η N + 1 := by
    have h1 : (KcSieveInterior.u0 η N : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hη.le hNpos.le)
    have h2 : (1 - η) * (N : ℝ) < (KcSieveInterior.v0 η N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (KcSieveInterior.u0 η N : ℝ) < (KcSieveInterior.v0 η N : ℝ) + 2 := by nlinarith
    have h4 : KcSieveInterior.u0 η N < KcSieveInterior.v0 η N + 2 := by exact_mod_cast h3
    omega
  let rz : ℕ → ℝ := fun n => if ∀ p ∈ n.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ) then 1 else 0
  let W : ℕ → ℝ := fun v => ∑ a ∈ (AsetB B N k).filter (fun a => a ∣ N - v),
    if Nat.Coprime ((N - v) / a) N ∧ 1 ≤ (N - v) / a ∧ (N - v) / a ≤ N then 1 else 0
  have hPhiReal : KcSieveInterior.Phi (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N)) =
      (((1 / VnB B N k) * ∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
        ArithmeticFunction.vonMangoldt v * rz v * W v : ℝ) : ℂ) := by
    unfold KcSieveInterior.Phi
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    have hsub : Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc hu1 hvN.le
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hvin := Finset.mem_Icc.mp hv
      simp only [FcB, ite_eq_left hvin, GfB_eq_sum_AsetB, KcSieveInterior.Rz, KcSieveInterior.c2, rz, W]
      push_cast; rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
      split_ifs
      · simp only [one_mul, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      · simp
    · intro v _ hv
      simp only [FcB, if_neg (fun h => hv (Finset.mem_Icc.mpr h)), mul_zero]
  have hpt : ∀ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
      |ArithmeticFunction.vonMangoldt v * rz v * W v -
        ∑ a ∈ AsetB B N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)| ≤
      ((AsetB B N k).card : ℝ) * (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
    intro v hv
    obtain ⟨hvu, hvv⟩ := Finset.mem_Icc.mp hv
    have hvlt : v < N := lt_of_le_of_lt hvv hvN
    by_cases h : v.Prime ∧ ¬ v ∣ N
    · rw [if_pos h, mul_zero]
      have hvgtz : KcSieveInterior.zz (99 / 100) N < (v : ℝ) :=
        hz.trans_le ((Nat.le_ceil _).trans (by exact_mod_cast hvu))
      have hrz : rz v = 1 := by
        dsimp only [rz]; rw [if_pos]; intro p hp
        rw [Nat.Prime.primeFactors h.1, Finset.mem_singleton] at hp; subst hp; exact hvgtz
      have hcopv : Nat.Coprime (N - v) N :=
        (Nat.coprime_self_sub_left hvlt.le).mpr ((Nat.Prime.coprime_iff_not_dvd h.1).mpr h.2)
      have hW : W v = ∑ a ∈ AsetB B N k, (if v % a = N % a then (1 : ℝ) else 0) := by
        dsimp only [W]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hdiv_iff : a ∣ N - v ↔ v % a = N % a := by
          change a ∣ N - v ↔ v ≡ N [MOD a]
          exact (Nat.modEq_iff_dvd' hvlt.le).symm
        by_cases hd : a ∣ N - v
        · have hqpos : 1 ≤ (N - v) / a := by
            have := Nat.pos_of_ne_zero (show N - v ≠ 0 by omega)
            exact Nat.div_pos (Nat.le_of_dvd this hd) (AsetB_pos ha)
          have hqle : (N - v) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
          have hqcop : Nat.Coprime ((N - v) / a) N := by
            have : (N - v) / a ∣ N - v := Nat.div_dvd_of_dvd hd
            exact hcopv.coprime_dvd_left this
          rw [if_pos hd, if_pos ⟨hqcop, hqpos, hqle⟩, if_pos (hdiv_iff.mp hd)]
        · rw [if_neg hd, if_neg (fun hm => hd (hdiv_iff.mpr hm))]
      rw [hrz, hW, ArithmeticFunction.vonMangoldt_apply_prime h.1, mul_one, Finset.mul_sum]
      have hsum : ∑ a ∈ AsetB B N k, Real.log (v : ℝ) * (if v % a = N % a then (1 : ℝ) else 0) =
          ∑ a ∈ AsetB B N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) :=
        Finset.sum_congr rfl fun a _ => by by_cases hm : v % a = N % a <;> simp [h.1, hm]
      rw [hsum, sub_self, abs_zero]
    · rw [if_neg h]
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
      have hrz0 : 0 ≤ rz v := by dsimp [rz]; split_ifs <;> norm_num
      have hrz1 : rz v ≤ 1 := by dsimp [rz]; split_ifs <;> norm_num
      have hW0 : 0 ≤ W v := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hW1 : W v ≤ ((AsetB B N k).card : ℝ) := by
        calc W v ≤ ∑ _a ∈ (AsetB B N k).filter (fun a => a ∣ N - v), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (((AsetB B N k).filter (fun a => a ∣ N - v)).card : ℝ) := by simp
          _ ≤ ((AsetB B N k).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hY0 : 0 ≤ ∑ a ∈ AsetB B N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact Real.log_natCast_nonneg _; exact le_rfl]
      have hY1 : ∑ a ∈ AsetB B N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) ≤
          ((AsetB B N k).card : ℝ) * ArithmeticFunction.vonMangoldt v := by
        calc _ ≤ ∑ _a ∈ AsetB B N k, ArithmeticFunction.vonMangoldt v := by
              refine Finset.sum_le_sum fun a _ => ?_
              by_cases hp : v.Prime ∧ v % a = N % a
              · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp.1]
              · rw [if_neg hp]; exact hΛ
          _ = ((AsetB B N k).card : ℝ) * ArithmeticFunction.vonMangoldt v := by simp
      have hX0 : 0 ≤ ArithmeticFunction.vonMangoldt v * rz v * W v := by positivity
      have hX1 : ArithmeticFunction.vonMangoldt v * rz v * W v ≤
          ((AsetB B N k).card : ℝ) * ArithmeticFunction.vonMangoldt v := by
        calc _ ≤ ArithmeticFunction.vonMangoldt v * 1 * ((AsetB B N k).card : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrz1 hΛ) hW1 hW0 (by linarith)
          _ = _ := by ring
      rw [abs_le]; constructor <;> linarith
  have h1 : |(∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
        ArithmeticFunction.vonMangoldt v * rz v * W v) -
      ∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N), ∑ a ∈ AsetB B N k,
        (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)| ≤
      ((AsetB B N k).card : ℝ) * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
            ((AsetB B N k).card : ℝ) * (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ = ((AsetB B N k).card : ℝ) * ∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
            (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((AsetB B N k).card : ℝ) * ∑ v ∈ Finset.Icc 1 N,
            (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc hu1 hvN.le) fun v _ _ => ?_) (Nat.cast_nonneg _)
          split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ((AsetB B N k).card : ℝ) * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsplit : ∀ v ∈ Finset.Icc 1 N,
              (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) ≤
                (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
                (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) := by
            intro v _
            have h0 : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
            by_cases hp : v.Prime <;> by_cases hd : v ∣ N <;> simp [hp, hd, h0]
          have hnp : ∑ v ∈ Finset.Icc 1 N, (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) ≤
              4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
            rw [← Finset.sum_filter]; exact KcRadWAsym.Loc.vonMangoldt_nonprime_sum N (by omega)
          have hdv : ∑ v ∈ Finset.Icc 1 N, (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) ≤
              Real.log (N : ℝ) := by
            rw [← Finset.sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun v hv => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hv).2, by omega⟩)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          calc _ ≤ _ := Finset.sum_le_sum hsplit
            _ = _ := Finset.sum_add_distrib
            _ ≤ _ := add_le_add hnp hdv
  have h2 : |(∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N), ∑ a ∈ AsetB B N k,
          (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)) -
        ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) *
          ∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ)| ≤
      ((AsetB B N k).card : ℝ) * (C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ AsetB B N k, |(∑ q ∈ (Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N)).filter
              (fun q => q.Prime ∧ q % a = N % a), Real.log (q : ℝ)) -
            ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) / (Nat.totient a : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
          rw [Finset.sum_filter, mul_one_div]
      _ ≤ ∑ _a ∈ AsetB B N k, C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
          Finset.sum_le_sum fun a ha => hAP a N (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) N
            (AsetB_pos ha) (hG.cop a ha).symm huv hvN.le (AsetB_le ha) (by omega)
      _ = _ := by simp
  have hVpos : 0 < VnB B N k := lt_of_lt_of_le (by positivity) hG.V_lo
  have hVinv : 1 / VnB B N k ≤ (2 : ℝ) ^ k := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k) hG.V_lo
    rwa [one_div_pow, one_div_one_div] at h
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast hN3)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hbr : 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) +
      C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ≤
      (C + 5) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    have hLL : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
    have h1' : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by nlinarith
    have h2' : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hLL (by linarith)
    nlinarith
  rw [hPhiReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / VnB B N k)]
  have htri := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  calc 1 / VnB B N k * |_ - _|
      ≤ (2 : ℝ) ^ k * (((AsetB B N k).card : ℝ) *
          (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) +
            C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        refine mul_le_mul hVinv (by linarith) (abs_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ k * ((N : ℝ) ^ ((1 : ℝ) / 100) * ((C + 5) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hG.card_le hbr (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ k * (C + 5) * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := hfin

theorem link_B (B : ℝ) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      |TmidB B η N k - (VnB B N k * Real.log (N : ℝ)) *
          (KcSieveInterior.Phi (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))).re| ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  obtain ⟨N₁, hN₁⟩ := eventually_zz99_lt_eta η hη
  obtain ⟨N₂, hN₂⟩ := eventually_N_pow_35 5
  refine ⟨max 3 (max N₁ N₂), fun N hN _ hG => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hz : KcSieveInterior.zz (99 / 100) N < η * (N : ℝ) := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hfin := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast hN3)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hVpos : 0 < VnB B N k := lt_of_lt_of_le (by positivity) hG.V_lo
  have hu1 : 1 ≤ KcSieveInterior.u0 η N := by
    unfold KcSieveInterior.u0; rw [Nat.one_le_ceil_iff]; exact mul_pos hη hNpos
  have hvN : KcSieveInterior.v0 η N < N := by
    unfold KcSieveInterior.v0; rw [Nat.floor_lt (mul_nonneg (by linarith) hNpos.le)]; nlinarith
  have hzu : KcSieveInterior.zz (99 / 100) N < (KcSieveInterior.u0 η N : ℝ) :=
    hz.trans_le (Nat.le_ceil _)
  let rz : ℕ → ℝ := fun n => if ∀ p ∈ n.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ) then 1 else 0
  let wq : ℕ → ℝ := fun q => if q.Prime ∧ ¬ q ∣ N ∧ q ≤ N then Real.log (q : ℝ) else 0
  have hPhi : (VnB B N k * Real.log (N : ℝ)) *
      (KcSieveInterior.Phi (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))).re =
      ∑ a ∈ AsetB B N k, ∑ v ∈ Finset.Icc 1 N,
        if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
          ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0 := by
    have hRe : (KcSieveInterior.Phi (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))).re =
        (1 / (VnB B N k * Real.log (N : ℝ))) * ∑ v ∈ Finset.Icc 1 N, ∑ a ∈ AsetB B N k,
          if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0 := by
      unfold KcSieveInterior.Phi
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [FcB, GfB_eq_sum_AsetB, KcSieveInterior.Rz, KcSieveInterior.c1, rz, wq]
      by_cases hwin : KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N
      · rw [if_pos hwin, Finset.sum_filter]
        have h1 : ∀ a ∈ AsetB B N k,
            (if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
              ArithmeticFunction.vonMangoldt v *
                (if ∀ p ∈ v.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ) then (1 : ℝ) else 0) *
                (if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then
                  Real.log (((N - v) / a : ℕ) : ℝ) else 0) else 0) =
            ArithmeticFunction.vonMangoldt v *
              (if ∀ p ∈ v.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ) then (1 : ℝ) else 0) *
              (if a ∣ N - v then (if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then
                Real.log (((N - v) / a : ℕ) : ℝ) else 0) else 0) := by
          intro a _; by_cases hd : a ∣ N - v <;> simp [hwin, hd]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have hre_sum : (∑ a ∈ AsetB B N k, if a ∣ N - v then
            if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then
              ((Real.log (((N - v) / a : ℕ) : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) else 0 else 0) =
          (((1 / Real.log (N : ℝ)) * ∑ a ∈ AsetB B N k, if a ∣ N - v then
            if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then
              Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp [div_eq_mul_inv, mul_comm]
        rw [hre_sum]
        have hVinv : (1 : ℂ) / ((VnB B N k : ℝ) : ℂ) = ((1 / VnB B N k : ℝ) : ℂ) := by push_cast; rfl
        rw [hVinv]
        by_cases hrz' : ∀ p ∈ v.primeFactors, KcSieveInterior.zz (99 / 100) N < (p : ℝ)
        · rw [ite_eq_left hrz', ite_eq_left hrz']
          simp only [mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
        · rw [ite_eq_right hrz', ite_eq_right hrz']
          simp
      · rw [if_neg hwin, mul_zero, Complex.zero_re]
        symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun a _ => if_neg (fun h => hwin ⟨h.1, h.2.1⟩)
    rw [hRe, ← mul_assoc, mul_one_div_cancel (mul_pos hVpos hL0).ne', one_mul, Finset.sum_comm]
  have hTmid : TmidB B η N k = ∑ a ∈ AsetB B N k, ∑ v ∈ Finset.Icc 1 N,
      if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
        if v.Prime ∧ ((N - v) / a).Prime then Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0 := by
    unfold TmidB
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> first | rfl | tauto
  rw [hTmid, hPhi, ← Finset.sum_sub_distrib]
  have hper_a : ∀ a ∈ AsetB B N k,
      |∑ v ∈ Finset.Icc 1 N,
        ((if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            if v.Prime ∧ ((N - v) / a).Prime then Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0) -
         (if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0))| ≤
      5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    intro a ha
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hptv : ∀ v ∈ Finset.Icc 1 N,
        |(if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            if v.Prime ∧ ((N - v) / a).Prime then Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0) -
         (if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0)| ≤
        Real.log (N : ℝ) * ((if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
          (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0)) := by
      intro v hv
      have hvN' := (Finset.mem_Icc.mp hv).2
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
      have hrhs0 : 0 ≤ Real.log (N : ℝ) * ((if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
          (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0)) := by
        apply mul_nonneg hL0.le
        exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
      by_cases hwin : KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v
      · rw [if_pos hwin, if_pos hwin]
        have hqle : (N - v) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
        by_cases hvp : v.Prime
        · have hrz1 : rz v = 1 := by
            dsimp only [rz]; rw [if_pos]; intro p hp
            rw [hvp.primeFactors, Finset.mem_singleton] at hp; subst hp
            exact hzu.trans_le (by exact_mod_cast hwin.1)
          rw [hrz1, mul_one]
          rw [ArithmeticFunction.vonMangoldt_apply_prime hvp] at hrhs0 ⊢
          by_cases hqp : ((N - v) / a).Prime
          · by_cases hqdvd : (N - v) / a ∣ N
            · have hvdvd : v ∣ N := by
                have hq_dvd_sub : (N - v) / a ∣ N - v := Nat.div_dvd_of_dvd hwin.2.2
                have hq_dvd_v : (N - v) / a ∣ v := by
                  have := (Nat.dvd_sub_iff_right hvN' hqdvd).mp hq_dvd_sub
                  exact this
                have hveq : (N - v) / a = v := (Nat.prime_dvd_prime_iff_eq hqp hvp).mp hq_dvd_v
                rwa [← hveq]
              rw [ite_eq_left ⟨hvp, hqp⟩]
              have hwq0 : wq ((N - v) / a) = 0 := by dsimp [wq]; rw [ite_eq_right]; tauto
              rw [hwq0, mul_zero, sub_zero, ite_eq_right (not_not.mpr hvp), ite_eq_left hvdvd, zero_add,
                abs_of_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))]
              have hlogq : Real.log (((N - v) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hqp.pos) (by exact_mod_cast hqle)
              calc Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ)
                  ≤ Real.log (v : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlogq (Real.log_natCast_nonneg _)
                _ = Real.log (N : ℝ) * Real.log (v : ℝ) := mul_comm _ _
            · rw [if_pos ⟨hvp, hqp⟩]
              have hwq1 : wq ((N - v) / a) = Real.log (((N - v) / a : ℕ) : ℝ) := by
                dsimp [wq]; rw [if_pos ⟨hqp, hqdvd, hqle⟩]
              rw [hwq1, sub_self, abs_zero]; exact hrhs0
          · rw [if_neg (fun h => hqp h.2)]
            have hwq0 : wq ((N - v) / a) = 0 := by dsimp [wq]; rw [if_neg]; tauto
            rw [hwq0, mul_zero, sub_self, abs_zero]; exact hrhs0
        · rw [if_neg (fun h => hvp h.1), zero_sub, abs_neg, if_pos hvp]
          have hrz0 : 0 ≤ rz v := by dsimp [rz]; split_ifs <;> norm_num
          have hrz1 : rz v ≤ 1 := by dsimp [rz]; split_ifs <;> norm_num
          have hwq0 : 0 ≤ wq ((N - v) / a) := by dsimp [wq]; split_ifs <;> [exact Real.log_natCast_nonneg _; exact le_rfl]
          have hwq1 : wq ((N - v) / a) ≤ Real.log (N : ℝ) := by
            dsimp [wq]; split_ifs with hq
            · exact Real.log_le_log (by exact_mod_cast hq.1.pos) (by exact_mod_cast hq.2.2)
            · exact hL0.le
          rw [abs_of_nonneg (by positivity)]
          have h1 : ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) ≤
              Real.log (N : ℝ) * ArithmeticFunction.vonMangoldt v := by
            calc _ ≤ ArithmeticFunction.vonMangoldt v * 1 * Real.log (N : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hrz1 hΛ0) hwq1 hwq0 (by linarith)
              _ = _ := by ring
          have h2 : 0 ≤ Real.log (N : ℝ) * (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) := by
            apply mul_nonneg hL0.le; split_ifs <;> [exact hΛ0; exact le_rfl]
          linarith
      · rw [if_neg hwin, if_neg hwin, sub_self, abs_zero]
        exact hrhs0
    calc _ ≤ ∑ v ∈ Finset.Icc 1 N, Real.log (N : ℝ) *
            ((if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
              (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0)) := Finset.sum_le_sum hptv
      _ = Real.log (N : ℝ) * ((∑ v ∈ Finset.Icc 1 N, if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
            ∑ v ∈ Finset.Icc 1 N, if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ Real.log (N : ℝ) * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL0.le
          · rw [← Finset.sum_filter]; exact KcRadWAsym.Loc.vonMangoldt_nonprime_sum N (by omega)
          · rw [← Finset.sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun v hv => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hv).2, by omega⟩)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ 5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          have hs1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
          nlinarith
  calc |∑ a ∈ AsetB B N k, _|
      ≤ ∑ a ∈ AsetB B N k, |∑ v ∈ Finset.Icc 1 N, _| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ _a ∈ AsetB B N k, 5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := Finset.sum_le_sum hper_a
    _ = ((AsetB B N k).card : ℝ) * (5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by simp
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hG.card_le (by positivity)
    _ = 5 * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := hfin

end

end KcRadWAsym
