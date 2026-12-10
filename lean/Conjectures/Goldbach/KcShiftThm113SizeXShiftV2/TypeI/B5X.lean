import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Rough
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.EulerId
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.Ez
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.MainB5
import Conjectures.Goldbach.KcOmegaSatheTarget.TIMain.Main

/-!
# Uniform-in-N Type I main-term block for size-x shifts (Proposition 14.8)

Establishes `b5X_bound`: uniformly for all even nonzero `N` with `|N| <= x`,
all `1 <= a <= x` coprime to `|N|` with prime factors at most `z = exp((log x)^ζ)`,
and all `1 <= n <= x`,
`|VaZ z N a * BpX z (x^(3/50)) (x^(2/5)) N n - Sa N a| <= C * (log x)^(-A)`.
-/

namespace KcShift148.TypeI

open Finset Filter
open scoped BigOperators Classical
open KcShiftP71 KcShiftP71.TypeI KcShiftP71.TypeI.B5 KcSatheTarget.TIM

noncomputable section

/-- The N-coprime Type I main-term sum `B(v)` with cutoffs `U` and `V`. -/
def BpX (z U V : ℝ) (N : ℤ) (n : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 (Nat.floor U)).filter (fun d => Nat.Coprime d N.natAbs),
      nuz z d / (d.totient : ℝ) * (Real.log (n : ℝ) - Real.log (d : ℝ)) -
    ∑ d ∈ Finset.Icc 1 (Nat.floor U), ∑ ℓ ∈ Finset.Icc 1 (Nat.floor V),
      if Nat.Coprime (d * ℓ) N.natAbs then
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
          Rz z (d * ℓ) / ((d * ℓ).totient : ℝ)
      else 0

/-- When all prime factors of `a` are at most `z`, `P0 z N.natAbs 1 = P0 z N.natAbs a`. -/
lemma P0_eq_of_primeFactors_le {z : ℝ} (hz : 0 ≤ z) {N : ℤ} (hN : N ≠ 0) {a : ℕ}
    (ha : 1 ≤ a) (hapf : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) :
    P0 z N.natAbs 1 = P0 z N.natAbs a := by
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have h1N : 1 * N.natAbs ≠ 0 := by simpa using hN0
  have haN : a * N.natAbs ≠ 0 := Nat.mul_ne_zero (by omega) hN0
  ext p
  rw [mem_P0_iff hz h1N, mem_P0_iff hz haN]
  constructor
  · rintro ⟨hp, hle | hd⟩
    · exact ⟨hp, Or.inl hle⟩
    · exact ⟨hp, Or.inr (by rw [one_mul] at hd; exact Dvd.dvd.mul_left hd a)⟩
  · rintro ⟨hp, hle | hd⟩
    · exact ⟨hp, Or.inl hle⟩
    · rcases hp.dvd_mul.mp hd with hpa | hpN
      · exact ⟨hp, Or.inl (hapf p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩))⟩
      · exact ⟨hp, Or.inr (by rw [one_mul]; exact hpN)⟩

/-- Exact Euler-product identity for `VaZ z N a * PiP (P0 z N.natAbs 1) 1`. -/
lemma VaZ_mul_PiP_eq {z : ℝ} (hz : 0 ≤ z) {N : ℤ} (hN : N ≠ 0) (hNe : Even N)
    {a : ℕ} (ha : 1 ≤ a) (hcop : Nat.Coprime a N.natAbs)
    (hapf : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) :
    VaZ z N a * PiP (P0 z N.natAbs 1) 1 =
      2 * (∏ p ∈ (P0 z N.natAbs a).filter (fun p => 2 < p), tC p) *
        ((∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ a.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
  rw [P0_eq_of_primeFactors_le hz hN ha hapf]
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have haN : a * N.natAbs ≠ 0 := Nat.mul_ne_zero (by omega) hN0
  have h2N : 2 ∣ N.natAbs := Int.natAbs_dvd_natAbs.mpr (even_iff_two_dvd.mp hNe)
  have h2dvd : 2 ∣ a * N.natAbs := Dvd.dvd.mul_left h2N a
  have hP0_prime : (P0 z N.natAbs a).filter Nat.Prime = P0 z N.natAbs a := by
    ext p
    simp only [Finset.mem_filter, mem_P0_iff hz haN]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  have hPi : PiP (P0 z N.natAbs a) 1 = ∏ p ∈ P0 z N.natAbs a, (1 - 1 / (p : ℝ))⁻¹ := by
    unfold PiP
    rw [hP0_prime]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_neg_one, one_div]
  set P2 := (P0 z N.natAbs a).filter (fun p => 2 < p) with hP2def
  have hP0_eq : P0 z N.natAbs a = insert 2 P2 := by
    ext p
    simp only [Finset.mem_insert, hP2def, Finset.mem_filter, mem_P0_iff hz haN]
    constructor
    · rintro ⟨hp, hcond⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hp, hcond⟩, hlt⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨Nat.prime_two, Or.inr h2dvd⟩
      · exact h
  have h2nmem : 2 ∉ P2 := by simp [hP2def]
  rw [hPi, hP0_eq, Finset.prod_insert h2nmem]
  have h2val : (1 - 1 / (2 : ℝ))⁻¹ = 2 := by norm_num
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, h2val]
  have hP2_split := (Finset.prod_filter_mul_prod_filter_not P2 (fun p => p ∣ a * N.natAbs)
    (fun p => (1 - 1 / (p : ℝ))⁻¹)).symm
  rw [hP2_split]
  have hVa_set : (Finset.Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ a * N.natAbs) =
      P2.filter (fun p => ¬ p ∣ a * N.natAbs) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, hP2def, mem_P0_iff hz haN]
    constructor
    · rintro ⟨⟨_, hfl⟩, hp, hnd⟩
      have hne2 : p ≠ 2 := by rintro rfl; exact hnd h2dvd
      exact ⟨⟨⟨hp, Or.inl ((Nat.le_floor_iff hz).mp hfl)⟩,
        lt_of_le_of_ne hp.two_le (Ne.symm hne2)⟩, hnd⟩
    · rintro ⟨⟨⟨hp, hle | hdv⟩, _⟩, hnd⟩
      · exact ⟨⟨hp.one_le, Nat.le_floor hle⟩, hp, hnd⟩
      · exact absurd hdv hnd
  have hdvd_set : P2.filter (fun p => p ∣ a * N.natAbs) =
      (a * N.natAbs).primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, hP2def, mem_P0_iff hz haN, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, h2⟩, hdv⟩; exact ⟨⟨hp, hdv, haN⟩, h2⟩
    · rintro ⟨⟨hp, hdv, _⟩, h2⟩; exact ⟨⟨⟨hp, Or.inr hdv⟩, h2⟩, hdv⟩
  have haN_fac : (∏ p ∈ (a * N.natAbs).primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      (∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ a.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [Nat.primeFactors_mul (by omega) hN0, Finset.filter_union,
      Finset.prod_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors), mul_comm]
  have hid_nd : ∀ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs),
      (1 - 1 / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ))⁻¹ = tC p := by
    intro p hp
    rw [Finset.mem_filter, hP2def, Finset.mem_filter, mem_P0_iff hz haN] at hp
    have hpP := hp.1.1.1
    have h2 : (2 : ℝ) < p := by exact_mod_cast hp.1.2
    unfold tC
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hpP, hp.1.2⟩ h)]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hid_d : ∀ p ∈ P2.filter (fun p => p ∣ a * N.natAbs),
      (1 - 1 / (p : ℝ))⁻¹ = tC p * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro p hp
    rw [Finset.mem_filter, hP2def, Finset.mem_filter, mem_P0_iff hz haN] at hp
    have hpP := hp.1.1.1
    have h2 : (2 : ℝ) < p := by exact_mod_cast hp.1.2
    unfold tC
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hpP, hp.1.2⟩ h)]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  have h1 : VaZ z N a * (∏ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs), (1 - 1 / (p : ℝ))⁻¹) =
      ∏ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs), tC p := by
    unfold VaZ
    rw [hVa_set, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hid_nd
  have h2 : (∏ p ∈ P2.filter (fun p => p ∣ a * N.natAbs), (1 - 1 / (p : ℝ))⁻¹) =
      (∏ p ∈ P2.filter (fun p => p ∣ a * N.natAbs), tC p) *
        (∏ p ∈ (a * N.natAbs).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← hdvd_set, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hid_d
  have hP2_tC : (∏ p ∈ P2.filter (fun p => p ∣ a * N.natAbs), tC p) *
      (∏ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs), tC p) = ∏ p ∈ P2, tC p :=
    Finset.prod_filter_mul_prod_filter_not P2 (fun p => p ∣ a * N.natAbs) tC
  rw [← haN_fac]
  calc VaZ z N a * (2 * ((∏ p ∈ P2.filter (fun p => p ∣ a * N.natAbs), (1 - 1 / (p : ℝ))⁻¹) *
          (∏ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs), (1 - 1 / (p : ℝ))⁻¹)))
      = 2 * (∏ p ∈ P2.filter (fun p => p ∣ a * N.natAbs), (1 - 1 / (p : ℝ))⁻¹) *
          (VaZ z N a * (∏ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs), (1 - 1 / (p : ℝ))⁻¹)) := by
            ring
    _ = 2 * ((∏ p ∈ P2.filter (fun p => p ∣ a * N.natAbs), tC p) *
          (∏ p ∈ (a * N.natAbs).primeFactors.filter (fun p => 2 < p),
            ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (∏ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs), tC p) := by rw [h1, h2]
    _ = 2 * ((∏ p ∈ P2.filter (fun p => p ∣ a * N.natAbs), tC p) *
          (∏ p ∈ P2.filter (fun p => ¬ p ∣ a * N.natAbs), tC p)) *
          (∏ p ∈ (a * N.natAbs).primeFactors.filter (fun p => 2 < p),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by ring
    _ = 2 * (∏ p ∈ P2, tC p) *
          (∏ p ∈ (a * N.natAbs).primeFactors.filter (fun p => 2 < p),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by rw [hP2_tC]

/-- Elementary upper bound on `∏_(p ∣ K, p > 2) (p - 1)/(p - 2)` for `1 <= K <= x`. -/
lemma rho_prod_le_of_le (K : ℕ) (hK1 : 1 ≤ K) {x : ℝ} (hKx : (K : ℝ) ≤ x) (hx : 3 ≤ x) :
    ∏ p ∈ K.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      Real.exp 6 * (2 * Real.log x + 1) ^ 3 := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rcases eq_or_lt_of_le hK1 with rfl | hK2
  · simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty]
    have h1 : (1 : ℝ) ≤ Real.exp 6 := by
      have := Real.add_one_le_exp (6 : ℝ); linarith
    have h2 : (1 : ℝ) ≤ (2 * Real.log x + 1) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hlogK0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
    have hlogK : Real.log (K : ℝ) ≤ Real.log x := Real.log_le_log hKpos hKx
    calc ∏ p ∈ K.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ Real.exp 6 * (2 * Real.log (K : ℝ) + 1) ^ 3 := rho_prod_le K hK2
      _ ≤ Real.exp 6 * (2 * Real.log x + 1) ^ 3 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact pow_le_pow_left₀ (by linarith) (by linarith) 3

/-- Real-x uniform upper bound on `PiP (P0 z M 1) (1 - σ)` for all `1 <= M <= x`. -/
lemma PiP_P0_bound_real {C1 : ℝ} (hC1 : 0 < C1)
    (hPiPb : ∀ z σ : ℝ, 4 ≤ z → 0 < σ → σ * Real.log z ≤ 1 / 4 →
      PiP (P0 z 1 1) (1 - σ) ≤ C1 * Real.log z ^ 3)
    {x ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hL1 : 1 ≤ Real.log x)
    (hz4 : 4 ≤ Real.exp (Real.log x ^ ζ))
    (hLz2 : 2 ≤ Real.log x ^ ζ)
    (h4L : 4 * Real.log x ≤ Real.exp ((3 / 4 : ℝ) * Real.log x ^ ζ))
    {M : ℕ} (hM1 : 1 ≤ M) (hMx : (M : ℝ) ≤ x) :
    PiP (P0 (Real.exp (Real.log x ^ ζ)) M 1) (1 - 1 / (4 * Real.log x ^ ζ)) ≤
      (C1 * Real.exp 1) * Real.log x ^ 3 := by
  set L : ℝ := Real.log x with hLdef
  set z : ℝ := Real.exp (L ^ ζ) with hzdef
  set σ : ℝ := 1 / (4 * L ^ ζ) with hσdef
  have hM0 : M ≠ 0 := by omega
  have h1M0 : 1 * M ≠ 0 := by simpa using hM0
  have hσ_pos : 0 < σ := by positivity
  have hσ_le : σ ≤ 1 / 4 := by
    rw [hσdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlogz : Real.log z = L ^ ζ := by rw [hzdef, Real.log_exp]
  have hσz : σ * Real.log z ≤ 1 / 4 := by
    rw [hlogz, hσdef]; field_simp; norm_num
  have hP_prime : (P0 z M 1).filter Nat.Prime = P0 z M 1 := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, ((mem_P0_iff (by linarith) h1M0).mp h).1⟩⟩
  unfold PiP
  rw [hP_prime, ← Finset.prod_filter_mul_prod_filter_not (P0 z M 1) (fun p : ℕ => (p : ℝ) ≤ z)]
  have hSetA : (P0 z M 1).filter (fun p : ℕ => (p : ℝ) ≤ z) = P0 z 1 1 := by
    ext p
    simp only [Finset.mem_filter, mem_P0_iff (by linarith : 0 ≤ z) h1M0,
      mem_P0_iff (by linarith : 0 ≤ z) (by norm_num : 1 * 1 ≠ 0)]
    constructor
    · rintro ⟨⟨hp, _⟩, hpz⟩; exact ⟨hp, Or.inl hpz⟩
    · rintro ⟨hp, hpz | hd⟩
      · exact ⟨⟨hp, Or.inl hpz⟩, hpz⟩
      · simp only [mul_one, Nat.dvd_one] at hd; exact absurd hd hp.one_lt.ne'
  have hPartA : (∏ p ∈ (P0 z M 1).filter (fun p : ℕ => (p : ℝ) ≤ z),
        (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹) ≤ C1 * L ^ 3 := by
    have h1 : (∏ p ∈ (P0 z M 1).filter (fun p : ℕ => (p : ℝ) ≤ z),
        (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹) = PiP (P0 z 1 1) (1 - σ) := by
      rw [hSetA]
      unfold PiP
      have hP1 : (P0 z 1 1).filter Nat.Prime = P0 z 1 1 := by
        ext p
        rw [Finset.mem_filter]
        exact ⟨fun h => h.1,
          fun h => ⟨h, ((mem_P0_iff (by linarith) (by norm_num : 1 * 1 ≠ 0)).mp h).1⟩⟩
      rw [hP1]
    rw [h1]
    have h2 := hPiPb z σ hz4 hσ_pos hσz
    have h3 : Real.log z ^ 3 ≤ L ^ 3 := by
      rw [hlogz]
      apply pow_le_pow_left₀ (by positivity)
      conv_rhs => rw [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hC1.le)
  have hPartB_nn : 0 ≤ ∏ p ∈ (P0 z M 1).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z),
      (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    have hgt : z < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
    have hlt1 : (p : ℝ) ^ (-(1 - σ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact inv_nonneg.mpr (by linarith)
  have hPartB : (∏ p ∈ (P0 z M 1).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z),
        (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹) ≤ Real.exp 1 := by
    set S2 := (P0 z M 1).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z)
    have hsub : S2 ⊆ M.primeFactors := by
      intro p hp
      rw [Finset.mem_filter, mem_P0_iff (by linarith) h1M0] at hp
      rcases hp.1.2 with hle | hdv
      · exact absurd hle hp.2
      · rw [one_mul] at hdv
        exact Nat.mem_primeFactors.mpr ⟨hp.1.1, hdv, hM0⟩
    have hcard : (S2.card : ℝ) ≤ 2 * L := by
      have h1 : (S2.card : ℝ) ≤ (M.primeFactors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := KcSatheTarget.card_primeFactors_le_log M hM0
      have h3 : Real.log (M : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hM1) hMx
      linarith
    have hfac : ∀ p ∈ S2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ Real.exp (2 * z ^ (-(3 / 4 : ℝ))) := by
      intro p hp
      have hgt : z < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hpow : (p : ℝ) ^ (-(1 - σ)) ≤ z ^ (-(3 / 4 : ℝ)) := by
        calc (p : ℝ) ^ (-(1 - σ)) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ z ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hgt.le (by norm_num)
      have hz34 : z ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
        calc z ^ (-(3 / 4 : ℝ)) ≤ (4 : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hz4 (by norm_num)
          _ ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 1 / 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hinv : (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 1 + 2 * z ^ (-(3 / 4 : ℝ)) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have hsub' : 1 - z ^ (-(3 / 4 : ℝ)) ≤ 1 - (p : ℝ) ^ (-(1 - σ)) := by linarith
        have ht0 : 0 ≤ z ^ (-(3 / 4 : ℝ)) := by positivity
        calc (1 : ℝ) ≤ (1 + 2 * z ^ (-(3 / 4 : ℝ))) * (1 - z ^ (-(3 / 4 : ℝ))) := by nlinarith
          _ ≤ (1 + 2 * z ^ (-(3 / 4 : ℝ))) * (1 - (p : ℝ) ^ (-(1 - σ))) :=
              mul_le_mul_of_nonneg_left hsub' (by positivity)
      exact le_trans hinv (by linarith [Real.add_one_le_exp (2 * z ^ (-(3 / 4 : ℝ)))])
    calc ∏ p ∈ S2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹
        ≤ ∏ _p ∈ S2, Real.exp (2 * z ^ (-(3 / 4 : ℝ))) := by
          apply prod_le_prod_real _ _ _ _ hfac
          intro p hp
          have hgt : z < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
          have hlt1 : (p : ℝ) ^ (-(1 - σ)) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
          exact inv_nonneg.mpr (by linarith)
      _ = Real.exp ((S2.card : ℝ) * (2 * z ^ (-(3 / 4 : ℝ)))) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hzexp : z ^ (-(3 / 4 : ℝ)) = (Real.exp ((3 / 4 : ℝ) * L ^ ζ))⁻¹ := by
            rw [hzdef, ← Real.exp_mul,
              show L ^ ζ * -(3 / 4 : ℝ) = -((3 / 4 : ℝ) * L ^ ζ) by ring, Real.exp_neg]
          rw [hzexp]
          have h1 : (S2.card : ℝ) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ζ))⁻¹) ≤
              (2 * L) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ζ))⁻¹) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          have h2 : (2 * L) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ζ))⁻¹) ≤ 1 := by
            rw [show (2 * L) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ζ))⁻¹) =
              (4 * L) / Real.exp ((3 / 4 : ℝ) * L ^ ζ) by ring,
              div_le_one (Real.exp_pos _)]
            exact h4L
          linarith
  calc (∏ p ∈ (P0 z M 1).filter (fun p : ℕ => (p : ℝ) ≤ z), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹) *
        (∏ p ∈ (P0 z M 1).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹)
      ≤ (C1 * L ^ 3) * Real.exp 1 := mul_le_mul hPartA hPartB hPartB_nn (by positivity)
    _ = (C1 * Real.exp 1) * L ^ 3 := by ring

set_option maxHeartbeats 1200000 in
/-- Uniform-in-N Type I main-term estimate for cutoffs `U₀ = x^(3/50)`, `V₀ = x^(2/5)`. -/
theorem b5X_bound (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x →
    ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ x → Nat.Coprime a N.natAbs →
      (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ ζ)) →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
      |VaZ (Real.exp (Real.log x ^ ζ)) N a *
          BpX (Real.exp (Real.log x ^ ζ)) (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n -
        Sa N a| ≤ C * Real.log x ^ (-A) := by
  obtain ⟨Kc, hKc, hcore⟩ := core_bound
  obtain ⟨C1, hC1, hPiPb⟩ := PiP_Pz_bound
  obtain ⟨Lz, hLz1, hLz⟩ := ev_rpow_le_exp_rpow (A + 6) 1 ζ one_pos hζ0
  obtain ⟨L1, hL1_ge1, hL1_ev⟩ := ev_rpow_le_exp_rpow 2 (3 / 4 : ℝ) ζ (by norm_num) hζ0
  obtain ⟨Ls, hLs1, hLs⟩ :=
    ev_rpow_le_exp_rpow (A + 7) (1 / 200) (1 - ζ) (by norm_num) (by linarith)
  obtain ⟨Lv, hLv1, hLv⟩ := ev_rpow_le_exp_rpow (A + 7) (1 / 2000) 1 (by norm_num) one_pos
  set Lmax : ℝ := max (max (max 200 (2 ^ (1 / ζ))) (max Lz L1)) (max Ls Lv)
  set C1' : ℝ := C1 * Real.exp 1
  set Ctot : ℝ := 64 * Kc * C1' + 100 + 2916 * Real.exp 12
  refine ⟨Ctot, by positivity, Real.exp Lmax, ?_, ?_⟩
  · have h1 : (200 : ℝ) ≤ Lmax :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have h2 := Real.add_one_le_exp Lmax
    linarith
  intro x hx N hN hNe hNx a ha1 hax hcop hapf n hn1 hnx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hLbig : Lmax ≤ L := by
    rw [hLdef, ← Real.log_exp Lmax]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL200 : 200 ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hLbig
  have hL_pow : 2 ^ (1 / ζ) ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hLbig
  have hL_Lz : Lz ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hLbig
  have hL_L1 : L1 ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hLbig
  have hL_Ls : Ls ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hL_Lv : Lv ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx3 : 3 ≤ x := by
    have h := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at h
    linarith
  have hx1 : 1 ≤ x := by linarith
  set z : ℝ := Real.exp (L ^ ζ) with hzdef
  have hLz2 : 2 ≤ L ^ ζ := by
    calc (2 : ℝ) = (2 ^ (1 / ζ)) ^ ζ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hζ0.ne', Real.rpow_one]
      _ ≤ L ^ ζ := Real.rpow_le_rpow (by positivity) hL_pow hζ0.le
  have hz_ge : L ^ (A + 6) ≤ z := by
    have := hLz L hL_Lz
    rwa [one_mul] at this
  have hLA6 : L ≤ L ^ (A + 6) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hz4 : 4 ≤ z := by linarith
  have h4L : 4 * L ≤ Real.exp ((3 / 4 : ℝ) * L ^ ζ) := by
    have h1 := hL1_ev L hL_L1
    have hsq : L ^ (2 : ℝ) = L * L := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hsq] at h1
    nlinarith
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hN1 : 1 ≤ N.natAbs := Nat.pos_of_ne_zero hN0
  have h1N0 : 1 * N.natAbs ≠ 0 := by simpa using hN0
  set P := P0 z N.natAbs 1 with hPdef
  set U : ℕ := Nat.floor (x ^ (3 / 50 : ℝ)) with hUdef
  set Vc : ℕ := Nat.floor (x ^ (2 / 5 : ℝ)) with hVcdef
  have hU_le_x : (U : ℝ) ≤ x := by
    have h1 : x ^ (3 / 50 : ℝ) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact le_trans (Nat.floor_le (by positivity)) h1
  have hVc_le_x : (Vc : ℝ) ≤ x := by
    have h1 : x ^ (2 / 5 : ℝ) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact le_trans (Nat.floor_le (by positivity)) h1
  have hUV_le_x : ((U * Vc : ℕ) : ℝ) ≤ x := by
    have hUle : (U : ℝ) ≤ x ^ (3 / 50 : ℝ) := Nat.floor_le (by positivity)
    have hVle : (Vc : ℝ) ≤ x ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
    push_cast
    calc (U : ℝ) * (Vc : ℝ) ≤ x ^ (3 / 50 : ℝ) * x ^ (2 / 5 : ℝ) :=
          mul_le_mul hUle hVle (by positivity) (by positivity)
      _ = x ^ (23 / 50 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one _
  have hlog_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → Real.log (d : ℝ) ≤ L := fun d hd hdx =>
    Real.log_le_log (by exact_mod_cast hd) hdx
  have hω_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (d.primeFactors.card : ℝ) ≤ z / 2 := by
    intro d hd hdx
    have h1 := KcSatheTarget.card_primeFactors_le_log d (by omega)
    have h2 := hlog_le d hd hdx
    have h3 : 4 * L ≤ z := by
      have ha : L ^ (2 : ℝ) ≤ L ^ (A + 6) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hb : L ^ (2 : ℝ) = L * L := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hb] at ha; nlinarith
    linarith
  have htot : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (∀ p ∈ d.primeFactors, z < (p : ℝ)) →
      |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)| ≤ (4 * L / z) / (d : ℝ) := by
    intro d hd hdx hr
    have h1 := inv_totient_sub_inv_le z (by linarith) d hd hr (hω_le d hd hdx)
    have h2 := KcSatheTarget.card_primeFactors_le_log d (by omega)
    have h3 := hlog_le d hd hdx
    have h4 : 2 * (d.primeFactors.card : ℝ) / z ≤ 4 * L / z :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact le_trans h1 (div_le_div_of_nonneg_right h4 (by positivity))
  have hdx : ∀ d ∈ Finset.Icc 1 U, (d : ℝ) ≤ x := fun d hd =>
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hd).2) hU_le_x
  have hlx : ∀ l ∈ Finset.Icc 1 Vc, (l : ℝ) ≤ x := fun l hl =>
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hl).2) hVc_le_x
  have hH_U : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    have h1 := KcSatheTarget.sum_inv_Icc_le U
    have h2 : Real.log (U : ℝ) ≤ L := by
      by_cases hU0 : U = 0
      · rw [hU0]; simp; linarith
      · exact Real.log_le_log (by positivity) hU_le_x
    linarith
  have hH_Vc : ∑ l ∈ Finset.Icc 1 Vc, (1 : ℝ) / (l : ℝ) ≤ 2 * L := by
    have h1 := KcSatheTarget.sum_inv_Icc_le Vc
    have h2 : Real.log (Vc : ℝ) ≤ L := by
      by_cases hV0 : Vc = 0
      · rw [hV0]; simp; linarith
      · exact Real.log_le_log (by positivity) hVc_le_x
    linarith
  have hcoP : ∀ d, 1 ≤ d →
      (coP P d ↔ (∀ p ∈ d.primeFactors, z < (p : ℝ)) ∧ Nat.Coprime d N.natAbs) := by
    intro d hd
    rw [coP_P0_iff_pos (N := N.natAbs) (m := 1) (by linarith) hd h1N0, one_mul]
  have hRz_cop : ∀ d, 1 ≤ d →
      (if Nat.Coprime d N.natAbs then Rz z d else 0) = if coP P d then 1 else 0 := by
    intro d hd
    have hR := Rz_eq_one_iff z (show d ≠ 0 by omega)
    by_cases hc : coP P d
    · obtain ⟨hr, hcd⟩ := (hcoP d hd).mp hc
      rw [if_pos hcd, if_pos hc]
      exact hR.mpr fun p hp hpd => hr p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
    · rw [if_neg hc]
      by_cases hcd : Nat.Coprime d N.natAbs
      · rw [if_pos hcd]
        rcases Rz_eq_zero_or_one z d with h0 | h1
        · exact h0
        · exfalso; apply hc
          exact (hcoP d hd).mpr ⟨fun p hp => hR.mp h1 p (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp), hcd⟩
      · rw [if_neg hcd]
  have hnuz_cop : ∀ d, 1 ≤ d →
      (if Nat.Coprime d N.natAbs then nuz z d else 0) =
        if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro d hd
    unfold nuz
    have h := hRz_cop d hd
    by_cases hcd : Nat.Coprime d N.natAbs
    · rw [if_pos hcd] at h ⊢
      rw [h]
      split_ifs <;> simp
    · rw [if_neg hcd] at h ⊢
      by_cases hc : coP P d
      · exfalso; exact hcd ((hcoP d hd).mp hc).2
      · rw [if_neg hc]
  -- Step 1
  have hS1_diff :
      |(∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
          nuz z d / (d.totient : ℝ)) - TP P U| ≤ 8 * L ^ 2 / z := by
    rw [Finset.sum_filter]
    unfold TP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(if Nat.Coprime d N.natAbs then nuz z d / (d.totient : ℝ) else 0) -
          (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) / (d : ℝ)| ≤
          (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hite : (if Nat.Coprime d N.natAbs then nuz z d / (d.totient : ℝ) else 0) =
          (if Nat.Coprime d N.natAbs then nuz z d else 0) / (d.totient : ℝ) := by
        split_ifs <;> simp
      rw [hite, hnuz_cop d hd1]
      by_cases hco : coP P d
      · rw [if_pos hco]
        have hr := ((hcoP d hd1).mp hco).1
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by
          ring
        rw [heq, abs_mul]
        calc |(ArithmeticFunction.moebius d : ℝ)| *
              |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ 1 * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul hmu (htot d hd1 (hdx d hd) hr) (abs_nonneg _) zero_le_one
          _ = (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [if_neg hco, zero_div, zero_div, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 2 / z := by ring
  -- Step 2
  have hS2_diff :
      |(∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
          nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤ 8 * L ^ 3 / z := by
    rw [Finset.sum_filter]
    unfold TlP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(if Nat.Coprime d N.natAbs then nuz z d / (d.totient : ℝ) * Real.log (d : ℝ) else 0) -
          (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) * Real.log (d : ℝ) / (d : ℝ)| ≤
          (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlogdL := hlog_le d hd1 (hdx d hd)
      have hite :
          (if Nat.Coprime d N.natAbs then nuz z d / (d.totient : ℝ) * Real.log (d : ℝ) else 0) =
          (if Nat.Coprime d N.natAbs then nuz z d else 0) / (d.totient : ℝ) * Real.log (d : ℝ) := by
        split_ifs <;> simp
      rw [hite, hnuz_cop d hd1]
      by_cases hco : coP P d
      · rw [if_pos hco]
        have hr := ((hcoP d hd1).mp hco).1
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) * Real.log (d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
              (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hlogd0]
        calc |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
              |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ (1 * L) * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul (mul_le_mul hmu hlogdL hlogd0 zero_le_one)
                (htot d hd1 (hdx d hd) hr) (abs_nonneg _) (by positivity)
          _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [if_neg hco]; simp only [zero_div, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L ^ 2 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L ^ 2 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 3 / z := by ring
  -- Step 3
  set LamSum : ℝ := ∑ l ∈ Finset.Icc 1 Vc,
      (if coP P l then ArithmeticFunction.vonMangoldt l else 0) / (l : ℝ) with hLamSum
  have hLamSum_bounds : 0 ≤ LamSum ∧ LamSum ≤ 2 * L ^ 2 := by
    constructor
    · apply Finset.sum_nonneg; intro l _
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      · simp
    · calc LamSum ≤ ∑ l ∈ Finset.Icc 1 Vc, L * ((1 : ℝ) / (l : ℝ)) := by
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
            split_ifs
            · have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := l)
              have hlogl := hlog_le l hl1 (hlx l hl)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (le_trans hΛ hlogl) (Nat.cast_nonneg _)
            · rw [zero_div]; positivity
        _ = L * ∑ l ∈ Finset.Icc 1 Vc, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_left hH_Vc hL0.le
        _ = 2 * L ^ 2 := by ring
  have hS3_diff :
      |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
          if Nat.Coprime (d * l) N.natAbs then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ)
          else 0) - LamSum * TP P U| ≤ 16 * L ^ 4 / z := by
    have hprod_eq : LamSum * TP P U = ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
        (if coP P (d * l) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
        else 0) := by
      unfold TP
      rw [hLamSum, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
      have hco_mul : coP P (d * l) ↔ coP P d ∧ coP P l := by
        unfold coP
        rw [Nat.primeFactors_mul (by omega) (by omega)]
        simp only [Finset.mem_union]
        exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
          fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
      by_cases hdP : coP P d <;> by_cases hlP : coP P l
      · have hdl : coP P (d * l) := hco_mul.mpr ⟨hdP, hlP⟩
        rw [if_pos hdP, if_pos hlP, if_pos hdl]
        push_cast; ring
      · have hdl : ¬ coP P (d * l) := fun h => hlP (hco_mul.mp h).2
        rw [if_neg hlP, if_neg hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [if_neg hdP, if_neg hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [if_neg hdP, if_neg hdl]; simp
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 Vc,
            if Nat.Coprime (d * l) N.natAbs then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
                ((d * l).totient : ℝ)
            else 0) -
          (∑ l ∈ Finset.Icc 1 Vc,
            if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                ((d * l : ℕ) : ℝ)
            else 0)| ≤ (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hinner : ∀ l ∈ Finset.Icc 1 Vc,
          |(if Nat.Coprime (d * l) N.natAbs then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
                ((d * l).totient : ℝ)
            else 0) -
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                ((d * l : ℕ) : ℝ)
            else 0)| ≤ (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
        intro l hl
        obtain ⟨hl1, hlVc⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlx : ((d * l : ℕ) : ℝ) ≤ x :=
          le_trans (by exact_mod_cast Nat.mul_le_mul hdU hlVc) hUV_le_x
        have hite : (if Nat.Coprime (d * l) N.natAbs then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
                ((d * l).totient : ℝ)
            else 0) =
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              (if Nat.Coprime (d * l) N.natAbs then Rz z (d * l) else 0) /
              ((d * l).totient : ℝ) := by
          split_ifs <;> simp
        rw [hite, hRz_cop (d * l) hdl1]
        by_cases hco : coP P (d * l)
        · rw [if_pos hco, if_pos hco, mul_one]
          have hr := ((hcoP (d * l) hdl1).mp hco).1
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log (hlog_le l hl1 (hlx l hl))
          have heq : (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                (Nat.totient (d * l) : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                ((d * l : ℕ) : ℝ) =
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                (1 / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg hΛ0]
          calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt l *
                |(1 : ℝ) / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)|
              ≤ (1 * L) * ((4 * L / z) / ((d * l : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul hmu hΛL hΛ0 zero_le_one)
                  (htot (d * l) hdl1 hdlx hr) (abs_nonneg _) (by positivity)
            _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
                push_cast; ring
        · rw [if_neg hco, if_neg hco]; simp only [mul_zero, zero_div, sub_zero, abs_zero]
          positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 Vc,
            ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / (l : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) *
              ∑ l ∈ Finset.Icc 1 Vc, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH_Vc (by positivity)
        _ = (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (8 * L ^ 3 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (8 * L ^ 3 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 16 * L ^ 4 / z := by ring
  -- Step 4: the core estimate
  set σ : ℝ := 1 / (4 * L ^ ζ) with hσdef
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt1 : σ < 1 := by
    rw [hσdef, div_lt_one (by positivity)]; linarith
  set V : ℕ := Nat.floor (Real.sqrt (U : ℝ)) with hVdef
  have hVV : V * V ≤ U := by
    have h1 : ((V * V : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast
      have hle : (V : ℝ) ≤ Real.sqrt (U : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      calc (V : ℝ) * (V : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
            mul_le_mul hle hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = (U : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hV_ge : x ^ (1 / 50 : ℝ) ≤ (V : ℝ) := by
    have hxlam_ge : (4 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have h1 : 2 ≤ L * (1 / 100) := by linarith
      have h2 := Real.add_one_le_exp (L * (1 / 100) / 2)
      have h3 : (L * (1 / 100) / 2 + 1) ^ 2 ≤ Real.exp (L * (1 / 100)) := by
        calc (L * (1 / 100) / 2 + 1) ^ 2 ≤ (Real.exp (L * (1 / 100) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
          _ = Real.exp (L * (1 / 100)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith
    have hU_ge : x ^ (3 / 50 : ℝ) / 2 ≤ (U : ℝ) := by
      have h1 : x ^ (3 / 50 : ℝ) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ x ^ (3 / 50 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 : ℝ) / 100 ≤ 3 / 50 by norm_num)
        linarith
      linarith
    have hsqrt_ge : 2 * x ^ (1 / 50 : ℝ) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hpow : (2 * x ^ (1 / 50 : ℝ)) ^ 2 = 4 * x ^ (1 / 25 : ℝ) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast (x ^ (1 / 50 : ℝ)), ← Real.rpow_mul hxpos.le]
        norm_num
      rw [hpow]
      have hstep : 4 * x ^ (1 / 25 : ℝ) ≤ x ^ (1 / 100 : ℝ) * x ^ (1 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_right hxlam_ge (by positivity)
      have hstep2 : x ^ (1 / 100 : ℝ) * x ^ (1 / 25 : ℝ) = x ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hstep3 : 2 * x ^ (1 / 20 : ℝ) ≤ x ^ (3 / 50 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ x ^ (1 / 100 : ℝ) by linarith)
          (show 0 ≤ x ^ (1 / 20 : ℝ) by positivity)
        rw [← Real.rpow_add hxpos] at hmul
        convert hmul using 2; norm_num
      linarith
    have hVlt := Nat.sub_one_lt_floor (Real.sqrt (U : ℝ))
    have h1le : (1 : ℝ) ≤ x ^ (1 / 50 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ (V : ℝ) := le_trans (Real.one_le_rpow hx1 (by norm_num)) hV_ge
    exact_mod_cast h1
  obtain ⟨hTP, hTlP⟩ := hcore P σ hσ_pos hσ_lt1 U V hV1 hVV
  have hPiP_le : PiP P (1 - σ) ≤ C1' * L ^ 3 :=
    PiP_P0_bound_real hC1 hPiPb hζ0 hζ1 hL1 hz4 hLz2 h4L hN1 hNx
  have hV_decay : (V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ) ≤ 2 * L ^ (-(A + 7)) := by
    have h1 : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ (x ^ (1 / 50 : ℝ)) ^ (-(1 : ℝ) / 40) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by norm_num)
      have hb : (x ^ (1 / 50 : ℝ)) ^ (-(1 : ℝ) / 40) = (Real.exp ((1 / 2000) * L))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1; rw [← hLdef]; ring
      rw [hb] at ha
      have hc := hLv L hL_Lv
      rw [Real.rpow_one] at hc
      have hd : (Real.exp ((1 / 2000) * L))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    have h2 : (V : ℝ) ^ (-σ) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-σ) ≤ (x ^ (1 / 50 : ℝ)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by linarith)
      have hb : (x ^ (1 / 50 : ℝ)) ^ (-σ) = (Real.exp ((1 / 200) * L ^ (1 - ζ)))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1
        rw [← hLdef, hσdef]
        have hLpow : L * (L ^ ζ)⁻¹ = L ^ (1 - ζ) := by
          rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
        calc L * (1 / 50 * -(1 / (4 * L ^ ζ))) = -((1 / 200) * (L * (L ^ ζ)⁻¹)) := by ring
          _ = -((1 / 200) * L ^ (1 - ζ)) := by rw [hLpow]
      rw [hb] at ha
      have hc := hLs L hL_Ls
      have hd : (Real.exp ((1 / 200) * L ^ (1 - ζ)))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    linarith
  have hTP_le : |TP P U| ≤ 2 * Kc * C1' * L ^ (-(A + 4)) := by
    have h1 : Kc * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) * PiP P (1 - σ) ≤
        Kc * (2 * L ^ (-(A + 7))) * (C1' * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left hV_decay (by linarith)
    have h2 : Kc * (2 * L ^ (-(A + 7))) * (C1' * L ^ 3) = 2 * Kc * C1' * L ^ (-(A + 4)) := by
      rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast]
      calc Kc * (2 * L ^ (-(A + 7))) * (C1' * L ^ (3 : ℝ))
          = 2 * Kc * C1' * (L ^ (-(A + 7)) * L ^ (3 : ℝ)) := by ring
        _ = 2 * Kc * C1' * L ^ (-(A + 4)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  have hTlP_le : |TlP P U + PiP P 1| ≤ 4 * Kc * C1' * L ^ (-(A + 3)) := by
    have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
      have h2 : Real.log (U : ℝ) ≤ L := by
        by_cases hU0 : U = 0
        · rw [hU0]; simp; linarith
        · exact Real.log_le_log (by positivity) hU_le_x
      linarith
    have h1 : Kc * (1 + Real.log (U : ℝ)) * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) *
          PiP P (1 - σ) ≤
        Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1' * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      apply mul_le_mul _ hV_decay (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlogU (by linarith)
    have h2 : Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1' * L ^ 3) =
        4 * Kc * C1' * L ^ (-(A + 3)) := by
      have hL4 : L * L ^ 3 = L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1' * L ^ 3)
          = 4 * Kc * C1' * (L ^ (-(A + 7)) * (L * L ^ 3)) := by ring
        _ = 4 * Kc * C1' * (L ^ (-(A + 7)) * L ^ (4 : ℝ)) := by rw [hL4]
        _ = 4 * Kc * C1' * L ^ (-(A + 3)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  -- Step 5: assemble `BpX - PiP P 1`
  set y : ℝ := Real.log (n : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.log_nonneg (by exact_mod_cast hn1)
  have hyL : y ≤ L := Real.log_le_log (by exact_mod_cast hn1) hnx
  have hBp_split : BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - PiP P 1 =
      y * ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
          nuz z d / (d.totient : ℝ)) - TP P U) -
      ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
          nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U) -
      ((∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
        if Nat.Coprime (d * l) N.natAbs then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
            ((d * l).totient : ℝ)
        else 0) - LamSum * TP P U) +
      (y - LamSum) * TP P U - (TlP P U + PiP P 1) := by
    unfold BpX
    have hlin :
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
          nuz z d / (d.totient : ℝ) * (Real.log (n : ℝ) - Real.log (d : ℝ))) =
        y * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
          nuz z d / (d.totient : ℝ)) -
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
          nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; rw [hydef]; ring
    rw [hlin]; ring
  have hL_pow_le : ∀ k : ℕ, (k : ℝ) ≤ 6 → L ^ k / z ≤ L ^ (-A) := by
    intro k hk
    have h1 : L ^ (A + (k : ℝ)) ≤ z :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
    rw [div_le_iff₀ (by linarith)]
    have h2 : L ^ k = L ^ (-A) * L ^ (A + (k : ℝ)) := by
      rw [← Real.rpow_add hL0, show -A + (A + (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
  have hBp_err :
      |BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - PiP P 1| ≤
        (64 * Kc * C1' + 100) * L ^ (-A) := by
    rw [hBp_split]
    have ha1 : |y * ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
        nuz z d / (d.totient : ℝ)) - TP P U)| ≤ 8 * L ^ (-A) := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |(∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
              nuz z d / (d.totient : ℝ)) - TP P U|
          ≤ L * (8 * L ^ 2 / z) := mul_le_mul hyL hS1_diff (abs_nonneg _) hL0.le
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha2 : |(∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N.natAbs),
        nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤ 8 * L ^ (-A) := by
      calc _ ≤ 8 * L ^ 3 / z := hS2_diff
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha3 : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
          if Nat.Coprime (d * l) N.natAbs then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ)
          else 0) - LamSum * TP P U| ≤ 16 * L ^ (-A) := by
      calc _ ≤ 16 * L ^ 4 / z := hS3_diff
        _ = 16 * (L ^ 4 / z) := by ring
        _ ≤ 16 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 4 (by norm_num)) (by norm_num)
    have ha4 : |(y - LamSum) * TP P U| ≤ 6 * Kc * C1' * L ^ (-A) := by
      rw [abs_mul]
      have hyLam : |y - LamSum| ≤ 3 * L ^ 2 := by
        rw [abs_le]
        have hLL : L ≤ L ^ 2 := by nlinarith
        constructor <;> linarith [hLamSum_bounds.1, hLamSum_bounds.2]
      calc |y - LamSum| * |TP P U|
          ≤ (3 * L ^ 2) * (2 * Kc * C1' * L ^ (-(A + 4))) :=
            mul_le_mul hyLam hTP_le (abs_nonneg _) (by positivity)
        _ = 6 * Kc * C1' * (L ^ 2 * L ^ (-(A + 4))) := by ring
        _ ≤ 6 * Kc * C1' * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have ha5 : |TlP P U + PiP P 1| ≤ 4 * Kc * C1' * L ^ (-A) := by
      calc |TlP P U + PiP P 1| ≤ 4 * Kc * C1' * L ^ (-(A + 3)) := hTlP_le
        _ ≤ 4 * Kc * C1' * L ^ (-A) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have htri : ∀ a1 a2 a3 a4 a5 : ℝ, |a1 - a2 - a3 + a4 - a5| ≤
        |a1| + |a2| + |a3| + |a4| + |a5| := by
      intro a1 a2 a3 a4 a5
      calc |a1 - a2 - a3 + a4 - a5| ≤ |a1 - a2 - a3 + a4| + |a5| := abs_sub _ _
        _ ≤ |a1 - a2 - a3| + |a4| + |a5| := by linarith [abs_add_le (a1 - a2 - a3) a4]
        _ ≤ |a1 - a2| + |a3| + |a4| + |a5| := by linarith [abs_sub (a1 - a2) a3]
        _ ≤ |a1| + |a2| + |a3| + |a4| + |a5| := by linarith [abs_sub a1 a2]
    have hLneg0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le _
    have hsum5 : 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1' * L ^ (-A) +
        4 * Kc * C1' * L ^ (-A) ≤ (64 * Kc * C1' + 100) * L ^ (-A) := by
      have hcoef : (32 + 10 * Kc * C1') ≤ (64 * Kc * C1' + 100) := by
        have : 0 ≤ Kc * C1' := by positivity
        linarith
      calc 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1' * L ^ (-A) +
            4 * Kc * C1' * L ^ (-A)
          = (32 + 10 * Kc * C1') * L ^ (-A) := by ring
        _ ≤ (64 * Kc * C1' + 100) * L ^ (-A) := mul_le_mul_of_nonneg_right hcoef hLneg0
    exact le_trans (htri _ _ _ _ _)
      (le_trans (add_le_add (add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4) ha5) hsum5)
  -- Step 6: `|VaZ z N a * PiP P 1 - Sa N a| <= 2916 * exp 12 * L^(-A)`
  have hEuler_err : |VaZ z N a * PiP P 1 - Sa N a| ≤ 2916 * Real.exp 12 * L ^ (-A) := by
    have hprod_id := VaZ_mul_PiP_eq (by linarith) hN hNe ha1 hcop hapf
    have hSa_eq : Sa N a = 2 * KcSatheTarget.C2 *
        ((∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ a.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      unfold Sa Ser
      rw [Finset.prod_filter, Finset.prod_filter, C2_eq_tprod]
      unfold tC
      ring
    set rN := ∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    set ra := ∏ p ∈ a.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    have hrN_nn : 0 ≤ rN := Finset.prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      apply div_nonneg <;> linarith
    have hra_nn : 0 ≤ ra := Finset.prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      apply div_nonneg <;> linarith
    have hrN_le : rN ≤ Real.exp 6 * (3 * L) ^ 3 := by
      refine (rho_prod_le_of_le N.natAbs hN1 hNx hx3).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3)
        (Real.exp_pos _).le
    have hra_le : ra ≤ Real.exp 6 * (3 * L) ^ 3 := by
      refine (rho_prod_le_of_le a ha1 hax hx3).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3)
        (Real.exp_pos _).le
    have htC_err :
        |∏ p ∈ (P0 z N.natAbs a).filter (fun p => 2 < p), tC p - KcSatheTarget.C2| ≤ 2 / z := by
      have h1 := prod_tC_sub_C2_le z (by linarith) N.natAbs a (Nat.mul_ne_zero (by omega) hN0)
      have hfl : z - 1 < (Nat.floor z : ℝ) := Nat.sub_one_lt_floor z
      have hinv : 1 / ((Nat.floor z : ℝ) - 1) ≤ 2 / z := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact h1.trans hinv
    have hdiff : VaZ z N a * PiP P 1 - Sa N a =
        2 * (∏ p ∈ (P0 z N.natAbs a).filter (fun p => 2 < p), tC p - KcSatheTarget.C2) *
          (rN * ra) := by
      rw [hprod_id, hSa_eq]; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (mul_nonneg hrN_nn hra_nn)]
    have hprod_r : rN * ra ≤ 729 * Real.exp 12 * L ^ 6 := by
      calc rN * ra ≤ (Real.exp 6 * (3 * L) ^ 3) * (Real.exp 6 * (3 * L) ^ 3) :=
            mul_le_mul hrN_le hra_le hra_nn (by positivity)
        _ = 729 * (Real.exp 6 * Real.exp 6) * L ^ 6 := by ring
        _ = 729 * Real.exp 12 * L ^ 6 := by rw [← Real.exp_add]; norm_num
    calc 2 * |∏ p ∈ (P0 z N.natAbs a).filter (fun p => 2 < p), tC p - KcSatheTarget.C2| *
          (rN * ra)
        ≤ 2 * (2 / z) * (729 * Real.exp 12 * L ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htC_err (by norm_num)) hprod_r
            (mul_nonneg hrN_nn hra_nn) (by positivity)
      _ = 2916 * Real.exp 12 * (L ^ 6 / z) := by ring
      _ ≤ 2916 * Real.exp 12 * L ^ (-A) :=
          mul_le_mul_of_nonneg_left (hL_pow_le 6 le_rfl) (by positivity)
  -- Final triangle inequality
  have hVa := VaZ_bounds z N a
  have hsplit_fin : VaZ z N a * BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - Sa N a =
      VaZ z N a * (BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - PiP P 1) +
        (VaZ z N a * PiP P 1 - Sa N a) := by ring
  rw [hsplit_fin]
  have hterm1 : |VaZ z N a * (BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - PiP P 1)| ≤
      (64 * Kc * C1' + 100) * L ^ (-A) := by
    rw [abs_mul, abs_of_nonneg hVa.1]
    calc VaZ z N a * |BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - PiP P 1|
        ≤ 1 * ((64 * Kc * C1' + 100) * L ^ (-A)) :=
          mul_le_mul hVa.2 hBp_err (abs_nonneg _) zero_le_one
      _ = (64 * Kc * C1' + 100) * L ^ (-A) := one_mul _
  calc |VaZ z N a * (BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - PiP P 1) +
          (VaZ z N a * PiP P 1 - Sa N a)|
      ≤ |VaZ z N a * (BpX z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) N n - PiP P 1)| +
          |VaZ z N a * PiP P 1 - Sa N a| := abs_add_le _ _
    _ ≤ (64 * Kc * C1' + 100) * L ^ (-A) + 2916 * Real.exp 12 * L ^ (-A) := by
        exact add_le_add hterm1 hEuler_err
    _ = Ctot * L ^ (-A) := by dsimp only [Ctot]; ring

end

end KcShift148.TypeI
