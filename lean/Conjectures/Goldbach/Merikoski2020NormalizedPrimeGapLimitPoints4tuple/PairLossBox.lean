import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.PairMain

open Finset BigOperators

namespace Merikoski4

/-!
Geometric box partition (`geomIntervals`) and unified GRH prime-product box upper bound
(`sum_selberg_wPair_prime_box_upper`) for `T_loss` (`r = 4` and `r = 5`).
-/

/-- No prime number can equal `X^(11/50)`. -/
lemma rpow_11_50_lt_of_le_prime {X p : ℕ} (hp : p.Prime) (h : (X : ℝ) ^ ((11 : ℝ) / 50) ≤ (p : ℝ)) :
    (X : ℝ) ^ ((11 : ℝ) / 50) < (p : ℝ) := by
  refine lt_of_le_of_ne h ?_
  intro heq
  have hXpos : 0 < X := by
    by_contra h0
    have hX0 : X = 0 := by omega
    subst hX0; simp [Real.zero_rpow (by norm_num : ((11 : ℝ) / 50) ≠ 0)] at heq
    have hp0 : p = 0 := by exact_mod_cast heq.symm
    have := hp.pos; omega
  have hpowR : (X : ℝ) ^ (11 : ℕ) = (p : ℝ) ^ (50 : ℕ) := by
    have h1 := congrArg (fun x : ℝ => x ^ (50 : ℕ)) heq
    rw [← Real.rpow_natCast ((X : ℝ) ^ ((11 : ℝ) / 50)) 50,
        ← Real.rpow_mul (Nat.cast_nonneg X),
        show ((11 : ℝ) / 50) * (50 : ℕ) = (11 : ℕ) by push_cast; ring,
        Real.rpow_natCast] at h1
    exact h1
  have hpowN : X ^ 11 = p ^ 50 := by exact_mod_cast hpowR
  have hfac := congrArg (fun n : ℕ => n.factorization p) hpowN
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hfac
  omega

/-! ### Disjoint `1.012`-geometric partition of `Finset.Ioc A B` -/

noncomputable def geomGrid (A k : ℕ) : ℕ :=
  Nat.floor ((A : ℝ) * ((101 : ℝ) / 100) ^ k)

lemma geomGrid_zero (A : ℕ) : geomGrid A 0 = A := by
  unfold geomGrid; simp

private lemma floor_lt_floor_mul_101 {x : ℝ} (hx : (1000 : ℝ) ≤ x) :
    Nat.floor x < Nat.floor (x * ((101 : ℝ) / 100)) := by
  by_contra hle
  push Not at hle
  have h1 : (Nat.floor (x * ((101 : ℝ) / 100)) : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hle
  have h2 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
  have h3 : x * ((101 : ℝ) / 100) < (Nat.floor (x * ((101 : ℝ) / 100)) : ℝ) + 1 :=
    Nat.lt_floor_add_one (x * ((101 : ℝ) / 100))
  linarith only [hx, h1, h2, h3]

lemma geomGrid_strictMono {A : ℕ} (hA : 1000 ≤ A) : StrictMono (geomGrid A) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold geomGrid
  have hA1000 : (1000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hpow1 : (1 : ℝ) ≤ ((101 : ℝ) / 100) ^ k := one_le_pow₀ (by norm_num)
  have hge : (1000 : ℝ) ≤ (A : ℝ) * ((101 : ℝ) / 100) ^ k := by
    simpa [mul_one] using mul_le_mul hA1000 hpow1 (by norm_num) (by linarith)
  rw [pow_succ, ← mul_assoc]
  exact floor_lt_floor_mul_101 hge

lemma geomGrid_succ_ratio {A : ℕ} (hA : 1000 ≤ A) (k : ℕ) :
    (geomGrid A (k + 1) : ℝ) ≤ (1012 / 1000 : ℝ) * (geomGrid A k : ℝ) := by
  have hA1000 : (1000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hpow1 : (1 : ℝ) ≤ ((101 : ℝ) / 100) ^ k := one_le_pow₀ (by norm_num)
  have hgk_ge : (1000 : ℝ) ≤ (geomGrid A k : ℝ) := by
    have : A ≤ geomGrid A k := le_trans (le_of_eq (geomGrid_zero A).symm) ((geomGrid_strictMono hA).monotone (Nat.zero_le k))
    exact_mod_cast hA.trans this
  have hlt : (A : ℝ) * ((101 : ℝ) / 100) ^ k < (geomGrid A k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfl : (geomGrid A (k + 1) : ℝ) ≤ (A : ℝ) * ((101 : ℝ) / 100) ^ (k + 1) :=
    Nat.floor_le (by positivity)
  rw [pow_succ] at hfl
  nlinarith

noncomputable def geomSteps (A B : ℕ) : ℕ :=
  Nat.ceil (Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100)) + 1

lemma geomGrid_ge_B {A B : ℕ} (hA : 1000 ≤ A) (hAB : A ≤ B) :
    B ≤ geomGrid A (geomSteps A B) := by
  unfold geomGrid geomSteps
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hBgeA : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hlog_step : 0 < Real.log ((101 : ℝ) / 100) := Real.log_pos (by norm_num)
  set M := Nat.ceil (Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100)) + 1
  have hM_ge : Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100) ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil (Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100))
    dsimp only [M]; push_cast; linarith
  have hlog_le : Real.log ((B : ℝ) / (A : ℝ)) ≤ (M : ℝ) * Real.log ((101 : ℝ) / 100) :=
    (div_le_iff₀ hlog_step).mp hM_ge
  have hexp_le : (B : ℝ) / (A : ℝ) ≤ ((101 : ℝ) / 100) ^ M := by
    have h1 := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos (lt_of_lt_of_le hApos hBgeA) hApos),
        ← Real.log_pow, Real.exp_log (by positivity)] at h1
    exact h1
  have hmul : (B : ℝ) ≤ (A : ℝ) * ((101 : ℝ) / 100) ^ M := by
    have := mul_le_mul_of_nonneg_left hexp_le hApos.le
    rwa [mul_div_cancel₀ _ hApos.ne'] at this
  exact Nat.le_floor hmul

lemma geomSteps_le {A B : ℕ} (hA : 1000 ≤ A) (hAB : A ≤ B) :
    (geomSteps A B : ℝ) ≤ 102 * Real.log (B : ℝ) + 2 := by
  unfold geomSteps
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have hlog_step : (1 / 102 : ℝ) ≤ Real.log ((101 : ℝ) / 100) := by
    have h1 := Real.add_one_le_exp (-(1 / 102 : ℝ))
    have hinv : 1 - 1 / 102 ≤ (Real.exp (1 / 102 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
    have hm := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (1 / 102 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_pos (1 / 102 : ℝ)).ne'] at hm
    have hexp_le : Real.exp (1 / 102 : ℝ) ≤ (101 : ℝ) / 100 := by linarith
    have h2 := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h2
  have hlog_BA : Real.log ((B : ℝ) / (A : ℝ)) ≤ Real.log (B : ℝ) := by
    rw [Real.log_div hBpos.ne' hApos.ne']; linarith [Real.log_nonneg hA1]
  have hlog_BA_nn : 0 ≤ Real.log ((B : ℝ) / (A : ℝ)) :=
    Real.log_nonneg ((one_le_div hApos).mpr (by exact_mod_cast hAB))
  have hdiv : Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100) ≤ 102 * Real.log (B : ℝ) := by
    calc Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100)
        ≤ Real.log (B : ℝ) / (1 / 102 : ℝ) := div_le_div₀ (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (B : ℝ) by exact_mod_cast (show 1 ≤ B by omega)])) hlog_BA (by norm_num) hlog_step
      _ = 102 * Real.log (B : ℝ) := by ring
  have hceil : (Nat.ceil (Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100)) : ℝ) <
      Real.log ((B : ℝ) / (A : ℝ)) / Real.log ((101 : ℝ) / 100) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog_BA_nn (by linarith))
  push_cast; linarith

/-- Disjoint `1.012`-geometric subintervals `(u, v]` partitioning `Finset.Ioc A B`. -/
noncomputable def geomIntervals (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (geomSteps A B)).filter (fun k => geomGrid A k < B)).image
    (fun k => (geomGrid A k, min B (geomGrid A (k + 1))))

lemma geomIntervals_spec {A B : ℕ} (hA : 1000 ≤ A) (hAB : A ≤ B) :
    ((geomIntervals A B).card : ℝ) ≤ 102 * Real.log (B : ℝ) + 2 ∧
    (∀ iv ∈ geomIntervals A B, A ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ B ∧ (iv.2 : ℝ) ≤ (1012 / 1000 : ℝ) * (iv.1 : ℝ)) ∧
    (∀ f : ℕ → ℝ, (∑ iv ∈ geomIntervals A B, ∑ p ∈ Finset.Ioc iv.1 iv.2, f p) = ∑ p ∈ Finset.Ioc A B, f p) := by
  have hmono := geomGrid_strictMono hA
  set idx := (Finset.range (geomSteps A B)).filter (fun k => geomGrid A k < B)
  let mk : ℕ → ℕ × ℕ := fun k => (geomGrid A k, min B (geomGrid A (k + 1)))
  have hmk_inj : Set.InjOn mk (idx : Set ℕ) := fun k1 _ k2 _ heq =>
    hmono.injective (congrArg Prod.fst heq)
  refine ⟨?_, ?_, ?_⟩
  · have hc : (geomIntervals A B).card ≤ geomSteps A B := by
      unfold geomIntervals
      exact (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))
    exact (by exact_mod_cast hc : ((geomIntervals A B).card : ℝ) ≤ (geomSteps A B : ℝ)).trans (geomSteps_le hA hAB)
  · intro iv hiv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hiv
    have hkB : geomGrid A k < B := (Finset.mem_filter.mp hk).2
    refine ⟨le_trans (le_of_eq (geomGrid_zero A).symm) (hmono.monotone (Nat.zero_le k)),
      lt_min hkB (hmono (Nat.lt_succ_self k)), min_le_left _ _, ?_⟩
    exact (by exact_mod_cast min_le_right B (geomGrid A (k + 1)) : ((min B (geomGrid A (k + 1)) : ℕ) : ℝ) ≤ (geomGrid A (k + 1) : ℝ)).trans
      (geomGrid_succ_ratio hA k)
  · intro f
    unfold geomIntervals
    rw [Finset.sum_image hmk_inj]
    have hdisj : (idx : Set ℕ).PairwiseDisjoint (fun k => Finset.Ioc (geomGrid A k) (min B (geomGrid A (k + 1)))) := by
      intro k1 _ k2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_Ioc.mp hp1 with ⟨h1l, h1r⟩
      rcases Finset.mem_Ioc.mp hp2 with ⟨h2l, h2r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : geomGrid A (k1 + 1) ≤ geomGrid A k2 := hmono.monotone (by omega)
        have : p ≤ geomGrid A (k1 + 1) := h1r.trans (min_le_right _ _)
        omega
      · have hle : geomGrid A (k2 + 1) ≤ geomGrid A k1 := hmono.monotone (by omega)
        have : p ≤ geomGrid A (k2 + 1) := h2r.trans (min_le_right _ _)
        omega
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_biUnion, Finset.mem_Ioc, idx, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k, ⟨_, _⟩, hpl, hpr⟩
      have hAk : A ≤ geomGrid A k := le_trans (le_of_eq (geomGrid_zero A).symm) (hmono.monotone (Nat.zero_le k))
      exact ⟨lt_of_le_of_lt hAk hpl, hpr.trans (min_le_left _ _)⟩
    · rintro ⟨hpA, hpB⟩
      have hgeM : p ≤ geomGrid A (geomSteps A B) := hpB.trans (geomGrid_ge_B hA hAB)
      -- Pick the largest `k < geomSteps A B` with `geomGrid A k < p`
      set S := (Finset.range (geomSteps A B)).filter (fun k => geomGrid A k < p)
      have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold geomSteps; omega), by rwa [geomGrid_zero]⟩
      set k := S.max' ⟨0, h0⟩
      have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0⟩
      obtain ⟨hk_lt, hgk_lt⟩ := Finset.mem_filter.mp hkS
      have hk_lt_nat : k < geomSteps A B := Finset.mem_range.mp hk_lt
      have hgk1_ge : p ≤ geomGrid A (k + 1) := by
        by_cases hlast : k + 1 < geomSteps A B
        · by_contra hlt; push Not at hlt
          have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, hlt⟩
          have hle := Finset.le_max' S (k + 1) hmem
          omega
        · have heq : k + 1 = geomSteps A B := by omega
          rw [heq]; exact hgeM
      exact ⟨k, ⟨hk_lt_nat, lt_of_lt_of_le hgk_lt hpB⟩, hgk_lt, le_min hpB hgk1_ge⟩

/-! ### Unified GRH prime-product box upper bound -/

private lemma sum_inv_totient_lcm_CoordSqf_le_box {W' R0 D : ℕ}
    (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hR0 : 1 ≤ R0) (hD : 4 ≤ D)
    (hW_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
    (hlog_small : Real.log (R0 : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2) :
    (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / ((Nat.lcm a1 a2).totient : ℝ)) ≤
      8 * (Real.log (R0 : ℝ) + 1) ^ 3 := by
  have hS1 : (∑ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x.totient : ℝ)) ≤ 2 * (Real.log (R0 : ℝ) + 1) := by
    have hpt : ∀ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x.totient : ℝ) ≤ 2 * ((1 : ℝ) / (x : ℝ)) := fun x hx => by
      obtain ⟨hx1, hxR, _, hcopx⟩ := TZPS.mem_CoordSqf_iff.mp hx
      have hrough : ∀ p ∈ x.primeFactors, D < p := fun p hp => by
        by_contra hle
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hcopx.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hW_lo p (Nat.prime_of_mem_primeFactors hp) (by omega)))
      have h1 := self_div_totient_le_exp hx1 hxR (by omega : 2 ≤ D) hrough
      have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have ha := Real.add_one_le_exp (-(1 / 2 : ℝ))
        have heinv : 1 / 2 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
        have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / 2 : ℝ)).le
        rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hm; linarith
      have hrat : (x : ℝ) / (x.totient : ℝ) ≤ 2 := h1.trans ((Real.exp_le_exp.mpr hlog_small).trans hexp2)
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      have hphi_pos : (0 : ℝ) < (x.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hx1
      rw [mul_one_div, div_le_div_iff₀ hphi_pos hx_pos, one_mul]
      exact (div_le_iff₀ hphi_pos).mp hrat
    have hsub : TZPS.CoordSqf R0 W' ⊆ Finset.Icc 1 R0 := fun x hx => by
      obtain ⟨h1, h2, _, _⟩ := TZPS.mem_CoordSqf_iff.mp hx; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    calc (∑ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x.totient : ℝ))
        ≤ ∑ x ∈ TZPS.CoordSqf R0 W', 2 * ((1 : ℝ) / (x : ℝ)) := Finset.sum_le_sum hpt
      _ = 2 * ∑ x ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (x : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ x ∈ Finset.Icc 1 R0, (1 : ℝ) / (x : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * (Real.log (R0 : ℝ) + 1) := mul_le_mul_of_nonneg_left (harmonic_le_log_add_one hR0) (by norm_num)
  have hexp : ∀ a1 ∈ TZPS.CoordSqf R0 W', ∀ a2 ∈ TZPS.CoordSqf R0 W',
      (1 : ℝ) / ((Nat.lcm a1 a2).totient : ℝ) =
        ∑ g ∈ TZPS.CoordSqf R0 W', if g ∣ a1 ∧ g ∣ a2 then
          (TZPS.totient2 g : ℝ) / (((a1.totient : ℝ) * (a2.totient : ℝ))) else 0 := fun a1 ha1 a2 ha2 => by
    have h1 := TZPS.mem_CoordSqf_iff.mp ha1
    have h2 := TZPS.mem_CoordSqf_iff.mp ha2
    rw [← Finset.sum_filter, ← Finset.sum_div]
    have hfeq : (TZPS.CoordSqf R0 W').filter (fun g => g ∣ a1 ∧ g ∣ a2) = (Nat.gcd a1 a2).divisors := by
      ext g; simp only [Finset.mem_filter, TZPS.mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hgpos : 0 < Nat.gcd a1 a2 := Nat.gcd_pos_of_pos_left a2 h1.1
      constructor
      · rintro ⟨_, h1g, h2g⟩; exact ⟨⟨h1g, h2g⟩, hgpos.ne'⟩
      · rintro ⟨⟨h1g, h2g⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1g h1.1, (Nat.le_of_dvd h1.1 h1g).trans h1.2.1,
          TZPS.squarefree_of_dvd h1.2.2.1 h1g, h1.2.2.2.coprime_dvd_left h1g⟩, h1g, h2g⟩
    rw [hfeq]
    have hsqg : Squarefree (Nat.gcd a1 a2) := TZPS.squarefree_of_dvd h1.2.2.1 (Nat.gcd_dvd_left a1 a2)
    have hge3 : ∀ p ∈ (Nat.gcd a1 a2).primeFactors, 3 ≤ p := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpa1 : p ∣ a1 := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left a1 a2)
      have hne2 : p ≠ 2 := fun h => by
        subst h; exact Nat.prime_two.not_dvd_one (h1.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpa1 hW2)
      have := hpp.two_le; omega
    have hsum_t2 : (∑ g ∈ (Nat.gcd a1 a2).divisors, (TZPS.totient2 g : ℝ)) = ((Nat.gcd a1 a2).totient : ℝ) := by
      exact_mod_cast TZPS.sum_divisors_totient2 hsqg hge3
    rw [hsum_t2]
    have hgl : ((Nat.gcd a1 a2).totient : ℝ) * ((Nat.lcm a1 a2).totient : ℝ) = (a1.totient : ℝ) * (a2.totient : ℝ) := by
      set g := Nat.gcd a1 a2
      have hga : g ∣ a1 := Nat.gcd_dvd_left a1 a2
      have hgb : g ∣ a2 := Nat.gcd_dvd_right a1 a2
      have hca : Nat.Coprime g (a1 / g) := TZPS.coprime_div_of_squarefree h1.2.2.1 hga
      have hcb : Nat.Coprime g (a2 / g) := TZPS.coprime_div_of_squarefree h2.2.2.1 hgb
      have hab : Nat.Coprime (a1 / g) (a2 / g) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a2 h1.1)
      have hlcm : Nat.lcm a1 a2 = g * ((a1 / g) * (a2 / g)) := by
        have hm1 := Nat.gcd_mul_lcm a1 a2
        have hm2 : g * (g * ((a1 / g) * (a2 / g))) = a1 * a2 := by
          calc g * (g * ((a1 / g) * (a2 / g))) = (g * (a1 / g)) * (g * (a2 / g)) := by ring
            _ = a1 * a2 := by rw [Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
        exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left a2 h1.1) (hm1.trans hm2.symm)
      have hnat : g.totient * (Nat.lcm a1 a2).totient = a1.totient * a2.totient := by
        rw [hlcm, Nat.totient_mul (hca.mul_right hcb), Nat.totient_mul hab]
        have hta : a1.totient = g.totient * (a1 / g).totient := by conv_lhs => rw [← Nat.mul_div_cancel' hga]; exact Nat.totient_mul hca
        have htb : a2.totient = g.totient * (a2 / g).totient := by conv_lhs => rw [← Nat.mul_div_cancel' hgb]; exact Nat.totient_mul hcb
        rw [hta, htb]; ring
      exact_mod_cast hnat
    have ha1_ne : (a1.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h1.1).ne'
    have ha2_ne : (a2.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h2.1).ne'
    have hl_ne : ((Nat.lcm a1 a2).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1.2.2.1.ne_zero h2.2.2.1.ne_zero))).ne'
    field_simp [ha1_ne, ha2_ne, hl_ne]; linarith
  rw [Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a2 ha2 => hexp a1 ha1 a2 ha2]
  have hswap : (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', ∑ g ∈ TZPS.CoordSqf R0 W',
        if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0) =
      ∑ g ∈ TZPS.CoordSqf R0 W', (TZPS.totient2 g : ℝ) *
        (∑ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a), (1 : ℝ) / (a.totient : ℝ)) ^ 2 := by
    have h1 : (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', ∑ g ∈ TZPS.CoordSqf R0 W',
          if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0) =
        ∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ g ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
          if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    have hstep : (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
          if g ∣ a1 ∧ g ∣ a2 then (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) else 0) =
        ∑ a1 ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a),
          ∑ a2 ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a),
            (TZPS.totient2 g : ℝ) / ((a1.totient : ℝ) * (a2.totient : ℝ)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a1 _ => ?_
      by_cases hg1 : g ∣ a1
      · simp only [hg1, true_and, ↓reduceIte, ← Finset.sum_filter]
      · simp [hg1]
    rw [hstep]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => by ring
  rw [hswap]
  have hinner_le : ∀ g ∈ TZPS.CoordSqf R0 W',
      (∑ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a), (1 : ℝ) / (a.totient : ℝ)) ≤
        (1 / (g.totient : ℝ)) * ∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ) := fun g hg => by
    have hg' := TZPS.mem_CoordSqf_iff.mp hg
    have hpt : ∀ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a),
        (1 : ℝ) / (a.totient : ℝ) = (1 / (g.totient : ℝ)) * ((1 : ℝ) / ((a / g).totient : ℝ)) := fun a ha => by
      have ha' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp ha).1
      have hga := (Finset.mem_filter.mp ha).2
      have hcop := TZPS.coprime_div_of_squarefree ha'.2.2.1 hga
      have htot : (a.totient : ℝ) = (g.totient : ℝ) * ((a / g).totient : ℝ) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hga]
        exact_mod_cast Nat.totient_mul hcop
      rw [htot, one_div_mul_one_div]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : ((TZPS.CoordSqf R0 W').filter (fun a => g ∣ a)).image (fun a => a / g) ⊆ TZPS.CoordSqf R0 W' := by
      intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have ha' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp ha).1
      have hga := (Finset.mem_filter.mp ha).2
      have hdvd : a / g ∣ a := ⟨g, by rw [mul_comm, Nat.mul_div_cancel' hga]⟩
      exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha'.1 hga) hg'.1,
        (Nat.div_le_self _ _).trans ha'.2.1, TZPS.squarefree_of_dvd ha'.2.2.1 hdvd, ha'.2.2.2.coprime_dvd_left hdvd⟩
    have hinj : Set.InjOn (fun a : ℕ => a / g) (((TZPS.CoordSqf R0 W').filter (fun a => g ∣ a)) : Set ℕ) := by
      intro a1 ha1 a2 ha2 heq; dsimp only at heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2, heq]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun b : ℕ => (1 : ℝ) / (b.totient : ℝ)) fun _ _ _ => by positivity
    rwa [Finset.sum_image hinj] at hle
  have hS1_nn : 0 ≤ ∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum_le : (∑ g ∈ TZPS.CoordSqf R0 W', (TZPS.totient2 g : ℝ) *
        (∑ a ∈ (TZPS.CoordSqf R0 W').filter (fun a => g ∣ a), (1 : ℝ) / (a.totient : ℝ)) ^ 2) ≤
      (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 3 := by
    calc _ ≤ ∑ g ∈ TZPS.CoordSqf R0 W', (1 / (g.totient : ℝ)) * (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg' := TZPS.mem_CoordSqf_iff.mp hg
          have ht2_le : (TZPS.totient2 g : ℝ) ≤ (g.totient : ℝ) := by exact_mod_cast TZPS.totient2_le_totient hg'.2.2.1
          have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hinner_le g hg) 2
          rw [mul_pow, one_div_pow] at hsq
          have h1 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (TZPS.totient2 g))
          have hphi_pos : (0 : ℝ) < (g.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg'.1
          have hrat : (TZPS.totient2 g : ℝ) * (1 / (g.totient : ℝ) ^ 2) ≤ 1 / (g.totient : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hphi_pos) hphi_pos, one_mul, sq]
            exact mul_le_mul_of_nonneg_right ht2_le hphi_pos.le
          have h2 := mul_le_mul_of_nonneg_right hrat (sq_nonneg (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)))
          linarith only [h1, h2,
            show (TZPS.totient2 g : ℝ) * (1 / (g.totient : ℝ) ^ 2 * (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 2) =
              ((TZPS.totient2 g : ℝ) * (1 / (g.totient : ℝ) ^ 2)) * (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 2 by ring]
      _ = (∑ b ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / (b.totient : ℝ)) ^ 3 := by rw [← Finset.sum_mul]; ring
  have hpow := pow_le_pow_left₀ hS1_nn hS1 3
  linarith only [hsum_le, hpow, show (2 * (Real.log (R0 : ℝ) + 1)) ^ 3 = 8 * (Real.log (R0 : ℝ) + 1) ^ 3 by ring]

set_option maxHeartbeats 1200000 in
/-- For any prime box `PBox = ∏_{t : Fin r} ((U t, V t] ∩ Prime)` whose products exceed `h j`,
upper-bounds `∑_{q ∈ PBox, (∏ q) ≡ v0 + h j (mod W')} selbergSq W' R0 (∏ q - h j + h i) * wPair (∏ q - h j)`
using `GrhConv.grh_prime_prod_mod_approx`, `Q2Gen_cop_diff_le`, and `WAsymp.selbergPhi_quad_eq`. -/
lemma sum_selberg_wPair_prime_box_upper :
    ∃ C_p : ℝ, 1 ≤ C_p ∧
    ∀ {K R zStar Wbad W' R0 D X v0 r : ℕ} {h : Fin K → ℕ} {i j : Fin K}
      (hij : i ≠ j) (hr : 1 ≤ r) (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hW3 : 3 ∣ W')
      (hW'_dvd : W' ∣ Wz zStar Wbad) (hR0 : 2 ≤ R0) (hD : 4 ≤ D)
      (hW_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
      (hlog_small : Real.log (R0 : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2)
      (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
      (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
      (hPq_R0 : 100 * (K + 1) * (Nat.log 2 (R0 ^ 2) + 1) ≤ zStar)
      (hv0_copj : Nat.Coprime (v0 + h j) W')
      (hdiff : ∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W')
      (y : (Fin K → ℕ) → ℝ)
      (hy_supp : ∀ u, u ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y u = 0)
      (hy_nn : ∀ u, 0 ≤ y u)
      (hy_dec : ∀ u c : Fin K → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => u ℓ * c ℓ) ≤ y u)
      {B : ℝ} (hB_nn : 0 ≤ B)
      (hB : ∀ d ∈ TZPS.TupleBox K R (Wz zStar Wbad), |TZPS.lambdaOfY K R (Wz zStar Wbad) y d| ≤ B)
      (U V : Fin r → ℕ) (hU : ∀ t, 2 ≤ U t) (hUV : ∀ t, U t ≤ V t)
      (hU_hj : h j ≤ ∏ t : Fin r, U t)
      (hV_X : (∏ t : Fin r, V t) ≤ 3 * X) (hX3 : 3 ≤ X),
      let W := Wz zStar Wbad
      let lam := TZPS.lambdaOfY K R W y
      let PBox := Fintype.piFinset (fun t : Fin r => (Finset.Ioc (U t) (V t)).filter Nat.Prime)
      (∑ q ∈ PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W'),
          selbergSq W' R0 ((∏ t : Fin r, q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin r, q t) - h j)) ≤
        ((∏ t : Fin r, (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ)) / ((W'.totient : ℝ) * H2 W' R0)) *
          Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam +
        (((∏ t : Fin r, (V t : ℝ)) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R W i j y) +
        (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
          ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
          (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) +
        81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r)) := by
  obtain ⟨C_p, hC_p, hgrh_prod⟩ := grh_prime_prod_mod_approx
  refine ⟨C_p, hC_p, ?_⟩
  intro K R zStar Wbad W' R0 D X v0 r h i j hij hr hWb hR hW1 hW2 hW3 hW'_dvd hR0 hD hW_lo hlog_small
    hz hzR hPq_R0 hv0_copj hdiff y hy_supp hy_nn hy_dec B hB_nn hB U V hU hUV hU_hj hV_X hX3
  dsimp only
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set Qpair := Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam
  set PBox := Fintype.piFinset (fun t : Fin r => (Finset.Ioc (U t) (V t)).filter Nat.Prime)
  set Dij := (TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1)
  set piProd : ℝ := ∏ t : Fin r, (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ)
  have hpiProd_le_V : piProd ≤ ∏ t : Fin r, (V t : ℝ) := by
    refine TZPS.prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun t _ => ?_
    have hsub : (Finset.Ioc (U t) (V t)).filter Nat.Prime ⊆ Finset.Icc 1 (V t) := fun p hp => by
      have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
    have : ((Finset.Ioc (U t) (V t)).filter Nat.Prime).card ≤ V t := by omega
    exact_mod_cast this
  have hPBox_ge_hj : ∀ q ∈ PBox, h j ≤ ∏ t : Fin r, q t := fun q hq =>
    hU_hj.trans (Finset.prod_le_prod fun t _ => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq t)).1).1.le)
  -- Step 1: Expand `selbergSq * wPair` over `a1, a2 ∈ CoordSqf R0 W'` and `d, e ∈ Dij`
  have hexp : (∑ q ∈ PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W'),
        selbergSq W' R0 ((∏ t : Fin r, q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin r, q t) - h j)) =
      ∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
        selbergPhi W' R0 a1 * selbergPhi W' R0 a2 *
          ∑ d ∈ Dij, ∑ e ∈ Dij, lam d * lam e *
            ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
              Nat.lcm a1 a2 ∣ (∏ t : Fin r, q t) - h j + h i ∧
              ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ) := by
    have hpt : ∀ q ∈ PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W'),
        selbergSq W' R0 ((∏ t : Fin r, q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin r, q t) - h j) =
        ∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W',
          ∑ d ∈ Dij, ∑ e ∈ Dij,
            if Nat.lcm a1 a2 ∣ (∏ t : Fin r, q t) - h j + h i ∧
               ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ
            then selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * (lam d * lam e) else 0 := fun q _ => by
      set n := (∏ t : Fin r, q t) - h j
      unfold selbergSq wPair
      rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiffA : (a1 ∣ n + h i ∧ a2 ∣ n + h i) ↔ Nat.lcm a1 a2 ∣ n + h i :=
        ⟨fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2, fun hc => ⟨(Nat.dvd_lcm_left _ _).trans hc, (Nat.dvd_lcm_right _ _).trans hc⟩⟩
      have hiffD : ((∀ ℓ, d ℓ ∣ n + h ℓ) ∧ (∀ ℓ, e ℓ ∣ n + h ℓ)) ↔ ∀ ℓ, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ :=
        ⟨fun ⟨h1, h2⟩ ℓ => Nat.lcm_dvd (h1 ℓ) (h2 ℓ),
         fun hc => ⟨fun ℓ => (Nat.dvd_lcm_left _ _).trans (hc ℓ), fun ℓ => (Nat.dvd_lcm_right _ _).trans (hc ℓ)⟩⟩
      by_cases ha1 : a1 ∣ n + h i <;> by_cases ha2 : a2 ∣ n + h i <;>
        by_cases hd : ∀ ℓ, d ℓ ∣ n + h ℓ <;> by_cases he : ∀ ℓ, e ℓ ∣ n + h ℓ
      · have hcond : Nat.lcm a1 a2 ∣ n + h i ∧ ∀ ℓ, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ := ⟨hiffA.mp ⟨ha1, ha2⟩, hiffD.mp ⟨hd, he⟩⟩
        simp only [ha1, ha2, hd, he, hcond, implies_true, true_and, ↓reduceIte]
      · have hnc : ¬ (Nat.lcm a1 a2 ∣ n + h i ∧ ∀ ℓ, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ) := fun hc => he (hiffD.mpr hc.2).2
        simp [ha1, ha2, hd, he, hnc]
      · have hnc : ¬ (Nat.lcm a1 a2 ∣ n + h i ∧ ∀ ℓ, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ) := fun hc => hd (hiffD.mpr hc.2).1
        simp [ha1, ha2, hd, he, hnc]
      · have hnc : ¬ (Nat.lcm a1 a2 ∣ n + h i ∧ ∀ ℓ, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ) := fun hc => hd (hiffD.mpr hc.2).1
        simp [ha1, ha2, hd, he, hnc]
      all_goals
        have hnc : ¬ (Nat.lcm a1 a2 ∣ n + h i ∧ ∀ ℓ, Nat.lcm (d ℓ) (e ℓ) ∣ n + h ℓ) := fun hc => by
          have := hiffA.mpr hc.1; tauto
        simp [ha1, ha2, hd, he, hnc]
    rw [Finset.sum_congr rfl hpt]
    -- Swap sums cleanly 4 times
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfeq : (PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W')).filter
          (fun q => Nat.lcm a1 a2 ∣ (∏ t : Fin r, q t) - h j + h i ∧
            ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ) =
        PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
          Nat.lcm a1 a2 ∣ (∏ t : Fin r, q t) - h j + h i ∧
          ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ) := by
      ext q; simp only [Finset.mem_filter]; tauto
    rw [hfeq]; ring
  rw [hexp]
  -- Step 2: Bound each `(a1, a2)` inner `(d, e)` sum via CRT + `hgrh_prod` + `Q2Gen_cop_diff_le`
  set ErrP := 1024 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) / (zStar : ℝ) * D2_pair R W i j y
  set ErrQ_fac := ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
    ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ))
  set ErrG := ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
    (C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
      (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r))
  have hD2_nn : 0 ≤ D2_pair R W i j y := by
    rw [← D2Gen_pair hij]; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hErrP_nn : 0 ≤ ErrP := by dsimp only [ErrP]; positivity
  have hErrQ_nn : 0 ≤ ErrQ_fac := by
    dsimp only [ErrQ_fac]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hlog_big_nn : 0 ≤ Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ))) := by
    have h1 : (1 : ℝ) ≤ ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hW1 (pow_pos (by omega : 0 < R0) 2)) (pow_pos hR 2)
    have h2 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    exact Real.log_nonneg (by nlinarith)
  have hErrG_nn : 0 ≤ ErrG := by
    dsimp only [ErrG]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hlog_big_nn (2 * r)))
  have hterm_a : ∀ a1 ∈ TZPS.CoordSqf R0 W', ∀ a2 ∈ TZPS.CoordSqf R0 W',
      selbergPhi W' R0 a1 * selbergPhi W' R0 a2 *
        (∑ d ∈ Dij, ∑ e ∈ Dij, lam d * lam e *
          ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
            Nat.lcm a1 a2 ∣ (∏ t : Fin r, q t) - h j + h i ∧
            ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ)) ≤
      (piProd / (W'.totient : ℝ)) * Qpair * (selbergPhi W' R0 a1 * selbergPhi W' R0 a2 / ((Nat.lcm a1 a2).totient : ℝ)) +
      ((∏ t : Fin r, (V t : ℝ)) / (W'.totient : ℝ)) * ErrP * (81 * (Real.log (R0 : ℝ) + 1) ^ 4) * (1 / ((Nat.lcm a1 a2).totient : ℝ)) +
      (81 * (Real.log (R0 : ℝ) + 1) ^ 4 / (W'.totient : ℝ)) * ErrQ_fac * (1 / ((Nat.lcm a1 a2).totient : ℝ)) +
      81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG := fun a1 ha1 a2 ha2 => by
    have h1 := TZPS.mem_CoordSqf_iff.mp ha1
    have h2 := TZPS.mem_CoordSqf_iff.mp ha2
    set q0 := Nat.lcm a1 a2
    have hq0_pos : 1 ≤ q0 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1.2.2.1.ne_zero h2.2.2.1.ne_zero)
    have hq0_copW' : Nat.Coprime q0 W' :=
      (h1.2.2.2.mul_left h2.2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hq0_le : q0 ≤ R0 ^ 2 := by
      have hd := Nat.le_of_dvd (Nat.mul_pos h1.1 h2.1) (Nat.lcm_dvd (dvd_mul_right a1 a2) (dvd_mul_left a2 a1))
      rw [sq]; exact hd.trans (Nat.mul_le_mul h1.2.1 h2.2.1)
    set Dijq := (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ ({i, j} : Finset (Fin K)), d k = 1) ∧ ∀ ℓ : Fin K, (d ℓ).Coprime q0)
    have hDijq_sub : Dijq ⊆ Dij := fun d hd => by
      obtain ⟨hdtb, hdZ, _⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hdtb, hdZ i (by simp), hdZ j (by simp)⟩
    have hemp_of_ncop : ∀ d ∈ Dij, ∀ e ∈ Dij, (d ∉ Dijq ∨ e ∉ Dijq) →
        PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
          q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
          ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ) = ∅ := fun d hd e he hbad => by
      rw [Finset.filter_eq_empty_iff]; intro q hq ⟨_, hq0n, hnd⟩
      have hcheck : ∀ f ∈ Dij, (∀ ℓ : Fin K, f ℓ ∣ (∏ t : Fin r, q t) - h j + h ℓ) → f ∈ Dijq := fun f hf hfn => by
        obtain ⟨hftb, hfi, hfj⟩ := Finset.mem_filter.mp hf
        refine Finset.mem_filter.mpr ⟨hftb, fun k hk => by rcases Finset.mem_insert.mp hk with rfl | hk2; exact hfi; rw [Finset.mem_singleton.mp hk2]; exact hfj, fun ℓ => ?_⟩
        by_cases hℓi : ℓ = i
        · subst hℓi; rw [hfi]; exact Nat.coprime_one_left q0
        · exact coprime_of_dvd_shifted_of_diff hdiff hℓi (hfn ℓ) hq0n
            ((TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hftb).1 ℓ).2.2.2.coprime_dvd_right hW'_dvd)
      rcases hbad with hndq | hneq
      · exact hndq (hcheck d hd fun ℓ => (Nat.dvd_lcm_left _ _).trans (hnd ℓ))
      · exact hneq (hcheck e he fun ℓ => (Nat.dvd_lcm_right _ _).trans (hnd ℓ))
    have hrestrict : (∑ d ∈ Dij, ∑ e ∈ Dij, lam d * lam e *
          ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
            q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
            ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ)) =
        ∑ d ∈ Dijq, ∑ e ∈ Dijq, lam d * lam e *
          ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
            q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
            ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ) := by
      symm
      refine (Finset.sum_subset hDijq_sub fun d hd hnd => Finset.sum_eq_zero fun e he => by
        rw [hemp_of_ncop d hd e (hDijq_sub he) (Or.inl hnd), Finset.card_empty, Nat.cast_zero, mul_zero]).trans ?_
      exact Finset.sum_congr rfl fun d hd => Finset.sum_subset hDijq_sub fun e he hne => by
        rw [hemp_of_ncop d hd e he (Or.inr hne), Finset.card_empty, Nat.cast_zero, mul_zero]
    -- Approximate the `(d, e)` sum by `(piProd / (φ(W') φ(q0))) * Q2Gen ... q0 lam`
    have hinner_approx : |(∑ d ∈ Dij, ∑ e ∈ Dij, lam d * lam e *
          ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
            q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
            ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ)) -
          (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Q2Gen R W ({i, j} : Finset (Fin K)) q0 lam| ≤
        (1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrQ_fac + ErrG := by
      rw [hrestrict]; unfold Q2Gen
      have hsub_eq : (∑ d ∈ Dijq, ∑ e ∈ Dijq, lam d * lam e *
            ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
              q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
              ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ)) -
          (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * (∑ d ∈ Dijq, ∑ e ∈ Dijq,
            if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) else 0) =
          ∑ d ∈ Dijq, ∑ e ∈ Dijq, (lam d * lam e *
            ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
              q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
              ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ) -
            (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      change |(_ : ℝ) - (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * _| ≤ _
      rw [hsub_eq]
      have hterm_de : ∀ d ∈ Dijq, ∀ e ∈ Dijq,
          |lam d * lam e * ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
              q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
              ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ) -
            (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) else 0)| ≤
          B ^ 2 * ((1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
              (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) +
            C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r)) := fun d hd e he => by
        obtain ⟨hd_tb, hdZ, hd_q⟩ := Finset.mem_filter.mp hd
        obtain ⟨he_tb, heZ, he_q⟩ := Finset.mem_filter.mp he
        have hdi : d i = 1 := hdZ i (by simp); have hdj : d j = 1 := hdZ j (by simp)
        have hei : e i = 1 := heZ i (by simp); have hej : e j = 1 := heZ j (by simp)
        have hd' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd_tb).1
        have he' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp he_tb).1
        have hlam_bd : |lam d * lam e| ≤ B ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul (hB d hd_tb) (hB e he_tb) (abs_nonneg _) hB_nn
        split_ifs with hcop
        · have hdp := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hd_tb).2.1
          have hep := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp he_tb).2.1
          let L : Fin K → ℕ := fun ℓ => if ℓ = i then q0 else Nat.lcm (d ℓ) (e ℓ)
          have hL_pos : ∀ ℓ, 1 ≤ L ℓ := fun ℓ => by
            dsimp only [L]; split_ifs; exact hq0_pos
            exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' ℓ).2.2.1.ne_zero (he' ℓ).2.2.1.ne_zero)
          have hL_copW' : ∀ ℓ, Nat.Coprime (L ℓ) W' := fun ℓ => by
            dsimp only [L]; split_ifs; exact hq0_copW'
            exact (((hd' ℓ).2.2.2.coprime_dvd_right hW'_dvd).mul_left ((he' ℓ).2.2.2.coprime_dvd_right hW'_dvd)).coprime_dvd_left
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (L u) (L v) := fun u v hne => by
            dsimp only [L]
            by_cases hui : u = i
            · subst hui; have hvi : v ≠ u := hne.symm; rw [if_pos rfl, if_neg hvi]
              exact ((hd_q v).symm.mul_right (he_q v).symm).coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
            · by_cases hvi : v = i
              · subst hvi; rw [if_neg hui, if_pos rfl]
                exact ((hd_q u).mul_left (he_q u)).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
              · rw [if_neg hui, if_neg hvi]
                exact (((hdp u v hne).mul_right (hcop u v hne)).mul_left ((hcop v u hne.symm).symm.mul_right (hep u v hne))).coprime_dvd_left
                  (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) |>.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          obtain ⟨a, ha_lt, ha⟩ := TZPS.crt_shifted_system hW1 v0 h L hL_pos hL_copW' hL_pair
          set Q := W' * ∏ ℓ : Fin K, L ℓ
          have hQ_pos : 1 ≤ Q := Nat.mul_pos hW1 (Finset.prod_pos fun ℓ _ => hL_pos ℓ)
          have ha_spec := (ha a).mpr (Nat.mod_eq_of_lt ha_lt)
          have ha_cop : Nat.Coprime (a + h j) Q := by
            refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun ℓ _ => ?_)
            · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, ha_spec.1, ← Nat.add_mod, ← Nat.gcd_rec, Nat.gcd_comm]
              exact hv0_copj.gcd_eq_one
            · by_cases hℓj : ℓ = j
              · subst hℓj; dsimp only [L]; rw [if_neg hij.symm]; simp [hdj, hej]
              · exact (coprime_of_dvd_shifted_of_diff hdiff hℓj (ha_spec.2 ℓ) (dvd_refl _) (hL_copW' ℓ)).symm
          have hfeq : PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
                q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
                ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ) =
              PBox.filter (fun q => (∏ t : Fin r, q t) % Q = (a + h j) % Q) := by
            ext q; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hqP, hW, hq0, hall⟩ => ⟨hqP, ?_⟩, fun ⟨hqP, hQ⟩ => ⟨hqP, ?_⟩⟩
            · have hge := hPBox_ge_hj q hqP
              set n := (∏ t : Fin r, q t) - h j
              have hnm : n + h j = ∏ t : Fin r, q t := Nat.sub_add_cancel hge
              have hnW : n % W' = v0 % W' := by
                have hm1 : n + h j ≡ v0 + h j [MOD W'] := by change (n + h j) % W' = (v0 + h j) % W'; rwa [hnm]
                exact Nat.ModEq.add_right_cancel' (h j) hm1
              have hnQ : n % Q = a := (ha n).mp ⟨hnW, fun ℓ => by
                dsimp only [L]; split_ifs with hℓi; subst hℓi; exact hq0; exact hall ℓ⟩
              rw [← hnm, Nat.add_mod, hnQ]; conv_lhs => rw [← Nat.mod_eq_of_lt ha_lt]
              rw [← Nat.add_mod]
            · have hge := hPBox_ge_hj q hqP
              set n := (∏ t : Fin r, q t) - h j
              have hnm : n + h j = ∏ t : Fin r, q t := Nat.sub_add_cancel hge
              have hnQ : n % Q = a := by
                have hm1 : n + h j ≡ a + h j [MOD Q] := by change (n + h j) % Q = (a + h j) % Q; rwa [hnm]
                have hm2 : n ≡ a [MOD Q] := Nat.ModEq.add_right_cancel' (h j) hm1
                change n % Q = a % Q at hm2; rwa [Nat.mod_eq_of_lt ha_lt] at hm2
              have hspec := (ha n).mpr hnQ
              refine ⟨by rw [← hnm, Nat.add_mod, hspec.1, ← Nat.add_mod], ?_, fun ℓ => ?_⟩
              · have h1 := hspec.2 i; dsimp only [L] at h1; rwa [if_pos rfl] at h1
              · by_cases hℓi : ℓ = i
                · subst hℓi; simp [hdi, hei]
                · have h1 := hspec.2 ℓ; dsimp only [L] at h1; rwa [if_neg hℓi] at h1
          rw [hfeq]
          have hgrh_Q := hgrh_prod hr U V hU hUV Q (a + h j) hQ_pos ha_cop
          have hprodL_eq : (∏ ℓ : Fin K, L ℓ) = q0 * ∏ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) := by
            rw [← Finset.mul_prod_erase Finset.univ L (Finset.mem_univ i),
                ← Finset.mul_prod_erase Finset.univ (fun ℓ => Nat.lcm (d ℓ) (e ℓ)) (Finset.mem_univ i)]
            have hli : L i = q0 := by dsimp only [L]; simp
            have hdi_lcm : Nat.lcm (d i) (e i) = 1 := by simp [hdi, hei]
            rw [hli, hdi_lcm, one_mul]
            congr 1; exact Finset.prod_congr rfl fun ℓ hℓ => by dsimp only [L]; rw [if_neg (Finset.ne_of_mem_erase hℓ)]
          have hQ_tot : (Q.totient : ℝ) = ((W'.totient : ℝ) * (q0.totient : ℝ)) * ∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ) := by
            have hcop_W : Nat.Coprime W' (∏ ℓ : Fin K, L ℓ) := Nat.Coprime.prod_right fun ℓ _ => (hL_copW' ℓ).symm
            dsimp only [Q]
            rw [Nat.totient_mul hcop_W, finset_totient_prod_of_pairwise_coprime _ _ (fun u _ v _ hne => hL_pair u v hne)]
            rw [← Finset.mul_prod_erase Finset.univ (fun ℓ => (L ℓ).totient) (Finset.mem_univ i),
                ← Finset.mul_prod_erase Finset.univ (fun ℓ => ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) (Finset.mem_univ i)]
            have hli : (L i).totient = q0.totient := by dsimp only [L]; simp
            have hdi_t : ((Nat.lcm (d i) (e i)).totient : ℝ) = 1 := by simp [hdi, hei]
            rw [hli, hdi_t, one_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
            have hrest : (∏ ℓ ∈ Finset.univ.erase i, ((L ℓ).totient : ℝ)) =
                ∏ ℓ ∈ Finset.univ.erase i, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ) :=
              Finset.prod_congr rfl fun ℓ hℓ => by dsimp only [L]; rw [if_neg (Finset.ne_of_mem_erase hℓ)]
            rw [hrest]; ring
          have hQ_le : Q ≤ W' * R0 ^ 2 * R ^ 2 := by
            dsimp only [Q]; rw [hprodL_eq, ← mul_assoc]
            refine Nat.mul_le_mul (Nat.mul_le_mul_left W' hq0_le) ?_
            have h1 : (∏ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ)) ≤ ∏ ℓ : Fin K, (d ℓ * e ℓ) :=
              Finset.prod_le_prod fun ℓ _ => Nat.le_of_dvd (Nat.mul_pos (hd' ℓ).1 (he' ℓ).1) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
            rw [Finset.prod_mul_distrib] at h1; rw [sq]
            exact h1.trans (Nat.mul_le_mul (Finset.mem_filter.mp hd_tb).2.2 (Finset.mem_filter.mp he_tb).2.2)
          have hQ_tot_ge : (W'.totient : ℝ) * (q0.totient : ℝ) ≤ (Q.totient : ℝ) := by
            rw [hQ_tot]
            have hge1 : (1 : ℝ) ≤ ∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ) := by
              rw [← Finset.prod_const_one]
              exact TZPS.prod_le_prod_nonneg (fun _ _ => zero_le_one) fun ℓ _ => by
                exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' ℓ).2.2.1.ne_zero (he' ℓ).2.2.1.ne_zero))
            simpa [mul_one] using mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ (W'.totient : ℝ) * (q0.totient : ℝ))
          have hQpf_le : (Q.primeFactors.card : ℝ) ≤ ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) := by
            have hpow : 2 ^ Q.primeFactors.card ≤ Q := by
              calc 2 ^ Q.primeFactors.card = ∏ _p ∈ Q.primeFactors, 2 := by simp
                _ ≤ ∏ p ∈ Q.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
                _ ≤ Q := Nat.le_of_dvd hQ_pos (Nat.prod_primeFactors_dvd Q)
            have hlog2 := Nat.le_log_of_pow_le (by decide) (hpow.trans hQ_le)
            exact_mod_cast (show Q.primeFactors.card ≤ Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 by omega)
          have hVprod_pos : 0 < ∏ t : Fin r, V t := Finset.prod_pos fun t _ => by have := hU t; have := hUV t; omega
          have hlog_le : Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ)) ≤
              Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ))) := by
            refine Real.log_le_log (by positivity) ?_
            have hQR : (Q : ℝ) ≤ ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) := by exact_mod_cast hQ_le
            have hVR : ((∏ t : Fin r, V t : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hV_X
            exact mul_le_mul (mul_le_mul_of_nonneg_left hQR (by norm_num)) hVR (by positivity) (by positivity)
          have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ)) := by
            have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
            have h1V : (1 : ℝ) ≤ ((∏ t : Fin r, V t : ℕ) : ℝ) := by exact_mod_cast hVprod_pos
            exact Real.log_nonneg (by nlinarith)
          have hgrh_bd : C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
                (Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ))) ^ (2 * r) +
              (1 / (Q.totient : ℝ)) * ∑ t : Fin r, (Q.primeFactors.card : ℝ) * ∏ s ∈ Finset.univ.erase t, (V s : ℝ) ≤
              (1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
                (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) +
              C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
                (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r) := by
            have hpart1 : C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
                  (Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ))) ^ (2 * r) ≤
                C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
                  (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le (2 * r)) (by positivity)
            have hpart2 : (1 / (Q.totient : ℝ)) * (∑ t : Fin r, (Q.primeFactors.card : ℝ) * ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) ≤
                (1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
                  (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) := by
              rw [← Finset.mul_sum, ← mul_assoc]
              have hinv : 1 / (Q.totient : ℝ) ≤ 1 / ((W'.totient : ℝ) * (q0.totient : ℝ)) :=
                one_div_le_one_div_of_le (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hW1) (by exact_mod_cast Nat.totient_pos.mpr hq0_pos)) hQ_tot_ge
              exact mul_le_mul_of_nonneg_right (mul_le_mul hinv hQpf_le (Nat.cast_nonneg _) (by positivity))
                (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            linarith
          have hre : lam d * lam e * ((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = (a + h j) % Q)).card : ℝ) -
              (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * (lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ))) =
              (lam d * lam e) * (((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = (a + h j) % Q)).card : ℝ) -
                (1 / (Q.totient : ℝ)) * piProd) := by rw [hQ_tot]; ring
          rw [hre, abs_mul]
          exact mul_le_mul hlam_bd (hgrh_Q.trans hgrh_bd) (abs_nonneg _) (sq_nonneg B)
        · rw [mul_zero, sub_zero]
          have hemp : PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
              q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
              ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro q _ ⟨_, _, hnd⟩; apply hcop; intro u v hne
            exact coprime_of_dvd_shifted_of_diff hdiff hne ((Nat.dvd_lcm_left _ _).trans (hnd u))
              ((Nat.dvd_lcm_right _ _).trans (hnd v)) ((hd' u).2.2.2.coprime_dvd_right hW'_dvd)
          rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero]
          exact mul_nonneg (sq_nonneg B) (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
            (mul_nonneg (by positivity) (pow_nonneg hlog_big_nn (2 * r))))
      have hfac_nn : 0 ≤ B ^ 2 * ((1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
            (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) +
          C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r)) :=
        mul_nonneg (sq_nonneg B) (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
          (mul_nonneg (by positivity) (pow_nonneg hlog_big_nn (2 * r))))
      have hsum1 : |∑ d ∈ Dijq, ∑ e ∈ Dijq, (lam d * lam e *
            ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
              q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
              ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ) -
            (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam d * lam e / (∏ ℓ : Fin K, ((Nat.lcm (d ℓ) (e ℓ)).totient : ℝ)) else 0))| ≤
          (Dijq.card : ℝ) ^ 2 * (B ^ 2 * ((1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
            (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) +
          C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r))) :=
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hterm_de d hd e he))).trans_eq
          (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
      have hcle : (Dijq.card : ℝ) ≤ ((TZPS.TupleBox K R W).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcle 2
      have hm := mul_le_mul_of_nonneg_right hsq hfac_nn
      refine hsum1.trans (hm.trans_eq ?_)
      dsimp only [ErrQ_fac, ErrG]; ring
    -- Apply `Q2Gen_cop_diff_le` on `q0`
    have hPq_le : (q0.primeFactors.filter (fun p => zStar < p)).card ≤ Nat.log 2 (R0 ^ 2) + 1 := by
      have hsub := Finset.card_le_card (Finset.filter_subset (fun p => zStar < p) q0.primeFactors)
      have hpow : 2 ^ q0.primeFactors.card ≤ q0 := by
        calc 2 ^ q0.primeFactors.card = ∏ _p ∈ q0.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ q0.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ q0 := Nat.le_of_dvd hq0_pos (Nat.prod_primeFactors_dvd q0)
      have hlog2 := Nat.le_log_of_pow_le (by decide) (hpow.trans hq0_le)
      omega
    have hQdiff := Q2Gen_cop_diff_le hWb hR hz hzR hq0_pos
      ((Nat.mul_le_mul_left (100 * (K + 1)) hPq_le).trans hPq_R0) ({i, j} : Finset (Fin K)) y hy_supp hy_nn hy_dec
    rw [D2Gen_pair hij] at hQdiff
    have hQdiff_le : |Q2Gen R W ({i, j} : Finset (Fin K)) q0 lam - Qpair| ≤ ErrP := by
      refine hQdiff.trans ?_; dsimp only [ErrP]
      have hcle : ((q0.primeFactors.filter (fun p => zStar < p)).card : ℝ) ≤ ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hPq_le
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcle (by positivity)) (Nat.cast_nonneg zStar)) hD2_nn
    have hphi_prod_abs : |selbergPhi W' R0 a1 * selbergPhi W' R0 a2| ≤ 81 * (Real.log (R0 : ℝ) + 1) ^ 4 := by
      have ha1_b := abs_selbergPhi_le hW2 hR0 hW3 a1
      have ha2_b := abs_selbergPhi_le hW2 hR0 hW3 a2
      rw [abs_mul]
      have hm := mul_le_mul ha1_b ha2_b (abs_nonneg _) (by positivity)
      linarith only [hm, show (9 * (Real.log (R0 : ℝ) + 1) ^ 2) * (9 * (Real.log (R0 : ℝ) + 1) ^ 2) = 81 * (Real.log (R0 : ℝ) + 1) ^ 4 by ring]
    set S_q := ∑ d ∈ Dij, ∑ e ∈ Dij, lam d * lam e *
      ((PBox.filter (fun q => (∏ t : Fin r, q t) % W' = (v0 + h j) % W' ∧
        q0 ∣ (∏ t : Fin r, q t) - h j + h i ∧
        ∀ ℓ : Fin K, Nat.lcm (d ℓ) (e ℓ) ∣ (∏ t : Fin r, q t) - h j + h ℓ)).card : ℝ)
    have hS_diff : |S_q - (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Qpair| ≤
        ((∏ t : Fin r, (V t : ℝ)) / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrP +
        (1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrQ_fac + ErrG := by
      have htri := abs_sub_le S_q ((piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Q2Gen R W ({i, j} : Finset (Fin K)) q0 lam)
        ((piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Qpair)
      have h2 : |(piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Q2Gen R W ({i, j} : Finset (Fin K)) q0 lam -
          (piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Qpair| ≤
          ((∏ t : Fin r, (V t : ℝ)) / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrP := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))]
        have h1 := mul_le_mul_of_nonneg_left hQdiff_le (div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity) : 0 ≤ piProd / ((W'.totient : ℝ) * (q0.totient : ℝ)))
        have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpiProd_le_V (by positivity : 0 ≤ (W'.totient : ℝ) * (q0.totient : ℝ))) hErrP_nn
        exact h1.trans h3
      linarith
    have hmul_abs : |selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * S_q -
        selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * ((piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Qpair)| ≤
        (81 * (Real.log (R0 : ℝ) + 1) ^ 4) *
          (((∏ t : Fin r, (V t : ℝ)) / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrP +
            (1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrQ_fac + ErrG) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hphi_prod_abs hS_diff (abs_nonneg _) (by positivity)
    have hle := (le_abs_self _).trans hmul_abs
    linarith only [hle,
      show selbergPhi W' R0 a1 * selbergPhi W' R0 a2 * ((piProd / ((W'.totient : ℝ) * (q0.totient : ℝ))) * Qpair) =
        (piProd / (W'.totient : ℝ)) * Qpair * (selbergPhi W' R0 a1 * selbergPhi W' R0 a2 / (q0.totient : ℝ)) by ring,
      show (81 * (Real.log (R0 : ℝ) + 1) ^ 4) *
          (((∏ t : Fin r, (V t : ℝ)) / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrP +
            (1 / ((W'.totient : ℝ) * (q0.totient : ℝ))) * ErrQ_fac + ErrG) =
        ((∏ t : Fin r, (V t : ℝ)) / (W'.totient : ℝ)) * ErrP * (81 * (Real.log (R0 : ℝ) + 1) ^ 4) * (1 / (q0.totient : ℝ)) +
        (81 * (Real.log (R0 : ℝ) + 1) ^ 4 / (W'.totient : ℝ)) * ErrQ_fac * (1 / (q0.totient : ℝ)) +
        81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG by ring]
  -- Step 3: Sum over `a1, a2 ∈ CoordSqf R0 W'` using `selbergPhi_quad_eq` + `sum_inv_totient_lcm_CoordSqf_le`
  have hsum := Finset.sum_le_sum fun a1 ha1 => Finset.sum_le_sum fun a2 ha2 => hterm_a a1 ha1 a2 ha2
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [selbergPhi_quad_eq hW2 (by omega)] at hsum
  have hinv_lcm := sum_inv_totient_lcm_CoordSqf_le_box hW1 hW2 (by omega) hD hW_lo hlog_small
  have hcard_le : ((TZPS.CoordSqf R0 W').card : ℝ) ≤ (R0 : ℝ) := by
    have hsub : TZPS.CoordSqf R0 W' ⊆ Finset.Icc 1 R0 := fun x hx => by
      obtain ⟨h1, h2, _, _⟩ := TZPS.mem_CoordSqf_iff.mp hx; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
    have : (TZPS.CoordSqf R0 W').card ≤ R0 := by omega
    exact_mod_cast this
  have ht1 : (piProd / (W'.totient : ℝ)) * Qpair * (1 / H2 W' R0) =
      (piProd / ((W'.totient : ℝ) * H2 W' R0)) * Qpair := by ring
  have ht2 : ((∏ t : Fin r, (V t : ℝ)) / (W'.totient : ℝ)) * ErrP * (81 * (Real.log (R0 : ℝ) + 1) ^ 4) *
        (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / ((Nat.lcm a1 a2).totient : ℝ)) ≤
      ((∏ t : Fin r, (V t : ℝ)) / (W'.totient : ℝ)) *
        (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
        D2_pair R W i j y := by
    have hnn_ht2 : 0 ≤ ((∏ t : Fin r, (V t : ℝ)) / (W'.totient : ℝ)) * ErrP *
        (81 * (Real.log (R0 : ℝ) + 1) ^ 4) :=
      mul_nonneg (mul_nonneg (div_nonneg (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin r)))
        fun t _ => Nat.cast_nonneg (V t)) (Nat.cast_nonneg W'.totient)) hErrP_nn)
        (by positivity : 0 ≤ 81 * (Real.log (R0 : ℝ) + 1) ^ 4)
    have hm := mul_le_mul_of_nonneg_left hinv_lcm hnn_ht2
    refine hm.trans_eq ?_; dsimp only [ErrP]; ring
  have ht3 : (81 * (Real.log (R0 : ℝ) + 1) ^ 4 / (W'.totient : ℝ)) * ErrQ_fac *
        (∑ a1 ∈ TZPS.CoordSqf R0 W', ∑ a2 ∈ TZPS.CoordSqf R0 W', (1 : ℝ) / ((Nat.lcm a1 a2).totient : ℝ)) ≤
      (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
        (∑ t : Fin r, ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hinv_lcm
      (mul_nonneg (by positivity : 0 ≤ 81 * (Real.log (R0 : ℝ) + 1) ^ 4 / (W'.totient : ℝ)) hErrQ_nn)
    refine hm.trans_eq ?_; dsimp only [ErrQ_fac]; ring
  have ht4 : 81 * (Real.log (R0 : ℝ) + 1) ^ 4 * (∑ _a1 ∈ TZPS.CoordSqf R0 W', ∑ _a2 ∈ TZPS.CoordSqf R0 W', ErrG) ≤
      81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
          (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * r)) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
    have hm := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 81 * (Real.log (R0 : ℝ) + 1) ^ 4 * ErrG)
    refine le_trans ?_ (hm.trans_eq (by dsimp only [ErrG]; ring))
    exact le_of_eq (by ring)
  linarith only [hsum, ht1, ht2, ht3, ht4]

end Merikoski4
