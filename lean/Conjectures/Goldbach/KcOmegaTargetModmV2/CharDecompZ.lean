import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ

/-!
# Character Decomposition for `z`-rough Progressions with Prime-Pool Indicators

Splits `z`-rough coprime progression sums
`∑_{c ∈ Ioc N₁ N₂, c ⊥ N, rough_z c} w(N - q * c) * F(N - q * c)`
into:
1. A Bonferroni-expanded principal-character main sum over `s ∈ S_bonf(P1_odd z N, 2 R₁)`,
2. Explicit Bonferroni errors on both `P1_odd z N` and the prime-pool avoidance set `P_pool`,
3. Explicit GRH non-principal character errors via `CharProgZ.nonprincipal_char_sum_coprime_even_bound`.

Handles both even and odd `N` uniformly by separating `Odd c` before Bonferroni.
-/

namespace KcOmegaTargetModmV2.CharDecompZ

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.CharProgZ
open scoped BigOperators Classical

noncomputable section

/-- Odd primes up to `z` coprime to `N`. -/
def P1_odd (z N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p.Coprime N)

/-- Equivalence of `z`-roughness (`z ≥ 8`) with `Odd c` and avoiding `P1_odd z N` when `c ⊥ N`. -/
lemma isRough_iff_odd_avoid_P1_odd {z N c : ℕ} (hz : 8 ≤ z) (hc : 1 ≤ c) (hcop : c.Coprime N) :
    (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p) ↔ Odd c ∧ ∀ p ∈ P1_odd z N, ¬ p ∣ c := by
  constructor
  · rintro ⟨_, hrough⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.odd_iff]
      by_contra hne
      have h2c : 2 ∣ c := by omega
      have hmem : 2 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2c, by omega⟩
      have hgt := hrough 2 hmem
      omega
    · intro p hp hpc
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _, _⟩
      have hle : p ≤ z := (Finset.mem_Icc.mp hI).2
      have hgt := hrough p (Nat.mem_primeFactors.mpr ⟨hpr, hpc, by omega⟩)
      omega
  · rintro ⟨hodd, havoid⟩
    refine ⟨hc, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpc := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have := Nat.odd_iff.mp hodd
      omega
    have hp_gt2 : 2 < p := by have := hpr.two_le; omega
    have hpcop : p.Coprime N := hcop.coprime_dvd_left hpc
    by_contra hle; push Not at hle
    exact havoid p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr, hp_gt2, hpcop⟩) hpc

/-- Uniform parity-coprimality equivalence for `u = N - q * c` (holds for both even and odd `N`). -/
lemma coprime_even_sub_mul_iff {N q c : ℕ} (_hN : 1 ≤ N) (_hq : 1 ≤ q) (hqN : q.Coprime N)
    (hq_odd : Odd q) (_hc : 1 ≤ c) (hqc : q * c < N) :
    (c.Coprime N ∧ Odd c) ↔ ((N - q * c).Coprime N ∧ Even (N * (N - q * c))) := by
  have hcop_eq : (N - q * c).Coprime N ↔ c.Coprime N := by
    have h1 : (N - q * c).Coprime N ↔ (q * c).Coprime N := by
      have hadd : (N - q * c) + q * c = N := Nat.sub_add_cancel hqc.le
      constructor
      · intro h
        have hg : Nat.gcd (q * c) N ∣ N - q * c := by
          have hd1 : Nat.gcd (q * c) N ∣ q * c := Nat.gcd_dvd_left _ _
          have hd2 : Nat.gcd (q * c) N ∣ N := Nat.gcd_dvd_right _ _
          have hd3 : Nat.gcd (q * c) N ∣ (N - q * c) + q * c := hadd.symm ▸ hd2
          exact (Nat.dvd_add_left hd1).mp hd3
        have hd : Nat.gcd (q * c) N ∣ Nat.gcd (N - q * c) N := Nat.dvd_gcd hg (Nat.gcd_dvd_right _ _)
        rw [h] at hd
        exact Nat.dvd_one.mp hd
      · intro h
        have hg : Nat.gcd (N - q * c) N ∣ q * c := by
          have hd1 : Nat.gcd (N - q * c) N ∣ N - q * c := Nat.gcd_dvd_left _ _
          have hd2 : Nat.gcd (N - q * c) N ∣ N := Nat.gcd_dvd_right _ _
          have hd3 : Nat.gcd (N - q * c) N ∣ (N - q * c) + q * c := hadd.symm ▸ hd2
          exact (Nat.dvd_add_right hd1).mp hd3
        have hd : Nat.gcd (N - q * c) N ∣ Nat.gcd (q * c) N := Nat.dvd_gcd hg (Nat.gcd_dvd_right _ _)
        rw [h] at hd
        exact Nat.dvd_one.mp hd
    rw [h1, Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨hqN, h⟩⟩
  rw [hcop_eq]
  by_cases hNev : Even N
  · have h2N : 2 ∣ N := even_iff_two_dvd.mp hNev
    constructor
    · rintro ⟨hcN, _⟩; exact ⟨hcN, hNev.mul_right _⟩
    · rintro ⟨hcN, _⟩
      refine ⟨hcN, ?_⟩
      rw [Nat.odd_iff]
      by_contra hne
      have h2c : 2 ∣ c := by omega
      have h21 : 2 ∣ 1 := hcN ▸ Nat.dvd_gcd h2c h2N
      omega
  · have hNodd : Odd N := Nat.not_even_iff_odd.mp hNev
    have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hN_mod : N % 2 = 1 := Nat.odd_iff.mp hNodd
    have hev_iff : Even (N * (N - q * c)) ↔ Odd c := by
      rw [Nat.even_mul]
      simp only [hNev, false_or, Nat.even_iff, Nat.odd_iff]
      have hqm : (q * c) % 2 = c % 2 := by rw [Nat.mul_mod, hq_mod, one_mul, Nat.mod_mod]
      omega
    rw [hev_iff]

/-- Character orthogonality decomposition of the congruence indicator `(N : ZMod Q) = (u : ZMod Q)`
into its principal (`χ = 1`) and non-principal (`χ ≠ 1`) parts. -/
lemma indicator_modEq_eq_principal_add_nonprincipal {Q N : ℕ} [NeZero Q]
    (hQN : Q.Coprime N) (u : ℕ) :
    (if (N : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) =
      ((Q.totient : ℂ)⁻¹ * (if u.Coprime Q then (1 : ℂ) else 0)) +
      (Q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
          χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q) := by
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_ne : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hQpos).ne'
  have hNunit : IsUnit (N : ZMod Q) := (ZMod.isUnit_iff_coprime N Q).mpr hQN.symm
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hNunit (u : ZMod Q)
  have h1 : (if (N : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q) := by
    rw [horth]
    split_ifs
    · exact (inv_mul_cancel₀ hphi_ne).symm
    · rw [mul_zero]
  rw [h1]
  have hsplit : (∑ χ : DirichletCharacter ℂ Q, χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q)) =
      ((1 : DirichletCharacter ℂ Q) (N : ZMod Q)⁻¹ * (1 : DirichletCharacter ℂ Q) (u : ZMod Q)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
        χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q) := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ Q))
      (fun χ => χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q)) (Finset.mem_univ (1 : DirichletCharacter ℂ Q))
    rw [← hs]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext χ; simp [Finset.mem_erase, Finset.mem_filter]
  rw [hsplit, mul_add]
  congr 2
  have hNinv_unit : IsUnit ((N : ZMod Q)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨(N : ZMod Q), (ZMod.inv_mul_eq_one_of_isUnit hNunit (N : ZMod Q)).mpr rfl⟩
  have h1N : (1 : DirichletCharacter ℂ Q) (N : ZMod Q)⁻¹ = 1 := MulChar.one_apply hNinv_unit
  rw [h1N, one_mul]
  by_cases hu : u.Coprime Q
  · rw [ite_eq_left hu]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime u Q).mpr hu)
  · rw [ite_eq_right hu]
    exact MulChar.map_nonunit (1 : DirichletCharacter ℂ Q) (by rwa [ZMod.isUnit_iff_coprime])

/-- Count of `u ∈ Ioc A B` satisfying `(N : ZMod Q) = (u : ZMod Q)` and `d ∣ u`.
Vanishes if `¬ d.Coprime Q` (when `d ⊥ N`), and is at most `(B - A) / (Q * d) + 1` otherwise. -/
lemma card_Ioc_modEq_and_dvd_le {Q N d A B : ℕ} (hQ : 1 ≤ Q) (hd : 1 ≤ d)
    (hdN : d.Coprime N) (hAB : A ≤ B) :
    ((Finset.Ioc A B).filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)).card ≤
      if d.Coprime Q then (B - A) / (Q * d) + 1 else 0 := by
  by_cases hdQ : d.Coprime Q
  · rw [ite_eq_left hdQ]
    set M := Q * d
    have hMpos : 0 < M := Nat.mul_pos hQ hd
    -- All solutions share the same residue mod `M = Q * d` by CRT
    set S := (Finset.Ioc A B).filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)
    by_cases hS : S.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hS
      rcases Finset.mem_filter.mp hu₀ with ⟨_, hu₀Q, hu₀d⟩
      have hsame_mod : ∀ u ∈ S, u % M = u₀ % M := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, huQ, hud⟩
        have hmodQ : u ≡ u₀ [MOD Q] := by
          have h1 : (u : ZMod Q) = (u₀ : ZMod Q) := huQ.symm.trans hu₀Q
          exact (ZMod.natCast_eq_natCast_iff u u₀ Q).mp h1
        have hmodd : u ≡ u₀ [MOD d] := by
          change u % d = u₀ % d
          rw [Nat.mod_eq_zero_of_dvd hud, Nat.mod_eq_zero_of_dvd hu₀d]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hdQ.symm).mp ⟨hmodQ, hmodd⟩
      -- Map `u ↦ (u - A - 1) / M` injectively into `range ((B - A) / M + 1)`
      have hcard_le : S.card ≤ (Finset.range ((B - A) / M + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u - A - 1) / M) ?_ ?_
        · intro u hu
          have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
          have hle : u - A - 1 ≤ B - A := by omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₁).1
          have h2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₂).1
          have hm : u₁ % M = u₂ % M := (hsame_mod u₁ hu₁).trans (hsame_mod u₂ hu₂).symm
          -- Since `u₁ ≡ u₂ [MOD M]`, `u₁ = u₂ + k * M` or vice versa, and `|(u₁ - A - 1) - (u₂ - A - 1)| < M`
          have hdiff_lt : (u₁ - A - 1) < ((u₁ - A - 1) / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := u₁ - A - 1) hMpos; linarith
          have hdiff_ge : ((u₁ - A - 1) / M) * M ≤ u₁ - A - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le _ _
          have hdiff2_lt : (u₂ - A - 1) < ((u₂ - A - 1) / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := u₂ - A - 1) hMpos; linarith
          have hdiff2_ge : ((u₂ - A - 1) / M) * M ≤ u₂ - A - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le _ _
          dsimp only at heq
          rw [heq] at hdiff_lt hdiff_ge
          have hM_mul : ((u₂ - A - 1) / M + 1) * M = ((u₂ - A - 1) / M) * M + M := by ring
          rw [hM_mul] at hdiff_lt hdiff2_lt
          have hgap : (u₁ ≤ u₂ ∧ u₂ - u₁ < M) ∨ (u₂ ≤ u₁ ∧ u₁ - u₂ < M) := by omega
          rcases hgap with ⟨hle, hlt⟩ | ⟨hle, hlt⟩
          · have hdvd : M ∣ u₂ - u₁ := by
              have : (u₂ - u₁) % M = 0 := by
                have hsub : u₁ + (u₂ - u₁) = u₂ := Nat.add_sub_of_le hle
                have h2 : (u₁ % M + (u₂ - u₁) % M) % M = u₁ % M := by
                  rw [← Nat.add_mod, hsub, hm]
                have hlt1 : u₁ % M < M := Nat.mod_lt u₁ hMpos
                have hlt2 : (u₂ - u₁) % M < M := Nat.mod_lt (u₂ - u₁) hMpos
                by_cases hs : u₁ % M + (u₂ - u₁) % M < M
                · rw [Nat.mod_eq_of_lt hs] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact Nat.dvd_of_mod_eq_zero this
            have h0 : u₂ - u₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
          · have hdvd : M ∣ u₁ - u₂ := by
              have : (u₁ - u₂) % M = 0 := by
                have hsub : u₂ + (u₁ - u₂) = u₁ := Nat.add_sub_of_le hle
                have h2 : (u₂ % M + (u₁ - u₂) % M) % M = u₂ % M := by
                  rw [← Nat.add_mod, hsub, hm]
                have hlt1 : u₂ % M < M := Nat.mod_lt u₂ hMpos
                have hlt2 : (u₁ - u₂) % M < M := Nat.mod_lt (u₁ - u₂) hMpos
                by_cases hs : u₂ % M + (u₁ - u₂) % M < M
                · rw [Nat.mod_eq_of_lt hs] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact Nat.dvd_of_mod_eq_zero this
            have h0 : u₁ - u₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
      simpa only [Finset.card_range] using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _
  · rw [ite_eq_right hdQ]
    have hemp : (Finset.Ioc A B).filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q) ∧ d ∣ u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, huQ, hdu⟩
      have hg_ne1 : Nat.gcd d Q ≠ 1 := hdQ
      obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_left d Q)
      have hpQ : p ∣ Q := dvd_trans hpg (Nat.gcd_dvd_right d Q)
      have hpu : p ∣ u := dvd_trans hpd hdu
      have hmodQ : N ≡ u [MOD Q] := (ZMod.natCast_eq_natCast_iff N u Q).mp huQ
      have hmodp : N ≡ u [MOD p] := hmodQ.of_dvd hpQ
      have hpN : p ∣ N := Nat.dvd_of_mod_eq_zero (by rw [hmodp, Nat.mod_eq_zero_of_dvd hpu])
      exact hpr.ne_one (Nat.dvd_one.mp (hdN ▸ Nat.dvd_gcd hpd hpN))
    rw [hemp, Finset.card_empty]

/-- Helper: count multiples `d ∣ u` in `Ioc A B` is at most `(B - A) / d + 1`. -/
lemma card_Ioc_dvd_le {d A B : ℕ} (hd : 1 ≤ d) (hAB : A ≤ B) :
    ((Finset.Ioc A B).filter (fun u => d ∣ u)).card ≤ (B - A) / d + 1 := by
  have hcard_eq : ((Finset.Ioc A B).filter (fun u => d ∣ u)).card = (Finset.Ioc (A / d) (B / d)).card := by
    refine Finset.card_bij (fun u _ => u / d) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hdu⟩
      rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdu
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right huB⟩
      by_contra hle; push Not at hle
      have h1 : d * (u / d) ≤ d * (A / d) := Nat.mul_le_mul_left d hle
      have h2 : d * (A / d) ≤ A := Nat.mul_div_le A d
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
      have hA_lt : A < d * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hAk; rw [mul_comm] at this; exact this
      have hB_le : d * k ≤ B := (Nat.mul_le_mul_left d hkB).trans (Nat.mul_div_le B d)
      exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
  rw [hcard_eq, Nat.card_Ioc]
  have h1 : B / d ≤ (B - A) / d + A / d + 1 := by
    have hB : B = (B - A) + A := (Nat.sub_add_cancel hAB).symm
    have hlt1 : B - A < ((B - A) / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := B - A) (by omega : 0 < d); linarith
    have hlt2 : A < (A / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := A) (by omega : 0 < d); linarith
    have hsum : B < ((B - A) / d + A / d + 2) * d := by nlinarith
    have hdiv := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsum)
    omega
  exact Nat.sub_le_of_le_add (by omega)

/-- Helper: bound the Bonferroni-weighted non-principal character sum for a single `χ ≠ 1`. -/
private lemma single_char_bonf_sum_bound {C_np : ℝ}
    (hNP : ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 → ∀ (N Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 → 2 ≤ N →
      ∀ (A B : ℕ), A ≤ B → B ≤ N → ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max) →
        (MonotoneOn w (Finset.Ioc A B : Set ℕ) ∨ AntitoneOn w (Finset.Ioc A B : Set ℕ)) →
        ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
          C_np * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ))
    {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) {N Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1)
    (hN : 2 ≤ N) {A B : ℕ} (hAB : A ≤ B) (hBN : B ≤ N)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p.Coprime N) (R : ℕ)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max)
    (hw_bd : ∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max)
    (hw_mono : MonotoneOn w (Finset.Ioc A B : Set ℕ) ∨ AntitoneOn w (Finset.Ioc A B : Set ℕ)) :
    let S_bonf := P.powerset.filter (fun s => s.card ≤ 2 * R)
    let B_ind : ℕ → ℝ := fun u => ∑ s ∈ S_bonf, if (∏ p ∈ s, p) ∣ u then (-1 : ℝ) ^ s.card else 0
    ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))‖ ≤
      C_np * (S_bonf.card : ℝ) * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  intro S_bonf B_ind
  have hswap : (∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))) =
      ∑ s ∈ S_bonf, (-1 : ℂ) ^ s.card *
        ∑ u ∈ ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter (fun u => (∏ p ∈ s, p) ∣ u),
          (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) := by
    dsimp only [B_ind]
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter (s := (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)))]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [mul_assoc]
  rw [hswap]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s ∈ S_bonf,
        ‖(-1 : ℂ) ^ s.card *
          ∑ u ∈ ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter (fun u => (∏ p ∈ s, p) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖
      ≤ ∑ _s ∈ S_bonf, C_np * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hsP : s ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
        set r := ∏ p ∈ s, p
        have hr1 : 1 ≤ r := Finset.one_le_prod fun p hp => (hP p (hsP hp)).1.one_le
        have hr_copN : r.Coprime N := Nat.Coprime.prod_left fun p hp => (hP p (hsP hp)).2.2
        have hr_odd : Odd r := by
          have hodd_prod : ∀ t : Finset ℕ, (∀ p ∈ t, Odd p) → Odd (∏ p ∈ t, p) := by
            intro t ht
            induction t using Finset.induction_on with
            | empty => simp
            | @insert a u ha ih =>
              rw [Finset.prod_insert ha]
              exact (ht a (Finset.mem_insert_self a u)).mul (ih fun p hp => ht p (Finset.mem_insert_of_mem hp))
          refine hodd_prod s fun p hp => ?_
          have hpr := (hP p (hsP hp)).1
          have hgt2 := (hP p (hsP hp)).2.1
          exact hpr.odd_of_ne_two (by omega)
        have hbij : (∑ u ∈ ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter (fun u => r ∣ u),
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
            (z_c ^ ArithmeticFunction.cardFactors r * χ (r : ZMod Q)) *
              ∑ u' ∈ (Finset.Ioc (A / r) (B / r)).filter (fun u' => u'.Coprime N ∧ Even (N * u')),
                (w (r * u') : ℂ) * z_c ^ ArithmeticFunction.cardFactors u' * χ (u' : ZMod Q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun u _ => u / r) ?_ ?_ ?_ ?_
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hu1, hru⟩
            rcases Finset.mem_filter.mp hu1 with ⟨huI, huN, huEv⟩
            rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
            have hmul : r * (u / r) = u := Nat.mul_div_cancel' hru
            have hA_lt : A / r < u / r := by
              by_contra hle; push Not at hle
              have h1 : r * (u / r) ≤ r * (A / r) := Nat.mul_le_mul_left r hle
              have h2 : r * (A / r) ≤ A := Nat.mul_div_le A r
              omega
            have hcop' : (u / r).Coprime N := (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ huN)).2
            have hev' : Even (N * (u / r)) := by
              have h1 : Even (r * (N * (u / r))) := by
                have : r * (N * (u / r)) = N * u := by rw [mul_left_comm, hmul]
                rwa [this]
              rcases (Nat.even_mul.mp h1) with hr_ev | hnu_ev
              · exact absurd hr_ev (Nat.not_even_iff_odd.mpr hr_odd)
              · exact hnu_ev
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, Nat.div_le_div_right huB⟩, hcop', hev'⟩
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
            rw [← h1, ← h2, heq]
          · intro u' hu'
            rcases Finset.mem_filter.mp hu' with ⟨hu'I, hu'N, hu'Ev⟩
            rcases Finset.mem_Ioc.mp hu'I with ⟨hAu', hu'B⟩
            have hA_lt : A < r * u' := by
              have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp hAu'; rw [mul_comm] at this; exact this
            have hB_le : r * u' ≤ B := (Nat.mul_le_mul_left r hu'B).trans (Nat.mul_div_le B r)
            have hev : Even (N * (r * u')) := by
              have : N * (r * u') = r * (N * u') := by ring
              rw [this]; exact hu'Ev.mul_left r
            exact ⟨r * u', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, hr_copN.mul_left hu'N, hev⟩, dvd_mul_right r u'⟩,
              Nat.mul_div_cancel_left u' (by omega)⟩
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hu1, hru⟩
            have hu_pos : 0 < u := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu1).1).1
            have hmul : r * (u / r) = u := Nat.mul_div_cancel' hru
            have hu'_ne : u / r ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
            have hcf : ArithmeticFunction.cardFactors u =
                ArithmeticFunction.cardFactors r + ArithmeticFunction.cardFactors (u / r) := by
              conv_lhs => rw [← hmul]
              exact ArithmeticFunction.cardFactors_mul (by omega) hu'_ne
            have hch : χ (u : ZMod Q) = χ (r : ZMod Q) * χ ((u / r : ℕ) : ZMod Q) := by
              conv_lhs => rw [← hmul]
              rw [Nat.cast_mul, map_mul]
            rw [hmul, hcf, pow_add, hch]; ring
        rw [hbij, norm_mul]
        have hfac_le : ‖z_c ^ ArithmeticFunction.cardFactors r * χ (r : ZMod Q)‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          have ha : ‖z_c‖ ^ ArithmeticFunction.cardFactors r ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
          have hb : ‖χ (r : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          nlinarith [norm_nonneg (χ (r : ZMod Q)), pow_nonneg (norm_nonneg z_c) (ArithmeticFunction.cardFactors r)]
        refine (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)).trans ?_
        rw [one_mul]
        have hmap_mem : ∀ u' ∈ Finset.Ioc (A / r) (B / r), r * u' ∈ Finset.Ioc A B := by
          intro u' hu'
          rcases Finset.mem_Ioc.mp hu' with ⟨hAu', hu'B⟩
          have hA_lt : A < r * u' := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp hAu'; rw [mul_comm] at this; exact this
          exact Finset.mem_Ioc.mpr ⟨hA_lt, (Nat.mul_le_mul_left r hu'B).trans (Nat.mul_div_le B r)⟩
        have hw'_mono : MonotoneOn (fun u' => w (r * u')) (Finset.Ioc (A / r) (B / r) : Set ℕ) ∨
            AntitoneOn (fun u' => w (r * u')) (Finset.Ioc (A / r) (B / r) : Set ℕ) := by
          rcases hw_mono with hmono | hanti
          · exact Or.inl fun a ha b hb hab => hmono (hmap_mem a ha) (hmap_mem b hb) (Nat.mul_le_mul_left r hab)
          · exact Or.inr fun a ha b hb hab => hanti (hmap_mem a ha) (hmap_mem b hb) (Nat.mul_le_mul_left r hab)
        exact hNP z_c hz N Q χ hχ hN (A / r) (B / r) (Nat.div_le_div_right hAB)
          ((Nat.div_le_self B r).trans hBN) (fun u' => w (r * u')) W_max hW
          (fun u' hu' => hw_bd (r * u') (hmap_mem u' hu')) hw'_mono
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Averaged non-principal character sum over `u ∈ Ioc A B` avoiding a finite set `P` of odd primes
coprime to `N`. Splitting `1_{avoid P} = B_R + err` and applying orthogonality backwards on `err`
preserves the `1 / φ(Q)` factor on the main Bonferroni error `(B - A) * S_P^(2R) / (2R)!`. -/
theorem nonprincipal_avg_avoid_primes_bound (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (N Q : ℕ) [NeZero Q], Q.Coprime N → 2 ≤ N →
      ∀ (A B : ℕ), A ≤ B → B ≤ N →
      ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p.Coprime N) →
      ∀ (R : ℕ),
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max) →
        (MonotoneOn w (Finset.Ioc A B : Set ℕ) ∨ AntitoneOn w (Finset.Ioc A B : Set ℕ)) →
        ‖(Q.totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
              χ (N : ZMod Q)⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u),
                  (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
          2 * W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
            ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) +
          C * ((P.powerset.filter (fun s => s.card ≤ 2 * R)).card : ℝ) *
            W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_np, hCnp, hNP⟩ := nonprincipal_char_sum_coprime_even_bound hGRH
  refine ⟨C_np, hCnp, fun z_c hz N Q _ hQN hN A B hAB hBN P hP R w W_max hW hw_bd hw_mono => ?_⟩
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_pos : 0 < Q.totient := Nat.totient_pos.mpr hQpos
  have hphi_posR : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr hphi_pos
  have hphi_ge1 : (1 : ℝ) ≤ (Q.totient : ℝ) := by exact_mod_cast hphi_pos
  have hphi_le_Q : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  set S_bonf := P.powerset.filter (fun s => s.card ≤ 2 * R)
  set U_base := (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))
  set X_np := Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1)
  let B_ind : ℕ → ℝ := fun u => ∑ s ∈ S_bonf, if (∏ p ∈ s, p) ∣ u then (-1 : ℝ) ^ s.card else 0
  let Err_ind : ℕ → ℝ := fun u => (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - B_ind u
  -- Split inner sum into `B_ind` part (`M_part`) and `Err_ind` part (`E_part`)
  let M_part : ℂ := (Q.totient : ℂ)⁻¹ *
      ∑ χ ∈ X_np, χ (N : ZMod Q)⁻¹ *
        ∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))
  let E_part : ℂ := (Q.totient : ℂ)⁻¹ *
      ∑ χ ∈ X_np, χ (N : ZMod Q)⁻¹ *
        ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))
  have hsplit : (Q.totient : ℂ)⁻¹ *
        ∑ χ ∈ X_np, χ (N : ZMod Q)⁻¹ *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) = M_part + E_part := by
    dsimp only [M_part, E_part]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    have hfilt : (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u) =
        U_base.filter (fun u => ∀ p ∈ P, ¬ p ∣ u) := by
      ext u; simp [U_base, and_assoc]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [Err_ind]
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  -- Bound 1: `‖M_part‖`
  have hM_le : ‖M_part‖ ≤ C_np * (S_bonf.card : ℝ) * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
    dsimp only [M_part]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hcard_le : (X_np.card : ℝ) ≤ (Q.totient : ℝ) := by
      have h1 : X_np.card ≤ Fintype.card (DirichletCharacter ℂ Q) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
      have h2 : Fintype.card (DirichletCharacter ℂ Q) = Q.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
      exact_mod_cast (h2 ▸ h1)
    have hsum_le : ‖∑ χ ∈ X_np, χ (N : ZMod Q)⁻¹ *
          ∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))‖ ≤
        (X_np.card : ℝ) * (C_np * (S_bonf.card : ℝ) * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _χ ∈ X_np, (C_np * (S_bonf.card : ℝ) * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
            rw [norm_mul]
            have h1 : ‖χ (N : ZMod Q)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
            have h2 := single_char_bonf_sum_bound hNP hz hχ_ne hN hAB hBN hP R hW hw_bd hw_mono
            exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (Q.totient : ℝ)⁻¹ * ‖∑ χ ∈ X_np, _‖
        ≤ (Q.totient : ℝ)⁻¹ * ((X_np.card : ℝ) * (C_np * (S_bonf.card : ℝ) * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hphi_posR.le)
      _ ≤ (Q.totient : ℝ)⁻¹ * ((Q.totient : ℝ) * (C_np * (S_bonf.card : ℝ) * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (inv_nonneg.mpr hphi_posR.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hphi_posR.ne', one_mul]
  -- Bound 2: `‖E_part‖` by orthogonality backwards
  have hE_le : ‖E_part‖ ≤ 2 * W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
        ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
        ((P.powersetCard (2 * R)).card : ℝ)) := by
    have hE_rew : E_part =
        (∑ u ∈ U_base.filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q)),
          (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)) -
        (Q.totient : ℂ)⁻¹ *
          ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u) := by
      dsimp only [E_part]
      have hswap : (Q.totient : ℂ)⁻¹ *
            ∑ χ ∈ X_np, χ (N : ZMod Q)⁻¹ *
              ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
          ∑ u ∈ U_base,
            ((Q.totient : ℂ)⁻¹ * ∑ χ ∈ X_np, χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q)) *
              ((Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)) := by
        rw [Finset.mul_sum]
        have h1 : ∀ χ ∈ X_np, (Q.totient : ℂ)⁻¹ * (χ (N : ZMod Q)⁻¹ *
              ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))) =
            ∑ u ∈ U_base, (Q.totient : ℂ)⁻¹ * (χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q)) *
              ((Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)) := fun χ _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
      rw [hswap, Finset.sum_filter (s := U_base), Finset.sum_filter (s := U_base),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have horth := indicator_modEq_eq_principal_add_nonprincipal hQN u
      have hsub : (Q.totient : ℂ)⁻¹ * ∑ χ ∈ X_np, χ (N : ZMod Q)⁻¹ * χ (u : ZMod Q) =
          (if (N : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) -
          (Q.totient : ℂ)⁻¹ * (if u.Coprime Q then (1 : ℂ) else 0) := by
        dsimp only [X_np]; linear_combination -horth
      rw [hsub]; split_ifs <;> ring
    have hpt_err : ∀ u ∈ U_base,
        ‖(Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
          W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
      intro u hu
      have huI : u ∈ Finset.Ioc A B := (Finset.mem_filter.mp hu).1
      have hwu := hw_bd u huI
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hwu.1, norm_pow]
      have h1 : |Err_ind u| ≤ ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
        bonferroni_avoid_primes (fun p hp => (hP p hp).1) R u
      have h2 : w u * ‖z_c‖ ^ ArithmeticFunction.cardFactors u ≤ W_max := by
        have ha : ‖z_c‖ ^ ArithmeticFunction.cardFactors u ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
        exact (mul_le_mul hwu.2 ha (by positivity) hW).trans_eq (mul_one _)
      exact (mul_le_mul h1 h2 (mul_nonneg hwu.1 (by positivity))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans_eq (mul_comm _ _)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * R) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmult : ∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      have hrew_prod : ∀ s ∈ P.powersetCard (2 * R),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := fun s _ => by
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
      rw [Finset.sum_congr rfl hrew_prod]
      exact sum_powersetCard_prod_le (fun _ _ => by positivity) (2 * R)
    have hE1 : ‖∑ u ∈ U_base.filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q)),
          (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
        W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
          ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
          ((P.powersetCard (2 * R)).card : ℝ)) := by
      calc _ ≤ ∑ u ∈ U_base.filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q)),
              W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hpt_err u (Finset.mem_filter.mp hu).1)
        _ ≤ ∑ u ∈ (Finset.Ioc A B).filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q)),
              W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ =>
              mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
            rcases Finset.mem_filter.mp hu with ⟨huU, huQ⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huU).1, huQ⟩
        _ = W_max * ∑ s ∈ P.powersetCard (2 * R),
              (((Finset.Ioc A B).filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q) ∧ (∏ p ∈ s, p) ∣ u)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext u; simp [and_assoc]
        _ ≤ W_max * ∑ s ∈ P.powersetCard (2 * R),
              (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
            have hsP := (Finset.mem_powersetCard.mp hs).1
            set d := ∏ p ∈ s, p
            have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP p (hsP hp)).1.one_le
            have hdN : d.Coprime N := Nat.Coprime.prod_left fun p hp => (hP p (hsP hp)).2.2
            have hcnt := card_Ioc_modEq_and_dvd_le hQpos hd1 hdN hAB
            have hcnt' : (((Finset.Ioc A B).filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)).card : ℝ) ≤
                (((B - A) / (Q * d) : ℕ) : ℝ) + 1 := by
              split_ifs at hcnt
              · exact_mod_cast hcnt
              · have : (((Finset.Ioc A B).filter (fun u : ℕ => (N : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)).card : ℝ) = 0 := by
                  exact_mod_cast Nat.eq_zero_of_le_zero hcnt
                rw [this]; positivity
            have hdiv : (((B - A) / (Q * d) : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / ((Q : ℝ) * (d : ℝ)) := by
              rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hQpos) (Nat.cast_pos.mpr hd1))]
              exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (B - A) (Q * d))
            have hphiQ : ((B - A : ℕ) : ℝ) / ((Q : ℝ) * (d : ℝ)) ≤
                ((B - A : ℕ) : ℝ) / (Q.totient : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
              rw [mul_one_div, div_div]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hphi_posR (Nat.cast_pos.mpr hd1))
                (mul_le_mul_of_nonneg_right hphi_le_Q (Nat.cast_nonneg d))
            linarith
        _ = W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
              (∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
              ((P.powersetCard (2 * R)).card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (by positivity)) le_rfl) hW
    have hE2 : ‖(Q.totient : ℂ)⁻¹ *
          ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
        W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
          ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
          ((P.powersetCard (2 * R)).card : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hinner : ‖∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
          W_max * (((B - A : ℕ) : ℝ) *
            ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) := by
        calc _ ≤ ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
                W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hpt_err u (Finset.mem_filter.mp hu).1)
          _ ≤ ∑ u ∈ Finset.Ioc A B,
                W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
                (fun _ _ _ => mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          _ = W_max * ∑ s ∈ P.powersetCard (2 * R),
                (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
              refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
          _ ≤ W_max * ∑ s ∈ P.powersetCard (2 * R),
                (((B - A : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
              have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp =>
                (hP p ((Finset.mem_powersetCard.mp hs).1 hp)).1.one_le
              have h1 : (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) ≤
                  (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) + 1 := by exact_mod_cast card_Ioc_dvd_le hd1 hAB
              have h2 : (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) ≤
                  ((B - A : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
                rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hd1)]
                exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (B - A) (∏ p ∈ s, p))
              linarith
          _ = W_max * (((B - A : ℕ) : ℝ) * (∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
                ((P.powersetCard (2 * R)).card : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg _)) le_rfl) hW
      have hinv1 : (Q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi_ge1
      calc (Q.totient : ℝ)⁻¹ * ‖∑ u ∈ _, _‖
          ≤ (Q.totient : ℝ)⁻¹ * (W_max * (((B - A : ℕ) : ℝ) *
              ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
              ((P.powersetCard (2 * R)).card : ℝ))) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hphi_posR.le)
        _ = W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
              ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
              (Q.totient : ℝ)⁻¹ * ((P.powersetCard (2 * R)).card : ℝ)) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hW
            exact (mul_le_mul_of_nonneg_right hinv1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    rw [hE_rew]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hE1, hE2]
  exact (norm_add_le M_part E_part).trans (by linarith [hM_le, hE_le])

/-- Inclusion-exclusion expansion of the `(J, Avoid)` hit/avoid indicator into pure avoidance indicators. -/
lemma phiJ_indicator_expand_C (hit : ℕ → ℕ → Prop) (J Avoid : Finset ℕ) (u : ℕ) :
    (if (∀ j ∈ J, hit j u) ∧ (∀ j ∈ Avoid, ¬ hit j u) then (1 : ℂ) else 0) =
      ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card * (if ∀ j ∈ J' ∪ Avoid, ¬ hit j u then (1 : ℂ) else 0) := by
  by_cases hAv : ∀ j ∈ Avoid, ¬ hit j u
  · have hif : (if (∀ j ∈ J, hit j u) ∧ (∀ j ∈ Avoid, ¬ hit j u) then (1 : ℂ) else 0) =
        if ∀ j ∈ J, hit j u then (1 : ℂ) else 0 := by split_ifs <;> tauto
    rw [hif]
    have hprod : (if ∀ j ∈ J, hit j u then (1 : ℂ) else 0) =
        ∏ j ∈ J, ((1 : ℂ) + if ¬ hit j u then (-1 : ℂ) else 0) := by
      by_cases hJ : ∀ j ∈ J, hit j u
      · rw [ite_eq_left hJ]
        symm; refine Finset.prod_eq_one fun j hj => by rw [ite_eq_right (not_not.mpr (hJ j hj)), add_zero]
      · rw [ite_eq_right hJ]
        push Not at hJ
        obtain ⟨j₀, hj₀, hnh⟩ := hJ
        symm; exact Finset.prod_eq_zero hj₀ (by rw [ite_eq_left hnh]; norm_num)
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases hJ' : ∀ j ∈ J', ¬ hit j u
    · have hu' : ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun j hj =>
        (Finset.mem_union.mp hj).elim (hJ' j) (hAv j)
      rw [ite_eq_left hu', mul_one]
      calc ∏ j ∈ J', (if ¬ hit j u then (-1 : ℂ) else 0)
          = ∏ _j ∈ J', (-1 : ℂ) := Finset.prod_congr rfl fun j hj => ite_eq_left (hJ' j hj)
        _ = (-1 : ℂ) ^ J'.card := Finset.prod_const _
    · have nhu' : ¬ ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun h => hJ' fun j hj => h j (Finset.mem_union_left _ hj)
      rw [ite_eq_right nhu', mul_zero]
      push Not at hJ'
      obtain ⟨j₀, hj₀, hh⟩ := hJ'
      exact Finset.prod_eq_zero hj₀ (ite_eq_right (not_not.mpr hh))
  · rw [ite_eq_right (fun h => hAv h.2)]
    symm; refine Finset.sum_eq_zero fun J' _ => ?_
    have nhu' : ¬ ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun h => hAv fun j hj => h j (Finset.mem_union_right _ hj)
    rw [ite_eq_right nhu', mul_zero]

/-- Re-indexing bijection from `c ∈ Ioc N₁ N₂` with `d_s ∣ c`, `c ⊥ N`, `Odd c` to
`u ∈ Ioc (N - q * N₂ - 1) (N - q * N₁ - 1)` with `(N : ZMod (q * d_s)) = (u : ZMod (q * d_s))`,
`u ⊥ N`, and `Even (N * u)`. -/
private lemma reindex_prog_sub_mul {N q d N₁ N₂ : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hqN : q.Coprime N) (hq_odd : Odd q) (hN12 : N₁ ≤ N₂) (hqN2 : q * N₂ < N) (g : ℕ → ℂ) :
    (∑ c ∈ ((Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ Odd c)).filter (fun c => d ∣ c),
        g (N - q * c)) =
      ∑ u ∈ ((Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1)).filter (fun u => u.Coprime N ∧ Even (N * u))).filter
          (fun u : ℕ => (N : ZMod (q * d)) = (u : ZMod (q * d))), g u := by
  have hqd_pos : 0 < q * d := Nat.mul_pos hq hd
  refine Finset.sum_bij (fun c _ => N - q * c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc1, hdc⟩
    rcases Finset.mem_filter.mp hc1 with ⟨hcI, hcN, hcodd⟩
    rcases Finset.mem_Ioc.mp hcI with ⟨hN1c, hcN2⟩
    have hc_pos : 1 ≤ c := by omega
    have hqc_lt : q * c < N := lt_of_le_of_lt (Nat.mul_le_mul_left q hcN2) hqN2
    have hlo : N - q * N₂ - 1 < N - q * c := by
      have h1 : q * c ≤ q * N₂ := Nat.mul_le_mul_left q hcN2
      omega
    have hhi : N - q * c ≤ N - q * N₁ - 1 := by
      have h1 : q * N₁ < q * c := Nat.mul_lt_mul_of_pos_left hN1c hq
      omega
    have hce := (coprime_even_sub_mul_iff hN hq hqN hq_odd hc_pos hqc_lt).mp ⟨hcN, hcodd⟩
    have hmod : (N : ZMod (q * d)) = ((N - q * c : ℕ) : ZMod (q * d)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      have hsub : (N - q * c) + q * c = N := Nat.sub_add_cancel hqc_lt.le
      obtain ⟨k, rfl⟩ := hdc
      change N % (q * d) = (N - q * (d * k)) % (q * d)
      have hmul : q * (d * k) = (q * d) * k := by ring
      rw [hmul] at hsub ⊢
      conv_lhs => rw [← hsub]
      rw [Nat.add_mul_mod_self_left]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hce.1, hce.2⟩, hmod⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 : q * c₁ < N := lt_of_le_of_lt (Nat.mul_le_mul_left q (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1).2) hqN2
    have h2 : q * c₂ < N := lt_of_le_of_lt (Nat.mul_le_mul_left q (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1).2) hqN2
    have hqc : q * c₁ = q * c₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq hqc
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu1, huQ⟩
    rcases Finset.mem_filter.mp hu1 with ⟨huI, huN, huEv⟩
    rcases Finset.mem_Ioc.mp huI with ⟨hlo, hhi⟩
    have hu_lt : u < N := by
      have : q * N₁ ≤ q * N₂ := Nat.mul_le_mul_left q hN12
      omega
    have hmod : N ≡ u [MOD q * d] := (ZMod.natCast_eq_natCast_iff N u (q * d)).mp huQ
    have hqd_dvd : q * d ∣ N - u := by
      have : (N - u) % (q * d) = 0 := by
        have hadd : u + (N - u) = N := Nat.add_sub_of_le hu_lt.le
        have h1 : (u % (q * d) + (N - u) % (q * d)) % (q * d) = u % (q * d) := by
          rw [← Nat.add_mod, hadd, hmod]
        have hlt1 : u % (q * d) < q * d := Nat.mod_lt u hqd_pos
        have hlt2 : (N - u) % (q * d) < q * d := Nat.mod_lt (N - u) hqd_pos
        by_cases hs : u % (q * d) + (N - u) % (q * d) < q * d
        · rw [Nat.mod_eq_of_lt hs] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact Nat.dvd_of_mod_eq_zero this
    obtain ⟨k, hk⟩ := hqd_dvd
    set c := d * k
    have hqc_eq : q * c = N - u := by dsimp only [c]; rw [← mul_assoc, ← hk]
    have hN1c : N₁ < c := by
      have h1 : q * N₁ < N - u := by omega
      rw [← hqc_eq] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have hcN2 : c ≤ N₂ := by
      have h1 : N - u ≤ q * N₂ := by omega
      rw [← hqc_eq] at h1
      exact Nat.le_of_mul_le_mul_left h1 hq
    have hqc_lt : q * c < N := lt_of_le_of_lt (Nat.mul_le_mul_left q hcN2) hqN2
    have hu_eq : N - q * c = u := by omega
    have hc_ce := (coprime_even_sub_mul_iff hN hq hqN hq_odd (by omega) hqc_lt).mpr (hu_eq.symm ▸ ⟨huN, huEv⟩)
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hN1c, hcN2⟩, hc_ce.1, hc_ce.2⟩,
      dvd_mul_right d k⟩, hu_eq⟩

/-- Main character decomposition for `z`-rough progression sums with `(J, Avoid)` prime-pool indicator
and `z_c ^ cardFactors u` (`‖z_c‖ ≤ 1`). Separates the Bonferroni-truncated principal-character sum
from the explicit `P1_odd` Bonferroni error, prime-pool Bonferroni error, and GRH non-principal error. -/
theorem rough_prog_char_decomp (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (N z q N₁ N₂ R₁ R₂ : ℕ), 2 ≤ N → 8 ≤ z →
        1 ≤ q → q.Coprime N → (∀ p ∈ q.primeFactors, z < p) →
        N₁ ≤ N₂ → q * N₂ < N →
      ∀ (J Avoid : Finset ℕ) (Pool : ℕ → Finset ℕ) (P_all : Finset ℕ),
        (∀ j ∈ J ∪ Avoid, Pool j ⊆ P_all) →
        (∀ p ∈ P_all, Nat.Prime p ∧ 2 < p ∧ p.Coprime N) →
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1), 0 ≤ w u ∧ w u ≤ W_max) →
        (MonotoneOn w (Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1) : Set ℕ) ∨
         AntitoneOn w (Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1) : Set ℕ)) →
      let F_J : ℕ → ℂ := fun u =>
        if (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ∀ p ∈ Pool j, ¬ p ∣ u)
        then z_c ^ ArithmeticFunction.cardFactors u else 0
      let S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁)
      let A := N - q * N₂ - 1
      let B := N - q * N₁ - 1
      ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p)),
          (w (N - q * c) : ℂ) * F_J (N - q * c)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((q * ∏ p ∈ s, p).totient : ℂ)) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime (N * q * ∏ p ∈ s, p) ∧ Even (N * u)),
            (w u : ℂ) * F_J u‖ ≤
        W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
          (((P1_odd z N).powersetCard (2 * R₁)).card : ℝ)) +
        (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              (S1.card : ℝ) * ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C * (S1.card : ℝ) * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (N : ℝ) ^ (89 / 100 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
  obtain ⟨C_np, hCnp, hAvg⟩ := nonprincipal_avg_avoid_primes_bound hGRH
  refine ⟨C_np, hCnp, fun z_c hz N z q N₁ N₂ R₁ R₂ hN hz8 hq hqN hq_rough hN12 hqN2
    J Avoid Pool P_all hPool_sub hPall w W_max hW hw_bd hw_mono => ?_⟩
  intro F_J S1 A B
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2q : 2 ∣ q := by omega
    have hgt := hq_rough 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2q, by omega⟩)
    omega
  have hAB : A ≤ B := by
    dsimp only [A, B]
    have : q * N₁ ≤ q * N₂ := Nat.mul_le_mul_left q hN12
    omega
  have hBN : B ≤ N := by dsimp only [B]; omega
  have hBA_eq : B - A = q * (N₂ - N₁) := by
    dsimp only [A, B]
    have h1 : q * N₁ ≤ q * N₂ := Nat.mul_le_mul_left q hN12
    rw [Nat.mul_sub]
    omega
  have hP1_pr : ∀ p ∈ P1_odd z N, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  -- Rewrite rough filter using `isRough_iff_odd_avoid_P1_odd`
  set C_base := (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ Odd c)
  have hC_eq : (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p)) =
      C_base.filter (fun c => ∀ p ∈ P1_odd z N, ¬ p ∣ c) := by
    ext c
    simp only [C_base, Finset.mem_filter]
    constructor
    · rintro ⟨hcI, hcN, hrough⟩
      have hc1 : 1 ≤ c := by have := (Finset.mem_Ioc.mp hcI).1; omega
      have h := (isRough_iff_odd_avoid_P1_odd hz8 hc1 hcN).mp hrough
      exact ⟨⟨hcI, hcN, h.1⟩, h.2⟩
    · rintro ⟨⟨hcI, hcN, hodd⟩, hav⟩
      have hc1 : 1 ≤ c := by have := (Finset.mem_Ioc.mp hcI).1; omega
      exact ⟨hcI, hcN, (isRough_iff_odd_avoid_P1_odd hz8 hc1 hcN).mpr ⟨hodd, hav⟩⟩
  -- Step 1: Bonferroni on `c` avoiding `P1_odd z N`
  let B1 : ℕ → ℝ := fun c => ∑ s ∈ S1, if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0
  let Bonf_c : ℂ := ∑ c ∈ C_base, (B1 c : ℂ) * ((w (N - q * c) : ℂ) * F_J (N - q * c))
  have hstep1 : ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p)),
        (w (N - q * c) : ℂ) * F_J (N - q * c)) - Bonf_c‖ ≤
      W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
        (((P1_odd z N).powersetCard (2 * R₁)).card : ℝ)) := by
    rw [hC_eq, Finset.sum_filter]
    dsimp only [Bonf_c]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ c ∈ C_base,
        ‖(if ∀ p ∈ P1_odd z N, ¬ p ∣ c then (w (N - q * c) : ℂ) * F_J (N - q * c) else 0) -
          (B1 c : ℂ) * ((w (N - q * c) : ℂ) * F_J (N - q * c))‖ ≤
        W_max * ∑ s ∈ (P1_odd z N).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 := by
      intro c hc
      have hcI := (Finset.mem_filter.mp hc).1
      rcases Finset.mem_Ioc.mp hcI with ⟨hN1c, hcN2⟩
      have hu_mem : N - q * c ∈ Finset.Ioc A B := by
        dsimp only [A, B]
        have h1 : q * c ≤ q * N₂ := Nat.mul_le_mul_left q hcN2
        have h2 : q * N₁ < q * c := Nat.mul_lt_mul_of_pos_left hN1c hq
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hwu := hw_bd (N - q * c) hu_mem
      have hrew : (if ∀ p ∈ P1_odd z N, ¬ p ∣ c then (w (N - q * c) : ℂ) * F_J (N - q * c) else 0) -
            (B1 c : ℂ) * ((w (N - q * c) : ℂ) * F_J (N - q * c)) =
          (((if ∀ p ∈ P1_odd z N, ¬ p ∣ c then (1 : ℝ) else 0) - B1 c : ℝ) : ℂ) *
            ((w (N - q * c) : ℂ) * F_J (N - q * c)) := by split_ifs <;> push_cast <;> ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hwu.1]
      have h1 := bonferroni_avoid_primes hP1_pr R₁ c
      have hF1 : ‖F_J (N - q * c)‖ ≤ 1 := by
        dsimp only [F_J]; split_ifs
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
        · simp
      have h2 : w (N - q * c) * ‖F_J (N - q * c)‖ ≤ W_max :=
        (mul_le_mul hwu.2 hF1 (norm_nonneg _) hW).trans_eq (mul_one _)
      exact (mul_le_mul h1 h2 (mul_nonneg hwu.1 (norm_nonneg _))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans_eq (mul_comm _ _)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * R₁) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmult : ∑ s ∈ (P1_odd z N).powersetCard (2 * R₁), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        (∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      have hrew_prod : ∀ s ∈ (P1_odd z N).powersetCard (2 * R₁),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := fun s _ => by
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
      rw [Finset.sum_congr rfl hrew_prod]
      exact sum_powersetCard_prod_le (fun _ _ => by positivity) (2 * R₁)
    calc _ ≤ ∑ c ∈ C_base, W_max * ∑ s ∈ (P1_odd z N).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ ≤ ∑ c ∈ Finset.Ioc N₁ N₂, W_max * ∑ s ∈ (P1_odd z N).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ = W_max * ∑ s ∈ (P1_odd z N).powersetCard (2 * R₁),
            (((Finset.Ioc N₁ N₂).filter (fun c => (∏ p ∈ s, p) ∣ c)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
      _ ≤ W_max * ∑ s ∈ (P1_odd z N).powersetCard (2 * R₁),
            (((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
          have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP1_pr p ((Finset.mem_powersetCard.mp hs).1 hp)).one_le
          have h1 : (((Finset.Ioc N₁ N₂).filter (fun c => (∏ p ∈ s, p) ∣ c)).card : ℝ) ≤
              (((N₂ - N₁) / (∏ p ∈ s, p) : ℕ) : ℝ) + 1 := by exact_mod_cast card_Ioc_dvd_le hd1 hN12
          have h2 : (((N₂ - N₁) / (∏ p ∈ s, p) : ℕ) : ℝ) ≤
              ((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
            rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hd1)]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (N₂ - N₁) (∏ p ∈ s, p))
          linarith
      _ = W_max * (((N₂ - N₁ : ℕ) : ℝ) * (∑ s ∈ (P1_odd z N).powersetCard (2 * R₁), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
            (((P1_odd z N).powersetCard (2 * R₁)).card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg _)) le_rfl) hW
  -- Step 2: Expand `Bonf_c` via `reindex_prog_sub_mul` and character orthogonality mod `q * ∏ s`
  set Princ_sum : ℂ := ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((q * ∏ p ∈ s, p).totient : ℂ)) *
      ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime (N * q * ∏ p ∈ s, p) ∧ Even (N * u)),
        (w u : ℂ) * F_J u
  have hBonf_diff : Bonf_c - Princ_sum =
      ∑ s ∈ S1, (-1 : ℂ) ^ s.card *
        (((q * ∏ p ∈ s, p).totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * ∏ p ∈ s, p) => χ ≠ 1),
            χ (N : ZMod (q * ∏ p ∈ s, p))⁻¹ *
              ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
                (w u : ℂ) * F_J u * χ (u : ZMod (q * ∏ p ∈ s, p))) := by
    have hswap : Bonf_c = ∑ s ∈ S1, (-1 : ℂ) ^ s.card *
        ∑ u ∈ ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter
            (fun u : ℕ => (N : ZMod (q * ∏ p ∈ s, p)) = (u : ZMod (q * ∏ p ∈ s, p))),
          (w u : ℂ) * F_J u := by
      dsimp only [Bonf_c, B1]
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
      have h1 : (∑ c ∈ C_base, ((if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0 : ℝ) : ℂ) *
            ((w (N - q * c) : ℂ) * F_J (N - q * c))) =
          (-1 : ℂ) ^ s.card * ∑ c ∈ C_base.filter (fun c => (∏ p ∈ s, p) ∣ c), (w (N - q * c) : ℂ) * F_J (N - q * c) := by
        rw [Finset.mul_sum, Finset.sum_filter (s := C_base)]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> push_cast <;> ring
      rw [h1, reindex_prog_sub_mul (by omega) hq hd1 hqN hq_odd hN12 hqN2 (fun u => (w u : ℂ) * F_J u)]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    set d := ∏ p ∈ s, p
    have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
    have hdN : d.Coprime N := Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsP hp)).2.2.2
    have hQ_pos : 0 < q * d := Nat.mul_pos hq hd1
    have : NeZero (q * d) := ⟨hQ_pos.ne'⟩
    have hQN : (q * d).Coprime N := hqN.mul_left hdN
    set U_base := (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))
    have horth_sum : (∑ u ∈ U_base.filter (fun u : ℕ => (N : ZMod (q * d)) = (u : ZMod (q * d))), (w u : ℂ) * F_J u) =
        ((q * d).totient : ℂ)⁻¹ * (∑ u ∈ U_base.filter (fun u => u.Coprime (q * d)), (w u : ℂ) * F_J u) +
        ((q * d).totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
            χ (N : ZMod (q * d))⁻¹ * ∑ u ∈ U_base, (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) := by
      rw [Finset.sum_filter (s := U_base), Finset.sum_filter (s := U_base)]
      have hrew1 : (∑ u ∈ U_base, if (N : ZMod (q * d)) = (u : ZMod (q * d)) then (w u : ℂ) * F_J u else 0) =
          ∑ u ∈ U_base, (if (N : ZMod (q * d)) = (u : ZMod (q * d)) then (1 : ℂ) else 0) * ((w u : ℂ) * F_J u) :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [hrew1]
      have hsub2 : ∀ u ∈ U_base,
          (if (N : ZMod (q * d)) = (u : ZMod (q * d)) then (1 : ℂ) else 0) * ((w u : ℂ) * F_J u) =
          ((q * d).totient : ℂ)⁻¹ * (if u.Coprime (q * d) then (w u : ℂ) * F_J u else 0) +
          ((q * d).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (N : ZMod (q * d))⁻¹ * ((w u : ℂ) * F_J u * χ (u : ZMod (q * d))) := fun u _ => by
        rw [indicator_modEq_eq_principal_add_nonprincipal hQN u, add_mul]
        congr 1
        · split_ifs <;> ring
        · rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun χ _ => by ring
      rw [Finset.sum_congr rfl hsub2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      congr 2; refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
    have hfilt_cop : U_base.filter (fun u => u.Coprime (q * d)) =
        (Finset.Ioc A B).filter (fun u => u.Coprime (N * q * d) ∧ Even (N * u)) := by
      ext u
      simp only [U_base, Finset.mem_filter]
      constructor
      · rintro ⟨⟨huI, huN, huEv⟩, huqd⟩
        have huNqd : u.Coprime (N * q * d) := by
          rw [mul_assoc]; exact huN.mul_right huqd
        exact ⟨huI, huNqd, huEv⟩
      · rintro ⟨huI, huNqd, huEv⟩
        rw [mul_assoc, Nat.coprime_mul_iff_right] at huNqd
        exact ⟨⟨huI, huNqd.1, huEv⟩, huNqd.2⟩
    rw [horth_sum, hfilt_cop, mul_add]
    have hdiv : (-1 : ℂ) ^ s.card * (((q * d).totient : ℂ)⁻¹ *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime (N * q * d) ∧ Even (N * u)), (w u : ℂ) * F_J u) =
        ((-1 : ℂ) ^ s.card / ((q * d).totient : ℂ)) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime (N * q * d) ∧ Even (N * u)), (w u : ℂ) * F_J u := by
      rw [div_eq_mul_inv]; ring
    rw [hdiv, add_sub_cancel_left]
  -- Step 3: Bound `‖Bonf_c - Princ_sum‖` per `s ∈ S1` by expanding `F_J` over `J' ∈ J.powerset`
  have hstep2 : ‖Bonf_c - Princ_sum‖ ≤
      (2 : ℝ) ^ J.card *
        (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) *
            ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
            (S1.card : ℝ) * ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
         C_np * (S1.card : ℝ) * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
           W_max * (N : ℝ) ^ (89 / 100 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
    rw [hBonf_diff]
    refine (norm_sum_le _ _).trans ?_
    have hper_s : ∀ s ∈ S1,
        ‖(-1 : ℂ) ^ s.card *
          (((q * ∏ p ∈ s, p).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * ∏ p ∈ s, p) => χ ≠ 1),
              χ (N : ZMod (q * ∏ p ∈ s, p))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
                  (w u : ℂ) * F_J u * χ (u : ZMod (q * ∏ p ∈ s, p)))‖ ≤
        (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              ((1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (N : ℝ) ^ (89 / 100 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
      intro s hs
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hs_card : s.card ≤ 2 * R₁ := (Finset.mem_filter.mp hs).2
      set d := ∏ p ∈ s, p
      have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
      have hdN : d.Coprime N := Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsP hp)).2.2.2
      have hqd_cop : q.Coprime d := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpr := hP1_pr p (hsP hp)
        have hpz : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsP hp)).1).2
        refine hpr.coprime_iff_not_dvd.mpr (fun hpq => ?_) |>.symm
        have hgt := hq_rough p (Nat.mem_primeFactors.mpr ⟨hpr, hpq, by omega⟩)
        omega
      have hQ_pos : 0 < q * d := Nat.mul_pos hq hd1
      have : NeZero (q * d) := ⟨hQ_pos.ne'⟩
      have hQN : (q * d).Coprime N := hqN.mul_left hdN
      -- Expand `F_J u` via `phiJ_indicator_expand_C`
      have hFJ_exp :
          ((q * d).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (N : ZMod (q * d))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
                  (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
          ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
            (((q * d).totient : ℂ)⁻¹ *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
                χ (N : ZMod (q * d))⁻¹ *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧
                      ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                    (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d))) := by
        have hinner_u : ∀ χ : DirichletCharacter ℂ (q * d),
            (∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
              (w u : ℂ) * F_J u * χ (u : ZMod (q * d))) =
            ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
              ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧
                  ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d)) := by
          intro χ
          have h1 : ∀ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
              (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
              ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                (if ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u then
                  (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d)) else 0) := by
            intro u _
            have hF_eq : F_J u =
                (∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                  (if ∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0)) *
                z_c ^ ArithmeticFunction.cardFactors u := by
              have h1eq : (if (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u) then (1 : ℂ) else 0) =
                  ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                    (if ∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0) := by
                convert phiJ_indicator_expand_C (fun j u => ∃ p ∈ Pool j, p ∣ u) J Avoid u
              rw [← h1eq]
              dsimp only [F_J]
              have hiff : ((∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ∀ p ∈ Pool j, ¬ p ∣ u)) ↔
                  ((∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u)) :=
                ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj ⟨p, hp, hpu⟩ => h2 j hj p hp hpu⟩,
                 fun ⟨h1, h2⟩ => ⟨h1, fun j hj p hp hpu => h2 j hj ⟨p, hp, hpu⟩⟩⟩
              by_cases h : (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u)
              · rw [if_pos (hiff.mpr h), if_pos h, one_mul]
              · rw [if_neg (mt hiff.mp h), if_neg h, zero_mul]
            rw [hF_eq, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun J' _ => ?_
            have hav_iff : (∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u) ↔ (∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u) :=
              ⟨fun h p hp hpu => by rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩; exact h j hj ⟨p, hpj, hpu⟩,
               fun h j hj ⟨p, hpj, hpu⟩ => h p (Finset.mem_biUnion.mpr ⟨j, hj, hpj⟩) hpu⟩
            simp only [hav_iff]; split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun J' _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          congr 2; ext u; simp [and_assoc]
        have hstepA : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (N : ZMod (q * d))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
                  (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
            ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
                χ (N : ZMod (q * d))⁻¹ *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧
                      ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                    (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d)) := by
          have h1 : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (N : ZMod (q * d))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
                  (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
              ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                (χ (N : ZMod (q * d))⁻¹ *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧
                      ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                    (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d))) := fun χ _ => by
            rw [hinner_u χ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J' _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun J' _ => (Finset.mul_sum _ _ _).symm
        rw [hstepA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => by ring
      rw [hFJ_exp]
      refine (norm_sum_le _ _).trans ?_
      have hphi_mul : ((q * d).totient : ℝ) = (q.totient : ℝ) * (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_mul hqd_cop
      have hBA_div : ((B - A : ℕ) : ℝ) / ((q * d).totient : ℝ) =
          ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / (d.totient : ℝ)) := by
        rw [hBA_eq, Nat.cast_mul, hphi_mul]; ring
      have hQ_le : ((q * d : ℕ) : ℝ) ≤ (q : ℝ) * (z : ℝ) ^ (2 * R₁) := by
        rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
        have hd_le : d ≤ z ^ s.card := by
          calc d = ∏ p ∈ s, p := rfl
            _ ≤ ∏ _p ∈ s, z := Finset.prod_le_prod fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsP hp)).1).2
            _ = z ^ s.card := Finset.prod_const z
        have hd_le2 : d ≤ z ^ (2 * R₁) := hd_le.trans (Nat.pow_le_pow_right (by omega) hs_card)
        exact_mod_cast hd_le2
      have hQ_rpow : ((q * d : ℕ) : ℝ) ^ (1 / 1000 : ℝ) ≤ ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
      calc _ ≤ ∑ _J' ∈ J.powerset,
            (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                ((1 : ℝ) / (d.totient : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
                ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
             C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
               W_max * (N : ℝ) ^ (89 / 100 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun J' hJ' => ?_
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            set P' := (J' ∪ Avoid).biUnion Pool
            have hP'_sub : P' ⊆ P_all := by
              intro p hp
              rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
              have hjU : j ∈ J ∪ Avoid := by
                rcases Finset.mem_union.mp hj with hj1 | hj2
                · exact Finset.mem_union_left _ (Finset.mem_powerset.mp hJ' hj1)
                · exact Finset.mem_union_right _ hj2
              exact hPool_sub j hjU hpj
            have hP'_pr : ∀ p ∈ P', Nat.Prime p ∧ 2 < p ∧ p.Coprime N := fun p hp => hPall p (hP'_sub hp)
            have havg := hAvg z_c hz N (q * d) hQN hN A B hAB hBN P' hP'_pr R₂ w W_max hW hw_bd hw_mono
            have hS_le : ∑ p ∈ P', (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hP'_sub fun _ _ _ => by positivity
            have hcard1 : ((P'.powersetCard (2 * R₂)).card : ℝ) ≤ ((P_all.powersetCard (2 * R₂)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.powersetCard_mono hP'_sub)
            have hcard2 : ((P'.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) ≤
                ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hP'_sub))
            have hpow_le : (∑ p ∈ P', (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ) ≤
                (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS_le _)
                (Nat.cast_nonneg _)
            refine havg.trans (add_le_add ?_ ?_)
            · rw [hBA_div]
              refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hcard1)
                (by positivity)
            · have h1 : C_np * ((P'.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
                  W_max * (N : ℝ) ^ (89 / 100 : ℝ) ≤
                  C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
                  W_max * (N : ℝ) ^ (89 / 100 : ℝ) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcard2 hCnp.le) hW) (by positivity)
              exact mul_le_mul h1 hQ_rpow (by positivity) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ ∑ s ∈ S1, (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              ((1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (N : ℝ) ^ (89 / 100 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) :=
          Finset.sum_le_sum hper_s
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hpull : ∑ s ∈ S1, ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                ((1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) =
              ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hpull]; ring
  -- Combine Step 1 and Step 2
  have htri : (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p)),
        (w (N - q * c) : ℂ) * F_J (N - q * c)) - Princ_sum =
      ((∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p)),
        (w (N - q * c) : ℂ) * F_J (N - q * c)) - Bonf_c) + (Bonf_c - Princ_sum) := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add hstep1 hstep2)

end

end KcOmegaTargetModmV2.CharDecompZ
