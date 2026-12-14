import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWave

open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU.MA

-- Adapted from Goldbach-Proofs (Apache-2.0), ChowlaTypicalLiouvilleCancellation.lean,
-- ChowlaMajor.dyadic_gcd_reduction. The multiplicative phase uses the natural power
-- product identity from MoebiusShiftedPrimesSubexpShift.lean.

private lemma wave_mul (b m g n : ℕ) (hm : 0 < m) (s : ℂ) :
    ((b : ℂ) * m * ((g * n : ℕ) : ℂ)) ^ s =
      (g : ℂ) ^ s * ((b : ℂ) * m * n) ^ s := by
  have hprod : (0 : ℝ) ≤ (b : ℝ) * m * n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_pos.mpr hm).le) (Nat.cast_nonneg n)
  have h := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg g) hprod s
  rw [Nat.cast_mul, show (b : ℂ) * m * (g * n) = (g : ℂ) * (b * m * n) by ring]
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using h

-- For a fixed b and m, divide by g₁ and separate the possible extra endpoint.
set_option maxHeartbeats 800000 in
private lemma wave_row {b m g₁ r'' q Q h N : ℕ}
    (hg₁_pos : 0 < g₁) (hg₁q : g₁ ∣ q) (hg₁N : g₁ ≤ N) (hqh_eq : q * h = g₁ * Q)
    (hbm_cop_q : (b * m).Coprime q) (hr''_cop : r''.Coprime Q)
    (β : ℕ → ℂ) (F : ℕ → ℂ → ℂ) (χ : ℂ)
    (hzero : ∀ n, F n 0 = 0) (hphase : ∀ n z, F (g₁ * n) z = χ * F n z) :
    let N₀ := N / g₁
    let β₁ : ℕ → ℂ := fun n' =>
      if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
    let β₂ : ℕ → ℂ := fun n' =>
      if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
    (∑ n ∈ Ioc N (2 * N), if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0) =
      χ * ((∑ n ∈ Ioc N₀ (2 * N₀), if (b * m * n) % Q = r'' then F n (β₁ n) else 0) +
        ∑ n ∈ Ioc (N₀ + 1) (2 * (N₀ + 1)), if (b * m * n) % Q = r'' then F n (β₂ n) else 0) := by
  intro N₀ β₁ β₂
  have hN₀_pos : 1 ≤ N₀ := Nat.div_pos hg₁N hg₁_pos
  have hmod_iff : ∀ n' : ℕ, (b * m * (g₁ * n')) % (q * h) = g₁ * r'' ↔ (b * m * n') % Q = r'' := fun n' => by
    rw [hqh_eq, show b * m * (g₁ * n') = g₁ * (b * m * n') by ring, Nat.mul_mod_mul_left]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hg₁_pos h, fun h => by rw [h]⟩
  let S_n := (Ioc N (2 * N)).filter (fun n => n.gcd q = g₁)
  have hlhs_filt :
      (∑ n ∈ Ioc N (2 * N), if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0) =
      ∑ n ∈ S_n, if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0 := by
    symm; refine Finset.sum_subset (filter_subset _ _) fun n hn hnot => ?_
    by_cases hmod : (b * m * n) % (q * h) = g₁ * r''
    · exfalso
      have hgcd_qh : (b * m * n).gcd (q * h) = g₁ := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, hqh_eq, Nat.gcd_mul_left, hr''_cop.gcd_eq_one, mul_one]
      have hgcd_q : (b * m * n).gcd q = g₁ := by
        have h1 : g₁ ∣ (b * m * n).gcd q := Nat.dvd_gcd (hgcd_qh ▸ Nat.gcd_dvd_left _ _) hg₁q
        have h2 : (b * m * n).gcd q ∣ g₁ := by
          rw [← hgcd_qh]
          exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right q h))
        exact Nat.dvd_antisymm h2 h1
      have hn_gcd : n.gcd q = g₁ := by
        have h1 := hbm_cop_q.gcd_mul_left_cancel n
        exact h1.symm.trans hgcd_q
      exact hnot (mem_filter.mpr ⟨hn, hn_gcd⟩)
    · simp only [hmod, ↓reduceIte]
  rw [hlhs_filt]
  let S_n' := (Ioc N₀ (2 * N₀ + 1)).filter (fun n' => g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁)
  have hbij_Sn :
      (∑ n ∈ S_n, if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0) =
      χ * (∑ n' ∈ S_n', if (b * m * n') % Q = r'' then F n' (β (g₁ * n')) else 0) := by
    rw [mul_sum]
    symm
    refine Finset.sum_bij (fun n' _ => g₁ * n') ?_ ?_ ?_ ?_
    · intro n' hn'
      rcases (mem_filter.mp hn').2 with ⟨hmem, hgcd⟩
      exact mem_filter.mpr ⟨hmem, hgcd⟩
    · intro a _ c _ heq; exact Nat.eq_of_mul_eq_mul_left hg₁_pos heq
    · intro n hn
      rcases mem_filter.mp hn with ⟨hI, hgcd⟩
      have hdvd : g₁ ∣ n := hgcd ▸ Nat.gcd_dvd_left n q
      refine ⟨n / g₁, mem_filter.mpr ⟨mem_Ioc.mpr ?_, ?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
      · have hI' := mem_Ioc.mp hI
        have hdiv_mod := Nat.div_add_mod N g₁
        have hrem : N % g₁ < g₁ := Nat.mod_lt N hg₁_pos
        have hmul_eq : g₁ * (n / g₁) = n := Nat.mul_div_cancel' hdvd
        constructor
        · by_contra hle; push Not at hle
          have hle1 : g₁ * (n / g₁) ≤ g₁ * N₀ := Nat.mul_le_mul_left g₁ hle
          have hle2 : g₁ * N₀ ≤ N := Nat.mul_div_le N g₁
          omega
        · by_contra hgt; push Not at hgt
          have hgt1 : g₁ * (2 * N₀ + 2) ≤ g₁ * (n / g₁) := Nat.mul_le_mul_left g₁ hgt
          have hN_lt : N < g₁ * (N₀ + 1) := by dsimp only [N₀]; rw [mul_add, mul_one]; omega
          have h2N : 2 * N < g₁ * (2 * N₀ + 2) := by
            have : g₁ * (2 * N₀ + 2) = 2 * (g₁ * (N₀ + 1)) := by ring
            omega
          omega
      · rwa [Nat.mul_div_cancel' hdvd]
      · rwa [Nat.mul_div_cancel' hdvd]
    · intro n' _
      simp only [hmod_iff n', hphase, mul_ite, mul_zero]
  rw [hbij_Sn]
  refine congrArg (χ * ·) ?_
  have hsplit_Ioc : Ioc N₀ (2 * N₀ + 1) = insert (2 * N₀ + 1) (Ioc N₀ (2 * N₀)) := by
    ext x; simp only [mem_Ioc, mem_insert]; omega
  have hnot_mem : 2 * N₀ + 1 ∉ Ioc N₀ (2 * N₀) := by simp only [mem_Ioc]; omega
  have hrhs1 :
      (∑ n' ∈ Ioc N₀ (2 * N₀), if (b * m * n') % Q = r'' then F n' (β₁ n') else 0) =
      ∑ n' ∈ (Ioc N₀ (2 * N₀)).filter (fun n' => g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁),
        if (b * m * n') % Q = r'' then F n' (β (g₁ * n')) else 0 := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun n' hn' => ?_
    by_cases hc : g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ <;>
      simp only [β₁, hn', true_and, hc, ↓reduceIte, hzero, ite_self]
  have hrhs2 :
      (∑ n' ∈ Ioc (N₀ + 1) (2 * (N₀ + 1)), if (b * m * n') % Q = r'' then F n' (β₂ n') else 0) =
      if g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁ then
        if (b * m * (2 * N₀ + 1)) % Q = r'' then F (2 * N₀ + 1) (β (g₁ * (2 * N₀ + 1))) else 0
      else 0 := by
    rw [Finset.sum_eq_single (2 * N₀ + 1)]
    · by_cases hc : g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁ <;>
        simp only [β₂, true_and, hc, ↓reduceIte, hzero, ite_self]
    · intro n' _ hne
      simp [β₂, hne, hzero]
    · intro hnot
      exact absurd (mem_Ioc.mpr (by omega)) hnot
  rw [hrhs1, hrhs2]
  dsimp only [S_n']
  rw [hsplit_Ioc, Finset.filter_insert]
  by_cases hc : g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁
  · rw [ite_eq_left hc, ite_eq_left hc, Finset.sum_insert (fun h => hnot_mem (mem_filter.mp h).1), add_comm]
  · rw [ite_eq_right hc, ite_eq_right hc, add_zero]

private lemma norm_add_sq (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

set_option maxHeartbeats 800000 in
theorem dyadic_gcd_reduction {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {q h M N Z : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hM : 1 ≤ M) (hNq : q ≤ N)
    (j : ℤ) (j_arc : ℤ) (ω t : ℝ) {β : ℕ → ℂ}
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime (q * h))
    (hcop_m : ∀ m ∈ Ioc M (2 * M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q * h))
    (hβ_cop : ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) :
    Pwr P h (q * h) M N Z j q j_arc ω t β ≤
      2 * ∑ g₁ ∈ q.divisors,
        let Q := (q / g₁) * h
        let N₀ := N / g₁
        let β₁ : ℕ → ℂ := fun n' =>
          if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
        let β₂ : ℕ → ℂ := fun n' =>
          if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
        (UnitPwr P h Q M N₀ Z j q j_arc ω t β₁ +
          UnitPwr P h Q M (N₀ + 1) Z j q j_arc ω t β₂) := by
  have hqh_pos : 1 ≤ q * h := Nat.mul_pos hq hh
  rw [Pwr, orthogonal_gcd_split hqh_pos]
  -- Drop divisors d ∣ q * h that do not divide q (G (d * r'') = 0 since b, m, n are coprime to h)
  have hdrop :
      (∑ d ∈ (q * h).divisors, ∑ r'' ∈ (range ((q * h) / d)).filter (fun r'' => r''.Coprime ((q * h) / d)),
          ‖G P h (q * h) M N Z j q j_arc ω t β (d * r'')‖ ^ 2) =
      ∑ g₁ ∈ q.divisors, ∑ r'' ∈ (range ((q / g₁) * h)).filter (fun r'' => r''.Coprime ((q / g₁) * h)),
          ‖G P h (q * h) M N Z j q j_arc ω t β (g₁ * r'')‖ ^ 2 := by
    have hsub : q.divisors ⊆ (q * h).divisors := fun d hd => by
      rcases Nat.mem_divisors.mp hd with ⟨hdq, _⟩
      exact Nat.mem_divisors.mpr ⟨hdq.trans (dvd_mul_right q h), by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine sum_congr rfl fun g₁ hg₁ => ?_
      have hg₁q : g₁ ∣ q := (Nat.mem_divisors.mp hg₁).1
      have hdiv_eq : (q * h) / g₁ = (q / g₁) * h := by
        have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁q (by omega)
        exact Nat.eq_of_mul_eq_mul_left hg₁_pos
          (by rw [Nat.mul_div_cancel' (hg₁q.trans (dvd_mul_right q h)), ← mul_assoc, Nat.mul_div_cancel' hg₁q])
      rw [hdiv_eq]
    · intro d hd hnd
      apply sum_eq_zero; intro r'' _
      have hG0 : G P h (q * h) M N Z j q j_arc ω t β (d * r'') = 0 := by
        unfold G
        refine sum_eq_zero fun b hb => sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
        by_cases hmod : (b * m * n) % (q * h) = d * r''
        · simp only [hmod, ↓reduceIte]
          by_cases hnz : m.Coprime h ∧ GoldbachQuasiRh.q25 Z m ≠ 0 ∧ β n ≠ 0
          · exfalso
            have hd_qh : d ∣ q * h := (Nat.mem_divisors.mp hd).1
            have hcop_prod_h : (b * m * n).Coprime h :=
              (((hcop_b b hb).coprime_dvd_right (dvd_mul_left h q)).mul_left hnz.1).mul_left (hβ_cop n hn hnz.2.2)
            have hd_mod : d ∣ (b * m * n) % (q * h) := ⟨r'', hmod⟩
            have hd_bmn : d ∣ b * m * n := by
              have h1 := Nat.div_add_mod (b * m * n) (q * h)
              rw [← h1]
              exact dvd_add (dvd_mul_of_dvd_left hd_qh _) hd_mod
            have hd_cop_h : d.Coprime h := hcop_prod_h.coprime_dvd_left hd_bmn
            have hd_q : d ∣ q := hd_cop_h.dvd_of_dvd_mul_right hd_qh
            exact hnd (Nat.mem_divisors.mpr ⟨hd_q, by omega⟩)
          · by_cases h1 : m.Coprime h
            · by_cases h2 : GoldbachQuasiRh.q25 Z m = 0
              · simp [h2]
              · have h3 : β n = 0 := by tauto
                simp [h3]
            · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
        · simp only [hmod, ↓reduceIte]
      rw [hG0, norm_zero, sq, mul_zero]
  rw [hdrop, Finset.mul_sum]
  refine sum_le_sum fun g₁ hg₁ => ?_
  dsimp only
  have hg₁q : g₁ ∣ q := (Nat.mem_divisors.mp hg₁).1
  have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁q (by omega)
  have hg₁_le : g₁ ≤ q := Nat.le_of_dvd (by omega) hg₁q
  set Q : ℕ := (q / g₁) * h
  set N₀ : ℕ := N / g₁
  have hqh_eq : q * h = g₁ * Q := by
    dsimp only [Q]; rw [← mul_assoc, Nat.mul_div_cancel' hg₁q]
  let β₁ : ℕ → ℂ := fun n' =>
    if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
  let β₂ : ℕ → ℂ := fun n' =>
    if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
  let χ := (g₁ : ℂ) ^ ((t : ℂ) * Complex.I)
  have hpoint : ∀ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
      G P h (q * h) M N Z j q j_arc ω t β (g₁ * r'') =
        χ * (G P h Q M N₀ Z j q j_arc ω t β₁ r'' +
          G P h Q M (N₀ + 1) Z j q j_arc ω t β₂ r'') := by
    intro r'' hr''
    have hr''_cop : r''.Coprime Q := (mem_filter.mp hr'').2
    unfold G
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    by_cases hm_ok : m.Coprime h ∧ GoldbachQuasiRh.q25 Z m ≠ 0
    · have hbm_cop_q : (b * m).Coprime q :=
        ((hcop_b b hb).coprime_dvd_right (dvd_mul_right q h)).mul_left
          ((hcop_m m hm hm_ok.1 hm_ok.2).coprime_dvd_right (dvd_mul_right q h))
      let c : ℂ := (GoldbachVaughan.jv j b : ℂ) *
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
        ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m)
      let F (n : ℕ) (z : ℂ) := c * z * ((b : ℂ) * m * n) ^ ((t : ℂ) * Complex.I)
      have hmpos : 0 < m := lt_trans hM (mem_Ioc.mp hm).1
      exact wave_row hg₁_pos hg₁q (hg₁_le.trans hNq) hqh_eq hbm_cop_q hr''_cop β F χ
        (by intro n; simp [F]) (by intro n z; unfold F χ; rw [wave_mul b m g₁ n hmpos]; ring)
    · -- α_pure m = 0, so both LHS and RHS are 0
      have hα0 : (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m = 0 := by
        by_cases h1 : m.Coprime h
        · have h2 : GoldbachQuasiRh.q25 Z m = 0 := by tauto
          simp [h2]
        · simp [h1]
      simp only [hα0, mul_zero, zero_mul, ite_self, sum_const_zero, add_zero]
  have hχ : ‖χ‖ = 1 := by
    unfold χ
    rw [Complex.norm_natCast_cpow_of_pos hg₁_pos]
    simp
  unfold UnitPwr
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun r'' hr'' => ?_
  rw [hpoint r'' hr'', norm_mul, hχ, one_mul]
  exact norm_add_sq _ _

end CU.MA
end
