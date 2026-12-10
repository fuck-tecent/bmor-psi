import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine.ZeroSumIdentity

/-!
# Zero-density main term and Littlewood error bound for Conrey (1989)

Proves the uniform asymptotic `|localZeroSum L₀ t - kernG L₀ 0 * log t| ≤ C_A * (log T / log(log T))`
for `t ∈ [√T, T]` and `(1/2) * log T ≤ L₀ ≤ log T`, using `ZetaZeroCountExplicit`,
`MertensGuinandWeilAndLittlewoodS` (Conjunct 1), and finite Abel summation.
-/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Conrey1989

def Nzeta (T : ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0},
    ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)

def Mzeta (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))

def Serr (T : ℝ) : ℝ := Nzeta T - Mzeta T

lemma zeta_RH_strip :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 :=
  fun s h1 h2 h0 => zeta_re_eq_half_of_mem_strip ⟨h1, h2⟩ h0

lemma exists_littlewood_Serr_bound :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ T : ℝ, 10 ≤ T →
      |Serr T| ≤ C_L * Real.log T / Real.log (Real.log T) := by
  have h := (Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS zeta_RH_strip).1
  simpa only [Nzeta, Mzeta, Serr] using h

lemma exists_posZeroFinset (T : ℝ) (hT : 3 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      Nzeta T = ∑ ρ ∈ Z, zetaMult ρ ∧
      |Nzeta T - (Mzeta T + 7 / 8)| ≤ 0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZmem, hZbd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  refine ⟨Z, hZmem, ?_, ?_⟩
  · have hEq_N : Nzeta T = ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      unfold Nzeta
      let e : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} ≃
          {ρ : ℂ // ρ ∈ Z} := Equiv.subtypeEquivRight fun ρ => (hZmem ρ).symm
      rw [← Equiv.tsum_eq e.symm]
      rw [tsum_fintype, ← Finset.sum_attach Z (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rfl
    rw [hEq_N]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hm := (hZmem ρ).mp hρ
    unfold zetaMult
    rw [if_pos ⟨hm.1, hm.2.1⟩]
  · have hEq_N : Nzeta T = ((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
      unfold Nzeta
      let e : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} ≃
          {ρ : ℂ // ρ ∈ Z} := Equiv.subtypeEquivRight fun ρ => (hZmem ρ).symm
      rw [← Equiv.tsum_eq e.symm, tsum_fintype, Nat.cast_sum,
        ← Finset.sum_attach Z (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))]
      rfl
    rw [hEq_N]
    exact hZbd

lemma Nzeta_eq_sum_filter {R T : ℝ} (hR : 3 ≤ R) (hTR : T ≤ R) {Z : Finset ℂ}
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ R ∧ riemannZeta s = 0) :
    Nzeta T = ∑ ρ ∈ Z.filter (fun s => s.im ≤ T), zetaMult ρ := by
  unfold Nzeta
  let ZT : Finset ℂ := Z.filter (fun s => s.im ≤ T)
  have hZT : ∀ s : ℂ, s ∈ ZT ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0 := by
    intro s
    simp only [ZT, Finset.mem_filter, hZ]
    constructor
    · rintro ⟨⟨h1, h2, h3, _, h5⟩, hle⟩; exact ⟨h1, h2, h3, hle, h5⟩
    · rintro ⟨h1, h2, h3, hle, h5⟩; exact ⟨⟨h1, h2, h3, hle.trans hTR, h5⟩, hle⟩
  let e : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} ≃
      {ρ : ℂ // ρ ∈ ZT} := Equiv.subtypeEquivRight fun ρ => (hZT ρ).symm
  rw [← Equiv.tsum_eq e.symm, tsum_fintype,
    ← Finset.sum_attach ZT (fun ρ => zetaMult ρ)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hm := (hZT ρ.1).mp ρ.2
  unfold zetaMult
  rw [if_pos ⟨hm.1, hm.2.1⟩]
  rfl

lemma Nzeta_nonneg (T : ℝ) : 0 ≤ Nzeta T := by
  unfold Nzeta
  exact tsum_nonneg fun _ => Nat.cast_nonneg _

lemma Nzeta_mono : Monotone Nzeta := by
  intro a b hab
  set R : ℝ := max 3 b
  obtain ⟨Z, hZ, _, _⟩ := exists_posZeroFinset R (le_max_left 3 b)
  rw [Nzeta_eq_sum_filter (le_max_left 3 b) (hab.trans (le_max_right 3 b)) hZ,
    Nzeta_eq_sum_filter (le_max_left 3 b) (le_max_right 3 b) hZ]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => zetaMult_nonneg s)
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.trans hab⟩

lemma Mzeta_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt Mzeta (Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) u := by
  unfold Mzeta
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpie : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) u :=
    (hasDerivAt_id' u).div_const (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi * Real.exp 1)) (1 / (2 * Real.pi * Real.exp 1)) u :=
    (hasDerivAt_id' u).div_const (2 * Real.pi * Real.exp 1)
  have h3 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi * Real.exp 1))) (u⁻¹) u := by
    have hd := h2.log (div_ne_zero hu.ne' hpie.ne')
    have hv : 1 / (2 * Real.pi * Real.exp 1) / (u / (2 * Real.pi * Real.exp 1)) = u⁻¹ := by
      field_simp [hu.ne', hpie.ne']
    rwa [hv] at hd
  have hm := h1.mul h3
  have hlog : Real.log (u / (2 * Real.pi * Real.exp 1)) = Real.log (u / (2 * Real.pi)) - 1 := by
    rw [← div_div, Real.log_div (div_ne_zero hu.ne' hpi.ne') (Real.exp_ne_zero 1), Real.log_exp]
  have hv : 1 / (2 * Real.pi) * Real.log (u / (2 * Real.pi * Real.exp 1)) +
      u / (2 * Real.pi) * u⁻¹ = Real.log (u / (2 * Real.pi)) / (2 * Real.pi) := by
    rw [hlog]; field_simp [hu.ne', hpi.ne']; ring
  rwa [hv] at hm

lemma unit_zero_count_le (k : ℕ) (hk : 3 ≤ k) :
    Nzeta ((k + 1 : ℕ) : ℝ) - Nzeta (k : ℝ) ≤ 2 * Real.log ((k + 1 : ℕ) : ℝ) + 12 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 1)
  obtain ⟨_, _, _, hbk⟩ := exists_posZeroFinset (k : ℝ) hk3
  obtain ⟨_, _, _, hbk1⟩ := exists_posZeroFinset ((k + 1 : ℕ) : ℝ) hk1
  have hMdiff : Mzeta ((k + 1 : ℕ) : ℝ) - Mzeta (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hcont : ContinuousOn (fun u : ℝ => Real.log (u / (2 * Real.pi)) / (2 * Real.pi))
        (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      ((Real.continuousOn_log.comp (continuousOn_id.div_const _) fun u hu =>
        ne_of_gt (div_pos (by change (0 : ℝ) < u; linarith [hu.1]) (by positivity))).div_const _)
    have hint : IntervalIntegrable (fun u : ℝ => Real.log (u / (2 * Real.pi)) / (2 * Real.pi))
        volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      rw [← Set.uIcc_of_le hle] at hcont; exact hcont.intervalIntegrable
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by rw [Set.uIcc_of_le hle] at hu; exact Mzeta_deriv (by linarith [hu.1])) hint]
    calc ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log (u / (2 * Real.pi)) / (2 * Real.pi)
        ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log ((k + 1 : ℕ) : ℝ) := by
          refine intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun u hu => ?_
          have hupos : 0 < u := by linarith [hu.1]
          have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          have hlu : Real.log (u / (2 * Real.pi)) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
            refine Real.log_le_log (by positivity) ?_
            calc u / (2 * Real.pi) ≤ u / 1 := div_le_div_of_nonneg_left hupos.le zero_lt_one h2pi
              _ = u := div_one u
              _ ≤ ((k + 1 : ℕ) : ℝ) := hu.2
          have hl_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
          calc Real.log (u / (2 * Real.pi)) / (2 * Real.pi)
              ≤ Real.log ((k + 1 : ℕ) : ℝ) / (2 * Real.pi) :=
                div_le_div_of_nonneg_right hlu (by positivity)
            _ ≤ Real.log ((k + 1 : ℕ) : ℝ) / 1 := div_le_div_of_nonneg_left hl_nn zero_lt_one h2pi
            _ = Real.log ((k + 1 : ℕ) : ℝ) := div_one _
      _ = Real.log ((k + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ k)
  have h1 := (abs_le.mp hbk).1
  have h2 := (abs_le.mp hbk1).2
  have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  linarith

lemma inv_cube_shift_one {a b : ℝ} (hab : |a - b| ≤ 1) :
    1 / (1 + |a| ^ 3) ≤ 32 / (1 + |b| ^ 3) := by
  have hb : |b| ≤ |a| + 1 := by
    have h1 := abs_add_le a (b - a)
    rw [add_sub_cancel] at h1
    have h2 : |b - a| = |a - b| := abs_sub_comm b a
    linarith
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have h1 : 1 + |b| ^ 3 ≤ (1 + |b|) ^ 3 := by nlinarith [sq_nonneg |b|]
  have h2 : (1 + |b|) ^ 3 ≤ (2 + |a|) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h3 : (2 + |a|) ^ 3 ≤ 32 * (1 + |a| ^ 3) := by
    nlinarith [sq_nonneg (|a| - 1), sq_nonneg (|a| - 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma sum_inv_cube_nat_le (M : ℕ) :
    (∑ m ∈ Finset.range M, (1 : ℝ) / (1 + (m : ℝ) ^ 3)) ≤ 3 := by
  have hbound : ∀ m : ℕ, (1 : ℝ) / (1 + (m : ℝ) ^ 3) ≤
      if m = 0 then 1 else if m = 1 then 1 else 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := fun m => by
    split_ifs with h0 h1
    · subst h0; norm_num
    · subst h1; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1p : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      have hdiff : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
        field_simp [hm1p.ne', hmp.ne']; linarith
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hcube : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
        rw [pow_succ (m : ℝ) 2]; nlinarith
      nlinarith
  refine (Finset.sum_le_sum fun m _ => hbound m).trans ?_
  have htele : ∀ k : ℕ, (∑ m ∈ Finset.range k,
      if m = 0 then (1 : ℝ) else if m = 1 then 1 else 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤ 3 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rcases n with _ | _ | n'
      · norm_num
      · norm_num [Finset.sum_range_succ]
      · have hsum_exact : ∀ j : ℕ, (∑ m ∈ Finset.range (j + 2),
            if m = 0 then (1 : ℝ) else if m = 1 then 1 else 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
            3 - 1 / ((j + 1 : ℕ) : ℝ) := by
          intro j
          induction j with
          | zero => norm_num [Finset.sum_range_succ]
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr]
            have hne0 : r + 2 ≠ 0 := by omega
            have hne1 : r + 2 ≠ 1 := by omega
            simp only [hne0, hne1, ite_false]
            have hsub : r + 2 - 1 = r + 1 := by omega
            rw [hsub]
            ring
        rw [hsum_exact (n' + 1)]
        have hpos : (0 : ℝ) ≤ 1 / ((n' + 2 : ℕ) : ℝ) := by positivity
        linarith
  exact htele M

lemma sum_inv_sq_nat_le (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 2 := by
  have hbound : ∀ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      if m = 1 then 1 else 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := fun m hm => by
    rw [Finset.mem_Icc] at hm
    split_ifs with h1
    · subst h1; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1p : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      have hdiff : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
        field_simp [hm1p.ne', hmp.ne']; linarith
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
  refine (Finset.sum_le_sum hbound).trans ?_
  have htele : ∀ k : ℕ, (∑ m ∈ Finset.Icc 1 k,
      if m = 1 then (1 : ℝ) else 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rcases n with _ | n'
      · norm_num
      · have hsum_exact : ∀ j : ℕ, (∑ m ∈ Finset.Icc 1 (j + 1),
            if m = 1 then (1 : ℝ) else 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
            2 - 1 / ((j + 1 : ℕ) : ℝ) := by
          intro j
          induction j with
          | zero => norm_num
          | succ r ihr =>
            have hI : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
              ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ihr]
            have hne1 : r + 2 ≠ 1 := by omega
            simp only [hne1, ite_false]
            have hsub : r + 2 - 1 = r + 1 := by omega
            rw [hsub]; ring
        rw [hsum_exact (n' + 1)]
        have hpos : (0 : ℝ) ≤ 1 / ((n' + 2 : ℕ) : ℝ) := by positivity
        linarith
  exact htele M

lemma sum_zetaMult_pos_inv_cube_le :
    ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ t : ℝ, 10 ≤ t →
      (∑' z : ℂ, if 0 < z.im then zetaMult z / (1 + |z.im - t| ^ 3) else 0) ≤ C_p * Real.log t := by
  refine ⟨Nzeta 3 + 12000, by linarith [Nzeta_nonneg 3], fun t ht => ?_⟩
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he : Real.exp 1 ≤ t := le_trans Real.exp_one_lt_d9.le (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he
  have hsum_pos : Summable (fun z : ℂ => if 0 < z.im then zetaMult z / (1 + |z.im - t| ^ 3) else 0) := by
    refine Summable.of_nonneg_of_le (fun z => by
        split_ifs
        · exact div_nonneg (zetaMult_nonneg z) (by positivity)
        · exact le_rfl) (fun z => ?_)
      (summable_zetaMult_inv_cube_shift t)
    split_ifs
    · exact le_rfl
    · exact div_nonneg (zetaMult_nonneg z) (by positivity)
  refine hsum_pos.tsum_le_of_sum_le fun S => ?_
  set R_nat : ℕ := max 4 (S.sup (fun z => ⌈z.im⌉₊) + 1)
  have hR3 : (3 : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast (by omega : 3 ≤ R_nat)
  obtain ⟨ZR, hZR, _, _⟩ := exists_posZeroFinset (R_nat : ℝ) hR3
  have hS_le_ZR : (∑ z ∈ S, if 0 < z.im then zetaMult z / (1 + |z.im - t| ^ 3) else 0) ≤
      ∑ z ∈ ZR, zetaMult z / (1 + |z.im - t| ^ 3) := by
    have hsub : S.filter (fun z => 0 < z.im ∧ 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) ⊆ ZR := fun z hz => by
      simp only [Finset.mem_filter] at hz
      rw [hZR]
      have hle_sup : ⌈z.im⌉₊ ≤ S.sup (fun w => ⌈w.im⌉₊) := Finset.le_sup (f := fun w : ℂ => ⌈w.im⌉₊) hz.1
      have hle_R : z.im ≤ (R_nat : ℝ) := by
        calc z.im ≤ (⌈z.im⌉₊ : ℝ) := Nat.le_ceil z.im
          _ ≤ (R_nat : ℝ) := by exact_mod_cast (by omega : ⌈z.im⌉₊ ≤ R_nat)
      exact ⟨hz.2.2.1, hz.2.2.2.1, hz.2.1, hle_R, hz.2.2.2.2⟩
    calc (∑ z ∈ S, if 0 < z.im then zetaMult z / (1 + |z.im - t| ^ 3) else 0)
        = ∑ z ∈ S.filter (fun z => 0 < z.im ∧ 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0),
            zetaMult z / (1 + |z.im - t| ^ 3) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h1 : 0 < z.im
          · rw [if_pos h1]
            by_cases h2 : 0 < z.im ∧ 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0
            · rw [if_pos h2]
            · rw [if_neg h2]
              have hz0 : zetaMult z = 0 := by
                unfold zetaMult
                split_ifs with hstrip
                · have hne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hstrip; linarith [hstrip.2]
                  have hnz : riemannZeta z ≠ 0 := fun hζ => h2 ⟨h1, hstrip.1, hstrip.2, hζ⟩
                  rw [analyticOrderNatAt_zeta_eq_zero_of_ne_zero hne1 hnz]; rfl
                · rfl
              rw [hz0, zero_div]
          · rw [if_neg h1, if_neg (fun h => h1 h.1)]
      _ ≤ ∑ z ∈ ZR, zetaMult z / (1 + |z.im - t| ^ 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
            div_nonneg (zetaMult_nonneg z) (by positivity)
  refine hS_le_ZR.trans ?_
  set d : ℕ := ⌊t⌋₊
  have hd_le : (d : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht_lt : t < (d : ℝ) + 1 := Nat.lt_floor_add_one t
  have hd10 : 10 ≤ d := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast ht)
  let Z3 : Finset ℂ := ZR.filter (fun z => z.im ≤ 3)
  let Zk : ℕ → Finset ℂ := fun k => ZR.filter (fun z => (k : ℝ) < z.im ∧ z.im ≤ ((k + 1 : ℕ) : ℝ))
  have hpart : ∑ z ∈ ZR, zetaMult z / (1 + |z.im - t| ^ 3) =
      (∑ z ∈ Z3, zetaMult z / (1 + |z.im - t| ^ 3)) +
      ∑ k ∈ Finset.Icc 3 (R_nat - 1), ∑ z ∈ Zk k, zetaMult z / (1 + |z.im - t| ^ 3) := by
    have hdisj : (Finset.Icc 3 (R_nat - 1) : Set ℕ).PairwiseDisjoint Zk := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro z hzi hzj
      simp only [Zk, Finset.mem_filter] at hzi hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
        linarith [hzi.2.2, hzj.2.1]
      · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
        linarith [hzj.2.2, hzi.2.1]
    have hdisj3 : Disjoint Z3 ((Finset.Icc 3 (R_nat - 1)).biUnion Zk) := by
      rw [Finset.disjoint_left]
      intro z hz3 hzU
      simp only [Z3, Finset.mem_filter, Finset.mem_biUnion, Zk, Finset.mem_Icc] at hz3 hzU
      rcases hzU with ⟨k, hk, _, hlt, _⟩
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith [hz3.2]
    have hunion : ZR = Z3 ∪ (Finset.Icc 3 (R_nat - 1)).biUnion Zk := by
      ext z
      simp only [Finset.mem_union, Z3, Finset.mem_filter, Finset.mem_biUnion, Zk, Finset.mem_Icc]
      constructor
      · intro hz
        by_cases hle3 : z.im ≤ 3
        · exact Or.inl ⟨hz, hle3⟩
        · right
          have hgt3 : 3 < z.im := lt_of_not_ge hle3
          have hleR : z.im ≤ (R_nat : ℝ) := ((hZR z).mp hz).2.2.2.1
          set k : ℕ := ⌈z.im⌉₊ - 1
          have hceil_ge4 : 4 ≤ ⌈z.im⌉₊ := by
            by_contra hlt4
            have hle3' : ⌈z.im⌉₊ ≤ 3 := by omega
            have : z.im ≤ 3 := (Nat.le_ceil z.im).trans (by exact_mod_cast hle3')
            linarith
          have hceil_le : ⌈z.im⌉₊ ≤ R_nat := Nat.ceil_le.mpr hleR
          have hk1_eq : k + 1 = ⌈z.im⌉₊ := Nat.sub_add_cancel (by omega)
          have hk_lt : (k : ℝ) < z.im := by
            by_contra hge
            have hle_k : z.im ≤ (k : ℝ) := le_of_not_gt hge
            have : ⌈z.im⌉₊ ≤ k := Nat.ceil_le.mpr hle_k
            omega
          refine ⟨k, ⟨by omega, by omega⟩, hz, hk_lt, ?_⟩
          rw [hk1_eq]; exact Nat.le_ceil z.im
      · rintro (⟨hz, _⟩ | ⟨_, _, hz, _, _⟩) <;> exact hz
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj3, Finset.sum_biUnion hdisj]
  rw [hpart]
  have hZ3_le : ∑ z ∈ Z3, zetaMult z / (1 + |z.im - t| ^ 3) ≤ Nzeta 3 := by
    have h1 : ∑ z ∈ Z3, zetaMult z / (1 + |z.im - t| ^ 3) ≤ ∑ z ∈ Z3, zetaMult z := by
      refine Finset.sum_le_sum fun z _ => ?_
      exact div_le_self (zetaMult_nonneg z) (by linarith [pow_nonneg (abs_nonneg (z.im - t)) 3])
    rw [← Nzeta_eq_sum_filter hR3 hR3 hZR] at h1
    exact h1
  have hZk_le : ∀ k ∈ Finset.Icc 3 (R_nat - 1),
      (∑ z ∈ Zk k, zetaMult z / (1 + |z.im - t| ^ 3)) ≤
        (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) := fun k hk => by
    rw [Finset.mem_Icc] at hk
    have hpt : ∀ z ∈ Zk k, zetaMult z / (1 + |z.im - t| ^ 3) ≤
        zetaMult z * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) := fun z hz => by
      simp only [Zk, Finset.mem_filter] at hz
      have hz22 : z.im ≤ (k : ℝ) + 1 := by exact_mod_cast hz.2.2
      have hdiff : |(z.im - t) - ((k : ℝ) - (d : ℝ))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hz.2.1, hz22, hd_le, ht_lt]
      have hinv := inv_cube_shift_one hdiff
      rw [div_eq_mul_inv]
      have hinv' : (1 + |z.im - t| ^ 3)⁻¹ ≤ 32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3) := by
        simpa only [one_div] using hinv
      exact mul_le_mul_of_nonneg_left hinv' (zetaMult_nonneg z)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    have hcnt : ∑ z ∈ Zk k, zetaMult z = Nzeta ((k + 1 : ℕ) : ℝ) - Nzeta (k : ℝ) := by
      have hle_k1 : ((k + 1 : ℕ) : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ R_nat)
      have hle_k : (k : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast (by omega : k ≤ R_nat)
      rw [Nzeta_eq_sum_filter hR3 hle_k1 hZR, Nzeta_eq_sum_filter hR3 hle_k hZR]
      have hsplit_k : ZR.filter (fun s => s.im ≤ ((k + 1 : ℕ) : ℝ)) =
          ZR.filter (fun s => s.im ≤ (k : ℝ)) ∪ Zk k := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Zk]
        constructor
        · rintro ⟨hs, hle⟩
          by_cases h : s.im ≤ (k : ℝ)
          · exact Or.inl ⟨hs, h⟩
          · exact Or.inr ⟨hs, lt_of_not_ge h, hle⟩
        · rintro (⟨hs, hle⟩ | ⟨hs, _, hle⟩)
          · exact ⟨hs, hle.trans (by exact_mod_cast Nat.le_succ k)⟩
          · exact ⟨hs, hle⟩
      have hdisj_k : Disjoint (ZR.filter (fun s => s.im ≤ (k : ℝ))) (Zk k) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_filter, Zk] at h1 h2; linarith [h1.2, h2.2.1]
      rw [hsplit_k, Finset.sum_union hdisj_k]; ring
    rw [hcnt]
    exact mul_le_mul_of_nonneg_right (unit_zero_count_le k hk.1) (by positivity)
  have hsum_k : (∑ k ∈ Finset.Icc 3 (R_nat - 1), ∑ z ∈ Zk k, zetaMult z / (1 + |z.im - t| ^ 3)) ≤
      12000 * Real.log t := by
    refine (Finset.sum_le_sum hZk_le).trans ?_
    have hsplit_2d : (∑ k ∈ Finset.Icc 3 (R_nat - 1),
          (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))) ≤
        (∑ k ∈ (Finset.Icc 3 (R_nat - 1)).filter (fun k => k ≤ 2 * d),
          (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))) +
        (∑ k ∈ (Finset.Icc 3 (R_nat - 1)).filter (fun k => ¬k ≤ 2 * d),
          (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    refine hsplit_2d.trans ?_
    have hnear : (∑ k ∈ (Finset.Icc 3 (R_nat - 1)).filter (fun k => k ≤ 2 * d),
          (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))) ≤
        9000 * Real.log t := by
      have hlog_bd : ∀ k : ℕ, k ≤ 2 * d → 2 * Real.log ((k + 1 : ℕ) : ℝ) + 12 ≤ 20 * Real.log t := fun k hk => by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ t ^ 2 := by
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * t + 1 := by
            have : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk
            push_cast; linarith
          nlinarith
        have hlog1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log t := by
          calc Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) hk_le
            _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
        linarith
      have h1 : (∑ k ∈ (Finset.Icc 3 (R_nat - 1)).filter (fun k => k ≤ 2 * d),
            (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))) ≤
          (640 * Real.log t) * ∑ k ∈ Finset.range (2 * d + 1), 1 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3) := by
        rw [Finset.mul_sum]
        have hsub : (Finset.Icc 3 (R_nat - 1)).filter (fun k => k ≤ 2 * d) ⊆ Finset.range (2 * d + 1) := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        refine (Finset.sum_le_sum fun k hk => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        simp only [Finset.mem_filter] at hk
        have hl := hlog_bd k hk.2
        calc (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))
            ≤ (20 * Real.log t) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) :=
              mul_le_mul_of_nonneg_right hl (by positivity)
          _ = (640 * Real.log t) * (1 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) := by ring
      have h2 : ∑ k ∈ Finset.range (2 * d + 1), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3) ≤ 6 := by
        have hsplit : ∑ k ∈ Finset.range (2 * d + 1), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3) =
            (∑ k ∈ (Finset.range (2 * d + 1)).filter (fun k => k ≤ d), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) +
            (∑ k ∈ (Finset.range (2 * d + 1)).filter (fun k => ¬k ≤ d), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        have hA : (∑ k ∈ (Finset.range (2 * d + 1)).filter (fun k => k ≤ d), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) ≤ 3 := by
          have heq : (∑ k ∈ (Finset.range (2 * d + 1)).filter (fun k => k ≤ d), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) =
              ∑ m ∈ Finset.range (d + 1), (1 : ℝ) / (1 + (m : ℝ) ^ 3) := by
            refine Finset.sum_nbij' (fun k => d - k) (fun m => d - m) ?_ ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
            · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
            · intro k hk; simp only [Finset.mem_filter] at hk; omega
            · intro m hm; simp only [Finset.mem_range] at hm; omega
            · intro k hk
              simp only [Finset.mem_filter] at hk
              have hcast : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hk.2
              rw [hcast, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.2))]
          rw [heq]; exact sum_inv_cube_nat_le (d + 1)
        have hB : (∑ k ∈ (Finset.range (2 * d + 1)).filter (fun k => ¬k ≤ d), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) ≤ 3 := by
          have heq : (∑ k ∈ (Finset.range (2 * d + 1)).filter (fun k => ¬k ≤ d), (1 : ℝ) / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) =
              ∑ m ∈ Finset.Icc 1 d, (1 : ℝ) / (1 + (m : ℝ) ^ 3) := by
            refine Finset.sum_nbij' (fun k => k - d) (fun m => d + m) ?_ ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
            · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
            · intro k hk; simp only [Finset.mem_filter] at hk; omega
            · intro m hm; simp only [Finset.mem_Icc] at hm; omega
            · intro k hk
              simp only [Finset.mem_filter, not_le] at hk
              have hcast : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := Nat.cast_sub hk.2.le
              rw [hcast, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.2.le))]
          rw [heq]
          have hsub : Finset.Icc 1 d ⊆ Finset.range (d + 1) := by
            intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_inv_cube_nat_le (d + 1))
        linarith
      nlinarith
    have hfar : (∑ k ∈ (Finset.Icc 3 (R_nat - 1)).filter (fun k => ¬k ≤ 2 * d),
          (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))) ≤
        2000 * Real.log t := by
      have hterm_far : ∀ k ∈ (Finset.Icc 3 (R_nat - 1)).filter (fun k => ¬k ≤ 2 * d),
          (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3)) ≤
            900 * (1 / (k : ℝ) ^ 2) := fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_Icc, not_le] at hk
        have hk_ge21 : 21 ≤ k := by omega
        have hkr : (21 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge21
        have hlog_le : 2 * Real.log ((k + 1 : ℕ) : ℝ) + 12 ≤ 3 * (k : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
          have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
          linarith
        have hdiff_ge : (k : ℝ) / 2 ≤ |(k : ℝ) - (d : ℝ)| := by
          have h2d : 2 * (d : ℝ) < (k : ℝ) := by exact_mod_cast hk.2
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hden : (k : ℝ) ^ 3 / 8 ≤ 1 + |(k : ℝ) - (d : ℝ)| ^ 3 := by
          have hc := pow_le_pow_left₀ (by positivity) hdiff_ge 3
          have : ((k : ℝ) / 2) ^ 3 = (k : ℝ) ^ 3 / 8 := by ring
          linarith
        have hinv : 32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3) ≤ 256 / (k : ℝ) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc (2 * Real.log ((k + 1 : ℕ) : ℝ) + 12) * (32 / (1 + |(k : ℝ) - (d : ℝ)| ^ 3))
            ≤ (3 * (k : ℝ)) * (256 / (k : ℝ) ^ 3) := mul_le_mul hlog_le hinv (by positivity) (by positivity)
          _ = 768 * (1 / (k : ℝ) ^ 2) := by field_simp [(by linarith : (k : ℝ) ≠ 0)]; ring
          _ ≤ 900 * (1 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hsub : (Finset.Icc 3 (R_nat - 1)).filter (fun k => ¬k ≤ 2 * d) ⊆ Finset.Icc 1 R_nat := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
      have hle := (Finset.sum_le_sum hterm_far).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      rw [← Finset.mul_sum] at hle
      have hsq := sum_inv_sq_nat_le R_nat
      nlinarith
    linarith
  have hN3_nn : 0 ≤ Nzeta 3 := Nzeta_nonneg 3
  nlinarith


lemma sum_zetaMult_nonpos_inv_cube_le {t : ℝ} (ht : 0 ≤ t) :
    (∑' z : ℂ, if z.im ≤ 0 then zetaMult z / (1 + |z.im - t| ^ 3) else 0) ≤
      ∑' z : ℂ, zetaMult z / (1 + |z.im - 0| ^ 3) := by
  have hsum0 := summable_zetaMult_inv_cube_shift 0
  have hle : ∀ z : ℂ, (if z.im ≤ 0 then zetaMult z / (1 + |z.im - t| ^ 3) else 0) ≤
      zetaMult z / (1 + |z.im - 0| ^ 3) := fun z => by
    split_ifs with hz
    · refine div_le_div_of_nonneg_left (zetaMult_nonneg z) (by positivity) ?_
      have habs : |z.im - 0| ≤ |z.im - t| := by
        rw [sub_zero, abs_of_nonpos hz, abs_of_nonpos (by linarith)]
        linarith
      have hc := pow_le_pow_left₀ (abs_nonneg _) habs 3
      linarith
    · exact div_nonneg (zetaMult_nonneg z) (by positivity)
  have hsum1 : Summable (fun z : ℂ => if z.im ≤ 0 then zetaMult z / (1 + |z.im - t| ^ 3) else 0) := by
    refine Summable.of_nonneg_of_le (fun z => ?_) hle hsum0
    split_ifs
    · exact div_nonneg (zetaMult_nonneg z) (by positivity)
    · exact le_rfl
  exact Summable.tsum_le_tsum hle hsum1 hsum0

lemma abs_localZeroSum_sub_posChi0_le :
    ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ T L₀ t : ℝ, Real.exp 10 ≤ T → Real.log T / 2 ≤ L₀ → L₀ ≤ Real.log T →
      Real.sqrt T ≤ t → t ≤ T →
      |localZeroSum L₀ t - kernG L₀ 0 * (∑' z : ℂ, if 0 < z.im then zetaMult z * hatChi0 (z.im - t) else 0)| ≤ C_r := by
  obtain ⟨C_p, hCp_nn, hCp⟩ := sum_zetaMult_pos_inv_cube_le
  set C_0 : ℝ := ∑' z : ℂ, zetaMult z / (1 + |z.im - 0| ^ 3)
  have hC0_nn : 0 ≤ C_0 := tsum_nonneg fun z => div_nonneg (zetaMult_nonneg z) (by positivity)
  refine ⟨20000000 * C_0 + 200000000 * C_p + 100000000 * C_0, by positivity, fun T L₀ t hT hLlo _ htlo hthi => ?_⟩
  have hlogT : 10 ≤ Real.log T := by
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 10) hT
  have hL4 : 4 ≤ L₀ := by linarith
  have hLpos : 0 < L₀ := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hT
  have ht10 : 10 ≤ t := by
    have hsq : Real.exp 5 ≤ Real.sqrt T := by
      have h1 : Real.exp 5 ^ 2 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← Real.sqrt_sq (Real.exp_pos 5).le, h1]
      exact Real.sqrt_le_sqrt hT
    have he5 : (10 : ℝ) ≤ Real.exp 5 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h5 : (2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      rw [← Real.exp_nat_mul] at h5
      norm_num at h5; linarith
    linarith
  have hsum_chi := summable_zetaMult_mul_of_cubic (C := 20000000) (by positivity) abs_hatChi0_le t
  have hsum_diff := summable_zetaMult_mul_of_cubic (C := 100000000 / L₀) (by positivity)
    (fun v => by have h := abs_hatReal_G0Diff_le hL4 v; rwa [← div_div] at h) t
  have hsum_chi_pos : Summable (fun z : ℂ => if 0 < z.im then zetaMult z * hatChi0 (z.im - t) else 0) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hsum_chi.norm)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hsum_chi_neg : Summable (fun z : ℂ => if z.im ≤ 0 then zetaMult z * hatChi0 (z.im - t) else 0) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hsum_chi.norm)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hsplit_loc : localZeroSum L₀ t - kernG L₀ 0 * (∑' z : ℂ, if 0 < z.im then zetaMult z * hatChi0 (z.im - t) else 0) =
      kernG L₀ 0 * (∑' z : ℂ, if z.im ≤ 0 then zetaMult z * hatChi0 (z.im - t) else 0) +
      ∑' z : ℂ, zetaMult z * hatReal (G0Diff L₀) (z.im - t) := by
    unfold localZeroSum
    have hG0 : (∑' z : ℂ, zetaMult z * hatReal (G0 L₀) (z.im - t)) =
        kernG L₀ 0 * (∑' z : ℂ, zetaMult z * hatChi0 (z.im - t)) +
        ∑' z : ℂ, zetaMult z * hatReal (G0Diff L₀) (z.im - t) := by
      rw [← tsum_mul_left, ← Summable.tsum_add (hsum_chi.mul_left _) hsum_diff]
      refine tsum_congr fun z => ?_
      rw [hatReal_G0_eq_split hL4]; ring
    have hchi_split : (∑' z : ℂ, zetaMult z * hatChi0 (z.im - t)) =
        (∑' z : ℂ, if 0 < z.im then zetaMult z * hatChi0 (z.im - t) else 0) +
        (∑' z : ℂ, if z.im ≤ 0 then zetaMult z * hatChi0 (z.im - t) else 0) := by
      rw [← Summable.tsum_add hsum_chi_pos hsum_chi_neg]
      refine tsum_congr fun z => ?_
      by_cases hz : 0 < z.im
      · rw [if_pos hz, if_neg (not_le.mpr hz), add_zero]
      · rw [if_neg hz, if_pos (le_of_not_gt hz), zero_add]
    rw [hG0, hchi_split]; ring
  rw [hsplit_loc]
  refine (abs_add_le _ _).trans ?_
  have hk0_nn : 0 ≤ kernG L₀ 0 := kernG_nonneg hLpos 0
  have hk0_le1 : kernG L₀ 0 ≤ 1 := (kernG_zero_bounds hL4).2
  have hpart1 : |kernG L₀ 0 * (∑' z : ℂ, if z.im ≤ 0 then zetaMult z * hatChi0 (z.im - t) else 0)| ≤
      20000000 * C_0 := by
    rw [abs_mul, abs_of_nonneg hk0_nn]
    have hnorm := norm_tsum_le_tsum_norm hsum_chi_neg.norm
    rw [Real.norm_eq_abs] at hnorm
    have hbd_neg : (∑' z : ℂ, ‖if z.im ≤ 0 then zetaMult z * hatChi0 (z.im - t) else 0‖) ≤
        20000000 * ∑' z : ℂ, if z.im ≤ 0 then zetaMult z / (1 + |z.im - t| ^ 3) else 0 := by
      rw [← tsum_mul_left]
      have hdom : Summable (fun z : ℂ => 20000000 * (if z.im ≤ 0 then zetaMult z / (1 + |z.im - t| ^ 3) else 0)) :=
        (Summable.of_nonneg_of_le (fun z => by
            split_ifs
            · exact div_nonneg (zetaMult_nonneg z) (by positivity)
            · exact le_rfl)
          (fun z => by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (zetaMult_nonneg z) (by positivity))
          (summable_zetaMult_inv_cube_shift t)).mul_left _
      refine Summable.tsum_le_tsum (fun z => ?_) hsum_chi_neg.norm hdom
      split_ifs with hz
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zetaMult_nonneg z)]
        calc zetaMult z * |hatChi0 (z.im - t)| ≤ zetaMult z * (20000000 / (1 + |z.im - t| ^ 3)) :=
              mul_le_mul_of_nonneg_left (abs_hatChi0_le _) (zetaMult_nonneg z)
          _ = 20000000 * (zetaMult z / (1 + |z.im - t| ^ 3)) := by ring
      · simp
    have hneg_le := sum_zetaMult_nonpos_inv_cube_le (by linarith : 0 ≤ t)
    have htot1 : |∑' z : ℂ, if z.im ≤ 0 then zetaMult z * hatChi0 (z.im - t) else 0| ≤ 20000000 * C_0 :=
      hnorm.trans (hbd_neg.trans (mul_le_mul_of_nonneg_left hneg_le (by norm_num)))
    exact (mul_le_mul hk0_le1 htot1 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hpart2 : |∑' z : ℂ, zetaMult z * hatReal (G0Diff L₀) (z.im - t)| ≤
      200000000 * C_p + 100000000 * C_0 := by
    have hnorm := norm_tsum_le_tsum_norm hsum_diff.norm
    rw [Real.norm_eq_abs] at hnorm
    have hbd : (∑' z : ℂ, ‖zetaMult z * hatReal (G0Diff L₀) (z.im - t)‖) ≤
        (100000000 / L₀) * ∑' z : ℂ, zetaMult z / (1 + |z.im - t| ^ 3) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun z => ?_) hsum_diff.norm ((summable_zetaMult_inv_cube_shift t).mul_left _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zetaMult_nonneg z)]
      have h1 := abs_hatReal_G0Diff_le hL4 (z.im - t)
      calc zetaMult z * |hatReal (G0Diff L₀) (z.im - t)|
          ≤ zetaMult z * (100000000 / (L₀ * (1 + |z.im - t| ^ 3))) :=
            mul_le_mul_of_nonneg_left h1 (zetaMult_nonneg z)
        _ = (100000000 / L₀) * (zetaMult z / (1 + |z.im - t| ^ 3)) := by
            field_simp [hLpos.ne', (show (1 + |z.im - t| ^ 3) ≠ 0 by positivity)]
    have hsum_pos : Summable (fun z : ℂ => if 0 < z.im then zetaMult z / (1 + |z.im - t| ^ 3) else 0) :=
      Summable.of_nonneg_of_le (fun z => by
          split_ifs
          · exact div_nonneg (zetaMult_nonneg z) (by positivity)
          · exact le_rfl)
        (fun z => by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (zetaMult_nonneg z) (by positivity))
        (summable_zetaMult_inv_cube_shift t)
    have hsum_neg : Summable (fun z : ℂ => if z.im ≤ 0 then zetaMult z / (1 + |z.im - t| ^ 3) else 0) :=
      Summable.of_nonneg_of_le (fun z => by
          split_ifs
          · exact div_nonneg (zetaMult_nonneg z) (by positivity)
          · exact le_rfl)
        (fun z => by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (zetaMult_nonneg z) (by positivity))
        (summable_zetaMult_inv_cube_shift t)
    have hsplit_inv : (∑' z : ℂ, zetaMult z / (1 + |z.im - t| ^ 3)) =
        (∑' z : ℂ, if 0 < z.im then zetaMult z / (1 + |z.im - t| ^ 3) else 0) +
        (∑' z : ℂ, if z.im ≤ 0 then zetaMult z / (1 + |z.im - t| ^ 3) else 0) := by
      rw [← Summable.tsum_add hsum_pos hsum_neg]
      refine tsum_congr fun z => ?_
      by_cases hz : 0 < z.im
      · rw [if_pos hz, if_neg (not_le.mpr hz), add_zero]
      · rw [if_neg hz, if_pos (le_of_not_gt hz), zero_add]
    have hpos_bd := hCp t ht10
    have hneg_bd := sum_zetaMult_nonpos_inv_cube_le (by linarith : 0 ≤ t)
    have hlogt_le : Real.log t ≤ Real.log T := Real.log_le_log (by linarith) hthi
    have hrat1 : (100000000 / L₀) * (C_p * Real.log t) ≤ 200000000 * C_p := by
      have hdiv : Real.log t / L₀ ≤ 2 := by
        rw [div_le_iff₀ hLpos]; linarith
      calc (100000000 / L₀) * (C_p * Real.log t) = 100000000 * C_p * (Real.log t / L₀) := by ring
        _ ≤ 100000000 * C_p * 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 200000000 * C_p := by ring
    have hrat2 : (100000000 / L₀) * C_0 ≤ 100000000 * C_0 := by
      have h1 : 100000000 / L₀ ≤ 100000000 := div_le_self (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_right h1 hC0_nn
    have htot : |∑' z : ℂ, zetaMult z * hatReal (G0Diff L₀) (z.im - t)| ≤
        200000000 * C_p + 100000000 * C_0 := by
      refine hnorm.trans (hbd.trans ?_)
      rw [hsplit_inv]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hpos_bd hneg_bd) (by positivity : 0 ≤ 100000000 / L₀)
      rw [mul_add] at h1
      linarith
    linarith
  linarith

lemma continuous_hatChi0' : Continuous hatChi0' := by
  have hint_eq' : ∀ v : ℝ, hatChi0' v = ∫ u in (-1 / 2 : ℝ)..(1 / 2), -(u * chi0 u * Real.sin (v * u)) := fun v => by
    have hd := hasDerivAt_hatChi0 v
    have hint_eq : ∀ w : ℝ, hatChi0 w = ∫ u in (-1 / 2 : ℝ)..(1 / 2), chi0 u * Real.cos (w * u) := fun w => by
      unfold hatChi0 hatReal
      have hint : Integrable (fun u : ℝ => (chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))) := by
        refine ((Complex.continuous_ofReal.comp continuous_chi0).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
        by_contra hnot
        have hge : 1 / 2 ≤ |u| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl (by linarith))
        exact hu (by simp [chi0_eq_zero_of_abs_ge hge])
      have hre : (∫ u : ℝ, (chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))).re =
          ∫ u : ℝ, ((chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))).re :=
        (Complex.reCLM.integral_comp_comm hint).symm
      rw [hre, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hval : ∀ u : ℝ, ((chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))).re =
          chi0 u * Real.cos (w * u) := fun u => by
        rw [show Complex.I * (w : ℂ) * (u : ℂ) = ((w * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      simp_rw [hval]
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have hge : 1 / 2 ≤ |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      rw [chi0_eq_zero_of_abs_ge hge, zero_mul]
    have h1 : HasDerivAt hatChi0 (∫ u in (-1 / 2 : ℝ)..(1 / 2), -(u * chi0 u * Real.sin (v * u))) v := by
      rw [show hatChi0 = fun w => ∫ u in (-1 / 2 : ℝ)..(1 / 2), chi0 u * Real.cos (w * u) from funext hint_eq]
      exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun w u => chi0 u * Real.cos (w * u))
        (F' := fun w u => -(u * chi0 u * Real.sin (w * u)))
        (μ := volume) (x₀ := v) (a := -1 / 2) (b := 1 / 2) (s := Metric.ball v 1) (bound := fun _ => (1 : ℝ))
        (Metric.ball_mem_nhds v zero_lt_one)
        (Filter.Eventually.of_forall fun w => (continuous_chi0.mul (by fun_prop)).aestronglyMeasurable)
        ((continuous_chi0.mul (by fun_prop)).intervalIntegrable _ _)
        (((continuous_id.mul continuous_chi0).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u hu w _ => by
          rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (chi0_nonneg u)]
          have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have h1 : |u| * chi0 u ≤ 1 := by nlinarith [chi0_nonneg u, chi0_le_one u]
          nlinarith [Real.abs_sin_le_one (w * u), abs_nonneg (Real.sin (w * u))])
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun u _ w _ => by
          have hd1 : HasDerivAt (fun x : ℝ => x * u) u w := by
            have h := (hasDerivAt_id' w).mul_const u; rwa [one_mul] at h
          have hd3 := hd1.cos.const_mul (chi0 u)
          have hv : chi0 u * (-Real.sin (w * u) * u) = -(u * chi0 u * Real.sin (w * u)) := by ring
          rwa [hv] at hd3)).2
    exact hd.unique h1
  rw [show hatChi0' = fun v => ∫ u in (-1 / 2 : ℝ)..(1 / 2), -(u * chi0 u * Real.sin (v * u)) from funext hint_eq']
  have h2d : Continuous (fun p : ℝ × ℝ => -(p.2 * chi0 p.2 * Real.sin (p.1 * p.2))) :=
    ((continuous_snd.mul (continuous_chi0.comp continuous_snd)).mul
      (Real.continuous_sin.comp (continuous_fst.mul continuous_snd))).neg
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2d (-1 / 2) (1 / 2)

lemma posChi0_finset_abel {n : ℕ} (hn : 10 ≤ n) (t : ℝ) {Zn : Finset ℂ}
    (hZn : ∀ s : ℂ, s ∈ Zn ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ (n : ℝ) ∧ riemannZeta s = 0) :
    (∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) =
      Nzeta (n : ℝ) * hatChi0 ((n : ℝ) - t) -
        ∫ u in (0 : ℝ)..(n : ℝ), Nzeta u * hatChi0' (u - t) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hcont_chi' : Continuous (fun u : ℝ => hatChi0' (u - t)) :=
    continuous_hatChi0'.comp (continuous_id.sub continuous_const)
  have hterm_eq : ∀ z ∈ Zn, zetaMult z * hatChi0 (z.im - t) =
      zetaMult z * hatChi0 ((n : ℝ) - t) -
        ∫ u in (0 : ℝ)..(n : ℝ), (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t) := fun z hz => by
    have hzm := (hZn z).mp hz
    have hftc : ∫ u in z.im..(n : ℝ), hatChi0' (u - t) = hatChi0 ((n : ℝ) - t) - hatChi0 (z.im - t) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => hatChi0 (u - t))
        (fun u _ => ?_) (hcont_chi'.intervalIntegrable _ _)
      have hs : HasDerivAt (fun x : ℝ => x - t) 1 u := (hasDerivAt_id' u).sub_const t
      have hc := HasDerivAt.comp (h₂ := hatChi0) (h := fun x : ℝ => x - t) u (hasDerivAt_hatChi0 (u - t)) hs
      rwa [mul_one] at hc
    have h1 : IntervalIntegrable (fun u : ℝ => (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t))
        volume (0 : ℝ) z.im := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hzm.2.2.1.le]
      refine (integrableOn_zero (μ := volume) (s := Ioo 0 z.im)).congr_fun (fun u hu => ?_) measurableSet_Ioo
      rw [if_neg (not_le.mpr hu.2), zero_mul]
    have h2 : IntervalIntegrable (fun u : ℝ => (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t))
        volume z.im (n : ℝ) := by
      refine (((continuous_const (y := zetaMult z)).mul hcont_chi').intervalIntegrable z.im (n : ℝ)).congr fun u hu => ?_
      rw [Set.uIoc_of_le hzm.2.2.2.1] at hu
      rw [if_pos hu.1.le]; rfl
    have hI0 : ∫ u in (0 : ℝ)..z.im, (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t) = 0 := by
      rw [intervalIntegral.integral_of_le hzm.2.2.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        rw [if_neg (not_le.mpr hu.2), zero_mul]
    have hI1 : ∫ u in z.im..(n : ℝ), (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t) =
        zetaMult z * ∫ u in z.im..(n : ℝ), hatChi0' (u - t) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hzm.2.2.2.1, intervalIntegral.integral_of_le hzm.2.2.2.1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [if_pos hu.1.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hI0, zero_add, hI1, hftc]
    ring
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hN_n : ∑ z ∈ Zn, zetaMult z = Nzeta (n : ℝ) := by
    rw [Nzeta_eq_sum_filter hn3 le_rfl hZn]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z; simp only [Finset.mem_filter, iff_self_and]
    exact fun hz => ((hZn z).mp hz).2.2.2.1
  rw [hN_n]
  congr 1
  have hint_each : ∀ z ∈ Zn, IntervalIntegrable
      (fun u : ℝ => (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t)) volume (0 : ℝ) (n : ℝ) := fun z hz => by
    have hzm := (hZn z).mp hz
    have h1 : IntervalIntegrable (fun u : ℝ => (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t))
        volume (0 : ℝ) z.im := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hzm.2.2.1.le]
      refine (integrableOn_zero (μ := volume) (s := Ioo 0 z.im)).congr_fun (fun u hu => ?_) measurableSet_Ioo
      rw [if_neg (not_le.mpr hu.2), zero_mul]
    have h2 : IntervalIntegrable (fun u : ℝ => (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t))
        volume z.im (n : ℝ) := by
      refine (((continuous_const (y := zetaMult z)).mul hcont_chi').intervalIntegrable z.im (n : ℝ)).congr fun u hu => ?_
      rw [Set.uIoc_of_le hzm.2.2.2.1] at hu; rw [if_pos hu.1.le]; rfl
    exact h1.trans h2
  have hsum_int : (∑ z ∈ Zn, ∫ u in (0 : ℝ)..(n : ℝ), (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t)) =
      ∫ u in (0 : ℝ)..(n : ℝ), ∑ z ∈ Zn, (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t) := by
    symm
    exact Finset.induction_on Zn (by simp)
      (fun a s ha ih hsub => by
        simp_rw [Finset.sum_insert ha]
        have hs : IntervalIntegrable (fun u : ℝ => ∑ z ∈ s,
            (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t)) volume (0 : ℝ) (n : ℝ) := by
          have h1 := IntervalIntegrable.sum s fun b hb => hsub b (Finset.mem_insert_of_mem hb)
          have hfn : (∑ b ∈ s, fun u : ℝ => (if b.im ≤ u then zetaMult b else 0) * hatChi0' (u - t)) =
              (fun u : ℝ => ∑ z ∈ s, (if z.im ≤ u then zetaMult z else 0) * hatChi0' (u - t)) := by ext u; simp
          rwa [hfn] at h1
        rw [intervalIntegral.integral_add (hsub a (Finset.mem_insert_self a s)) hs,
          ih fun b hb => hsub b (Finset.mem_insert_of_mem hb)]) hint_each
  rw [hsum_int]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hn0] at hu
  rw [← Finset.sum_mul, ← Finset.sum_filter, ← Nzeta_eq_sum_filter hn3 hu.2 hZn]

lemma inv_one_add_cube_le_two_inv_sq (v : ℝ) :
    1 / (1 + |v| ^ 3) ≤ 2 / (1 + v ^ 2) := by
  have hdom : 1 + v ^ 2 ≤ 2 * (1 + |v| ^ 3) := by
    by_cases hv : |v| ≤ 1
    · have : v ^ 2 ≤ 1 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
      nlinarith [pow_nonneg (abs_nonneg v) 3]
    · have hgt : 1 < |v| := lt_of_not_ge hv
      have hsq : v ^ 2 ≤ |v| ^ 3 := by
        rw [← sq_abs v, pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hgt.le
      have h1 : 1 ≤ |v| ^ 3 := one_le_pow₀ hgt.le
      linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma abs_div_one_add_cube_le_two_inv_sq (v : ℝ) :
    |v| / (1 + |v| ^ 3) ≤ 2 / (1 + v ^ 2) := by
  have hdom : |v| * (1 + v ^ 2) ≤ 2 * (1 + |v| ^ 3) := by
    have hv0 : 0 ≤ |v| := abs_nonneg v
    have h1 : |v| * v ^ 2 = |v| ^ 3 := by rw [← sq_abs v]; ring
    have h2 : |v| ≤ 1 + |v| ^ 3 := by
      by_cases h : |v| ≤ 1
      · linarith [pow_nonneg hv0 3]
      · have hgt : 1 < |v| := lt_of_not_ge h
        have : |v| ≤ |v| ^ 3 := by rw [pow_succ, pow_two]; nlinarith
        linarith
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma integral_inv_one_add_sq_le {a b : ℝ} (hab : a ≤ b) :
    (∫ v in a..b, 1 / (1 + v ^ 2)) ≤ 4 := by
  have hcont : Continuous (fun v : ℝ => (1 : ℝ) / (1 + v ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun v => ne_of_gt (by change (0 : ℝ) < 1 + v ^ 2; positivity)
  have hd : ∀ v ∈ uIcc a b, HasDerivAt Real.arctan (1 / (1 + v ^ 2)) v := fun v _ => by
    have h := Real.hasDerivAt_arctan v
    simpa only [one_div] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)]
  have h1 := Real.arctan_lt_pi_div_two b
  have h2 := Real.neg_pi_div_two_lt_arctan a
  have hpi := Real.pi_lt_four
  linarith

lemma integral_inv_one_add_cube_shift_le {a b t : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, 1 / (1 + |u - t| ^ 3)) ≤ 8 := by
  have hcont1 : Continuous (fun u : ℝ => (1 : ℝ) / (1 + |u - t| ^ 3)) :=
    continuous_const.div (continuous_const.add (((continuous_id.sub continuous_const).abs).pow 3)) fun u => ne_of_gt (by change (0 : ℝ) < 1 + |u - t| ^ 3; positivity)
  have hcont2 : Continuous (fun u : ℝ => (2 : ℝ) / (1 + (u - t) ^ 2)) :=
    continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) fun u => ne_of_gt (by change (0 : ℝ) < 1 + (u - t) ^ 2; positivity)
  calc ∫ u in a..b, 1 / (1 + |u - t| ^ 3)
      ≤ ∫ u in a..b, 2 / (1 + (u - t) ^ 2) :=
        intervalIntegral.integral_mono_on hab (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
          fun u _ => inv_one_add_cube_le_two_inv_sq (u - t)
    _ = 2 * ∫ u in a..b, 1 / (1 + (u - t) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
    _ = 2 * ∫ v in (a - t)..(b - t), 1 / (1 + v ^ 2) := by
        rw [intervalIntegral.integral_comp_sub_right (fun v : ℝ => (1 : ℝ) / (1 + v ^ 2)) t]
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_left (integral_inv_one_add_sq_le (by linarith)) (by norm_num)
    _ = 8 := by norm_num

lemma abs_integral_hatChi0_sub_two_pi {A B : ℝ} (hA : A ≤ -1) (hB : 1 ≤ B) :
    |(∫ v in A..B, hatChi0 v) - 2 * Real.pi| ≤ 20000000 / A ^ 2 + 20000000 / B ^ 2 := by
  have hcont : Continuous hatChi0 :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_hatChi0 v).continuousAt
  have hint : Integrable hatChi0 := by
    refine (integrable_inv_one_add_sq.const_mul (40000000 : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_hatChi0_le v
    have h2 := inv_one_add_cube_le_two_inv_sq v
    have h3 : 20000000 / (1 + |v| ^ 3) ≤ 40000000 * (1 + v ^ 2)⁻¹ := by
      calc 20000000 / (1 + |v| ^ 3) = 20000000 * (1 / (1 + |v| ^ 3)) := by ring
        _ ≤ 20000000 * (2 / (1 + v ^ 2)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 40000000 * (1 + v ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
    exact h1.trans h3
  have hsplit : (∫ v : ℝ, hatChi0 v) =
      (∫ v in Iio A, hatChi0 v) + (∫ v in A..B, hatChi0 v) + (∫ v in Ioi B, hatChi0 v) := by
    rw [intervalIntegral.integral_of_le (by linarith : A ≤ B), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hdisj1 : Disjoint (Iio A) (Icc A B) := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_Iio, mem_Icc] at h1 h2; linarith
    have hunion1 : Iio A ∪ Icc A B = Iic B := by
      ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h
        by_cases h1 : x < A
        · exact Or.inl h1
        · exact Or.inr ⟨le_of_not_gt h1, h⟩
    have h1 : (∫ v in Iio A, hatChi0 v) + (∫ v in Icc A B, hatChi0 v) = ∫ v in Iic B, hatChi0 v := by
      rw [← MeasureTheory.setIntegral_union hdisj1 measurableSet_Icc hint.integrableOn hint.integrableOn, hunion1]
    have hdisj2 : Disjoint (Iic B) (Ioi B) := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_Iic, mem_Ioi] at h1 h2; linarith
    rw [h1, ← MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
  have htailR : |∫ v in Ioi B, hatChi0 v| ≤ 20000000 / B ^ 2 := by
    have hBpos : 0 < B := by linarith
    have hdom : IntegrableOn (fun v : ℝ => (20000000 : ℝ) * v ^ (-3 : ℝ)) (Ioi B) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hBpos).const_mul _
    calc |∫ v in Ioi B, hatChi0 v|
        ≤ ∫ v in Ioi B, |hatChi0 v| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (fun v => hatChi0 v)
      _ ≤ ∫ v in Ioi B, (20000000 : ℝ) * v ^ (-3 : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on hint.norm.integrableOn hdom measurableSet_Ioi fun v hv => ?_
          have hvpos : 0 < v := lt_trans hBpos hv
          refine (abs_hatChi0_le v).trans ?_
          rw [abs_of_pos hvpos, Real.rpow_neg hvpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc 20000000 / (1 + v ^ 3) ≤ 20000000 / v ^ 3 :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
            _ = 20000000 * (v ^ 3)⁻¹ := by rw [div_eq_mul_inv]
      _ = 20000000 * ∫ v in Ioi B, v ^ (-3 : ℝ) := MeasureTheory.integral_const_mul _ _
      _ = 20000000 * (-B ^ (-2 : ℝ) / (-2 : ℝ)) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hBpos]; norm_num
      _ = 10000000 / B ^ 2 := by
          rw [Real.rpow_neg hBpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hBpos.ne']; ring
      _ ≤ 20000000 / B ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg B)
  have htailL : |∫ v in Iio A, hatChi0 v| ≤ 20000000 / A ^ 2 := by
    have hApos : 0 < -A := by linarith
    have hsym : ∫ v in Iio A, |hatChi0 v| = ∫ v in Ioi (-A), |hatChi0 (-v)| := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self (Set.indicator (Ioi (-A)) fun v : ℝ => |hatChi0 (-v)|) volume]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only [Set.indicator]
      by_cases hv : v ∈ Iio A
      · have hneg : -v ∈ Ioi (-A) := by simp only [mem_Iio, mem_Ioi] at hv ⊢; linarith
        rw [if_pos hv, if_pos hneg, neg_neg]
      · have hneg : -v ∉ Ioi (-A) := by simp only [mem_Iio, mem_Ioi] at hv ⊢; linarith
        rw [if_neg hv, if_neg hneg]
    have hdom : IntegrableOn (fun v : ℝ => (20000000 : ℝ) * v ^ (-3 : ℝ)) (Ioi (-A)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hApos).const_mul _
    calc |∫ v in Iio A, hatChi0 v|
        ≤ ∫ v in Iio A, |hatChi0 v| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (fun v => hatChi0 v)
      _ = ∫ v in Ioi (-A), |hatChi0 (-v)| := hsym
      _ ≤ ∫ v in Ioi (-A), (20000000 : ℝ) * v ^ (-3 : ℝ) := by
          have hint_n : Integrable (fun v : ℝ => |hatChi0 (-v)|) := hint.norm.comp_neg
          refine MeasureTheory.setIntegral_mono_on hint_n.integrableOn hdom measurableSet_Ioi fun v hv => ?_
          have hvpos : 0 < v := lt_trans hApos hv
          refine (abs_hatChi0_le (-v)).trans ?_
          rw [abs_neg, abs_of_pos hvpos, Real.rpow_neg hvpos.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc 20000000 / (1 + v ^ 3) ≤ 20000000 / v ^ 3 :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
            _ = 20000000 * (v ^ 3)⁻¹ := by rw [div_eq_mul_inv]
      _ = 20000000 * ∫ v in Ioi (-A), v ^ (-3 : ℝ) := MeasureTheory.integral_const_mul _ _
      _ = 20000000 * (-(-A) ^ (-2 : ℝ) / (-2 : ℝ)) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hApos]; norm_num
      _ = 10000000 / A ^ 2 := by
          rw [Real.rpow_neg hApos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_sq]
          field_simp [(by linarith : A ≠ 0)]; ring
      _ ≤ 20000000 / A ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg A)
  rw [hatChi0_integral_eq_two_pi] at hsplit
  have heq : (∫ v in A..B, hatChi0 v) - 2 * Real.pi =
      -((∫ v in Iio A, hatChi0 v) + (∫ v in Ioi B, hatChi0 v)) := by linarith
  rw [heq, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add htailL htailR)

lemma abs_Mzeta_ibp_sub_log_le {t R : ℝ} (ht : 40 ≤ t) (hR : 2 * t ≤ R) :
    |((-∫ u in (10 : ℝ)..R, Mzeta u * hatChi0' (u - t)) + Mzeta R * hatChi0 (R - t)) - Real.log t| ≤
      2000000000 := by
  have h10R : (10 : ℝ) ≤ R := by linarith
  have hcont_chi : Continuous (fun u : ℝ => hatChi0 (u - t)) :=
    (continuous_iff_continuousAt.mpr fun v => (hasDerivAt_hatChi0 v).continuousAt).comp (continuous_id.sub continuous_const)
  have hcont_chi' : Continuous (fun u : ℝ => hatChi0' (u - t)) :=
    continuous_hatChi0'.comp (continuous_id.sub continuous_const)
  have hcont_M' : ContinuousOn (fun u : ℝ => Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) (Icc (10 : ℝ) R) :=
    (Real.continuousOn_log.comp (continuousOn_id.div_const _) fun u hu =>
      ne_of_gt (div_pos (by change (0 : ℝ) < u; linarith [hu.1]) (by positivity))).div_const _
  have hint_M' : IntervalIntegrable (fun u : ℝ => Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) volume 10 R := by
    rw [← Set.uIcc_of_le h10R] at hcont_M'; exact hcont_M'.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := Mzeta) (u' := fun u => Real.log (u / (2 * Real.pi)) / (2 * Real.pi))
    (v := fun u => hatChi0 (u - t)) (v' := fun u => hatChi0' (u - t))
    (a := 10) (b := R)
    (fun u hu => by rw [Set.uIcc_of_le h10R] at hu; exact Mzeta_deriv (by linarith [hu.1]))
    (fun u _ => by
      have hs : HasDerivAt (fun x : ℝ => x - t) 1 u := (hasDerivAt_id' u).sub_const t
      have hc := HasDerivAt.comp (h₂ := hatChi0) (h := fun x : ℝ => x - t) u (hasDerivAt_hatChi0 (u - t)) hs
      rwa [mul_one] at hc)
    hint_M' (hcont_chi'.intervalIntegrable 10 R)
  have hrew : ((-∫ u in (10 : ℝ)..R, Mzeta u * hatChi0' (u - t)) + Mzeta R * hatChi0 (R - t)) - Real.log t =
      Mzeta 10 * hatChi0 (10 - t) +
      ((Real.log t / (2 * Real.pi)) * ((∫ u in (10 : ℝ)..R, hatChi0 (u - t)) - 2 * Real.pi)) +
      (-Real.log (2 * Real.pi) / (2 * Real.pi)) * (∫ u in (10 : ℝ)..R, hatChi0 (u - t)) +
      (1 / (2 * Real.pi)) * (∫ u in (10 : ℝ)..R, Real.log (u / t) * hatChi0 (u - t)) := by
    have hint1 : IntervalIntegrable (fun u : ℝ => (Real.log t / (2 * Real.pi)) * hatChi0 (u - t)) volume 10 R :=
      (continuous_const.mul hcont_chi).intervalIntegrable 10 R
    have hint2 : IntervalIntegrable (fun u : ℝ => (-Real.log (2 * Real.pi) / (2 * Real.pi)) * hatChi0 (u - t)) volume 10 R :=
      (continuous_const.mul hcont_chi).intervalIntegrable 10 R
    have hint3 : IntervalIntegrable (fun u : ℝ => (1 / (2 * Real.pi)) * (Real.log (u / t) * hatChi0 (u - t))) volume 10 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le h10R]
      exact continuousOn_const.mul ((Real.continuousOn_log.comp (continuousOn_id.div_const t) fun u hu =>
        ne_of_gt (div_pos (by change (0 : ℝ) < u; linarith [hu.1]) (by linarith))).mul hcont_chi.continuousOn)
    have hsplit_M' : (∫ u in (10 : ℝ)..R, Real.log (u / (2 * Real.pi)) / (2 * Real.pi) * hatChi0 (u - t)) =
        (Real.log t / (2 * Real.pi)) * (∫ u in (10 : ℝ)..R, hatChi0 (u - t)) +
        (-Real.log (2 * Real.pi) / (2 * Real.pi)) * (∫ u in (10 : ℝ)..R, hatChi0 (u - t)) +
        (1 / (2 * Real.pi)) * (∫ u in (10 : ℝ)..R, Real.log (u / t) * hatChi0 (u - t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2,
        ← intervalIntegral.integral_add (hint1.add hint2) hint3]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le h10R] at hu
      have hupos : 0 < u := by linarith [hu.1]
      have htpos : 0 < t := by linarith
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hlog : Real.log (u / (2 * Real.pi)) = Real.log t + Real.log (u / t) - Real.log (2 * Real.pi) := by
        rw [Real.log_div hupos.ne' h2pi.ne', Real.log_div hupos.ne' htpos.ne']; ring
      rw [hlog]; ring
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcancel : Real.log t / (2 * Real.pi) * (2 * Real.pi) = Real.log t := by field_simp [h2pi_ne]
    linarith [hibp, hsplit_M', hcancel]
  rw [hrew]
  have h1 : |Mzeta 10 * hatChi0 (10 - t)| ≤ 400000000 := by
    have hM10 : |Mzeta 10| ≤ 20 := by
      unfold Mzeta
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 / (2 * Real.pi))]
      have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have h10pi : 10 / (2 * Real.pi) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hlog_bd : |Real.log (10 / (2 * Real.pi * Real.exp 1))| ≤ 10 := by
        have hpos : (0 : ℝ) < 10 / (2 * Real.pi * Real.exp 1) := by positivity
        have hlo : Real.exp (-10) ≤ 10 / (2 * Real.pi * Real.exp 1) := by
          have h2 : 2 * Real.pi * Real.exp 1 ≤ 30 := by
            have hpi := Real.pi_lt_four
            have he := Real.exp_one_lt_d9
            nlinarith
          have hex : Real.exp (-10) ≤ 1 / 3 := by
            have h1 : (3 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
            rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
          have h3 : (1 / 3 : ℝ) ≤ 10 / (2 * Real.pi * Real.exp 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          linarith
        have hhi : 10 / (2 * Real.pi * Real.exp 1) ≤ Real.exp 10 := by
          have h1 : 10 / (2 * Real.pi * Real.exp 1) ≤ 10 :=
            div_le_self (by norm_num) (by have := Real.pi_gt_three; have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1); nlinarith)
          linarith [Real.add_one_le_exp (10 : ℝ)]
        rw [abs_le]
        constructor
        · calc (-10 : ℝ) = Real.log (Real.exp (-10)) := (Real.log_exp _).symm
            _ ≤ Real.log (10 / (2 * Real.pi * Real.exp 1)) := Real.log_le_log (Real.exp_pos _) hlo
        · calc Real.log (10 / (2 * Real.pi * Real.exp 1)) ≤ Real.log (Real.exp 10) := Real.log_le_log hpos hhi
            _ = 10 := Real.log_exp 10
      nlinarith [abs_nonneg (Real.log (10 / (2 * Real.pi * Real.exp 1)))]
    have hchi10 : |hatChi0 (10 - t)| ≤ 20000000 :=
      (abs_hatChi0_le _).trans (div_le_self (by norm_num) (by linarith [pow_nonneg (abs_nonneg (10 - t)) 3]))
    rw [abs_mul]; nlinarith [abs_nonneg (Mzeta 10), abs_nonneg (hatChi0 (10 - t))]
  have h2 : |(Real.log t / (2 * Real.pi)) * ((∫ u in (10 : ℝ)..R, hatChi0 (u - t)) - 2 * Real.pi)| ≤ 20000000 := by
    rw [intervalIntegral.integral_comp_sub_right hatChi0 t]
    have hbd := abs_integral_hatChi0_sub_two_pi (A := 10 - t) (B := R - t) (by linarith) (by linarith)
    have hA : (t / 2) ^ 2 ≤ (10 - t) ^ 2 := by nlinarith
    have hB : t ^ 2 ≤ (R - t) ^ 2 := by nlinarith
    have htail : 20000000 / (10 - t) ^ 2 + 20000000 / (R - t) ^ 2 ≤ 100000000 / t ^ 2 := by
      have ha : 20000000 / (10 - t) ^ 2 ≤ 80000000 / t ^ 2 := by
        have hpos1 : 0 < (10 - t) ^ 2 := sq_pos_of_neg (by linarith)
        rw [div_le_div_iff₀ hpos1 (by positivity)]; nlinarith
      have hb : 20000000 / (R - t) ^ 2 ≤ 20000000 / t ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hB
      have hc : 80000000 / t ^ 2 + 20000000 / t ^ 2 = 100000000 / t ^ 2 := by ring
      linarith
    have hlog_le : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log t / (2 * Real.pi))]
    have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hrat : Real.log t / (2 * Real.pi) ≤ t / 6 :=
      (div_le_div_of_nonneg_right hlog_le (by positivity)).trans
        (div_le_div_of_nonneg_left (by linarith) (by norm_num) h2pi)
    have htot := mul_le_mul hrat (hbd.trans htail) (abs_nonneg _) (by positivity)
    have hsimpl : t / 6 * (100000000 / t ^ 2) ≤ 20000000 := by
      have htne : t ≠ 0 := by linarith
      have : t / 6 * (100000000 / t ^ 2) = 100000000 / (6 * t) := by field_simp [htne]
      rw [this, div_le_iff₀ (by positivity)]; linarith
    exact htot.trans hsimpl
  have h3 : |(-Real.log (2 * Real.pi) / (2 * Real.pi)) * (∫ u in (10 : ℝ)..R, hatChi0 (u - t))| ≤ 200000000 := by
    have hchi_int : |∫ u in (10 : ℝ)..R, hatChi0 (u - t)| ≤ 160000000 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h10R (f := fun u => hatChi0 (u - t))
      refine h1.trans ?_
      calc ∫ u in (10 : ℝ)..R, |hatChi0 (u - t)|
          ≤ ∫ u in (10 : ℝ)..R, 20000000 * (1 / (1 + |u - t| ^ 3)) := by
            refine intervalIntegral.integral_mono_on h10R (hcont_chi.abs.intervalIntegrable _ _)
              ((continuous_const.mul (continuous_const.div (continuous_const.add
                (((continuous_id.sub continuous_const).abs).pow 3)) fun u => ne_of_gt (by change (0 : ℝ) < 1 + |u - t| ^ 3; positivity))).intervalIntegrable _ _)
              fun u _ => by rw [mul_one_div]; exact abs_hatChi0_le (u - t)
        _ = 20000000 * ∫ u in (10 : ℝ)..R, 1 / (1 + |u - t| ^ 3) := intervalIntegral.integral_const_mul _ _
        _ ≤ 20000000 * 8 := mul_le_mul_of_nonneg_left (integral_inv_one_add_cube_shift_le h10R) (by norm_num)
        _ = 160000000 := by norm_num
    have hlog2pi : |-Real.log (2 * Real.pi) / (2 * Real.pi)| ≤ 1 := by
      have h2pi_gt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [abs_div, abs_neg, abs_of_nonneg (Real.log_nonneg h2pi_gt1), abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]
      exact le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    rw [abs_mul]
    exact (mul_le_mul hlog2pi hchi_int (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h4 : |(1 / (2 * Real.pi)) * (∫ u in (10 : ℝ)..R, Real.log (u / t) * hatChi0 (u - t))| ≤ 200000000 := by
    have hcont_l : ContinuousOn (fun u : ℝ => Real.log (u / t) * hatChi0 (u - t)) (Icc (10 : ℝ) R) :=
      (Real.continuousOn_log.comp (continuousOn_id.div_const t) fun u hu =>
        ne_of_gt (div_pos (by change (0 : ℝ) < u; linarith [hu.1]) (by linarith))).mul hcont_chi.continuousOn
    have hi_a : IntervalIntegrable (fun u : ℝ => Real.log (u / t) * hatChi0 (u - t)) volume 10 (t / 2) :=
      (hcont_l.mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun u hu => ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
    have hi_b : IntervalIntegrable (fun u : ℝ => Real.log (u / t) * hatChi0 (u - t)) volume (t / 2) R :=
      (hcont_l.mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun u hu => ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hpartA : |∫ u in (10 : ℝ)..(t / 2), Real.log (u / t) * hatChi0 (u - t)| ≤ 80000000 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by linarith : (10 : ℝ) ≤ t / 2)
        (f := fun u => Real.log (u / t) * hatChi0 (u - t))
      refine h1.trans ?_
      have hle : ∀ u ∈ Icc (10 : ℝ) (t / 2), |Real.log (u / t) * hatChi0 (u - t)| ≤ 160000000 / t ^ 2 := fun u hu => by
        rw [abs_mul]
        have hlog_u : |Real.log (u / t)| ≤ t := by
          have hupos : 0 < u := by linarith [hu.1]
          have htpos : 0 < t := by linarith
          have h1 : Real.log (u / t) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one htpos).mpr (by linarith [hu.2]))
          rw [abs_of_nonpos h1, Real.log_div (by linarith [hu.1]) (by linarith)]
          have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hu.1])
          have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
          linarith
        have hchi_u : |hatChi0 (u - t)| ≤ 160000000 / t ^ 3 := by
          refine (abs_hatChi0_le (u - t)).trans ?_
          have hge : t / 2 ≤ |u - t| := by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
          have hc := pow_le_pow_left₀ (by positivity) hge 3
          have hden : t ^ 3 / 8 ≤ 1 + |u - t| ^ 3 := by
            have : (t / 2) ^ 3 = t ^ 3 / 8 := by ring
            linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        calc |Real.log (u / t)| * |hatChi0 (u - t)| ≤ t * (160000000 / t ^ 3) :=
              mul_le_mul hlog_u hchi_u (abs_nonneg _) (by linarith)
          _ = 160000000 / t ^ 2 := by field_simp [(by linarith : t ≠ 0)]
      calc ∫ u in (10 : ℝ)..(t / 2), |Real.log (u / t) * hatChi0 (u - t)|
          ≤ ∫ _ in (10 : ℝ)..(t / 2), (160000000 / t ^ 2 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) hi_a.abs intervalIntegrable_const hle
        _ = (t / 2 - 10) * (160000000 / t ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (t / 2) * (160000000 / t ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 80000000 / t := by field_simp [(by linarith : t ≠ 0)]; ring
        _ ≤ 80000000 := div_le_self (by norm_num) (by linarith)
    have hpartB : |∫ u in (t / 2)..R, Real.log (u / t) * hatChi0 (u - t)| ≤ 320000000 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by linarith : t / 2 ≤ R)
        (f := fun u => Real.log (u / t) * hatChi0 (u - t))
      refine h1.trans ?_
      have hle : ∀ u ∈ Icc (t / 2) R, |Real.log (u / t) * hatChi0 (u - t)| ≤
          40000000 * (|u - t| / (1 + |u - t| ^ 3)) := fun u hu => by
        rw [abs_mul]
        have hlog_u : |Real.log (u / t)| ≤ 2 * |u - t| := by
          have hupos : 0 < u := by linarith [hu.1]
          have htpos : 0 < t := by linarith
          rcases le_total t u with htu | htu
          · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr htu)),
              abs_of_nonneg (sub_nonneg.mpr htu)]
            have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / t)
            have h2 : u / t - 1 = (u - t) / t := by field_simp [(by linarith : t ≠ 0)]
            have h3 : (u - t) / t ≤ u - t := div_le_self (by linarith) (by linarith)
            linarith
          · rw [abs_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr htu)),
              abs_of_nonpos (sub_nonpos.mpr htu), ← Real.log_inv, inv_div]
            have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < t / u)
            have h2 : t / u - 1 = (t - u) / u := by field_simp [(by linarith [hu.1] : u ≠ 0)]
            have h3 : (t - u) / u ≤ 2 * (t - u) := by
              rw [div_le_iff₀ (by linarith [hu.1])]; nlinarith [hu.1]
            linarith
        calc |Real.log (u / t)| * |hatChi0 (u - t)|
            ≤ (2 * |u - t|) * (20000000 / (1 + |u - t| ^ 3)) :=
              mul_le_mul hlog_u (abs_hatChi0_le _) (abs_nonneg _) (by positivity)
          _ = 40000000 * (|u - t| / (1 + |u - t| ^ 3)) := by ring
      have hcont_rhs : Continuous (fun u : ℝ => (40000000 : ℝ) * (2 / (1 + (u - t) ^ 2))) :=
        continuous_const.mul (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) fun u => ne_of_gt (by change (0 : ℝ) < 1 + (u - t) ^ 2; positivity))
      calc ∫ u in (t / 2)..R, |Real.log (u / t) * hatChi0 (u - t)|
          ≤ ∫ u in (t / 2)..R, (40000000 : ℝ) * (2 / (1 + (u - t) ^ 2)) :=
            intervalIntegral.integral_mono_on (by linarith) hi_b.abs (hcont_rhs.intervalIntegrable _ _) fun u hu =>
              (hle u hu).trans (mul_le_mul_of_nonneg_left (abs_div_one_add_cube_le_two_inv_sq (u - t)) (by norm_num))
        _ = 80000000 * ∫ u in (t / 2)..R, 1 / (1 + (u - t) ^ 2) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u _ => by ring
        _ = 80000000 * ∫ v in (t / 2 - t)..(R - t), 1 / (1 + v ^ 2) := by
            rw [intervalIntegral.integral_comp_sub_right (fun v : ℝ => (1 : ℝ) / (1 + v ^ 2)) t]
        _ ≤ 80000000 * 4 := mul_le_mul_of_nonneg_left (integral_inv_one_add_sq_le (by linarith)) (by norm_num)
        _ = 320000000 := by norm_num
    have hsum_ab := (abs_add_le _ _).trans (add_le_add hpartA hpartB)
    have h2pi_inv : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    calc (1 / (2 * Real.pi)) * |((∫ u in (10 : ℝ)..(t / 2), Real.log (u / t) * hatChi0 (u - t)) +
          ∫ u in (t / 2)..R, Real.log (u / t) * hatChi0 (u - t))|
        ≤ (1 / 6) * 400000000 := mul_le_mul h2pi_inv (by linarith) (abs_nonneg _) (by norm_num)
      _ ≤ 200000000 := by norm_num
  have e1 := abs_add_le (Mzeta 10 * hatChi0 (10 - t) +
      Real.log t / (2 * Real.pi) * ((∫ u in (10 : ℝ)..R, hatChi0 (u - t)) - 2 * Real.pi) +
      -Real.log (2 * Real.pi) / (2 * Real.pi) * ∫ u in (10 : ℝ)..R, hatChi0 (u - t))
      (1 / (2 * Real.pi) * ∫ u in (10 : ℝ)..R, Real.log (u / t) * hatChi0 (u - t))
  have e2 := abs_add_le (Mzeta 10 * hatChi0 (10 - t) +
      Real.log t / (2 * Real.pi) * ((∫ u in (10 : ℝ)..R, hatChi0 (u - t)) - 2 * Real.pi))
      (-Real.log (2 * Real.pi) / (2 * Real.pi) * ∫ u in (10 : ℝ)..R, hatChi0 (u - t))
  have e3 := abs_add_le (Mzeta 10 * hatChi0 (10 - t))
      (Real.log t / (2 * Real.pi) * ((∫ u in (10 : ℝ)..R, hatChi0 (u - t)) - 2 * Real.pi))
  linarith

lemma intervalIntegrable_Nzeta_mul_hatChi0' {a b t : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => Nzeta u * hatChi0' (u - t)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Nzeta u * hatChi0' (u - t)) (volume.restrict (Icc a b)) :=
    (Nzeta_mono.measurable.mul (continuous_hatChi0'.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
  refine (integrableOn_const (C := Nzeta b * 30000000) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nzeta_nonneg u)]
  have h1 : Nzeta u ≤ Nzeta b := Nzeta_mono hu.2
  have h2 : |hatChi0' (u - t)| ≤ 30000000 :=
    (abs_hatChi0'_le _).trans (div_le_self (by norm_num) (by linarith [pow_nonneg (abs_nonneg (u - t)) 3]))
  exact mul_le_mul h1 h2 (abs_nonneg _) (Nzeta_nonneg b)

lemma intervalIntegrable_Serr_mul_hatChi0' {a b t : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => Serr u * hatChi0' (u - t)) volume a b := by
  have hN := intervalIntegrable_Nzeta_mul_hatChi0' (t := t) hab
  have hM : IntervalIntegrable (fun u : ℝ => Mzeta u * hatChi0' (u - t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hcM : ContinuousOn Mzeta (Icc a b) := by
      unfold Mzeta
      refine (continuousOn_id.div_const _).mul ?_
      exact Real.continuousOn_log.comp (continuousOn_id.div_const _) fun u hu =>
        ne_of_gt (div_pos (by linarith [hu.1]) (by positivity))
    exact hcM.mul (continuous_hatChi0'.comp (continuous_id.sub continuous_const)).continuousOn
  have heq : (fun u : ℝ => Serr u * hatChi0' (u - t)) =
      fun u : ℝ => Nzeta u * hatChi0' (u - t) - Mzeta u * hatChi0' (u - t) := by
    ext u; unfold Serr; ring
  rw [heq]
  exact hN.sub hM

lemma abs_Serr_integral_le {C_L : ℝ} (hCL : 0 < C_L)
    (hS : ∀ u : ℝ, 10 ≤ u → |Serr u| ≤ C_L * Real.log u / Real.log (Real.log u))
    {T t R : ℝ} (hT : Real.exp 100 ≤ T) (htlo : Real.sqrt T ≤ t) (hthi : t ≤ T) (hR : 2 * T ≤ R) :
    |∫ u in (10 : ℝ)..R, Serr u * hatChi0' (u - t)| ≤
      (3000000000 * C_L) * (Real.log T / Real.log (Real.log T)) := by
  have hlogT : 100 ≤ Real.log T := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 100) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 100) hT
  have hllT_ge2 : 2 ≤ Real.log (Real.log T) := by
    have h1 : Real.exp 2 ≤ 100 := by
      have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2 : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (Real.log T) := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hratio_ge1 : 1 ≤ Real.log T / Real.log (Real.log T) := by
    rw [one_le_div (by linarith)]
    exact le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hll10 : (1 / 2 : ℝ) ≤ Real.log (Real.log 10) := by
    have h1 : Real.exp 2 ≤ 10 := by
      have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2 : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    have hl10 : 2 ≤ Real.log 10 := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 2) h1
    have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log 10) := Real.log_le_log (Real.exp_pos _) (by linarith)
  set u₀ : ℝ := Real.sqrt (Real.sqrt T)
  have hu₀_ge10 : 10 ≤ u₀ := by
    have h1 : (10 : ℝ) ^ 4 ≤ T := by
      have h2 : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp := pow_le_pow_left₀ (by norm_num) he1 100
        rw [← Real.exp_nat_mul] at hp; simpa using hp
      have h10 : (10 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 100 := by norm_num
      linarith
    have hsq1 : (100 : ℝ) ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu₀_le_sqrt : u₀ ≤ Real.sqrt T := by
    have h1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith [Real.add_one_le_exp (100 : ℝ)])
    have h2 : 1 ≤ u₀ := by linarith
    nlinarith [Real.mul_self_sqrt (Real.sqrt_nonneg T)]
  have hsqrt_le_2T : Real.sqrt T ≤ 2 * T := by
    have h1 : 1 ≤ T := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h2 : Real.sqrt T ≤ T := by nlinarith [Real.mul_self_sqrt hTpos.le, Real.one_le_sqrt.mpr h1]
    linarith
  have hi1 := intervalIntegrable_Serr_mul_hatChi0' (t := t) (by norm_num : (1 : ℝ) ≤ 10) hu₀_ge10
  have hi2 := intervalIntegrable_Serr_mul_hatChi0' (t := t) (by linarith) (le_trans hu₀_le_sqrt hsqrt_le_2T)
  have hi3 := intervalIntegrable_Serr_mul_hatChi0' (t := t) (by linarith) hR
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
    ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
  have hpart1 : |∫ u in (10 : ℝ)..u₀, Serr u * hatChi0' (u - t)| ≤ 1000000000 * C_L := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hu₀_ge10
      (f := fun u => Serr u * hatChi0' (u - t))
    refine h1.trans ?_
    have hle : ∀ u ∈ Icc (10 : ℝ) u₀, |Serr u * hatChi0' (u - t)| ≤ 1000000000 * C_L / u₀ := fun u hu => by
      rw [abs_mul]
      have hsu : |Serr u| ≤ 2 * C_L * Real.log T := by
        have h1' := hS u hu.1
        have hl1 : Real.log u ≤ Real.log T := Real.log_le_log (by linarith [hu.1]) (by linarith [hu.2, hu₀_le_sqrt, hsqrt_le_2T])
        have hll : (1 / 2 : ℝ) ≤ Real.log (Real.log u) :=
          hll10.trans (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hu.1))
        calc |Serr u| ≤ C_L * Real.log u / Real.log (Real.log u) := h1'
          _ ≤ C_L * Real.log T / (1 / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hl1 hCL.le) (by norm_num) hll
          _ = 2 * C_L * Real.log T := by ring
      have htu : Real.sqrt T / 2 ≤ |u - t| := by
        have h2u : 2 * u₀ ≤ Real.sqrt T := by
          have hu2 : u₀ ^ 2 = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg T)
          nlinarith
        rw [abs_of_nonpos (by linarith [hu.2])]
        linarith [hu.2]
      have hchi : |hatChi0' (u - t)| ≤ 240000000 / (Real.sqrt T) ^ 3 := by
        refine (abs_hatChi0'_le (u - t)).trans ?_
        have hc := pow_le_pow_left₀ (by positivity) htu 3
        have hden : (Real.sqrt T) ^ 3 / 8 ≤ 1 + |u - t| ^ 3 := by
          have : (Real.sqrt T / 2) ^ 3 = (Real.sqrt T) ^ 3 / 8 := by ring
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hlogT_le : Real.log T ≤ 2 * u₀ ^ 2 := by
        have hu2 : u₀ ^ 2 = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg T)
        rw [hu2]
        have h1' := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hTpos)
        have h2' : Real.log T = 2 * Real.log (Real.sqrt T) := by
          rw [Real.log_sqrt hTpos.le]; ring
        linarith
      have hden_eq : (Real.sqrt T) ^ 3 = u₀ ^ 6 := by
        have hu2 : u₀ ^ 2 = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg T)
        rw [← hu2]; ring
      have hu₀_pos : 0 < u₀ := by linarith
      calc |Serr u| * |hatChi0' (u - t)|
          ≤ (2 * C_L * Real.log T) * (240000000 / (Real.sqrt T) ^ 3) :=
            mul_le_mul hsu hchi (abs_nonneg _) (by positivity)
        _ ≤ (2 * C_L * (2 * u₀ ^ 2)) * (240000000 / u₀ ^ 6) := by
            rw [hden_eq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT_le (by positivity)) (by positivity)
        _ = 960000000 * C_L / u₀ ^ 4 := by field_simp [hu₀_pos.ne']; ring
        _ ≤ 1000000000 * C_L / u₀ := by
            rw [div_le_div_iff₀ (by positivity) hu₀_pos]
            have hu3 : 1 ≤ u₀ ^ 3 := one_le_pow₀ (by linarith)
            have hm : 960000000 * C_L * u₀ * 1 ≤ 1000000000 * C_L * u₀ * u₀ ^ 3 :=
              mul_le_mul (by linarith [mul_pos hCL hu₀_pos]) hu3 zero_le_one (by positivity)
            linarith [show 1000000000 * C_L * u₀ * u₀ ^ 3 = 1000000000 * C_L * u₀ ^ 4 by ring]
    calc ∫ u in (10 : ℝ)..u₀, |Serr u * hatChi0' (u - t)|
        ≤ ∫ _ in (10 : ℝ)..u₀, (1000000000 * C_L / u₀) :=
          intervalIntegral.integral_mono_on hu₀_ge10 hi1.abs intervalIntegrable_const hle
      _ = (u₀ - 10) * (1000000000 * C_L / u₀) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ u₀ * (1000000000 * C_L / u₀) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1000000000 * C_L := by field_simp [(by linarith : u₀ ≠ 0)]
  have hpart2 : |∫ u in u₀..(2 * T), Serr u * hatChi0' (u - t)| ≤
      (960000000 * C_L) * (Real.log T / Real.log (Real.log T)) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (le_trans hu₀_le_sqrt hsqrt_le_2T)
      (f := fun u => Serr u * hatChi0' (u - t))
    refine h1.trans ?_
    have hlog_u₀ : Real.log u₀ = Real.log T / 4 := by
      dsimp [u₀]; rw [Real.log_sqrt (Real.sqrt_nonneg T), Real.log_sqrt hTpos.le]; ring
    have hll_u₀ : Real.log (Real.log T) / 2 ≤ Real.log (Real.log u₀) := by
      rw [hlog_u₀, Real.log_div (by linarith) (by norm_num)]
      have hl4 : Real.log 4 ≤ Real.log (Real.log T) / 2 := by
        have h4 : (4 : ℝ) ^ 2 ≤ 100 := by norm_num
        have h2 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hp := pow_le_pow_left₀ (by norm_num) he1 2
            rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
          calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        have hl100 : 4 ≤ Real.log (Real.log T) := by
          have h1' : Real.exp 4 ≤ 100 := by
            have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
            rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
          calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
            _ ≤ Real.log (Real.log T) := Real.log_le_log (Real.exp_pos 4) (by linarith)
        linarith
      linarith
    have hle : ∀ u ∈ Icc u₀ (2 * T), |Serr u * hatChi0' (u - t)| ≤
        ((120000000 * C_L) * (Real.log T / Real.log (Real.log T))) * (1 / (1 + |u - t| ^ 3)) := fun u hu => by
      rw [abs_mul]
      have hsu : |Serr u| ≤ (4 * C_L) * (Real.log T / Real.log (Real.log T)) := by
        have h1' := hS u (by linarith [hu.1])
        have hlog2T : Real.log u ≤ 2 * Real.log T := by
          have hl2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (100 : ℝ)])
          calc Real.log u ≤ Real.log (2 * T) := Real.log_le_log (by linarith [hu.1]) hu.2
            _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hTpos.ne'
            _ ≤ 2 * Real.log T := by linarith
        have hll_u : Real.log (Real.log T) / 2 ≤ Real.log (Real.log u) :=
          hll_u₀.trans (Real.log_le_log (by rw [hlog_u₀]; linarith) (Real.log_le_log (by linarith) hu.1))
        calc |Serr u| ≤ C_L * Real.log u / Real.log (Real.log u) := h1'
          _ ≤ C_L * (2 * Real.log T) / (Real.log (Real.log T) / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog2T hCL.le) (by linarith) hll_u
          _ = (4 * C_L) * (Real.log T / Real.log (Real.log T)) := by ring
      calc |Serr u| * |hatChi0' (u - t)|
          ≤ ((4 * C_L) * (Real.log T / Real.log (Real.log T))) * (30000000 / (1 + |u - t| ^ 3)) :=
            mul_le_mul hsu (abs_hatChi0'_le _) (abs_nonneg _) (by positivity)
        _ = ((120000000 * C_L) * (Real.log T / Real.log (Real.log T))) * (1 / (1 + |u - t| ^ 3)) := by ring
    have hcont_rhs : Continuous (fun u : ℝ =>
        ((120000000 * C_L) * (Real.log T / Real.log (Real.log T))) * (1 / (1 + |u - t| ^ 3))) :=
      continuous_const.mul (continuous_const.div (continuous_const.add
        (((continuous_id.sub continuous_const).abs).pow 3)) fun u => ne_of_gt (by change (0 : ℝ) < 1 + |u - t| ^ 3; positivity))
    calc ∫ u in u₀..(2 * T), |Serr u * hatChi0' (u - t)|
        ≤ ∫ u in u₀..(2 * T), ((120000000 * C_L) * (Real.log T / Real.log (Real.log T))) * (1 / (1 + |u - t| ^ 3)) :=
          intervalIntegral.integral_mono_on (le_trans hu₀_le_sqrt hsqrt_le_2T) hi2.abs (hcont_rhs.intervalIntegrable _ _) hle
      _ = ((120000000 * C_L) * (Real.log T / Real.log (Real.log T))) * ∫ u in u₀..(2 * T), 1 / (1 + |u - t| ^ 3) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((120000000 * C_L) * (Real.log T / Real.log (Real.log T))) * 8 :=
          mul_le_mul_of_nonneg_left (integral_inv_one_add_cube_shift_le (le_trans hu₀_le_sqrt hsqrt_le_2T)) (by positivity)
      _ = (960000000 * C_L) * (Real.log T / Real.log (Real.log T)) := by ring
  have hpart3 : |∫ u in (2 * T)..R, Serr u * hatChi0' (u - t)| ≤ 500000000 * C_L := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hR
      (f := fun u => Serr u * hatChi0' (u - t))
    refine h1.trans ?_
    have hle : ∀ u ∈ Icc (2 * T) R, |Serr u * hatChi0' (u - t)| ≤ (480000000 * C_L) * (1 / u ^ 2) := fun u hu => by
      rw [abs_mul]
      have hu10 : 10 ≤ u := by linarith [hu.1, hu₀_ge10, hu₀_le_sqrt, hsqrt_le_2T]
      have hsu : |Serr u| ≤ 2 * C_L * u := by
        have h1' := hS u hu10
        have hl : Real.log u ≤ u := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
        have hll : (1 / 2 : ℝ) ≤ Real.log (Real.log u) :=
          hll10.trans (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hu10))
        calc |Serr u| ≤ C_L * Real.log u / Real.log (Real.log u) := h1'
          _ ≤ C_L * u / (1 / 2) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hl hCL.le) (by norm_num) hll
          _ = 2 * C_L * u := by ring
      have hchi : |hatChi0' (u - t)| ≤ 240000000 / u ^ 3 := by
        refine (abs_hatChi0'_le (u - t)).trans ?_
        have hge : u / 2 ≤ |u - t| := by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
        have hc := pow_le_pow_left₀ (by positivity) hge 3
        have hden : u ^ 3 / 8 ≤ 1 + |u - t| ^ 3 := by
          have : (u / 2) ^ 3 = u ^ 3 / 8 := by ring
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc |Serr u| * |hatChi0' (u - t)|
          ≤ (2 * C_L * u) * (240000000 / u ^ 3) := mul_le_mul hsu hchi (abs_nonneg _) (by positivity)
        _ = (480000000 * C_L) * (1 / u ^ 2) := by field_simp [(by linarith : u ≠ 0)]; ring
    have hint_inv2 : IntervalIntegrable (fun u : ℝ => (480000000 * C_L) * (1 / u ^ 2)) volume (2 * T) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      exact continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
        ne_of_gt (pow_pos (by change (0 : ℝ) < u; linarith [hu.1]) 2))
    have heval : ∫ u in (2 * T)..R, (1 : ℝ) / u ^ 2 = 1 / (2 * T) - 1 / R := by
      have hd : ∀ u ∈ uIcc (2 * T) R, HasDerivAt (fun x : ℝ => -(1 / x)) (1 / u ^ 2) u := fun u hu => by
        rw [Set.uIcc_of_le hR] at hu
        have hupos : 0 < u := by linarith [hu.1]
        have h1 := ((hasDerivAt_inv hupos.ne').neg)
        have hv : -(-(u ^ 2)⁻¹) = 1 / u ^ 2 := by rw [neg_neg, one_div]
        have hfn : (-(fun x : ℝ => x⁻¹)) = (fun x : ℝ => -(1 / x)) := by ext x; simp [Pi.neg_apply, one_div]
        rw [hfn, hv] at h1
        exact h1
      have hi : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u ^ 2) volume (2 * T) R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hR]
        exact continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
          ne_of_gt (pow_pos (by change (0 : ℝ) < u; linarith [hu.1]) 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
    calc ∫ u in (2 * T)..R, |Serr u * hatChi0' (u - t)|
        ≤ ∫ u in (2 * T)..R, (480000000 * C_L) * (1 / u ^ 2) :=
          intervalIntegral.integral_mono_on hR hi3.abs hint_inv2 hle
      _ = (480000000 * C_L) * ∫ u in (2 * T)..R, 1 / u ^ 2 := intervalIntegral.integral_const_mul _ _
      _ = (480000000 * C_L) * (1 / (2 * T) - 1 / R) := by rw [heval]
      _ ≤ (480000000 * C_L) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 1 / (2 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.add_one_le_exp (100 : ℝ)]
          have h2 : 0 ≤ 1 / R := div_nonneg zero_le_one (by linarith)
          linarith
      _ ≤ 500000000 * C_L := by linarith
  have e1 := abs_add_le (∫ u in (10 : ℝ)..u₀, Serr u * hatChi0' (u - t))
    ((∫ u in u₀..(2 * T), Serr u * hatChi0' (u - t)) + ∫ u in (2 * T)..R, Serr u * hatChi0' (u - t))
  have e2 := abs_add_le (∫ u in u₀..(2 * T), Serr u * hatChi0' (u - t))
    (∫ u in (2 * T)..R, Serr u * hatChi0' (u - t))
  nlinarith

lemma localZeroSum_asymp_bound :
    ∃ C_A : ℝ, 0 ≤ C_A ∧ ∀ T L₀ : ℝ, Real.exp 100 ≤ T → Real.log T / 2 ≤ L₀ → L₀ ≤ Real.log T →
      ∀ t ∈ Icc (Real.sqrt T) T,
        |localZeroSum L₀ t - kernG L₀ 0 * Real.log t| ≤ C_A * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨C_r, hCr_nn, hCr⟩ := abs_localZeroSum_sub_posChi0_le
  obtain ⟨C_L, hCL_pos, hCL⟩ := exists_littlewood_Serr_bound
  set C_chi : ℝ := 300000000 * Nzeta 10 + 2000000000 + 3000000000 * C_L
  have hCchi_nn : 0 ≤ C_chi := by
    have := Nzeta_nonneg 10; positivity
  refine ⟨C_r + C_chi, by positivity, fun T L₀ hT hLlo hLhi t ht => ?_⟩
  have hT10 : Real.exp 10 ≤ T := (Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 100)).trans hT
  have hlogT : 100 ≤ Real.log T := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 100) hT
  have hL4 : 4 ≤ L₀ := by linarith
  have hLpos : 0 < L₀ := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 100) hT
  have hllT_ge2 : 2 ≤ Real.log (Real.log T) := by
    have h1 : Real.exp 2 ≤ 100 := by
      have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2 : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (Real.log T) := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hratio_ge1 : 1 ≤ Real.log T / Real.log (Real.log T) := by
    rw [one_le_div (by linarith)]
    exact le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have ht40 : 40 ≤ t := by
    have h40_sq : (40 : ℝ) ^ 2 ≤ Real.exp 100 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hp := pow_le_pow_left₀ (by norm_num) he1 100
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      have h1600 : (40 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 100 := by norm_num
      linarith
    have hsq : 40 ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]
      exact Real.sqrt_le_sqrt (h40_sq.trans hT)
    linarith [ht.1]
  set f : ℂ → ℝ := fun z => if 0 < z.im then zetaMult z * hatChi0 (z.im - t) else 0
  set S_pos : ℝ := ∑' z : ℂ, f z
  have hsum_chi := summable_zetaMult_mul_of_cubic (C := 20000000) (by positivity) abs_hatChi0_le t
  have hsum_f : Summable f := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hsum_chi.norm)
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hpos_bd : |S_pos - Real.log t| ≤ C_chi * (Real.log T / Real.log (Real.log T)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hhas := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_f.hasSum (ε / 2) (by linarith))
    obtain ⟨S₀, hS₀⟩ := hhas
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (640000000 * C_L / ε)
    set n : ℕ := max (max (⌈2 * T⌉₊ + 1) 100) (max (S₀.sup (fun z => ⌈z.im⌉₊) + 1) (M₀ + 1))
    have hn10 : 10 ≤ n := by omega
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    have hn_2T : 2 * T ≤ (n : ℝ) := by
      calc 2 * T ≤ (⌈2 * T⌉₊ : ℝ) := Nat.le_ceil (2 * T)
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈2 * T⌉₊ ≤ n)
    obtain ⟨Zn, hZn, _, _⟩ := exists_posZeroFinset (n : ℝ) hn3
    have hsum_eq : ∑ z ∈ S₀ ∪ Zn, f z = ∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t) := by
      have hsub_eq : ∑ z ∈ S₀ ∪ Zn, f z = ∑ z ∈ Zn, f z := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun z hzU hznot => ?_
        dsimp [f]
        split_ifs with hpos
        · unfold zetaMult
          split_ifs with hstrip
          · by_cases hζ0 : riemannZeta z = 0
            · exfalso
              apply hznot
              rw [hZn]
              have hzS₀ : z ∈ S₀ := (Finset.mem_union.mp hzU).resolve_right hznot
              have hle_sup : ⌈z.im⌉₊ ≤ S₀.sup (fun w => ⌈w.im⌉₊) :=
                Finset.le_sup (f := fun w : ℂ => ⌈w.im⌉₊) hzS₀
              have hle_n : z.im ≤ (n : ℝ) :=
                (Nat.le_ceil z.im).trans (by exact_mod_cast (by omega : ⌈z.im⌉₊ ≤ n))
              exact ⟨hstrip.1, hstrip.2, hpos, hle_n, hζ0⟩
            · have hne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hstrip; linarith [hstrip.2]
              rw [analyticOrderNatAt_zeta_eq_zero_of_ne_zero hne1 hζ0]; simp
          · simp
        · rfl
      rw [hsub_eq]
      refine Finset.sum_congr rfl fun z hz => ?_
      dsimp [f]; rw [if_pos ((hZn z).mp hz).2.2.1]
    have hdist : |∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t) - S_pos| < ε / 2 := by
      have hd := hS₀ (S₀ ∪ Zn) Finset.subset_union_left
      rw [Real.dist_eq, hsum_eq] at hd
      exact hd
    have habel := posChi0_finset_abel hn10 t hZn
    have hi010 := intervalIntegrable_Nzeta_mul_hatChi0' (t := t) (by norm_num : (0 : ℝ) ≤ 10)
    have hi10n := intervalIntegrable_Nzeta_mul_hatChi0' (t := t) (by exact_mod_cast hn10 : (10 : ℝ) ≤ (n : ℝ))
    have hM_int : IntervalIntegrable (fun u : ℝ => Mzeta u * hatChi0' (u - t)) volume 10 (n : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hn10 : (10 : ℝ) ≤ (n : ℝ))]
      have hcM : ContinuousOn Mzeta (Icc (10 : ℝ) (n : ℝ)) := by
        unfold Mzeta
        refine (continuousOn_id.div_const _).mul ?_
        exact Real.continuousOn_log.comp (continuousOn_id.div_const _) fun u hu =>
          ne_of_gt (div_pos (by linarith [hu.1]) (by positivity))
      exact hcM.mul (continuous_hatChi0'.comp (continuous_id.sub continuous_const)).continuousOn
    have hS_int := intervalIntegrable_Serr_mul_hatChi0' (t := t) (by norm_num : (1 : ℝ) ≤ 10)
      (by exact_mod_cast hn10 : (10 : ℝ) ≤ (n : ℝ))
    have hsplit_int : (∫ u in (0 : ℝ)..(n : ℝ), Nzeta u * hatChi0' (u - t)) =
        (∫ u in (0 : ℝ)..10, Nzeta u * hatChi0' (u - t)) +
        (∫ u in (10 : ℝ)..(n : ℝ), Mzeta u * hatChi0' (u - t)) +
        (∫ u in (10 : ℝ)..(n : ℝ), Serr u * hatChi0' (u - t)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi010 hi10n, add_assoc]
      congr 1
      rw [← intervalIntegral.integral_add hM_int hS_int]
      refine intervalIntegral.integral_congr fun u _ => by unfold Serr; ring
    have h010_bd : |∫ u in (0 : ℝ)..10, Nzeta u * hatChi0' (u - t)| ≤ 300000000 * Nzeta 10 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num : (0 : ℝ) ≤ 10)
        (f := fun u => Nzeta u * hatChi0' (u - t))
      refine h1.trans ?_
      calc ∫ u in (0 : ℝ)..10, |Nzeta u * hatChi0' (u - t)|
          ≤ ∫ _ in (0 : ℝ)..10, (Nzeta 10 * 30000000 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hi010.abs intervalIntegrable_const fun u hu => ?_
            rw [abs_mul, abs_of_nonneg (Nzeta_nonneg u)]
            have h1' : Nzeta u ≤ Nzeta 10 := Nzeta_mono hu.2
            have h2' : |hatChi0' (u - t)| ≤ 30000000 :=
              (abs_hatChi0'_le _).trans (div_le_self (by norm_num) (by linarith [pow_nonneg (abs_nonneg (u - t)) 3]))
            exact mul_le_mul h1' h2' (abs_nonneg _) (Nzeta_nonneg 10)
        _ = 300000000 * Nzeta 10 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hM_bd := abs_Mzeta_ibp_sub_log_le (R := (n : ℝ)) ht40 (by linarith [ht.2, hn_2T])
    have hS_bd := abs_Serr_integral_le hCL_pos hCL hT ht.1 ht.2 hn_2T
    have htail_bd : |Serr (n : ℝ) * hatChi0 ((n : ℝ) - t)| ≤ ε / 2 := by
      rw [abs_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsn : |Serr (n : ℝ)| ≤ 2 * C_L * (n : ℝ) := by
        have h1' := hCL (n : ℝ) (by exact_mod_cast hn10)
        have hl : Real.log (n : ℝ) ≤ (n : ℝ) := le_trans (Real.log_le_sub_one_of_pos hn_pos) (by linarith)
        have hll10 : (1 / 2 : ℝ) ≤ Real.log (Real.log 10) := by
          have h1'' : Real.exp 2 ≤ 10 := by
            have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            have h2'' : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
            rw [← Real.exp_nat_mul] at h2''; norm_num at h2''; linarith
          have hl10 : 2 ≤ Real.log 10 := by
            calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
              _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 2) h1''
          have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
            _ ≤ Real.log (Real.log 10) := Real.log_le_log (Real.exp_pos _) (by linarith)
        have hll : (1 / 2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
          hll10.trans (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hn10)))
        calc |Serr (n : ℝ)| ≤ C_L * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := h1'
          _ ≤ C_L * (n : ℝ) / (1 / 2) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hl hCL_pos.le) (by norm_num) hll
          _ = 2 * C_L * (n : ℝ) := by ring
      have hchin : |hatChi0 ((n : ℝ) - t)| ≤ 160000000 / (n : ℝ) ^ 3 := by
        refine (abs_hatChi0_le _).trans ?_
        have hge : (n : ℝ) / 2 ≤ |(n : ℝ) - t| := by
          rw [abs_of_nonneg (by linarith [ht.2, hn_2T])]; linarith [ht.2, hn_2T]
        have hc := pow_le_pow_left₀ (by positivity) hge 3
        have hden : (n : ℝ) ^ 3 / 8 ≤ 1 + |(n : ℝ) - t| ^ 3 := by
          have : ((n : ℝ) / 2) ^ 3 = (n : ℝ) ^ 3 / 8 := by ring
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hM_lt : 640000000 * C_L / ε < (n : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast (by omega : M₀ ≤ n))
      have h1 : (2 * C_L * (n : ℝ)) * (160000000 / (n : ℝ) ^ 3) = 320000000 * C_L / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      have h2 : 320000000 * C_L / (n : ℝ) ^ 2 ≤ ε / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul : 640000000 * C_L < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hM_lt
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      exact (mul_le_mul hsn hchin (abs_nonneg _) (by positivity)).trans (by rw [h1]; exact h2)
    have hdiff_id : (∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - Real.log t =
        Serr (n : ℝ) * hatChi0 ((n : ℝ) - t) +
        (((-∫ u in (10 : ℝ)..(n : ℝ), Mzeta u * hatChi0' (u - t)) + Mzeta (n : ℝ) * hatChi0 ((n : ℝ) - t)) - Real.log t) +
        (-(∫ u in (0 : ℝ)..10, Nzeta u * hatChi0' (u - t))) +
        (-(∫ u in (10 : ℝ)..(n : ℝ), Serr u * hatChi0' (u - t))) := by
      rw [habel, hsplit_int]; unfold Serr; ring
    have hZn_bd : |(∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - Real.log t| ≤
        ε / 2 + C_chi * (Real.log T / Real.log (Real.log T)) := by
      rw [hdiff_id]
      have e1 := abs_add_le (Serr (n : ℝ) * hatChi0 ((n : ℝ) - t) +
        (((-∫ u in (10 : ℝ)..(n : ℝ), Mzeta u * hatChi0' (u - t)) + Mzeta (n : ℝ) * hatChi0 ((n : ℝ) - t)) - Real.log t) +
        (-(∫ u in (0 : ℝ)..10, Nzeta u * hatChi0' (u - t))))
        (-(∫ u in (10 : ℝ)..(n : ℝ), Serr u * hatChi0' (u - t)))
      have e2 := abs_add_le (Serr (n : ℝ) * hatChi0 ((n : ℝ) - t) +
        (((-∫ u in (10 : ℝ)..(n : ℝ), Mzeta u * hatChi0' (u - t)) + Mzeta (n : ℝ) * hatChi0 ((n : ℝ) - t)) - Real.log t))
        (-(∫ u in (0 : ℝ)..10, Nzeta u * hatChi0' (u - t)))
      have e3 := abs_add_le (Serr (n : ℝ) * hatChi0 ((n : ℝ) - t))
        (((-∫ u in (10 : ℝ)..(n : ℝ), Mzeta u * hatChi0' (u - t)) + Mzeta (n : ℝ) * hatChi0 ((n : ℝ) - t)) - Real.log t)
      rw [abs_neg] at e1
      rw [abs_neg] at e2
      have hN10_nn : 0 ≤ Nzeta 10 := Nzeta_nonneg 10
      dsimp [C_chi]
      nlinarith
    have htri : |S_pos - Real.log t| ≤
        |(∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - S_pos| +
        |(∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - Real.log t| := by
      have h1 := abs_sub ((∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - Real.log t)
        ((∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - S_pos)
      have h2 : ((∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - Real.log t) -
          ((∑ z ∈ Zn, zetaMult z * hatChi0 (z.im - t)) - S_pos) = S_pos - Real.log t := by ring
      rw [h2] at h1; linarith
    linarith
  have hrem := hCr T L₀ t hT10 hLlo hLhi ht.1 ht.2
  have hk0_nn : 0 ≤ kernG L₀ 0 := kernG_nonneg hLpos 0
  have hk0_le1 : kernG L₀ 0 ≤ 1 := (kernG_zero_bounds hL4).2
  have hsplit : localZeroSum L₀ t - kernG L₀ 0 * Real.log t =
      (localZeroSum L₀ t - kernG L₀ 0 * S_pos) + kernG L₀ 0 * (S_pos - Real.log t) := by ring
  rw [hsplit]
  have e1 := abs_add_le (localZeroSum L₀ t - kernG L₀ 0 * S_pos) (kernG L₀ 0 * (S_pos - Real.log t))
  rw [abs_mul, abs_of_nonneg hk0_nn] at e1
  have hm : kernG L₀ 0 * |S_pos - Real.log t| ≤ C_chi * (Real.log T / Real.log (Real.log T)) :=
    (mul_le_mul hk0_le1 hpos_bd (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  nlinarith

end Conrey1989
