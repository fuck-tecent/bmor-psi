import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage1C
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Stage2Smooth
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Factor

/-!
`Part2DispStage2A`: First half of Stage-2 dispersion for Part 2 (`Pascadi 2025` smooth numbers
up to `x^{5/8 - ε}`):
1. Periodic integer-argument `invPhaseZ`, `d_a ∣ |a|` reduction `invPhase_mul_div_eq`, and
   `r_eff`-smooth part `rSmoothPart r n` (`≤ r * powPart n`).
2. Smoothly truncated off-diagonal Stage-1 sum `stage1S1OffSmoothTrunc` (exact telescoping
   `dyadicBump` cutoff at `2^J_H`), tail bound `stage1_S1_off_smooth_trunc_tail_bound`,
   and Archimedean phase removal `stage1S1OffSmoothTrunc → stage1S1OffSmoothRecip`.
3. Exact reindexing by `(d_a, s_r, r_nat, g_k, g_u, g_kv, v_0, b_k, s_h, j_B)`, 3D Mellin–Fourier
   separation via `Part2Stage2Smooth`, and Stage-2 Cauchy–Schwarz over `(u₁, k₂')` outside
   (`stage1S1OffSmoothRecip_le_of_squared_bound`).
4. Opening `stage2SquaredSum = stage2Diag2 + stage2Off2` and exact `stage2Diag2_bound`.
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2A

open Finset Filter MeasureTheory Set ArithmeticFunction
open scoped BigOperators FourierTransform SchwartzMap Real Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth

/-! ### 1. Periodic `invPhaseZ`, `d_a` reduction, and `rSmoothPart` -/

/-- Periodic integer-argument version of `invPhase`: agrees with `invPhase m q t` on all `q : ℕ`
and is periodic modulo `m` on all `q : ℤ`. -/
def invPhaseZ (m : ℕ) (q : ℤ) (t : ℤ) : ℂ :=
  if 1 ≤ m then invPhase m ((q % (m : ℤ)).toNat) t else 0

theorem invPhaseZ_natCast {m q : ℕ} (hm : 1 ≤ m) (t : ℤ) :
    invPhaseZ m (q : ℤ) t = invPhase m q t := by
  unfold invPhaseZ
  rw [ite_eq_left hm]
  have hmod : (((q : ℤ) % (m : ℤ)).toNat) = q % m := by
    have hnn : 0 ≤ (q : ℤ) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    exact_mod_cast (show (((q : ℤ) % (m : ℤ)).toNat : ℤ) = ((q % m : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg hnn]; exact_mod_cast rfl)
  rw [hmod]
  exact invPhase_congr_mod (by simp [ZMod.natCast_mod]) rfl

theorem invPhaseZ_periodic (m : ℕ) (q k t : ℤ) :
    invPhaseZ m (q + k * (m : ℤ)) t = invPhaseZ m q t := by
  unfold invPhaseZ
  split_ifs
  · rw [Int.add_mul_emod_self_right]
  · rfl

theorem invPhaseZ_congr_mod {m : ℕ} (_hm : 1 ≤ m) {q₁ q₂ : ℤ}
    (hq : (q₁ : ZMod m) = (q₂ : ZMod m)) (t : ℤ) :
    invPhaseZ m q₁ t = invPhaseZ m q₂ t := by
  have hdvd : (m : ℤ) ∣ q₁ - q₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hq, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hq1 : q₁ = q₂ + k * (m : ℤ) := by linarith
  rw [hq1, invPhaseZ_periodic]

theorem invPhaseZ_norm_le_one (m : ℕ) (q t : ℤ) : ‖invPhaseZ m q t‖ ≤ 1 := by
  unfold invPhaseZ
  split_ifs
  · exact invPhase_norm_le_one _ _ _
  · simp

theorem invPhase_mul_div_eq {k₁ d_a q' : ℕ} {a h : ℤ} (hk₁ : 1 ≤ k₁) (_hd : 1 ≤ d_a)
    (hd_a : (d_a : ℤ) ∣ a) (hdk : d_a.Coprime k₁) :
    invPhase k₁ (d_a * q') (-a * h) = invPhase k₁ q' (-(a / (d_a : ℤ)) * h) := by
  let : NeZero k₁ := ⟨by omega⟩
  have hiff : (d_a * q').Coprime k₁ ↔ q'.Coprime k₁ := by
    rw [Nat.coprime_mul_iff_left]; exact ⟨fun h => h.2, fun h => ⟨hdk, h⟩⟩
  by_cases hq : q'.Coprime k₁
  · have hq' : (d_a * q').Coprime k₁ := hiff.mpr hq
    rw [invPhase_eq_stdAddChar hq', invPhase_eq_stdAddChar hq]
    congr 1
    have ha_eq : a = (d_a : ℤ) * (a / (d_a : ℤ)) := (Int.mul_ediv_cancel' hd_a).symm
    have hu_eq : ZMod.unitOfCoprime (d_a * q') hq' =
        ZMod.unitOfCoprime d_a hdk * ZMod.unitOfCoprime q' hq := by
      ext; simp [ZMod.unitOfCoprime]
    rw [hu_eq, mul_inv, Units.val_mul]
    have hda_mul : ((d_a : ℤ) : ZMod k₁) * (↑(ZMod.unitOfCoprime d_a hdk)⁻¹ : ZMod k₁) = 1 := by
      rw [Int.cast_natCast]
      exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime d_a hdk)
    have hnum : ((-a * h : ℤ) : ZMod k₁) =
        ((-(a / (d_a : ℤ)) * h : ℤ) : ZMod k₁) * ((d_a : ℤ) : ZMod k₁) := by
      conv_lhs => rw [ha_eq]
      push_cast; ring
    rw [hnum]
    calc ((-(a / (d_a : ℤ)) * h : ℤ) : ZMod k₁) * ((d_a : ℤ) : ZMod k₁) *
            ((↑(ZMod.unitOfCoprime d_a hdk)⁻¹ : ZMod k₁) * (↑(ZMod.unitOfCoprime q' hq)⁻¹ : ZMod k₁))
        = ((-(a / (d_a : ℤ)) * h : ℤ) : ZMod k₁) * (↑(ZMod.unitOfCoprime q' hq)⁻¹ : ZMod k₁) *
            (((d_a : ℤ) : ZMod k₁) * (↑(ZMod.unitOfCoprime d_a hdk)⁻¹ : ZMod k₁)) := by ring
      _ = _ := by rw [hda_mul, mul_one]
  · have hnq' : ¬ (d_a * q').Coprime k₁ := fun h => hq (hiff.mp h)
    unfold invPhase
    simp only [hnq', hq, dite_false]

/-- The `r`-smooth part of `n`: product of all prime powers `p^{v_p(n)}` with `p ∣ r`. -/
def rSmoothPart (r n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ∣ r), p ^ (n.factorization p)

theorem rSmoothPart_pos (r n : ℕ) : 1 ≤ rSmoothPart r n := by
  unfold rSmoothPart
  exact Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))

theorem rSmoothPart_dvd (r n : ℕ) : rSmoothPart r n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  · unfold rSmoothPart
    have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    conv_rhs => rw [← hfac]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ (n.factorization p))
      (Finset.filter_subset (fun p => p ∣ r) n.primeFactors)

theorem div_rSmoothPart_coprime {r n : ℕ} (_hr : 1 ≤ r) (hn : 1 ≤ n) :
    (n / rSmoothPart r n).Coprime r := by
  have hne : n ≠ 0 := by omega
  have hg_pos : 0 < rSmoothPart r n := rSmoothPart_pos r n
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hp_div : p ∣ n / rSmoothPart r n := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hp_r : p ∣ r := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have hp_n : p ∣ n := dvd_trans hp_div (Nat.div_dvd_of_dvd (rSmoothPart_dvd r n))
  have hp_mem : p ∈ n.primeFactors.filter (fun q => q ∣ r) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_n, hne⟩, hp_r⟩
  have hpow_dvd : p ^ (n.factorization p) ∣ rSmoothPart r n :=
    Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q)) hp_mem
  have hmul_dvd : p ^ (n.factorization p + 1) ∣ n := by
    have h1 : p ^ (n.factorization p) * p ∣ rSmoothPart r n * (n / rSmoothPart r n) :=
      Nat.mul_dvd_mul hpow_dvd hp_div
    rw [Nat.mul_div_cancel' (rSmoothPart_dvd r n), ← pow_succ] at h1
    exact h1
  have hle := (hp_prime.pow_dvd_iff_le_factorization hne).mp hmul_dvd
  omega

theorem rSmoothPart_dvd_mul_powPart {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    rSmoothPart r n ∣ r * powPart n := by
  have hne : n ≠ 0 := by omega
  have hrne : r ≠ 0 := by omega
  have hpow_ne : powPart n ≠ 0 := by have := powPart_pos n; omega
  have hprod_ne : r * powPart n ≠ 0 := Nat.mul_ne_zero hrne hpow_ne
  have hg_ne : rSmoothPart r n ≠ 0 := by have := rSmoothPart_pos r n; omega
  rw [← Nat.factorization_le_iff_dvd hg_ne hprod_ne]
  intro p
  by_cases hp : p ∈ n.primeFactors.filter (fun q => q ∣ r)
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_r : p ∣ r := (Finset.mem_filter.mp hp).2
    have hv_g : (rSmoothPart r n).factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hg_ne hne).mpr (rSmoothPart_dvd r n) p
    rw [Nat.factorization_mul hrne hpow_ne, Finsupp.coe_add, Pi.add_apply]
    by_cases he : n.factorization p ≤ 1
    · have hpr1 : 1 ≤ r.factorization p := hp_prime.factorization_pos_of_dvd hrne hp_r
      omega
    · have he2 : 2 ≤ n.factorization p := by omega
      have hpe : p ^ (n.factorization p) ∣ powPart n := by
        unfold powPart
        exact Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q))
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, he2⟩)
      have hv_pow : n.factorization p ≤ (powPart n).factorization p :=
        (hp_prime.pow_dvd_iff_le_factorization hpow_ne).mp hpe
      omega
  · by_cases hpp : p.Prime
    · have hndvd : ¬ p ∣ rSmoothPart r n := by
        have hcop : p.Coprime (rSmoothPart r n) := by
          unfold rSmoothPart
          refine Nat.coprime_prod_right_iff.mpr fun q hq => Nat.Coprime.pow_right _ ?_
          have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have hne_pq : p ≠ q := fun h => hp (h ▸ hq)
          exact (Nat.coprime_primes hpp hq_prime).mpr hne_pq
        exact hpp.coprime_iff_not_dvd.mp hcop
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpp]; exact Nat.zero_le _

theorem rSmoothPart_le_mul_powPart {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    rSmoothPart r n ≤ r * powPart n :=
  Nat.le_of_dvd (Nat.mul_pos hr (powPart_pos n)) (rSmoothPart_dvd_mul_powPart hr hn)

theorem odd_rSmoothPart_and_div {r n : ℕ} (hn : Odd n) :
    Odd (rSmoothPart r n) ∧ Odd (n / rSmoothPart r n) := by
  have hmul : rSmoothPart r n * (n / rSmoothPart r n) = n := Nat.mul_div_cancel' (rSmoothPart_dvd r n)
  rw [← hmul] at hn
  exact Nat.odd_mul.mp hn

/-! ### 2. Smoothly truncated Stage-1 off-diagonal sum, tail bound, and phase removal -/

/-- Telescoping smooth frequency cutoff `∑_{j=0}^{J_H} dyadicBump (|h| / 2^j)`:
equals `1` for `1 ≤ |h| ≤ 2^{J_H}`, `∈ [0, 1]` everywhere, and `= 0` for `|h| ≥ 2^{J_H + 1}`. -/
def smoothFreqCut (J_H : ℕ) (h : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (J_H + 1), dyadicBump ((h.natAbs : ℝ) / (2 : ℝ) ^ j)

theorem smoothFreqCut_eq_sub (J_H : ℕ) (h : ℤ) :
    smoothFreqCut J_H h =
      dyadicStep (h.natAbs : ℝ) - dyadicStep ((h.natAbs : ℝ) / (2 : ℝ) ^ (J_H + 1)) := by
  unfold smoothFreqCut
  induction J_H with
  | zero => simp [dyadicBump]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp only [dyadicBump]
    have hdiv : (h.natAbs : ℝ) / (2 : ℝ) ^ (n + 1) / 2 = (h.natAbs : ℝ) / (2 : ℝ) ^ (n + 2) := by
      rw [div_div, ← pow_succ]
    rw [hdiv]; ring

theorem smoothFreqCut_eq_one {J_H : ℕ} {h : ℤ} (h1 : 1 ≤ h.natAbs) (h2 : h.natAbs ≤ 2 ^ J_H) :
    smoothFreqCut J_H h = 1 :=
  sum_dyadicBump_eq_one J_H (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem smoothFreqCut_eq_zero_of_ge {J_H : ℕ} {h : ℤ} (hge : 2 ^ (J_H + 1) ≤ h.natAbs) :
    smoothFreqCut J_H h = 0 := by
  rw [smoothFreqCut_eq_sub]
  have h1 : (1 : ℝ) ≤ (h.natAbs : ℝ) := by
    have : 1 ≤ 2 ^ (J_H + 1) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast this.trans hge
  have h2 : (1 : ℝ) ≤ (h.natAbs : ℝ) / (2 : ℝ) ^ (J_H + 1) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hge)
  rw [dyadicStep_one_of_ge h1, dyadicStep_one_of_ge h2, sub_self]

theorem abs_one_sub_smoothFreqCut_le_one (J_H : ℕ) {h : ℤ} (hh : h ≠ 0) :
    |1 - smoothFreqCut J_H h| ≤ 1 := by
  rw [smoothFreqCut_eq_sub]
  have h1 : (1 : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hh
  rw [dyadicStep_one_of_ge h1, sub_sub_cancel]
  dsimp only [dyadicStep]
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- Smoothly truncated Stage-1 off-diagonal sum (`1 ≤ |h| < 2^{J_H + 1}` weighted by `smoothFreqCut J_H h`). -/
def stage1S1OffSmoothTrunc (R_Q J_H : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℂ :=
  (M : ℂ) * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
        if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
          (α k₁ : ℂ) * (α k₂ : ℂ) *
            ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
              (smoothFreqCut J_H h : ℂ) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
        else 0

/-- Reciprocity-flipped smoothly truncated Stage-1 off-diagonal sum (`e(a h / (q k₁)) → 1`). -/
def stage1S1OffSmoothRecip (R_Q J_H : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℂ :=
  (M : ℂ) * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
        if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
          (α k₁ : ℂ) * (α k₂ : ℂ) *
            ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
              (smoothFreqCut J_H h : ℂ) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
        else 0

/-- Arbitrary-order tail bound for smooth truncation `stage1S1OffHnz - stage1S1OffSmoothTrunc`. -/
theorem stage1_S1_off_smooth_trunc_tail_bound {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R_Q J_H : ℕ} {Q M K : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
      1 ≤ Q → 1 ≤ M → 1 ≤ K → Q ≤ 4 * K →
      (∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * K ∧ |α k| ≤ 1) →
      ‖stage1S1OffHnz R_Q Q M Kset α a - stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a‖ ≤
        C * K ^ 2 * (Q / (M * (2 : ℝ) ^ J_H)) ^ (N - 1) := by
  obtain ⟨Cf, hCf, htail⟩ := fourier_tsum_trunc_bound dispPhiS hN
  refine ⟨1000 * 3 ^ N * Cf, by positivity, ?_⟩
  intro R_Q J_H Q M K Kset α a hQ1 hM1 hK1 hQK hKset
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  have hKpos : 0 < K := by linarith
  set H₀ : ℕ := 2 ^ J_H
  have hH0_pos : 1 ≤ H₀ := Nat.one_le_pow _ _ (by decide)
  have hH0_R : (H₀ : ℝ) = (2 : ℝ) ^ J_H := by unfold H₀; push_cast; rfl
  have hKcard : (Kset.card : ℝ) ≤ 4 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊4 * K⌋₊ := fun k hk => by
      have h := hKset k hk
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith), Nat.le_floor h.2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊4 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊4 * K⌋₊ : ℝ) := by simp
      _ ≤ 4 * K := Nat.floor_le (by positivity)
  unfold stage1S1OffHnz stage1S1OffSmoothTrunc
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hMpos.le).trans ?_
  have hq_each : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      ‖(((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) *
                ∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0
            else 0) -
        (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) *
                ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
            else 0)‖ ≤
      if (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2) then
        (2 / Q) * (4 * K) * (12 * K / Q) * (Cf * (3 * Q / M) * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1))
      else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hqI : (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2)
    · rw [ite_eq_left hqI, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (dispPhi_nonneg _) hqpos.le)]
      have hphi_q : dispPhi ((q : ℝ) / Q) / (q : ℝ) ≤ 2 / Q := by
        calc dispPhi ((q : ℝ) / Q) / (q : ℝ) ≤ 1 / (Q / 2) :=
              div_le_div₀ zero_le_one (dispPhi_le_one _) (by positivity) hqI.1
          _ = 2 / Q := by ring
      rw [← Finset.sum_sub_distrib]
      have hk1_bd : ∀ k₁ ∈ Kset,
          ‖(∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑' h : ℤ, if h ≠ 0 then
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                  else 0
              else 0) -
            (∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
              else 0)‖ ≤
          (12 * K / Q) * (Cf * (3 * Q / M) * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1)) := by
        intro k₁ hk₁
        have hk1_p := hKset k₁ hk₁
        rw [← Finset.sum_sub_distrib]
        set S₂ : Finset ℕ := (Kset.filter (fun k₂ => k₂ ≠ k₁)).filter (fun k₂ : ℕ => k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q))
        have hS2_card : (S₂.card : ℝ) ≤ 12 * K / Q := by
          let φ : ℕ → ℕ := fun k₂ => k₂ / q
          have hinj : Set.InjOn φ (S₂ : Set ℕ) := fun x hx y hy hxy => by
            have hmod : x % q = y % q := (ZMod.natCast_eq_natCast_iff' x y q).mp
              ((Finset.mem_filter.mp hx).2.2.symm.trans (Finset.mem_filter.mp hy).2.2)
            have h1 := Nat.div_add_mod x q; have h2 := Nat.div_add_mod y q
            dsimp only [φ] at hxy; rw [hxy, hmod] at h1; linarith
          have hsub : S₂.image φ ⊆ Finset.range (⌊8 * K / Q⌋₊ + 1) := by
            intro m hm
            obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
            have hk₂_le := (hKset k₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1).2.1
            have hdiv_le : ((k₂ / q : ℕ) : ℝ) ≤ 8 * K / Q := by
              have h1 : ((k₂ / q : ℕ) : ℝ) * (q : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.div_mul_le_self k₂ q
              calc ((k₂ / q : ℕ) : ℝ) ≤ (k₂ : ℝ) / (q : ℝ) := (le_div_iff₀ hqpos).mpr h1
                _ ≤ (4 * K) / (Q / 2) := div_le_div₀ (by positivity) hk₂_le (by positivity) hqI.1
                _ = 8 * K / Q := by ring
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hdiv_le))
          have hcard_n : S₂.card ≤ ⌊8 * K / Q⌋₊ + 1 := by
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
          have hfl : (⌊8 * K / Q⌋₊ : ℝ) ≤ 8 * K / Q := Nat.floor_le (by positivity)
          have h1le : (1 : ℝ) ≤ 4 * K / Q := (one_le_div hQpos).mpr hQK
          have hcast : (S₂.card : ℝ) ≤ (⌊8 * K / Q⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_n
          calc (S₂.card : ℝ) ≤ (⌊8 * K / Q⌋₊ : ℝ) + 1 := hcast
            _ ≤ 8 * K / Q + 4 * K / Q := add_le_add hfl h1le
            _ = 12 * K / Q := by ring
        have hrew_sum :
            (∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              ((if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) *
                    ∑' h : ℤ, if h ≠ 0 then
                      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                    else 0
                else 0) -
               (if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) *
                    ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                      (smoothFreqCut J_H h : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0))) =
            ∑ k₂ ∈ S₂, (α k₁ : ℂ) * (α k₂ : ℂ) *
              ((∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0) -
               (∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))) := by
          conv_rhs => dsimp only [S₂]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> ring
        rw [hrew_sum]
        refine (norm_sum_le _ _).trans ?_
        have hk2_each : ∀ k₂ ∈ S₂,
            ‖(α k₁ : ℂ) * (α k₂ : ℂ) *
              ((∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0) -
               (∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)))‖ ≤
              Cf * (3 * Q / M) * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1) := by
          intro k₂ hk₂
          have hk₂_in := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hα12 : |α k₁| * |α k₂| ≤ 1 :=
            (mul_le_mul hk1_p.2.2 (hKset k₂ hk₂_in).2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          refine (mul_le_mul_of_nonneg_right hα12 (norm_nonneg _)).trans ?_
          rw [one_mul]
          -- Express the difference as `∑' h : ℤ, if h ∉ Icc (-H₀) H₀ then 𝓕 dispPhiS (h * (M/q)) * c h else 0`.
          let c : ℤ → ℂ := fun h =>
            if h ≠ 0 then ((1 - smoothFreqCut J_H h : ℝ) : ℂ) * invPhase q k₁ (a * h) else 0
          have hc_bd : ∀ h : ℤ, ‖c h‖ ≤ 1 := fun h => by
            dsimp only [c]; split_ifs with hh
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact (mul_le_mul (abs_one_sub_smoothFreqCut_le_one J_H hh) (invPhase_norm_le_one _ _ _)
                (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            · simp
          have htsum_eq :
              ((∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0) -
               (∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))) =
              (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h) -
              (∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h) := by
            have h2eq : ((2 ^ (J_H + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (J_H + 1) := by push_cast; rfl
            have hsumm1 : Summable (fun h : ℤ => if h ≠ 0 then
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) := by
              set L : ℝ := (q : ℝ) / M
              have hLpos : 0 < L := div_pos hqpos hMpos
              have hsc := (summable_schwartz_fourier_scaled dispPhiS hLpos).norm.mul_left L
              refine Summable.of_norm_bounded hsc fun h => ?_
              have harg : (h : ℝ) * M / (q : ℝ) = (h : ℝ) / L := by dsimp only [L]; rw [div_div_eq_mul_div]
              have hnorm_eq : L * ‖((L⁻¹ : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) / L)‖ =
                  ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ))‖ := by
                rw [harg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hLpos).le,
                  ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
              rw [hnorm_eq]
              split_ifs
              · rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _) (invPhase_norm_le_one _ _ _)
              · rw [norm_zero]; exact norm_nonneg _
            have hfin_tsum :
                (∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) =
                ∑' h : ℤ, if h ≠ 0 then (smoothFreqCut J_H h : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0 := by
              symm
              rw [tsum_eq_sum (s := (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0))]
              · refine Finset.sum_congr rfl fun h hh => by rw [ite_eq_left (Finset.mem_filter.mp hh).2]
              · intro h hh
                by_cases h0 : h = 0
                · simp [h0]
                · rw [ite_eq_left h0]
                  have hge : 2 ^ (J_H + 1) ≤ h.natAbs := by
                    simp only [Finset.mem_filter, Finset.mem_Icc, not_and_or, not_le] at hh
                    rcases hh with (hlt | hgt) | heq
                    · omega
                    · omega
                    · exact False.elim (heq h0)
                  rw [smoothFreqCut_eq_zero_of_ge hge, Complex.ofReal_zero, zero_mul, zero_mul]
            have hsumm2 : Summable (fun h : ℤ => if h ≠ 0 then (smoothFreqCut J_H h : ℂ) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) := by
              refine summable_of_ne_finset_zero (s := Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)) fun h hh => ?_
              split_ifs with h0
              · have hge : 2 ^ (J_H + 1) ≤ h.natAbs := by
                  simp only [Finset.mem_Icc, not_and_or, not_le] at hh; omega
                rw [smoothFreqCut_eq_zero_of_ge hge, Complex.ofReal_zero, zero_mul, zero_mul]
              · rfl
            have hinner_zero :
                (∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h) = 0 := by
              refine Finset.sum_eq_zero fun h hh => ?_
              dsimp only [c]
              by_cases h0 : h = 0
              · simp [h0]
              · rw [ite_eq_left h0]
                have h1 : 1 ≤ h.natAbs := Int.natAbs_pos.mpr h0
                have h2 : h.natAbs ≤ 2 ^ J_H := by
                  have hp := Finset.mem_Icc.mp hh; unfold H₀ at hp; omega
                rw [smoothFreqCut_eq_one h1 h2, sub_self, Complex.ofReal_zero, zero_mul, mul_zero]
            rw [hinner_zero, sub_zero, hfin_tsum, ← hsumm1.tsum_sub hsumm2]
            refine tsum_congr fun h => ?_
            dsimp only [c]
            by_cases h0 : h = 0
            · simp [h0]
            · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, mul_div_assoc]; push_cast; ring
          rw [htsum_eq]
          have hbd := htail (div_pos hMpos hqpos) (B_c := 1) zero_le_one hH0_pos c hc_bd
          refine hbd.trans ?_
          have hinv_le : ((M / (q : ℝ)) * (H₀ : ℝ))⁻¹ ≤ 3 * Q / (M * (H₀ : ℝ)) := by
            have hrew : ((M / (q : ℝ)) * (H₀ : ℝ))⁻¹ = (q : ℝ) / (M * (H₀ : ℝ)) := by
              field_simp [hMpos.ne', hqpos.ne', (show (0 : ℝ) < (H₀ : ℝ) by positivity).ne']
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith [hqI.2]) (by positivity)
          have hqM_le : 1 / (M / (q : ℝ)) ≤ 3 * Q / M := by
            rw [one_div_div]
            exact div_le_div_of_nonneg_right (by linarith [hqI.2]) hMpos.le
          calc Cf * 1 * ((M / (q : ℝ)) * (H₀ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))
              ≤ Cf * 1 * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1) * (3 * Q / M) := by
                have := pow_le_pow_left₀ (by positivity) hinv_le (N - 1)
                gcongr
            _ = Cf * (3 * Q / M) * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1) := by ring
        refine (Finset.sum_le_sum hk2_each).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hS2_card (by positivity)).trans_eq (by ring)
      have hsum_k1 : ‖∑ k₁ ∈ Kset, ((∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑' h : ℤ, if h ≠ 0 then
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                  else 0
              else 0) -
            (∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
              else 0))‖ ≤
          (4 * K) * ((12 * K / Q) * (Cf * (3 * Q / M) * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1))) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk1_bd).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hKcard (by positivity)
      calc (dispPhi ((q : ℝ) / Q) / (q : ℝ)) * _
          ≤ (2 / Q) * ((4 * K) * ((12 * K / Q) * (Cf * (3 * Q / M) * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1)))) :=
            mul_le_mul hphi_q hsum_k1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hqI]
      have hnot : (q : ℝ) / Q ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) := fun hm => hqI
        ⟨by have := (le_div_iff₀ hQpos).mp hm.1; linarith,
         by have := (div_le_iff₀ hQpos).mp hm.2; linarith⟩
      rw [dispPhi_eq_zero_of_not_mem hnot, zero_div, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, norm_zero]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq_each) hMpos.le).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hQcard : ((((Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs)).filter
      (fun q : ℕ => (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2))).card : ℝ) ≤ 3 * Q := by
    have hsub : ((Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs)).filter
        (fun q : ℕ => (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2)) ⊆ Finset.Icc 1 ⌊5 * Q / 2⌋₊ := fun q hq => by
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1,
        Nat.le_floor (Finset.mem_filter.mp hq).2.2⟩
    calc _ ≤ ((Finset.Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊5 * Q / 2⌋₊ : ℝ) := by simp
      _ ≤ 5 * Q / 2 := Nat.floor_le (by positivity)
      _ ≤ 3 * Q := by linarith
  have h3pow : (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1) = (3 : ℝ) ^ (N - 1) * (Q / (M * (2 : ℝ) ^ J_H)) ^ (N - 1) := by
    rw [hH0_R, mul_div_assoc, mul_pow]
  have h3powN : (3 : ℝ) * (3 : ℝ) ^ (N - 1) = (3 : ℝ) ^ N := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
  calc M * (_ * _)
      ≤ M * ((3 * Q) * ((2 / Q) * (4 * K) * (12 * K / Q) *
          (Cf * (3 * Q / M) * (3 * Q / (M * (H₀ : ℝ))) ^ (N - 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQcard (by positivity)) hMpos.le
    _ = 288 * ((3 : ℝ) * (3 : ℝ) ^ (N - 1)) * Cf * K ^ 2 * (Q / (M * (2 : ℝ) ^ J_H)) ^ (N - 1) := by
        rw [h3pow]; field_simp [hQpos.ne', hMpos.ne']; ring
    _ = 288 * 3 ^ N * Cf * K ^ 2 * (Q / (M * (2 : ℝ) ^ J_H)) ^ (N - 1) := by rw [h3powN]
    _ ≤ 1000 * 3 ^ N * Cf * K ^ 2 * (Q / (M * (2 : ℝ) ^ J_H)) ^ (N - 1) := by gcongr; norm_num

/-- Archimedean phase removal `stage1S1OffSmoothTrunc → stage1S1OffSmoothRecip`. -/
theorem norm_stage1S1OffSmoothTrunc_sub_recip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {R_Q J_H : ℕ} {Q M K : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
      1 ≤ Q → 1 ≤ M → 1 ≤ K → Q ≤ 4 * K →
      (∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * K ∧ |α k| ≤ 1) →
      ‖stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a - stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ ≤
        C * (a.natAbs : ℝ) * M * K * ((2 : ℝ) ^ J_H) ^ 2 / Q ^ 2 := by
  obtain ⟨Cf, hCf, hdec⟩ := schwartz_fourier_decay dispPhiS 0
  refine ⟨10000 * Real.pi * Cf, by positivity, ?_⟩
  intro R_Q J_H Q M K Kset α a hQ1 hM1 hK1 hQK hKset
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  have hKpos : 0 < K := by linarith
  set H₁ : ℕ := 2 ^ (J_H + 1)
  have hH1 : 1 ≤ H₁ := Nat.one_le_pow _ _ (by decide)
  have hH1R : (H₁ : ℝ) = 2 * (2 : ℝ) ^ J_H := by unfold H₁; push_cast; rw [pow_succ]; ring
  have hFbd : ∀ t : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) t‖ ≤ Cf := fun t => by
    simpa only [pow_zero, div_one] using hdec t
  have hcut_bd : ∀ h : ℤ, h ≠ 0 → |smoothFreqCut J_H h| ≤ 1 := fun h hh => by
    rw [smoothFreqCut_eq_sub, dyadicStep_one_of_ge (by exact_mod_cast Int.natAbs_pos.mpr hh)]
    dsimp only [dyadicStep]
    have h0 := Real.smoothTransition.nonneg (2 * ((h.natAbs : ℝ) / (2 : ℝ) ^ (J_H + 1)) - 1)
    have h1 := Real.smoothTransition.le_one (2 * ((h.natAbs : ℝ) / (2 : ℝ) ^ (J_H + 1)) - 1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hKcard : (Kset.card : ℝ) ≤ 4 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊4 * K⌋₊ := fun k hk => by
      have h := hKset k hk
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith), Nat.le_floor h.2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊4 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊4 * K⌋₊ : ℝ) := by simp
      _ ≤ 4 * K := Nat.floor_le (by positivity)
  unfold stage1S1OffSmoothTrunc stage1S1OffSmoothRecip
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hMpos.le).trans ?_
  have hq_term : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      ‖(((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) *
                ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
            else 0) -
        (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) *
                ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
            else 0)‖ ≤
      if (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2) then
        (2 / Q) * (4 * K) * (12 * K / Q) * (2 * (H₁ : ℝ)) * Cf * (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K))
      else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hqI : (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2)
    · rw [ite_eq_left hqI, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (dispPhi_nonneg _) hqpos.le)]
      have hphi_q : dispPhi ((q : ℝ) / Q) / (q : ℝ) ≤ 2 / Q := by
        calc dispPhi ((q : ℝ) / Q) / (q : ℝ) ≤ 1 / (Q / 2) :=
              div_le_div₀ zero_le_one (dispPhi_le_one _) (by positivity) hqI.1
          _ = 2 / Q := by ring
      rw [← Finset.sum_sub_distrib]
      have hk1_bd : ∀ k₁ ∈ Kset,
          ‖(∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
              else 0) -
            (∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
              else 0)‖ ≤
          (12 * K / Q) * (2 * (H₁ : ℝ)) * Cf * (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K)) := by
        intro k₁ hk₁
        have hk1_p := hKset k₁ hk₁
        have hk1_ge1 : 1 ≤ k₁ := by exact_mod_cast (show (0 : ℝ) < (k₁ : ℝ) by linarith)
        rw [← Finset.sum_sub_distrib]
        set S₂ : Finset ℕ := (Kset.filter (fun k₂ => k₂ ≠ k₁)).filter (fun k₂ : ℕ => k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q))
        have hS2_card : (S₂.card : ℝ) ≤ 12 * K / Q := by
          let φ : ℕ → ℕ := fun k₂ => k₂ / q
          have hinj : Set.InjOn φ (S₂ : Set ℕ) := fun x hx y hy hxy => by
            have hmod : x % q = y % q := (ZMod.natCast_eq_natCast_iff' x y q).mp
              ((Finset.mem_filter.mp hx).2.2.symm.trans (Finset.mem_filter.mp hy).2.2)
            have h1 := Nat.div_add_mod x q; have h2 := Nat.div_add_mod y q
            dsimp only [φ] at hxy; rw [hxy, hmod] at h1; linarith
          have hsub : S₂.image φ ⊆ Finset.range (⌊8 * K / Q⌋₊ + 1) := by
            intro m hm
            obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
            have hk₂_le := (hKset k₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1).2.1
            have hdiv_le : ((k₂ / q : ℕ) : ℝ) ≤ 8 * K / Q := by
              have h1 : ((k₂ / q : ℕ) : ℝ) * (q : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.div_mul_le_self k₂ q
              calc ((k₂ / q : ℕ) : ℝ) ≤ (k₂ : ℝ) / (q : ℝ) := (le_div_iff₀ hqpos).mpr h1
                _ ≤ (4 * K) / (Q / 2) := div_le_div₀ (by positivity) hk₂_le (by positivity) hqI.1
                _ = 8 * K / Q := by ring
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hdiv_le))
          have hcard_n : S₂.card ≤ ⌊8 * K / Q⌋₊ + 1 := by
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
          have hfl : (⌊8 * K / Q⌋₊ : ℝ) ≤ 8 * K / Q := Nat.floor_le (by positivity)
          have h1le : (1 : ℝ) ≤ 4 * K / Q := (one_le_div hQpos).mpr hQK
          have hcast : (S₂.card : ℝ) ≤ (⌊8 * K / Q⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_n
          calc (S₂.card : ℝ) ≤ (⌊8 * K / Q⌋₊ : ℝ) + 1 := hcast
            _ ≤ 8 * K / Q + 4 * K / Q := add_le_add hfl h1le
            _ = 12 * K / Q := by ring
        have hrew_sum :
            (∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              ((if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) *
                    ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                      (smoothFreqCut J_H h : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0) -
               (if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) *
                    ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                      (smoothFreqCut J_H h : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
                else 0))) =
            ∑ k₂ ∈ S₂, (α k₁ : ℂ) * (α k₂ : ℂ) *
              ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).filter (fun h => h ≠ 0),
                (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
                  (invPhase q k₁ (a * h) - invPhase k₁ q (-a * h)) := by
          conv_rhs => dsimp only [S₂]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          split_ifs
          · rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; unfold H₁; push_cast
            refine Finset.sum_congr rfl fun h _ => by ring
          · simp
        rw [hrew_sum]
        refine (norm_sum_le _ _).trans ?_
        have hk2_each : ∀ k₂ ∈ S₂,
            ‖(α k₁ : ℂ) * (α k₂ : ℂ) *
              ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).filter (fun h => h ≠ 0),
                (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
                  (invPhase q k₁ (a * h) - invPhase k₁ q (-a * h))‖ ≤
              (2 * (H₁ : ℝ)) * Cf * (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K)) := by
          intro k₂ hk₂
          have hk₂_in := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1
          have hcop := (Finset.mem_filter.mp hk₂).2.1
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hα12 : |α k₁| * |α k₂| ≤ 1 :=
            (mul_le_mul hk1_p.2.2 (hKset k₂ hk₂_in).2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          refine (mul_le_mul_of_nonneg_right hα12 (norm_nonneg _)).trans ?_
          rw [one_mul]
          refine (norm_sum_le _ _).trans ?_
          have hh_card : (((Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).filter (fun h => h ≠ 0)).card : ℝ) ≤ 2 * (H₁ : ℝ) := by
            have h0 : (0 : ℤ) ∈ Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have her : (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).filter (fun h => h ≠ 0) =
                (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0 := by ext h; simp [and_comm]
            rw [her, Finset.card_erase_of_mem h0, Int.card_Icc]
            have h2 : ((H₁ : ℤ) + 1 - -(H₁ : ℤ)).toNat - 1 = 2 * H₁ := by omega
            rw [h2]; push_cast; exact le_rfl
          have hh_each : ∀ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).filter (fun h => h ≠ 0),
              ‖(smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
                (invPhase q k₁ (a * h) - invPhase k₁ q (-a * h))‖ ≤
              Cf * (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K)) := by
            intro h hh
            have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
            have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
            have habs_h : |(h : ℝ)| ≤ (H₁ : ℝ) := abs_le.mpr ⟨by exact_mod_cast hhI.1, by exact_mod_cast hhI.2⟩
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcut_bd h hh0) (norm_nonneg _)) (norm_nonneg _)).trans ?_
            rw [one_mul, invPhase_recip hk1_ge1 hq1 hcop (a * h), show (-(a * h) : ℤ) = -a * h by ring]
            have hfac : crossCuspExp (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * (q : ℝ))) * invPhase k₁ q (-a * h) -
                invPhase k₁ q (-a * h) =
                (crossCuspExp (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * (q : ℝ))) - 1) * invPhase k₁ q (-a * h) := by ring
            rw [hfac, norm_mul]
            have hph : ‖crossCuspExp (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * (q : ℝ))) - 1‖ ≤
                4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K) := by
              refine (norm_crossCuspExp_sub_one_le _).trans ?_
              rw [abs_div, abs_of_pos (mul_pos (by linarith [hk1_p.1]) hqpos), Int.cast_mul, abs_mul,
                show |(a : ℝ)| = (a.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
              have hnum : (a.natAbs : ℝ) * |(h : ℝ)| ≤ (a.natAbs : ℝ) * (H₁ : ℝ) :=
                mul_le_mul_of_nonneg_left habs_h (Nat.cast_nonneg _)
              have hden : Q * K / 2 ≤ (k₁ : ℝ) * (q : ℝ) := by
                have : (Q / 2) * K ≤ (q : ℝ) * (k₁ : ℝ) := mul_le_mul hqI.1 hk1_p.1 hKpos.le hqpos.le
                linarith
              calc 2 * Real.pi * ((a.natAbs : ℝ) * |(h : ℝ)| / ((k₁ : ℝ) * (q : ℝ)))
                  ≤ 2 * Real.pi * ((a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K / 2)) :=
                    mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden) (by positivity)
                _ = 4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K) := by field_simp [hQpos.ne', hKpos.ne']; ring
            calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ))‖ *
                  (‖crossCuspExp (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * (q : ℝ))) - 1‖ * ‖invPhase k₁ q (-a * h)‖)
                ≤ Cf * ((4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K)) * 1) :=
                  mul_le_mul (hFbd _) (mul_le_mul hph (invPhase_norm_le_one _ _ _) (norm_nonneg _) (by positivity))
                    (by positivity) hCf.le
              _ = Cf * (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K)) := by rw [mul_one]
          refine (Finset.sum_le_sum hh_each).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hh_card (by positivity)).trans_eq (by ring)
        refine (Finset.sum_le_sum hk2_each).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hS2_card (by positivity)).trans_eq (by ring)
      have hsum_k1 : ‖∑ k₁ ∈ Kset, ((∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
              else 0) -
            (∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
              else 0))‖ ≤
          (4 * K) * (12 * K / Q) * (2 * (H₁ : ℝ)) * Cf * (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk1_bd).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hKcard (by positivity)).trans_eq (by ring)
      calc (dispPhi ((q : ℝ) / Q) / (q : ℝ)) * _
          ≤ (2 / Q) * ((4 * K) * (12 * K / Q) * (2 * (H₁ : ℝ)) * Cf *
              (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K))) :=
            mul_le_mul hphi_q hsum_k1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hqI]
      have hnot : (q : ℝ) / Q ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) := fun hm => hqI
        ⟨by have := (le_div_iff₀ hQpos).mp hm.1; linarith,
         by have := (div_le_iff₀ hQpos).mp hm.2; linarith⟩
      rw [dispPhi_eq_zero_of_not_mem hnot, zero_div, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, norm_zero]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq_term) hMpos.le).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hQcard : ((((Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs)).filter
      (fun q : ℕ => (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2))).card : ℝ) ≤ 3 * Q := by
    have hsub : ((Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs)).filter
        (fun q : ℕ => (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2)) ⊆ Finset.Icc 1 ⌊5 * Q / 2⌋₊ := fun q hq =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1,
        Nat.le_floor (Finset.mem_filter.mp hq).2.2⟩
    calc _ ≤ ((Finset.Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊5 * Q / 2⌋₊ : ℝ) := by simp
      _ ≤ 5 * Q / 2 := Nat.floor_le (by positivity)
      _ ≤ 3 * Q := by linarith
  calc M * (_ * _)
      ≤ M * ((3 * Q) * ((2 / Q) * (4 * K) * (12 * K / Q) * (2 * (H₁ : ℝ)) * Cf *
          (4 * Real.pi * (a.natAbs : ℝ) * (H₁ : ℝ) / (Q * K)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQcard (by positivity)) hMpos.le
    _ = (9216 * Real.pi * Cf) * (a.natAbs : ℝ) * M * K * ((2 : ℝ) ^ J_H) ^ 2 / Q ^ 2 := by
        rw [hH1R]; field_simp [hQpos.ne', hKpos.ne']; ring
    _ ≤ (10000 * Real.pi * Cf) * (a.natAbs : ℝ) * M * K * ((2 : ℝ) ^ J_H) ^ 2 / Q ^ 2 := by gcongr; norm_num

/-! ### 3. Stage-2 squared sum, `Diag₂` / `Off₂` split, and `Diag₂` bound -/

def stage2SquaredSum (s_r : ℤ) (r' g_k g_kv : ℕ) (a' s_h : ℤ)
    (B ξ U_eff K_j : ℝ) (V₁set : Finset ℕ) (c_V : ℕ → ℂ) : ℝ :=
  ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
    dispPhi ((u₁ : ℝ) / U_eff) *
    ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
      dispPhi ((k₂' : ℝ) / K_j) *
      ‖∑ v₁ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
          c_V v₁ * stage2WeightB B ξ (h₁ : ℝ) *
            invPhaseZ (g_k * u₁ * g_kv * v₁)
              (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
              (-s_h * a' * (h₁ : ℤ))
        else 0‖ ^ 2

def stage2Diag2 (s_r : ℤ) (r' g_k g_kv : ℕ) (a' s_h : ℤ)
    (B ξ U_eff K_j : ℝ) (V₁set : Finset ℕ) (c_V : ℕ → ℂ) : ℂ :=
  ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
    (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
    ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
      (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
      ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ = h₂ * v₁ ∧
              ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
              ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
            (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
              (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
              (invPhaseZ (g_k * u₁ * g_kv * v₁)
                  (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                  (-s_h * a' * (h₁ : ℤ)) *
                starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                  (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                  (-s_h * a' * (h₂ : ℤ))))
          else 0

def stage2Off2 (s_r : ℤ) (r' g_k g_kv : ℕ) (a' s_h : ℤ)
    (B ξ U_eff K_j : ℝ) (V₁set : Finset ℕ) (c_V : ℕ → ℂ) : ℂ :=
  ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
    (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
    ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
      (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
      ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ ≠ h₂ * v₁ ∧
              ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
              ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
            (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
              (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
              (invPhaseZ (g_k * u₁ * g_kv * v₁)
                  (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                  (-s_h * a' * (h₁ : ℤ)) *
                starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                  (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                  (-s_h * a' * (h₂ : ℤ))))
          else 0

theorem stage2SquaredSum_eq_diag_add_off (s_r : ℤ) (r' g_k g_kv : ℕ) (a' s_h : ℤ)
    (B ξ U_eff K_j : ℝ) (V₁set : Finset ℕ) (c_V : ℕ → ℂ) :
    (stage2SquaredSum s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V : ℂ) =
      stage2Diag2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V +
      stage2Off2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V := by
  unfold stage2SquaredSum stage2Diag2 stage2Off2
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k₂' _ => ?_
  rw [← mul_add]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 ⌊2 * B⌋₊) (t := V₁set)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  by_cases h1 : (r' : ℤ) ∣ (u₁ : ℤ) * (g_kv : ℤ) * (v₁ : ℤ) - (k₂' : ℤ) <;>
    by_cases h2 : (r' : ℤ) ∣ (u₁ : ℤ) * (g_kv : ℤ) * (v₂ : ℤ) - (k₂' : ℤ) <;>
    by_cases hd : h₁ * v₂ = h₂ * v₁ <;>
    simp [h1, h2, hd, RingHom.map_zero, map_mul] <;>
    ring

theorem stage2Diag2_bound {s_r : ℤ} {r' g_k g_kv : ℕ} {a' s_h : ℤ}
    {B ξ U_eff K_j V_eff : ℝ} {V₁set : Finset ℕ} {c_V : ℕ → ℂ}
    (hr' : 1 ≤ r') (hU : 0 < U_eff) (hK : 0 < K_j) (hV : 0 < V_eff) (hB : 1 ≤ B)
    (hV₁ : ∀ v ∈ V₁set, V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff)
    (hcV : ∀ v ∈ V₁set, ‖c_V v‖ ≤ 1) :
    ‖stage2Diag2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
      144 * (U_eff + 1) * (3 * K_j / (r' : ℝ) + 1) * (V_eff + 1) * B * (1 + Real.log (2 * B)) := by
  have hr'pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBpos : 0 < B := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hWbd : ∀ h : ℕ, ‖stage2WeightB B ξ (h : ℝ)‖ ≤ 1 := fun h => by
    unfold stage2WeightB stage2WeightUnit
    rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_dyadicBump_le_one _
  have hdiag_cnt :
      (∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ = h₂ * v₁ then (1 : ℝ) else 0) ≤
      16 * (V_eff + 1) * B * (1 + Real.log (2 * B)) := by
    have hinner : ∀ v₁ ∈ V₁set, ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        (∑ v₂ ∈ V₁set, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ = h₂ * v₁ then (1 : ℝ) else 0) ≤ 2 * ((v₁.gcd h₁ : ℕ) : ℝ) := by
      intro v₁ hv₁ h₁ hh₁
      have hv1_pos : 0 < v₁ := by exact_mod_cast (show (0 : ℝ) < (v₁ : ℝ) by linarith [(hV₁ v₁ hv₁).1])
      have hh1_pos : 0 < h₁ := (Finset.mem_Icc.mp hh₁).1
      set d := v₁.gcd h₁
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left h₁ hv1_pos
      have hv1_eq : d * (v₁ / d) = v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left v₁ h₁)
      have hh1_eq : d * (h₁ / d) = h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ h₁)
      have hcop : (v₁ / d).Coprime (h₁ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
      set P_sol := (V₁set ×ˢ Finset.Icc 1 ⌊2 * B⌋₊).filter (fun p => h₁ * p.1 = p.2 * v₁)
      have hsum_eq : (∑ v₂ ∈ V₁set, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ = h₂ * v₁ then (1 : ℝ) else 0) = (P_sol.card : ℝ) := by
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      let φ : ℕ × ℕ → ℕ := fun p => p.1 / (v₁ / d)
      have hv1d_pos : 0 < v₁ / d := Nat.div_pos (Nat.le_of_dvd hv1_pos (Nat.gcd_dvd_left _ _)) hd_pos
      have hdvd_p : ∀ p ∈ P_sol, (v₁ / d) ∣ p.1 ∧ p.2 = (p.1 / (v₁ / d)) * (h₁ / d) := by
        intro p hp
        have hEq : h₁ * p.1 = p.2 * v₁ := (Finset.mem_filter.mp hp).2
        have hEq' : (h₁ / d) * p.1 = p.2 * (v₁ / d) := by
          apply Nat.eq_of_mul_eq_mul_left hd_pos
          calc d * ((h₁ / d) * p.1) = (d * (h₁ / d)) * p.1 := by ring
            _ = h₁ * p.1 := by rw [hh1_eq]
            _ = p.2 * v₁ := hEq
            _ = p.2 * (d * (v₁ / d)) := by rw [hv1_eq]
            _ = d * (p.2 * (v₁ / d)) := by ring
        have hdv : (v₁ / d) ∣ p.1 := hcop.dvd_of_dvd_mul_left ⟨p.2, by linarith⟩
        refine ⟨hdv, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right hv1d_pos
        calc p.2 * (v₁ / d) = (h₁ / d) * p.1 := hEq'.symm
          _ = (h₁ / d) * ((v₁ / d) * (p.1 / (v₁ / d))) := by rw [Nat.mul_div_cancel' hdv]
          _ = (p.1 / (v₁ / d)) * (h₁ / d) * (v₁ / d) := by ring
      have hinj : Set.InjOn φ (P_sol : Set (ℕ × ℕ)) := fun p hp q hq hfg => by
        have hp' := hdvd_p p hp; have hq' := hdvd_p q hq
        dsimp only [φ] at hfg
        exact Prod.ext (by rw [← Nat.mul_div_cancel' hp'.1, ← Nat.mul_div_cancel' hq'.1, hfg])
          (by rw [hp'.2, hq'.2, hfg])
      have hsub : P_sol.image φ ⊆ Finset.Icc 1 (2 * d) := by
        intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        have hp' := hdvd_p p hp
        have hp1_mem : p.1 ∈ V₁set := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp1_pos : 0 < p.1 := by exact_mod_cast (show (0 : ℝ) < (p.1 : ℝ) by linarith [(hV₁ p.1 hp1_mem).1])
        have ht_pos : 1 ≤ p.1 / (v₁ / d) := Nat.div_pos (Nat.le_of_dvd hp1_pos hp'.1) hv1d_pos
        have ht_le : p.1 / (v₁ / d) ≤ 2 * d := by
          have h1 : (p.1 / (v₁ / d)) * v₁ ≤ 2 * d * v₁ := by
            have hR : ((p.1 / (v₁ / d) : ℕ) : ℝ) * (v₁ : ℝ) ≤ (2 * d : ℝ) * (v₁ : ℝ) := by
              have hmul_eq : ((p.1 / (v₁ / d) : ℕ) : ℝ) * ((v₁ / d : ℕ) : ℝ) = (p.1 : ℝ) := by
                exact_mod_cast (mul_comm (v₁ / d) _ ▸ Nat.mul_div_cancel' hp'.1)
              have hv_eqR : (d : ℝ) * ((v₁ / d : ℕ) : ℝ) = (v₁ : ℝ) := by exact_mod_cast hv1_eq
              calc ((p.1 / (v₁ / d) : ℕ) : ℝ) * (v₁ : ℝ)
                  = (d : ℝ) * (((p.1 / (v₁ / d) : ℕ) : ℝ) * ((v₁ / d : ℕ) : ℝ)) := by rw [← hv_eqR]; ring
                _ = (d : ℝ) * (p.1 : ℝ) := by rw [hmul_eq]
                _ ≤ (d : ℝ) * (2 * V_eff) := mul_le_mul_of_nonneg_left (hV₁ p.1 hp1_mem).2 (Nat.cast_nonneg _)
                _ ≤ (d : ℝ) * (2 * (v₁ : ℝ)) := mul_le_mul_of_nonneg_left (by linarith [(hV₁ v₁ hv₁).1]) (Nat.cast_nonneg _)
                _ = (2 * d : ℝ) * (v₁ : ℝ) := by ring
            exact_mod_cast hR
          exact Nat.le_of_mul_le_mul_right h1 hv1_pos
        exact Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩
      have hcard_le : P_sol.card ≤ 2 * d := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast hcard_le
    have hswap :
        (∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂ = h₂ * v₁ then (1 : ℝ) else 0) =
        ∑ v₁ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ v₂ ∈ V₁set, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂ = h₂ * v₁ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
    rw [hswap]
    refine (Finset.sum_le_sum fun v₁ hv₁ => Finset.sum_le_sum fun h₁ hh₁ => hinner v₁ hv₁ h₁ hh₁).trans ?_
    have hVsub : V₁set ⊆ Finset.Icc 1 ⌊2 * V_eff⌋₊ := fun v hv => by
      have h := hV₁ v hv
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (v : ℝ) by linarith), Nat.le_floor h.2⟩
    have h1 : (∑ v₁ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, 2 * ((v₁.gcd h₁ : ℕ) : ℝ)) ≤
        2 * ∑ v₁ ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ((v₁.gcd h₁ : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hVsub (fun _ _ _ => by positivity)).trans_eq' ?_
      refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    refine h1.trans ?_
    have h2 : (∑ v₁ ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ((v₁.gcd h₁ : ℕ) : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, (d : ℝ) *
          (((Finset.Icc 1 ⌊2 * V_eff⌋₊).filter (fun v₁ => d ∣ v₁)).card : ℝ) *
          (((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h₁ => d ∣ h₁)).card : ℝ) := by
      have hpt : ∀ v₁ ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊, ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          ((v₁.gcd h₁ : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, if d ∣ v₁ ∧ d ∣ h₁ then (d : ℝ) else 0 := by
        intro v₁ _ h₁ hh₁
        have hh1_p := Finset.mem_Icc.mp hh₁
        have hg_mem : v₁.gcd h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊ :=
          Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right v₁ hh1_p.1,
            (Nat.le_of_dvd hh1_p.1 (Nat.gcd_dvd_right _ _)).trans hh1_p.2⟩
        refine le_trans ?_ (Finset.single_le_sum (fun d _ => by split_ifs <;> positivity) hg_mem)
        rw [ite_eq_left ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩]
      refine (Finset.sum_le_sum fun v₁ hv₁ => Finset.sum_le_sum fun h₁ hh₁ => hpt v₁ hv₁ h₁ hh₁).trans_eq ?_
      calc (∑ v₁ ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              ∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, if d ∣ v₁ ∧ d ∣ h₁ then (d : ℝ) else 0)
          = ∑ v₁ ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊, ∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, if d ∣ v₁ ∧ d ∣ h₁ then (d : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ v₁ ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊,
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, if d ∣ v₁ ∧ d ∣ h₁ then (d : ℝ) else 0 := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hfactor : ∀ v₁ h₁ : ℕ,
              (if d ∣ v₁ ∧ d ∣ h₁ then (d : ℝ) else 0) =
              (d : ℝ) * (if d ∣ v₁ then (1 : ℝ) else 0) * (if d ∣ h₁ then (1 : ℝ) else 0) := fun v₁ h₁ => by
            by_cases h1 : d ∣ v₁ <;> by_cases h2 : d ∣ h₁ <;> simp [h1, h2]
          simp_rw [hfactor, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
    have hmul_card : ∀ (N d : ℕ), 1 ≤ d → (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      intro N d hd
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      let φ : ℕ → ℕ := fun n => n / d
      have hinj : Set.InjOn φ (((Finset.Icc 1 N).filter (fun n => d ∣ n)) : Set ℕ) := fun x hx y hy hxy => by
        dsimp only [φ] at hxy
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy]
      have hsub : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).image φ ⊆ Finset.Icc 1 (N / d) := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have hnp := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnp.1 (Finset.mem_filter.mp hn).2) hd,
          Nat.div_le_div_right hnp.2⟩
      have hcle : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (by simp)
      calc (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hcle
        _ ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ hdpos).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
    have h3 : (∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, (d : ℝ) *
          (((Finset.Icc 1 ⌊2 * V_eff⌋₊).filter (fun v₁ => d ∣ v₁)).card : ℝ) *
          (((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h₁ => d ∣ h₁)).card : ℝ)) ≤
        (4 * V_eff * B) * ∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hc1 : (((Finset.Icc 1 ⌊2 * V_eff⌋₊).filter (fun v₁ => d ∣ v₁)).card : ℝ) ≤ 2 * V_eff / (d : ℝ) :=
        (hmul_card _ d hd1).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hdpos.le)
      have hc2 : (((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h₁ => d ∣ h₁)).card : ℝ) ≤ 2 * B / (d : ℝ) :=
        (hmul_card _ d hd1).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hdpos.le)
      calc (d : ℝ) * _ * _ ≤ (d : ℝ) * (2 * V_eff / (d : ℝ)) * (2 * B / (d : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc1 hdpos.le) hc2 (Nat.cast_nonneg _) (by positivity)
        _ = 4 * V_eff * B * (d : ℝ)⁻¹ := by field_simp [hdpos.ne']; ring
    have hharm : (∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, (d : ℝ)⁻¹) ≤ 1 + Real.log (2 * B) := by
      have hfl1 : 1 ≤ ⌊2 * B⌋₊ := Nat.le_floor (by push_cast; linarith)
      have hrew : (∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, (d : ℝ)⁻¹) = ∑ d ∈ Finset.Icc 1 ⌊2 * B⌋₊, 1 / (d : ℝ) :=
        Finset.sum_congr rfl fun _ _ => (one_div _).symm
      rw [hrew]
      refine (harmonic_sum_le_one_add_log hfl1).trans ?_
      exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hfl1) (Nat.floor_le (by positivity)))
    calc 2 * _ ≤ 2 * ((4 * V_eff * B) * (1 + Real.log (2 * B))) :=
          mul_le_mul_of_nonneg_left (h2.trans (h3.trans (mul_le_mul_of_nonneg_left hharm (by positivity)))) (by norm_num)
      _ = 8 * V_eff * B * (1 + Real.log (2 * B)) := by ring
      _ ≤ 16 * (V_eff + 1) * B * (1 + Real.log (2 * B)) := by
          have : 0 ≤ B * (1 + Real.log (2 * B)) := by positivity
          nlinarith
  unfold stage2Diag2
  refine (norm_sum_le _ _).trans ?_
  have hu_each : ∀ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
      ‖(dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
        ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
          (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
          ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if h₁ * v₂ = h₂ * v₁ ∧
                  ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
                  ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
                (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
                  (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                  (invPhaseZ (g_k * u₁ * g_kv * v₁)
                      (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                      (-s_h * a' * (h₁ : ℤ)) *
                    starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                      (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                      (-s_h * a' * (h₂ : ℤ))))
              else 0‖ ≤
      (3 * K_j / (r' : ℝ) + 1) * (16 * (V_eff + 1) * B * (1 + Real.log (2 * B))) := by
    intro u₁ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (dispPhi_le_one _) (norm_nonneg _)).trans ?_
    rw [one_mul]
    refine (norm_sum_le _ _).trans ?_
    have hk_bound : ∀ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
        ‖(dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
          ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if h₁ * v₂ = h₂ * v₁ ∧
                  ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
                  ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
                (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
                  (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                  (invPhaseZ (g_k * u₁ * g_kv * v₁)
                      (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                      (-s_h * a' * (h₁ : ℤ)) *
                    starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                      (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                      (-s_h * a' * (h₂ : ℤ))))
              else 0‖ ≤
        ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ = h₂ * v₁ ∧ ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then (1 : ℝ) else 0 := by
      intro k₂' _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
      refine (mul_le_mul_of_nonneg_right (dispPhi_le_one _) (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₁ hv₁ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₂ hv₂ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_))))
      split_ifs with hcond hcond2
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          RCLike.norm_conj, RCLike.norm_conj, RCLike.norm_conj]
        have h1 : ‖c_V v₁‖ * ‖c_V v₂‖ ≤ 1 :=
          (mul_le_mul (hcV v₁ hv₁) (hcV v₂ hv₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have h2 : ‖stage2WeightB B ξ (h₁ : ℝ)‖ * ‖stage2WeightB B ξ (h₂ : ℝ)‖ ≤ 1 :=
          (mul_le_mul (hWbd h₁) (hWbd h₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        refine (mul_le_mul (mul_le_mul h1 h2 (by positivity) zero_le_one)
          ((mul_le_mul (invPhaseZ_norm_le_one _ _ _) (invPhaseZ_norm_le_one _ _ _)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (by positivity) (by norm_num)).trans_eq (by norm_num)
      · exact False.elim (hcond2 ⟨hcond.1, hcond.2.1⟩)
      · rw [norm_zero]; norm_num
      · rw [norm_zero]
    refine (Finset.sum_le_sum hk_bound).trans ?_
    have hswap_k :
        (∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊, ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂ = h₂ * v₁ ∧ ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then (1 : ℝ) else 0) =
        ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          (if h₁ * v₂ = h₂ * v₁ then
            ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
              if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then (1 : ℝ) else 0
           else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases hd : h₁ * v₂ = h₂ * v₁ <;> simp [hd]
    rw [hswap_k]
    have hres_card : ∀ (A : ℕ),
        (∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
          if ((r' : ℤ) ∣ (A : ℤ) - (k₂' : ℤ)) then (1 : ℝ) else 0) ≤ 3 * K_j / (r' : ℝ) + 1 := by
      intro A
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      set S_k : Finset ℕ := (Finset.Icc 1 ⌊3 * K_j⌋₊).filter (fun k₂' : ℕ => ((r' : ℤ) ∣ (A : ℤ) - (k₂' : ℤ)))
      let φ : ℕ → ℕ := fun k₂' => k₂' / r'
      have hinj : Set.InjOn φ (S_k : Set ℕ) := fun x hx y hy hxy => by
        have hxd := (Finset.mem_filter.mp hx).2
        have hyd := (Finset.mem_filter.mp hy).2
        have hdiff : (r' : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
          have := dvd_sub hyd hxd
          rwa [show ((A : ℤ) - (y : ℤ)) - ((A : ℤ) - (x : ℤ)) = (x : ℤ) - (y : ℤ) by ring] at this
        have hmod : x % r' = y % r' := by
          have : (x : ZMod r') = (y : ZMod r') := by
            rw [← sub_eq_zero, ← Int.cast_natCast x, ← Int.cast_natCast y, ← Int.cast_sub,
              ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact hdiff
          exact (ZMod.natCast_eq_natCast_iff' x y r').mp this
        have h1 := Nat.div_add_mod x r'; have h2 := Nat.div_add_mod y r'
        dsimp only [φ] at hxy; rw [hxy, hmod] at h1; linarith
      have hsub : S_k.image φ ⊆ Finset.range (⌊3 * K_j⌋₊ / r' + 1) := by
        intro m hm
        obtain ⟨k₂', hk₂', rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂').1).2))
      have hcle : S_k.card ≤ ⌊3 * K_j⌋₊ / r' + 1 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hdiv_le : ((⌊3 * K_j⌋₊ / r' : ℕ) : ℝ) ≤ 3 * K_j / (r' : ℝ) := by
        rw [le_div_iff₀ hr'pos]
        exact (show ((⌊3 * K_j⌋₊ / r' : ℕ) : ℝ) * (r' : ℝ) ≤ (⌊3 * K_j⌋₊ : ℝ) by
          exact_mod_cast Nat.div_mul_le_self _ _).trans (Nat.floor_le (by positivity))
      have hcast : (S_k.card : ℝ) ≤ ((⌊3 * K_j⌋₊ / r' : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
      linarith
    have hle_diag :
        (∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ = h₂ * v₁ then
            ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
              if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then (1 : ℝ) else 0
          else 0) ≤
        (3 * K_j / (r' : ℝ) + 1) *
          ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂ = h₂ * v₁ then (1 : ℝ) else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ =>
        Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => ?_
      split_ifs
      · rw [mul_one]; exact hres_card _
      · rw [mul_zero]
    exact hle_diag.trans (mul_le_mul_of_nonneg_left hdiag_cnt (by positivity))
  refine (Finset.sum_le_sum hu_each).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hUcard : ((Finset.Icc 1 ⌊3 * U_eff⌋₊).card : ℝ) ≤ 3 * (U_eff + 1) := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    linarith [Nat.floor_le (show 0 ≤ 3 * U_eff by positivity)]
  calc ((Finset.Icc 1 ⌊3 * U_eff⌋₊).card : ℝ) * ((3 * K_j / (r' : ℝ) + 1) * (16 * (V_eff + 1) * B * (1 + Real.log (2 * B))))
      ≤ (3 * (U_eff + 1)) * ((3 * K_j / (r' : ℝ) + 1) * (16 * (V_eff + 1) * B * (1 + Real.log (2 * B)))) :=
        mul_le_mul_of_nonneg_right hUcard (by positivity)
    _ = 48 * (U_eff + 1) * (3 * K_j / (r' : ℝ) + 1) * (V_eff + 1) * B * (1 + Real.log (2 * B)) := by ring
    _ ≤ 144 * (U_eff + 1) * (3 * K_j / (r' : ℝ) + 1) * (V_eff + 1) * B * (1 + Real.log (2 * B)) := by
        have : 0 ≤ (U_eff + 1) * (3 * K_j / (r' : ℝ) + 1) * (V_eff + 1) * B * (1 + Real.log (2 * B)) := by positivity
        linarith

/-! ### 4. Stage-2A Master Reduction: `stage1S1OffSmoothRecip` → `stage2SquaredSum` -/

def stage2V1Set (Vbox : Finset ℕ) (r_eff g_v g_kv v_0 : ℕ) : Finset ℕ :=
  (Vbox.image (fun v => v / (g_v * g_kv))).filter fun v₁ =>
    g_v * g_kv * v₁ ∈ Vbox ∧
    rSmoothPart r_eff (g_kv * v₁) = g_kv ∧
    v₁.Coprime r_eff ∧
    v₁ % r_eff = v_0

theorem stage2V1Set_props {Vbox : Finset ℕ} {V : ℝ} {r_eff g_v g_kv v_0 : ℕ}
    (hgv : 1 ≤ g_v) (hgkv : 1 ≤ g_kv) (_hV : 0 < V)
    (hVbox : ∀ v ∈ Vbox, Odd v ∧ V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V) :
    ∀ v₁ ∈ stage2V1Set Vbox r_eff g_v g_kv v_0,
      Odd v₁ ∧ v₁.Coprime r_eff ∧ v₁ % r_eff = v_0 ∧
      V / ((g_v * g_kv : ℕ) : ℝ) ≤ (v₁ : ℝ) ∧ (v₁ : ℝ) ≤ 2 * (V / ((g_v * g_kv : ℕ) : ℝ)) := by
  intro v₁ hv₁
  have hf := (Finset.mem_filter.mp hv₁).2
  have hv_mem := hVbox _ hf.1
  have hodd : Odd v₁ := (Nat.odd_mul.mp hv_mem.1).2
  have hden : (0 : ℝ) < ((g_v * g_kv : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hgv hgkv)
  have h1 : V / ((g_v * g_kv : ℕ) : ℝ) ≤ (v₁ : ℝ) := by
    rw [div_le_iff₀ hden]; have := hv_mem.2.1; push_cast at this ⊢; linarith
  have h2 : (v₁ : ℝ) ≤ 2 * (V / ((g_v * g_kv : ℕ) : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hden]; have := hv_mem.2.2; push_cast at this ⊢; linarith
  exact ⟨hodd, hf.2.2.1, hf.2.2.2, h1, h2⟩


end MaynardPascadi.Part2DispStage2A
end
