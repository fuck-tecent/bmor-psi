import Mathlib
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetMinor
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetComparison
import Conjectures.Goldbach.KcTargetCor19OneMultiplier.GeneralMoment

namespace GoldbachCor19

open Classical Finset Filter Complex ArithmeticFunction KcThm26
open GoldbachPowers113 GoldbachPowers113.PerronBoundary GoldbachPowers113.Twist
open GoldbachPreparation GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.TypeIBrun GoldbachPreparation.VaughanClosure
open GoldbachPreparation.TypeIIBoxes GoldbachFewMultiples GoldbachCor110
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalMuPhiRough

noncomputable section

def epsOf (k : ℕ) (γ : ℝ) : ℝ :=
  min (1 / 100) (((k : ℝ) - (6 + 4 * γ)) / (20 * (k : ℝ)))

def markLamK (B0 : ℝ) (N i : ℕ) : ℝ :=
  (7 : ℝ) ^ (i - 1) * B0 * Real.log (Real.log (N : ℝ))

def dCapK (k : ℕ) (B0 : ℝ) : ℝ :=
  2 * B0 * ((7 : ℝ) ^ k - 1) / 6

def markScalesK (Dcap : ℝ) (N : ℕ) : ℕ :=
  ⌈Dcap * Real.log (Real.log (N : ℝ)) / Real.log 2⌉₊

def familyK (k : ℕ) (B0 : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a => InA N k (markLamK B0 N) a)

def badSetK (k : ℕ) (B0 : ℝ) (N : ℕ) : Finset ℕ :=
  (familyK k B0 N).filter (fun a => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + a * q)

lemma sum_geom_seven (k : ℕ) (B0 : ℝ) :
    (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B0) = dCapK k B0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B0)]
  unfold dCapK
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private def cutZ (N : ℕ) (ζ : ℝ) : ℝ := Real.exp ((Real.log (N : ℝ)) ^ ζ)

private def supportedZ (N : ℕ) (ζ : ℝ) (a b n : ℕ) : Prop :=
  a < n ∧ n ≤ b ∧ n.Coprime N ∧ ∀ p ∈ n.primeFactors, cutZ N ζ < p

private def clippedZ (N : ℕ) (ζ : ℝ) (a b : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if supportedZ N ζ a b n then g n else 0

private def normalizedBetaZ (N : ℕ) (ζ C : ℝ) (u v : ℕ) (t : ℝ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((Real.log (N : ℝ)) ^ (-(1 - C)) : ℝ) : ℂ) * clippedZ N ζ u v g n * phase t n

private def boxTermZ (N : ℕ) (ζ : ℝ) (E : Finset ℕ) (a b u v : ℕ) (g c : ℕ → ℂ) (m n : ℕ) : ℂ :=
  clippedZ N ζ a b muC m * clippedZ N ζ u v g n * ∑ A ∈ divisorMarksE E (N - m * n), c ((N - m * n) / A)

private def centerBoxTermZ (N : ℕ) (ζ : ℝ) (E : Finset ℕ) (a b u v : ℕ) (g c : ℕ → ℂ) (d r : ℕ) : ℂ :=
  if N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N then boxTermZ N ζ E a b u v g c d r else 0

private lemma roughZ_iff {N n : ℕ} {ζ : ℝ} (hn : 0 < n) :
    Rough ⌊cutZ N ζ⌋₊ n ↔ ∀ p ∈ n.primeFactors, cutZ N ζ < p := by
  constructor
  · intro hr p hp
    have hmem := Nat.mem_primeFactors.mp hp
    by_contra! hle
    exact hr p hmem.1 ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hle) hmem.2.1
  · intro h p hp hle hdvd
    exact (h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn.ne'⟩)).not_ge
      ((Nat.le_floor_iff (Real.exp_pos _).le).mp hle)

private lemma rough_alpha_z (N : ℕ) (ζ : ℝ) (M a b : ℕ) (t : ℝ) (m : ℕ) :
    roughMobiusCoeff N M a b (cutZ N ζ) 0 t m = clippedZ N ζ a b muC m * phase t m := by
  by_cases hh : supportedZ N ζ a b m
  · rw [clippedZ, ite_eq_left hh, roughMobiusCoeff]
    change a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, cutZ N ζ < p at hh
    rw [ite_eq_left hh]; simp [muC, GoldbachCor110.phase, mul_comm I]
  · rw [clippedZ, ite_eq_right hh, roughMobiusCoeff]
    change ¬ (a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, cutZ N ζ < p) at hh
    rw [ite_eq_right hh, zero_mul]

private lemma mode_coeffs_z {N : ℕ} {ζ C : ℝ} {M a b u v : ℕ}
    (hL : 1 ≤ Real.log (N : ℝ)) (hC : 0 < C)
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log (N : ℝ)) (t : ℝ) :
    let α := roughMobiusCoeff N M a b (cutZ N ζ) 0 t
    let β := normalizedBetaZ N ζ C u v t g
    Coeffs N C ζ a b u v α β ∧
    (∀ n ∈ Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → cutZ N ζ < p) := by
  let L := Real.log (N : ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  have hlc : 1 ≤ L ^ C := Real.one_le_rpow hL hC.le
  have zeroA (m : ℕ) (hm : ¬ supportedZ N ζ a b m) :
      roughMobiusCoeff N M a b (cutZ N ζ) 0 t m = 0 := by simp [rough_alpha_z, clippedZ, hm]
  have zeroB (n : ℕ) (hn : ¬ supportedZ N ζ u v n) : normalizedBetaZ N ζ C u v t g n = 0 := by
    simp [normalizedBetaZ, clippedZ, hn]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    by_cases hm : supportedZ N ζ a b m
    · rw [rough_alpha_z, clippedZ, ite_eq_left hm, norm_mul, GoldbachCor110.phase_norm (by have := hm.1; omega), mul_one]
      exact (muC_norm m).trans hlc
    · rw [zeroA _ hm, norm_zero]; exact zero_le_one.trans hlc
  · intro n
    by_cases hn : supportedZ N ζ u v n
    · rw [normalizedBetaZ, clippedZ, ite_eq_left hn, norm_mul, norm_mul,
        GoldbachCor110.phase_norm (by have := hn.1; omega), mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      change L ^ (-(1 - C)) * ‖g n‖ ≤ L ^ C
      apply (mul_le_mul_of_nonneg_left (hg n (mem_Ioc.mpr ⟨hn.1, hn.2.1⟩)) (Real.rpow_nonneg hp.le _)).trans
      change L ^ (-(1 - C)) * L ≤ L ^ C
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hp]
      exact le_of_eq (congrArg (fun r => L ^ r) (by ring))
    · rw [zeroB _ hn, norm_zero]; exact zero_le_one.trans hlc
  · intro m hm
    apply zeroA; intro hs; apply hm
    refine ⟨hs.1, hs.2.1, ?_, hs.2.2.1⟩
    by_cases he : m = 1
    · exact Or.inl he
    · exact Or.inr (hs.2.2.2 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he, Nat.minFac_dvd _, by have := hs.1; omega⟩))
  · intro n hn; exact zeroB n (fun h => hn ⟨h.1, h.2.1, h.2.2.1⟩)
  · intro n hn hb p hpp hd
    by_contra! hc
    exact hb (zeroB _ (fun h => hc.not_gt (h.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpp, hd, by have := (mem_Ioc.mp hn).1; omega⟩))))

private theorem eventually_rough_cutoff_k {ζ δ : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.exp ((Real.log (N : ℝ)) ^ ζ) ≤ (N : ℝ) ^ δ := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hζ)).comp hl
  filter_upwards [hp.eventually_ge_atTop δ⁻¹, hl.eventually_gt_atTop 0, eventually_ge_atTop 2] with N h hx _hN
  let L := Real.log (N : ℝ)
  change 0 < L at hx
  change δ⁻¹ ≤ L ^ (1 - ζ) at h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : L ^ (1 - ζ) * L ^ ζ = L := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hc := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le ζ)
  rw [he, ← div_eq_inv_mul] at hc
  rw [Real.rpow_def_of_pos hNpos]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ hδ).mp hc)

private theorem family_k {k : ℕ} (hk : 1 ≤ k) {B0 θ₂ : ℝ} (hθ : 0 < θ₂) :
    ∀ᶠ N : ℕ in atTop, Family N k (markLamK B0 N) B0 θ₂ := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (log_subpower hθ (|(7 : ℝ) ^ (k - 1) * B0| + 1)),
    hl.eventually_ge_atTop 1] with N h hL
  have hlog := Real.log_nonneg hL
  refine ⟨by norm_num [markLamK], ?_, ?_⟩
  · change (7 : ℝ) ^ (k - 1) * B0 * Real.log (Real.log (N : ℝ)) ≤ _
    have hc : (7 : ℝ) ^ (k - 1) * B0 ≤ |(7 : ℝ) ^ (k - 1) * B0| + 1 := by linarith [le_abs_self ((7 : ℝ) ^ (k - 1) * B0)]
    have hnn : 0 ≤ |(7 : ℝ) ^ (k - 1) * B0| + 1 := by positivity
    have hlog0 : 0 ≤ Real.log (Real.log (N : ℝ)) := hlog
    have hstep : (|(7 : ℝ) ^ (k - 1) * B0| + 1) * Real.log (Real.log (N : ℝ)) ≤
        (|(7 : ℝ) ^ (k - 1) * B0| + 1) * (1 + Real.log (Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn
    exact (mul_le_mul_of_nonneg_right hc hlog0).trans (hstep.trans h)
  · intro i hi _
    have he : i = i - 1 + 1 := by omega
    simp only [markLamK, Nat.add_sub_cancel]
    conv_rhs => rw [he, pow_succ]
    ring_nf
    exact le_rfl

private theorem mark_scales_upper_k {Dcap b : ℝ} (hD : 0 ≤ Dcap) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, (markScalesK Dcap N : ℝ) ≤ (Real.log (N : ℝ)) ^ b := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let K := Dcap / Real.log 2
  have hk : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [hl.eventually (log_subpower hb (K + 1)), hl.eventually_ge_atTop 1] with N h hL
  have hx := Real.log_nonneg hL
  have he : Dcap * Real.log (Real.log (N : ℝ)) / Real.log 2 = K * Real.log (Real.log (N : ℝ)) := by dsimp [K]; ring
  change (⌈_⌉₊ : ℝ) ≤ _
  rw [he]
  have hx0 : 0 ≤ Real.log (Real.log (N : ℝ)) := hx
  have hstep : K * Real.log (Real.log (N : ℝ)) + 1 ≤ (K + 1) * (1 + Real.log (Real.log (N : ℝ))) := by
    nlinarith only [hk, hx0]
  exact (Nat.ceil_lt_add_one (mul_nonneg hk hx0)).le.trans (hstep.trans h)

private theorem mark_scales_cover_k {Dcap : ℝ} (N : ℕ) (hL : 0 < Real.log (N : ℝ)) {a : ℕ}
    (ha : (a : ℝ) ≤ (Real.log (N : ℝ)) ^ Dcap) : a ≤ 2 ^ markScalesK Dcap N := by
  have h2 : 0 < Real.log 2 := by positivity
  have he := (div_le_iff₀ h2).mp (Nat.le_ceil (Dcap * Real.log (Real.log (N : ℝ)) / Real.log 2))
  exact_mod_cast ha.trans (show (Real.log (N : ℝ)) ^ Dcap ≤ (2 : ℝ) ^ markScalesK Dcap N by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by change _ ≤ (markScalesK Dcap N : ℝ) * Real.log 2 at he; linarith))

private theorem marked_prime_twists_k {A0 A1 B0 : ℝ} (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hB0 : 4 * A1 + 8 ≤ B0) :
    ∀ᶠ N : ℕ in atTop, HypP N A0 A1 (B0 * Real.log (Real.log (N : ℝ))) := by
  obtain ⟨C, hC, h⟩ := prime_twist_interval
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow (r : ℝ) : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ r ≤ n := by
    have hf := (isLittleO_log_rpow_rpow_atTop r (show (0 : ℝ) < 1 by norm_num)).bound zero_lt_one
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hf, eventually_ge_atTop 2] with n hn _h2
    change ‖(Real.log (n : ℝ)) ^ r‖ ≤ 1 * ‖(n : ℝ) ^ (1 : ℝ)‖ at hn
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  filter_upwards [hl.eventually_ge_atTop (max 100 (1024 * C)), hpow (2 * B0),
    hpow A0, eventually_ge_atTop 4] with N hL hp hqN hN
  let L := Real.log (N : ℝ)
  have hL100 : 100 ≤ L := (le_max_left ..).trans hL
  have hLC : 1024 * C ≤ L := (le_max_right ..).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hAl : 1 ≤ L ^ A1 := Real.one_le_rpow hL1 hA1.le
  have hBexp (s : ℝ) : Real.exp (s * Real.log L) = L ^ s := by rw [Real.rpow_def_of_pos hLp, mul_comm]
  intro κ _hk hkL _ χ hχ t ht P hlo hhi a b ha hb
  rw [hBexp] at hlo
  rw [← mul_assoc, hBexp] at hhi
  have hx : P ≤ (N : ℝ) := hhi.trans hp
  have hlower : 100 ≤ L ^ B0 :=
    hL100.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (1 : ℝ) ≤ B0))
  have hp0 : 0 < P := by linarith
  by_cases hab : a ≤ b
  swap
  · rw [Icc_eq_empty hab]; simpa using mul_nonneg hp0.le (Real.rpow_nonneg (Real.log_natCast_nonneg N) (-A1))
  have ha3 : 3 ≤ a := by exact_mod_cast (by linarith : (3 : ℝ) ≤ a)
  have hla : 1 ≤ Real.log (a : ℝ) := by
    have h10 : Real.exp 1 ≤ a := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h10
  have hlg : Real.log (b : ℝ) - Real.log a ≤ 1 := by
    have hr : (b : ℝ) ≤ 2 * a := by linarith
    have ha0 : (0 : ℝ) < a := by positivity
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hh := Real.log_le_log hb0 hr
    rw [Real.log_mul (by norm_num) ha0.ne'] at hh
    linarith only [hh, Real.log_two_lt_d9]
  have hbound := h χ t a b hχ ha3 hab hla
  have hfactor : 2 + (|t| + 1) * (Real.log b - Real.log a) ≤ 4 * L ^ A1 := by
    linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ |t| + 1) hlg, ht, hAl]
  have hqn : (κ : ℝ) ≤ N := hkL.trans hqN
  have hlog : Real.log (2 * ((N * κ : ℕ) : ℝ) * b) ≤ 4 * L := by
    have harg : 2 * ((N * κ : ℕ) : ℝ) * b ≤ (N : ℝ) ^ 4 := by
      push_cast
      calc 2 * (N * κ : ℝ) * b ≤ 2 * ((N : ℝ) * N) * (2 * N) := by
             apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqn hNpos.le) (by norm_num))
               (by linarith) (by positivity) (by positivity)
           _ ≤ (N : ℝ) ^ 4 := by
             have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
             nlinarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg hNpos.le 3)]
    have hbpos' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hNkpos' : (0 : ℝ) < ((N * κ : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (N * κ)
    calc Real.log (2 * ((N * κ : ℕ) : ℝ) * b) ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by positivity) harg
         _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hlog0 : 0 ≤ Real.log (2 * ((N * κ : ℕ) : ℝ) * b) := Real.log_nonneg (by
    have hk1 : (1 : ℝ) ≤ N * κ := by exact_mod_cast (by have := NeZero.pos (N * κ); omega : 1 ≤ N * κ)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    push_cast; nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hb1])
  have hsqrt : Real.sqrt b ≤ 2 * Real.sqrt P := by
    have hbnn := Real.sqrt_nonneg (b : ℝ); have hpnn := Real.sqrt_nonneg P
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg b : 0 ≤ (b : ℝ)), Real.sq_sqrt hp0.le, hb, hp0, hbnn, hpnn]
  have hbpow : L ^ (2 * A1 + 3) ≤ Real.sqrt P := by
    apply (Real.le_sqrt (Real.rpow_nonneg hLp.le _) hp0.le).mpr
    have hbig : 2 * L ^ (2 * (2 * A1 + 3)) ≤ L ^ B0 := by
      calc 2 * L ^ (2 * (2 * A1 + 3)) ≤ L ^ (1 : ℕ) * L ^ (2 * (2 * A1 + 3)) := by rw [pow_one]; gcongr; linarith
        _ = L ^ (1 + 2 * (2 * A1 + 3)) := by rw [Real.rpow_add hLp, Real.rpow_one, pow_one]
        _ ≤ L ^ B0 := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; push_cast
    rw [mul_comm (2 * A1 + 3)]; linarith only [hbig, hlo]
  have hsave : (128 * C) * L ^ (2 * A1 + 2) ≤ Real.sqrt P := by
    calc (128 * C) * L ^ (2 * A1 + 2) ≤ L * L ^ (2 * A1 + 2) := by gcongr; linarith
      _ = L ^ (2 * A1 + 3) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLp]; congr 1; ring
      _ ≤ Real.sqrt P := hbpow
  apply hbound.trans
  calc _ ≤ (4 * L ^ A1) * (C * (2 * Real.sqrt P) * (4 * L) ^ 2) :=
         mul_le_mul hfactor (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
           (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = Real.sqrt P * ((128 * C) * L ^ (2 * A1 + 2)) * L ^ (-A1) := by
         rw [Real.rpow_add hLp, show 2 * A1 = A1 + A1 by ring, Real.rpow_add hLp,
           show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_neg hLp.le]
         field_simp; ring
    _ ≤ Real.sqrt P * Real.sqrt P * L ^ (-A1) := by gcongr
    _ = P * L ^ (-A1) := by rw [Real.mul_self_sqrt hp0.le]

private theorem box_with_height_k {d Serr ηp : ℝ} (hd : 0 ≤ d) (hS : 1 ≤ Serr) (hη : 0 < ηp) (hη1 : ηp ≤ 1) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N : ℝ)
    ∀ (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ m ∈ s, 1 ≤ m) → (∀ n ∈ r, 1 ≤ n) → (∀ m ∈ s, ∀ n ∈ r, m * n ≤ N) →
    ((s.card : ℝ) * r.card ≤ 4 * N) →
    (∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ L ^ d) →
    (∀ t : ℝ, |t| ≤ L ^ (3 * d + 4 * Serr + 8) →
      ‖∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ B) →
    ‖∑ m ∈ s, ∑ n ∈ r, (if N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N then f m n else 0)‖ ≤
      L ^ ηp * B + 32 * N * L ^ (-Serr) := by
  let G := 3 * d + 4 * Serr + 8
  let Ewid := 2 * d + 2 * Serr + 6
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hwid := (isLittleO_log_rpow_rpow_atTop Ewid (show (0 : ℝ) < 1 by norm_num)).bound zero_lt_one
  let Klog := Real.log 8 + 3 + 2 * G
  filter_upwards [tau_budget, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hwid,
    hl.eventually (log_subpower hη Klog), hl.eventually_ge_atTop 1, eventually_ge_atTop (32 : ℕ)]
    with N hτ hwn hkl hL hN
  intro L s r f B hB hs hr hprod hcard hsup hmode
  have hp : 0 < L := by change 1 ≤ L at hL; linarith
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let X := (N : ℝ) * L ^ (-Ewid)
  have hX1 : 1 ≤ X := by
    change ‖L ^ Ewid‖ ≤ 1 * ‖(N : ℝ) ^ (1 : ℝ)‖ at hwn
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg hNnn, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hwn
    dsimp [X]; rw [Real.rpow_neg hp.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hp _)).mpr hwn
  let H : ℕ := ⌈X⌉₊
  have hHlo : X ≤ (H : ℝ) := Nat.le_ceil X
  have hHhi : (H : ℝ) ≤ 2 * X := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hHpos : 0 < (H : ℝ) := by linarith
  let T := L ^ G
  let α := (centralLo N : ℝ) - 1 / 2
  let β := ((centralHi N + 1 : ℕ) : ℝ) - 1 / 2
  let A := Real.log (β / α) + 2 * Real.log T + 3
  have hloN : N ≤ 4 * centralLo N := by dsimp [centralLo]; omega
  have hhiN : centralHi N + 1 ≤ N := by dsimp [centralHi]; omega
  have hord : centralLo N ≤ centralHi N := by dsimp [centralLo, centralHi]; omega
  have hαp : 0 < α := by
    dsimp [α]
    have h1 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2 : (N : ℝ) ≤ 4 * (centralLo N : ℝ) := by exact_mod_cast hloN
    linarith
  have hαβ : α ≤ β := by
    dsimp [α, β]
    have h1 : (centralLo N : ℝ) ≤ (centralHi N : ℝ) := by exact_mod_cast hord
    push_cast; linarith
  have hβα_pos : 0 < β / α := div_pos (hαp.trans_le hαβ) hαp
  have hβα8 : β / α ≤ 8 := (div_le_iff₀ hαp).mpr (by
    dsimp [α, β]
    have : (N : ℝ) ≤ 4 * centralLo N := by exact_mod_cast hloN
    have : (centralHi N : ℝ) + 1 ≤ N := by exact_mod_cast hhiN
    have : (32 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast; linarith)
  have hGpos : 0 < G := by dsimp [G]; linarith
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ Real.log (β / α) := Real.log_nonneg ((one_le_div hαp).mpr hαβ)
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (Real.one_le_rpow hL hGpos.le)
    dsimp [A]; linarith
  have hA1 : A ≤ L ^ ηp := by
    have hlog := Real.log_le_log hβα_pos hβα8
    have ht : Real.log T = G * Real.log L := Real.log_rpow hp G
    have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
    have hlg : 0 ≤ Real.log 8 := by positivity
    have hs1 : A ≤ Klog * (1 + Real.log L) := by
      dsimp [A, Klog]; rw [ht]; nlinarith [mul_nonneg hlg hlL]
    exact hs1.trans hkl
  have hAL : A ≤ L := hA1.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (x := L) hL hη1)
  have hpb := perron_box (u := centralLo N) (v := centralHi N) (H := H) s r f T B (L ^ d)
    (by dsimp [centralLo]; omega) (by dsimp [centralHi, centralLo]; omega) (by dsimp [centralHi]; omega)
    (by exact_mod_cast hX1.trans hHlo) (Real.one_le_rpow hL (by dsimp [G]; linarith)) (by positivity)
    hs hr hprod hmode hsup
  simp only [central_iff] at hpb
  apply hpb.trans
  apply add_le_add (mul_le_mul_of_nonneg_right (by linarith) hB)
  have hnear : Real.sqrt ((4 * (H : ℝ) + 2) * (∑ y ∈ Icc 1 N, (y.divisors.card : ℝ) ^ 2)) ≤
      4 * (N : ℝ) * L ^ (-d - Serr - 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hm1 := mul_le_mul (by linarith only [hX1, hHhi] : 4 * (H : ℝ) + 2 ≤ 10 * X)
      hτ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    apply hm1.trans
    have he : L ^ (-Ewid) * L ^ (4 : ℕ) = (L ^ (-d - Serr - 1)) ^ 2 := by
      rw [← Real.rpow_natCast L 4, ← Real.rpow_add hp, ← Real.rpow_natCast (L ^ (-d - Serr - 1)) 2,
        ← Real.rpow_mul hp.le]
      congr 1; dsimp [Ewid]; push_cast; ring
    calc 10 * X * ((N : ℝ) * L ^ 4) = 10 * (N : ℝ) ^ 2 * (L ^ (-Ewid) * L ^ 4) := by dsimp [X]; ring
      _ ≤ (4 * (N : ℝ) * L ^ (-d - Serr - 1)) ^ 2 := by rw [he]; nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (sq_nonneg (L ^ (-d - Serr - 1)))]
  have hfar : 4 * (N : ℝ) / (T * (H : ℝ)) ≤ 4 * L ^ (-d - Serr - 1) := by
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hp G) hHpos)]
    have hexp : L ^ (-d - Serr - 1) * (T * L ^ (-Ewid)) = L ^ (Serr + 1) := by
      dsimp [T, Ewid]; rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
    have hge1 : 1 ≤ L ^ (Serr + 1) := Real.one_le_rpow hL (by linarith)
    calc 4 * (N : ℝ) ≤ 4 * (N : ℝ) * L ^ (Serr + 1) := le_mul_of_one_le_right (by positivity) hge1
      _ = 4 * L ^ (-d - Serr - 1) * (T * X) := by rw [← hexp]; dsimp [X]; ring
      _ ≤ 4 * L ^ (-d - Serr - 1) * (T * (H : ℝ)) := by gcongr
  have hinner := add_le_add (mul_le_mul hAL hnear (Real.sqrt_nonneg _) hp.le)
    (mul_le_mul hcard hfar (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hp.le d)).trans
  have e1 : L ^ d * L ^ (-d - Serr - 1) = L ^ (-Serr - 1) := by rw [← Real.rpow_add hp]; congr 1; ring
  have e2 : L * L ^ (-Serr - 1) = L ^ (-Serr) := by nth_rw 1 [← Real.rpow_one L]; rw [← Real.rpow_add hp]; congr 1; ring
  have e3 : L ^ (-Serr - 1) ≤ L ^ (-Serr) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc L ^ d * (L * (4 * N * L ^ (-d - Serr - 1)) + 4 * N * (4 * L ^ (-d - Serr - 1)))
      = 4 * N * (L * (L ^ d * L ^ (-d - Serr - 1))) + 16 * N * (L ^ d * L ^ (-d - Serr - 1)) := by ring
    _ ≤ 32 * N * L ^ (-Serr) := by rw [e1, e2]; nlinarith [mul_le_mul_of_nonneg_left e3 hNnn, mul_nonneg hNnn (Real.rpow_nonneg hp.le (-Serr))]

private lemma inner_eq_Ek {k : ℕ} {B0 : ℝ} (N J u : ℕ) (E : Finset ℕ) (hE : E ⊆ familyK k B0 N)
    (hu1 : 1 ≤ u) (huN : u ≤ N) (c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k (markLamK B0 N) a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ a ∈ divisorMarksE E u, c (u / a) =
      ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j),
        (if u = a * q then c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) := by
  have hmemE : ∀ a ∈ E, (1 ≤ a ∧ a ≤ N) ∧ InA N k (markLamK B0 N) a := fun a ha => by
    have hf := Finset.mem_filter.mp (hE ha); exact ⟨Finset.mem_Icc.mp hf.1, hf.2⟩
  have h1 : ∀ j ∈ Finset.range J,
      ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j),
        (if u = a * q then c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ E, (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) := by
    intro j _
    rw [Finset.sum_comm]
    have hq_sum : ∀ a ∈ AY N k (markLamK B0 N) (2 ^ j),
        ∑ q ∈ Finset.Icc 1 N,
          (if u = a * q then c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        if a ∈ E then
          (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)
        else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (Nat.one_le_pow j 2 (by decide)).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      rw [etaE_eval E (Nat.one_le_pow j 2 (by decide)) a]
      by_cases haE : a ∈ E
      · simp only [haE, ite_true]
        by_cases hdvd : a ∣ u
        · simp only [hdvd, ite_true]
          have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) ha1
          have hqN : u / a ≤ N := (Nat.div_le_self u a).trans huN
          rw [Finset.sum_eq_single (u / a)]
          · rw [ite_eq_left (Nat.mul_div_cancel' hdvd).symm]
          · intro q _ hqne
            refine ite_eq_right fun heq => hqne ?_
            have := congrArg (· / a) heq
            simpa [Nat.mul_div_cancel_left q ha1] using this.symm
          · intro hmiss; exact False.elim (hmiss (Finset.mem_Icc.mpr ⟨hq1, hqN⟩))
        · simp only [hdvd, ite_false]
          exact Finset.sum_eq_zero fun q _ => ite_eq_right fun heq => hdvd ⟨q, heq⟩
      · simp only [haE, ite_false, Complex.ofReal_zero, mul_zero, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hq_sum, ← Finset.sum_filter]
    let AYj := AY N k (markLamK B0 N) (2 ^ j)
    have hleft : ∑ a ∈ AYj.filter (fun a => a ∈ E),
        (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ AYj ∩ E,
        (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) :=
      Finset.sum_congr (by ext a; simp only [Finset.mem_filter, Finset.mem_inter]) (fun _ _ => rfl)
    rw [hleft]
    apply Finset.sum_subset Finset.inter_subset_right
    intro a haE hnot
    have haAY : a ∉ AYj := fun h => hnot (Finset.mem_inter.mpr ⟨h, haE⟩)
    have hnotIcc : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := fun h =>
      haAY (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, (hmemE a haE).2⟩)
    have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hb : bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
      apply isBump_bump0.2.1
      rcases not_and_or.mp hnotIcc with h | h
      · left; rw [div_le_one hY]; exact_mod_cast (Nat.lt_of_not_le h).le
      · right; rw [le_div_iff₀ hY]; exact_mod_cast (Nat.lt_of_not_le h).le
    simp only [hb, Complex.ofReal_zero, mul_zero, ite_self]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ a ∈ E, ∑ j ∈ Finset.range J,
      (if a ∣ u then c (u / a) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      if a ∣ u then c (u / a) else 0 := by
    intro a ha
    by_cases hdvd : a ∣ u
    · simp only [ite_eq_left hdvd, ← Finset.mul_sum]
      have hm := hmemE a ha
      have hb := hA a hm.1.1 hm.1.2 hm.2
      have hs := sum_bump0_eq_one (J := J) hb.1 hb.2
      have : ∑ j ∈ Finset.range J, ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
      rw [this, mul_one]
    · simp [hdvd]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  rfl

private theorem scale_sum_Ek {k : ℕ} {B0 : ℝ} {N J : ℕ} {E I1 I2 : Finset ℕ} (hE : E ⊆ familyK k B0 N)
    {α β c : ℕ → ℂ} {K E_exp : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hc : ∀ q, ‖c q‖ ≤ vonMangoldt q)
    (hmn : ∀ m ∈ I1, ∀ n ∈ I2, m * n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k (markLamK B0 N) a → 2 ≤ a ∧ a ≤ 2 ^ J)
    (hQ : ∀ j ∈ Finset.range J, (AY N k (markLamK B0 N) (2 ^ j)).Nonempty →
      QY N k (markLamK B0 N) (etaE E (2 ^ j)) I1 I2 α β (2 ^ j) ≤
        K * N * (2 ^ j : ℕ) * (Real.log (N : ℝ)) ^ (-E_exp)) :
    ‖bilinearSumE N E I1 I2 α β c‖ ≤
      (J : ℝ) * (Real.sqrt ((Real.log 4 + 4) * K) * N * (Real.log (N : ℝ)) ^ ((1 - E_exp) / 2)) := by
  let L := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let K' := (Real.log 4 + 4) * K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hdecomp : bilinearSumE N E I1 I2 α β c =
      ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SY N k (markLamK B0 N) (etaE E (2 ^ j)) I1 I2 α β (2 ^ j) q := by
    unfold bilinearSumE
    set F := fun (j q a m n : ℕ) =>
      (if N - m * n = a * q then
        c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) * (α m * β n)
    have e1 : ∀ j q, c q * SY N k (markLamK B0 N) (etaE E (2 ^ j)) I1 I2 α β (2 ^ j) q =
        ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j), ∑ m ∈ I1, ∑ n ∈ I2, F j q a m n := by
      intro j q; simp only [SY, Finset.mul_sum, Finset.sum_filter, F]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> ring
    simp only [e1]
    have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j), ∑ m ∈ I1, ∑ n ∈ I2, F j q a m n =
        ∑ m ∈ I1, ∑ n ∈ I2, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j), F j q a m n := by
      intro j
      have hsw : ∀ q, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j), ∑ m ∈ I1, ∑ n ∈ I2, F j q a m n =
          ∑ m ∈ I1, ∑ n ∈ I2, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j), F j q a m n := fun q => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp only [hsw]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp only [e2]
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt := hmn m hm n hn
    have hin := inner_eq_Ek N J (N - m * n) E hE (by omega) (Nat.sub_le _ _) c hA
    have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j), F j q a m n =
        (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k (markLamK B0 N) (2 ^ j),
          (if N - m * n = a * q then c q * ((etaE E (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)) *
          (α m * β n) := by simp only [Finset.sum_mul, F]
    rw [e3, ← hin]; ring
  rw [hdecomp]
  apply (norm_sum_le ..).trans
  have hs : ∀ j ∈ Finset.range J,
      ‖∑ q ∈ Finset.Icc 1 N, c q * SY N k (markLamK B0 N) (etaE E (2 ^ j)) I1 I2 α β (2 ^ j) q‖ ≤
        Real.sqrt K' * N * L ^ ((1 - E_exp) / 2) := by
    intro j hj
    have hr : 0 ≤ Real.sqrt K' * N * L ^ ((1 - E_exp) / 2) := by positivity
    by_cases hne : (AY N k (markLamK B0 N) (2 ^ j)).Nonempty
    swap
    · simpa only [fun q => SY_empty N k (markLamK B0 N) (etaE E (2 ^ j)) I1 I2 α β _ q hne,
        mul_zero, sum_const_zero, norm_zero] using hr
    have hy : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hcs := cauchy_scale_mangoldt N k (markLamK B0 N) (etaE E (2 ^ j)) I1 I2 α β c hc (2 ^ j) hy
    have hform := hQ j hj hne
    have hp : (L ^ ((1 - E_exp) / 2)) ^ 2 = L * L ^ (-E_exp) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le,
        show ((1 - E_exp) / 2) * (2 : ℕ) = 1 + (-E_exp) by push_cast; ring,
        Real.rpow_add hL, Real.rpow_one]
    have hbd : _ ≤ (Real.sqrt K' * N * L ^ ((1 - E_exp) / 2)) ^ 2 := calc
      _ ≤ ((Real.log 4 + 4) * L * ((N : ℝ) / (2 ^ j : ℕ))) * (K * N * (2 ^ j : ℕ) * L ^ (-E_exp)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hform (by positivity))
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hK', hp]; dsimp [K']; field_simp
    exact le_of_sq_le_sq hbd hr
  calc _ ≤ ∑ _j ∈ Finset.range J, Real.sqrt K' * N * L ^ ((1 - E_exp) / 2) := Finset.sum_le_sum hs
       _ = _ := by simp [K', L]

private def ppMangK (n : ℕ) : ℝ :=
  vonMangoldt n - if n.Prime then Real.log (n : ℝ) else 0

private lemma ppMangK_nonneg (n : ℕ) : 0 ≤ ppMangK n := by
  by_cases hp : n.Prime
  · simp [ppMangK, hp, vonMangoldt_apply_prime hp]
  · simp [ppMangK, hp, vonMangoldt_nonneg]

private lemma sum_ppMangK_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ppMangK n ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hsub : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by ext n; simp only [mem_insert, mem_Icc]; omega
  have hsum0 : ∑ n ∈ Finset.Icc 1 N, ppMangK n = ∑ n ∈ Finset.Icc 0 N, ppMangK n := by
    rw [hsub, sum_insert (by simp)]; simp [ppMangK]
  rw [hsum0]
  have heq : ∑ n ∈ Finset.Icc 0 N, ppMangK n = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
    simp only [ppMangK, sum_sub_distrib, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, ← sum_filter]
  rw [heq]
  exact Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)

set_option maxHeartbeats 3200000 in
theorem badSet_k_reciprocal_small {γ Bmin : ℝ} {k : ℕ}
    (hγ : 0 < γ) (hkγ : 6 + 4 * γ < (k : ℝ)) :
    ∃ B0 : ℝ, max 2 Bmin ≤ B0 ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∑ a ∈ badSetK k B0 N, (1 : ℝ) / (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (-γ) := by
  have hk7 : 7 ≤ k := by
    by_contra hlt
    have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast (show k ≤ 6 by omega)
    linarith
  have hkr : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
  let gap : ℝ := (k : ℝ) - (6 + 4 * γ)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let ε : ℝ := epsOf k γ
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 100 := min_le_left ..
  have hεgap : 20 * (k : ℝ) * ε ≤ gap := by
    have hm : ε ≤ gap / (20 * (k : ℝ)) := min_le_right ..
    exact (le_div_iff₀' (by positivity)).mp hm
  let θ₂ : ℝ := ε / 2
  let ζ : ℝ := 1 - ε
  let ι : ℝ := 1 - 2 * ε
  let ϱ : ℝ := 1 - ε
  let A0 : ℝ := (k : ℝ) * ι / 2 + 1
  let E0 : ℝ := (k : ℝ) * ι / 2 - 2 * ε
  let Eexp : ℝ := E0 + 2 * ζ - 4 * ε
  let A1 : ℝ := majorTwist ε Eexp A0
  have hE0pos : 0 < E0 := by dsimp [E0, ι]; nlinarith
  have hEpos : 0 < Eexp := by dsimp [Eexp, E0, ζ, ι]; nlinarith
  have hA0pos : 0 < A0 := by dsimp [A0, ι]; nlinarith
  have hA1pos : 0 < A1 := by unfold A1 majorTwist; linarith
  let B0 : ℝ := max (max (max 2 Bmin) (kBinn k ι + 2))
    (max (50 * (2 * (k : ℝ) * ι + (Eexp + 2) + 4 * ε + 3 * A0 + 3))
      (max (2 * (4 * ε + 3 * A0 + Eexp) + ι + 10) (4 * A1 + 8)))
  have hB2 : 2 ≤ B0 := le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_left ..))
  have hBmin : max 2 Bmin ≤ B0 := le_trans (le_max_left ..) (le_max_left ..)
  have hBinn : kBinn k ι + 2 ≤ B0 := le_trans (le_max_right ..) (le_max_left ..)
  have hBb : 50 * (2 * (k : ℝ) * ι + (Eexp + 2) + 4 * ε + 3 * A0 + 3) ≤ B0 :=
    le_trans (le_max_left ..) (le_max_right ..)
  have hBaux : 2 * (4 * ε + 3 * A0 + Eexp) + ι + 10 ≤ B0 :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have hB4A : 4 * A1 + 8 ≤ B0 :=
    le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))
  refine ⟨B0, hBmin, ?_⟩
  let Dcap : ℝ := dCapK k B0
  have hDcap_nn : 0 ≤ Dcap := by
    have h7k : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp [Dcap, dCapK]; nlinarith
  have hmi := sharp_minor_of_moment_unif (θ₂ := θ₂) (ζ := ζ) (ι := ι) (ϱ := ϱ)
    (C := ε) (E := Eexp) (E₀ := E0) (A₀ := A0) (k := k) (B₀ := B0)
    (by dsimp [θ₂]; linarith) (by dsimp [θ₂]; linarith) (by dsimp [θ₂, ζ]; linarith)
    (by dsimp [ζ]; linarith) (by dsimp [ι]; linarith) (by dsimp [θ₂, ι, ϱ]; linarith)
    (by dsimp [θ₂, ϱ]; linarith) hε0 hEpos hE0pos (by dsimp [Eexp]; ring) hA0pos
    (by omega) hB2 hBb hBaux isCutoff_cutoff0 (kMoment_unif hk7 hε0 hε1 hBinn)
  obtain ⟨Kmi, hKmi, Nmi, hmin⟩ := hmi (3 / 100) (1 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Kma, hKma, Nma, hmaj⟩ := explicitMajor_unif θ₂ ζ (by dsimp [θ₂]; linarith) (by dsimp [θ₂]; linarith)
    (by dsimp [θ₂, ζ]; linarith) (by dsimp [ζ]; linarith) ε Eexp A0 hε0 hEpos hA0pos
    cutoff0 isCutoff_cutoff0 k (by omega) B0 hB2 (by dsimp [A1] at hB4A hA1pos; linarith)
    (3 / 100) (1 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Kblk := Kmi + Kma
  have hKblk : 0 < Kblk := add_pos hKmi hKma
  let κ := Real.sqrt ((Real.log 4 + 4) * Kblk)
  have hκ : 0 < κ := by positivity
  let saveExp : ℝ := γ + gap / 8
  let Serr : ℝ := saveExp + 1
  let dSup : ℝ := Dcap + 2
  let Gper : ℝ := 3 * dSup + 4 * Serr + 8
  have hmodeExp : (1 - ε) + ε + (1 - Eexp) / 2 + ε ≤ -Serr := by
    have h2k : (2 * (k : ℝ) + 20) * ε ≤ gap / 4 := by nlinarith
    dsimp [Serr, saveExp, Eexp, E0, ζ, ι, gap]
    linarith
  let Kbox := κ + 32
  let Crem := 256 * (1 / Real.log 2 + 1) * Kbox
  have hCrem : 0 < Crem := by positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htw := small_twists_full (δ := 3 / 100) (A₀ := A0) (A₁ := A1) (G₀ := Gper) (ζ := ζ)
    (by norm_num) (by norm_num) hA0pos hA1pos (by dsimp [Gper, dSup, Serr, saveExp]; linarith)
    (by dsimp [ζ]; linarith) (by dsimp [ζ]; linarith)
  have hC2p : 0 < 2 * C2 := by positivity [C2_pos]
  have hpowBig := (isLittleO_log_rpow_rpow_atTop (Dcap + 3 + saveExp)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have hth := Chebyshev.tendsto_theta_div_atTop
  obtain ⟨Yth, hYth⟩ := eventually_atTop.mp
    ((hth.eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))).and
      (hth.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 9 / 8))))
  have hpowD := (isLittleO_log_rpow_rpow_atTop Dcap (show (0 : ℝ) < 1 / 2 by norm_num)).bound zero_lt_one
  have hsqrtN := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * max 1 Yth)
  have hgain := (tendsto_rpow_atTop (show 0 < gap / 8 by linarith)).comp hl
  filter_upwards [eventually_ge_atTop (max (max Nmi Nma) 4),
    eventually_rough_cutoff_k (ζ := ζ) (δ := 3 / 100) (by dsimp [ζ]; linarith) (by norm_num),
    htw, marked_prime_twists_k hA0pos hA1pos hB4A, family_k (by omega : 1 ≤ k) (B0 := B0) (θ₂ := θ₂) (by dsimp [θ₂]; linarith),
    mark_scales_upper_k hDcap_nn hε0,
    box_with_height_k (d := dSup) (Serr := Serr) (ηp := ε) (by dsimp [dSup]; linarith) (by dsimp [Serr, saveExp]; linarith) hε0 (by linarith),
    spectral_ranges, F_small_masks Dcap,
    GoldbachFewMultiples.comparison_margin ζ Dcap (1 / 8) (by dsimp [ζ]; linarith) (by dsimp [ζ]; linarith) hDcap_nn (by norm_num),
    tendsto_natCast_atTop_atTop.eventually hpowBig,
    tendsto_natCast_atTop_atTop.eventually hpowD,
    hsqrtN, hl.eventually_gt_atTop 1,
    hgain.eventually_ge_atTop (4 * (Crem + 1) / (2 * C2))]
    with N hN hrough hS hP hFam hJup hbox hspec hcop hcmp hpb hpd hsq hL hbig
  intro he
  haveI : NeZero N := ⟨by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  let L := Real.log (N : ℝ)
  have hLpos : 0 < L := by change 1 < L at hL; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNnn : (0 : ℝ) ≤ N := hNpos.le
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k (markLamK B0 N) i) (markSet N k (markLamK B0 N) j) :=
    fun i j hij => MinRed.markSet_disjoint hFam (by linarith) hN3 hij
  have hcap : ∀ a, 1 ≤ a → a ≤ N → InA N k (markLamK B0 N) a → 2 ≤ a ∧ (a : ℝ) ≤ L ^ Dcap := by
    intro a ha1 _ haInA
    obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp haInA
    have hm (i : Fin k) := MinRed.mem_markSet.mp (hf i)
    have hlow := (hm ⟨0, by omega⟩).2.1.two_le.trans
      (Nat.le_of_dvd ha1 (hfa ▸ dvd_prod_of_mem f (mem_univ (⟨0, by omega⟩ : Fin k))))
    refine ⟨hlow, ?_⟩
    have hup (i : Fin k) : (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B0) := by
      apply (hm i).2.2.2.2.trans
      rw [Real.rpow_def_of_pos hLpos]
      exact le_of_eq (congrArg Real.exp (by simp only [markLamK, Nat.add_sub_cancel, L]; ring))
    rw [hfa, Nat.cast_prod]
    calc (∏ i : Fin k, (f i : ℝ)) ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B0) :=
          prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hup i)
      _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B0) := (Real.rpow_sum_of_pos hLpos ..).symm
      _ = L ^ Dcap := by rw [sum_geom_seven]
  have hfProps : ∀ a ∈ familyK k B0 N, 0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ L ^ Dcap := by
    intro a ha
    have hf := Finset.mem_filter.mp ha
    have hI := Finset.mem_Icc.mp hf.1
    obtain ⟨f, hm, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp hf.2
    have hcopN : a.Coprime N := hfa ▸ Nat.Coprime.prod_left fun i _ =>
      (MinRed.mem_markSet.mp (hm i)).2.1.coprime_iff_not_dvd.mpr (MinRed.mem_markSet.mp (hm i)).2.2.1
    exact ⟨by omega, hcopN, (hcap a hI.1 hI.2 hf.2).2⟩
  let E := badSetK k B0 N
  have hE : E ⊆ familyK k B0 N := Finset.filter_subset ..
  have hEprops : ∀ a ∈ E, 0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ L ^ Dcap := fun a ha => hfProps a (hE ha)
  have hboxBd : ∀ a b u v : ℕ, b ≤ N → v ≤ N → Ranges N (3 / 100) (1 / 32) a u a b u v →
      ‖∑ d ∈ Ioc a b, ∑ r ∈ Ioc u v, centerBoxTermZ N ζ E a b u v (betaTail N) primeLog d r‖ ≤
        Kbox * N * L ^ (-Serr) := by
    intro a b u v _ hv hr
    obtain ⟨had, hud, hminR, hmax, haa, hb', huu, hv', hprod⟩ := hr
    have hu1 : (1 : ℝ) ≤ u := (Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num : (0 : ℝ) ≤ 3 / 100)).trans hud
    have haN : a ≤ N := by exact_mod_cast ((by nlinarith only [mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg a)] : (a : ℝ) ≤ a * u).trans hmax)
    have hmnLt : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m * n < N := fun m hm n hn => by
      exact_mod_cast ((hprod m hm n hn).trans_lt (by nlinarith only [hNpos] : (1 - (1 / 32 : ℝ)) * N < N))
    have hg : ∀ n ∈ Ioc u v, ‖betaTail N n‖ ≤ L := fun n hn => by
      have hn1 : 0 < n := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
      exact betaTail_bound ((mem_Ioc.mp hn).2.trans hv) hn1
    have hmode : ∀ t : ℝ, |t| ≤ L ^ Gper →
        ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTermZ N ζ E a b u v (betaTail N) primeLog m n *
          (phase t m * phase t n)‖ ≤ κ * N * L ^ ((1 - ε) + ε + (1 - Eexp) / 2) := by
      intro t ht
      let α := roughMobiusCoeff N a a b (cutZ N ζ) 0 t
      let β := normalizedBetaZ N ζ ε u v t (betaTail N)
      have hco := mode_coeffs_z (M := a) (a := a) (b := b) (ζ := ζ) (C := ε) hL.le hε0 (betaTail N) hg t
      have hcm := hS a a b had haN haa hb' t 0 ht le_rfl zero_le_one
      have hP' : HypP N A0 A1 (markLamK B0 N 1) := by simpa [markLamK] using hP
      have hsc := scale_sum_Ek (N := N) (J := markScalesK Dcap N) hE (α := α) (β := β) (K := Kblk)
        (E_exp := Eexp) hN2 hKblk.le primeLog_bound hmnLt
        (fun A h1 h2 hh => ⟨(hcap A h1 h2 hh).1, mark_scales_cover_k N hLpos (hcap A h1 h2 hh).2⟩)
        (fun j _ hAY => by
          have hm1 := hmin N (le_trans (le_trans (le_max_left ..) (le_max_left ..)) hN) hrough
            (etaE E (2 ^ j)) (etaE_01 E (2 ^ j)) _ hFam a u a b u v
            ⟨had, hud, hminR, hmax, haa, hb', huu, hv', hprod⟩ α β hco.1 hco.2
            (2 ^ j) (Nat.one_le_pow _ _ (by decide)) hAY
          have hm2 := hmaj N (le_trans (le_trans (le_max_right ..) (le_max_left ..)) hN)
            (etaE E (2 ^ j)) (etaE_01 E (2 ^ j)) _ hFam a u a b u v
            ⟨had, hud, hminR, hmax, haa, hb', huu, hv', hprod⟩ α β hco.1 hcm hP'
            (2 ^ j) (Nat.one_le_pow _ _ (by decide)) hAY
          let Qv := QY N k (markLamK B0 N) (etaE E (2 ^ j)) (Ioc a b) (Ioc u v) α β (2 ^ j)
          have hQnn : 0 ≤ Qv := sum_nonneg fun _ _ => sq_nonneg _
          have hsum := (norm_add_le ((Qv : ℂ) - _) _).trans (add_le_add hm1 hm2)
          rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hQnn] at hsum
          have : Qv ≤ Kblk * ((a : ℝ) * u) * (2 ^ j : ℕ) * L ^ (-Eexp) := hsum.trans_eq (by dsimp [Kblk]; ring)
          exact this.trans (by gcongr))
      have hid : ∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTermZ N ζ E a b u v (betaTail N) primeLog m n *
          (phase t m * phase t n) = ((L ^ (1 - ε) : ℝ) : ℂ) * bilinearSumE N E (Ioc a b) (Ioc u v) α β primeLog := by
        have hw : ((L ^ (1 - ε) : ℝ) : ℂ) * ((L ^ (-(1 - ε)) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add hLpos]; simp
        unfold bilinearSumE
        rw [Finset.mul_sum]; refine sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun n _ => ?_
        dsimp [α, β]; rw [rough_alpha_z]
        unfold boxTermZ normalizedBetaZ
        change _ = ((L ^ (1 - ε) : ℝ) : ℂ) * _
        linear_combination -(clippedZ N ζ a b muC m * clippedZ N ζ u v (betaTail N) n *
          (∑ A ∈ divisorMarksE E (N - m * n), primeLog ((N - m * n) / A)) * (phase t m * phase t n)) * hw
      rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)]
      calc L ^ (1 - ε) * ‖bilinearSumE N E (Ioc a b) (Ioc u v) α β primeLog‖
          ≤ L ^ (1 - ε) * ((markScalesK Dcap N : ℝ) * (κ * N * L ^ ((1 - Eexp) / 2))) :=
            mul_le_mul_of_nonneg_left hsc (Real.rpow_nonneg hLpos.le _)
        _ ≤ L ^ (1 - ε) * (L ^ ε * (κ * N * L ^ ((1 - Eexp) / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJup (by positivity)) (Real.rpow_nonneg hLpos.le _)
        _ = κ * N * L ^ ((1 - ε) + ε + (1 - Eexp) / 2) := by
            rw [Real.rpow_add hLpos, Real.rpow_add hLpos]; ring
    have hcardBox : ((Ioc a b).card : ℝ) * (Ioc u v).card ≤ 4 * N := by
      simp only [Nat.card_Ioc]
      have h1 : ((b - a : ℕ) : ℝ) ≤ 2 * a := by exact_mod_cast (Nat.sub_le b a).trans hb'
      have h2 : ((v - u : ℕ) : ℝ) ≤ 2 * u := by exact_mod_cast (Nat.sub_le v u).trans hv'
      exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans (by nlinarith only [hmax])
    have hsupBox : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v,
        ‖boxTermZ N ζ E a b u v (betaTail N) primeLog m n‖ ≤ L ^ dSup := by
      intro m _ n hn
      have hm' : ‖clippedZ N ζ a b muC m‖ ≤ 1 := by
        by_cases hh : supportedZ N ζ a b m
        · simpa [clippedZ, hh] using muC_norm m
        · simp [clippedZ, hh]
      have hn' : ‖clippedZ N ζ u v (betaTail N) n‖ ≤ L := by
        by_cases hh : supportedZ N ζ u v n
        · simpa [clippedZ, hh] using hg n hn
        · simp [clippedZ, hh, hLpos.le]
      have hq (A : ℕ) : ‖primeLog ((N - m * n) / A)‖ ≤ L := by
        let q := (N - m * n) / A
        by_cases hqp : q.Prime
        · change ‖primeLog q‖ ≤ L
          rw [primeLog, ite_eq_left hqp, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg q)]
          exact Real.log_le_log (show (0 : ℝ) < (q : ℝ) by exact_mod_cast hqp.pos)
            (show (q : ℝ) ≤ (N : ℝ) by exact_mod_cast (Nat.div_le_self ..).trans (Nat.sub_le ..))
        · change ‖primeLog q‖ ≤ L
          rw [primeLog, ite_eq_right hqp, norm_zero]
          exact hLpos.le
      have hSsub : divisorMarksE E (N - m * n) ⊆ Finset.Icc 1 ⌊L ^ Dcap⌋₊ := fun A hAm => by
        have hAp := hEprops A (mem_filter.mp hAm).1
        exact mem_Icc.mpr ⟨hAp.1, Nat.le_floor hAp.2.2⟩
      have hcnt : ((divisorMarksE E (N - m * n)).card : ℝ) ≤ L ^ Dcap :=
        (show ((divisorMarksE E (N - m * n)).card : ℝ) ≤ (⌊L ^ Dcap⌋₊ : ℝ) by
          exact_mod_cast (card_le_card hSsub).trans (by simp [Nat.card_Icc])).trans (Nat.floor_le (by positivity))
      have hsumA1 : ∑ A ∈ divisorMarksE E (N - m * n), ‖primeLog ((N - m * n) / A)‖ ≤
          ∑ _A ∈ divisorMarksE E (N - m * n), L := sum_le_sum fun A _ => hq A
      have hsumA : ‖∑ A ∈ divisorMarksE E (N - m * n), primeLog ((N - m * n) / A)‖ ≤ L ^ Dcap * L :=
        (norm_sum_le _ _).trans (hsumA1.trans (by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcnt hLpos.le))
      rw [boxTermZ, norm_mul, norm_mul]
      apply (mul_le_mul (mul_le_mul hm' hn' (norm_nonneg _) zero_le_one) hsumA (norm_nonneg _) (by positivity)).trans
      dsimp [dSup]; rw [Real.rpow_add hLpos, show L ^ (2 : ℝ) = L * L by rw [Real.rpow_two]; ring]
      nlinarith [Real.rpow_nonneg hLpos.le Dcap]
    have hper := hbox (Ioc a b) (Ioc u v) (boxTermZ N ζ E a b u v (betaTail N) primeLog)
      (κ * N * L ^ ((1 - ε) + ε + (1 - Eexp) / 2)) (by positivity)
      (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1) (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1)
      (fun m hm n hn => (hmnLt m hm n hn).le) hcardBox hsupBox hmode
    apply hper.trans
    have he1 : L ^ ε * (κ * N * L ^ ((1 - ε) + ε + (1 - Eexp) / 2)) ≤ κ * N * L ^ (-Serr) := by
      have hm : L ^ ε * L ^ ((1 - ε) + ε + (1 - Eexp) / 2) = L ^ ((1 - ε) + ε + (1 - Eexp) / 2 + ε) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      calc _ = κ * N * (L ^ ε * L ^ ((1 - ε) + ε + (1 - Eexp) / 2)) := by ring
        _ ≤ κ * N * L ^ (-Serr) := by rw [hm]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL.le hmodeExp) (by positivity)
    dsimp [Kbox]; linarith
  have hremAbs : |remaining N ⌊cutZ N ζ⌋₊ E| ≤ Crem * N * L ^ (-saveExp) := by
    have hb' (p : Box) (hp : p ∈ boxes N) :
        ‖∑ d ∈ side (Ucut N) N p.1, ∑ r ∈ side (Vcut N) N p.2,
          centerBoxTermZ N ζ E (Ucut N) N (Vcut N) N (betaTail N) primeLog d r‖ ≤ Kbox * N * L ^ (-Serr) := by
      obtain ⟨hd, hr, hp'⟩ := hspec p hp
      have heq : ∀ d ∈ side (Ucut N) N p.1, ∀ r ∈ side (Vcut N) N p.2,
          centerBoxTermZ N ζ E (Ucut N) N (Vcut N) N (betaTail N) primeLog d r =
          centerBoxTermZ N ζ E (leftEnd (Ucut N) p.1) (rightEnd N p.1) (leftEnd (Vcut N) p.2) (rightEnd N p.2)
            (betaTail N) primeLog d r := by
        intro d hd' r hr'
        have hd1 := (mem_filter.mp hd').1; have hr1 := (mem_filter.mp hr').1
        have hd2 : d ∈ Ioc (leftEnd (Ucut N) p.1) (rightEnd N p.1) := hd ▸ hd'
        have hr2 : r ∈ Ioc (leftEnd (Vcut N) p.2) (rightEnd N p.2) := hr ▸ hr'
        simp only [centerBoxTermZ, boxTermZ, clippedZ, supportedZ,
          (mem_Ioc.mp hd1).1, (mem_Ioc.mp hd1).2, (mem_Ioc.mp hd2).1, (mem_Ioc.mp hd2).2,
          (mem_Ioc.mp hr1).1, (mem_Ioc.mp hr1).2, (mem_Ioc.mp hr2).1, (mem_Ioc.mp hr2).2, true_and]
      rw [sum_congr rfl fun d hd' => sum_congr rfl fun r hr' => heq d hd' r hr', hd, hr]
      exact hboxBd _ _ _ _ (min_le_left ..) (min_le_left ..) hp'
    have hsum := sum_norm_le hN1 (centerBoxTermZ N ζ E (Ucut N) N (Vcut N) N (betaTail N) primeLog)
      (fun _ _ _ _ hn => ite_eq_right hn) (by positivity) hb'
    have hre : (remaining N ⌊cutZ N ζ⌋₊ E : ℂ) =
        ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
          centerBoxTermZ N ζ E (Ucut N) N (Vcut N) N (betaTail N) primeLog d r := by
      unfold remaining; simp only [Complex.ofReal_sum]
      refine sum_congr rfl fun d hd => sum_congr rfl fun r hr => ?_
      have hdp : 0 < d := Nat.zero_lt_of_lt (mem_Ioc.mp hd).1
      have hrp : 0 < r := Nat.zero_lt_of_lt (mem_Ioc.mp hr).1
      have cf := center_marks_E N E (d * r)
      by_cases win : N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N
      · rw [centerBoxTermZ, ite_eq_left win, boxTermZ]
        rw [ite_eq_left win] at cf; rw [← cf]
        by_cases hF : primeCenterF N E (d * r) = 0
        · simp [tailTerm, hF]
        obtain ⟨cm, cn⟩ := (hcop E hEprops (d * r) hF).2 d r rfl (mem_Ioc.mp hd).1 (mem_Ioc.mp hr).1
        have eq1 : clippedZ N ζ (Ucut N) N muC d = muC d * (roughInd ⌊cutZ N ζ⌋₊ d : ℝ) := by
          by_cases rr : Rough ⌊cutZ N ζ⌋₊ d
          · have s : supportedZ N ζ (Ucut N) N d := ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2, cm, (roughZ_iff hdp).mp rr⟩
            simp [clippedZ, s, roughInd, rr]
          · have s : ¬ supportedZ N ζ (Ucut N) N d := fun h => rr ((roughZ_iff hdp).mpr h.2.2.2)
            simp [clippedZ, s, roughInd, rr]
        have eq2 : clippedZ N ζ (Vcut N) N (betaTail N) r = betaTail N r * (roughInd ⌊cutZ N ζ⌋₊ r : ℝ) := by
          by_cases rr : Rough ⌊cutZ N ζ⌋₊ r
          · have s : supportedZ N ζ (Vcut N) N r := ⟨(mem_Ioc.mp hr).1, (mem_Ioc.mp hr).2, cn, (roughZ_iff hrp).mp rr⟩
            simp [clippedZ, s, roughInd, rr]
          · have s : ¬ supportedZ N ζ (Vcut N) N r := fun h => rr ((roughZ_iff hrp).mpr h.2.2.2)
            simp [clippedZ, s, roughInd, rr]
        rw [eq1, eq2, tailTerm, rough_mul]; unfold muC betaTail; push_cast; ring
      · simp [centerBoxTermZ, tailTerm, primeCenterF, win]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hre]
    have hπ : L / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * L := by
      have hLgt1 : 1 < L := hL
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
    apply hsum.trans
    calc 256 * (L / Real.log 2 + 1) * (Kbox * N * L ^ (-Serr))
        ≤ 256 * ((1 / Real.log 2 + 1) * L) * (Kbox * N * L ^ (-Serr)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) (by positivity)
      _ = Crem * N * (L * L ^ (-Serr)) := by dsimp [Crem]; ring
      _ = Crem * N * L ^ (-saveExp) := by
          congr 1; nth_rw 1 [← Real.rpow_one L]; rw [← Real.rpow_add hLpos]; congr 1; dsimp [Serr]; ring
  have hmain : (3 / 8 : ℝ) * N * massWeight N E ≤ finiteMain N E := by
    have hsize : L ^ Dcap ≤ Real.sqrt N := by
      change ‖L ^ Dcap‖ ≤ 1 * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hpd
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hNnn _),
        one_mul, Real.sqrt_eq_rpow] using hpd
    unfold finiteMain massWeight; rw [Finset.mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hap := hEprops a ha
    have hapos : (0 : ℝ) < a := by exact_mod_cast hap.1
    let x := (N : ℝ) / (4 * a)
    have hx : max 1 Yth ≤ x := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * a)).2 (by
      change 4 * max 1 Yth ≤ Real.sqrt N at hsq
      have hmx : 0 ≤ max 1 Yth := le_trans zero_le_one (le_max_left ..)
      nlinarith [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg N),
        mul_le_mul_of_nonneg_left (hap.2.2.trans hsize) hmx, Real.sq_sqrt hNnn])
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hx)
    have h3 := (lt_div_iff₀ (show 0 < 3 * x by positivity)).mp (hYth (3 * x) (by linarith [(le_max_right ..).trans hx])).1
    have h4 := (div_lt_iff₀ hxpos).mp (hYth x ((le_max_right ..).trans hx)).2
    have hS0nn : 0 ≤ S0 (N * a) := hC2p.le.trans (singular_lb (N * a))
    calc (3 / 8 : ℝ) * N * (S0 (N * a) / a) = S0 (N * a) * (3 / 2 * x) := by dsimp [x]; ring
      _ ≤ S0 (N * a) * (Chebyshev.theta (3 * x) - Chebyshev.theta x) := mul_le_mul_of_nonneg_left (by linarith) hS0nn
  have hmang : finiteMang N E ≤ N * L ^ (-saveExp) := by
    have h4N : 4 * L ^ (Dcap + 3 + saveExp) ≤ Real.sqrt N := by
      change ‖L ^ (Dcap + 3 + saveExp)‖ ≤ (1 / 4 : ℝ) * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hpb
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hNnn _), ← Real.sqrt_eq_rpow] at hpb
      linarith
    have hsingle : ∀ a ∈ E,
        ∑ v ∈ (Finset.Icc 1 N).filter (fun v : ℕ => (N : ℝ) / 4 ≤ v ∧ (v : ℝ) ≤ 3 * N / 4 ∧ a ∣ N - v),
          vonMangoldt v * vonMangoldt ((N - v) / a) ≤ 4 * Real.sqrt N * L ^ 2 := by
      intro a ha
      have hnob : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + a * q := (mem_filter.mp ha).2
      have hapos : 0 < a := (hEprops a ha).1
      let Sv := (Finset.Icc 1 N).filter (fun v : ℕ => (N : ℝ) / 4 ≤ v ∧ (v : ℝ) ≤ 3 * N / 4 ∧ a ∣ N - v)
      have hterm : ∀ v ∈ Sv, vonMangoldt v * vonMangoldt ((N - v) / a) ≤ L * (ppMangK v + ppMangK ((N - v) / a)) := by
        intro v hv
        obtain ⟨hvI, _, _, hdvd⟩ := mem_filter.mp hv
        obtain ⟨hv1, hvN⟩ := mem_Icc.mp hvI
        let q := (N - v) / a
        have hvL : vonMangoldt v ≤ L := vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast hvN))
        have hqL : vonMangoldt q ≤ L := by
          rcases q.eq_zero_or_pos with hq0 | hqp
          · simp [hq0, hLpos.le]
          · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hqp) (by exact_mod_cast (Nat.div_le_self ..).trans (Nat.sub_le ..)))
        by_cases hvp : v.Prime
        · have hqp : ¬ q.Prime := fun h => hnob ⟨v, q, hvp, h, by rw [Nat.mul_div_cancel' hdvd, Nat.add_sub_of_le hvN]⟩
          have hpp : ppMangK q = vonMangoldt q := by simp [ppMangK, hqp]
          have hnn := ppMangK_nonneg v
          rw [← hpp]; nlinarith [vonMangoldt_nonneg (n := q)]
        · have hpp : ppMangK v = vonMangoldt v := by simp [ppMangK, hvp]
          have hnn := ppMangK_nonneg q
          rw [← hpp]; nlinarith [vonMangoldt_nonneg (n := v)]
      have hsum1 : ∑ v ∈ Sv, ppMangK v ≤ 2 * Real.sqrt N * L :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => ppMangK_nonneg _).trans (sum_ppMangK_le hN1)
      have hinj : Set.InjOn (fun v => (N - v) / a) (Sv : Set ℕ) := fun v1 hv1 v2 hv2 heq => by
        obtain ⟨hI1, _, _, hd1⟩ := mem_filter.mp hv1
        obtain ⟨hI2, _, _, hd2⟩ := mem_filter.mp hv2
        have e1 := Nat.mul_div_cancel' hd1; have e2 := Nat.mul_div_cancel' hd2
        dsimp only at heq; rw [heq] at e1; have := (mem_Icc.mp hI1).2; have := (mem_Icc.mp hI2).2; omega
      have hmaps : Sv.image (fun v => (N - v) / a) ⊆ Finset.Icc 1 N := fun q hq => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
        obtain ⟨hI, _, hhi, hd⟩ := mem_filter.mp hv
        have hlt : v < N := by exact_mod_cast (show (v : ℝ) < (N : ℝ) by linarith)
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hapos, (Nat.div_le_self ..).trans (Nat.sub_le ..)⟩
      have hsum2 : ∑ v ∈ Sv, ppMangK ((N - v) / a) ≤ 2 * Real.sqrt N * L := by
        rw [← sum_image hinj]
        exact (sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => ppMangK_nonneg _).trans (sum_ppMangK_le hN1)
      calc _ ≤ ∑ v ∈ Sv, L * (ppMangK v + ppMangK ((N - v) / a)) := sum_le_sum hterm
        _ = L * ((∑ v ∈ Sv, ppMangK v) + ∑ v ∈ Sv, ppMangK ((N - v) / a)) := by rw [← mul_sum, sum_add_distrib]
        _ ≤ L * (2 * Real.sqrt N * L + 2 * Real.sqrt N * L) := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hLpos.le
        _ = 4 * Real.sqrt N * L ^ 2 := by ring
    have hEsub : E ⊆ Finset.Icc 1 ⌊L ^ Dcap⌋₊ := fun a ha => mem_Icc.mpr ⟨(hEprops a ha).1, Nat.le_floor (hEprops a ha).2.2⟩
    have hEcard : (E.card : ℝ) ≤ L ^ Dcap :=
      (show (E.card : ℝ) ≤ (⌊L ^ Dcap⌋₊ : ℝ) by
        exact_mod_cast (card_le_card hEsub).trans (by simp [Nat.card_Icc])).trans (Nat.floor_le (by positivity))
    unfold finiteMang
    calc _ ≤ (E.card : ℝ) * (4 * Real.sqrt N * L ^ 2) := by
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hsingle
      _ ≤ L ^ Dcap * (4 * Real.sqrt N * L ^ 2) := mul_le_mul_of_nonneg_right hEcard (by positivity)
      _ = (4 * L ^ (Dcap + 3 + saveExp)) * Real.sqrt N * L ^ (-(saveExp + 1)) := by
          have heq : L ^ Dcap * L ^ (2 : ℕ) = L ^ (Dcap + 3 + saveExp) * L ^ (-(saveExp + 1)) := by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
            congr 1; push_cast; ring
          rw [show L ^ Dcap * (4 * Real.sqrt N * L ^ 2) = 4 * Real.sqrt N * (L ^ Dcap * L ^ 2) by ring, heq]; ring
      _ ≤ (Real.sqrt N * Real.sqrt N) * L ^ (-saveExp) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h4N (Real.sqrt_nonneg N))
            (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)) (by positivity) (by positivity)
      _ = N * L ^ (-saveExp) := by rw [Real.mul_self_sqrt hNnn]
  have hc := hcmp E he hEprops
  have hr := (abs_le.mp hremAbs).1
  have hmass : massWeight N E ≤ 4 * (Crem + 1) * L ^ (-saveExp) := by
    have : (1 / 4 : ℝ) * N * massWeight N E ≤ (Crem + 1) * N * L ^ (-saveExp) := by
      dsimp [cutZ] at hr; linarith only [hc, hmain, hr, hmang]
    nlinarith
  have hrec : ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ (4 * (Crem + 1) / (2 * C2)) * L ^ (-saveExp) := by
    have h1 := (reciprocal_mass N E).trans hmass
    rw [← le_div_iff₀' hC2p] at h1
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1
  apply hrec.trans
  calc (4 * (Crem + 1) / (2 * C2)) * L ^ (-saveExp)
      ≤ L ^ (gap / 8) * L ^ (-saveExp) := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hLpos.le _)
    _ = L ^ (-γ) := by rw [← Real.rpow_add hLpos]; congr 1; dsimp [saveExp]; ring

end

end GoldbachCor19
