import Main
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough069
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPrime073
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSpectral008

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Global079
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of GlobalShell, GlobalPrefix, GlobalCentered, GlobalFrozen, GlobalMainTerm.
section SourceGlobalShell

open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Global

noncomputable section

def ShellInput : Prop :=
  ∀ (a A : ℕ), 1 ≤ a → ∀ {η : ℝ}, 0 < η → η ≤ 1/10000 →
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → H/2 ≤ l → u ≤ H →
      ∀ (Q : ℝ) (lam : ℕ → ℝ), Q ≤ (H:ℝ)^(5/8-η) →
      Pascal.Prime.TriplyFactorable Q lam →
        |∑ q ∈ Pascal.Prime.sourceModuli a Q,
          lam q * Pascal.Prime.centeredOn a q (Ioc l u) vonMangoldt| ≤
          (H:ℝ)/Real.log H^A

def centered (a : ℕ) (Q : ℝ) (lam : ℕ → ℝ) (V : Finset ℕ) : ℝ :=
  ∑ q ∈ Pascal.Prime.sourceModuli a Q, lam q * Pascal.Prime.centeredOn a q V vonMangoldt

theorem centered_eq_kernel (a : ℕ) (Q : ℝ) (lam : ℕ → ℝ) (V : Finset ℕ) :
    centered a Q lam V =
      ∑ n ∈ V, vonMangoldt n *
        Pascal.Prime.weightedKernel a (Pascal.Prime.sourceModuli a Q) lam n := by
  unfold centered Pascal.Prime.centeredOn Pascal.Prime.weightedKernel
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem centered_ioc_add (a : ℕ) (Q : ℝ) (lam : ℕ → ℝ)
    {l m u : ℕ} (hlm : l ≤ m) (hmu : m ≤ u) :
    centered a Q lam (Ioc l u) = centered a Q lam (Ioc l m) + centered a Q lam (Ioc m u) := by
  simp only [centered_eq_kernel]
  rw [← sum_union]
  · congr 1
    ext n
    simp only [mem_union, mem_Ioc]
    omega
  · exact disjoint_left.mpr (fun _ hn hn' => (mem_Ioc.mp hn').1.not_ge (mem_Ioc.mp hn).2)

theorem centered_ioc_empty (a : ℕ) (Q : ℝ) (lam : ℕ → ℝ) {l u : ℕ} (h : u ≤ l) :
    centered a Q lam (Ioc l u) = 0 := by
  rw [centered_eq_kernel]
  apply sum_eq_zero
  intro _ hn
  exfalso
  exact (mem_Ioc.mp hn).1.not_ge ((mem_Ioc.mp hn).2.trans h)

set_option maxHeartbeats 1500000 in
theorem centered_of_dyadic_shells (a W Y : ℕ) (Q : ℝ) (lam : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hlocal : ∀ H : ℕ, W < H → H ≤ Y →
      |centered a Q lam (Ioc (max W (H/2)) H)| ≤ B * H) :
    |centered a Q lam (Ioc W Y)| ≤ 2 * B * Y := by
  suffices h : ∀ H ≤ Y, |centered a Q lam (Ioc W H)| ≤ 2 * B * H from h Y le_rfl
  intro H
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    intro hHY
    by_cases hcut : H ≤ W
    · rw [centered_ioc_empty _ _ _ hcut, abs_zero]
      positivity
    have hWH := lt_of_not_ge hcut
    have hH : 0 < H := (Nat.zero_le W).trans_lt hWH
    have hhalf : H/2 < H := Nat.div_lt_self hH (by decide)
    have hmax : max W (H/2) ≤ H := max_le hWH.le hhalf.le
    have hpre : |centered a Q lam (Ioc W (max W (H/2)))| ≤ 2*B*(H/2:ℕ) := by
      by_cases hd : H/2 ≤ W
      · rw [max_eq_left hd, centered_ioc_empty _ _ _ le_rfl, abs_zero]
        positivity
      · rw [max_eq_right (le_of_not_ge hd)]
        exact ih (H/2) hhalf (hhalf.le.trans hHY)
    have hhalf' : 2 * ((H/2:ℕ):ℝ) ≤ H := by
      exact_mod_cast Nat.mul_div_le H 2
    rw [centered_ioc_add a Q lam (le_max_left _ _) hmax]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2*B*(H/2:ℕ) + B*H := add_le_add hpre (hlocal H hWH hHY)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hhalf' hB]

theorem sourceModuli_subset {a Y : ℕ} {Q : ℝ} (hQ : Q ≤ Y) :
    Pascal.Prime.sourceModuli a Q ⊆ Icc 1 Y := by
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  exact mem_Icc.mpr ⟨h₁,h₂.trans (Nat.floor_le_of_le hQ)⟩

theorem power_absorb_eventually (C : ℝ) (A : ℕ) {e : ℝ} (he : e < 1) :
    ∀ᶠ x : ℝ in atTop, C * x ^ e ≤ x / Real.log x ^ A := by
  have ht := Pascal.Spectral.constant_mul_rpow_eventually C
    (show e < (e+1)/2 by linarith)
  have hlog := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (show 0 < (1-e)/2 by linarith)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (Real.exp 1), ht, hlog] with x hx hC hp
  have hx₀ := (Real.exp_pos 1).trans_le hx
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos _) hx
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log x) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _), one_mul] at hp
  apply (le_div_iff₀ (show 0 < Real.log x ^ A by positivity)).mpr
  calc
    _ ≤ x^((e+1)/2) * Real.log x ^ A := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ x^((e+1)/2) * x^((1-e)/2) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀, show (e+1)/2+(1-e)/2=1 by ring,Real.rpow_one]

theorem log_power_eventually (P : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ P ≤ x ^ η := by
  have h := (isLittleO_log_rpow_rpow_atTop (P:ℝ) hη).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with x hx hp
  simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _),one_mul] using hp

end

end Pascal.Global

end SourceGlobalShell

section SourceGlobalPrefix

open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open scoped Classical

namespace Pascal.Global

noncomputable section

private theorem kernel_abs_le_one (a q n : ℕ) (hq : 0 < q) :
    |hbKernel a q n| ≤ 1 := by
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht₀ := zero_lt_one.trans_le ht
  have hi : (q.totient:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  unfold hbKernel
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [inv_nonneg.mpr ht₀.le]

theorem finite_prefix_bound {a : ℕ} {Q X : ℝ} {lam : ℕ → ℝ}
    (htf : Pascal.Prime.TriplyFactorable Q lam) (hQ : Q ≤ X) (hX : 0 ≤ X) :
    |centered a Q lam (Ioc 0 a)| ≤ ((a:ℝ) * Real.log a) * X := by
  have hcard : ((Pascal.Prime.sourceModuli a Q).card:ℝ) ≤ X := by
    have hc := card_filter_le (p := fun q : ℕ => q.Coprime a) (Icc 1 ⌊Q⌋₊)
    have hf : (⌊Q⌋₊:ℝ) ≤ X := by
      by_cases hQ₀ : 0 ≤ Q
      · exact (Nat.floor_le hQ₀).trans hQ
      · have h : ⌊Q⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hQ₀)
        simpa only [h, Nat.cast_zero] using hX
    refine (Nat.cast_le.mpr hc).trans ?_
    simpa [Nat.card_Icc] using hf
  have hker (n : ℕ) : |Pascal.Prime.weightedKernel a (Pascal.Prime.sourceModuli a Q) lam n| ≤ X := by
    unfold Pascal.Prime.weightedKernel
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ q ∈ Pascal.Prime.sourceModuli a Q, (1:ℝ) := by
        apply sum_le_sum
        intro q hq
        have hq₀ : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
        rw [abs_mul]
        exact (mul_le_mul (htf.abs_le q hq₀) (kernel_abs_le_one a q n hq₀)
          (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
      _ ≤ _ := by simpa using hcard
  rw [centered_eq_kernel]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ Ioc 0 a, Real.log a * X := by
      apply sum_le_sum
      intro n hn
      have hΛ : vonMangoldt n ≤ Real.log a :=
        vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hn).1)
          (Nat.cast_le.mpr (mem_Ioc.mp hn).2))
      rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul hΛ (hker n) (abs_nonneg _) (Real.log_natCast_nonneg _)
    _ = _ := by simp [Nat.card_Ioc]; ring

def prefixLoss : ℕ := loss 0 0

def lowerCut (x : ℝ) (A : ℕ) : ℕ :=
  ⌊x / Real.log x ^ (2*(A+prefixLoss+3))⌋₊

set_option maxHeartbeats 1800000 in
theorem short_prefix_bound {a A : ℕ} {x Q : ℝ} {lam : ℕ → ℝ}
    (hx : 1 ≤ x) (hl : 1 ≤ Real.log x) (hY : 1 ≤ ⌊x⌋₊)
    (hQ : Q ≤ (⌊x⌋₊:ℝ)) (htf : Pascal.Prime.TriplyFactorable Q lam) :
    |centered a Q lam (Ioc a (lowerCut x A))| ≤
      (3*(2:ℝ)^prefixLoss) * x / Real.log x ^ (A+2) := by
  let ℓ := Real.log x
  let Y := ⌊x⌋₊
  let W := lowerCut x A
  let P := A+prefixLoss+3
  have hℓ := zero_lt_one.trans_le hl
  have hYx : (Y:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hW : (W:ℝ) ≤ x/ℓ^(2*P) := Nat.floor_le (by positivity)
  have hWY : W ≤ Y := Nat.floor_mono (div_le_self (by linarith) (one_le_pow₀ hl))
  have hcard : ((Ioc a W).card:ℝ) ≤ W := by
    rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le W a
  have hWmul : ((Ioc a W).card:ℝ) * Y ≤ (x/ℓ^P)^2 := by
    calc
      _ ≤ (x/ℓ^(2*P))*x := mul_le_mul (hcard.trans hW) hYx (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [mul_comm 2 P,pow_mul,div_pow]; ring
  have hroot := (Real.sqrt_le_left (by positivity : 0 ≤ x/ℓ^P)).mpr hWmul
  have hS : Ioc a W ⊆ Ioc a Y := Ioc_subset_Ioc_right hWY
  have ht : L Y ≤ 2*ℓ := by
    unfold L
    have hh := Real.log_le_log (show 0 < (Y:ℝ) by exact_mod_cast hY) hYx
    linarith
  have hLf : 0 ≤ L Y := by unfold L; linarith [Real.log_natCast_nonneg Y]
  have hh := Pascal.Prime.weightedKernel_sparse (a:=a) (V:=Ioc a W) (Q:=Pascal.Prime.sourceModuli a Q) (b:=0) hY hS
    (sourceModuli_subset hQ) (W:=ℓ) hℓ.le
    (fun q hq => htf.abs_le q (mem_Icc.mp (mem_filter.mp hq).1).1)
    (f:=fun n => vonMangoldt n) (fun n hn => by
      rw [abs_of_nonneg vonMangoldt_nonneg, pow_zero, mul_one]
      exact vonMangoldt_le_log.trans (Real.log_le_log
        (Nat.cast_pos.mpr ((Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1))
        ((Nat.cast_le.mpr ((mem_Ioc.mp hn).2.trans hWY)).trans hYx)))
  rw [centered_eq_kernel]
  apply (abs_sum_le_sum_abs _ _).trans (hh.trans ?_)
  calc
    _ ≤ 3*ℓ*(x/ℓ^P)*(2*ℓ)^prefixLoss := by
      change 3*ℓ*_*(L Y)^prefixLoss ≤ _
      gcongr
    _ = _ := by
      change 3*ℓ*(x/ℓ^P)*(2*ℓ)^prefixLoss = (3*(2:ℝ)^prefixLoss) * x / ℓ^(A+2)
      rw [mul_pow]
      have hP : P = (A+2) + (prefixLoss+1) := by dsimp [P]; omega
      rw [hP,pow_add ℓ (A+2),pow_succ ℓ prefixLoss]
      have he : ℓ ≠ 0 := hℓ.ne'
      generalize hu : ℓ^prefixLoss = u
      generalize hv : ℓ^(A+2) = v
      have hu₀ : u ≠ 0 := hu ▸ pow_ne_zero _ he
      have hv₀ : v ≠ 0 := hv ▸ pow_ne_zero _ he
      field_simp [he,hu₀,hv₀]

end

end Pascal.Global

end SourceGlobalPrefix

section SourceGlobalCentered

open Finset Filter ArithmeticFunction
open scoped Classical

namespace Pascal.Global

noncomputable section

def GlobalCentered : Prop :=
  ∀ (a A : ℕ) (ε : ℝ), 1 ≤ a → 0 < ε →
    ∀ᶠ x : ℝ in atTop, ∀ (Q : ℝ) (lam : ℕ → ℝ),
      Q ≤ x ^ (5/8-ε) → Pascal.Prime.TriplyFactorable Q lam →
      |∑ q ∈ Pascal.Prime.sourceModuli a Q,
        lam q * Pascal.Prime.centeredOn a q (Icc 1 ⌊x⌋₊) vonMangoldt| ≤
        x / Real.log x ^ A

private theorem abs_add_three_le (u v w : ℝ) :
    |u+(v+w)| ≤ |u|+|v|+|w| := by
  rw [add_assoc |u| |v| |w|]
  exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)

set_option maxHeartbeats 3600000 in
theorem global_centered_of_shell (hshell : ShellInput) : GlobalCentered := by
  intro a A ε ha hε
  let η := min (ε/4) (1/10000 : ℝ)
  let P := 2*(A+prefixLoss+3)
  let K : ℝ := 1+3*2^prefixLoss+2^(A+2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η ≤ 1/10000 := min_le_right _ _
  have hηε : η ≤ ε/4 := min_le_left _ _
  have hη₀ : 0 ≤ 5/8-η := by linarith
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hshell a (A+1) ha hη hη₁)
  filter_upwards [eventually_ge_atTop (Real.exp 2), eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop K,
    (tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).eventually_ge_atTop (max (a:ℝ) N₀ + 1),
    (tendsto_rpow_atTop (by norm_num : 0 < (3/8:ℝ))).eventually_ge_atTop 2,
    log_power_eventually P hη,
    power_absorb_eventually ((a:ℝ)*Real.log a) (A+1) (by norm_num : (5/8:ℝ)<1)]
    with x hxa hx hKlog hx₀ hx₂ hp hfinite
  intro Q lam hQ htf
  let ℓ := Real.log x
  let Y := ⌊x⌋₊
  let W := lowerCut x A
  have hx₁ : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hl : 1 ≤ ℓ := by
    have hh := Real.log_le_log (Real.exp_pos 2) hxa
    rw [Real.log_exp] at hh
    change 1 ≤ Real.log x
    linarith
  have hl₀ := zero_lt_one.trans_le hl
  have hY : 1 ≤ Y := Nat.le_floor (by simpa using hx₁)
  have hYx : (Y:ℝ) ≤ x := Nat.floor_le (by positivity)
  have hY₂ : x/2 ≤ (Y:ℝ) := by
    have h := Nat.lt_floor_add_one x
    change x < (Y:ℝ) + 1 at h
    linarith
  have hQY : Q ≤ (Y:ℝ) := by
    refine (hQ.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : 5/8-ε ≤ (5/8:ℝ)))).trans ?_
    apply le_trans _ hY₂
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact (mul_le_mul_of_nonneg_left hx₂ (Real.rpow_nonneg hxp.le (5/8))).trans_eq
      (by rw [← Real.rpow_add hxp]; norm_num)
  have hW₁ : x ^ (1-η) ≤ x/ℓ^P := by
    rw [Real.rpow_sub hxp,Real.rpow_one]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp
  have hW₂ : x ^ (1/2:ℝ) ≤ x/ℓ^P :=
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : 1/2 ≤ 1-η)).trans hW₁
  have haW : a ≤ W := by
    apply Nat.le_floor
    exact ((le_max_left (a:ℝ) (N₀:ℝ)).trans
      ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans hx₀)).trans hW₂
  have hWY : W ≤ Y := Nat.floor_mono (div_le_self (by linarith) (one_le_pow₀ hl))
  have hnear : |centered a Q lam (Ioc W Y)| ≤ (2:ℝ)^(A+2)*x/ℓ^(A+1) := by
    let B := (2:ℝ)^(A+1)/ℓ^(A+1)
    have hB : 0 ≤ B := by positivity
    have hlocal (H : ℕ) (hWH : W < H) (hHY : H ≤ Y) :
        |centered a Q lam (Ioc (max W (H/2)) H)| ≤ B*H := by
      have h : x/ℓ^P < (H:ℝ) := (Nat.floor_lt (by positivity)).mp hWH
      have hH : N₀ ≤ H := by
        have hh : (N₀:ℝ) ≤ x^(1/2:ℝ) := (le_max_right (a:ℝ) (N₀:ℝ)).trans
          ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans hx₀)
        exact_mod_cast (hh.trans (hW₂.trans h.le))
      have hpow : x^(1-η) ≤ (H:ℝ) := hW₁.trans h.le
      have hQH : Q ≤ (H:ℝ)^(5/8-η) :=
        (hQ.trans (Real.rpow_le_rpow_of_exponent_le hx₁
          (show 5/8-ε ≤ (1-η)*(5/8-η) by nlinarith [sq_nonneg η]))).trans
          (by rw [Real.rpow_mul hxp.le]; exact Real.rpow_le_rpow (by positivity) hpow hη₀)
      have hlog : ℓ/2 ≤ Real.log H := by
        have hh := Real.log_le_log (Real.rpow_pos_of_pos hxp _) hpow
        rw [Real.log_rpow hxp] at hh
        have hη' : 0 ≤ 1/2-η := by linarith
        nlinarith only [hh, mul_nonneg hη' hl₀.le]
      have hlH : 0 < Real.log H := (by positivity : 0 < ℓ/2).trans_le hlog
      have hs := hN₀ H hH (max W (H/2)) H (haW.trans (le_max_left _ _))
        (le_max_right _ _) le_rfl Q lam hQH htf
      refine hs.trans ?_
      calc
        _ ≤ (H:ℝ)/(ℓ/2)^(A+1) := div_le_div_of_nonneg_left (by positivity)
          (by positivity) (pow_le_pow_left₀ (by positivity) hlog _)
        _ = _ := by dsimp [B]; rw [div_pow, div_div_eq_mul_div]; ring
    calc
      _ ≤ 2*B*Y := centered_of_dyadic_shells a W Y Q lam hB hlocal
      _ ≤ 2*B*x := mul_le_mul_of_nonneg_left hYx (by positivity)
      _ = _ := by dsimp [B]; rw [pow_succ (2:ℝ) (A+1)]; ring
  have hQx : Q ≤ x^(5/8:ℝ) := hQ.trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith))
  have hhead : |centered a Q lam (Ioc 0 a)| ≤ x/ℓ^(A+1) :=
    (finite_prefix_bound htf hQx (Real.rpow_nonneg hxp.le _)).trans hfinite
  have hshort : |centered a Q lam (Ioc a W)| ≤ (3*(2:ℝ)^prefixLoss)*x/ℓ^(A+1) := by
    refine (short_prefix_bound hx₁ hl hY hQY htf).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by omega))
  change |centered a Q lam (Icc 1 Y)| ≤ _
  have hI : Icc 1 Y = Ioc 0 Y := by ext n; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [hI,centered_ioc_add a Q lam (Nat.zero_le a) (haW.trans hWY),
    centered_ioc_add a Q lam haW hWY]
  calc
    _ ≤ |centered a Q lam (Ioc 0 a)| + |centered a Q lam (Ioc a W)| +
        |centered a Q lam (Ioc W Y)| := abs_add_three_le _ _ _
    _ ≤ x/ℓ^(A+1) + (3*(2:ℝ)^prefixLoss)*x/ℓ^(A+1) + (2:ℝ)^(A+2)*x/ℓ^(A+1) :=
      (add_le_add) (add_le_add hhead hshort) hnear
    _ = K * x / ℓ^(A+1) := by
      rw [← add_div, ← add_div]
      congr 1
      change x + (3*(2:ℝ)^prefixLoss)*x + (2:ℝ)^(A+2)*x = _
      dsimp only [K]
      ring
    _ ≤ x / ℓ^A := by
      rw [pow_succ ℓ A]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h : K ≤ ℓ := hKlog
      have hx' := mul_le_mul_of_nonneg_right h (show 0 ≤ x*ℓ^A by positivity)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hx'

end

end Pascal.Global

end SourceGlobalCentered

section SourceGlobalFrozen

open Finset Filter ArithmeticFunction
open scoped Classical

namespace Pascal.Global

noncomputable section

def FinalNatural : Prop :=
  ∀ (a A : ℕ) (ε : ℝ), 1 ≤ a → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp 2 ≤ x →
      ∀ (Q : ℝ) (lam : ℕ → ℝ), Q ≤ x ^ (5/8-ε) → Pascal.Prime.TriplyFactorable Q lam →
        |∑ d ∈ Pascal.Prime.sourceModuli a Q, lam d *
          ((∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % d = a % d), vonMangoldt n) -
            x/(d.totient:ℝ))| ≤ C*x/Real.log x^A

def FrozenStatement : Prop :=
  (letI := Classical.propDecidable; ∀ (a : ℕ) (ε A : ℝ), 1 ≤ a → 0 < ε → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), Real.exp 2 ≤ x → let Q : ℝ := x ^ ((5 : ℝ) / 8 - ε); ∀ (lam : ℕ → ℝ), (∀ d : ℕ, (d = 0 ∨ Q < (d : ℝ)) → lam d = 0) → (∀ (R S T : ℝ), 1 ≤ R → 1 ≤ S → 1 ≤ T → R * S * T = Q → ∃ (α β γ : ℕ → ℝ), (∀ n : ℕ, |α n| ≤ 1 ∧ (n = 0 ∨ R < (n : ℝ) → α n = 0)) ∧ (∀ n : ℕ, |β n| ≤ 1 ∧ (n = 0 ∨ S < (n : ℝ) → β n = 0)) ∧ (∀ n : ℕ, |γ n| ≤ 1 ∧ (n = 0 ∨ T < (n : ℝ) → γ n = 0)) ∧ (∀ d : ℕ, 1 ≤ d → lam d = ∑ r ∈ d.divisors, ∑ s ∈ (d / r).divisors, α r * β s * γ (d / r / s))) → |∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Nat.Coprime d a), lam d * ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % d = a % d), ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ))| ≤ C * x / (Real.log x) ^ A)

theorem frozen_of_final_natural (h : FinalNatural) : FrozenStatement := by
  classical
  unfold FrozenStatement
  intro a ε A ha hε hA
  obtain ⟨C,hC,hfinal⟩ := h a ⌈A⌉₊ ε ha hε
  refine ⟨C,hC, ?_⟩
  intro x hx Q lam hsupport hfactor
  have hx₀ : 0 < x := (Real.exp_pos 2).trans_le hx
  have hl : 1 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos 2) hx
    rw [Real.log_exp] at hh
    linarith
  have hp : Real.log x ^ A ≤ Real.log x ^ (⌈A⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil A)
  have hbound := hfinal x hx Q lam le_rfl ⟨hsupport,hfactor⟩
  convert hbound.trans (div_le_div_of_nonneg_left
    (mul_nonneg hC.le hx₀.le) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) A) hp) using 1
  congr 1
  apply Finset.sum_congr
  · ext d
    simp only [Pascal.Prime.sourceModuli, Finset.mem_filter]
  · intro d _
    congr 2
    apply Finset.sum_congr
    · ext n
      simp only [Finset.mem_filter]
    · intros
      rfl

end

end Pascal.Global

end SourceGlobalFrozen

section SourceGlobalMainTerm

namespace Pascal.Global

noncomputable section
open Finset Filter ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical

private theorem icc_eq_ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

private theorem psi_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x-x| ≤ C*Real.sqrt x*(Real.log x)^2+1 := by
  obtain ⟨C,hC,hPNT⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨4*C, by positivity, fun x hx => ?_⟩
  let N := ⌊x⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by simpa using hx)
  have hNx : (N:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNx' : x < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hN0 : (0:ℝ) < N := by positivity
  have hNx0 : (0:ℝ) ≤ x-(N:ℝ) := by linarith
  have h := hPNT 1 1 N (by decide) (by decide) hN
  simp only [Nat.mod_one, filter_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h
  have hψ : Chebyshev.psi x = ∑ k ∈ range (N+1), vonMangoldt k := by
    change (∑ n ∈ Ioc 0 N, vonMangoldt n) = _
    have hS : range (N+1) = insert 0 (Ioc 0 N) := by
      ext k
      simp only [mem_range, mem_insert, mem_Ioc]
      omega
    rw [hS, sum_insert (by simp)]
    simp
  have hlog0 : 0 ≤ Real.log (2*(N:ℝ)) := by
    apply Real.log_nonneg
    have hR : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hl : Real.log (2*(N:ℝ)) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hx, Real.log_le_log hN0 hNx]
  calc
    _ ≤ |Chebyshev.psi x-(N:ℝ)|+|(N:ℝ)-x| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (Chebyshev.psi x-(N:ℝ)) ((N:ℝ)-x)
    _ ≤ C*Real.sqrt N*(Real.log (2*(N:ℝ)))^2+1 := by
      rw [hψ, abs_sub_comm (N:ℝ) x, abs_of_nonneg hNx0]
      exact add_le_add h (by linarith)
    _ ≤ _ := by
      have hprod := mul_le_mul (Real.sqrt_le_sqrt hNx) (pow_le_pow_left₀ hlog0 hl 2)
        (sq_nonneg _) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hprod hC.le
      linarith only [hh, show C* (Real.sqrt x*(2*Real.log x)^2) =
        4*C*Real.sqrt x*(Real.log x)^2 by ring]

private theorem discarded_primes {N q : ℕ} (hq : 0 < q) :
    ∑ n ∈ ((Icc 1 N).filter (fun n => ¬ n.Coprime q)).filter Nat.Prime, vonMangoldt n ≤
      Real.log (q:ℝ) := by
  let P := ((Icc 1 N).filter (fun n => ¬ n.Coprime q)).filter Nat.Prime
  have hsub : P ⊆ q.primeFactors := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    have hd := hp.coprime_iff_not_dvd.not.mp (mem_filter.mp hi).2
    exact Nat.mem_primeFactors.mpr ⟨hp, not_not.mp hd, hq.ne'⟩
  have hp (n : ℕ) (hn : n ∈ q.primeFactors) : 0 < (n:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hn).pos
  have he : (∏ n ∈ q.primeFactors, (n:ℝ)) ≤ q := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hq q.prod_primeFactors_dvd)
  calc
    _ = ∑ n ∈ P, Real.log (n:ℝ) :=
      sum_congr rfl fun n hn => vonMangoldt_apply_prime (mem_filter.mp hn).2
    _ ≤ ∑ n ∈ q.primeFactors, Real.log (n:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => Real.log_natCast_nonneg n)
    _ = Real.log (∏ n ∈ q.primeFactors, (n:ℝ)) :=
      (Real.log_prod fun n hn => (hp n hn).ne').symm
    _ ≤ _ := Real.log_le_log (prod_pos hp) he

private theorem discarded_mass {x : ℝ} (hx : 1 ≤ x) (q : ℕ) (hq : 0 < q)
    (hqx : (q:ℝ) ≤ x) :
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Coprime q), vonMangoldt n) ≤
      2*Real.sqrt x*Real.log x+Real.log x := by
  let S := (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Coprime q)
  have hS := sum_filter_add_sum_filter_not S Nat.Prime (fun n => vonMangoldt n)
  rw [← hS]
  have h₁ := discarded_primes (N := ⌊x⌋₊) hq
  have h₂ := Chebyshev.psi_sub_theta_le hx
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at h₂
  have hsub : S.filter (fun n => ¬n.Prime) ⊆ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime) := by
    rw [← icc_eq_ioc]
    exact filter_subset_filter _ (filter_subset _ _)
  have hN := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n => vonMangoldt n) (fun _ _ _ => vonMangoldt_nonneg)
  have hqL := Real.log_le_log (Nat.cast_pos.mpr hq) hqx
  linarith only [h₁,h₂,hN,hqL]

private theorem psi_coprime_gap {x C : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ Real.log x)
    (hψ : |Chebyshev.psi x-x| ≤ C*Real.sqrt x*(Real.log x)^2+1)
    (q : ℕ) (hq : 0 < q) (hqx : (q:ℝ) ≤ x) :
    |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Coprime q), vonMangoldt n)-x| ≤
      (C+4)*Real.sqrt x*(Real.log x)^2 := by
  let B := ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Coprime q), vonMangoldt n
  have h B₀ : B₀ = (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Coprime q), vonMangoldt n) →
      B₀+B = Chebyshev.psi x := by
    intro he
    rw [he, Chebyshev.psi, ← icc_eq_ioc]
    exact sum_filter_add_sum_filter_not _ _ _
  have hEq := h _ rfl
  have hB : 0 ≤ B := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hgap := discarded_mass hx q hq hqx
  have hr : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hl2 : Real.log x ≤ Real.log x^2 := by
    simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ Real.log x)
  have hp1 : 1 ≤ Real.sqrt x * Real.log x^2 :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hl)
  have hp2 : Real.log x ≤ Real.sqrt x * Real.log x^2 :=
    hl2.trans (le_mul_of_one_le_left (sq_nonneg _) hr)
  have hp3 := mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg x)
  rw [show (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Coprime q), vonMangoldt n) - x =
    (Chebyshev.psi x-x)-B by linarith only [hEq]]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg hB]
    change _ + B ≤ _
    linarith only [hψ, hgap, hp1, hp2, hp3])

private def progressionSum (a : ℕ) (x Q : ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Pascal.Prime.sourceModuli a Q, lam d *
    ((∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % d = a % d), vonMangoldt n)-x/(d.totient:ℝ))

private theorem mass_replacement (a d : ℕ) (x : ℝ) :
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % d = a % d), vonMangoldt n) -
      x/(d.totient:ℝ) =
      Pascal.Prime.centeredOn a d (Icc 1 ⌊x⌋₊) vonMangoldt +
      ((∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Coprime d), vonMangoldt n)-x) /
        (d.totient:ℝ) := by
  unfold Pascal.Prime.centeredOn hbKernel
  simp only [sum_filter, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    div_eq_mul_inv]
  have h (n : ℕ) :
      (if n.Coprime d then vonMangoldt n * (d.totient:ℝ)⁻¹ else 0) =
        (if n.Coprime d then vonMangoldt n else 0)*(d.totient:ℝ)⁻¹ := by
    split_ifs <;> simp
  simp_rw [h, ← sum_mul]
  ring

private theorem totient_average {x Q : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (hQ : Q ≤ x) (a : ℕ) :
    (∑ q ∈ Pascal.Prime.sourceModuli a Q, (1:ℝ)/q.totient) ≤ 4*(Real.log x)^2 := by
  have hs' : Pascal.Prime.sourceModuli a Q ⊆ Ioc 0 ⌊x⌋₊ := by
    rw [← icc_eq_ioc]
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨h1, h2.trans (Nat.floor_mono hQ)⟩
  have hAvg := sum_fouvryTau_div_totient_le_real 1 hx
  have hl (hl' : 1 ≤ Real.log x) :
      (1+Real.log x)^2 ≤ 4*(Real.log x)^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log x)
      (show 1+Real.log x ≤ 2*Real.log x by linarith) 2
    linarith only [h]
  have hfirst :
      (∑ q ∈ Pascal.Prime.sourceModuli a Q, (1:ℝ)/q.totient) ≤ (1+Real.log x)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => by positivity)).trans ?_
    calc
      _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, (fouvryTau 1 d : ℝ)/d.totient := by
        refine sum_congr rfl fun d hd => ?_
        rw [fouvryTau_order_one (by have := (mem_Ioc.mp hd).1; omega), Nat.cast_one]
      _ ≤ _ := by simpa only [Nat.mul_one] using hAvg
  exact hfirst.trans (hl hlog)

private theorem correction_bound (a : ℕ) {C x Q : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ Real.log x)
    (hQ : Q ≤ x) (hC : 0 ≤ C)
    (hψ : |Chebyshev.psi x-x| ≤ C*Real.sqrt x*(Real.log x)^2+1)
    {lam : ℕ → ℝ} (htf : Pascal.Prime.TriplyFactorable Q lam) :
    |progressionSum a x Q lam -
      ∑ d ∈ Pascal.Prime.sourceModuli a Q,
        lam d * Pascal.Prime.centeredOn a d (Icc 1 ⌊x⌋₊) vonMangoldt| ≤
        4*(C+4)*Real.sqrt x*(Real.log x)^4 := by
  let c := (C+4)*Real.sqrt x*(Real.log x)^2
  have he :
      progressionSum a x Q lam -
        ∑ d ∈ Pascal.Prime.sourceModuli a Q,
          lam d * Pascal.Prime.centeredOn a d (Icc 1 ⌊x⌋₊) vonMangoldt =
      ∑ d ∈ Pascal.Prime.sourceModuli a Q, lam d *
        ((∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Coprime d), vonMangoldt n)-x) /
          (d.totient:ℝ) := by
    unfold progressionSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [mass_replacement]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Pascal.Prime.sourceModuli a Q, c*(1/(d.totient:ℝ)) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have hD : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
      have hdX : (d:ℝ) ≤ x := (Nat.le_floor_iff (show 0 ≤ x by linarith)).mp
        (hd2.trans (Nat.floor_mono hQ))
      rw [abs_div, abs_mul, abs_of_nonneg hD.le, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (htf.abs_le d hd1)
        (abs_nonneg _)).trans (by simpa only [one_mul] using psi_coprime_gap hx hl hψ d hd1 hdX))
        hD.le
    _ ≤ c*(4*(Real.log x)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (totient_average hx hl hQ a) (by unfold c; positivity)
    _ = _ := by unfold c; ring

private theorem q_le_x {ε x Q : ℝ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hQ : Q ≤ x^(5/8-ε)) : Q ≤ x := by
  exact (hQ.trans (Real.rpow_le_rpow_of_exponent_le hx
    (show 5/8-ε ≤ 1 by linarith))).trans_eq (Real.rpow_one _)

private theorem progressionSum_crude (a : ℕ) {x Q : ℝ} (hx : 1 ≤ x) (hQ : Q ≤ x)
    {lam : ℕ → ℝ} (htf : Pascal.Prime.TriplyFactorable Q lam) :
    |progressionSum a x Q lam| ≤ x^2*(1+Real.log x) := by
  have hC : ((Pascal.Prime.sourceModuli a Q).card:ℝ) ≤ x := by
    have hS : Pascal.Prime.sourceModuli a Q ⊆ Icc 1 ⌊x⌋₊ := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨h₁,h₂.trans (Nat.floor_mono hQ)⟩
    have hh := card_le_card hS
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hh
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))
  unfold progressionSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Pascal.Prime.sourceModuli a Q, x*(1+Real.log x) := by
      refine sum_le_sum fun d hd => ?_
      have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (htf.abs_le d hd1) (abs_nonneg _)).trans ?_
      rw [one_mul]
      apply (abs_sub _ _).trans
      have hD : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
      have ht0 : 0 < (d.totient:ℝ) := by linarith
      have hpos : 0 ≤ x/(d.totient:ℝ) := div_nonneg (by linarith) ht0.le
      have hdiv : x/(d.totient:ℝ) ≤ x :=
        (div_le_iff₀ ht0).mpr (le_mul_of_one_le_right (by linarith) hD)
      rw [abs_of_nonneg hpos, abs_of_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg))]
      have hl := Real.log_nonneg hx
      have hsum : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % d = a % d), vonMangoldt n ≤
          x*Real.log x := by
        let V := (Icc 1 ⌊x⌋₊).filter (fun n => n % d = a % d)
        have hCard : (V.card:ℝ) ≤ x := by
          have hv := card_filter_le (s := Icc 1 ⌊x⌋₊) (fun n => n % d = a % d)
          simp only [Nat.card_Icc, Nat.add_sub_cancel] at hv
          exact (Nat.cast_le.mpr hv).trans (Nat.floor_le (by linarith))
        change (∑ n ∈ V, vonMangoldt n) ≤ _
        calc
          _ ≤ ∑ _n ∈ V, Real.log x := by
            refine sum_le_sum fun n hn => vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
            · exact Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
            · exact (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le (by linarith))
          _ = (V.card:ℝ)*Real.log x := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hCard hl
      linarith only [hdiv, hsum]
    _ = ((Pascal.Prime.sourceModuli a Q).card:ℝ)*(x*(1+Real.log x)) := by simp
    _ ≤ x*(x*(1+Real.log x)) :=
      mul_le_mul_of_nonneg_right hC (mul_nonneg (by linarith) (by linarith [Real.log_nonneg hx]))
    _ = _ := by ring

theorem final_natural_of_centered (h : GlobalCentered) : FinalNatural := by
  intro a A ε ha hε
  obtain ⟨C,hC,hPNT⟩ := psi_grh
  have hlarge : ∀ᶠ x : ℝ in atTop, ∀ Q lam,
      Q ≤ x^(5/8-ε) → Pascal.Prime.TriplyFactorable Q lam →
      |progressionSum a x Q lam| ≤ (1+4*(C+4))*x/Real.log x^A := by
    filter_upwards [h a A ε ha hε, eventually_ge_atTop (Real.exp 2),
      log_power_eventually (A+4) (show (0:ℝ) < 1/2 by norm_num)] with x hcen hx hlog
    intro Q lam hQ htf
    have hx2 : (2:ℝ) ≤ x := by
      have hh := Real.add_one_le_exp (2:ℝ)
      linarith
    have hx1 : 1 ≤ x := by linarith
    have hlog1 : 1 ≤ Real.log x := by
      have hh := Real.log_le_log (Real.exp_pos 2) hx
      rw [Real.log_exp] at hh
      linarith
    have hcorr := correction_bound a hx1 hlog1 (q_le_x hx1 hε hQ) hC.le (hPNT x hx2) htf
    have hEst : Real.sqrt x*(Real.log x)^4 ≤ x/Real.log x^A := by
      rw [← Real.sqrt_eq_rpow] at hlog
      apply (le_div_iff₀ (by linarith [one_le_pow₀ hlog1 (n := A)])).mpr
      rw [mul_assoc, ← pow_add, Nat.add_comm 4 A]
      exact (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)).trans_eq
        (by rw [← sq, Real.sq_sqrt (by linarith)])
    let Y := ∑ d ∈ Pascal.Prime.sourceModuli a Q,
      lam d * Pascal.Prime.centeredOn a d (Icc 1 ⌊x⌋₊) vonMangoldt
    have ht : |progressionSum a x Q lam| ≤ |progressionSum a x Q lam-Y| + |Y| := by
      simpa only [sub_add_cancel] using abs_add_le (progressionSum a x Q lam-Y) Y
    calc
      _ ≤ |progressionSum a x Q lam-Y|+|Y| := ht
      _ ≤ 4*(C+4)*(Real.sqrt x*(Real.log x)^4)+x/(Real.log x)^A := by
        apply add_le_add _ (hcen Q lam hQ htf)
        exact hcorr.trans_eq (by ring)
      _ ≤ 4*(C+4)*(x/(Real.log x)^A)+x/(Real.log x)^A := by gcongr
      _ = _ := by ring
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hlarge
  let T := max (Real.exp 2) x₀
  have hT : Real.exp 2 ≤ T := le_max_left _ _
  have hT0 : 0 < T := (Real.exp_pos 2).trans_le hT
  have hLT : 0 < Real.log T := by
    have hh := Real.log_le_log (Real.exp_pos 2) hT
    rw [Real.log_exp] at hh
    linarith
  let D := T*(1+Real.log T)*Real.log T^A
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨max (1+4*(C+4)) D, by linarith [le_max_right (1+4*(C+4)) D], ?_⟩
  intro x hx Q lam hQ htf
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (2:ℝ)]
  have hx0' : 0 < x := (Real.exp_pos 2).trans_le hx
  have hl : 0 < Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hx
    rw [Real.log_exp] at h
    linarith
  change |progressionSum a x Q lam| ≤ _
  by_cases hTx : T ≤ x
  · refine (hx₀ x ((le_max_right _ _).trans hTx) Q lam hQ htf).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0'.le) (by positivity)
  · have hxT := (le_of_not_ge hTx : x ≤ T)
    have hLog := Real.log_le_log hx0' hxT
    refine (progressionSum_crude a hx1 (q_le_x hx1 hε hQ) htf).trans ?_
    apply (le_div_iff₀ (show 0 < Real.log x^A by positivity)).mpr
    have hprod : x*(1+Real.log x)*Real.log x^A ≤ D := by
      unfold D
      gcongr
    have hh := mul_le_mul_of_nonneg_left (hprod.trans (le_max_right (1+4*(C+4)) D)) hx0'.le
    linarith only [hh]

end

end Pascal.Global

end SourceGlobalMainTerm
