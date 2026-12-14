import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.PolynomialFourierTransference
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterWeight
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterDivisorMoment
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterFourier

/-!
Major-arc and minor-arc Fourier uniformity `‖F (clusterNu - 1) r‖ ≤ ε_dec`, together with the
interval prime-cluster lower bound and unrestricted `wFull` upper bound at scale
`R = floor(M ^ (1 / 1000))`.
-/

namespace MatomakiShao2017

open Finset BigOperators Real TZPS MaynardExpCluster PrimeLocalCompatibleColors

noncomputable section

/-- Normalized cluster-weighted prime indicator on `ZMod M`. -/
def clusterNu (K D b : ℕ) (B τ : ℝ) (M : ℕ) (j : Fin K) (x : ZMod M) : ℝ :=
  let W := TZPS.primorial D
  let R := Nat.floor ((M : ℝ) ^ (1 / 1000 : ℝ))
  let y := yMaynard W B τ R
  let lam := lambdaOfY K R W y
  let n := W * (x.val + j.val) + b
  if n.Prime ∧ R < n then
    ((W.totient : ℝ) / (W : ℝ)) * Real.log (n : ℝ) * (wExcl K R W b lam j x.val / Q2 R W j lam)
  else 0

lemma coprime_of_modEq_mm {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : Nat.Coprime b m) :
    Nat.Coprime a m := by
  have h1 : Nat.gcd a m = Nat.gcd (Nat.mod a m) m := by rw [Nat.gcd_comm a m]; exact Nat.gcd_rec m a
  have h2 : Nat.gcd b m = Nat.gcd (Nat.mod b m) m := by rw [Nat.gcd_comm b m]; exact Nat.gcd_rec m b
  rw [Nat.Coprime, h1, show Nat.mod a m = Nat.mod b m from h, ← h2]
  exact hb

/-- Dirichlet's approximation theorem with coprime fraction `(a, q)`. -/
lemma dirichlet_approx (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ IsCoprime a (q : ℤ) ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((k.val : ℝ) * α)),
      (Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _))).mpr
        ((mul_lt_mul_of_pos_left (Int.fract_lt_one _) hQpos).trans_eq (mul_one _))⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hbeq.symm (by have : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h); omega)
  set q0 : ℕ := k₂.val - k₁.val
  set a0 : ℤ := Int.floor ((k₂.val : ℝ) * α) - Int.floor ((k₁.val : ℝ) * α)
  have hq0_pos : 1 ≤ q0 := by omega
  have hq0_le : q0 ≤ Q := by omega
  have hf_eq : Nat.floor ((Q : ℝ) * Int.fract ((k₁.val : ℝ) * α)) =
      Nat.floor ((Q : ℝ) * Int.fract ((k₂.val : ℝ) * α)) := congrArg Fin.val hbeq
  have hb1 := Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg ((k₁.val : ℝ) * α)))
  have hb1' := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((k₁.val : ℝ) * α))
  have hb2 := Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg ((k₂.val : ℝ) * α)))
  have hb2' := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((k₂.val : ℝ) * α))
  rw [← hf_eq] at hb2 hb2'
  have hdiff_q : (Q : ℝ) * |Int.fract ((k₂.val : ℝ) * α) - Int.fract ((k₁.val : ℝ) * α)| ≤ 1 := by
    rw [← abs_of_pos hQpos, ← abs_mul, mul_sub, abs_le]; constructor <;> linarith
  have hdiff_eq : (q0 : ℝ) * α - (a0 : ℝ) = Int.fract ((k₂.val : ℝ) * α) - Int.fract ((k₁.val : ℝ) * α) := by
    simp only [q0, a0, Int.fract, Nat.cast_sub hlt.le, Int.cast_sub]; ring
  have hraw : |(q0 : ℝ) * α - (a0 : ℝ)| ≤ 1 / (Q : ℝ) := by rw [hdiff_eq, le_div_iff₀ hQpos]; linarith
  set g : ℕ := Nat.gcd a0.natAbs q0
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hq0_pos
  have hgq : g ∣ q0 := Nat.gcd_dvd_right _ _
  have hga : (g : ℤ) ∣ a0 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  set q : ℕ := q0 / g
  set a : ℤ := a0 / (g : ℤ)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq0_pos hgq) hg_pos
  have hq_le : q ≤ Q := (Nat.div_le_self _ _).trans hq0_le
  have hcop_nat : Nat.Coprime a.natAbs q := by
    have hm := congrArg Int.natAbs (Int.ediv_mul_cancel hga)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hm
    rw [show a.natAbs = a0.natAbs / g from Nat.eq_div_of_mul_eq_left (by omega) hm]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hratio : (a0 : ℝ) / (q0 : ℝ) = (a : ℝ) / (q : ℝ) := by
    have h1 : (a0 : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast (Int.ediv_mul_cancel hga).symm
    have h2 : (q0 : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast (Nat.div_mul_cancel hgq).symm
    rw [h1, h2]; field_simp [show (g : ℝ) ≠ 0 by positivity]
  have hq0r : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0_pos
  have hbound : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q0 : ℝ) * (Q : ℝ)) := by
    rw [← hratio, show α - (a0 : ℝ) / (q0 : ℝ) = ((q0 : ℝ) * α - (a0 : ℝ)) / (q0 : ℝ) by field_simp [hq0r.ne'],
      abs_div, abs_of_pos hq0r, div_le_iff₀ hq0r]
    exact hraw.trans_eq (by field_simp [hq0r.ne', hQpos.ne'])
  refine ⟨a, q, hq_pos, hq_le, Int.isCoprime_iff_nat_coprime.mpr hcop_nat,
    hbound.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self q0 g) hQpos.le))⟩

lemma sum_vonMangoldt_nonprime_Icc {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => n.Prime)
    ArithmeticFunction.vonMangoldt
  have hio : Finset.Ioc 0 X = Finset.Icc 1 X := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hpsi : Chebyshev.psi (X : ℝ) = ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
    simp [Chebyshev.psi, hio]
  have htheta : Chebyshev.theta (X : ℝ) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Prime), ArithmeticFunction.vonMangoldt n := by
    simp only [Chebyshev.theta, Nat.floor_natCast, hio]
    exact Finset.sum_congr rfl fun n hn => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2).symm
  linarith [Chebyshev.psi_sub_theta_le (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))]

lemma norm_sum_vonMangoldt_noncoprime {W q' a' X : ℕ}
    (hX : 2 ≤ X) (hnc : ¬ Nat.Coprime a' (W * q')) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖∑ n ∈ (Finset.range (X + 1)).filter (fun n => Nat.mod n (W * q') = a'),
      (ArithmeticFunction.vonMangoldt n : ℂ) * w n‖ ≤
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
  set p := (Nat.gcd a' (W * q')).minFac
  have hp : p.Prime := Nat.minFac_prime hnc
  have hpa : p ∣ a' := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ W * q' := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  let S := ((Finset.range (X + 1)).filter (fun n => Nat.mod n (W * q') = a')).filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsub : S ⊆ (Finset.range (Nat.log 2 X + 1)).image (fun k => p ^ k) := by
    intro n hn
    have hn1 := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    have hnz := (Finset.mem_filter.mp hn).2
    have hpn : p ∣ n := by
      have hdiv := (Nat.mod_add_div n (W * q')).symm
      have hm : Nat.mod n (W * q') = a' := hn1.2
      have hm' : n % (W * q') = a' := hm
      rw [show n = a' + W * q' * (n / (W * q')) from by simpa [← hm'] using hdiv]
      exact dvd_add hpa (hpm.trans (dvd_mul_right _ _))
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hnz
    obtain ⟨q, k, hq, _, rfl⟩ := hnz
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_iff.mpr hq)).mp (hp.dvd_of_dvd_pow hpn)
    subst hpq
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1.1))))), rfl⟩
  have hcard : S.card ≤ Nat.log 2 X + 1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have heq : ∑ n ∈ (Finset.range (X + 1)).filter (fun n => Nat.mod n (W * q') = a'), (ArithmeticFunction.vonMangoldt n : ℂ) * w n =
      ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * w n :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hns => by
      have h0 : ArithmeticFunction.vonMangoldt n = 0 := by by_contra hne; exact hns (Finset.mem_filter.mpr ⟨hn, hne⟩)
      simp [h0]).symm
  rw [heq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))))
  have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
  have hn0 : 1 ≤ n := by
    by_contra h0; have hne := (Finset.mem_filter.mp hn).2; rw [show n = 0 by omega] at hne; simp at hne
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n)).trans
    (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnX)))

private lemma norm_phase_step_le (β : ℝ) (t : ℕ) :
    ‖phase (β * (t : ℝ)) - phase (β * ((t + 1 : ℕ) : ℝ))‖ ≤ 2 * Real.pi * |β| := by
  have heq : phase (β * (t : ℝ)) - phase (β * ((t + 1 : ℕ) : ℝ)) = phase (β * (t : ℝ)) * (1 - phase β) := by
    rw [mul_sub, mul_one, ← phase_add]; congr 2; push_cast; ring
  rw [heq, norm_mul, norm_phase, one_mul, norm_sub_rev]
  unfold phase GoldbachMajorArc.phase
  set θ : ℝ := 2 * Real.pi * β
  change ‖Complex.exp (↑θ * Complex.I) - 1‖ ≤ _
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
  have hid : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this; linarith
    nlinarith
  rw [hid, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  have hθ : |θ| = 2 * Real.pi * |β| := by dsimp [θ]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  linarith

set_option maxHeartbeats 800000 in
/-- Abel summation by parts over `x ∈ range M` with exact interval endpoints `W * j` and `W * (t + 1 + j)`. -/
lemma abel_prog_exp_sum {M W q' xStar j b : ℕ} {C_grh β : ℝ}
    (hM : 2 ≤ M) (hW : 2 ≤ W) (hq' : 1 ≤ q') (hb1 : 1 ≤ b) (hbW : b < W)
    (hjM : j < M) (hx_lt : xStar < q')
    (hcop : Nat.Coprime (W * (xStar + j) + b) (W * q'))
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ‖∑ x ∈ Finset.range M,
        (if Nat.mod x q' = xStar then (ArithmeticFunction.vonMangoldt (W * (x + j) + b) : ℂ) else 0) *
          phase (β * (x : ℝ)) -
      (((W : ℝ) / ((W * q').totient : ℝ) : ℝ) : ℂ) * ∑ x ∈ Finset.range M, phase (β * (x : ℝ))‖ ≤
      (1 + 2 * Real.pi * (M : ℝ) * |β|) *
        (2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 +
          2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4) := by
  set modQ := W * q'
  have hmodQ_pos : 0 < modQ := Nat.mul_pos (by omega) hq'
  set a' := Nat.mod (W * (xStar + j) + b) modQ
  have ha_lt : a' < modQ := Nat.mod_lt _ hmodQ_pos
  have ha_cop : Nat.Coprime a' modQ := coprime_of_modEq_mm (Nat.mod_modEq _ _) hcop
  have haW : Nat.mod a' W = b := by
    have h1 : a' % W = (W * (xStar + j) + b) % W := (Nat.mod_modEq (W * (xStar + j) + b) modQ).of_dvd (dvd_mul_right W q')
    have h2 : (W * (xStar + j) + b) % W = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]
    exact h1.trans h2
  have hcond_iff : ∀ x : ℕ, Nat.mod x q' = xStar ↔ Nat.mod (W * (x + j) + b) modQ = a' := fun x => by
    change x % q' = xStar ↔ (W * (x + j) + b) % modQ = a'
    constructor
    · intro hx
      have h1 : x + j ≡ xStar + j [MOD q'] := (show x ≡ xStar [MOD q'] from hx.trans (Nat.mod_eq_of_lt hx_lt).symm).add_right j
      have h2 : W * (x + j) + b ≡ a' [MOD modQ] := ((h1.mul_left' W).add_right b).trans (Nat.mod_modEq (W * (xStar + j) + b) modQ).symm
      exact h2.trans (Nat.mod_eq_of_lt ha_lt)
    · intro hn
      have h1 : W * (x + j) + b ≡ W * (xStar + j) + b [MOD modQ] := (hn.trans (Nat.mod_eq_of_lt ha_lt).symm).trans (Nat.mod_modEq _ _)
      have h2 : W * (x + j) ≡ W * (xStar + j) [MOD modQ] := Nat.ModEq.add_right_cancel' b h1
      have h3 : x + j ≡ xStar + j [MOD q'] := Nat.ModEq.mul_left_cancel' (by omega) h2
      have h4 : x % q' = xStar % q' := Nat.ModEq.add_right_cancel' j h3
      exact h4.trans (Nat.mod_eq_of_lt hx_lt)
  set c := (W : ℝ) / (modQ.totient : ℝ)
  let seq : ℕ → ℝ := fun x => (if Nat.mod x q' = xStar then ArithmeticFunction.vonMangoldt (W * (x + j) + b) else 0) - c
  let E : ℕ → ℝ := fun t => ∑ x ∈ Finset.range (t + 1), seq x
  set Lmax : ℝ := Real.log (6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ))
  have hlog3_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by
    have hWr : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith)
  have hLmax_nn : 0 ≤ Lmax := Real.log_nonneg (by
    have hWr : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    have hqr : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'
    have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : (2 : ℝ) ≤ (W : ℝ) * (q' : ℝ) := by nlinarith
    have h2 : (4 : ℝ) ≤ (W : ℝ) * (M : ℝ) := by nlinarith
    nlinarith)
  set Berr : ℝ := 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Lmax ^ 2 + 2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4
  have hgrh_any : ∀ X : ℕ, X ≤ 3 * W * M →
      |(∑ k ∈ (Finset.range X).filter (fun k => Nat.mod k modQ = a'), ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (modQ.totient : ℝ)| ≤
        C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Lmax ^ 2 + Real.log (3 * (W : ℝ) * (M : ℝ)) + 1 := by
    intro X hX
    by_cases hX2 : 2 ≤ X
    · have hg := hgrh modQ a' X hmodQ_pos ha_cop hX2
      change |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % modQ = a' % modQ), ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (modQ.totient : ℝ)| ≤ _ at hg
      rw [Nat.mod_eq_of_lt ha_lt] at hg
      have hsplit : Finset.range (X + 1) = insert X (Finset.range X) := Finset.range_add_one
      have hdiff_last : |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % modQ = a'), ArithmeticFunction.vonMangoldt k) -
          (∑ k ∈ (Finset.range X).filter (fun k => Nat.mod k modQ = a'), ArithmeticFunction.vonMangoldt k)| ≤
          Real.log (3 * (W : ℝ) * (M : ℝ)) := by
        change |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % modQ = a'), ArithmeticFunction.vonMangoldt k) -
          (∑ k ∈ (Finset.range X).filter (fun k => k % modQ = a'), ArithmeticFunction.vonMangoldt k)| ≤ _
        rw [hsplit, Finset.filter_insert]; split_ifs
        · rw [Finset.sum_insert (by simp), add_sub_cancel_right, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hX))
        · simp [hlog3_nn]
      have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt ((3 * W * M : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hX)
      have hX_r : (X : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) := by exact_mod_cast hX
      have hmodQ_r : (modQ : ℝ) = (W : ℝ) * (q' : ℝ) := by exact_mod_cast rfl
      have hlog : Real.log (2 * (modQ : ℝ) * (X : ℝ)) ≤ Lmax :=
        Real.log_le_log (by positivity) (by rw [hmodQ_r]; nlinarith)
      have hmodQ_ge2 : (2 : ℝ) ≤ (modQ : ℝ) := by exact_mod_cast (hW.trans (Nat.le_mul_of_pos_right W hq') : 2 ≤ modQ)
      have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      have hlog_nn : 0 ≤ Real.log (2 * (modQ : ℝ) * (X : ℝ)) := Real.log_nonneg (by nlinarith)
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsq hC_grh.le) (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
      rw [abs_le] at hg hdiff_last ⊢; constructor <;> linarith
    · have hzero : ∑ k ∈ (Finset.range X).filter (fun k => Nat.mod k modQ = a'), ArithmeticFunction.vonMangoldt k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have : k = 0 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
          simp [this]
      rw [hzero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : (X : ℝ) / (modQ.totient : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hmodQ_pos)).mpr
        (by exact_mod_cast (show X ≤ modQ.totient by have := Nat.totient_pos.mpr hmodQ_pos; omega))
      have : 0 ≤ C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Lmax ^ 2 := by positivity
      linarith
  have hE_bd : ∀ t < M, |E t| ≤ Berr := by
    intro t ht
    set Xhi := W * (t + 1 + j)
    set Xlo := W * j
    have hXhi_le : Xhi ≤ 3 * W * M := by dsimp [Xhi]; nlinarith
    have hXlo_le : Xlo ≤ 3 * W * M := by dsimp [Xlo]; nlinarith
    have hsub : (Finset.range Xlo).filter (fun k => Nat.mod k modQ = a') ⊆
        (Finset.range Xhi).filter (fun k => Nat.mod k modQ = a') := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; dsimp [Xlo, Xhi] at *; nlinarith), (Finset.mem_filter.mp hk).2⟩
    have hbij : ∑ x ∈ Finset.range (t + 1), (if Nat.mod x q' = xStar then ArithmeticFunction.vonMangoldt (W * (x + j) + b) else 0) =
        (∑ k ∈ (Finset.range Xhi).filter (fun k => Nat.mod k modQ = a'), ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.range Xlo).filter (fun k => Nat.mod k modQ = a'), ArithmeticFunction.vonMangoldt k) := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_sdiff hsub]; congr 1
      rw [Finset.sum_congr rfl fun x _ => if_congr (hcond_iff x) rfl rfl, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => W * (x + j) + b) ?_ ?_ ?_ fun _ _ => rfl
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        have hxt := Finset.mem_range.mp hxf.1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [Xhi]; nlinarith), hxf.2⟩,
          fun hm => by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; dsimp [Xlo] at this; nlinarith⟩
      · intro x₁ _ x₂ _ h; exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h))
      · intro k hk
        have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1
        have h2 : Xlo ≤ k := Nat.le_of_not_lt fun hlt => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h1.2⟩)
        have h1k : k ≡ a' [MOD modQ] := (show k % modQ = a' from h1.2).trans (Nat.mod_eq_of_lt ha_lt).symm
        have hmodW : k % W = b := (show k % W = a' % W from h1k.of_dvd (dvd_mul_right W q')).trans haW
        have hkeq : W * (k / W) + b = k := by have hdiv := Nat.div_add_mod k W; rw [hmodW] at hdiv; exact hdiv
        have hjle : j ≤ k / W := by dsimp [Xlo] at h2; nlinarith
        have hkeq2 : W * ((k / W - j) + j) + b = k := by rw [Nat.sub_add_cancel hjle]; exact hkeq
        have hlt_t : k / W - j < t + 1 := by have hkhi := Finset.mem_range.mp h1.1; dsimp [Xhi] at hkhi; have hdivlt : k / W < t + 1 + j := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hkhi); omega
        exact ⟨k / W - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_t, by rw [hkeq2]; exact h1.2⟩, hkeq2⟩
    have hEeq : E t =
        ((∑ k ∈ (Finset.range Xhi).filter (fun k => Nat.mod k modQ = a'), ArithmeticFunction.vonMangoldt k) - (Xhi : ℝ) / (modQ.totient : ℝ)) -
        ((∑ k ∈ (Finset.range Xlo).filter (fun k => Nat.mod k modQ = a'), ArithmeticFunction.vonMangoldt k) - (Xlo : ℝ) / (modQ.totient : ℝ)) := by
      dsimp [E, seq, c, Xhi, Xlo]
      rw [Finset.sum_sub_distrib, hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hEeq]
    have h1 := abs_le.mp (hgrh_any Xhi hXhi_le)
    have h2 := abs_le.mp (hgrh_any Xlo hXlo_le)
    dsimp [Berr]; rw [abs_le]; constructor <;> linarith
  have hlhs_eq : ∑ x ∈ Finset.range M,
        (if Nat.mod x q' = xStar then (ArithmeticFunction.vonMangoldt (W * (x + j) + b) : ℂ) else 0) * phase (β * (x : ℝ)) -
      (c : ℂ) * ∑ x ∈ Finset.range M, phase (β * (x : ℝ)) =
      ∑ x ∈ Finset.range M, (seq x : ℂ) * phase (β * (x : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp [seq]; split_ifs <;> push_cast <;> ring
  have hsbp : ∀ n : ℕ, 1 ≤ n → ∑ x ∈ Finset.range n, (seq x : ℂ) * phase (β * (x : ℝ)) =
      (E (n - 1) : ℂ) * phase (β * ((n - 1 : ℕ) : ℝ)) +
        ∑ t ∈ Finset.range (n - 1), (E t : ℂ) * (phase (β * (t : ℝ)) - phase (β * ((t + 1 : ℕ) : ℝ))) := by
    intro n; induction n with
    | zero => omega
    | succ k ih =>
      intro _; cases k with
      | zero => simp [E]
      | succ m =>
        rw [Finset.sum_range_succ, ih (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, Finset.sum_range_succ]
        have hEm : (E (m + 1) : ℂ) = (E m : ℂ) + (seq (m + 1) : ℂ) := by
          dsimp [E]; rw [Finset.sum_range_succ, Complex.ofReal_add]
        rw [hEm]; ring
  rw [hlhs_eq, hsbp M (by omega)]
  have hBnn : 0 ≤ Berr := by dsimp [Berr]; positivity
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖(E (M - 1) : ℂ) * phase (β * ((M - 1 : ℕ) : ℝ))‖ ≤ Berr := by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hE_bd (M - 1) (by omega)
  have ht2 : ‖∑ t ∈ Finset.range (M - 1), (E t : ℂ) * (phase (β * (t : ℝ)) - phase (β * ((t + 1 : ℕ) : ℝ)))‖ ≤
      2 * Real.pi * (M : ℝ) * |β| * Berr := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ Finset.range (M - 1), Berr * (2 * Real.pi * |β|) := Finset.sum_le_sum fun t ht => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hE_bd t (by have := Finset.mem_range.mp ht; omega)) (norm_phase_step_le β t) (norm_nonneg _) hBnn
      _ = ((M - 1 : ℕ) : ℝ) * (Berr * (2 * Real.pi * |β|)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (Berr * (2 * Real.pi * |β|)) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) (by positivity)
      _ = 2 * Real.pi * (M : ℝ) * |β| * Berr := by ring
  linarith [hb1]

/-- Vanishing of the major-arc local sum whenever `q` shares a factor with `W` or is not squarefree. -/
lemma major_arc_loc_zero {W b j q a Lall xL : ℕ}
    (hq : 1 ≤ q) (ha : Nat.Coprime a q) (hLW : Nat.Coprime Lall W) (hLsq : Squarefree Lall)
    (hbad : ¬ Nat.Coprime q W ∨ ¬ Squarefree q) :
    ∑ u ∈ (Finset.range q).filter (fun u => Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall) ∧
        Nat.Coprime (W * (u + j) + b) q), phase ((a : ℝ) * (u : ℝ) / (q : ℝ)) = 0 := by
  have hp_ex : ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ Nat.gcd q Lall ∣ q / p ∧
      ∀ u : ℕ, Nat.Coprime (W * (u + q / p + j) + b) q ↔ Nat.Coprime (W * (u + j) + b) q := by
    rcases hbad with hnc | hnsq
    · set p := (Nat.gcd q W).minFac
      have hp : p.Prime := Nat.minFac_prime hnc
      have hpq : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hpW : p ∣ W := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hpL : ¬ p ∣ Lall := fun h => hp.not_dvd_one (hLW.gcd_eq_one ▸ Nat.dvd_gcd h hpW)
      have hcop_g : Nat.Coprime p (Nat.gcd q Lall) := hp.coprime_iff_not_dvd.mpr fun h => hpL (h.trans (Nat.gcd_dvd_right _ _))
      refine ⟨p, hp, hpq, hcop_g.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hpq]; exact Nat.gcd_dvd_left _ _), fun u => ?_⟩
      have hmod : W * (u + q / p + j) + b ≡ W * (u + j) + b [MOD q] := by
        obtain ⟨k, hk⟩ := hpW
        have heq : W * (u + q / p + j) + b = (W * (u + j) + b) + q * k := by
          calc W * (u + q / p + j) + b = (W * (u + j) + b) + (p * (q / p)) * k := by rw [hk]; ring
            _ = (W * (u + j) + b) + q * k := by rw [Nat.mul_div_cancel' hpq]
        rw [heq]; rw [Nat.ModEq, Nat.add_mul_mod_self_left]
      exact ⟨coprime_of_modEq_mm hmod.symm, coprime_of_modEq_mm hmod⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
      obtain ⟨p, hp, hp2⟩ := hnsq
      have hpq : p ∣ q := (dvd_mul_left p p).trans hp2
      have hp_qp : p ∣ q / p := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [Nat.mul_div_cancel' hpq])
      have hgdvd : Nat.gcd q Lall ∣ q / p := by
        have hg_sq : Squarefree (Nat.gcd q Lall) := hLsq.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
        rw [squarefree_eq_prod_primeFactors hg_sq]
        have hgen : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ∣ q / p) → (∏ r ∈ s, r) ∣ q / p := fun s => by
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert r s hrs ih =>
            intro hs; rw [Finset.prod_insert hrs]
            exact (Nat.Coprime.prod_right fun t ht => (Nat.coprime_primes (hs r (Finset.mem_insert_self _ _)).1
              (hs t (Finset.mem_insert_of_mem ht)).1).mpr (fun h => hrs (h ▸ ht))).mul_dvd_of_dvd_of_dvd
              (hs r (Finset.mem_insert_self _ _)).2 (ih fun t ht => hs t (Finset.mem_insert_of_mem ht))
        refine hgen _ fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, ?_⟩
        have hrr := Nat.prime_of_mem_primeFactors hr
        by_cases hrp : r = p
        · exact hrp ▸ hp_qp
        · exact ((Nat.coprime_primes hrr hp).mpr hrp).dvd_of_dvd_mul_left
            (by rw [Nat.mul_div_cancel' hpq]; exact (Nat.dvd_of_mem_primeFactors hr).trans (Nat.gcd_dvd_left _ _))
      have hrad : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ q / p := fun r hr hrq => by
        by_cases hrp : r = p
        · exact hrp ▸ hp_qp
        · exact ((Nat.coprime_primes hr hp).mpr hrp).dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hpq])
      refine ⟨p, hp, hpq, hgdvd, fun u => ?_⟩
      have hiff : ∀ n₁ n₂ : ℕ, (∀ r : ℕ, r.Prime → r ∣ q → (r ∣ n₁ ↔ r ∣ n₂)) → (Nat.Coprime n₁ q ↔ Nat.Coprime n₂ q) := fun n₁ n₂ hi => by
        constructor
        · intro hc; exact Nat.coprime_of_dvd fun r hr hn hrq => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ((hi r hr hrq).mpr hn) hrq)
        · intro hc; exact Nat.coprime_of_dvd fun r hr hn hrq => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ((hi r hr hrq).mp hn) hrq)
      have hiff' : ∀ r : ℕ, r.Prime → r ∣ q → (r ∣ W * (u + q / p + j) + b ↔ r ∣ W * (u + j) + b) := fun r hr hrq => by
        have hd : r ∣ W * (q / p) := (hrad r hr hrq).trans (dvd_mul_left _ _)
        rw [show W * (u + q / p + j) + b = (W * (u + j) + b) + W * (q / p) by ring]
        exact Nat.dvd_add_left hd
      exact ⟨fun hc => Nat.coprime_of_dvd fun r hr hn hrq => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ((hiff' r hr hrq).mpr hn) hrq),
        fun hc => Nat.coprime_of_dvd fun r hr hn hrq => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ((hiff' r hr hrq).mp hn) hrq)⟩
  obtain ⟨p, hp, hpq, hgdvd, hcop_sh⟩ := hp_ex
  set step := q / p
  let F := (Finset.range q).filter (fun u => Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall) ∧
    Nat.Coprime (W * (u + j) + b) q)
  set S := ∑ u ∈ F, phase ((a : ℝ) * (u : ℝ) / (q : ℝ))
  have hshift : S = phase ((a : ℝ) / (p : ℝ)) * S := by
    dsimp [S]; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => Nat.mod (u + q - step) q) ?_ ?_ ?_ ?_
    · intro u hu
      have huf := Finset.mem_filter.mp hu
      have hult := Finset.mem_range.mp huf.1
      have hstep_le : step ≤ q := Nat.div_le_self q p
      have hm_add : Nat.mod (u + q - step) q + step ≡ u [MOD q] := by
        have h1 := (Nat.mod_modEq (u + q - step) q).add_right step
        rw [show u + q - step + step = u + q by omega] at h1
        exact h1.trans (show u + q ≡ u [MOD q] by rw [Nat.ModEq, Nat.add_mod_right])
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
        (show Nat.mod (Nat.mod (u + q - step) q) (Nat.gcd q Lall) = Nat.mod (Nat.mod (u + q - step) q + step) (Nat.gcd q Lall) from by
          obtain ⟨k, hk⟩ := hgdvd; rw [hk]; exact (Nat.add_mul_mod_self_left _ _ _).symm).trans
          ((hm_add.of_dvd (Nat.gcd_dvd_left q Lall)).trans huf.2.1),
        (hcop_sh _).mp (coprime_of_modEq_mm (((hm_add.add_right j).mul_left W).add_right b) huf.2.2)⟩
    · intro u₁ h1 u₂ h2 heq
      have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      have hstep_le : step ≤ q := Nat.div_le_self q p
      have hm : u₁ + q - step ≡ u₂ + q - step [MOD q] := heq
      have hm2 := hm.add_right step
      rw [show u₁ + q - step + step = u₁ + q by omega, show u₂ + q - step + step = u₂ + q by omega] at hm2
      exact (Nat.ModEq.add_right_cancel' q hm2).eq_of_lt_of_lt h1lt h2lt
    · intro v hv
      have hvf := Finset.mem_filter.mp hv
      have hvlt := Finset.mem_range.mp hvf.1
      have hstep_le : step ≤ q := Nat.div_le_self q p
      set u := Nat.mod (v + step) q
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩, ?_⟩
      · have h1 := (Nat.mod_modEq (v + step) q).of_dvd (Nat.gcd_dvd_left q Lall)
        obtain ⟨k, hk⟩ := hgdvd
        exact h1.trans ((by rw [hk]; exact Nat.add_mul_mod_self_left v (Nat.gcd q Lall) k : Nat.mod (v + step) _ = _).trans hvf.2.1)
      · exact coprime_of_modEq_mm ((((Nat.mod_modEq (v + step) q).add_right j).mul_left W).add_right b) ((hcop_sh v).mpr hvf.2.2)
      · have h1 : u + q - step + step ≡ v + step [MOD q] := by
          rw [show u + q - step + step = u + q by omega]
          exact (show u + q ≡ u [MOD q] by rw [Nat.ModEq, Nat.add_mod_right]).trans (Nat.mod_modEq _ _)
        have h2 : u + q - step ≡ v [MOD q] := Nat.ModEq.add_right_cancel' step h1
        exact ((Nat.mod_modEq _ _).trans h2).eq_of_lt_of_lt (Nat.mod_lt _ hq) hvlt
    · intro u hu
      have hstep_le : step ≤ q := Nat.div_le_self q p
      set v := Nat.mod (u + q - step) q
      have hm : v + step ≡ u [MOD q] := by
        have h1 := (Nat.mod_modEq (u + q - step) q).add_right step
        rw [show u + q - step + step = u + q by omega] at h1
        exact h1.trans (show u + q ≡ u [MOD q] by rw [Nat.ModEq, Nat.add_mod_right])
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.mp hm)
      rw [← phase_add]
      have hqp : (q : ℝ) = (p : ℝ) * (step : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hpq).symm
      have hkR : (u : ℝ) - ((v : ℝ) + (step : ℝ)) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have harg : (a : ℝ) * (u : ℝ) / (q : ℝ) = ((a : ℝ) / (p : ℝ) + (a : ℝ) * (v : ℝ) / (q : ℝ)) + ((a * k : ℤ) : ℝ) := by
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        push_cast; field_simp [hq0, hp0]
        rw [show (u : ℝ) = (v : ℝ) + (step : ℝ) + (q : ℝ) * (k : ℝ) by linarith, hqp]; ring
      rw [harg, phase_add_int]
  have hne1 : phase ((a : ℝ) / (p : ℝ)) ≠ 1 := by
    unfold phase GoldbachMajorArc.phase; intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
    have heq : ((a : ℝ) / (p : ℝ) : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi (by push_cast at hn; linear_combination hn)
    have heqR : (a : ℝ) / (p : ℝ) = (n : ℝ) := by exact_mod_cast heq
    have ha_eq : (a : ℤ) = (p : ℤ) * n := by
      have : (a : ℝ) = (n : ℝ) * (p : ℝ) := (div_eq_iff (by exact_mod_cast hp.ne_zero)).mp heqR
      exact_mod_cast (this.trans (mul_comm _ _))
    have hpa : p ∣ a := Int.ofNat_dvd.mp ⟨n, ha_eq⟩
    exact hp.not_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd hpa hpq)
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hne1)) (by linear_combination hshift)

set_option maxHeartbeats 1200000 in
/-- Prime-by-prime evaluation of the major-arc local exponential sum when `q` is squarefree and coprime to `W`. -/
private lemma major_arc_loc_sqf_eq {K W b a : ℕ} {j : Fin K} {L : Fin K → ℕ} {xL : ℕ}
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Nat.Coprime p W) (ha : ∀ p ∈ S, ¬ p ∣ a)
    (c : ℕ) (hc : ∀ p ∈ S, Nat.Coprime c p)
    (hL_copW : ∀ i, Nat.Coprime (L i) W) (hL_pair : ∀ u v, u ≠ v → Nat.Coprime (L u) (L v))
    (hLj : L j = 1) (hxL : ∀ i : Fin K, L i ∣ W * (xL + i.val) + b)
    (hL_ne : ∀ p ∈ S, ∀ i : Fin K, i ≠ j → ¬ (p : ℤ) ∣ (i.val : ℤ) - (j.val : ℤ)) :
    let q := ∏ p ∈ S, p
    let Lall := ∏ i : Fin K, L i
    (∑ u ∈ (Finset.range q).filter (fun u =>
        (∀ p ∈ S, p ∣ Lall → p ∣ c * u + q - Nat.mod xL q) ∧
        (∀ p ∈ S, ¬ p ∣ W * (c * u + j.val) + b)),
      phase ((a : ℝ) * (u : ℝ) / (q : ℝ))) =
    ∏ p ∈ S,
      let ap := Nat.mod (a * (((c * (q / p) : ℕ) : ZMod p)⁻¹.val)) p
      if p ∣ Lall then
        ∑ i ∈ Finset.univ.erase j, if p ∣ L i then phase ((ap : ℝ) * ((rootMod W b p : ℤ) - (i.val : ℤ) : ℤ) / (p : ℝ)) else 0
      else -phase ((ap : ℝ) * ((rootMod W b p : ℤ) - (j.val : ℤ) : ℤ) / (p : ℝ)) := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp [phase_zero]
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime ∧ Nat.Coprime r W := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    set m := ∏ r ∈ S, r
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Finset.prod_pos fun r hr => (hS' r hr).1.pos)
    have hpm : Nat.Coprime p m := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp.1 (hS' r hr).1).mpr (fun h => hpS (h ▸ hr))
    set q := p * m
    have hq_eq : ∏ r ∈ insert p S, r = q := Finset.prod_insert hpS
    dsimp only; rw [hq_eq, Finset.prod_insert hpS]
    set Lall := ∏ i : Fin K, L i
    letI : NeZero p := ⟨hp.1.ne_zero⟩
    let φ : ℕ × ℕ → ℕ := fun uv => Nat.mod (uv.1 * m + uv.2 * p) q
    have hbij_range : (Finset.range p ×ˢ Finset.range m).image φ = Finset.range q := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => by obtain ⟨uv, _, rfl⟩ := Finset.mem_image.mp hu; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.1.pos hm_pos))) ?_
      rw [Finset.card_image_of_injOn ?_, Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hmod : u₁ * m + v₁ * p ≡ u₂ * m + v₂ * p [MOD p * m] := heq
      have e1 := Nat.ModEq.cancel_right_of_coprime hpm ((by rw [Nat.ModEq]; simp : u₁ * m ≡ u₁ * m + v₁ * p [MOD p]).trans ((hmod.of_dvd (dvd_mul_right p m)).trans (show u₂ * m + v₂ * p ≡ u₂ * m [MOD p] by rw [Nat.ModEq]; simp)))
      have e2 := Nat.ModEq.cancel_right_of_coprime hpm.symm ((by rw [Nat.ModEq]; simp : v₁ * p ≡ u₁ * m + v₁ * p [MOD m]).trans ((hmod.of_dvd (dvd_mul_left m p)).trans (show u₂ * m + v₂ * p ≡ v₂ * p [MOD m] by rw [Nat.ModEq]; simp)))
      exact Prod.ext (e1.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_product.mp h1).1) (Finset.mem_range.mp (Finset.mem_product.mp h2).1))
        (e2.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_product.mp h1).2) (Finset.mem_range.mp (Finset.mem_product.mp h2).2))
    have hinj_range : ∀ x ∈ Finset.range p ×ˢ Finset.range m, ∀ y ∈ Finset.range p ×ˢ Finset.range m, φ x = φ y → x = y := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hmod : u₁ * m + v₁ * p ≡ u₂ * m + v₂ * p [MOD p * m] := heq
      have e1 := Nat.ModEq.cancel_right_of_coprime hpm ((by rw [Nat.ModEq]; simp : u₁ * m ≡ u₁ * m + v₁ * p [MOD p]).trans ((hmod.of_dvd (dvd_mul_right p m)).trans (show u₂ * m + v₂ * p ≡ u₂ * m [MOD p] by rw [Nat.ModEq]; simp)))
      have e2 := Nat.ModEq.cancel_right_of_coprime hpm.symm ((by rw [Nat.ModEq]; simp : v₁ * p ≡ u₁ * m + v₁ * p [MOD m]).trans ((hmod.of_dvd (dvd_mul_left m p)).trans (show u₂ * m + v₂ * p ≡ v₂ * p [MOD m] by rw [Nat.ModEq]; simp)))
      exact Prod.ext (e1.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_product.mp h1).1) (Finset.mem_range.mp (Finset.mem_product.mp h2).1))
        (e2.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_product.mp h1).2) (Finset.mem_range.mp (Finset.mem_product.mp h2).2))
    have hsplit_sum : (∑ u ∈ (Finset.range q).filter (fun u =>
          (∀ r ∈ insert p S, r ∣ Lall → r ∣ c * u + q - Nat.mod xL q) ∧
          (∀ r ∈ insert p S, ¬ r ∣ W * (c * u + j.val) + b)),
        phase ((a : ℝ) * (u : ℝ) / (q : ℝ))) =
        (∑ u₁ ∈ (Finset.range p).filter (fun u₁ =>
            (p ∣ Lall → p ∣ c * m * u₁ + p - Nat.mod xL p) ∧ ¬ p ∣ W * (c * m * u₁ + j.val) + b),
          phase ((a : ℝ) * (u₁ : ℝ) / (p : ℝ))) *
        (∑ u₂ ∈ (Finset.range m).filter (fun u₂ =>
            (∀ r ∈ S, r ∣ Lall → r ∣ c * p * u₂ + m - Nat.mod xL m) ∧ (∀ r ∈ S, ¬ r ∣ W * (c * p * u₂ + j.val) + b)),
          phase ((a : ℝ) * (u₂ : ℝ) / (m : ℝ))) := by
      simp_rw [Finset.sum_filter, Finset.sum_mul_sum]
      rw [← hbij_range, Finset.sum_image hinj_range, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun uv _ => ?_
      rcases uv with ⟨u₁, u₂⟩
      have hmod_p : φ (u₁, u₂) ≡ u₁ * m [MOD p] := ((Nat.mod_modEq _ _).of_dvd (dvd_mul_right p m)).trans (by rw [Nat.ModEq]; simp)
      have hmod_m : φ (u₁, u₂) ≡ u₂ * p [MOD m] := ((Nat.mod_modEq _ _).of_dvd (dvd_mul_left m p)).trans (by rw [Nat.ModEq]; simp)
      have hdvd_mod : ∀ (r M1 M2 A B : ℕ), 0 < M1 → 0 < M2 → r ∣ M1 → r ∣ M2 → A ≡ B [MOD r] →
          (r ∣ A + M1 - Nat.mod xL M1 ↔ r ∣ B + M2 - Nat.mod xL M2) := fun r M1 M2 A B h1 h2 hr1 hr2 hab => by
        have hm1lt : Nat.mod xL M1 < M1 := Nat.mod_lt xL h1
        have hm2lt : Nat.mod xL M2 < M2 := Nat.mod_lt xL h2
        rw [← Int.ofNat_dvd, ← Int.ofNat_dvd, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hx1 : (r : ℤ) ∣ (Nat.mod xL M1 : ℤ) - (xL : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr ((Nat.mod_modEq xL M1).of_dvd hr1).symm)
        have hx2 : (r : ℤ) ∣ (Nat.mod xL M2 : ℤ) - (xL : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr ((Nat.mod_modEq xL M2).of_dvd hr2).symm)
        have habZ : (r : ℤ) ∣ (A : ℤ) - (B : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hab.symm)
        have hdiff : ((A + M1 : ℕ) : ℤ) - (Nat.mod xL M1 : ℤ) - (((B + M2 : ℕ) : ℤ) - (Nat.mod xL M2 : ℤ)) =
            ((A : ℤ) - (B : ℤ)) + (M1 : ℤ) - (M2 : ℤ) - ((Nat.mod xL M1 : ℤ) - (xL : ℤ)) + ((Nat.mod xL M2 : ℤ) - (xL : ℤ)) := by push_cast; ring
        have hdd : (r : ℤ) ∣ ((A + M1 : ℕ) : ℤ) - (Nat.mod xL M1 : ℤ) - (((B + M2 : ℕ) : ℤ) - (Nat.mod xL M2 : ℤ)) := by
          rw [hdiff]; exact dvd_add (dvd_sub (dvd_sub (dvd_add habZ (Int.ofNat_dvd.mpr hr1)) (Int.ofNat_dvd.mpr hr2)) hx1) hx2
        exact ⟨fun h => by simpa using dvd_sub h hdd, fun h => by simpa using dvd_add h hdd⟩
      have hiff : ((∀ r ∈ insert p S, r ∣ Lall → r ∣ c * φ (u₁, u₂) + q - Nat.mod xL q) ∧
          (∀ r ∈ insert p S, ¬ r ∣ W * (c * φ (u₁, u₂) + j.val) + b)) ↔
          (((p ∣ Lall → p ∣ c * m * u₁ + p - Nat.mod xL p) ∧ ¬ p ∣ W * (c * m * u₁ + j.val) + b) ∧
          ((∀ r ∈ S, r ∣ Lall → r ∣ c * p * u₂ + m - Nat.mod xL m) ∧ (∀ r ∈ S, ¬ r ∣ W * (c * p * u₂ + j.val) + b))) := by
        simp only [Finset.mem_insert, forall_eq_or_imp]
        have hp1 := hdvd_mod p q p (c * φ (u₁, u₂)) (c * m * u₁) (Nat.mul_pos hp.1.pos hm_pos) hp.1.pos (dvd_mul_right p m) (dvd_refl p)
          (by simpa [mul_assoc, mul_comm m u₁] using hmod_p.mul_left c)
        have hcp1 : c * φ (u₁, u₂) ≡ c * m * u₁ [MOD p] := by simpa [mul_assoc, mul_comm m u₁] using hmod_p.mul_left c
        have hp2 : p ∣ W * (c * φ (u₁, u₂) + j.val) + b ↔ p ∣ W * (c * m * u₁ + j.val) + b :=
          (((hcp1.add_right j.val).mul_left W).add_right b).dvd_iff (dvd_refl p)
        have hr1 : ∀ r ∈ S, r ∣ c * φ (u₁, u₂) + q - Nat.mod xL q ↔ r ∣ c * p * u₂ + m - Nat.mod xL m := fun r hr =>
          hdvd_mod r q m (c * φ (u₁, u₂)) (c * p * u₂) (Nat.mul_pos hp.1.pos hm_pos) hm_pos
            ((Finset.dvd_prod_of_mem id hr).trans (dvd_mul_left m p)) (Finset.dvd_prod_of_mem id hr)
            (by simpa [mul_assoc, mul_comm p u₂] using (hmod_m.of_dvd (Finset.dvd_prod_of_mem id hr)).mul_left c)
        have hr2 : ∀ r ∈ S, r ∣ W * (c * φ (u₁, u₂) + j.val) + b ↔ r ∣ W * (c * p * u₂ + j.val) + b := fun r hr => by
          have hcr : c * φ (u₁, u₂) ≡ c * p * u₂ [MOD r] := by simpa [mul_assoc, mul_comm p u₂] using (hmod_m.of_dvd (Finset.dvd_prod_of_mem id hr)).mul_left c
          exact (((hcr.add_right j.val).mul_left W).add_right b).dvd_iff (dvd_refl r)
        exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨⟨fun h => hp1.mp (a1 h), mt hp2.mpr b1⟩,
          ⟨fun r hr h => (hr1 r hr).mp (a2 r hr h), fun r hr => mt (hr2 r hr).mpr (b2 r hr)⟩⟩,
          fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => ⟨⟨fun h => hp1.mpr (a1 h), fun r hr h => (hr1 r hr).mpr (a2 r hr h)⟩,
          ⟨mt hp2.mp b1, fun r hr => mt (hr2 r hr).mp (b2 r hr)⟩⟩⟩
      set raw := u₁ * m + u₂ * p
      have hdiv : (raw : ℝ) = (φ (u₁, u₂) : ℝ) + (q : ℝ) * ((raw / q : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_add_div raw q).symm
      have hph : phase ((a : ℝ) * (φ (u₁, u₂) : ℝ) / (q : ℝ)) = phase ((a : ℝ) * (u₁ : ℝ) / (p : ℝ)) * phase ((a : ℝ) * (u₂ : ℝ) / (m : ℝ)) := by
        rw [← phase_add]
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hraw : (raw : ℝ) = (u₁ : ℝ) * (m : ℝ) + (u₂ : ℝ) * (p : ℝ) := by exact_mod_cast rfl
        let kdiv : ℤ := -((a * (raw / q) : ℕ) : ℤ)
        have harg : (a : ℝ) * (φ (u₁, u₂) : ℝ) / (q : ℝ) =
            ((a : ℝ) * (u₁ : ℝ) / (p : ℝ) + (a : ℝ) * (u₂ : ℝ) / (m : ℝ)) + (kdiv : ℝ) := by
          have hqpm : (q : ℝ) = (p : ℝ) * (m : ℝ) := by exact_mod_cast (rfl : q = p * m)
          rw [hqpm] at hdiv
          have hkR : (kdiv : ℝ) = -((a : ℝ) * ((raw / q : ℕ) : ℝ)) := by
            dsimp only [kdiv]; rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
          have hphi : (φ (u₁, u₂) : ℝ) = (u₁ : ℝ) * (m : ℝ) + (u₂ : ℝ) * (p : ℝ) - (p : ℝ) * (m : ℝ) * ((raw / q : ℕ) : ℝ) := by linarith
          rw [hqpm, hkR, hphi]; field_simp [hp0, hm0]; ring
        rw [harg, phase_add_int]
      by_cases h : (p ∣ Lall → p ∣ c * m * u₁ + p - Nat.mod xL p) ∧ ¬ p ∣ W * (c * m * u₁ + j.val) + b <;>
        by_cases h' : (∀ r ∈ S, r ∣ Lall → r ∣ c * p * u₂ + m - Nat.mod xL m) ∧ (∀ r ∈ S, ¬ r ∣ W * (c * p * u₂ + j.val) + b)
      · rw [ite_eq_left (hiff.mpr ⟨h, h'⟩), ite_eq_left h, ite_eq_left h', hph]
      · rw [ite_eq_right fun hc => h' (hiff.mp hc).2, ite_eq_right h', mul_zero]
      · rw [ite_eq_right fun hc => h (hiff.mp hc).1, ite_eq_right h, zero_mul]
      · rw [ite_eq_right fun hc => h (hiff.mp hc).1, ite_eq_right h, zero_mul]
    rw [hsplit_sum, ih hS' (fun r hr => ha r (Finset.mem_insert_of_mem hr)) (c * p)
      (fun r hr => (hc r (Finset.mem_insert_of_mem hr)).mul_left ((Nat.coprime_primes hp.1 (hS' r hr).1).mpr (fun h => hpS (h ▸ hr))))
      (fun r hr => hL_ne r (Finset.mem_insert_of_mem hr))]
    refine congrArg₂ (· * ·) ?_ ?_
    · -- Single prime `p` factor
      have hqm : q / p = m := Nat.mul_div_right m hp.1.pos
      rw [hqm]
      set cm := c * m
      have hcm_cop : Nat.Coprime cm p := (hc p (Finset.mem_insert_self p S)).mul_left hpm.symm
      set inv := (cm : ZMod p)⁻¹.val
      have hinv_mul : (cm : ZMod p) * (inv : ZMod p) = 1 := by
        rw [ZMod.natCast_zmod_val]; exact ZMod.coe_mul_inv_eq_one cm hcm_cop
      set ap := Nat.mod (a * inv) p
      have hph_zmod : ∀ (u₁ : ℕ) (rZ : ℤ), (cm : ZMod p) * (u₁ : ZMod p) = (rZ : ZMod p) →
          phase ((a : ℝ) * (u₁ : ℝ) / (p : ℝ)) = phase ((ap : ℝ) * (rZ : ℝ) / (p : ℝ)) := by
        intro u₁ rZ huZ
        have h1 : (u₁ : ZMod p) = (inv : ZMod p) * (rZ : ZMod p) := by
          have := congrArg ((inv : ZMod p) * ·) huZ
          rw [← mul_assoc, mul_comm (inv : ZMod p), hinv_mul, one_mul] at this; exact this
        have h2 : ((a * u₁ : ℕ) : ZMod p) = ((ap : ℤ) * rZ : ℤ) := by
          have hm_ap : ((Nat.mod (a * inv) p : ℕ) : ZMod p) = (a : ZMod p) * (inv : ZMod p) := by
            rw [show ((Nat.mod (a * inv) p : ℕ) : ZMod p) = (((a * inv : ℕ) % p : ℕ) : ZMod p) from rfl, ZMod.natCast_mod, Nat.cast_mul]
          push_cast; rw [h1]; dsimp [ap]; rw [hm_ap]; ring
        obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((ap : ℤ) * rZ) ((a * u₁ : ℕ) : ℤ) p).mp (by simpa using h2.symm)
        have hkR : (a : ℝ) * (u₁ : ℝ) - (ap : ℝ) * (rZ : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        rw [show (a : ℝ) * (u₁ : ℝ) / (p : ℝ) = (ap : ℝ) * (rZ : ℝ) / (p : ℝ) + (k : ℝ) by field_simp [hp0]; linarith, phase_add_int]
      have hroot_iff : ∀ (u₁ s : ℕ), p ∣ W * (cm * u₁ + s) + b ↔ (cm : ZMod p) * (u₁ : ZMod p) = (((rootMod W b p : ℤ) - (s : ℤ) : ℤ) : ZMod p) := fun u₁ s => by
        rw [← ZMod.natCast_eq_zero_iff]
        have hr0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (rootMod_dvd (a := b) hp.1.one_le hp.2)
        have hW_inv : (W : ZMod p) * (W : ZMod p)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one W hp.2.symm
        push_cast at hr0 ⊢
        constructor
        · intro h
          have hsub : (W : ZMod p) * ((cm : ZMod p) * (u₁ : ZMod p) - ((rootMod W b p : ZMod p) - (s : ZMod p))) = 0 := by linear_combination h - hr0
          have := congrArg ((W : ZMod p)⁻¹ * ·) hsub
          rw [← mul_assoc, mul_comm (W : ZMod p)⁻¹, hW_inv, one_mul, mul_zero] at this
          exact sub_eq_zero.mp this
        · intro h; linear_combination hr0 + (W : ZMod p) * h
      by_cases hpL : p ∣ Lall
      · rw [ite_eq_left hpL]
        obtain ⟨i0, _, hi0⟩ := hp.1.prime.exists_mem_finset_dvd hpL
        have hi0_ne : i0 ≠ j := fun h => hp.1.not_dvd_one (by rw [h, hLj] at hi0; exact hi0)
        have huniq_i : ∀ i : Fin K, p ∣ L i → i = i0 := fun i hi => by
          by_contra hne; exact hp.1.not_dvd_one ((hL_pair i i0 hne).gcd_eq_one ▸ Nat.dvd_gcd hi hi0)
        rw [Finset.sum_eq_single i0 (fun i _ hne => ite_eq_right fun hi => hne (huniq_i i hi))
          (fun h => absurd (Finset.mem_erase.mpr ⟨hi0_ne, Finset.mem_univ i0⟩) h), ite_eq_left hi0]
        set u0 := (inv * (Nat.mod xL p)) |> fun t => Nat.mod t p
        have hu0_z : (cm : ZMod p) * (u0 : ZMod p) = (xL : ZMod p) := by
          have hm_p : ∀ n : ℕ, ((Nat.mod n p : ℕ) : ZMod p) = (n : ZMod p) := fun n => ZMod.natCast_mod n p
          dsimp only [u0]; rw [hm_p, Nat.cast_mul inv, hm_p, ← mul_assoc, hinv_mul, one_mul]
        have hxL_z : (xL : ZMod p) = (((rootMod W b p : ℤ) - (i0.val : ℤ) : ℤ) : ZMod p) := by
          have hr0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (rootMod_dvd (a := b) hp.1.one_le hp.2)
          have hx0 := (ZMod.natCast_eq_zero_iff _ p).mpr (hi0.trans (hxL i0))
          have hW_inv : (W : ZMod p) * (W : ZMod p)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one W hp.2.symm
          push_cast at hr0 hx0 ⊢
          have hsub : (W : ZMod p) * ((xL : ZMod p) - ((rootMod W b p : ZMod p) - (i0.val : ZMod p))) = 0 := by linear_combination hx0 - hr0
          exact sub_eq_zero.mp (by have := congrArg ((W : ZMod p)⁻¹ * ·) hsub; rwa [← mul_assoc, mul_comm (W : ZMod p)⁻¹, hW_inv, one_mul, mul_zero] at this)
        have hmem_iff : ∀ u₁ ∈ Finset.range p,
            ((p ∣ Lall → p ∣ cm * u₁ + p - Nat.mod xL p) ∧ ¬ p ∣ W * (cm * u₁ + j.val) + b) ↔ u₁ = u0 := fun u₁ hu1 => by
          rw [hroot_iff u₁ j]
          have hd_iff : p ∣ cm * u₁ + p - Nat.mod xL p ↔ (cm : ZMod p) * (u₁ : ZMod p) = (xL : ZMod p) := by
            have hxlt : Nat.mod xL p < p := Nat.mod_lt xL hp.1.pos
            have hm_x : ((Nat.mod xL p : ℕ) : ZMod p) = (xL : ZMod p) := ZMod.natCast_mod xL p
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]
            push_cast; rw [ZMod.natCast_self, add_zero, hm_x, sub_eq_zero]
          constructor
          · rintro ⟨h1, _⟩
            have hz := (hd_iff.mp (h1 hpL)).trans hu0_z.symm
            have hinv_z := congrArg ((inv : ZMod p) * ·) hz
            rw [← mul_assoc, ← mul_assoc, mul_comm (inv : ZMod p), hinv_mul, one_mul, one_mul] at hinv_z
            exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp hinv_z).eq_of_lt_of_lt (Finset.mem_range.mp hu1) (Nat.mod_lt _ hp.1.pos)
          · rintro rfl
            refine ⟨fun _ => hd_iff.mpr hu0_z, fun heq => hL_ne p (Finset.mem_insert_self p S) i0 hi0_ne ?_⟩
            have hz := hxL_z.symm.trans (hu0_z.symm.trans heq)
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast at hz ⊢; linear_combination -hz)
        have hfilt : (Finset.range p).filter (fun u₁ => (p ∣ Lall → p ∣ cm * u₁ + p - Nat.mod xL p) ∧ ¬ p ∣ W * (cm * u₁ + j.val) + b) = {u0} := by
          ext u₁; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => (hmem_iff u₁ h1).mp h2, fun h => h ▸ ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.1.pos), (hmem_iff u0 (Finset.mem_range.mpr (Nat.mod_lt _ hp.1.pos))).mpr rfl⟩⟩
        rw [hfilt, Finset.sum_singleton]
        exact hph_zmod u0 ((rootMod W b p : ℤ) - (i0.val : ℤ)) (hu0_z.trans hxL_z)
      · rw [ite_eq_right hpL]
        set rZ : ℤ := (rootMod W b p : ℤ) - (j.val : ℤ)
        set u0 : ℕ := ((inv : ZMod p) * (rZ : ZMod p)).val
        have hu0_lt : u0 < p := ZMod.val_lt _
        have hu0_z : (cm : ZMod p) * (u0 : ZMod p) = (rZ : ZMod p) := by
          dsimp [u0]; rw [ZMod.natCast_zmod_val, ← mul_assoc, hinv_mul, one_mul]
        have hfilt : (Finset.range p).filter (fun u₁ => (p ∣ Lall → p ∣ cm * u₁ + p - Nat.mod xL p) ∧ ¬ p ∣ W * (cm * u₁ + j.val) + b) = (Finset.range p).erase u0 := by
          ext u₁; simp only [Finset.mem_filter, Finset.mem_erase, hpL, false_implies, true_and, hroot_iff u₁ j]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h ▸ hu0_z), h1⟩
          · rintro ⟨hne, h1⟩; refine ⟨h1, fun hz => hne ?_⟩
            have hinv_z := congrArg ((inv : ZMod p) * ·) (hz.trans hu0_z.symm)
            rw [← mul_assoc, ← mul_assoc, mul_comm (inv : ZMod p), hinv_mul, one_mul, one_mul] at hinv_z
            exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp hinv_z).eq_of_lt_of_lt (Finset.mem_range.mp h1) hu0_lt
        rw [hfilt]
        have horth := phase_orthog hp.1.one_le (-(a : ℤ))
        rw [ite_eq_right fun h => ha p (Finset.mem_insert_self p S) (Int.ofNat_dvd.mp (dvd_neg.mp h))] at horth
        have hsum0 : ∑ u₁ ∈ Finset.range p, phase ((a : ℝ) * (u₁ : ℝ) / (p : ℝ)) = 0 := by
          have hp0 : ((1 / (p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos one_pos (by exact_mod_cast hp.1.pos)).ne'
          exact (Finset.sum_congr rfl fun u₁ _ => by congr 1; push_cast; ring).trans ((mul_eq_zero.mp horth).resolve_left hp0)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu0_lt)] at hsum0
        rw [eq_neg_of_add_eq_zero_right hsum0, hph_zmod u0 rZ hu0_z]
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hdiv_eq : c * (q / r) = c * p * (m / r) := by
        have hrm : r ∣ m := Finset.dvd_prod_of_mem id hr
        dsimp [q]; rw [Nat.mul_div_assoc p hrm, mul_assoc]
      rw [hdiv_eq]

/-- Bound the major-arc main term over all pairwise-coprime `(d, e) ∈ Tj × Tj` for `1 < q`. -/
lemma major_arc_main_term_gt1_bound {K R D b q a : ℕ} {j : Fin K} {y : (Fin K → ℕ) → ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hD10 : 10 ≤ D) (hD_K10 : (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ))
    (hq1 : 1 < q) (hq_sq : Squarefree q) (hq_copW : Nat.Coprime q (TZPS.primorial D))
    (ha_cop : Nat.Coprime a q)
    (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    let W := TZPS.primorial D
    let lam := lambdaOfY K R W y
    let Tj := (TupleBox K R W).filter (fun d => d j = 1)
    ‖∑ d ∈ Tj, ∑ e ∈ Tj,
      if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        let L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
        let Lall := ∏ i : Fin K, L i
        ((lam d * lam e * ((W.totient : ℝ) / ((W * Nat.lcm q Lall).totient : ℝ)) : ℝ) : ℂ) *
          ∑ u ∈ (Finset.range q).filter (fun u =>
            (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q),
            phase ((a : ℝ) * (u : ℝ) / (q : ℝ))
      else 0‖ ≤ 12 * (D : ℝ) ^ (-(9 / 10 : ℝ)) * D2_diag R W j y := by
  classical
  set W := TZPS.primorial D
  set lam := lambdaOfY K R W y
  set Tj := (TupleBox K R W).filter (fun d => d j = 1)
  have hK_le_D : 32 * (K * K) + 66 * K ≤ D := by
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h2 : (230 * (K : ℝ)) ^ 2 ≤ (230 * (K : ℝ)) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    exact_mod_cast (show (32 * ((K * K : ℕ) : ℝ) + 66 * (K : ℝ)) ≤ (D : ℝ) by push_cast; nlinarith)
  have hb_ex : True := trivial
  letI : ∀ p : q.primeFactors, NeZero (p : ℕ) := fun p => ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  let ap : ℕ → ℕ := fun p =>
    if h : p ∈ q.primeFactors then
      letI : NeZero p := ⟨(Nat.prime_of_mem_primeFactors h).ne_zero⟩
      Nat.mod (a * (((q / p : ℕ) : ZMod p)⁻¹.val)) p
    else 0
  let coeffP : q.primeFactors → Option (Fin K) → ℂ := fun p opt =>
    let phj := phase ((ap p : ℝ) * ((rootMod W b p : ℤ) - (j.val : ℤ) : ℤ) / (p : ℝ))
    match opt with
    | none => -phj / ((p : ℕ).totient : ℝ)
    | some i => if i = j then 0 else phase ((ap p : ℝ) * ((rootMod W b p : ℤ) - (i.val : ℤ) : ℤ) / (p : ℝ)) + phj / ((p : ℕ).totient : ℝ)
  let Choices := Fintype.piFinset fun _ : q.primeFactors => (Finset.univ : Finset (Option (Fin K)))
  let qtOf : (q.primeFactors → Option (Fin K)) → Fin K → ℕ := fun f i =>
    ∏ p ∈ q.primeFactors.filter (fun p => if h : p ∈ q.primeFactors then f ⟨p, h⟩ = some i else False), p
  have hterm : ∀ d ∈ Tj, ∀ e ∈ Tj,
      (if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        let L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
        let Lall := ∏ i : Fin K, L i
        ((lam d * lam e * ((W.totient : ℝ) / ((W * Nat.lcm q Lall).totient : ℝ)) : ℝ) : ℂ) *
          ∑ u ∈ (Finset.range q).filter (fun u =>
            (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q),
            phase ((a : ℝ) * (u : ℝ) / (q : ℝ))
      else 0) =
      ∑ f ∈ Choices, (∏ p : q.primeFactors, coeffP p (f p)) *
        ((if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qtOf f i ∣ Nat.lcm (d i) (e i)) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0 : ℝ) : ℂ) := by
    intro d hd e he
    by_cases hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
    · rw [dif_pos hpair]
      have hdf := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
      have hef := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have hd' := mem_SqfTupleBox_iff.mp hdf.1
      have he' := mem_SqfTupleBox_iff.mp hef.1
      set L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
      set Lall := ∏ i : Fin K, L i
      have hL1 : ∀ i, 1 ≤ L i := fun i => Nat.lcm_pos (hd' i).1 (he' i).1
      have hLW : ∀ i, Nat.Coprime (L i) W := fun i => (Nat.Coprime.mul_left (hd' i).2.2.2 (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hLall_W : Nat.Coprime Lall W := Nat.Coprime.prod_left fun i _ => hLW i
      have hLj : L j = 1 := by simp [L, (Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp he).2]
      have hLpair : ∀ u v, u ≠ v → Nat.Coprime (L u) (L v) := fun u v huv => by
        have hdu : Nat.Coprime (d u) (d v) := Nat.coprime_of_dvd fun p hp h1 h2 => by
          have hs := Finset.prod_dvd_prod_of_subset {u, v} Finset.univ d (Finset.subset_univ _)
          rw [Finset.prod_pair huv] at hs; exact hp.not_isUnit (hdf.2.1 p ((mul_dvd_mul h1 h2).trans hs))
        have heu : Nat.Coprime (e u) (e v) := Nat.coprime_of_dvd fun p hp h1 h2 => by
          have hs := Finset.prod_dvd_prod_of_subset {u, v} Finset.univ e (Finset.subset_univ _)
          rw [Finset.prod_pair huv] at hs; exact hp.not_isUnit (hef.2.1 p ((mul_dvd_mul h1 h2).trans hs))
        exact (Nat.Coprime.mul_left ((Nat.Coprime.mul_right hdu (hpair u v huv)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)) ((Nat.Coprime.mul_right (hpair v u huv.symm).symm heu).coprime_dvd_right (Nat.lcm_dvd_mul _ _))).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      obtain ⟨aCRT, _, haCRT⟩ := crt_shifted_system (TZPS.primorial_pos D) b (fun i => W * i.val) L hL1 hLW hLpair
      have hmodW : aCRT % W = b % W := ((haCRT aCRT).mpr (Nat.mod_eq_of_lt (by assumption))).1
      obtain ⟨xL, hxL_eq⟩ : ∃ xL : ℕ, ∀ i : Fin K, L i ∣ W * (xL + i.val) + b := by
        have hdiv : ∀ i, L i ∣ aCRT + W * i.val := ((haCRT aCRT).mpr (Nat.mod_eq_of_lt ‹_›)).2
        have hb_le : b % W ≤ aCRT := by rw [← hmodW]; exact Nat.mod_le _ _
        obtain ⟨k, hk⟩ : W ∣ aCRT - b % W := ⟨aCRT / W, by have := Nat.mod_add_div aCRT W; omega⟩
        -- Since b might exceed W, shift xL by a multiple of Lall via b = W*(b/W) + Nat.mod b W
        set t0 := (aCRT / W) + Lall * (b / W + 1) - b / W
        refine ⟨t0, fun i => ?_⟩
        have hcong : W * (t0 + i.val) + b = (aCRT + W * i.val) + Lall * (W * (b / W + 1)) := by
          have ha_dm := Nat.mod_add_div aCRT W
          have hb_dm := Nat.mod_add_div b W
          have hLpos : 1 ≤ Lall := Nat.succ_le_of_lt (Finset.prod_pos fun k _ => hL1 k)
          have hble : b / W ≤ Lall * (b / W + 1) := (Nat.le_succ (b / W)).trans (Nat.le_mul_of_pos_left _ hLpos)
          have ht0_eq : t0 + b / W = aCRT / W + Lall * (b / W + 1) := by dsimp only [t0]; exact Nat.sub_add_cancel (hble.trans (Nat.le_add_left _ _))
          nlinarith [ha_dm, hb_dm, hmodW, ht0_eq]
        rw [hcong]
        exact dvd_add (hdiv i) ((Finset.dvd_prod_of_mem L (Finset.mem_univ i)).trans (dvd_mul_right _ _))
      have hq_S : ∏ p ∈ q.primeFactors, p = q := (squarefree_eq_prod_primeFactors hq_sq).symm
      have hfilt_eq : (Finset.range q).filter (fun u =>
            (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q) =
          (Finset.range q).filter (fun u =>
            (∀ p ∈ q.primeFactors, p ∣ Lall → p ∣ 1 * u + q - Nat.mod xL q) ∧
            (∀ p ∈ q.primeFactors, ¬ p ∣ W * (1 * u + j.val) + b)) := by
        ext u; simp only [Finset.mem_filter, one_mul, and_congr_right_iff]
        intro _
        have hcop_iff : Nat.Coprime (W * (u + j.val) + b) q ↔ ∀ p ∈ q.primeFactors, ¬ p ∣ W * (u + j.val) + b :=
          ⟨fun hc p hp hd => (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp)),
           fun hall => Nat.coprime_of_dvd fun p hp hd hpq => hall p (Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩) hd⟩
        have hdvd_iff : (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ↔
            ∀ p ∈ q.primeFactors, p ∣ Lall → p ∣ u + q - Nat.mod xL q := by
          constructor
          · intro hall p hp hpL
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpq := Nat.dvd_of_mem_primeFactors hp
            obtain ⟨i, _, hpi⟩ := hpp.prime.exists_mem_finset_dvd hpL
            have h1 : p ∣ W * (u + i.val) + b := (Nat.dvd_gcd hpq hpi).trans (hall i)
            have h2 : p ∣ W * (xL + i.val) + b := hpi.trans (hxL_eq i)
            have hWcop : Nat.Coprime p W := hq_copW.coprime_dvd_left hpq
            have hsubZ : (p : ℤ) ∣ (W : ℤ) * ((u : ℤ) - (xL : ℤ)) := by
              rw [show (W : ℤ) * ((u : ℤ) - (xL : ℤ)) = ((W * (u + i.val) + b : ℕ) : ℤ) - ((W * (xL + i.val) + b : ℕ) : ℤ) by push_cast; ring]
              exact dvd_sub (Int.ofNat_dvd.mpr h1) (Int.ofNat_dvd.mpr h2)
            have hux : (p : ℤ) ∣ (u : ℤ) - (xL : ℤ) := (Nat.isCoprime_iff_coprime.mpr hWcop).dvd_of_dvd_mul_left hsubZ
            have hxm : (p : ℤ) ∣ (xL : ℤ) - (Nat.mod xL q : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr ((Nat.mod_modEq xL q).of_dvd hpq))
            have hxlt : Nat.mod xL q < q := Nat.mod_lt xL (by omega : 0 < q)
            rw [← Int.ofNat_dvd, Nat.cast_sub (by omega)]
            push_cast
            rw [show (u : ℤ) + (q : ℤ) - (Nat.mod xL q : ℤ) = ((u : ℤ) - (xL : ℤ)) + ((xL : ℤ) - (Nat.mod xL q : ℤ)) + (q : ℤ) by ring]
            exact dvd_add (dvd_add hux hxm) (Int.ofNat_dvd.mpr hpq)
          · intro hall i
            have hgsq : Squarefree (Nat.gcd q (L i)) := hq_sq.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
            rw [squarefree_eq_prod_primeFactors hgsq]
            have hgen : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ∣ W * (u + i.val) + b) → (∏ r ∈ s, r) ∣ W * (u + i.val) + b := fun s => by
              induction s using Finset.induction_on with
              | empty => intro _; simp
              | @insert r s hrs ih =>
                intro hs; rw [Finset.prod_insert hrs]
                exact (Nat.Coprime.prod_right fun t ht => (Nat.coprime_primes (hs r (Finset.mem_insert_self _ _)).1
                  (hs t (Finset.mem_insert_of_mem ht)).1).mpr (fun h => hrs (h ▸ ht))).mul_dvd_of_dvd_of_dvd
                  (hs r (Finset.mem_insert_self _ _)).2 (ih fun t ht => hs t (Finset.mem_insert_of_mem ht))
            refine hgen _ fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpg := Nat.dvd_of_mem_primeFactors hp
            have hpq := hpg.trans (Nat.gcd_dvd_left _ _)
            have hpi := hpg.trans (Nat.gcd_dvd_right _ _)
            have h1 := Int.ofNat_dvd.mpr (hall p (Nat.mem_primeFactors.mpr ⟨hpp, hpq, by omega⟩) (hpi.trans (Finset.dvd_prod_of_mem L (Finset.mem_univ i))))
            have hxlt : Nat.mod xL q < q := Nat.mod_lt xL (by omega : 0 < q)
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1
            have hxm : (p : ℤ) ∣ (Nat.mod xL q : ℤ) - (xL : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr ((Nat.mod_modEq xL q).of_dvd hpq).symm)
            have hux : (p : ℤ) ∣ (u : ℤ) - (xL : ℤ) := by
              rw [show (u : ℤ) - (xL : ℤ) = ((u : ℤ) + (q : ℤ) - (Nat.mod xL q : ℤ)) + ((Nat.mod xL q : ℤ) - (xL : ℤ)) - (q : ℤ) by ring]
              exact dvd_sub (dvd_add h1 hxm) (Int.ofNat_dvd.mpr hpq)
            rw [← Int.ofNat_dvd]
            rw [show ((W * (u + i.val) + b : ℕ) : ℤ) = ((W * (xL + i.val) + b : ℕ) : ℤ) + (W : ℤ) * ((u : ℤ) - (xL : ℤ)) by push_cast; ring]
            exact dvd_add (Int.ofNat_dvd.mpr (hpi.trans (hxL_eq i))) (dvd_mul_of_dvd_right hux _)
        rw [hcop_iff, hdvd_iff]
      have hloc := major_arc_loc_sqf_eq (W := W) (b := b) (j := j) (a := a) (L := L) (xL := xL) q.primeFactors
        (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hq_copW.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩)
        (fun p hp hpa => (Nat.prime_of_mem_primeFactors hp).not_dvd_one (ha_cop.gcd_eq_one ▸ Nat.dvd_gcd hpa (Nat.dvd_of_mem_primeFactors hp)))
        1 (fun _ _ => Nat.coprime_one_left _) hLW hLpair hLj hxL_eq
        (fun p hp i hij hdiv => by
          have hpD := gt_D_of_mem_primeFactors_coprime hq_copW hp
          have hpos : 0 < ((i.val : ℤ) - (j.val : ℤ)).natAbs := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
          have hle := Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp hdiv)
          have := i.isLt; have := j.isLt; omega)
      dsimp only at hloc ⊢; rw [hq_S] at hloc
      rw [hfilt_eq, hloc]
      have htot_split : ((W.totient : ℝ) / ((W * Nat.lcm q Lall).totient : ℝ)) =
          (1 / (∏ i : Fin K, ((L i).totient : ℝ))) * ∏ p ∈ q.primeFactors, (if p ∣ Lall then (1 : ℝ) else 1 / (p.totient : ℝ)) := by
        have hW_lcm : Nat.Coprime W (Nat.lcm q Lall) := ((Nat.Coprime.mul_left hq_copW hLall_W).coprime_dvd_left (Nat.lcm_dvd_mul _ _)).symm
        have hlcm_eq : Nat.lcm q Lall = Lall * ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ Lall), p := by
          set q0 := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ Lall), p
          have hq0_dvd : q0 ∣ q := (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q)
          have hcop_l : Nat.Coprime Lall q0 := Nat.Coprime.prod_right fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2 |>.symm
          refine Nat.dvd_antisymm (Nat.lcm_dvd ?_ (dvd_mul_right Lall q0)) (hcop_l.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right _ _) (hq0_dvd.trans (Nat.dvd_lcm_left _ _)))
          rw [← hq_S, ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ Lall)]
          refine mul_dvd_mul ?_ (dvd_refl q0)
          have hgen : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ∣ Lall) → (∏ r ∈ s, r) ∣ Lall := fun s => by
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert r s hrs ih =>
              intro hs; rw [Finset.prod_insert hrs]
              exact (Nat.Coprime.prod_right fun t ht => (Nat.coprime_primes (hs r (Finset.mem_insert_self _ _)).1
                (hs t (Finset.mem_insert_of_mem ht)).1).mpr (fun h => hrs (h ▸ ht))).mul_dvd_of_dvd_of_dvd
                (hs r (Finset.mem_insert_self _ _)).2 (ih fun t ht => hs t (Finset.mem_insert_of_mem ht))
          exact hgen _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
        have hq0_sq : Squarefree (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ Lall), p) :=
          hq_sq.squarefree_of_dvd ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q))
        have hq0_cop : Nat.Coprime Lall (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ Lall), p) :=
          Nat.Coprime.prod_right fun p hp => ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2).symm
        have hL_tot : Lall.totient = ∏ i : Fin K, (L i).totient := by
          have hgen : ∀ s : Finset (Fin K), (∏ i ∈ s, L i).totient = ∏ i ∈ s, (L i).totient := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert i s his ih =>
              rw [Finset.prod_insert his, Finset.prod_insert his,
                Nat.totient_mul (Nat.Coprime.prod_right fun u hu => hLpair i u fun h => his (h ▸ hu)), ih]
          exact hgen Finset.univ
        have hq0_tot : ((∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ Lall), p).totient : ℝ) =
            ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ Lall), (p.totient : ℝ) := by
          have hgen : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) → ((∏ r ∈ s, r).totient : ℝ) = ∏ r ∈ s, (r.totient : ℝ) := fun s => by
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert r s hrs ih =>
              intro hs; rw [Finset.prod_insert hrs, Finset.prod_insert hrs,
                Nat.totient_mul (Nat.Coprime.prod_right fun t ht => (Nat.coprime_primes (hs r (Finset.mem_insert_self _ _)) (hs t (Finset.mem_insert_of_mem ht))).mpr (fun h => hrs (h ▸ ht))),
                Nat.cast_mul, ih fun t ht => hs t (Finset.mem_insert_of_mem ht)]
          exact hgen _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        rw [Nat.totient_mul hW_lcm, hlcm_eq, Nat.totient_mul hq0_cop, hL_tot, Nat.cast_mul, Nat.cast_mul, hq0_tot, Nat.cast_prod]
        rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ Lall),
          Finset.prod_congr rfl (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2), Finset.prod_const_one, one_mul,
          Finset.prod_congr rfl (fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2), Finset.prod_div_distrib, Finset.prod_const_one]
        have hWne : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (TZPS.primorial_pos D)).ne'
        field_simp [hWne]
      rw [htot_split, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod]; simp only [mul_assoc]; rw [← Finset.prod_mul_distrib]
      have hfac_p : ∀ (p : ℕ) (hp : p ∈ q.primeFactors),
          (((if p ∣ Lall then (1 : ℝ) else 1 / (p.totient : ℝ)) : ℝ) : ℂ) *
            (if p ∣ Lall then
              ∑ i ∈ Finset.univ.erase j, if p ∣ L i then phase (((Nat.mod (a * (((1 * (q / p) : ℕ) : ZMod p)⁻¹.val)) p : ℕ) : ℝ) * ((rootMod W b p : ℤ) - (i.val : ℤ) : ℤ) / (p : ℝ)) else 0
            else -phase (((Nat.mod (a * (((1 * (q / p) : ℕ) : ZMod p)⁻¹.val)) p : ℕ) : ℝ) * ((rootMod W b p : ℤ) - (j.val : ℤ) : ℤ) / (p : ℝ))) =
          ∑ opt : Option (Fin K), if (match opt with | none => True | some i => p ∣ L i) then coeffP ⟨p, hp⟩ opt else 0 := by
        intro p hp
        have hap_eq : Nat.mod (a * (((1 * (q / p) : ℕ) : ZMod p)⁻¹.val)) p = ap p := by dsimp [ap]; rw [if_pos hp, one_mul]
        rw [hap_eq, Fintype.sum_option]
        dsimp only [coeffP]; rw [ite_eq_left trivial]
        by_cases hpL : p ∣ Lall
        · rw [ite_eq_left hpL, ite_eq_left hpL, Complex.ofReal_one, one_mul]
          obtain ⟨i0, _, hi0⟩ := (Nat.prime_of_mem_primeFactors hp).prime.exists_mem_finset_dvd hpL
          have hi0_ne : i0 ≠ j := fun h => (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by rw [h, hLj] at hi0; exact hi0)
          have huniq : ∀ i : Fin K, p ∣ L i → i = i0 := fun i hi => by
            by_contra hne; exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one ((hLpair i i0 hne).gcd_eq_one ▸ Nat.dvd_gcd hi hi0)
          rw [Finset.sum_eq_single i0 (fun i _ hne => ite_eq_right fun hi => hne (huniq i hi))
            (fun h => absurd (Finset.mem_erase.mpr ⟨hi0_ne, Finset.mem_univ i0⟩) h), ite_eq_left hi0]
          have hitem : ∀ i : Fin K, p ∣ L i ↔ i = i0 := fun i => ⟨huniq i, fun h => h ▸ hi0⟩
          simp only [hitem, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hi0_ne, ite_false]
          ring
        · rw [ite_eq_right hpL, ite_eq_right hpL]
          have hno : ∀ i : Fin K, ¬ p ∣ L i := fun i hi => hpL (hi.trans (Finset.dvd_prod_of_mem L (Finset.mem_univ i)))
          simp only [hno, ite_false, Finset.sum_const_zero, add_zero]
          push_cast; ring
      rw [show (∏ p ∈ q.primeFactors,
          (((if p ∣ Lall then (1 : ℝ) else 1 / (p.totient : ℝ)) : ℝ) : ℂ) *
            (if p ∣ ∏ i : Fin K, L i then
              ∑ i ∈ Finset.univ.erase j, if p ∣ L i then phase (((Nat.mod (a * (((1 * (q / p) : ℕ) : ZMod p)⁻¹.val)) p : ℕ) : ℝ) * ((rootMod W b p : ℤ) - (i.val : ℤ) : ℤ) / (p : ℝ)) else 0
            else -phase (((Nat.mod (a * (((1 * (q / p) : ℕ) : ZMod p)⁻¹.val)) p : ℕ) : ℝ) * ((rootMod W b p : ℤ) - (j.val : ℤ) : ℤ) / (p : ℝ)))) =
          ∏ p : q.primeFactors,
            ∑ opt : Option (Fin K), if (match opt with | none => True | some i => (p : ℕ) ∣ L i) then coeffP p opt else 0 from by
          rw [← Finset.prod_coe_sort q.primeFactors]
          exact Finset.prod_congr rfl fun p _ => hfac_p p.1 p.2,
        Finset.prod_univ_sum (t := fun _ : q.primeFactors => (Finset.univ : Finset (Option (Fin K))))]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hmatch : (∀ p : q.primeFactors, match f p with | none => True | some i => (p : ℕ) ∣ L i) ↔
          ∀ i : Fin K, qtOf f i ∣ L i := by
        constructor
        · intro hall i
          have hgen : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ∣ L i) → (∏ r ∈ s, r) ∣ L i := fun s => by
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert r s hrs ih =>
              intro hs; rw [Finset.prod_insert hrs]
              exact (Nat.Coprime.prod_right fun t ht => (Nat.coprime_primes (hs r (Finset.mem_insert_self _ _)).1
                (hs t (Finset.mem_insert_of_mem ht)).1).mpr (fun h => hrs (h ▸ ht))).mul_dvd_of_dvd_of_dvd
                (hs r (Finset.mem_insert_self _ _)).2 (ih fun t ht => hs t (Finset.mem_insert_of_mem ht))
          refine hgen _ fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩; rw [dif_pos hp1] at hp2
          have hm := hall ⟨p, hp1⟩; rw [hp2] at hm
          exact ⟨Nat.prime_of_mem_primeFactors hp1, hm⟩
        · intro hall p; cases hfp : f p with
          | none => trivial
          | some i =>
            exact (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨p.2, by rw [dif_pos p.2, hfp]⟩)).trans (hall i)
      by_cases hm : ∀ i : Fin K, qtOf f i ∣ L i
      · rw [Finset.prod_congr rfl fun p _ => ite_eq_left (hmatch.mpr hm p), ite_eq_left ⟨hpair, hm⟩]; push_cast; ring
      · have hnm := mt hmatch.mp hm; push Not at hnm; obtain ⟨p, hp⟩ := hnm
        rw [Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp), ite_eq_right fun h => hm h.2]; simp
    · rw [dif_neg hpair]; symm; exact Finset.sum_eq_zero fun f _ => by rw [ite_eq_right fun h => hpair h.1, Complex.ofReal_zero, mul_zero]
  dsimp only
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he]
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have hf_bd : ∀ f ∈ Choices,
      ‖∑ d ∈ Tj, ∑ e ∈ Tj, (∏ p : q.primeFactors, coeffP p (f p)) *
        ((if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qtOf f i ∣ Nat.lcm (d i) (e i)) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0 : ℝ) : ℂ)‖ ≤
      12 * D2_diag R W j y / (q.totient : ℝ) * ∏ p : q.primeFactors, (if (f p).isNone then (1 : ℝ) else 32) := by
    intro f _
    rw [Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
      Finset.sum_congr rfl fun d _ => (Complex.ofReal_sum _ _).symm, ← Complex.ofReal_sum]
    change ‖(∏ p : q.primeFactors, coeffP p (f p)) * (cPhi K R W j lam (qtOf f) : ℂ)‖ ≤ _
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    by_cases hqt_j : ∀ p : q.primeFactors, f p ≠ some j
    · by_cases hle : ∏ i : Fin K, qtOf f i ≤ R ^ 2
      · have hq1_eq : ∏ i : Fin K, qtOf f i = ∏ p ∈ q.primeFactors.filter (fun p => if h : p ∈ q.primeFactors then (f ⟨p, h⟩).isSome else False), p := by
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) (fun i => q.primeFactors.filter (fun p => if h : p ∈ q.primeFactors then f ⟨p, h⟩ = some i else False)) :=
            fun u _ v _ huv => Finset.disjoint_left.mpr fun p hu hv => by
              have e1 := (Finset.mem_filter.mp hu).2; have e2 := (Finset.mem_filter.mp hv).2
              rw [dif_pos (Finset.mem_filter.mp hu).1] at e1 e2; rw [e1] at e2; exact huv (Option.some.inj e2)
          rw [← Finset.prod_biUnion hdisj]; congr 1; ext p
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨i, hp, h⟩; rw [dif_pos hp] at h ⊢; simp [hp, h]
          · rintro ⟨hp, h⟩; rw [dif_pos hp] at h
            cases hfp : f ⟨p, hp⟩ with
            | none => simp [hfp] at h
            | some i => exact ⟨i, hp, by rw [dif_pos hp, hfp]⟩
        have hqt_mem : qtOf f ∈ QTuple K (R ^ 2) W j := by
          have hq1_dvd : ∏ i : Fin K, qtOf f i ∣ q := hq1_eq ▸ (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_SqfTupleBox_iff.mpr fun i => ?_,
            hq_sq.squarefree_of_dvd hq1_dvd, hle⟩, ?_⟩
          · have hi_dvd : qtOf f i ∣ ∏ k : Fin K, qtOf f k := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
            have hi_pos : 1 ≤ qtOf f i := Nat.pos_of_dvd_of_pos (hi_dvd.trans hq1_dvd) (by omega)
            exact ⟨hi_pos, (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hq1_dvd (by omega)) hi_dvd).trans hle,
              hq_sq.squarefree_of_dvd (hi_dvd.trans hq1_dvd), hq_copW.coprime_dvd_left (hi_dvd.trans hq1_dvd)⟩
          · have hemp : q.primeFactors.filter (fun p => if h : p ∈ q.primeFactors then f ⟨p, h⟩ = some j else False) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun p hp => by rw [dif_pos hp]; exact hqt_j ⟨p, hp⟩
            dsimp only [qtOf]; rw [hemp, Finset.prod_empty]
        have hcphi := abs_cPhi_le hR hD10 (by omega) j y hy_supp hy_nn hy_dec hqt_mem
        set Ssome := q.primeFactors.filter (fun p => if h : p ∈ q.primeFactors then (f ⟨p, h⟩).isSome else False)
        set Snone := q.primeFactors.filter (fun p => if h : p ∈ q.primeFactors then (f ⟨p, h⟩).isNone else False)
        have hc_pt : ∀ p : q.primeFactors, ‖coeffP p (f p)‖ ≤ if (f p).isNone then 1 / ((p : ℕ).totient : ℝ) else 2 := fun p => by
          have hphi1 : (1 : ℝ) ≤ ((p : ℕ).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.prime_of_mem_primeFactors p.2).pos
          cases hfp : f p with
          | none => dsimp [coeffP]; simp [norm_div, norm_neg, norm_phase, Complex.norm_natCast]
          | some i =>
            dsimp [coeffP]
            change ‖if i = j then (0 : ℂ) else _‖ ≤ 2
            split_ifs
            · norm_num
            · refine (norm_add_le _ _).trans ?_
              rw [norm_phase, norm_div, norm_phase, Complex.norm_natCast]
              linarith [div_le_one (by linarith : (0 : ℝ) < ((p : ℕ).totient : ℝ)) |>.mpr hphi1]
        have hpf_some : (∏ i : Fin K, qtOf f i).primeFactors = Ssome := by
          rw [hq1_eq]; ext p
          have hne : (∏ r ∈ Ssome, r) ≠ 0 := (Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos).ne'
          simp only [Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true]
          exact ⟨fun ⟨hp, hd⟩ => by
            obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
            rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hpr],
            fun hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, Finset.dvd_prod_of_mem id hp⟩⟩
        have htot_split : ((∏ i : Fin K, qtOf f i).totient : ℝ) * ∏ p ∈ Snone, ((p : ℕ).totient : ℝ) = (q.totient : ℝ) := by
          have hdisj : Disjoint Ssome Snone := Finset.disjoint_left.mpr fun p h1 h2 => by
            have hp := (Finset.mem_filter.mp h1).1
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            rw [dif_pos hp] at e1 e2; cases hfv : f ⟨p, hp⟩ <;> rw [hfv] at e1 e2 <;> simp at e1 e2
          have hunion : Ssome ∪ Snone = q.primeFactors := by
            ext p; simp only [Ssome, Snone, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun hp => by rw [dif_pos hp, dif_pos hp]; cases hfv : f ⟨p, hp⟩ <;> simp [hp, hfv]⟩
          have hpt : ∀ T : Finset ℕ, T ⊆ q.primeFactors → ((∏ p ∈ T, p).totient : ℝ) = ∏ p ∈ T, (p.totient : ℝ) := fun T hT => by
            have hsqT : Squarefree (∏ p ∈ T, p) := hq_sq.squarefree_of_dvd ((Finset.prod_dvd_prod_of_subset T _ id hT).trans (Nat.prod_primeFactors_dvd q))
            rw [squarefree_totient_eq_prod hsqT, Nat.cast_prod]
            have hpfT : (∏ p ∈ T, p).primeFactors = T := by
              ext p; simp only [Nat.mem_primeFactors, ne_eq, hsqT.ne_zero, not_false_eq_true, and_true]
              exact ⟨fun ⟨hp, hd⟩ => by obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd; rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hT hr))).mp hpr],
                fun hp => ⟨Nat.prime_of_mem_primeFactors (hT hp), Finset.dvd_prod_of_mem id hp⟩⟩
            rw [hpfT]; exact Finset.prod_congr rfl fun p hp => by rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors (hT hp))]
          rw [hq1_eq, hpt Ssome (Finset.filter_subset _ _), ← Finset.prod_union hdisj, hunion,
            ← hpt q.primeFactors (Finset.Subset.refl _), ← squarefree_eq_prod_primeFactors hq_sq]
        have hprod_c := TZPS.prod_le_prod_nonneg (s := Finset.univ) (fun _ _ => norm_nonneg _) fun p _ => hc_pt p
        have hprod_c_eq : ∏ p : q.primeFactors, (if (f p).isNone then 1 / ((p : ℕ).totient : ℝ) else (2 : ℝ)) =
            (2 : ℝ) ^ Ssome.card / ∏ p ∈ Snone, (p.totient : ℝ) := by
          have hdisj : Disjoint Ssome Snone := Finset.disjoint_left.mpr fun p h1 h2 => by
            have hp := (Finset.mem_filter.mp h1).1
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            rw [dif_pos hp] at e1 e2; cases hfv : f ⟨p, hp⟩ <;> rw [hfv] at e1 e2 <;> simp at e1 e2
          have hunion : Ssome ∪ Snone = q.primeFactors := by
            ext p; simp only [Ssome, Snone, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun hp => by rw [dif_pos hp, dif_pos hp]; cases hfv : f ⟨p, hp⟩ <;> simp [hp, hfv]⟩
          let fc : ℕ → ℝ := fun p => if h : p ∈ q.primeFactors then (if (f ⟨p, h⟩).isNone then 1 / (p.totient : ℝ) else 2) else 1
          have hcoe1 : (∏ p : q.primeFactors, if (f p).isNone then 1 / ((p : ℕ).totient : ℝ) else 2) = ∏ p ∈ q.primeFactors, fc p := by
            rw [← Finset.prod_coe_sort q.primeFactors fc]
            exact Finset.prod_congr rfl fun p _ => by dsimp only [fc]; rw [dif_pos p.2]
          have hps : ∏ p ∈ Ssome, fc p = (2 : ℝ) ^ Ssome.card := by
            rw [← Finset.prod_const]
            refine Finset.prod_congr rfl fun p hp => ?_
            have h1 := Finset.mem_filter.mp hp
            dsimp only [fc]; rw [dif_pos h1.1]; rw [dif_pos h1.1] at h1
            cases hfp : f ⟨p, h1.1⟩ <;> simp [hfp] at h1 ⊢
          have hpn : ∏ p ∈ Snone, fc p = ∏ p ∈ Snone, (1 / (p.totient : ℝ)) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have h1 := Finset.mem_filter.mp hp
            dsimp only [fc]; rw [dif_pos h1.1]; rw [dif_pos h1.1] at h1
            exact ite_eq_left h1.2
          rw [hcoe1, ← hunion, Finset.prod_union hdisj, hps, hpn, Finset.prod_div_distrib, Finset.prod_const_one, one_div, div_eq_mul_inv]
        have hprod_32 : ∏ p : q.primeFactors, (if (f p).isNone then (1 : ℝ) else 32) = (32 : ℝ) ^ Ssome.card := by
          have hdisj : Disjoint Ssome Snone := Finset.disjoint_left.mpr fun p h1 h2 => by
            have hp := (Finset.mem_filter.mp h1).1
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            rw [dif_pos hp] at e1 e2; cases hfv : f ⟨p, hp⟩ <;> rw [hfv] at e1 e2 <;> simp at e1 e2
          have hunion : Ssome ∪ Snone = q.primeFactors := by
            ext p; simp only [Ssome, Snone, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun hp => by rw [dif_pos hp, dif_pos hp]; cases hfv : f ⟨p, hp⟩ <;> simp [hp, hfv]⟩
          let f32 : ℕ → ℝ := fun p => if h : p ∈ q.primeFactors then (if (f ⟨p, h⟩).isNone then (1 : ℝ) else 32) else 1
          have hcoe2 : (∏ p : q.primeFactors, if (f p).isNone then (1 : ℝ) else 32) = ∏ p ∈ q.primeFactors, f32 p := by
            rw [← Finset.prod_coe_sort q.primeFactors f32]
            exact Finset.prod_congr rfl fun p _ => by dsimp only [f32]; rw [dif_pos p.2]
          have hps : ∏ p ∈ Ssome, f32 p = (32 : ℝ) ^ Ssome.card := by
            rw [← Finset.prod_const]
            refine Finset.prod_congr rfl fun p hp => ?_
            have h1 := Finset.mem_filter.mp hp
            dsimp only [f32]; rw [dif_pos h1.1]; rw [dif_pos h1.1] at h1
            cases hfp : f ⟨p, h1.1⟩ <;> simp [hfp] at h1 ⊢
          have hpn : ∏ p ∈ Snone, f32 p = 1 := Finset.prod_eq_one fun p hp => by
            have h1 := Finset.mem_filter.mp hp
            dsimp only [f32]; rw [dif_pos h1.1]; rw [dif_pos h1.1] at h1
            exact ite_eq_left h1.2
          rw [hcoe2, ← hunion, Finset.prod_union hdisj, hps, hpn, mul_one]
        refine (mul_le_mul (hprod_c.trans_eq hprod_c_eq) hcphi (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [hpf_some, hprod_32, ← htot_split, show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]; ring
      · have hc0 : cPhi K R W j lam (qtOf f) = 0 := by
          unfold cPhi; refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun e he => ite_eq_right fun ⟨_, hall⟩ => hle ?_
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2
          have hd' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
          have he' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
          exact (Nat.le_of_dvd (Finset.prod_pos fun i _ => Nat.lcm_pos (hd' i).1 (he' i).1)
            (Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ fun i _ => hall i)).trans
            ((Finset.prod_le_prod' fun i _ => Nat.le_of_dvd (Nat.mul_pos (hd' i).1 (he' i).1) (Nat.lcm_dvd_mul _ _)).trans
              (by rw [Finset.prod_mul_distrib, sq]; exact Nat.mul_le_mul h1 h2))
        rw [hc0, abs_zero, mul_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))) (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun p _ => by split_ifs <;> positivity)
    · push Not at hqt_j; obtain ⟨p, hpj⟩ := hqt_j
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by dsimp [coeffP]; rw [hpj]; simp), zero_mul]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))) (Nat.cast_nonneg _))
        (Finset.prod_nonneg fun p _ => by split_ifs <;> positivity)
  refine (Finset.sum_le_sum hf_bd).trans ?_
  rw [← Finset.mul_sum, ← Finset.prod_univ_sum (t := fun _ : q.primeFactors => (Finset.univ : Finset (Option (Fin K))))
    (f := fun (_ : q.primeFactors) (o : Option (Fin K)) => if o.isNone then (1 : ℝ) else 32)]
  have hone : ∀ _ : q.primeFactors, (∑ o : Option (Fin K), if o.isNone then (1 : ℝ) else 32) = 1 + 32 * (K : ℝ) := fun _ => by
    rw [Fintype.sum_option]; simp [mul_comm]
  rw [Finset.prod_congr rfl fun p _ => hone p, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hD2_nn : 0 ≤ D2_diag R W j y := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h33_base : 1 + 32 * (K : ℝ) ≤ 33 * (K : ℝ) := by linarith
  have h33_pow10 : (2 * (33 * (K : ℝ))) ^ 10 ≤ (230 * (K : ℝ)) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
  have h33 : (1 + 32 * (K : ℝ)) ^ q.primeFactors.card / (q.totient : ℝ) ≤ (q : ℝ) ^ (-(9 / 10 : ℝ)) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h33_base _) (Nat.cast_nonneg _)).trans
      (omega_div_totient_le_rpow (C := 33 * (K : ℝ)) (by linarith) (by linarith) (by omega) hq_sq hq_copW)
  have hq_gtD : (D : ℝ) ≤ (q : ℝ) := by
    have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨p, hp⟩ := hne
    exact_mod_cast (gt_D_of_mem_primeFactors_coprime hq_copW hp).le.trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
  have hqD : (q : ℝ) ^ (-(9 / 10 : ℝ)) ≤ (D : ℝ) ^ (-(9 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < D by omega)) hq_gtD (by norm_num)
  have htot := h33.trans hqD
  have hmul := mul_le_mul_of_nonneg_left htot (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hD2_nn)
  linarith [show 12 * D2_diag R W j y / (q.totient : ℝ) * (1 + 32 * (K : ℝ)) ^ q.primeFactors.card =
    12 * D2_diag R W j y * ((1 + 32 * (K : ℝ)) ^ q.primeFactors.card / (q.totient : ℝ)) by ring]


end

end MatomakiShao2017
