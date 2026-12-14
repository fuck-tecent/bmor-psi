import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.PolynomialFourierTransference
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterWeight
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterDivisorMoment
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterFourier
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterMajorArc
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterMinorArc

namespace MatomakiShao2017

open Finset BigOperators Real TZPS MaynardExpCluster PrimeLocalCompatibleColors

noncomputable section

set_option maxHeartbeats 2400000 in
/-- Fourier uniformity `‖F (clusterNu - 1) r‖ ≤ ε_dec` uniformly in `b, j, r`. -/
theorem cluster_nu_fourier_decay {K D R0 : ℕ} {B τ ε ε_dec : ℝ}
    (hK12 : 10 ^ 12 ≤ K) (hD10 : 10 ≤ D) (hD_K10 : (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ))
    (hD_eps : 8 * (D : ℝ) ^ (-(9 / 10 : ℝ)) ≤ (ε_dec / 4) / 2)
    (hD64 : Nat.ceil (64 / ε) * 2 ^ (4 * K * K) ≤ D)
    (_hR0_100 : 100 ≤ R0) (hBpos : 0 < B) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    (hε0 : 0 < ε) (hε960 : ε ≤ 1 / 960) (hε_dec : 0 < ε_dec) :
    ∃ M_four : ℕ, ∀ M : ℕ, M_four ≤ M → [NeZero M] →
      ∀ b : ℕ, 1 ≤ b → b < TZPS.primorial D → Nat.Coprime b (TZPS.primorial D) →
        ∀ (j : Fin K) (r : ZMod M),
          ‖PolynomialTransfer.F (fun x => clusterNu K D b B τ M j x - 1) r‖ ≤ ε_dec := by
  set W := TZPS.primorial D
  obtain ⟨hW2, _, _⟩ := primorial_props (by omega : 2 ≤ D)
  have hKD : K ≤ D := k_le_D_of_bound (by omega) hD_K10
  obtain ⟨C_grh, hC_grh, hgrh_raw⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := fun q a X => hgrh_raw q a X
  obtain ⟨N_v, hv_raw⟩ := Filter.eventually_atTop.mp OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound
  set C_all : ℝ := (1 + C_grh) * (1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ)) * (10 : ℝ) ^ 20 / ε_dec
  have hCall_pos : 0 < C_all := by positivity
  set M_four := max (max N_v (2 ^ 2000)) (max ((8 * W + K + 10) ^ 50) ((Nat.ceil C_all + 2) ^ 100))
  refine ⟨M_four, fun M hM _ b hb1 hbW hbc j r => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hW2r : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW2
  have hWpos : (0 : ℝ) < (W : ℝ) := by linarith
  have hφpos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < W by omega)
  have hKM : K < M := by
    have : 8 * W + K + 10 ≤ (8 * W + K + 10) ^ 50 := Nat.le_self_pow (by decide) _
    omega
  have hjM : j.val < M := j.isLt.trans hKM
  set R := Nat.floor ((M : ℝ) ^ (1 / 1000 : ℝ))
  have hR2 : 2 ≤ R := by
    refine Nat.le_floor ?_
    have h1 : (2 : ℝ) ^ 1000 ≤ (M : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 1000 ≤ 2000) |>.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hM)))
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have hR_le : (R : ℝ) ≤ (M : ℝ) ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  set y := yMaynard W B τ R
  set lam := lambdaOfY K R W y
  have hlam : ∑ d ∈ TupleBox K R W, |lam d| ≤ (R : ℝ) ^ 5 :=
    sum_abs_lambdaOfY_le_pow5 (by omega) hKD (fun _ hr => yMaynard_supp hr) (abs_yMaynard_le_one hBpos.le hτ0.le hR2)
  set D2 := D2_diag R W j y
  have hD2_1 : 1 ≤ D2 := one_le_D2_diag_yMaynard hBpos.le hτ0.le hR2 j
  have hQ2_lo : (1 - ε) * D2 ≤ Q2 R W j lam :=
    Q2_lower_eps (by omega) hε0 (by linarith) hD64 j y (fun _ hr => yMaynard_supp hr)
      (yMaynard_nonneg hBpos.le hR2) (yMaynard_dec hBpos.le hR2)
  have hQ2_half : D2 / 2 ≤ Q2 R W j lam := by nlinarith
  have hQ2_pos : 0 < Q2 R W j lam := by linarith
  have hinvQ2 : 1 / Q2 R W j lam ≤ 2 := by rw [div_le_iff₀ hQ2_pos]; linarith
  have hCall_le : C_all ≤ (M : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : C_all ≤ ((Nat.ceil C_all + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil C_all]
    have h2 : (((Nat.ceil C_all + 2 : ℕ) : ℝ)) ^ 100 ≤ (M : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3; norm_num at h3
    exact h1.trans (by push_cast; exact h3)
  set α : ℝ := -(r.val : ℝ) / (M : ℝ)
  have hF_rew : PolynomialTransfer.F (fun x => clusterNu K D b B τ M j x - 1) r =
      ((1 / (M : ℝ) : ℝ) : ℂ) *
        ((((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam : ℝ) : ℂ) *
          ∑ x ∈ Finset.range M,
            (if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
              ((Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x : ℝ) : ℂ) else 0) *
              phase (α * (x : ℝ)) -
          ∑ x ∈ Finset.range M, phase (α * (x : ℝ))) := by
    unfold PolynomialTransfer.F PolynomialTransfer.C
    have hz : ∀ g : ℕ → ℂ, ∑ x : ZMod M, g x.val = ∑ x ∈ Finset.range M, g x := fun g => by
      have himg : (Finset.univ : Finset (ZMod M)).image ZMod.val = Finset.range M := by
        ext n; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨by rintro ⟨x, rfl⟩; exact x.val_lt, fun hn => ⟨(n : ZMod M), ZMod.val_natCast_of_lt hn⟩⟩
      rw [← himg, Finset.sum_image (fun a _ b _ h => ZMod.val_injective M h)]
    have hch : ∀ x : ZMod M, PolynomialTransfer.ch r x = phase (α * (x.val : ℝ)) := fun x => by
      rw [ch_eq_phase]; congr 1; dsimp [α]; ring
    have hcast : ∀ x : ZMod M, clusterNu K D b B τ M j x = clusterNu K D b B τ M j (x.val : ZMod M) := fun x => by
      rw [ZMod.natCast_zmod_val]
    simp_rw [hch]
    rw [Finset.sum_congr rfl fun x _ => by rw [hcast x]]
    rw [hz (fun x => ((clusterNu K D b B τ M j (x : ZMod M) - 1 : ℝ) : ℂ) * phase (α * (x : ℝ)))]
    push_cast; rw [div_eq_inv_mul, one_div]; congr 1
    have hpt : ∀ x ∈ Finset.range M,
        (((clusterNu K D b B τ M j (x : ZMod M) : ℝ) : ℂ) - 1) * phase (α * (x : ℝ)) =
        (((W.totient : ℝ) : ℂ) / ((W : ℝ) : ℂ) / (Q2 R W j lam : ℂ)) *
          ((if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
            (((Real.log ((W * (x + j.val) + b : ℕ) : ℝ) : ℂ) * (wExcl K R W b lam j x : ℂ))) else 0) *
            phase (α * (x : ℝ))) - phase (α * (x : ℝ)) := fun x hx => by
      have hxv : ((x : ZMod M)).val = x := ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)
      dsimp [clusterNu]; rw [hxv]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_mul]
  rw [hF_rew]
  set S_P := ∑ x ∈ Finset.range M,
    (if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
      ((Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x : ℝ) : ℂ) else 0) * phase (α * (x : ℝ))
  set S_L := ∑ x ∈ Finset.range M,
    ((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) * phase (α * (x : ℝ))
  set cnorm : ℝ := (W.totient : ℝ) / (W : ℝ) / Q2 R W j lam
  have hcnorm_le : cnorm ≤ 2 := by
    have : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr (by exact_mod_cast Nat.totient_le W)
    dsimp [cnorm]; rw [div_le_iff₀ hQ2_pos]; linarith
  have hdiff_PL : ‖((1 / (M : ℝ) : ℝ) : ℂ) * ((cnorm : ℂ) * (S_P - S_L))‖ ≤ ε_dec / 8 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hp := sum_prime_sub_vonMangoldt_le (by omega) (by omega) (by omega) hb1 hbW hjM hlam
      (Finset.range M) (Finset.Subset.refl _) (fun x => phase (α * (x : ℝ))) (fun _ => (norm_phase _).le)
    have hR11 : (R : ℝ) ^ 11 ≤ (M : ℝ) ^ (11 / 1000 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 11).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)
    have hlog := log_le_inv_rpow (u := 3 * (W : ℝ) * (M : ℝ)) (c := 1 / 100) (by positivity) (by norm_num)
    rw [Real.mul_rpow (by positivity) hMpos.le] at hlog
    have h3W_sq : Real.sqrt (3 * (W : ℝ)) * (3 * (W : ℝ)) ^ (1 / 100 : ℝ) ≤ (3 * (W : ℝ)) ^ 2 := by
      have h3W1 : (1 : ℝ) ≤ 3 * (W : ℝ) := by exact_mod_cast (show 1 ≤ 3 * W by omega)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_le h3W1 (by norm_num : 1 / 2 + 1 / 100 ≤ (2 : ℝ))).trans_eq (by norm_num)
    have hsqrt_eq : Real.sqrt ((3 * W * M : ℕ) : ℝ) = Real.sqrt (3 * (W : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (M : ℝ)]
    have hbd1 : 1 / (M : ℝ) * (cnorm * ‖S_P - S_L‖) ≤ 800 * (3 * (W : ℝ)) ^ 2 * (M : ℝ) ^ (-(479 / 1000 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hcnorm_le hp (norm_nonneg _) (by norm_num)) (by positivity : 0 ≤ 1 / (M : ℝ))
      rw [hsqrt_eq] at h1
      refine h1.trans ?_
      have hm1 : (R : ℝ) ^ 11 * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) / (M : ℝ) ≤ (M : ℝ) ^ (-(479 / 1000 : ℝ)) := by
        have hstep := mul_le_mul_of_nonneg_right hR11 (show 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) / (M : ℝ) by positivity)
        have heq1 : (R : ℝ) ^ 11 * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) / (M : ℝ) =
            (R : ℝ) ^ 11 * ((M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) / (M : ℝ)) := by ring
        have heq2 : (M : ℝ) ^ (11 / 1000 : ℝ) * ((M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) / (M : ℝ)) =
            (M : ℝ) ^ (-(479 / 1000 : ℝ)) := by
          rw [mul_div_assoc', ← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_sub_one hMpos.ne']; norm_num
        linarith only [hstep, heq1, heq2]
      have hpos_r : 0 ≤ Real.sqrt (3 * (W : ℝ)) * (3 * (W : ℝ)) ^ (1 / 100 : ℝ) := by positivity
      calc 1 / (M : ℝ) * (2 * (4 * (R : ℝ) ^ 11 * (Real.sqrt (3 * (W : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) * Real.log (3 * (W : ℝ) * (M : ℝ))))
          ≤ 1 / (M : ℝ) * (2 * (4 * (R : ℝ) ^ 11 * (Real.sqrt (3 * (W : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) * ((1 / (1 / 100)) * ((3 * (W : ℝ)) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)) (by positivity)
        _ = 800 * (Real.sqrt (3 * (W : ℝ)) * (3 * (W : ℝ)) ^ (1 / 100 : ℝ)) * ((R : ℝ) ^ 11 * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 800 * (3 * (W : ℝ)) ^ 2 * (M : ℝ) ^ (-(479 / 1000 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3W_sq (by norm_num)) hm1 (by positivity) (by positivity)
    have hpow_le : (M : ℝ) ^ (-(479 / 1000 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hcoef_le : 800 * (3 * (W : ℝ)) ^ 2 ≤ C_all * (ε_dec / 8) := by
      dsimp [C_all]; field_simp [hε_dec.ne']
      have h1 : (1 : ℝ) ≤ 1 + C_grh := by linarith
      have h2 : (1 : ℝ) ≤ 1 + (K : ℝ) := by linarith
      have h12 : (1 : ℝ) ≤ (1 + C_grh) * (1 + (K : ℝ)) := one_le_mul_of_one_le_of_one_le h1 h2
      have hW23 : (W : ℝ) ^ 2 ≤ (1 + (W : ℝ)) ^ 3 := by nlinarith [sq_nonneg (W : ℝ), hWpos]
      nlinarith [h12, hW23]
    have hinv_m : C_all * (M : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hMpos.le, mul_inv_le_iff₀ (by positivity), one_mul]; exact hCall_le
    nlinarith [hbd1, mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 800 * (3 * (W : ℝ)) ^ 2),
      mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hMpos.le (-(1 / 100 : ℝ)))]
  have hsplit : ((1 / (M : ℝ) : ℝ) : ℂ) * ((cnorm : ℂ) * S_P - ∑ x ∈ Finset.range M, phase (α * (x : ℝ))) =
      ((1 / (M : ℝ) : ℝ) : ℂ) * ((cnorm : ℂ) * (S_P - S_L)) +
      ((1 / (M : ℝ) : ℝ) : ℂ) * ((cnorm : ℂ) * S_L - ∑ x ∈ Finset.range M, phase (α * (x : ℝ))) := by ring
  rw [hsplit]
  suffices hmain : ‖((1 / (M : ℝ) : ℝ) : ℂ) * ((cnorm : ℂ) * S_L - ∑ x ∈ Finset.range M, phase (α * (x : ℝ)))‖ ≤ 7 * ε_dec / 8 from
    (norm_add_le _ _).trans (by linarith)
  set Q_dir := Nat.floor ((M : ℝ) ^ (2 / 5 : ℝ))
  have hM25_ge2 : (2 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
    have h1 : (2 : ℝ) ^ 5 ≤ (M : ℝ) ^ 2 := by exact_mod_cast (show 32 ≤ M ^ 2 by nlinarith)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hMpos.le] at h2
    norm_num at h2; exact h2
  have hQdir_2 : 2 ≤ Q_dir := Nat.le_floor hM25_ge2
  obtain ⟨aZ, q, hq1, hq_le, haZ_cop, hdir⟩ := dirichlet_approx α Q_dir (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set β : ℝ := α - (aZ : ℝ) / (q : ℝ)
  have hsum_zero_of_ne : r ≠ 0 → ∑ x ∈ Finset.range M, phase (α * (x : ℝ)) = 0 := fun hr0 => by
    have hnd : ¬ (M : ℤ) ∣ (r.val : ℤ) := fun hd => hr0 <| (ZMod.val_eq_zero r).mp <|
      Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hd) r.val_lt
    have ho := phase_orthog (show 1 ≤ M by omega) (r.val : ℤ)
    rw [ite_eq_right hnd, mul_eq_zero] at ho
    have hne : ((1 / (M : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 / (M : ℝ) ≠ 0 by positivity)
    have h0 := ho.resolve_left hne
    exact (Finset.sum_congr rfl fun x _ => by dsimp [α]; congr 1; push_cast; ring).trans h0
  have hr0_imp_q1 : r = 0 → q = 1 ∧ β = 0 := fun hr0 => by
    have hα0 : α = 0 := by simp [α, hr0]
    dsimp only [β] at hdir
    rw [show 1 / ((q : ℝ) * (Q_dir : ℝ)) = (1 / (Q_dir : ℝ)) / (q : ℝ) by ring] at hdir
    rw [hα0, zero_sub, abs_neg, abs_div, abs_of_pos hq_pos, div_le_div_iff_of_pos_right hq_pos] at hdir
    have ha0 : aZ = 0 := by
      have hlt : |(aZ : ℝ)| < 1 := hdir.trans_lt (by rw [div_lt_one (by exact_mod_cast (show 0 < Q_dir by omega))]; exact_mod_cast hQdir_2)
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    subst ha0
    have hqeq : q = 1 := by
      have hu : IsUnit (q : ℤ) := isCoprime_zero_left.mp haZ_cop
      rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega
    exact ⟨hqeq, by simp [β, hα0]⟩
  have hgrh_err_bd : (R : ℝ) ^ 10 * (9 * (M : ℝ) ^ (1 / 5 : ℝ)) *
      (2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) *
        (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 +
        2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4) ≤ (M : ℝ) * (ε_dec / 8) := by
    have hR10 : (R : ℝ) ^ 10 ≤ (M : ℝ) ^ (1 / 100 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 10).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)
    have hbig : 6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ) ≤ (6 * (W : ℝ) * (M : ℝ)) ^ 2 := by nlinarith
    have hlog := log_le_inv_rpow (u := 6 * (W : ℝ) * (M : ℝ)) (c := 1 / 100) (by positivity) (by norm_num)
    have hlog_nn : 0 ≤ Real.log (6 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith)
    have hlog_sq : (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 ≤ 40000 * (6 * (W : ℝ) * (M : ℝ)) ^ (1 / 50 : ℝ) := by
      have h1 : Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ)) ≤ 2 * Real.log (6 * (W : ℝ) * (M : ℝ)) := by
        rw [show (2 : ℝ) * Real.log (6 * (W : ℝ) * (M : ℝ)) = Real.log ((6 * (W : ℝ) * (M : ℝ)) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (by positivity) hbig
      have h6wm1 : (1 : ℝ) ≤ 6 * (W : ℝ) * (M : ℝ) := by nlinarith only [hW2r, hM1]
      have h6wm2 : (1 : ℝ) ≤ 6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ) := by nlinarith only [h6wm1, hW2r, hM1]
      have h2 := pow_le_pow_left₀ (Real.log_nonneg h6wm2) (h1.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) 2
      refine h2.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((6 * (W : ℝ) * (M : ℝ)) ^ (1 / 100 : ℝ)), ← Real.rpow_mul (by positivity)]; norm_num; ring
    have hsqrt_le : Real.sqrt ((3 * W * M : ℕ) : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (M : ℝ)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hW2r]⟩) (by positivity)
    have hlog1_le : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 100 * (6 * (W : ℝ) * (M : ℝ)) ^ (1 / 50 : ℝ) := by
      have h1 : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ Real.log (6 * (W : ℝ) * (M : ℝ)) := Real.log_le_log (by positivity) (by nlinarith)
      have h2 : (6 * (W : ℝ) * (M : ℝ)) ^ (1 / 100 : ℝ) ≤ (6 * (W : ℝ) * (M : ℝ)) ^ (1 / 50 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
      linarith
    have h6W : (6 * (W : ℝ)) ^ (1 / 50 : ℝ) ≤ 6 * (W : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
    have h6WM : (6 * (W : ℝ) * (M : ℝ)) ^ (1 / 50 : ℝ) ≤ 6 * (W : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hMpos.le]
      exact mul_le_mul_of_nonneg_right h6W (by positivity)
    have hM50 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have hMhalf : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have hbr : 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) *
        (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 +
        2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4 ≤
        2000000 * (1 + C_grh) * (1 + (W : ℝ)) ^ 2 * (M : ℝ) ^ (13 / 25 : ℝ) := by
      have hm_eq : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ) = (M : ℝ) ^ (13 / 25 : ℝ) := by
        rw [← Real.rpow_add hMpos]; norm_num
      have htA : 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 ≤
          1440000 * C_grh * (W : ℝ) ^ 2 * (M : ℝ) ^ (13 / 25 : ℝ) := by
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * C_grh by positivity)) (hlog_sq.trans (mul_le_mul_of_nonneg_left h6WM (by norm_num)))
          (sq_nonneg _) (by positivity)
        refine h1.trans_eq ?_; rw [← hm_eq]; ring
      have hM50_13 : (M : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) ^ (13 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      have h1_13 : (1 : ℝ) ≤ (M : ℝ) ^ (13 / 25 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have htB : 2 * Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 1200 * (W : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hM50_13 (show 0 ≤ 6 * (W : ℝ) by positivity)
        linarith only [hlog1_le, h6WM, this]
      have hc1 : C_grh * (W : ℝ) ^ 2 ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 2 :=
        mul_le_mul (by linarith only) (by nlinarith only [hW2r]) (sq_nonneg _) (by linarith only [hC_grh])
      have hc2 : (W : ℝ) ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 2 :=
        (show (W : ℝ) ≤ (1 + (W : ℝ)) ^ 2 by nlinarith only [hW2r]).trans (le_mul_of_one_le_left (by positivity) (by linarith only [hC_grh]))
      have hc3 : (1 : ℝ) ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 2 :=
        (show (1 : ℝ) ≤ (1 + (W : ℝ)) ^ 2 by nlinarith only [hW2r]).trans (le_mul_of_one_le_left (by positivity) (by linarith only [hC_grh]))
      nlinarith only [htA, htB, hc1, hc2, hc3, h1_13]
    have hexp : (R : ℝ) ^ 10 * (9 * (M : ℝ) ^ (1 / 5 : ℝ)) * (M : ℝ) ^ (13 / 25 : ℝ) ≤ 9 * (M : ℝ) ^ (73 / 100 : ℝ) := by
      rw [mul_assoc]
      have := mul_le_mul_of_nonneg_right hR10 (by positivity : 0 ≤ 9 * (M : ℝ) ^ (1 / 5 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ))
      exact this.trans_eq (by
        rw [show (M : ℝ) ^ (1 / 100 : ℝ) * (9 * (M : ℝ) ^ (1 / 5 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ)) =
          9 * ((M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 5 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ)) by ring,
          ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; norm_num)
    have hprod := mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ (R : ℝ) ^ 10 * (9 * (M : ℝ) ^ (1 / 5 : ℝ)))
    have hMgap : (M : ℝ) ^ (73 / 100 : ℝ) * C_all ≤ (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hCall_le (by positivity : 0 ≤ (M : ℝ) ^ (73 / 100 : ℝ))
      rw [← Real.rpow_add hMpos] at this
      exact this.trans ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _))
    have hconst : 9 * (2000000 * (1 + C_grh) * (1 + (W : ℝ)) ^ 2) ≤ C_all * (ε_dec / 8) := by
      dsimp [C_all]; field_simp [hε_dec.ne']
      have h1 : (1 : ℝ) ≤ 1 + (K : ℝ) := by linarith
      have h2 : (1 + (W : ℝ)) ^ 2 ≤ (1 + (W : ℝ)) ^ 3 := by nlinarith
      nlinarith [sq_nonneg (1 + (W : ℝ))]
    calc (R : ℝ) ^ 10 * (9 * (M : ℝ) ^ (1 / 5 : ℝ)) * _
        ≤ (2000000 * (1 + C_grh) * (1 + (W : ℝ)) ^ 2) * ((R : ℝ) ^ 10 * (9 * (M : ℝ) ^ (1 / 5 : ℝ)) * (M : ℝ) ^ (13 / 25 : ℝ)) := by linarith only [hprod]
      _ ≤ (9 * (2000000 * (1 + C_grh) * (1 + (W : ℝ)) ^ 2)) * (M : ℝ) ^ (73 / 100 : ℝ) :=
          (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
      _ ≤ (C_all * (ε_dec / 8)) * (M : ℝ) ^ (73 / 100 : ℝ) := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ ≤ (M : ℝ) * (ε_dec / 8) := le_trans (by ring_nf; rfl) (mul_le_mul_of_nonneg_right hMgap (by positivity))
  by_cases hmaj : (q : ℝ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) ∧ |β| ≤ (M : ℝ) ^ (1 / 5 : ℝ) / ((q : ℝ) * (M : ℝ))
  · have hpi_le : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have hph_eq : ∀ x : ℕ, phase (α * (x : ℝ)) = phase (β * (x : ℝ)) := fun x => by
        have : α * (x : ℝ) = β * (x : ℝ) + ((aZ * (x : ℤ) : ℤ) : ℝ) := by dsimp [β]; push_cast; ring
        rw [this, phase_add_int]
      have hrew : (cnorm : ℂ) * S_L - ∑ x ∈ Finset.range M, phase (α * (x : ℝ)) =
          ((1 / Q2 R W j lam : ℝ) : ℂ) * ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
            ∑ x ∈ Finset.range M, ((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) *
              phase (β * (x : ℝ)) -
            (Q2 R W j lam : ℂ) * ∑ x ∈ Finset.range M, phase (β * (x : ℝ))) := by
        dsimp [cnorm, S_L]
        simp_rw [hph_eq]; push_cast; field_simp [hQ2_pos.ne']
      rw [hrew, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hq1_bd := sum_wExcl_vonMangoldt_q1 (by omega) hKD (by omega) (by omega) hb1 hbW hbc hjM hlam hC_grh hgrh (β := β)
      have hfac1 : 1 + 2 * Real.pi * (M : ℝ) * |β| ≤ 9 * (M : ℝ) ^ (1 / 5 : ℝ) := by
        have hb1' : (M : ℝ) * |β| ≤ (M : ℝ) ^ (1 / 5 : ℝ) := by
          have := hmaj.2; simp only [Nat.cast_one, one_mul] at this
          exact (le_div_iff₀' hMpos).mp this
        have hM15 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
        have hmul : 2 * Real.pi * ((M : ℝ) * |β|) ≤ 8 * (M : ℝ) ^ (1 / 5 : ℝ) := mul_le_mul hpi_le hb1' (by positivity) (by norm_num)
        linarith only [hmul, hM15]
      have hR2_le_M : (R : ℝ) ^ 2 ≤ (M : ℝ) :=
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2).trans_eq
          (show ((M : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (M : ℝ) ^ (1 / 500 : ℝ) by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _))
      have hlog_m : (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (M : ℝ))) ^ 2 ≤
          (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 := by
        have hR2_nn : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ R ^ 2 by nlinarith only [hR2])
        have h6wr : (1 : ℝ) ≤ 6 * (W : ℝ) * (R : ℝ) ^ 2 := by nlinarith only [hW2r, hR2_nn]
        have hwm : (1 : ℝ) ≤ (W : ℝ) * (M : ℝ) := by nlinarith only [hW2r, hM1]
        have hge1 : (1 : ℝ) ≤ 6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (M : ℝ) := by nlinarith only [h6wr, hwm]
        exact pow_le_pow_left₀ (Real.log_nonneg hge1)
          (Real.log_le_log (by positivity) (by
            have h6wwm : (0 : ℝ) ≤ 6 * (W : ℝ) * (W : ℝ) * (M : ℝ) := by positivity
            nlinarith only [hR2_le_M, h6wwm])) 2
      have hlog_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith only [hW2r, hM1])
      have hbr_le : 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (M : ℝ))) ^ 2 +
            2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4 ≤
          2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 +
            2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4 := by
        have := mul_le_mul_of_nonneg_left hlog_m (show 0 ≤ 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) by positivity)
        linarith only [this]
      have hcomb := hq1_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by positivity)) hbr_le (by positivity) (by positivity))
      have hfin := hcomb.trans hgrh_err_bd
      rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
      have hq2m := mul_le_mul_of_nonneg_left hfin (show 0 ≤ 1 / Q2 R W j lam by positivity)
      have h2m := mul_le_mul_of_nonneg_right hinvQ2 (show 0 ≤ (M : ℝ) * (ε_dec / 8) by positivity)
      exact (hq2m.trans h2m).trans (by linarith only [mul_pos hMpos hε_dec])
    · have hq_gt1 : 1 < q := by omega
      have hr_ne : r ≠ 0 := fun hr0 => hq_eq1 (hr0_imp_q1 hr0).1
      rw [hsum_zero_of_ne hr_ne, sub_zero]
      set a : ℕ := (aZ % (q : ℤ)).toNat
      have ha_lt : a < q := by
        have h1 := Int.emod_lt_of_pos aZ (by exact_mod_cast (show 0 < q by omega) : (0 : ℤ) < (q : ℤ))
        have h2 := Int.emod_nonneg aZ (by exact_mod_cast (show q ≠ 0 by omega) : (q : ℤ) ≠ 0)
        omega
      have ha_cast : (a : ℤ) = aZ % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg aZ (by exact_mod_cast (show q ≠ 0 by omega)))
      have ha_cop : Nat.Coprime a q := by
        rw [← Nat.isCoprime_iff_coprime, ha_cast]
        obtain ⟨u, v, huv⟩ := haZ_cop
        exact ⟨u, u * (aZ / (q : ℤ)) + v, by
          calc u * (aZ % (q : ℤ)) + (u * (aZ / (q : ℤ)) + v) * (q : ℤ)
              = u * ((q : ℤ) * (aZ / (q : ℤ)) + aZ % (q : ℤ)) + v * (q : ℤ) := by ring
            _ = u * aZ + v * (q : ℤ) := by rw [Int.mul_ediv_add_emod]
            _ = 1 := huv⟩
      have hph_split : ∀ x : ℕ, phase (α * (x : ℝ)) = phase ((a : ℝ) * (x : ℝ) / (q : ℝ)) * phase (β * (x : ℝ)) := fun x => by
        rw [← phase_add]
        have hdiv_mod : (aZ : ℝ) = (q : ℝ) * ((aZ / (q : ℤ) : ℤ) : ℝ) + (a : ℝ) := by
          have := Int.mul_ediv_add_emod aZ (q : ℤ); rw [← ha_cast] at this; exact_mod_cast this.symm
        have harg : α * (x : ℝ) = ((a : ℝ) * (x : ℝ) / (q : ℝ) + β * (x : ℝ)) + (((aZ / (q : ℤ)) * (x : ℤ) : ℤ) : ℝ) := by
          dsimp [β]; rw [hdiv_mod]; push_cast; field_simp [hq_pos.ne']; ring
        rw [harg, phase_add_int]
      set Tj := (TupleBox K R W).filter (fun d => d j = 1)
      set S_main : ℂ := ∑ d ∈ Tj, ∑ e ∈ Tj,
        if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          let L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
          let Lall := ∏ i : Fin K, L i
          ((lam d * lam e * ((W.totient : ℝ) / ((W * Nat.lcm q Lall).totient : ℝ)) : ℝ) : ℂ) *
            ∑ u ∈ (Finset.range q).filter (fun u =>
              (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q),
              phase ((a : ℝ) * (u : ℝ) / (q : ℝ))
        else 0
      set S_beta : ℂ := ∑ x ∈ Finset.range M, phase (β * (x : ℝ))
      set E_abel := (1 + 2 * Real.pi * (M : ℝ) * |β|) *
        (2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) *
          (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 +
          2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4)
      set E_nc := ((Nat.log 2 (3 * W * M) + 1 : ℕ) : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ))
      have hdiff_de : ‖(((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) * S_L - S_main * S_beta‖ ≤
          (R : ℝ) ^ 10 * (q : ℝ) * (E_abel + E_nc) := by
        have hSL_eq : (((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) * S_L =
            ∑ d ∈ Tj, ∑ e ∈ Tj,
              if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
                (lam d * lam e : ℂ) * ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
                  ∑ x ∈ (Finset.range M).filter (fun x => ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b),
                    (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)))
              else 0 := by
          dsimp [S_L]; rw [Finset.mul_sum]
          have hpt : ∀ x : ℕ, (((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
              (((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) * phase (α * (x : ℝ))) =
              ∑ d ∈ Tj, ∑ e ∈ Tj, if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
                (lam d * lam e : ℂ) * ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
                  (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b then
                    (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) else 0)) else 0 := fun x => by
            rw [wExcl_expand_pair hKD x, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
            · rw [dif_pos hp]
              split_ifs with h1 h2 h2
              · push_cast; ring
              · exfalso; exact h2 fun i => by convert h1.2 i using 1
              · exfalso; exact h1 ⟨hp, fun i => by
                  simpa only [show x * TZPS.primorial D + b + TZPS.primorial D * i.val = W * (x + i.val) + b by dsimp only [W]; ring] using h2 i⟩
              · simp
            · rw [dif_neg hp, ite_eq_right fun h => hp h.1, mul_zero, Complex.ofReal_zero, zero_mul, mul_zero]
          rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with hp
          · rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          · simp
        rw [hSL_eq]; dsimp [S_main]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        have hphi_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr (by exact_mod_cast Nat.totient_le W)
        have hE_nn : 0 ≤ E_abel + E_nc := by
          have : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith)
          positivity
        have hde_bd : ∀ d ∈ Tj, ∀ e ∈ Tj,
            ‖(if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
                (lam d * lam e : ℂ) * ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
                  ∑ x ∈ (Finset.range M).filter (fun x => ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b),
                    (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ))) else 0) -
              (if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
                let L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
                ((lam d * lam e * ((W.totient : ℝ) / ((W * Nat.lcm q (∏ i : Fin K, L i)).totient : ℝ)) : ℝ) : ℂ) *
                  ∑ u ∈ (Finset.range q).filter (fun u =>
                    (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q),
                    phase ((a : ℝ) * (u : ℝ) / (q : ℝ)) else 0) * S_beta‖ ≤
              |lam d| * |lam e| * ((q : ℝ) * (E_abel + E_nc)) := fun d hd e he => by
          by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
          · rw [dif_pos hp, dif_pos hp]
            set L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
            set Lall := ∏ i : Fin K, L i
            obtain ⟨hL1, _, hLW, hLpair, hLsq, hLallW, hLle, _⟩ := pair_lcm_props (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hp
            have hLpos : 1 ≤ Lall := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hL1 i)
            have hLj : L j = 1 := by simp [L, (Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp he).2]
            obtain ⟨xL, hxL_lt, hxL_iff⟩ := crt_tuple_class (by omega) hbW hL1 hLW hLpair
            have hxL_dvd : ∀ i : Fin K, L i ∣ W * (xL + i.val) + b := (hxL_iff xL).mpr (Nat.mod_eq_of_lt hxL_lt)
            have hcop_xL := coprime_shift_of_W_crt hKD hbc hLj hLW hxL_dvd
            set q' := Nat.lcm q Lall
            have hq'_pos : 1 ≤ q' := Nat.lcm_pos (by omega) hLpos
            have hq'_le_M : (q' : ℝ) ≤ (M : ℝ) := by
              have h1 : q' ≤ q * Lall := Nat.le_of_dvd (Nat.mul_pos (by omega) hLpos) (Nat.lcm_dvd_mul _ _)
              have h2 : (q : ℝ) * (Lall : ℝ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 500 : ℝ) :=
                mul_le_mul hmaj.1 ((by exact_mod_cast hLle : (Lall : ℝ) ≤ (R : ℝ) ^ 2).trans
                  ((pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)))
                  (by positivity) (by positivity)
              rw [← Real.rpow_add hMpos] at h2
              exact (by exact_mod_cast h1 : (q' : ℝ) ≤ _).trans (h2.trans ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _)))
            have hg_iff : ∀ u : ℕ,
                Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall) ↔
                  ∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b := fun u => by
              constructor
              · intro hmod i
                have hd1 : Nat.gcd q (L i) ∣ Nat.gcd q Lall := Nat.gcd_dvd_gcd_of_dvd_right q (Finset.dvd_prod_of_mem L (Finset.mem_univ i))
                have hux : (Nat.gcd q (L i) : ℤ) ∣ (u : ℤ) - (xL : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr (Nat.ModEq.of_dvd hd1 hmod).symm)
                rw [← Int.ofNat_dvd, show ((W * (u + i.val) + b : ℕ) : ℤ) = ((W * (xL + i.val) + b : ℕ) : ℤ) + (W : ℤ) * ((u : ℤ) - (xL : ℤ)) by push_cast; ring]
                exact dvd_add (Int.ofNat_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (hxL_dvd i))) (dvd_mul_of_dvd_right hux _)
              · intro hall
                have hcop_g : ∀ u1 v1 : Fin K, u1 ≠ v1 → Nat.Coprime (Nat.gcd q (L u1)) (Nat.gcd q (L v1)) := fun u1 v1 hne =>
                  (hLpair u1 v1 hne).coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
                have hmul_g : ∀ a1 b1 : ℕ, Nat.Coprime a1 b1 → Nat.gcd q (a1 * b1) = Nat.gcd q a1 * Nat.gcd q b1 := fun a1 b1 hab => by
                  set g := Nat.gcd q (a1 * b1)
                  have hcg := hab.coprime_dvd_left (Nat.gcd_dvd_right q a1) |>.coprime_dvd_right (Nat.gcd_dvd_right q b1)
                  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (hcg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
                    (mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
                  by_cases hg0 : g = 0
                  · exfalso; exact (Nat.gcd_pos_of_pos_left (a1 * b1) (by omega)).ne' hg0
                  · set ga := Nat.gcd g a1
                    have hga_pos : 0 < ga := Nat.gcd_pos_of_pos_left a1 (Nat.pos_of_ne_zero hg0)
                    have hcop_div : Nat.Coprime (g / ga) (a1 / ga) := Nat.coprime_div_gcd_div_gcd hga_pos
                    have hdvd1 : g / ga ∣ (a1 / ga) * b1 := by
                      refine Nat.dvd_of_mul_dvd_mul_left hga_pos ?_
                      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left g a1), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right g a1)]
                      exact Nat.gcd_dvd_right q (a1 * b1)
                    have hdb : g / ga ∣ b1 := hcop_div.dvd_of_dvd_mul_left hdvd1
                    have hdg : g / ga ∣ g := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g a1)
                    have hgb : g / ga ∣ Nat.gcd q b1 := Nat.dvd_gcd (hdg.trans (Nat.gcd_dvd_left q _)) hdb
                    have hgaq : ga ∣ Nat.gcd q a1 := Nat.dvd_gcd ((Nat.gcd_dvd_left g a1).trans (Nat.gcd_dvd_left q _)) (Nat.gcd_dvd_right g a1)
                    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left g a1)]
                    exact mul_dvd_mul hgaq hgb
                have hprod_eq : Nat.gcd q Lall = ∏ i : Fin K, Nat.gcd q (L i) := by
                  have hgen : ∀ s : Finset (Fin K), Nat.gcd q (∏ i ∈ s, L i) = ∏ i ∈ s, Nat.gcd q (L i) := fun s => by
                    induction s using Finset.induction_on with
                    | empty => simp
                    | @insert i s his ih =>
                      rw [Finset.prod_insert his, Finset.prod_insert his,
                        hmul_g (L i) (∏ v ∈ s, L v) (Nat.Coprime.prod_right fun v hv => hLpair i v fun h => his (h ▸ hv)), ih]
                  exact hgen Finset.univ
                have hd_each : ∀ i : Fin K, (Nat.gcd q (L i) : ℤ) ∣ (u : ℤ) - (xL : ℤ) := fun i => by
                  have hsub : (Nat.gcd q (L i) : ℤ) ∣ (W : ℤ) * ((u : ℤ) - (xL : ℤ)) := by
                    rw [show (W : ℤ) * ((u : ℤ) - (xL : ℤ)) = ((W * (u + i.val) + b : ℕ) : ℤ) - ((W * (xL + i.val) + b : ℕ) : ℤ) by push_cast; ring]
                    exact dvd_sub (Int.ofNat_dvd.mpr (hall i)) (Int.ofNat_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (hxL_dvd i)))
                  exact (Nat.isCoprime_iff_coprime.mpr ((hLW i).coprime_dvd_left (Nat.gcd_dvd_right _ _))).dvd_of_dvd_mul_left hsub
                have hd_prod : ∀ s : Finset (Fin K), (∏ i ∈ s, (Nat.gcd q (L i) : ℤ)) ∣ (u : ℤ) - (xL : ℤ) := fun s => by
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert i s his ih =>
                    rw [Finset.prod_insert his]
                    exact (IsCoprime.prod_right fun v hv => Nat.isCoprime_iff_coprime.mpr (hcop_g i v fun h => his (h ▸ hv))).mul_dvd (hd_each i) ih
                exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by rw [hprod_eq, Nat.cast_prod]; exact hd_prod Finset.univ)).symm
            have hbi : ∑ x ∈ (Finset.range M).filter (fun x => ∀ i : Fin K, L i ∣ W * (x + i.val) + b),
                  (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) =
                ∑ u ∈ Finset.range q,
                  ∑ x ∈ (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u),
                    (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) := by
              rw [Finset.filter_congr fun x _ => hxL_iff x]
              rw [show (Finset.range M).filter (fun x => Nat.mod x Lall = xL) =
                  (Finset.range q).biUnion (fun u => (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u)) by
                ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
                exact ⟨fun ⟨hx, hL⟩ => ⟨Nat.mod x q, Nat.mod_lt x (by omega), hx, hL, rfl⟩,
                  fun ⟨_, _, hx, hL, _⟩ => ⟨hx, hL⟩⟩]
              exact Finset.sum_biUnion fun u1 _ u2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
            have hrew_sub : (lam d * lam e : ℂ) * ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
                  ∑ x ∈ (Finset.range M).filter (fun x => ∀ i : Fin K, L i ∣ W * (x + i.val) + b),
                    (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ))) -
                ((lam d * lam e * ((W.totient : ℝ) / ((W * q').totient : ℝ)) : ℝ) : ℂ) *
                  (∑ u ∈ (Finset.range q).filter (fun u =>
                    (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q),
                    phase ((a : ℝ) * (u : ℝ) / (q : ℝ))) * S_beta =
                (lam d * lam e : ℂ) * ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) *
                  ∑ u ∈ Finset.range q,
                    (∑ x ∈ (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u),
                        (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) -
                      if Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall) ∧ Nat.Coprime (W * (u + j.val) + b) q then
                        phase ((a : ℝ) * (u : ℝ) / (q : ℝ)) * ((((W : ℝ) / ((W * q').totient : ℝ) : ℝ) : ℂ) * S_beta)
                      else 0)) := by
              rw [hbi, Finset.sum_sub_distrib, ← Finset.sum_filter]
              rw [Finset.filter_congr fun u _ => and_congr_left' (hg_iff u)]
              simp_rw [← Finset.sum_mul]
              have hWc : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hφqc : ((W * q').totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by omega) (Nat.lcm_pos (by omega) hLpos))).ne'
              generalize (∑ u ∈ Finset.range q, ∑ x ∈ (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u),
                  (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ))) = sA
              generalize (∑ u ∈ (Finset.range q).filter (fun u =>
                  (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q),
                  phase ((a : ℝ) * (u : ℝ) / (q : ℝ))) = sB
              push_cast; field_simp [hWc, hφqc]
            rw [hrew_sub, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < (W.totient : ℝ) / (W : ℝ) by positivity)]
            refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hphi_le).trans ?_) (by positivity)
            refine (norm_sum_le _ _).trans ?_
            suffices hall_u : ∀ u ∈ Finset.range q,
                ‖∑ x ∈ (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u),
                    (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) -
                  if Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall) ∧ Nat.Coprime (W * (u + j.val) + b) q then
                    phase ((a : ℝ) * (u : ℝ) / (q : ℝ)) * ((((W : ℝ) / ((W * q').totient : ℝ) : ℝ) : ℂ) * S_beta)
                  else 0‖ ≤ E_abel + E_nc from
              (Finset.sum_le_sum hall_u).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
            intro u hu
            have hu_lt : u < q := Finset.mem_range.mp hu
            by_cases hg : Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall)
            · obtain ⟨xStar, hxS_lt, hxS_q, hxS_L, hxS_iff⟩ := crt_two_sqf (by omega) hLpos hLsq hu_lt hxL_lt hg
              have hph_u : ∀ x : ℕ, Nat.mod x q = u → phase (α * (x : ℝ)) = phase ((a : ℝ) * (u : ℝ) / (q : ℝ)) * phase (β * (x : ℝ)) := fun x hxq => by
                rw [hph_split x]; congr 1
                have hx_eq : (x : ℝ) = (q : ℝ) * ((x / q : ℕ) : ℝ) + (u : ℝ) := by
                  change x % q = u at hxq
                  have := Nat.div_add_mod x q; rw [hxq] at this; exact_mod_cast this.symm
                have harg : (a : ℝ) * (x : ℝ) / (q : ℝ) = (a : ℝ) * (u : ℝ) / (q : ℝ) + ((a * (x / q) : ℕ) : ℝ) := by
                  rw [hx_eq, Nat.cast_mul]; field_simp [hq_pos.ne']; ring
                rw [harg, ← Int.cast_natCast (a * (x / q)), phase_add_int]
              by_cases hcu : Nat.Coprime (W * (u + j.val) + b) q
              · rw [ite_eq_left ⟨hg, hcu⟩]
                have hsum_u : ∑ x ∈ (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u),
                      (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) =
                    phase ((a : ℝ) * (u : ℝ) / (q : ℝ)) * ∑ x ∈ Finset.range M,
                      (if Nat.mod x q' = xStar then (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) else 0) * phase (β * (x : ℝ)) := by
                  rw [Finset.mul_sum, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hcond : Nat.mod x Lall = xL ∧ Nat.mod x q = u
                  · rw [ite_eq_left hcond, ite_eq_left ((hxS_iff x).mp hcond), hph_u x hcond.2]; ring
                  · rw [ite_eq_right hcond, ite_eq_right (mt (hxS_iff x).mpr hcond), zero_mul, mul_zero]
                rw [hsum_u, ← mul_sub, norm_mul, norm_phase, one_mul]
                have hcop_xS : Nat.Coprime (W * (xStar + j.val) + b) (W * q') := by
                  have hWL : Nat.Coprime (W * (xStar + j.val) + b) (W * Lall) := by
                    refine coprime_of_modEq_mm ?_ hcop_xL
                    have h1 : W * xStar ≡ W * xL [MOD W * Lall] := Nat.ModEq.mul_left' W (hxS_L.trans (Nat.mod_eq_of_lt hxL_lt).symm)
                    simpa [mul_add, add_assoc, add_left_comm, add_comm] using h1.add_right (W * j.val + b)
                  have hq_c : Nat.Coprime (W * (xStar + j.val) + b) q := by
                    refine coprime_of_modEq_mm ?_ hcu
                    have h1 : W * xStar ≡ W * u [MOD q] := Nat.ModEq.mul_left W (hxS_q.trans (Nat.mod_eq_of_lt hu_lt).symm)
                    simpa [mul_add, add_assoc, add_left_comm, add_comm] using h1.add_right (W * j.val + b)
                  have hd1 : q' ∣ Lall * q := by rw [mul_comm]; exact Nat.lcm_dvd_mul q Lall
                  have hd2 : W * q' ∣ W * Lall * q := by rw [mul_assoc]; exact mul_dvd_mul_left W hd1
                  exact (hWL.mul_right hq_c).coprime_dvd_right hd2
                have hab := abel_prog_exp_sum (by omega) hW2 hq'_pos hb1 hbW hjM hxS_lt hcop_xS hC_grh hgrh (β := β)
                have hq'r : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos
                have hlog_mono : (Real.log (6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 ≤
                    (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 := by
                  have h6wq : (1 : ℝ) ≤ 6 * (W : ℝ) * (q' : ℝ) := by nlinarith only [hW2r, hq'r]
                  have hwm1 : (1 : ℝ) ≤ (W : ℝ) * (M : ℝ) := by nlinarith only [hW2r, hM1]
                  have hge1 : (1 : ℝ) ≤ 6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ) := by
                    have hm := mul_le_mul h6wq hwm1 zero_le_one (by positivity)
                    linarith only [hm, show 6 * (W : ℝ) * (q' : ℝ) * ((W : ℝ) * (M : ℝ)) = 6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ) by ring]
                  have harg_le : 6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ) ≤ 6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ) := by
                    have hm := mul_le_mul_of_nonneg_left hq'_le_M (show 0 ≤ 6 * (W : ℝ) * (W : ℝ) * (M : ℝ) by positivity)
                    linarith only [hm, show 6 * (W : ℝ) * (W : ℝ) * (M : ℝ) * (q' : ℝ) = 6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ) by ring,
                      show 6 * (W : ℝ) * (W : ℝ) * (M : ℝ) * (M : ℝ) = 6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ) by ring]
                  exact pow_le_pow_left₀ (Real.log_nonneg hge1) (Real.log_le_log (by positivity) harg_le) 2
                have hEnc_nn : 0 ≤ E_nc := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith only [hW2r, hM1]))
                have hbr_m : 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (q' : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 +
                      2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4 ≤
                    2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 +
                      2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4 := by
                  have := mul_le_mul_of_nonneg_left hlog_mono (show 0 ≤ 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) by positivity)
                  linarith only [this]
                exact hab.trans ((mul_le_mul_of_nonneg_left hbr_m (by positivity)).trans (le_add_of_nonneg_right hEnc_nn))
              · rw [ite_eq_right fun h => hcu h.2, sub_zero]
                set a' := Nat.mod (W * (xStar + j.val) + b) (W * q')
                let wfn : ℕ → ℂ := fun n => if n ≤ 3 * W * M ∧ ∃ x < M, W * (x + j.val) + b = n then phase (α * (((n - b) / W - j.val : ℕ) : ℝ)) else 0
                have hw_le : ∀ n, ‖wfn n‖ ≤ 1 := fun n => by dsimp [wfn]; split_ifs <;> simp [norm_phase]
                have hnc : ¬ Nat.Coprime a' (W * q') := fun hc => hcu <| by
                  have hcq : Nat.Coprime a' q := hc.coprime_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_lcm_left q Lall) W)
                  have hmod1 : W * (xStar + j.val) + b ≡ a' [MOD q] := (Nat.mod_modEq _ _).symm.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_lcm_left q Lall) W)
                  have hmod2 : W * (u + j.val) + b ≡ W * (xStar + j.val) + b [MOD q] := by
                    simpa [mul_add, add_assoc, add_left_comm, add_comm] using (Nat.ModEq.mul_left W (hxS_q.trans (Nat.mod_eq_of_lt hu_lt).symm).symm).add_right (W * j.val + b)
                  exact coprime_of_modEq_mm (hmod2.trans hmod1) hcq
                set fn : ℕ → ℕ := fun x => W * (x + j.val) + b
                have hfn_inj : Function.Injective fn := fun x y h => by dsimp only [fn] at h; nlinarith only [h, hW2]
                have hrew_n : ∑ x ∈ (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u),
                      (ArithmeticFunction.vonMangoldt (fn x) : ℂ) * phase (α * (x : ℝ)) =
                    ∑ n ∈ (Finset.range (3 * W * M + 1)).filter (fun n => Nat.mod n (W * q') = a'),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * wfn n := by
                  have hpt_x : ∀ x ∈ (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u),
                      (ArithmeticFunction.vonMangoldt (fn x) : ℂ) * phase (α * (x : ℝ)) =
                        (ArithmeticFunction.vonMangoldt (fn x) : ℂ) * wfn (fn x) := fun x hx => by
                    have hxM := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
                    have hle3 : fn x ≤ 3 * W * M := by dsimp only [fn]; nlinarith only [hxM, hjM, hbW, hW2]
                    have hinv : (fn x - b) / W - j.val = x := by
                      dsimp only [fn]; rw [Nat.add_sub_cancel, Nat.mul_div_right _ (by omega), Nat.add_sub_cancel]
                    dsimp only [wfn]; rw [ite_eq_left ⟨hle3, x, hxM, rfl⟩, hinv]
                  rw [Finset.sum_congr rfl hpt_x, ← Finset.sum_image (f := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * wfn n) (fun x _ y _ h => hfn_inj h)]
                  refine Finset.sum_subset ?_ fun n hn hni => ?_
                  · intro n hn; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
                    have hxf := Finset.mem_filter.mp hx
                    have hxM := Finset.mem_range.mp hxf.1
                    have hmodx := (hxS_iff x).mp hxf.2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [fn]; nlinarith only [hxM, hjM, hbW, hW2]), ?_⟩
                    have h1 : W * x ≡ W * xStar [MOD W * q'] := Nat.ModEq.mul_left' W (hmodx.trans (Nat.mod_eq_of_lt hxS_lt).symm)
                    exact (by simpa [fn, mul_add, add_assoc, add_left_comm, add_comm] using h1.add_right (W * j.val + b) : fn x ≡ fn xStar [MOD W * q'])
                  · by_cases hex : n ≤ 3 * W * M ∧ ∃ x < M, fn x = n
                    · exfalso; obtain ⟨_, x, hxM, rfl⟩ := hex
                      apply hni; refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxM, (hxS_iff x).mpr ?_⟩, rfl⟩
                      have hmodn : fn x ≡ fn xStar [MOD W * q'] := (Finset.mem_filter.mp hn).2
                      have h1 : W * x ≡ W * xStar [MOD W * q'] := Nat.ModEq.add_right_cancel' (W * j.val + b) (by simpa [fn, mul_add, add_assoc, add_left_comm, add_comm] using hmodn)
                      exact Eq.trans (Nat.ModEq.mul_left_cancel' (by omega : W ≠ 0) h1) (Nat.mod_eq_of_lt hxS_lt)
                    · dsimp [wfn]; rw [ite_eq_right hex, mul_zero]
                rw [hrew_n]
                have hEab_nn : 0 ≤ E_abel := by have : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith only [hW2r, hM1]); positivity
                have hM1n' : 1 ≤ M := by exact_mod_cast hM1
                have hnc_bd : ‖∑ n ∈ (Finset.range (3 * W * M + 1)).filter (fun n => Nat.mod n (W * q') = a'),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * wfn n‖ ≤ E_nc := by
                  simpa [Nat.cast_mul, E_nc] using norm_sum_vonMangoldt_noncoprime (X := 3 * W * M) (show 2 ≤ 3 * W * M by nlinarith only [hW2, hM1n']) hnc wfn hw_le
                exact hnc_bd.trans (le_add_of_nonneg_left hEab_nn)
            · rw [ite_eq_right fun h => hg h.1, sub_zero]
              have hemp : (Finset.range M).filter (fun x => Nat.mod x Lall = xL ∧ Nat.mod x q = u) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro x _ ⟨h1, h2⟩
                have hg1 : x ≡ xL [MOD Nat.gcd q Lall] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right q Lall) (h1.trans (Nat.mod_eq_of_lt hxL_lt).symm)
                have hg2 : x ≡ u [MOD Nat.gcd q Lall] := Nat.ModEq.of_dvd (Nat.gcd_dvd_left q Lall) (h2.trans (Nat.mod_eq_of_lt hu_lt).symm)
                exact hg (hg2.symm.trans hg1)
              rw [hemp, Finset.sum_empty, norm_zero]; exact hE_nn
          · rw [dif_neg hp, dif_neg hp, zero_mul, sub_self, norm_zero]; positivity
        refine (norm_sum_le _ _).trans (le_trans (b := ∑ d ∈ Tj, ∑ e ∈ Tj, |lam d| * |lam e| * ((q : ℝ) * (E_abel + E_nc))) (Finset.sum_le_sum fun d hd => ?_) ?_)
        · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => hde_bd d hd e he)
        · have hsum_eq : ∑ d ∈ Tj, ∑ e ∈ Tj, |lam d| * |lam e| * ((q : ℝ) * (E_abel + E_nc)) =
              (∑ d ∈ Tj, |lam d|) ^ 2 * ((q : ℝ) * (E_abel + E_nc)) := by
            rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
          rw [hsum_eq, mul_assoc]
          have hTj_le : ∑ d ∈ Tj, |lam d| ≤ (R : ℝ) ^ 5 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hlam
          exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hTj_le 2).trans_eq (by ring)) (by positivity)
      have hSbeta_le : ‖S_beta‖ ≤ (M : ℝ) :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_phase _).le)).trans_eq (by simp)
      have hSmain_le : ‖S_main‖ ≤ 12 * (D : ℝ) ^ (-(9 / 10 : ℝ)) * D2 := by
        by_cases hgood : Nat.Coprime q W ∧ Squarefree q
        · exact major_arc_main_term_gt1_bound (by omega) (by omega) hD10 hD_K10 hq_gt1 hgood.2 hgood.1 ha_cop
            (fun _ hr => yMaynard_supp hr) (yMaynard_nonneg hBpos.le hR2) (yMaynard_dec hBpos.le hR2)
        · have hbad : ¬ Nat.Coprime q W ∨ ¬ Squarefree q := not_and_or.mp hgood
          have hzero : S_main = 0 := Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun e he => by
            by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
            · rw [dif_pos hp]
              set L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
              set Lall := ∏ i : Fin K, L i
              obtain ⟨hL1, _, hLW, hLpair, hLsq, hLallW, _, _⟩ := pair_lcm_props (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hp
              obtain ⟨xL, hxL_lt, hxL_iff⟩ := crt_tuple_class (by omega) hbW hL1 hLW hLpair
              have hxL_dvd : ∀ i : Fin K, L i ∣ W * (xL + i.val) + b := (hxL_iff xL).mpr (Nat.mod_eq_of_lt hxL_lt)
              have hcongr : (Finset.range q).filter (fun u =>
                    (∀ i : Fin K, Nat.gcd q (L i) ∣ W * (u + i.val) + b) ∧ Nat.Coprime (W * (u + j.val) + b) q) =
                  (Finset.range q).filter (fun u =>
                    Nat.mod u (Nat.gcd q Lall) = Nat.mod xL (Nat.gcd q Lall) ∧ Nat.Coprime (W * (u + j.val) + b) q) := by
                ext u; simp only [Finset.mem_filter, and_congr_right_iff, and_congr_left_iff]
                intro _ _; symm
                constructor
                · intro hmod i
                  have hd1 : Nat.gcd q (L i) ∣ Nat.gcd q Lall := Nat.gcd_dvd_gcd_of_dvd_right q (Finset.dvd_prod_of_mem L (Finset.mem_univ i))
                  have hux : (Nat.gcd q (L i) : ℤ) ∣ (u : ℤ) - (xL : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr (Nat.ModEq.of_dvd hd1 hmod).symm)
                  rw [← Int.ofNat_dvd, show ((W * (u + i.val) + b : ℕ) : ℤ) = ((W * (xL + i.val) + b : ℕ) : ℤ) + (W : ℤ) * ((u : ℤ) - (xL : ℤ)) by push_cast; ring]
                  exact dvd_add (Int.ofNat_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (hxL_dvd i))) (dvd_mul_of_dvd_right hux _)
                · intro hall
                  have hmul_g : ∀ a1 b1 : ℕ, Nat.Coprime a1 b1 → Nat.gcd q (a1 * b1) = Nat.gcd q a1 * Nat.gcd q b1 := fun a1 b1 hab => by
                    set g := Nat.gcd q (a1 * b1)
                    have hcg := hab.coprime_dvd_left (Nat.gcd_dvd_right q a1) |>.coprime_dvd_right (Nat.gcd_dvd_right q b1)
                    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (hcg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
                      (mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
                    by_cases hg0 : g = 0
                    · exfalso; exact (Nat.gcd_pos_of_pos_left (a1 * b1) (by omega)).ne' hg0
                    · set ga := Nat.gcd g a1
                      have hga_pos : 0 < ga := Nat.gcd_pos_of_pos_left a1 (Nat.pos_of_ne_zero hg0)
                      have hdb : g / ga ∣ b1 := (Nat.coprime_div_gcd_div_gcd hga_pos).dvd_of_dvd_mul_left <|
                        Nat.dvd_of_mul_dvd_mul_left hga_pos (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left g a1), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right g a1)]; exact Nat.gcd_dvd_right q _)
                      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left g a1)]
                      exact mul_dvd_mul (Nat.dvd_gcd ((Nat.gcd_dvd_left g a1).trans (Nat.gcd_dvd_left q _)) (Nat.gcd_dvd_right g a1))
                        (Nat.dvd_gcd ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g a1)).trans (Nat.gcd_dvd_left q _)) hdb)
                  have hprod_eq : Nat.gcd q Lall = ∏ i : Fin K, Nat.gcd q (L i) := by
                    have hgen : ∀ s : Finset (Fin K), Nat.gcd q (∏ i ∈ s, L i) = ∏ i ∈ s, Nat.gcd q (L i) := fun s => by
                      induction s using Finset.induction_on with
                      | empty => simp
                      | @insert i s his ih =>
                        rw [Finset.prod_insert his, Finset.prod_insert his,
                          hmul_g (L i) (∏ v ∈ s, L v) (Nat.Coprime.prod_right fun v hv => hLpair i v fun h => his (h ▸ hv)), ih]
                    exact hgen Finset.univ
                  have hd_each : ∀ i : Fin K, (Nat.gcd q (L i) : ℤ) ∣ (u : ℤ) - (xL : ℤ) := fun i =>
                    (Nat.isCoprime_iff_coprime.mpr ((hLW i).coprime_dvd_left (Nat.gcd_dvd_right _ _))).dvd_of_dvd_mul_left <| by
                      rw [show (W : ℤ) * ((u : ℤ) - (xL : ℤ)) = ((W * (u + i.val) + b : ℕ) : ℤ) - ((W * (xL + i.val) + b : ℕ) : ℤ) by push_cast; ring]
                      exact dvd_sub (Int.ofNat_dvd.mpr (hall i)) (Int.ofNat_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (hxL_dvd i)))
                  have hd_prod : ∀ s : Finset (Fin K), (∏ i ∈ s, (Nat.gcd q (L i) : ℤ)) ∣ (u : ℤ) - (xL : ℤ) := fun s => by
                    induction s using Finset.induction_on with
                    | empty => simp
                    | @insert i s his ih =>
                      rw [Finset.prod_insert his]
                      exact (IsCoprime.prod_right fun v hv => Nat.isCoprime_iff_coprime.mpr ((hLpair i v fun h => his (h ▸ hv)).coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _))).mul_dvd (hd_each i) ih
                  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by rw [hprod_eq, Nat.cast_prod]; exact hd_prod Finset.univ)).symm
              simp only [hcongr]
              rw [major_arc_loc_zero (by omega) ha_cop hLallW hLsq hbad, mul_zero]
            · rw [dif_neg hp]
          rw [hzero, norm_zero]; positivity
      have hqE_ab : (R : ℝ) ^ 10 * (q : ℝ) * E_abel ≤ (M : ℝ) * (ε_dec / 8) := by
        have hqfac : (q : ℝ) * (1 + 2 * Real.pi * (M : ℝ) * |β|) ≤ 9 * (M : ℝ) ^ (1 / 5 : ℝ) := by
          have hqm : (q : ℝ) * (M : ℝ) * |β| ≤ (M : ℝ) ^ (1 / 5 : ℝ) := (le_div_iff₀' (mul_pos hq_pos hMpos)).mp hmaj.2
          have hq15 : (q : ℝ) ≤ (M : ℝ) ^ (1 / 5 : ℝ) := hmaj.1.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
          have hqmul : 2 * Real.pi * ((q : ℝ) * (M : ℝ) * |β|) ≤ 8 * (M : ℝ) ^ (1 / 5 : ℝ) := mul_le_mul hpi_le hqm (by positivity) (by norm_num)
          linarith only [hqmul, hq15]
        have h3wm1 : (1 : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) := by nlinarith only [hW2r, hM1]
        have hbr_nn : 0 ≤ 2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) *
            (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 + 2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4 := by
          have : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg h3wm1; positivity
        have hq_step : (R : ℝ) ^ 10 * (q : ℝ) * E_abel ≤ (R : ℝ) ^ 10 * (9 * (M : ℝ) ^ (1 / 5 : ℝ)) *
            (2 * C_grh * Real.sqrt ((3 * W * M : ℕ) : ℝ) *
              (Real.log (6 * (W : ℝ) * (M : ℝ) * (W : ℝ) * (M : ℝ))) ^ 2 + 2 * Real.log (3 * (W : ℝ) * (M : ℝ)) + 4) := by
          dsimp only [E_abel]; rw [mul_assoc ((R : ℝ) ^ 10), mul_assoc ((R : ℝ) ^ 10), ← mul_assoc (q : ℝ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqfac hbr_nn) (by positivity)
        exact hq_step.trans hgrh_err_bd
      have hqE_nc : (R : ℝ) ^ 10 * (q : ℝ) * E_nc ≤ (M : ℝ) * (ε_dec / 16) := by
        have h3wm3 : (3 : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) := by nlinarith only [hW2r, hM1]
        have h3wm1 : (1 : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) := by linarith only [h3wm3]
        have hlogn : ((Nat.log 2 (3 * W * M) + 1 : ℕ) : ℝ) ≤ 4 * Real.log (3 * (W : ℝ) * (M : ℝ)) := by
          have hpow : (2 : ℝ) ^ Nat.log 2 (3 * W * M) ≤ 3 * (W : ℝ) * (M : ℝ) := by
            have hne0 : 3 * W * M ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (by omega)) (by omega)
            exact_mod_cast Nat.pow_log_le_self 2 hne0
          have h1 := Real.log_le_log (by positivity) hpow
          rw [Real.log_pow] at h1
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
            rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at this; linarith
          have hlog3 : (1 : ℝ) ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := by
            have : Real.exp 1 ≤ 3 * (W : ℝ) * (M : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith only [h3wm3])
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
          push_cast; nlinarith only [h1, hlog2, hlog3, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (3 * W * M))]
        have hlog := log_le_inv_rpow (u := 3 * (W : ℝ) * (M : ℝ)) (c := 1 / 100) (by positivity) (by norm_num)
        rw [Real.mul_rpow (by positivity) hMpos.le] at hlog
        have h3W : (3 * (W : ℝ)) ^ (1 / 100 : ℝ) ≤ 3 * (W : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hW2r]) (by norm_num)).trans_eq (Real.rpow_one _)
        have hlog_bd : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 300 * (W : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) := by
          nlinarith only [hlog, h3W, Real.rpow_nonneg hMpos.le (1 / 100 : ℝ)]
        have hlog_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg h3wm1
        have hEnc_bd : E_nc ≤ 360000 * (W : ℝ) ^ 2 * (M : ℝ) ^ (1 / 50 : ℝ) := by
          have h1 : E_nc ≤ 4 * (Real.log (3 * (W : ℝ) * (M : ℝ))) ^ 2 := by dsimp [E_nc]; nlinarith only [hlogn, hlog_nn]
          have h2 := pow_le_pow_left₀ hlog_nn hlog_bd 2
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 100 : ℝ)), ← Real.rpow_mul hMpos.le] at h2; norm_num at h2
          linarith only [h1, h2]
        have hR10 : (R : ℝ) ^ 10 ≤ (M : ℝ) ^ (1 / 100 : ℝ) :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 10).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)
        have hEnc_nn : 0 ≤ E_nc := mul_nonneg (Nat.cast_nonneg _) hlog_nn
        have hm := mul_le_mul (mul_le_mul hR10 hmaj.1 hq_pos.le (by positivity)) hEnc_bd hEnc_nn (by positivity)
        have hconst : 360000 * (W : ℝ) ^ 2 ≤ C_all * (ε_dec / 16) := by
          dsimp [C_all]; field_simp [hε_dec.ne']
          have h12 : (1 : ℝ) ≤ (1 + C_grh) * (1 + (K : ℝ)) := one_le_mul_of_one_le_of_one_le (by linarith only [hC_grh]) (by linarith only [Nat.cast_nonneg (α := ℝ) K])
          have hW23 : (W : ℝ) ^ 2 ≤ (1 + (W : ℝ)) ^ 3 := by nlinarith only [sq_nonneg (W : ℝ), hW2r]
          nlinarith only [h12, hW23]
        have hMprod_nn : 0 ≤ (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ) := by positivity
        have hpow : (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ) * C_all ≤ (M : ℝ) := by
          have := mul_le_mul_of_nonneg_left hCall_le hMprod_nn
          conv_rhs at this => rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; norm_num
          exact this.trans ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _))
        have hs1 := mul_le_mul_of_nonneg_right hconst hMprod_nn
        have hs2 := mul_le_mul_of_nonneg_right hpow (show 0 ≤ ε_dec / 16 by positivity)
        have heq_hm : (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) * (360000 * (W : ℝ) ^ 2 * (M : ℝ) ^ (1 / 50 : ℝ)) =
            360000 * (W : ℝ) ^ 2 * ((M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ)) := by ring
        have heq_s2 : C_all * (ε_dec / 16) * ((M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ)) =
            (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ) * C_all * (ε_dec / 16) := by ring
        linarith only [hm, hs1, hs2, heq_hm, heq_s2]
      have htot : ‖((1 / (M : ℝ) : ℝ) : ℂ) * ((cnorm : ℂ) * S_L)‖ =
          (1 / (M : ℝ)) * (1 / Q2 R W j lam) * ‖(((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) * S_L‖ := by
        dsimp [cnorm]; rw [show ((1 / (M : ℝ) : ℝ) : ℂ) * ((((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam : ℝ) : ℂ) * S_L) =
          (((1 / (M : ℝ)) * (1 / Q2 R W j lam) : ℝ) : ℂ) * ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) * S_L) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [htot]
      have htri : ‖(((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) * S_L‖ ≤ ‖S_main‖ * ‖S_beta‖ + (R : ℝ) ^ 10 * (q : ℝ) * (E_abel + E_nc) := by
        have := norm_add_le (S_main * S_beta) ((((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) * S_L - S_main * S_beta)
        rw [add_sub_cancel, norm_mul S_main S_beta] at this; linarith only [this, hdiff_de]
      have hmain_part : (1 / (M : ℝ)) * (1 / Q2 R W j lam) * (‖S_main‖ * ‖S_beta‖) ≤ 3 * ε_dec / 8 := by
        have h1 : ‖S_main‖ / Q2 R W j lam ≤ 24 * (D : ℝ) ^ (-(9 / 10 : ℝ)) := by
          rw [div_le_iff₀ hQ2_pos]; nlinarith only [hSmain_le, hQ2_half, hQ2_pos, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) D) (-(9 / 10 : ℝ))]
        have h2 : ‖S_beta‖ / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hSbeta_le
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith [show (1 / (M : ℝ)) * (1 / Q2 R W j lam) * (‖S_main‖ * ‖S_beta‖) = (‖S_main‖ / Q2 R W j lam) * (‖S_beta‖ / (M : ℝ)) by ring, hD_eps]
      have herr_part : (1 / (M : ℝ)) * (1 / Q2 R W j lam) * ((R : ℝ) ^ 10 * (q : ℝ) * (E_abel + E_nc)) ≤ 3 * ε_dec / 8 := by
        have h1 : (R : ℝ) ^ 10 * (q : ℝ) * (E_abel + E_nc) ≤ (M : ℝ) * (3 * ε_dec / 16) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / (M : ℝ)) * (1 / Q2 R W j lam))
        rw [show (1 / (M : ℝ)) * (1 / Q2 R W j lam) * ((M : ℝ) * (3 * ε_dec / 16)) = (1 / Q2 R W j lam) * (3 * ε_dec / 16) by field_simp [hMpos.ne']] at h2
        nlinarith only [h2, hinvQ2, hε_dec]
      have htri_s := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (1 / (M : ℝ)) * (1 / Q2 R W j lam))
      rw [mul_add] at htri_s
      linarith only [htri_s, hmain_part, herr_part, hε_dec]
  · have hminor : (M : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) ∨ (M : ℝ) ^ (1 / 5 : ℝ) / ((q : ℝ) * (M : ℝ)) < |α - (aZ : ℝ) / (q : ℝ)| := by
      rcases not_and_or.mp hmaj with h1 | h2
      · exact Or.inl (lt_of_not_ge h1)
      · exact Or.inr (lt_of_not_ge h2)
    have hr_ne : r ≠ 0 := fun hr0 => by
      obtain ⟨hqe, hβ0⟩ := hr0_imp_q1 hr0
      apply hmaj; refine ⟨hqe ▸ Real.one_le_rpow hM1 (by norm_num), by rw [hβ0, abs_zero]; positivity⟩
    rw [hsum_zero_of_ne hr_ne, sub_zero, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hq_dir : (q : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := (by exact_mod_cast hq_le : (q : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hM_big : 8 * (W : ℝ) ≤ (M : ℝ) ^ (1 / 25 : ℝ) := by
      have h1 : (8 * (W : ℝ)) ^ 25 ≤ (M : ℝ) := by
        have ha : (8 * W) ^ 25 ≤ (8 * W + K + 10) ^ 50 :=
          (Nat.pow_le_pow_left (by omega) 25).trans (Nat.pow_le_pow_right (by omega) (by decide))
        exact_mod_cast (ha.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM)))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 25)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    set B_m := 48600 * (3 * (W : ℝ)) * (Real.log (3 * (W : ℝ) * (M : ℝ))) ^ 4 * (M : ℝ) ^ (191 / 200 : ℝ)
    set B_lo := (W : ℝ) * (K : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ))
    have hlog_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith)
    set Tj := (TupleBox K R W).filter (fun d => d j = 1)
    have hSL_bd : ‖S_L‖ ≤ (R : ℝ) ^ 10 * (B_m + B_lo) := by
      have hSL_exp : S_L = ∑ d ∈ Tj, ∑ e ∈ Tj,
          if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            (lam d * lam e : ℂ) * ∑ x ∈ (Finset.range M).filter (fun x => ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b),
              (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ))
          else 0 := by
        dsimp [S_L]
        have hpt : ∀ x : ℕ, ((ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x : ℝ) : ℂ) * phase (α * (x : ℝ)) =
            ∑ d ∈ Tj, ∑ e ∈ Tj, if hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              (lam d * lam e : ℂ) * (if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b then
                (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) else 0) else 0 := fun x => by
          rw [wExcl_expand_pair hKD x, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
          · rw [dif_pos hp]
            split_ifs with h1 h2 h2
            · push_cast; ring
            · exfalso; exact h2 fun i => by convert h1.2 i using 1
            · exfalso; exact h1 ⟨hp, fun i => by
                simpa only [show x * TZPS.primorial D + b + TZPS.primorial D * i.val = W * (x + i.val) + b by dsimp only [W]; ring] using h2 i⟩
            · simp
          · rw [dif_neg hp, ite_eq_right fun h => hp h.1, mul_zero, Complex.ofReal_zero, zero_mul]
        rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with hp
        · rw [Finset.sum_filter, Finset.mul_sum]
        · simp
      rw [hSL_exp]
      refine (norm_sum_le _ _).trans (le_trans (b := ∑ d ∈ Tj, ∑ e ∈ Tj, |lam d| * |lam e| * (B_m + B_lo))
        (Finset.sum_le_sum fun d hd => (norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun e => |lam d| * |lam e| * (B_m + B_lo)) fun e he => ?_)) ?_)
      · by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
        · rw [dif_pos hp, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          set L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
          set Lall := ∏ i : Fin K, L i
          obtain ⟨hL1, _, hLW, hLpair, _, _, hLle, _⟩ := pair_lcm_props (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hp
          have hLpos : 1 ≤ Lall := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hL1 i)
          obtain ⟨xL, hxL_lt, hxL_iff⟩ := crt_tuple_class (by omega) hbW hL1 hLW hLpair
          set Xlo := W * j.val
          set Xhi := W * (M + j.val)
          set aStar := Nat.mod (W * (xL + j.val) + b) (W * Lall)
          have haStar_lt : aStar < W * Lall := Nat.mod_lt _ (Nat.mul_pos (by omega) hLpos)
          have hph_shift : ∀ x : ℕ, phase (α * (x : ℝ)) = phase (-α * ((W * j.val + b : ℕ) : ℝ) / (W : ℝ)) * phase (α * ((W * (x + j.val) + b : ℕ) : ℝ) / (W : ℝ)) := fun x => by
            rw [← phase_add]; congr 1; push_cast; field_simp [hWpos.ne']; ring
          set fn : ℕ → ℕ := fun x => W * (x + j.val) + b
          have hfn_inj : Function.Injective fn := fun x y h => by dsimp only [fn] at h; nlinarith only [h, hW2]
          have hbij : ((Finset.range M).filter (fun x => Nat.mod x Lall = xL)).image fn =
              (Finset.Ioc Xlo Xhi).filter (fun n => Nat.mod n (W * Lall) = aStar) := by
            ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
            constructor
            · rintro ⟨x, ⟨hxM, hxm⟩, rfl⟩
              refine ⟨⟨by dsimp only [fn, Xlo]; nlinarith only [hb1, hW2], by dsimp only [fn, Xhi]; nlinarith only [hxM, hbW, hW2]⟩, ?_⟩
              have h1 : W * x ≡ W * xL [MOD W * Lall] := Nat.ModEq.mul_left' W (hxm.trans (Nat.mod_eq_of_lt hxL_lt).symm)
              change fn x ≡ W * (xL + j.val) + b [MOD W * Lall]
              simpa [fn, mul_add, add_assoc, add_left_comm, add_comm] using h1.add_right (W * j.val + b)
            · rintro ⟨⟨hnlo, hnhi⟩, hnm⟩
              have hnW : n % W = b := by
                have h1 : n ≡ W * (xL + j.val) + b [MOD W] := Nat.ModEq.of_dvd (dvd_mul_right W Lall) hnm
                exact Eq.trans h1 (by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hbW])
              set t := n / W
              have hn_eq : n = W * t + b := by have hdm := Nat.div_add_mod n W; dsimp only [t]; linarith only [hdm, hnW]
              have ht_lo : j.val ≤ t := by dsimp only [Xlo] at hnlo; nlinarith only [hnlo, hn_eq, hbW, hW2]
              have ht_hi : t < M + j.val := by dsimp only [Xhi] at hnhi; nlinarith only [hnhi, hn_eq, hb1, hW2]
              refine ⟨t - j.val, ⟨by omega, ?_⟩, by dsimp only [fn]; rw [Nat.sub_add_cancel ht_lo]; exact hn_eq.symm⟩
              have h1 : W * (t - j.val) ≡ W * xL [MOD W * Lall] := Nat.ModEq.add_right_cancel' (W * j.val + b) <| by
                have : W * (t - j.val) + (W * j.val + b) = n := by rw [← add_assoc, ← mul_add, Nat.sub_add_cancel ht_lo]; exact hn_eq.symm
                change n ≡ W * (xL + j.val) + b [MOD W * Lall] at hnm
                rw [this, show W * xL + (W * j.val + b) = W * (xL + j.val) + b by ring]
                exact hnm
              exact Eq.trans (Nat.ModEq.mul_left_cancel' (by omega : W ≠ 0) h1) (Nat.mod_eq_of_lt hxL_lt)
          rw [Finset.filter_congr fun x _ => hxL_iff x,
            Finset.sum_congr rfl (fun x _ => show (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * (x : ℝ)) =
                (ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) : ℂ) * phase (α * ((W * (x + j.val) + b : ℕ) : ℝ) / (W : ℝ)) *
                  phase (-α * ((W * j.val + b : ℕ) : ℝ) / (W : ℝ)) by rw [hph_shift x]; ring),
            ← Finset.sum_mul, norm_mul, norm_phase, mul_one,
            ← Finset.sum_image (f := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * phase (α * (n : ℝ) / (W : ℝ))) (fun x _ y _ h => hfn_inj h),
            hbij]
          have hsdiff : (Finset.Ioc Xlo Xhi).filter (fun n => Nat.mod n (W * Lall) = aStar) =
              (Finset.Ioc 0 Xhi).filter (fun n => Nat.mod n (W * Lall) = aStar) \
              (Finset.Ioc 0 Xlo).filter (fun n => Nat.mod n (W * Lall) = aStar) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]; omega
          have hsub_lo : (Finset.Ioc 0 Xlo).filter (fun n => Nat.mod n (W * Lall) = aStar) ⊆
              (Finset.Ioc 0 Xhi).filter (fun n => Nat.mod n (W * Lall) = aStar) := by
            intro n hn; simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢; exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.mul_le_mul_left W (Nat.le_add_left j.val M))⟩, hn.2⟩
          rw [hsdiff, Finset.sum_sdiff_eq_sub hsub_lo]
          have hL_le : (Lall : ℝ) ≤ (M : ℝ) ^ (1 / 500 : ℝ) :=
            (by exact_mod_cast hLle : (Lall : ℝ) ≤ (R : ℝ) ^ 2).trans
              ((pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num))
          have hM1000 : 1000 ≤ M := (show 1000 ≤ 2 ^ 10 by norm_num).trans
            ((Nat.pow_le_pow_right (by norm_num) (by omega : 10 ≤ 2000)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hM)))
          have hXhi_M : M ≤ Xhi := le_trans (Nat.le_add_right M j.val) (Nat.le_mul_of_pos_left _ (by omega))
          have hXhi_ge : N_v ≤ Xhi := ((le_max_left _ _).trans ((le_max_left _ _).trans hM)).trans hXhi_M
          have hXhi_le : Xhi ≤ 3 * W * M := by dsimp only [Xhi]; nlinarith only [hjM, hW2]
          have hm_hi := minor_arc_class_bound hW2 hLpos haStar_lt hM1000 hXhi_ge hXhi_le hXhi_M
            hq1 hq_dir haZ_cop hdir hminor hL_le hM_big hv_raw
          have hm_lo : ‖∑ n ∈ (Finset.Ioc 0 Xlo).filter (fun n => Nat.mod n (W * Lall) = aStar),
                (ArithmeticFunction.vonMangoldt n : ℂ) * phase (α * (n : ℝ) / (W : ℝ))‖ ≤ B_lo := by
            refine (norm_sum_le _ _).trans (le_trans (b := ∑ _n ∈ (Finset.Ioc 0 Xlo).filter (fun n => Nat.mod n (W * Lall) = aStar), Real.log (3 * (W : ℝ) * (M : ℝ)))
              (Finset.sum_le_sum fun n hn => ?_) ?_)
            · rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              have hni := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
              have hn3 : n ≤ 3 * W * M := hni.2.trans ((show Xlo ≤ Xhi from Nat.mul_le_mul_left W (Nat.le_add_left j.val M)).trans hXhi_le)
              exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hni.1) (by exact_mod_cast hn3))
            · rw [Finset.sum_const, nsmul_eq_mul]
              have hc : (((Finset.Ioc 0 Xlo).filter (fun n => Nat.mod n (W * Lall) = aStar)).card : ℝ) ≤ (W : ℝ) * (K : ℝ) := by
                have h1 : ((Finset.Ioc 0 Xlo).filter (fun n => Nat.mod n (W * Lall) = aStar)).card ≤ Xlo :=
                  (Finset.card_filter_le _ _).trans (by simp)
                exact_mod_cast (h1.trans (by dsimp [Xlo]; exact Nat.mul_le_mul_left W j.isLt.le))
              exact mul_le_mul_of_nonneg_right hc hlog_nn
          exact (norm_sub_le _ _).trans (add_le_add hm_hi hm_lo)
        · rw [dif_neg hp, norm_zero]; positivity
      · have hsum_eq : ∑ d ∈ Tj, ∑ e ∈ Tj, |lam d| * |lam e| * (B_m + B_lo) = (∑ d ∈ Tj, |lam d|) ^ 2 * (B_m + B_lo) := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        rw [hsum_eq]
        have hTj_le : ∑ d ∈ Tj, |lam d| ≤ (R : ℝ) ^ 5 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hlam
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hTj_le 2).trans_eq (by ring)) (by positivity)
    have hlog := log_le_inv_rpow (u := 3 * (W : ℝ) * (M : ℝ)) (c := 1 / 200) (by positivity) (by norm_num)
    rw [Real.mul_rpow (by positivity) hMpos.le] at hlog
    have h3W : (3 * (W : ℝ)) ^ (1 / 200 : ℝ) ≤ (3 * (W : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog4 : (Real.log (3 * (W : ℝ) * (M : ℝ))) ^ 4 ≤ (200 : ℝ) ^ 4 * (3 * (W : ℝ)) * (M : ℝ) ^ (1 / 50 : ℝ) := by
      have h1 : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 200 * (3 * (W : ℝ)) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / 200 : ℝ) := by
        nlinarith only [hlog, h3W, Real.rpow_nonneg hMpos.le (1 / 200 : ℝ)]
      have h2 := pow_le_pow_left₀ hlog_nn h1 4
      refine h2.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((3 * (W : ℝ)) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((M : ℝ) ^ (1 / 200 : ℝ)), ← Real.rpow_mul hMpos.le]; norm_num
    have hBm_le : B_m ≤ 48600 * (200 : ℝ) ^ 4 * (3 * (W : ℝ)) ^ 2 * (M : ℝ) ^ (195 / 200 : ℝ) := by
      dsimp [B_m]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 (by positivity : 0 ≤ 48600 * (3 * (W : ℝ)))) (by positivity : 0 ≤ (M : ℝ) ^ (191 / 200 : ℝ))
      exact h1.trans_eq (by
        rw [show 48600 * (3 * (W : ℝ)) * ((200 : ℝ) ^ 4 * (3 * (W : ℝ)) * (M : ℝ) ^ (1 / 50 : ℝ)) * (M : ℝ) ^ (191 / 200 : ℝ) =
          48600 * (200 : ℝ) ^ 4 * (3 * (W : ℝ)) ^ 2 * ((M : ℝ) ^ (1 / 50 : ℝ) * (M : ℝ) ^ (191 / 200 : ℝ)) by ring,
          ← Real.rpow_add hMpos]; norm_num)
    have hBlo_le : B_lo ≤ 600 * (W : ℝ) ^ 2 * (K : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ) := by
      have h1 : (3 * (W : ℝ)) ^ (1 / 200 : ℝ) ≤ 3 * (W : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
      have h2 : (M : ℝ) ^ (1 / 200 : ℝ) ≤ (M : ℝ) ^ (195 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      have hlog_b : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 600 * (W : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ) := by
        have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith only [hlog, hm]
      dsimp [B_lo]
      exact (mul_le_mul_of_nonneg_left hlog_b (by positivity)).trans_eq (by ring)
    have hR10 : (R : ℝ) ^ 10 ≤ (M : ℝ) ^ (1 / 100 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 10).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)
    have hconst : 2 * (48600 * (200 : ℝ) ^ 4 * (3 * (W : ℝ)) ^ 2 + 600 * (W : ℝ) ^ 2 * (K : ℝ)) ≤ C_all * (7 * ε_dec / 8) := by
      have hlhs : 2 * (48600 * (200 : ℝ) ^ 4 * (3 * (W : ℝ)) ^ 2 + 600 * (W : ℝ) ^ 2 * (K : ℝ)) =
          1399680000000000 * (W : ℝ) ^ 2 + 1200 * ((W : ℝ) ^ 2 * (K : ℝ)) := by ring
      dsimp [C_all]; rw [hlhs]; field_simp [hε_dec.ne']
      have h1 : (1 : ℝ) ≤ 1 + C_grh := by linarith only [hC_grh]
      have h3 : (W : ℝ) ^ 2 ≤ (1 + (W : ℝ)) ^ 3 := by nlinarith only [sq_nonneg (W : ℝ), hW2r]
      have h4 : (W : ℝ) ^ 2 * (K : ℝ) ≤ (1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ)) := mul_le_mul h3 (by linarith only) (Nat.cast_nonneg _) (by positivity)
      have h3k : (W : ℝ) ^ 2 ≤ (1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ)) := h3.trans (le_mul_of_one_le_right (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) K]))
      have hc : (1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ)) ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h1) (by positivity)
      calc (W : ℝ) ^ 2 * (1399680000000000 + 1200 * (K : ℝ)) * 8
          = 11197440000000000 * (W : ℝ) ^ 2 + 9600 * ((W : ℝ) ^ 2 * (K : ℝ)) := by ring
        _ ≤ (11197440000000000 + 9600) * ((1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ))) := by linarith only [h3k, h4]
        _ ≤ (10 : ℝ) ^ 20 * 7 * ((1 + C_grh) * (1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ))) :=
            mul_le_mul (by norm_num) hc (by positivity) (by norm_num)
        _ = (1 + C_grh) * (1 + (W : ℝ)) ^ 3 * (1 + (K : ℝ)) * (10 : ℝ) ^ 20 * 7 := by ring
    have hMmn_nn : 0 ≤ (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ) := by positivity
    have hpow : (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ) * C_all ≤ (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hCall_le hMmn_nn
      conv_rhs at this => rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; norm_num
      exact this.trans ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _))
    rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
    have hstep := (mul_le_mul hcnorm_le hSL_bd (norm_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hR10 (add_le_add hBm_le hBlo_le) (by positivity) (by positivity)) (by norm_num))
    have hm1 := mul_le_mul_of_nonneg_right hconst hMmn_nn
    have hm2 := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 7 * ε_dec / 8 by positivity)
    linarith only [hstep, hm1, hm2,
      show 2 * ((M : ℝ) ^ (1 / 100 : ℝ) * (48600 * (200 : ℝ) ^ 4 * (3 * (W : ℝ)) ^ 2 * (M : ℝ) ^ (195 / 200 : ℝ) +
          600 * (W : ℝ) ^ 2 * (K : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ))) =
        2 * (48600 * (200 : ℝ) ^ 4 * (3 * (W : ℝ)) ^ 2 + 600 * (W : ℝ) ^ 2 * (K : ℝ)) *
          ((M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ)) by ring,
      show C_all * (7 * ε_dec / 8) * ((M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ)) =
        (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (195 / 200 : ℝ) * C_all * (7 * ε_dec / 8) by ring]

set_option maxHeartbeats 1200000 in
/-- Interval lower bound for the cluster-weighted prime indicator on `[c_lo * M, c_hi * M]`. -/
theorem cluster_interval_prime_lower {c_lo c_hi : ℝ} {K D R0 : ℕ} {B τ ε : ℝ}
    (hc_lo : 0 < c_lo) (hc_lt : c_lo < c_hi) (hc_hi : c_hi ≤ 95 / 100)
    (hK12 : 10 ^ 12 ≤ K) (hD10 : 10 ≤ D) (hD_K10 : (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ))
    (hD64 : Nat.ceil (64 / ε) * 2 ^ (4 * K * K) ≤ D)
    (_hR0_100 : 100 ≤ R0) (hBpos : 0 < B) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    (hε0 : 0 < ε) (hε960 : ε ≤ 1 / 960) :
    ∃ M_p : ℕ, ∀ M : ℕ, M_p ≤ M →
      ∀ b : ℕ, 1 ≤ b → b < TZPS.primorial D → Nat.Coprime b (TZPS.primorial D) →
        ∀ j : Fin K,
          let W := TZPS.primorial D
          let R := Nat.floor ((M : ℝ) ^ (1 / 1000 : ℝ))
          let lam := lambdaOfY K R W (yMaynard W B τ R)
          let Ilo := Nat.ceil (c_lo * (M : ℝ))
          let Ihi := Nat.floor (c_hi * (M : ℝ))
          (c_hi - c_lo - 1 / 1000) * (M : ℝ) ≤
            ((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
              ∑ x ∈ Finset.Icc Ilo Ihi,
                if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
                  Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x
                else 0 := by
  set W := TZPS.primorial D
  obtain ⟨hW2, _, _⟩ := primorial_props (by omega : 2 ≤ D)
  have hKD : K ≤ D := k_le_D_of_bound (by omega) hD_K10
  obtain ⟨C_grh, hC_grh, hgrh_raw⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := fun q a X => hgrh_raw q a X
  set C_p : ℝ := (1 + C_grh) * (1 + (W : ℝ)) ^ 3 * (10 : ℝ) ^ 12
  set M_p := max (max (2 ^ 2000) (Nat.ceil ((K + 10 : ℝ) / c_lo) + 10))
    (max (Nat.ceil (10 / (c_hi - c_lo)) + 10) ((Nat.ceil C_p + 2) ^ 10))
  refine ⟨M_p, fun M hM b hb1 hbW hbc j => ?_⟩
  intro W' R lam Ilo Ihi
  change (c_hi - c_lo - 1 / 1000) * (M : ℝ) ≤ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hW2r : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW2
  have hWpos : (0 : ℝ) < (W : ℝ) := by linarith
  have hM_2p : 2 ^ 2000 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hIlo_gt : K + 2 < Ilo := by
    have h1 : (K + 10 : ℝ) / c_lo ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) ((le_max_right _ _).trans ((le_max_left _ _).trans hM)))
    have h2 : (K + 10 : ℝ) ≤ c_lo * (M : ℝ) := (div_le_iff₀' hc_lo).mp h1
    exact_mod_cast (show (K + 2 : ℝ) < (Ilo : ℝ) by linarith [Nat.le_ceil (c_lo * (M : ℝ))])
  have hIhi_lt : Ihi + 1 ≤ M := by
    have h1 : (Ihi : ℝ) ≤ (95 / 100 : ℝ) * (M : ℝ) := (Nat.floor_le (mul_nonneg (by linarith) hMpos.le)).trans (mul_le_mul_of_nonneg_right hc_hi hMpos.le)
    have h2 : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast ((show 1000 ≤ 2 ^ 10 by norm_num).trans ((Nat.pow_le_pow_right (by norm_num) (by omega : 10 ≤ 2000)).trans hM_2p))
    exact_mod_cast (show (Ihi : ℝ) + 1 ≤ (M : ℝ) by linarith)
  have hIlo_le : Ilo ≤ Ihi + 1 := by
    have h1 : 10 / (c_hi - c_lo) ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) ((le_max_left _ _).trans ((le_max_right _ _).trans hM)))
    have h2 : (10 : ℝ) ≤ (c_hi - c_lo) * (M : ℝ) := (div_le_iff₀' (by linarith)).mp h1
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ c_lo * (M : ℝ) by positivity)
    have h4 := Nat.lt_floor_add_one (c_hi * (M : ℝ))
    exact_mod_cast (show (Ilo : ℝ) ≤ (Ihi : ℝ) + 1 by linarith)
  have hR2 : 2 ≤ R := by
    refine Nat.le_floor ?_
    have h1 : (2 : ℝ) ^ 1000 ≤ (M : ℝ) := by
      exact_mod_cast ((Nat.pow_le_pow_right (by norm_num) (by omega : 1000 ≤ 2000)).trans hM_2p)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have hR_le : (R : ℝ) ≤ (M : ℝ) ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  set y := yMaynard W B τ R
  have hlam : ∑ d ∈ TupleBox K R W, |lam d| ≤ (R : ℝ) ^ 5 :=
    sum_abs_lambdaOfY_le_pow5 (by omega) hKD (fun _ hr => yMaynard_supp hr) (abs_yMaynard_le_one hBpos.le hτ0.le hR2)
  have hQ2_half : 1 / 2 ≤ Q2 R W j lam := by
    have h1 := one_le_D2_diag_yMaynard (K := K) (W := W) hBpos.le hτ0.le hR2 j
    have h2 := Q2_lower_eps (by omega) hε0 (by linarith) hD64 j y (fun _ hr => yMaynard_supp hr) (yMaynard_nonneg hBpos.le hR2) (yMaynard_dec hBpos.le hR2)
    nlinarith only [h1, h2, hε960]
  have hQ2_pos : 0 < Q2 R W j lam := by linarith
  have hT_bd : ∀ T : ℕ, 2 ≤ T → T ≤ M → j.val < T →
      |((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
          (∑ x ∈ Finset.range T, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x) - (T : ℝ)| ≤
        (M : ℝ) / 4000 := by
    intro T hT2 hTM hjT
    have hq1 := sum_wExcl_vonMangoldt_q1 (by omega) hKD (by omega) hT2 hb1 hbW hbc hjT hlam hC_grh hgrh (β := 0)
    dsimp only at hq1
    simp only [zero_mul, phase, GoldbachMajorArc.phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, abs_zero, add_zero, one_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hq1
    change |((W.totient : ℝ) / (W : ℝ)) *
        (∑ x ∈ Finset.range T, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x) -
        Q2 R W j lam * (T : ℝ)| ≤ _ at hq1
    have hdiv : |((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
        (∑ x ∈ Finset.range T, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x) - (T : ℝ)| =
        |((W.totient : ℝ) / (W : ℝ)) *
          (∑ x ∈ Finset.range T, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x) -
          Q2 R W j lam * (T : ℝ)| / Q2 R W j lam := by
      generalize (∑ x ∈ Finset.range T, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x) = S_tmp
      rw [eq_div_iff hQ2_pos.ne']
      calc |((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) * S_tmp - (T : ℝ)| * Q2 R W j lam
          = |((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) * S_tmp - (T : ℝ)| * |Q2 R W j lam| := by rw [abs_of_pos hQ2_pos]
        _ = |(((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) * S_tmp - (T : ℝ)) * Q2 R W j lam| := (abs_mul _ _).symm
        _ = _ := by congr 1; field_simp [hQ2_pos.ne']
    rw [hdiv, div_le_iff₀ hQ2_pos]
    have hR10 : (R : ℝ) ^ 10 ≤ (M : ℝ) ^ (1 / 100 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 10).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)
    have hTR : (T : ℝ) ≤ (M : ℝ) := by exact_mod_cast hTM
    have hTpos : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    have hR2_le_M : (R : ℝ) ^ 2 ≤ (M : ℝ) :=
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2).trans_eq
        (show ((M : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (M : ℝ) ^ (1 / 500 : ℝ) by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _))
    have hsq_le : Real.sqrt ((3 * W * T : ℕ) : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
      exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hW2r]⟩) (Real.rpow_le_rpow (Nat.cast_nonneg _) hTR (by norm_num)) (by positivity) (by positivity)
    have hlog := log_le_inv_rpow (u := 6 * (W : ℝ) * (M : ℝ)) (c := 1 / 100) (by positivity) (by norm_num)
    rw [Real.mul_rpow (by positivity) hMpos.le] at hlog
    have h6W : (6 * (W : ℝ)) ^ (1 / 100 : ℝ) ≤ 6 * (W : ℝ) := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
    have hlog_m : Real.log (6 * (W : ℝ) * (M : ℝ)) ≤ 600 * (W : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) := by nlinarith only [hlog, h6W, Real.rpow_nonneg hMpos.le (1 / 100 : ℝ)]
    have hlog_sq : (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ))) ^ 2 ≤ 4 * (600 * (W : ℝ)) ^ 2 * (M : ℝ) ^ (1 / 50 : ℝ) := by
      have h1 : Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ)) ≤ 2 * Real.log (6 * (W : ℝ) * (M : ℝ)) := by
        rw [show (2 : ℝ) * Real.log (6 * (W : ℝ) * (M : ℝ)) = Real.log ((6 * (W : ℝ) * (M : ℝ)) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
        have h1a : 6 * (W : ℝ) * (R : ℝ) ^ 2 ≤ 6 * (W : ℝ) * (M : ℝ) := by nlinarith only [hWpos, hR2_le_M]
        have h1b : (W : ℝ) * (T : ℝ) ≤ 6 * (W : ℝ) * (M : ℝ) := by nlinarith only [hWpos, hMpos, hTR]
        exact Real.log_le_log (by positivity) (by
          have hm := mul_le_mul h1a h1b (by positivity) (by positivity)
          linarith only [hm, show 6 * (W : ℝ) * (R : ℝ) ^ 2 * ((W : ℝ) * (T : ℝ)) = 6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ) by ring,
            show 6 * (W : ℝ) * (M : ℝ) * (6 * (W : ℝ) * (M : ℝ)) = (6 * (W : ℝ) * (M : ℝ)) ^ (2 : ℕ) by ring])
      have hR2_1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ R ^ 2 by nlinarith only [hR2])
      have h6wr1 : (1 : ℝ) ≤ 6 * (W : ℝ) * (R : ℝ) ^ 2 := by nlinarith only [hW2r, hR2_1]
      have hwt1 : (1 : ℝ) ≤ (W : ℝ) * (T : ℝ) := by nlinarith only [hW2r, hTpos]
      have hge1 : (1 : ℝ) ≤ 6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ) := by
        have hm := mul_le_mul h6wr1 hwt1 zero_le_one (by positivity)
        linarith only [hm, show 6 * (W : ℝ) * (R : ℝ) ^ 2 * ((W : ℝ) * (T : ℝ)) = 6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ) by ring]
      have h2 := pow_le_pow_left₀ (Real.log_nonneg hge1) (h1.trans (mul_le_mul_of_nonneg_left hlog_m (by norm_num))) 2
      exact h2.trans_eq (by rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 100 : ℝ)), ← Real.rpow_mul hMpos.le]; norm_num; ring)
    have hlog3 : Real.log (3 * (W : ℝ) * (T : ℝ)) ≤ 600 * (W : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) :=
      (Real.log_le_log (by positivity) (by nlinarith only [hWpos, hMpos, hTR, hTpos])).trans hlog_m
    have hM50 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have hM100 : (M : ℝ) ^ (1 / 100 : ℝ) ≤ (M : ℝ) ^ (1 / 50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hMhalf : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have hbr : 2 * C_grh * Real.sqrt ((3 * W * T : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ))) ^ 2 +
        2 * Real.log (3 * (W : ℝ) * (T : ℝ)) + 4 ≤ C_p / 8000 * (M : ℝ) ^ (13 / 25 : ℝ) := by
      have hm_eq : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 50 : ℝ) = (M : ℝ) ^ (13 / 25 : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
      have htA : 2 * C_grh * Real.sqrt ((3 * W * T : ℕ) : ℝ) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (W : ℝ) * (T : ℝ))) ^ 2 ≤
          8640000 * C_grh * (W : ℝ) ^ 3 * (M : ℝ) ^ (13 / 25 : ℝ) := by
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hlog_sq (sq_nonneg _) (by positivity)).trans_eq (by rw [← hm_eq]; ring)
      have hW3 : (W : ℝ) ^ 3 ≤ (1 + (W : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only) 3
      have hW1 : (W : ℝ) ≤ (1 + (W : ℝ)) ^ 3 := (by linarith only : (W : ℝ) ≤ 1 + (W : ℝ)).trans (le_self_pow₀ (by linarith only [hW2r]) (by decide))
      have hW0 : (1 : ℝ) ≤ (1 + (W : ℝ)) ^ 3 := one_le_pow₀ (by linarith only [hW2r])
      have hM100_13 : (M : ℝ) ^ (1 / 100 : ℝ) ≤ (M : ℝ) ^ (13 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      have h1_13 : (1 : ℝ) ≤ (M : ℝ) ^ (13 / 25 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have hc1 : C_grh * (W : ℝ) ^ 3 ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 3 := mul_le_mul (by linarith only) hW3 (by positivity) (by linarith only [hC_grh])
      have hc2 : (W : ℝ) ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 3 := hW1.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hC_grh]))
      have hc3 : (1 : ℝ) ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 3 := hW0.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hC_grh]))
      dsimp [C_p]; nlinarith only [htA, hlog3, hM100_13, h1_13, hc1, hc2, hc3, hW2r]
    have hCp_le : C_p ≤ (M : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : C_p ^ 10 ≤ (M : ℝ) := (pow_le_pow_left₀ (by positivity) (show C_p ≤ ((Nat.ceil C_p + 2 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil C_p]) 10).trans
        (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hpow : (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) ≤ (M : ℝ) := by
      rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos]
      exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _)
    have hm1 := mul_le_mul hR10 hbr (by have : 0 ≤ Real.log (3 * (W : ℝ) * (T : ℝ)) := Real.log_nonneg (by nlinarith only [hW2r, hTpos]); positivity) (by positivity)
    have hstep : (M : ℝ) ^ (1 / 100 : ℝ) * (C_p / 8000 * (M : ℝ) ^ (13 / 25 : ℝ)) ≤ (M : ℝ) / 8000 := by
      have := mul_le_mul_of_nonneg_left hCp_le (show 0 ≤ (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ) / 8000 by positivity)
      linarith only [this, hpow, show (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ) / 8000 * C_p =
        (M : ℝ) ^ (1 / 100 : ℝ) * (C_p / 8000 * (M : ℝ) ^ (13 / 25 : ℝ)) by ring,
        show (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ) / 8000 * (M : ℝ) ^ (1 / 10 : ℝ) =
        (M : ℝ) ^ (1 / 100 : ℝ) * (M : ℝ) ^ (13 / 25 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) / 8000 by ring]
    have hmq := mul_le_mul_of_nonneg_left hQ2_half (show 0 ≤ (M : ℝ) / 4000 by positivity)
    linarith only [hq1, hm1, hstep, hmq]
  have h1 := hT_bd (Ihi + 1) (by omega) hIhi_lt (by have := j.isLt; omega)
  have h2 := hT_bd Ilo (by omega) (hIlo_le.trans hIhi_lt) (by have := j.isLt; omega)
  have hsdiff : ∑ x ∈ Finset.Icc Ilo Ihi, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x =
      (∑ x ∈ Finset.range (Ihi + 1), ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x) -
      (∑ x ∈ Finset.range Ilo, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x) := by
    have hset : Finset.Icc Ilo Ihi = Finset.range (Ihi + 1) \ Finset.range Ilo := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega
    rw [hset, Finset.sum_sdiff_eq_sub (Finset.range_mono hIlo_le)]
  have hjM : j.val < M := lt_of_lt_of_le (Nat.lt_trans j.isLt (Nat.lt_trans (Nat.lt_add_of_pos_right (by norm_num)) hIlo_gt)) (hIlo_le.trans hIhi_lt)
  have hM2n : 2 ≤ M := le_trans (by omega : 2 ≤ K + 2) (le_trans hIlo_gt.le (hIlo_le.trans hIhi_lt))
  have hpl := sum_prime_sub_vonMangoldt_le (by omega) (by omega) hM2n hb1 hbW hjM hlam
    (Finset.Icc Ilo Ihi) (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2) hIhi_lt))
    (fun _ => 1) (fun _ => by simp)
  simp only [mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hpl
  have hpl_small : ((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
      (4 * (R : ℝ) ^ 11 * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ))) ≤ (M : ℝ) / 4000 := by
    have hc2 : (W.totient : ℝ) / (W : ℝ) / Q2 R W j lam ≤ 2 := by
      have : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr (by exact_mod_cast Nat.totient_le W)
      rw [div_le_iff₀ hQ2_pos]; linarith
    have hR11 : (R : ℝ) ^ 11 ≤ (M : ℝ) ^ (11 / 1000 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 11).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)
    have hsq : Real.sqrt ((3 * W * M : ℕ) : ℝ) ≤ 3 * (W : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (M : ℝ)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hW2r]⟩) (by positivity)
    have hlog := log_le_inv_rpow (u := 3 * (W : ℝ) * (M : ℝ)) (c := 1 / 100) (by positivity) (by norm_num)
    rw [Real.mul_rpow (by positivity) hMpos.le] at hlog
    have h3W : (3 * (W : ℝ)) ^ (1 / 100 : ℝ) ≤ 3 * (W : ℝ) := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
    have hlog_m : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 300 * (W : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) := by nlinarith only [hlog, h3W, Real.rpow_nonneg hMpos.le (1 / 100 : ℝ)]
    have hCp_le : C_p ≤ (M : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : C_p ^ 10 ≤ (M : ℝ) := (pow_le_pow_left₀ (by positivity) (show C_p ≤ ((Nat.ceil C_p + 2 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil C_p]) 10).trans
        (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hconst : 2 * (4 * 3 * 300 * (W : ℝ) ^ 2) ≤ C_p / 4000 := by
      have h1 : (1 + (W : ℝ)) ^ 3 ≤ (1 + C_grh) * (1 + (W : ℝ)) ^ 3 := le_mul_of_one_le_left (by positivity) (by linarith)
      dsimp [C_p]; nlinarith only [sq_nonneg (W : ℝ), hWpos, h1, hW2r, hC_grh]
    have hpow : (M : ℝ) ^ (11 / 1000 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) * C_p ≤ (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hCp_le (by positivity : 0 ≤ (M : ℝ) ^ (11 / 1000 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ))
      conv_rhs at this => rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; norm_num
      exact this.trans ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _))
    have hlog_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith only [hW2r, hM1])
    have hcore := mul_le_mul (mul_le_mul hR11 hsq (Real.sqrt_nonneg _) (by positivity)) hlog_m hlog_nn (by positivity)
    have hcore2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ (W.totient : ℝ) / (W : ℝ) / Q2 R W j lam)
    have hcore3 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 4 * ((M : ℝ) ^ (11 / 1000 : ℝ) * (3 * (W : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) * (300 * (W : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ))))
    have hcore4 := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (M : ℝ) ^ (11 / 1000 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ))
    linarith [hcore2, hcore3, hcore4, hpow,
      show 2 * (4 * ((M : ℝ) ^ (11 / 1000 : ℝ) * (3 * (W : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) * (300 * (W : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ)))) =
        2 * (4 * 3 * 300 * (W : ℝ) ^ 2) * ((M : ℝ) ^ (11 / 1000 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ)) by ring]
  have hlen : (c_hi - c_lo) * (M : ℝ) - 1 ≤ ((Ihi + 1 : ℕ) : ℝ) - (Ilo : ℝ) := by
    have hlt1 := Nat.lt_floor_add_one (c_hi * (M : ℝ))
    have hlt2 := Nat.ceil_lt_add_one (show 0 ≤ c_lo * (M : ℝ) by positivity)
    push_cast; linarith
  have h1le : (1 : ℝ) ≤ (M : ℝ) / 4000 := by
    have h4k : (4000 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast ((show 4000 ≤ 2 ^ 12 by norm_num).trans ((Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ 2000)).trans hM_2p))
    linarith
  have hpl_r : |(∑ x ∈ Finset.Icc Ilo Ihi, if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
      Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x else 0) -
      ∑ x ∈ Finset.Icc Ilo Ihi, ArithmeticFunction.vonMangoldt (W * (x + j.val) + b) * wExcl K R W b lam j x| ≤
      4 * (R : ℝ) ^ 11 * Real.sqrt ((3 * W * M : ℕ) : ℝ) * Real.log (3 * (W : ℝ) * (M : ℝ)) := by
    have hcast_eq : ((∑ x ∈ Finset.Icc Ilo Ihi, if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
        Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x else 0 : ℝ) : ℂ) =
        ∑ x ∈ Finset.Icc Ilo Ihi, if (TZPS.primorial D * (x + j.val) + b).Prime ∧ R < TZPS.primorial D * (x + j.val) + b then
          ((Real.log ((TZPS.primorial D * (x + j.val) + b : ℕ) : ℝ) * wExcl K R (TZPS.primorial D) b lam j x : ℝ) : ℂ) else 0 := by
      dsimp only [W]; rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [← hcast_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hpl
    exact hpl
  have hc_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) / Q2 R W j lam := by positivity
  have hpl_sc := (mul_le_mul_of_nonneg_left hpl_r hc_nn).trans hpl_small
  rw [← abs_of_nonneg hc_nn, ← abs_mul, mul_sub] at hpl_sc
  rw [abs_le] at h1 h2 hpl_sc
  rw [hsdiff, mul_sub] at hpl_sc
  linarith only [h1.1, h2.2, hpl_sc.1, hlen, h1le]

set_option maxHeartbeats 800000 in
/-- Nonnegativity of `Q1` and interval upper bound for `wFull` on `[c_lo * M, c_hi * M]`. -/
theorem cluster_interval_wFull_upper {c_lo c_hi : ℝ} {K D R0 : ℕ} {B τ : ℝ}
    (hc_lo : 0 < c_lo) (hc_lt : c_lo < c_hi) (hc_hi : c_hi ≤ 95 / 100)
    (hK12 : 10 ^ 12 ≤ K) (hD10 : 10 ≤ D) (hD_K10 : (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ))
    (_hR0_100 : 100 ≤ R0) (hBpos : 0 < B) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) :
    ∃ M_f : ℕ, ∀ M : ℕ, M_f ≤ M →
      ∀ b : ℕ, 1 ≤ b → b < TZPS.primorial D → Nat.Coprime b (TZPS.primorial D) →
        let W := TZPS.primorial D
        let R := Nat.floor ((M : ℝ) ^ (1 / 1000 : ℝ))
        let lam := lambdaOfY K R W (yMaynard W B τ R)
        let Ilo := Nat.ceil (c_lo * (M : ℝ))
        let Ihi := Nat.floor (c_hi * (M : ℝ))
        0 ≤ Q1 K R W lam ∧
        ∑ x ∈ Finset.Icc Ilo Ihi, wFull K R W b lam x ≤
          (c_hi - c_lo + 1 / 1000) * (M : ℝ) * Q1 K R W lam + (M : ℝ) ^ (1 / 2 : ℝ) := by
  set W := TZPS.primorial D
  obtain ⟨hW2, _, _⟩ := primorial_props (by omega : 2 ≤ D)
  have hKD : K ≤ D := k_le_D_of_bound (by omega) hD_K10
  set M_f := max (2 ^ 2000) (Nat.ceil (10 / (c_hi - c_lo)) + 10)
  refine ⟨M_f, fun M hM b _ hbW _ => ?_⟩
  intro W' R lam Ilo Ihi
  change 0 ≤ Q1 K R W lam ∧ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hM_2p : 2 ^ 2000 ≤ M := le_trans (le_max_left _ _) hM
  have hR2 : 2 ≤ R := by
    refine Nat.le_floor ?_
    have h1 : (2 : ℝ) ^ 1000 ≤ (M : ℝ) := by
      exact_mod_cast ((Nat.pow_le_pow_right (by norm_num) (by omega : 1000 ≤ 2000)).trans hM_2p)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have hR_le : (R : ℝ) ≤ (M : ℝ) ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  set y := yMaynard W B τ R
  have hlam : ∑ d ∈ TupleBox K R W, |lam d| ≤ (R : ℝ) ^ 5 :=
    sum_abs_lambdaOfY_le_pow5 (by omega) hKD (fun _ hr => yMaynard_supp hr) (abs_yMaynard_le_one hBpos.le hτ0.le hR2)
  have hQ1_eq : Q1 K R W lam = ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
      if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        lam d * lam e / ((∏ i : Fin K, Nat.lcm (d i) (e i) : ℕ) : ℝ)
      else 0 := by
    unfold Q1
    have hsub : TupleBox K R W ⊆ SqfTupleBox K R W := Finset.filter_subset _ _
    symm
    refine (Finset.sum_subset hsub fun d _ hd => Finset.sum_eq_zero fun e _ => by
      dsimp only [lam]; rw [lambdaOfY_eq_zero_of_not_TupleBox y (fun _ hr => yMaynard_supp hr) hd, zero_mul, zero_div, ite_self]).trans
      (Finset.sum_congr rfl fun d hd => ?_)
    by_cases hdt : d ∈ TupleBox K R W
    · refine (Finset.sum_subset hsub fun e _ he => by
        dsimp only [lam]; rw [lambdaOfY_eq_zero_of_not_TupleBox y (fun _ hr => yMaynard_supp hr) he, mul_zero, zero_div, ite_self]).trans
        (Finset.sum_congr rfl fun e he => ?_)
      by_cases het : e ∈ TupleBox K R W
      · have hiff : (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ↔
            (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v)) :=
          ⟨fun h u v huv => ((coprime_of_squarefree_prod (Finset.mem_filter.mp hdt).2.1 huv).mul_right (h u v huv)).mul_left
              ((h v u huv.symm).symm.mul_right (coprime_of_squarefree_prod (Finset.mem_filter.mp het).2.1 huv)),
           fun h u v huv => (h u v huv).coprime_dvd_left (dvd_mul_right _ _) |>.coprime_dvd_right (dvd_mul_left _ _)⟩
        rw [Nat.cast_prod]; by_cases h : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      · have hze : lam e = 0 := lambdaOfY_eq_zero_of_not_TupleBox y (fun _ hr => yMaynard_supp hr) het
        rw [hze]; simp
    · rw [Finset.sum_eq_zero fun e _ => by dsimp only [lam]; rw [lambdaOfY_eq_zero_of_not_TupleBox y (fun _ hr => yMaynard_supp hr) hdt, zero_mul, zero_div, ite_self],
        Finset.sum_eq_zero fun e _ => by dsimp only [lam]; rw [lambdaOfY_eq_zero_of_not_TupleBox y (fun _ hr => yMaynard_supp hr) hdt, zero_mul, zero_div, ite_self]]
  have hrange : ∀ T : ℕ, 1 ≤ T → |∑ x ∈ Finset.range (T + 1), wFull K R W b lam x - (T : ℝ) * Q1 K R W lam| ≤ (R : ℝ) ^ 10 := fun T _ => by
    have hexp : ∑ x ∈ Finset.range (T + 1), wFull K R W b lam x = ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
        if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e * (((Finset.range (T + 1)).filter (fun x => ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b)).card : ℝ)
        else 0 := by
      have hwe : ∀ x, wFull K R W b lam x = ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
          if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧
             (∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b) then lam d * lam e else 0 :=
        fun x => wFull_expand_pair hKD x
      simp_rw [hwe]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · rw [ite_eq_left hp]
        have hfe : ∑ x ∈ Finset.range (T + 1),
            (if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧
                (∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b) then lam d * lam e else 0) =
            ∑ x ∈ Finset.range (T + 1),
              if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b then lam d * lam e else 0 :=
          Finset.sum_congr rfl fun x _ => if_congr (and_iff_right hp) rfl rfl
        rw [hfe, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [ite_eq_right hp]; exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hp h.1
    rw [hexp, hQ1_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hbd : ∀ d ∈ TupleBox K R W, |∑ e ∈ TupleBox K R W, (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e * (((Finset.range (T + 1)).filter (fun x => ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b)).card : ℝ) else 0) -
        (T : ℝ) * ∑ e ∈ TupleBox K R W, (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / ((∏ i : Fin K, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0)| ≤
        ∑ e ∈ TupleBox K R W, |lam d| * |lam e| := fun d hd => by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
      by_cases hp : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · rw [ite_eq_left hp, ite_eq_left hp, show lam d * lam e * _ - (T : ℝ) * (lam d * lam e / _) =
          lam d * lam e * ((((Finset.range (T + 1)).filter (fun x => ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ W * (x + i.val) + b)).card : ℝ) -
            (T : ℝ) / ((∏ i : Fin K, Nat.lcm (d i) (e i) : ℕ) : ℝ)) by ring, abs_mul, abs_mul]
        obtain ⟨hL1, _, hLW, hLpair, _, _, _, _⟩ := pair_lcm_props hd he hp
        obtain ⟨xL, hxL_lt, hxL_iff⟩ := crt_tuple_class (by omega) hbW hL1 hLW hLpair
        rw [Finset.filter_congr fun x _ => hxL_iff x]
        exact mul_le_of_le_one_right (by positivity) (card_range_mod_approx (Nat.succ_le_of_lt (Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hL1 i))) hxL_lt)
      · rw [ite_eq_right hp, ite_eq_right hp, mul_zero, sub_self, abs_zero]; positivity
    exact (Finset.sum_le_sum hbd).trans (by
      rw [← Finset.sum_mul_sum, ← sq]
      exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hlam 2).trans_eq (by ring))
  have hQ1_nn : 0 ≤ Q1 K R W lam := by
    by_contra hneg; push Not at hneg
    set T := Nat.ceil (((R : ℝ) ^ 10 + 2) / (-Q1 K R W lam)) + 1
    have hT_ge : ((R : ℝ) ^ 10 + 2) / (-Q1 K R W lam) < (T : ℝ) := by dsimp only [T]; push_cast; linarith [Nat.le_ceil (((R : ℝ) ^ 10 + 2) / (-Q1 K R W lam))]
    have hprod : (R : ℝ) ^ 10 + 2 < (T : ℝ) * (-Q1 K R W lam) := (div_lt_iff₀ (by linarith)).mp hT_ge
    have hr := (abs_le.mp (hrange T (Nat.succ_le_succ (Nat.zero_le _)))).2
    have hnn : 0 ≤ ∑ x ∈ Finset.range (T + 1), wFull K R W b lam x := Finset.sum_nonneg fun _ _ => wFull_nonneg _ _ _ _ _ _
    linarith
  refine ⟨hQ1_nn, ?_⟩
  have hIlo_1 : 1 ≤ Ilo := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hgap10 : (10 : ℝ) ≤ (c_hi - c_lo) * (M : ℝ) := by
    have h1 : 10 / (c_hi - c_lo) ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) hM))
    exact (div_le_iff₀' (by linarith)).mp h1
  have hIlo_le : Ilo ≤ Ihi + 1 := by
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ c_lo * (M : ℝ) by positivity)
    have h4 := Nat.lt_floor_add_one (c_hi * (M : ℝ))
    exact_mod_cast (show (Ilo : ℝ) ≤ (Ihi : ℝ) + 1 by linarith)
  have hIhi_1 : 1 ≤ Ihi := Nat.le_floor (by have hcm : 0 < c_lo * (M : ℝ) := mul_pos hc_lo hMpos; have hg := hgap10; rw [sub_mul] at hg; push_cast; linarith only [hg, hcm])
  have hsdiff : Finset.Icc Ilo Ihi = Finset.range (Ihi + 1) \ Finset.range Ilo := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega
  rw [hsdiff, Finset.sum_sdiff_eq_sub (Finset.range_mono hIlo_le)]
  have hr1 := (abs_le.mp (hrange Ihi hIhi_1)).2
  have hIlo2 : 2 ≤ Ilo ∨ Ilo = 1 := by omega
  have hr2 : ((Ilo - 1 : ℕ) : ℝ) * Q1 K R W lam - (R : ℝ) ^ 10 ≤ ∑ x ∈ Finset.range Ilo, wFull K R W b lam x := by
    rcases hIlo2 with h2 | h1
    · have := (abs_le.mp (hrange (Ilo - 1) (by omega))).1
      rw [Nat.sub_add_cancel hIlo_1] at this; linarith
    · rw [h1]; simp; linarith [wFull_nonneg K R W b lam 0, pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 10]
  have hdiff_len : (Ihi : ℝ) - ((Ilo - 1 : ℕ) : ℝ) ≤ (c_hi - c_lo + 1 / 1000) * (M : ℝ) := by
    rw [Nat.cast_sub hIlo_1, Nat.cast_one]
    have h1 : (Ihi : ℝ) ≤ c_hi * (M : ℝ) := Nat.floor_le (mul_nonneg (by linarith) hMpos.le)
    have h2 : c_lo * (M : ℝ) ≤ (Ilo : ℝ) := Nat.le_ceil _
    have h3 : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast ((show 1000 ≤ 2 ^ 10 by norm_num).trans ((Nat.pow_le_pow_right (by norm_num) (by omega : 10 ≤ 2000)).trans hM_2p))
    linarith
  have h2R10 : 2 * (R : ℝ) ^ 10 ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hR10 : (R : ℝ) ^ 10 ≤ (M : ℝ) ^ (1 / 100 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 10).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num)
    have h2le : (2 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
      have ha : (2 : ℝ) ^ 4 ≤ (M : ℝ) := by exact_mod_cast ((Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ 2000)).trans hM_2p)
      have hb := Real.rpow_le_rpow (by positivity) ha (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
    calc 2 * (R : ℝ) ^ 10 ≤ (M : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / 100 : ℝ) := mul_le_mul h2le hR10 (by positivity) (by positivity)
      _ = (M : ℝ) ^ (26 / 100 : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  linarith [hr1, hr2, mul_le_mul_of_nonneg_right hdiff_len hQ1_nn, h2R10]

end

end MatomakiShao2017

