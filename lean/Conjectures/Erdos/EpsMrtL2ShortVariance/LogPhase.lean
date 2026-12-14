import Conjectures.Erdos.P1201
import Conjectures.Goldbach.DyadicCellShortPrimeFloor

namespace MrtShortVariance

open Complex Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def sieveExponent (L v : ℝ) : ℝ :=
  v ^ 3 / ((10 ^ 17 : ℝ) * L ^ 2)

theorem sieveExponent_nonneg {L v : ℝ} (hv : 0 ≤ v) :
    0 ≤ sieveExponent L v := by unfold sieveExponent; positivity

theorem sieveExponent_le {L v : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (h : v ≤ L) :
    sieveExponent L v ≤ v / 10 := by
  unfold sieveExponent
  apply (div_le_iff₀ (by positivity : 0 < (10 ^ 17 : ℝ) * L ^ 2)).mpr
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h 2) hv
  nlinarith only [hh, mul_nonneg hv (sq_nonneg L)]

theorem sieveExponent_eventually_large :
    ∀ᶠ L : ℝ in atTop, ∀ v : ℝ, L ^ (9 / 10 : ℝ) / 20 ≤ v →
      L ^ (3 / 5 : ℝ) ≤ sieveExponent L v := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop (8000 * 10 ^ 17)]
    with L hL hpow
  intro v hv
  have hL0 : 0 < L := by linarith
  have hpot := pow_le_pow_left₀ (show 0 ≤ L ^ (9 / 10 : ℝ) / 20 by positivity) hv 3
  rw [div_pow, ← Real.rpow_mul_natCast hL0.le] at hpot
  norm_num at hpot
  unfold sieveExponent
  apply (le_div_iff₀ (show 0 < (10 ^ 17 : ℝ) * L ^ 2 by positivity)).mpr
  have he : L ^ (3 / 5 : ℝ) * L ^ 2 * L ^ (1 / 10 : ℝ) = L ^ (27 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have hs := mul_le_mul_of_nonneg_left hpow (show 0 ≤ L ^ (3 / 5 : ℝ) * L ^ 2 by positivity)
  rw [he] at hs
  linarith

private theorem eventually_phase_prefactor (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * (3 * L) ^ 6 + 4 ≤ Real.exp (L ^ (3 / 5 : ℝ)) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 : ℝ) 1
    (by norm_num)).comp (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hh.eventually (eventually_le_nhds (show 0 < 1 / (729 * C + 4) by positivity))]
    with L hL hb
  have hL0 : 0 < L := by linarith
  change (L ^ (3 / 5 : ℝ)) ^ (10 : ℝ) * Real.exp (-(1 : ℝ) * L ^ (3 / 5 : ℝ)) ≤ _ at hb
  rw [← Real.rpow_mul hL0.le, show (3 / 5 : ℝ) * 10 = 6 by norm_num,
    Real.rpow_ofNat, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv] at hb
  have hpos : 0 < 729 * C + 4 := by linarith
  have h := (le_div_iff₀ hpos).mp hb
  rw [div_mul_eq_mul_div] at h
  have hp := (div_le_one (Real.exp_pos _)).mp h
  have hL6 := one_le_pow₀ hL (n := 6)
  calc
    _ ≤ L ^ 6 * (729 * C + 4) := by
      rw [mul_pow]
      norm_num
      linarith only [hL6]
    _ ≤ _ := hp

private theorem dyadic_log_phase {U : ℕ} (hU : 8 ≤ U) {A : ℝ} (hA : 0 ≤ A)
    (t : ℝ)
    (hp : ∀ j ≤ U, ‖∑ n ∈ range j,
      Complex.exp (I * ((-t * Real.log ((U : ℝ) + 1 + n) : ℝ) : ℂ))‖ ≤ A) :
    ∀ l r : ℤ, (U : ℤ) < l → r ≤ 2 * (U : ℤ) →
      ‖∑ n ∈ Icc l r, (n : ℂ) ^ (-((t : ℂ) * I))‖ ≤ 2 * A := by
  intro l r hl hr
  by_cases hrl : r < l
  · rw [Icc_eq_empty_of_lt hrl, sum_empty, norm_zero]
    positivity
  let f : ℤ → ℂ := fun n => (n : ℂ) ^ (-((t : ℂ) * I))
  have hprefix (R : ℤ) (hlo : (U : ℤ) ≤ R) (hhi : R ≤ 2 * (U : ℤ)) :
      ‖∑ n ∈ Ioc (U : ℤ) R, f n‖ ≤ A := by
    let D := (R - (U : ℤ)).toNat
    have hD : (D : ℤ) = R - U := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
    have hDU : D ≤ U := by omega
    have heq : (∑ n ∈ Ioc (U : ℤ) R, f n) = ∑ n ∈ range D, f ((U : ℤ) + n + 1) := by
      symm
      apply sum_bij (fun (n : ℕ) _ => (U : ℤ) + n + 1)
      · intro n hn
        have := mem_range.mp hn
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab
        omega
      · intro n hn
        have hn' := mem_Ioc.mp hn
        let j := (n - (U : ℤ) - 1).toNat
        have hj : (j : ℤ) = n - U - 1 := Int.toNat_of_nonneg (by omega)
        exact ⟨j, mem_range.mpr (by omega), by omega⟩
      · intros
        rfl
    rw [heq]
    have hterm (n : ℕ) : f ((U : ℤ) + n + 1) =
        Complex.exp (I * ((-t * Real.log ((U : ℝ) + 1 + n) : ℝ) : ℂ)) := by
      have hu : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
      have hx : (0 : ℝ) < (U : ℝ) + 1 + n := by positivity
      unfold f
      push_cast
      rw [show (U : ℂ) + n + 1 = (((U : ℝ) + 1 + n : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
      congr 1
      push_cast
      ring
    simp only [hterm]
    exact hp D hDU
  have hs := sum_int_Ioc_consecutive f (b := l - 1) (c := r) (a := (U : ℤ))
    (by omega) (by omega)
  have heq : Ioc (l - 1) r = Icc l r := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [heq] at hs
  change ‖∑ n ∈ Icc l r, f n‖ ≤ _
  rw [show (∑ n ∈ Icc l r, f n) =
    (∑ n ∈ Ioc (U : ℤ) r, f n) - ∑ n ∈ Ioc (U : ℤ) (l - 1), f n by linear_combination hs]
  exact (norm_sub_le _ _).trans
    ((add_le_add (hprefix r (by omega) hr) (hprefix (l - 1) (by omega) (by omega))).trans_eq (by ring))

theorem wide_log_phase_bound :
    ∀ᶠ L : ℝ in atTop, ∀ (v : ℝ) (U : ℕ) (t : ℝ),
      L ^ (9 / 10 : ℝ) / 20 ≤ v → v ≤ L → 1 ≤ v →
      v ≤ Real.log (U : ℝ) → (U : ℝ) ^ (1 / 2 : ℝ) ≤ |t| →
      |t| ≤ Real.exp (2 * L) →
      ∀ l r : ℤ, (U : ℤ) < l → r ≤ 2 * (U : ℤ) →
        ‖∑ n ∈ Icc l r, (n : ℂ) ^ (-((t : ℂ) * I))‖ ≤
          2 * (U : ℝ) * Real.exp (-sieveExponent L v) := by
  obtain ⟨C, hC, hVK⟩ := OAI.V2.V1ro
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_phase_prefactor C hC,
    sieveExponent_eventually_large,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).atTop_div_const
      (by norm_num : (0 : ℝ) < 20)).eventually_ge_atTop 3] with L hL hpre hE0 hlarge
  intro v U t hv hvhi hv1 hU htlo hthi l r hl hr
  let u := Real.log (U : ℝ)
  let w := Real.log |t|
  let lam := w / u
  let E := sieveExponent L v
  have hu : v ≤ u := hU
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by linarith
  have hU0 : (0 : ℝ) < U := by
    by_contra! h
    have hzero : (U : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    dsimp only [u] at hu0
    rw [hzero, Real.log_zero] at hu0
    exact lt_irrefl _ hu0
  have ht0 : 0 < |t| := (Real.rpow_pos_of_pos hU0 _).trans_le htlo
  have hwlo : u / 2 ≤ w := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hU0 (1 / 2 : ℝ)) htlo
    rw [Real.log_rpow hU0] at hh
    linarith
  have hwhi : w ≤ 2 * L := by
    simpa only [Real.log_exp] using Real.log_le_log ht0 hthi
  have hw0 : 0 < w := by linarith
  have hlam : (1 / 2 : ℝ) ≤ lam := (le_div_iff₀ hu0).mpr (by linarith)
  have hlamhi : lam + 1 ≤ 3 * L := by
    have hh := div_le_self hw0.le (show 1 ≤ u by linarith)
    linarith
  have hU8 : 8 ≤ U := by
    have hh := Real.exp_le_exp.mpr (show 3 ≤ u by linarith [hlarge.trans hv])
    rw [Real.exp_log hU0] at hh
    have he : (8 : ℝ) ≤ Real.exp 3 := by
      rw [show Real.exp (3 : ℝ) = Real.exp 1 ^ 3 from (Real.exp_one_pow 3).symm]
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 3
      norm_num at hh ⊢
      exact hh
    exact_mod_cast he.trans hh
  have hhalf : (U : ℝ) ^ (2 / 3 : ℝ) ≤ (U : ℝ) / 2 := by
    have hu8 : (8 : ℝ) ≤ U := by exact_mod_cast hU8
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 8) hu8
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have he : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [he] at hh
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ (U : ℝ) ^ (2 / 3 : ℝ) * (U : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [← Real.rpow_add hU0]; norm_num
  have hteq : |-t| = (U : ℝ) ^ lam := by
    rw [abs_neg, Real.rpow_def_of_pos hU0]
    change |t| = Real.exp (u * (w / u))
    rw [mul_comm u, div_mul_cancel₀ w hu0.ne', Real.exp_log ht0]
  have hgain : 2 * E ≤ u ^ 3 / ((10 ^ 15 : ℝ) * w ^ 2) := by
    have hcube := pow_le_pow_left₀ (show 0 ≤ v by linarith) hu 3
    have hsq := pow_le_pow_left₀ hw0.le hwhi 2
    unfold E sieveExponent
    calc
      _ ≤ v ^ 3 / ((10 ^ 15 : ℝ) * (2 * L) ^ 2) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [show 0 ≤ v ^ 3 * L ^ 2 by positivity]
      _ ≤ _ :=
        (div_le_div_of_nonneg_right hcube (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
  have herr : 2 * E ≤ u / 3 := by
    have hh := sieveExponent_le hL0 (show 0 ≤ v by linarith) hvhi
    linarith
  have heq₁ : (U : ℝ) ^ (-1 / ((10 ^ 15 : ℝ) * lam ^ 2)) =
      Real.exp (-(u ^ 3 / ((10 ^ 15 : ℝ) * w ^ 2))) := by
    rw [Real.rpow_def_of_pos hU0]
    congr 1
    change u * (-1 / ((10 ^ 15 : ℝ) * (w / u) ^ 2)) = _
    field_simp
  have heq₂ : (U : ℝ) ^ (2 / 3 : ℝ) = (U : ℝ) * Real.exp (-u / 3) := by
    rw [Real.rpow_def_of_pos hU0]
    conv_rhs => rw [← Real.exp_log hU0, ← Real.exp_add]
    congr 1
    change u * (2 / 3) = u + -u / 3
    ring
  rw [mul_assoc]
  apply dyadic_log_phase hU8 (by positivity) t _ l r hl hr
  intro j hj
  have hh := hVK U j (by omega) hj 1 (-t) lam (by simp) (by linarith) hhalf hteq
  apply hh.trans
  rw [heq₁, heq₂]
  have hmain := Real.exp_le_exp.mpr (neg_le_neg hgain)
  have htail := Real.exp_le_exp.mpr (show -u / 3 ≤ -(2 * E) by linarith)
  have hp : C * (lam + 1) ^ 6 ≤ C * (3 * L) ^ 6 := by gcongr
  calc
    _ ≤ (U : ℝ) * ((C * (3 * L) ^ 6 + 4) * Real.exp (-(2 * E))) := by
      calc
        _ ≤ (U : ℝ) * (C * (3 * L) ^ 6 * Real.exp (-(2 * E))) +
            4 * ((U : ℝ) * Real.exp (-(2 * E))) := by gcongr
        _ = _ := by ring
    _ ≤ (U : ℝ) * (Real.exp E * Real.exp (-(2 * E))) := by
      have he := Real.exp_le_exp.mpr (hE0 v hv)
      gcongr
      exact hpre.trans he
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end

end MrtShortVariance
