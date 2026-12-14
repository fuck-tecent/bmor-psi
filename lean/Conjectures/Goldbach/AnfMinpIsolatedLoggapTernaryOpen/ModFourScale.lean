import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PrimeCollisionAverage
import Conjectures.Goldbach.BinaryShiftOrderTail

namespace Goldbach.IsolatedLoggap

open Finset Filter
open scoped BigOperators Topology

theorem eventually_log_rpow_bound (m e c : ℝ) (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ u : ℕ in atTop, Real.log (u : ℝ) ^ m ≤ c * (u : ℝ) ^ e := by
  have h := (isLittleO_log_rpow_rpow_atTop m he).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with u hu
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg u) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg u) _)] at hu



theorem eventually_modFour_normalization {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℕ in atTop, ∀ L i : ℕ, 2 ≤ L → L ≤ U →
      (i = 1 ∨ i = 3) → δ * (U : ℝ) ≤ (U : ℝ) - L →
      ((U : ℝ) - L) / (4 * Real.log (U : ℝ)) ≤ (primeClass 4 i L U).card := by
  obtain ⟨C, hC, hcount⟩ := exists_grhPrimeClassLower LFunction_eq_zero_re
  let c := 8 * C + 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog : Tendsto (fun u : ℕ => Real.log (u : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (8 : ℕ), hlog.eventually_ge_atTop 1,
    eventually_log_rpow_bound 2 (1/2) (δ / (4 * c)) (by norm_num) (by positivity)]
    with U hU hlogU hpow
  intro L i hL hLU hi hwidth
  let u : ℝ := U
  let l := Real.log u
  have hu : 0 < u := Nat.cast_pos.mpr (by omega)
  have hl : 0 < l := by change 0 < Real.log (U : ℝ); linarith
  have hlog8 : 0 ≤ Real.log (8 * u) ∧ Real.log (8 * u) ≤ 2 * l := by
    have hu8 : (8 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast hU
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    rw [Real.log_mul (by norm_num) hu.ne']
    exact (by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 8) hu8])
  have hsquare : Real.log (8 * u) ^ 2 ≤ 4 * l ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog8.2) (by linarith [hlog8.1] :
      0 ≤ 2 * l + Real.log (8 * u))]
  have herror : 2*C*Real.sqrt u*Real.log (8*u)^2 + 2*Real.sqrt u*l ≤
      ((U : ℝ) - L) / 4 := by
    have hL2 : l ≤ l^2 := by
      change 1 ≤ l at hlogU
      nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hlogU)]
    have hlog2 : l^2 ≤ δ / (4*c) * Real.sqrt u := by
      simpa only [u, l, Real.sqrt_eq_rpow, Real.rpow_two] using hpow
    calc
      _ ≤ c * Real.sqrt u * l^2 := by
        dsimp [c]
        nlinarith only [mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 2*C*Real.sqrt u by positivity),
          mul_le_mul_of_nonneg_left hL2 (show 0 ≤ 2*Real.sqrt u by positivity)]
      _ ≤ c * Real.sqrt u * (δ / (4*c) * Real.sqrt u) := by
        exact mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = δ * u / 4 := by
        field_simp [hc.ne']
        nlinarith [Real.sq_sqrt hu.le]
      _ ≤ _ := by linarith [hwidth]
  have hic : Nat.Coprime i 4 := by rcases hi with rfl | rfl <;> decide
  have hb := hcount 4 i L U (by decide) hic hL hLU
  have hφ : Nat.totient 4 = 2 := by decide
  rw [hφ] at hb
  push_cast at hb
  norm_num only [show (2 : ℝ) * 4 = 8 by norm_num] at hb
  change (((U : ℝ) - L) / 2 - 2*C*Real.sqrt u*Real.log (8*u)^2 -
    2*Real.sqrt u*l) / l ≤ (primeClass 4 i L U).card at hb
  calc
    _ = (((U : ℝ) - L) / 4) / l := by dsimp [l, u]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right (by linarith [herror]) hl.le).trans hb

private theorem eventually_progression_remainder {C : ℝ} (hC : 0 < C) :
    ∀ᶠ U : ℕ in atTop, ∀ L D : ℕ,
      0 < D → D ≤ U → (D : ℝ) ≤ Real.sqrt (U : ℝ) + 1 →
      Real.log (U : ℝ) / 2 ≤ Real.log (L : ℝ) →
      max ((D : ℝ) + 1) (2*C*Real.sqrt (U : ℝ) *
        Real.log (2*(D : ℝ)*(U : ℝ))^2 / Real.log (L : ℝ)) ≤ (U : ℝ) ^ (5/8 : ℝ) := by
  have hl : Tendsto (fun U : ℕ => Real.log (U : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun U : ℕ => (U : ℝ) ^ (1/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hl.eventually_ge_atTop 2,
    hpower.eventually_ge_atTop 3,
    eventually_log_rpow_bound 2 (1/8) (1/(18*C)) (by norm_num) (by positivity)]
    with U hU hlogU hpowerU hs
  intro L D hD hDU hDreal hlog
  let u : ℝ := U
  have hu : 0 < u := Nat.cast_pos.mpr (by omega)
  have hu2 : (2 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast hU
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hlogL : 1 ≤ Real.log (L : ℝ) := by linarith
  have hadd : u ^ (5/8 : ℝ) = Real.sqrt u * u ^ (1/8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu]
    norm_num
  apply max_le
  · have hsq : 1 ≤ Real.sqrt u :=
      (Real.sqrt_one.symm.le).trans (Real.sqrt_le_sqrt (by linarith))
    rw [hadd]
    exact (show (D : ℝ) + 1 ≤ 3 * Real.sqrt u by linarith).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hpowerU (Real.sqrt_nonneg u))
  · have hlogbound : 0 ≤ Real.log (2*(D : ℝ)*u) ∧
        Real.log (2*(D : ℝ)*u) ≤ 3 * Real.log u := by
      have hDreal1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
      refine ⟨Real.log_nonneg (by nlinarith), ?_⟩
      rw [Real.log_mul (by positivity) hu.ne', Real.log_mul (by norm_num) hDpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu2,
        Real.log_le_log hDpos (show (D : ℝ) ≤ u by dsimp [u]; exact_mod_cast hDU)]
    have hsq : Real.log (2*(D : ℝ)*u)^2 ≤ 9 * Real.log u ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlogbound.2) (by linarith [hlogbound.1] :
        0 ≤ 3 * Real.log u + Real.log (2*(D : ℝ)*u))]
    rw [hadd]
    calc
      _ ≤ 2*C*Real.sqrt u*Real.log (2*(D : ℝ)*u)^2 :=
        div_le_self (by positivity) hlogL
      _ ≤ 18*C*Real.sqrt u*Real.log u^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*C*Real.sqrt u by positivity)]
      _ ≤ 18*C*Real.sqrt u*(1/(18*C)*u^(1/8:ℝ)) := by
        exact mul_le_mul_of_nonneg_left (by simpa only [u, Real.rpow_two] using hs) (by positivity)
      _ = _ := by field_simp [hC.ne']

theorem eventually_reciprocal_sum :
    ∀ᶠ U : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ U) →
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ 2 * Real.log (Real.log (U : ℝ)) := by
  open ErdosStraus.PrimeEstimates.Mertens in
  obtain ⟨C, hC, hmertens⟩ := mertensSecond
  have hl : Tendsto (fun U : ℕ => Real.log (U : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  filter_upwards [eventually_ge_atTop (2 : ℕ), hl.eventually_ge_atTop 1,
    hll.eventually_ge_atTop (mertensSecondConstant + C)] with U hU hlog hloglog
  change mertensSecondConstant + C ≤ Real.log (Real.log (U : ℝ)) at hloglog
  intro P hP
  have hb := (abs_le.mp (hmertens (U : ℝ) (by exact_mod_cast hU))).2
  rw [Nat.floor_natCast] at hb
  have hc : C / Real.log (U : ℝ) ≤ C := div_le_self hC.le hlog
  calc
    _ ≤ primeReciprocalSum U := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun p hp => mem_primesUpTo.mpr (hP p hp)
      · exact fun p _ _ => by positivity
    _ ≤ _ := by linarith

private theorem eventually_absorb_collision_remainder (M a δ : ℝ) (hM : 0 ≤ M)
    (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ U : ℕ in atTop, ∀ (H A S R q : ℝ),
      1 ≤ H → 0 ≤ A → A ≤ a*H^2 → 0 ≤ S → S ≤ 2*Real.log (Real.log (U : ℝ)) →
      H^2 * Real.log (Real.log (U : ℝ))^2 ≤ 8*Real.log (U : ℝ) →
      0 ≤ R → R ≤ (U : ℝ)^(5/8:ℝ) → δ*(U : ℝ)/(4*Real.log (U : ℝ)) ≤ q →
      R*(Real.exp (A*S)-1) ≤ q * (H^2 / H^M) := by
  have hl : Tendsto (fun U : ℕ => Real.log (U : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  filter_upwards [eventually_ge_atTop (2 : ℕ), hl.eventually_ge_atTop 8,
    hll.eventually_ge_atTop (max 1 (128*a)),
    eventually_log_rpow_bound (M+1) (1/4) (δ/4) (by norm_num) (by positivity)]
    with U hU hl8 hll8 hlogpow
  intro H A S R q hH hA haH hS hSle hHcap hR hRu hq
  let u : ℝ := U
  let l := Real.log u
  let b := Real.log l
  have hu : 0 < u := Nat.cast_pos.mpr (by omega)
  have hlpos : 0 < l := by dsimp [l, u]; linarith
  have hb1 : 1 ≤ b := le_max_left _ _ |>.trans hll8
  have hba : 128*a ≤ b := le_max_right _ _ |>.trans hll8
  have hbpos : 0 < b := by linarith
  have hsquare : H^2 ≤ 8*l := by
    calc
      _ = H^2 * 1 := by ring
      _ ≤ H^2 * b^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b-1)]) (sq_nonneg H)
      _ ≤ _ := hHcap
  have hHle : H ≤ l := by
    have hsq : H^2 ≤ l^2 := by
      change 8 ≤ l at hl8
      nlinarith only [hsquare, mul_nonneg (sub_nonneg.mpr hl8) hlpos.le]
    exact (sq_le_sq₀ (by linarith) hlpos.le).mp hsq
  have hexponent : A*S ≤ l/8 := by
    have hprod : A*S ≤ 2*a*H^2*b := by
      have hh := mul_le_mul haH hSle hS (show 0 ≤ a*H^2 by positivity)
      linarith only [hh]
    have hc : (2*a*H^2*b)*b ≤ (l/8)*b := by
      calc
        _ = (2*a)*(H^2*b^2) := by ring
        _ ≤ (2*a)*(8*l) := mul_le_mul_of_nonneg_left hHcap (by positivity)
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hba hlpos.le]
    exact hprod.trans ((mul_le_mul_iff_of_pos_right hbpos).mp hc)
  have hremainder : R*(Real.exp (A*S)-1) ≤ u^(3/4:ℝ) := by
    have hexp : Real.exp (A*S) ≤ u^(1/8:ℝ) := by
      rw [Real.rpow_def_of_pos hu]
      exact Real.exp_le_exp.mpr (by dsimp [l] at hexponent; linarith)
    calc
      _ ≤ R * u^(1/8:ℝ) := mul_le_mul_of_nonneg_left (by linarith) hR
      _ ≤ u^(5/8:ℝ) * u^(1/8:ℝ) := mul_le_mul_of_nonneg_right hRu (by positivity)
      _ = _ := by rw [← Real.rpow_add hu]; norm_num
  have hlarge : u^(3/4:ℝ) ≤ (δ/4)*u / (l * l^M) := by
    apply (le_div_iff₀ (mul_pos hlpos (Real.rpow_pos_of_pos hlpos _))).2
    calc
      _ = u^(3/4:ℝ) * l^(M+1) := by rw [Real.rpow_add hlpos, Real.rpow_one]; ring
      _ ≤ u^(3/4:ℝ) * ((δ/4)*u^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left hlogpow (by positivity)
      _ = _ := by
        rw [← mul_left_comm, ← Real.rpow_add hu]
        norm_num
  have hHpow : H^M ≤ l^M := Real.rpow_le_rpow (by linarith) hHle hM
  have hHp : 0 < H^M := Real.rpow_pos_of_pos (by linarith) _
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ δ*(U : ℝ)/(4*Real.log (U : ℝ))).trans hq
  calc
    _ ≤ u^(3/4:ℝ) := hremainder
    _ ≤ (δ/4)*u / (l*l^M) := hlarge
    _ = (δ*u/(4*l)) / l^M := by ring
    _ ≤ q / l^M := div_le_div_of_nonneg_right hq (by positivity)
    _ ≤ q / H^M := div_le_div_of_nonneg_left hq0 hHp hHpow
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hHp.le
      nlinarith only [mul_nonneg hq0 (show 0 ≤ H^2-1 by nlinarith [sq_nonneg (H-1)])]



theorem eventually_modFour_collision_average {M a δ : ℝ}
    (hM : 0 ≤ M) (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ U : ℕ in atTop, ∀ (P : Finset ℕ) (L D B i : ℕ) (H A : ℝ) (r s : ℤ),
      2 ≤ L → L ≤ U → D ≤ L → U ≤ D^2 → 0 < B →
      (D : ℝ) ≤ Real.sqrt (U : ℝ) + 1 →
      Real.log (U : ℝ) / 2 ≤ Real.log (L : ℝ) →
      δ * (U : ℝ) ≤ (U : ℝ) - L → (i = 1 ∨ i = 3) →
      (∀ p ∈ P, p.Prime ∧ B < p ∧ p ≤ U) → 0 < r.natAbs → r.natAbs ≤ B →
      1 ≤ H → H^M/2 ≤ (B : ℝ) →
      H^2 * Real.log (Real.log (U : ℝ))^2 ≤ 8*Real.log (U : ℝ) →
      0 ≤ A → A ≤ a*H^2 → A ≤ (B : ℝ)/2 →
      (∑ q ∈ primeClass 4 i L U, collisionError P A ((q : ℤ)*r+s)) ≤
        (32*a+1) * (primeClass 4 i L U).card * (H^2 / H^M) := by
  obtain ⟨C,hC,hfinite⟩ := prime_collision_average
  filter_upwards [eventually_modFour_normalization hδ, eventually_progression_remainder hC,
    eventually_reciprocal_sum, eventually_absorb_collision_remainder M a δ hM ha hδ] with
    U hnorm hR hsum habsorb
  intro P L D B i H A r s hL hLU hDL hUD hB hDreal hlog hwidth hi hP hr hrB hH hBscale hHcap hA haH hAB
  let Q := primeClass 4 i L U
  let u : ℝ := U
  let X := (u-(L : ℝ))/Real.log (L : ℝ)
  let R := max ((D : ℝ)+1) (2*C*Real.sqrt u*Real.log (2*(D : ℝ)*u)^2 / Real.log (L : ℝ))
  have hu : 0 < u := Nat.cast_pos.mpr (by omega)
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hlogU : 0 < Real.log u := Real.log_pos (by dsimp [u]; exact_mod_cast (show 1 < U by omega))
  have hΔ : 0 ≤ u-(L : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hLU)
  have hq := hnorm L i hL hLU hi hwidth
  have hX : X ≤ 8*(Q.card : ℝ) := by
    calc
      _ ≤ (u-(L : ℝ))/(Real.log u/2) :=
        div_le_div_of_nonneg_left hΔ (by positivity) hlog
      _ = 8 * ((u-(L : ℝ))/(4*Real.log u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by norm_num)
  have hqLower : δ*u/(4*Real.log u) ≤ (Q.card : ℝ) :=
    (div_le_div_of_nonneg_right hwidth (by positivity)).trans hq
  have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ (D : ℝ)+1).trans (le_max_left _ _)
  have hD : 0 < D := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hUD; omega
  have hmain : 2*X*A/(B : ℝ) ≤ 32*a*(Q.card : ℝ)*(H^2/H^M) := by
    have hHp : 0 < H^M := Real.rpow_pos_of_pos (by linarith) _
    have hnum : 2*X*A ≤ 2*(8*(Q.card : ℝ))*(a*H^2) := by
      gcongr
    calc
      _ ≤ (2*(8*(Q.card : ℝ))*(a*H^2))/(B : ℝ) :=
        div_le_div_of_nonneg_right hnum (Nat.cast_nonneg B)
      _ ≤ (2*(8*(Q.card : ℝ))*(a*H^2))/(H^M/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hBscale
      _ = _ := by ring
  have hwindow (q : ℕ) (hq : q ∈ Q) : L < q ∧ q ≤ U ∧ q.Prime := by
    have hp := mem_filter.mp hq
    exact ⟨(mem_Ioc.mp hp.1).1,(mem_Ioc.mp hp.1).2,hp.2.2⟩
  have h := hfinite Q P L U D B r s A hL hLU hDL hUD hB hwindow
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hr hrB hA hAB
  dsimp only at h
  have herr := habsorb H A (∑ p ∈ P, 1/(p:ℝ)) R Q.card hH hA haH
    (Finset.sum_nonneg fun p _ => by positivity)
    (hsum P fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩) hHcap hR0
    (hR L D hD (hDL.trans hLU) hDreal hlog) hqLower
  exact h.trans (by dsimp [X, R, u] at hmain herr; nlinarith only [hmain,herr])

theorem eventually_window_floors {ξ : ℝ} (hξ : 1 < ξ) :
    ∀ᶠ U : ℕ in atTop, ∀ w : ℝ, (U : ℝ) ≤ w → w ≤ (U : ℝ)+1 →
      let L := ⌊w/ξ⌋₊
      let D := ⌈Real.sqrt (U : ℝ)⌉₊
      2 ≤ L ∧ L ≤ U ∧ D ≤ L ∧ U ≤ D^2 ∧
      (D : ℝ) ≤ Real.sqrt (U : ℝ)+1 ∧
      Real.log (U : ℝ)/2 ≤ Real.log (L : ℝ) ∧
      ((1-1/ξ)/2)*(U : ℝ) ≤ (U : ℝ)-(L : ℝ) := by
  have hξ0 : 0 < ξ := by linarith
  have hδ : 0 < (1-1/ξ)/2 := by
    have h : (1:ℝ)/ξ < 1 := (div_lt_iff₀ hξ0).mpr (by linarith)
    linarith
  have hcast : Tendsto (fun U : ℕ => (U : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually_ge_atTop ((4*ξ)^2),
    hcast.eventually_ge_atTop (1/((1-1/ξ)/2))] with U hU hδU
  intro w hwlow hwup
  dsimp only
  let u : ℝ := U
  let v := Real.sqrt u
  let L := ⌊w/ξ⌋₊
  let D := ⌈v⌉₊
  have hu : 0 ≤ u := Nat.cast_nonneg U
  have hv : 0 ≤ v := Real.sqrt_nonneg u
  have hsq : v^2 = u := Real.sq_sqrt hu
  have hvbig : 4*ξ ≤ v := (Real.le_sqrt (by positivity) hu).mpr hU
  have hvpos : 0 < v := by linarith
  have hLup : (L : ℝ) ≤ w/ξ := Nat.floor_le (by exact div_nonneg (hu.trans hwlow) hξ0.le)
  have hLlo : w/ξ < (L : ℝ)+1 := Nat.lt_floor_add_one _
  have hlarge : 2*v ≤ u/ξ := by
    apply (le_div_iff₀ hξ0).2
    nlinarith only [hsq, mul_le_mul_of_nonneg_right hvbig hv]
  have hlv : v+1 ≤ (L : ℝ) := by linarith [div_le_div_of_nonneg_right hwlow hξ0.le]
  have hwidth : ((1-1/ξ)/2)*u ≤ u-(L : ℝ) := by
    have h1 : (1:ℝ) ≤ ((1-1/ξ)/2)*u := by
      have h := mul_le_mul_of_nonneg_left hδU hδ.le
      rw [mul_one_div_cancel hδ.ne'] at h
      exact h
    have h2 : w/ξ ≤ u/ξ+1 := by
      have hh := div_le_div_of_nonneg_right hwup hξ0.le
      rw [add_div] at hh
      linarith [(div_le_iff₀ hξ0).mpr (show (1:ℝ) ≤ 1*ξ by linarith)]
    linarith only [h1,h2,hLup,show ((1-1/ξ)/2)*u*2=u-u/ξ by ring]
  have hDlo : v ≤ (D : ℝ) := Nat.le_ceil _
  have hDup : (D : ℝ) < v+1 := Nat.ceil_lt_add_one hv
  have hL2 : 2 ≤ L := by exact_mod_cast (show (2:ℝ) ≤ L by linarith)
  have hLU : L ≤ U := by
    have h : (L : ℝ) ≤ (U : ℝ) := by nlinarith only [hwidth, mul_nonneg hδ.le hu]
    exact_mod_cast h
  have hDL : D ≤ L := by exact_mod_cast hDup.le.trans hlv
  have hUD : U ≤ D^2 := by
    have h : u ≤ (D : ℝ)^2 := by rw [← hsq]; gcongr
    change (U : ℝ) ≤ _ at h
    exact_mod_cast h
  refine ⟨hL2,hLU,hDL,hUD,hDup.le,?_,?_⟩
  · have hl := Real.log_le_log hvpos (show v ≤ (L : ℝ) by linarith)
    rw [show Real.log v = Real.log u / 2 by dsimp [v]; rw [Real.log_sqrt hu]] at hl
    exact hl
  · exact hwidth



theorem eventually_modFour_collision_at_scale {ξ M a : ℝ}
    (hξ : 1 < ξ) (hM : 2 < M) (ha : 0 < a) :
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ᶠ U : ℕ in atTop,
      ∀ (P : Finset ℕ) (i : ℕ) (w H A : ℝ) (r s : ℤ),
        (U : ℝ) ≤ w → w ≤ (U : ℝ)+1 →
        H₀ ≤ H → H^2 * Real.log (Real.log (U : ℝ))^2 ≤ 8*Real.log (U : ℝ) →
        (i = 1 ∨ i = 3) → 0 < r.natAbs → (r.natAbs : ℝ) ≤ a*H^2 →
        0 ≤ A → A ≤ a*H^2 →
        let B := ⌊H^M⌋₊
        (∀ p ∈ P, p.Prime ∧ B < p ∧ p ≤ U) →
        let Q := primeClass 4 i ⌊w/ξ⌋₊ U
        (∑ q ∈ Q, collisionError P A ((q : ℤ)*r+s)) ≤
          (32*a+1) * (Q.card : ℝ) * (H^2/H^M) := by
  have hξ0 : 0 < ξ := by linarith
  have hδ : 0 < (1-1/ξ)/2 := div_pos (sub_pos.mpr ((div_lt_iff₀ hξ0).mpr (by linarith))) (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < M-2 by linarith)).eventually_ge_atTop (4*a))
  refine ⟨max 2 T,le_max_left _ _,?_⟩
  filter_upwards [eventually_window_floors hξ,
    eventually_modFour_collision_average (show 0 ≤ M by linarith) ha hδ] with U hwindow havg
  intro P i w H A r s hwlow hwup hH hHu hi hr hrA hA hAa
  specialize hwindow w hwlow hwup
  dsimp only at hwindow ⊢
  intro hP
  obtain ⟨hL,hLU,hDL,hUD,hD,hlog,hwidth⟩ := hwindow
  let B := ⌊H^M⌋₊
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hHpos : 0 < H := by linarith
  have hHpow : 4 ≤ H^M := by
    calc
      _ ≤ H^2 := by nlinarith only [sq_nonneg (H-2), hH2]
      _ = H^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hM.le
  have hBval : H^M/2 ≤ (B : ℝ) := by
    linarith [Nat.lt_floor_add_one (H^M)]
  have hB : 0 < B := by
    have h : (0 : ℝ) < B := by linarith
    exact_mod_cast h
  have hscale : a * H^2 ≤ H^M/4 := by
    have ht := hT H ((le_max_right _ _).trans hH)
    have heq : H ^ M = H ^ (M-2) * H^2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hHpos]
      ring_nf
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg H)]
  have hrB : r.natAbs ≤ B := by
    exact_mod_cast (show (r.natAbs : ℝ) ≤ B by linarith)
  exact havg P _ _ B i H A r s hL hLU hDL hUD hB hD hlog hwidth hi hP hr hrB
    (by linarith) hBval hHu hA hAa (by linarith)

theorem eventually_prime_endpoint_change :
    ∀ᶠ x : ℝ in atTop, ∀ y H : ℝ, x ≤ y → y ≤ x^2 → 1 ≤ H →
      H^2 * Real.log (Real.log x)^2 ≤ Real.log x →
      let U := ⌊y/H⌋₊
      x^(1/2:ℝ) ≤ (U : ℝ) ∧
      H^2 * Real.log (Real.log (U : ℝ))^2 ≤ 8*Real.log (U : ℝ) := by
  have hl := Real.tendsto_log_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  have hlp := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound zero_lt_one
  filter_upwards [eventually_ge_atTop (2 : ℝ), hl.eventually_ge_atTop 2,
    hll.eventually_ge_atTop (max 1 (Real.log 2)), hlp,
    (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).eventually_ge_atTop 2] with
    x hx hl2 hll2 hlx hx4
  intro y H hxy hy hH hcap
  dsimp only
  let U := ⌊y/H⌋₊
  let l := Real.log x
  let b := Real.log l
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hH0 : 0 < H := by linarith
  have hl0 : 0 < l := by dsimp [l]; linarith
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hll2
  have hlpow : l ≤ x^(1/2:ℝ) := by
    change 0 < Real.log x at hl0
    simpa only [l, Real.norm_of_nonneg hl0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hlx
  have hHsq : H^2 ≤ l := by
    calc
      _ = H^2*1 := by ring
      _ ≤ H^2*b^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b-1)]) (sq_nonneg H)
      _ ≤ _ := hcap
  have hHpow : H ≤ x^(1/4:ℝ) := by
    have heq : (x^(1/4:ℝ))^2 = x^(1/2:ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hx0.le]
      norm_num
    apply (sq_le_sq₀ hH0.le (show 0 ≤ x^(1/4:ℝ) by positivity)).mp
    rw [heq]
    exact hHsq.trans hlpow
  have hlow : x^(3/4:ℝ) ≤ y/H := by
    apply (le_div_iff₀ hH0).2
    calc
      _ ≤ x^(3/4:ℝ)*x^(1/4:ℝ) := mul_le_mul_of_nonneg_left hHpow (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ y := hxy
  have hUlow : x^(1/2:ℝ) ≤ (U : ℝ) := by
    have hfloor : y/H < (U : ℝ)+1 := Nat.lt_floor_add_one _
    have heq : x^(3/4:ℝ) = x^(1/2:ℝ)*x^(1/4:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h1 : 1 ≤ x^(1/2:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    rw [heq] at hlow
    have h2 : x^(1/2:ℝ)*2 ≤ y/H :=
      (mul_le_mul_of_nonneg_left hx4 (show 0 ≤ x^(1/2:ℝ) by positivity)).trans hlow
    linarith only [h1, hfloor, h2]
  have hUhigh : (U : ℝ) ≤ x^2 :=
    (Nat.floor_le (div_nonneg hy0 hH0.le)).trans ((div_le_self hy0 hH).trans hy)
  have hu0 : 0 < (U : ℝ) := (Real.rpow_pos_of_pos hx0 _).trans_le hUlow
  have hlogUlow : l/2 ≤ Real.log (U : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hUlow
    rw [Real.log_rpow hx0] at h
    linarith
  have hlogUhigh : Real.log (U : ℝ) ≤ 2*l := by
    have h := Real.log_le_log hu0 hUhigh
    rwa [Real.log_pow] at h
  have hloglogU : 0 ≤ Real.log (Real.log (U : ℝ)) ∧
      Real.log (Real.log (U : ℝ)) ≤ 2*b := by
    have hl1 : 1 ≤ Real.log (U : ℝ) := by linarith
    refine ⟨Real.log_nonneg hl1,?_⟩
    have h := Real.log_le_log (by linarith : 0 < Real.log (U : ℝ)) hlogUhigh
    rw [Real.log_mul (by norm_num) hl0.ne'] at h
    change Real.log (Real.log (U : ℝ)) ≤ Real.log 2 + b at h
    have h2 : Real.log 2 ≤ b := (le_max_right 1 (Real.log 2)).trans hll2
    linarith
  refine ⟨hUlow,?_⟩
  have hsq : Real.log (Real.log (U : ℝ))^2 ≤ 4*b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hloglogU.2)
      (show 0 ≤ 2*b+Real.log (Real.log (U : ℝ)) by linarith [hloglogU.1])]
  calc
    _ ≤ H^2*(4*b^2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg H)
    _ ≤ 4*l := by linarith only [hcap]
    _ ≤ _ := by linarith




theorem eventually_gabdullin_64 {ξ M a : ℝ} (hξ : 1 < ξ) (hM : 2 < M) (ha : 0 < a) :
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (y H A : ℝ) (P : Finset ℕ) (i : ℕ) (r s : ℤ),
        x ≤ y → y ≤ x^2 → H₀ ≤ H → H^2 * Real.log (Real.log x)^2 ≤ Real.log x →
        (i = 1 ∨ i = 3) → 0 < r.natAbs → (r.natAbs : ℝ) ≤ a*H^2 →
        0 ≤ A → A ≤ a*H^2 →
        (∀ p ∈ P, p.Prime ∧ ⌊H^M⌋₊ < p ∧ p ≤ ⌊y/H⌋₊) →
        let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
        (∑ q ∈ Q, collisionError P A ((q : ℤ)*r+s)) ≤
          (32*a+1)*(Q.card : ℝ)*(H^2/H^M) := by
  obtain ⟨H₀,hH₀,hwindow⟩ := eventually_modFour_collision_at_scale hξ hM ha
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.mp hwindow
  refine ⟨H₀,hH₀,?_⟩
  filter_upwards [eventually_prime_endpoint_change, eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop (U₀ : ℝ)] with
    x hx hxtwo hbound
  intro y H A P i r s hxy hy hH hcap hi hr hrA hA hAa hP
  let U := ⌊y/H⌋₊
  obtain ⟨hUlow,hUcap⟩ := hx y H hxy hy (by linarith) hcap
  have hU : U₀ ≤ U := by exact_mod_cast hbound.trans hUlow
  have hfloor : (U : ℝ) ≤ y/H := Nat.floor_le (by apply div_nonneg <;> linarith)
  have hfloor' : y/H ≤ (U : ℝ)+1 := (Nat.lt_floor_add_one _).le
  exact hU₀ U hU P i (y/H) H A r s hfloor hfloor' hH hUcap hi hr hrA hA hAa hP

end Goldbach.IsolatedLoggap
