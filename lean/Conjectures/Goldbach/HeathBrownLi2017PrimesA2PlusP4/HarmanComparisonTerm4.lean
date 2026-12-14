import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTerm4A
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityT3Step1

/-!
# Harman Comparison Term 4: Full Semiprime Range Assembly

Combines Part 4A (`p * q <= floor(X^(1/2 - δ))`, proved in `HarmanComparisonTerm4A`) with
Part 4B (`p * q > floor(X^(1/2 - δ))` for `0 < δ <= 1 / 10000`):
- In Part 4B, `q < p < z₂` and `z_strip < p * q` force `p >= p_lo := floor(X^(24994/100000))`
  and `q >= z_s := floor(X^(24/100))`.
- Since `(q, m) ↦ q * m` injects `{(q, m) : Prime q, z_s <= q, m in roughSet ((X/p)/q) q}` into
  `siftSet (X / p) z_s` (recovering `q` uniquely as the smallest prime factor of `q * m`),
  `two_stage_rosser_shifted_bounds` + `rosser_err_between_bounds` + `sieveProd_ratio_bounds` +
  `sum_rho_div_p_asymptotic` + `sum_shiftedTypeIErr_le_typeI` bound `T4B(f_B)` by
  `(20 / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X`.
- Since `T4B(f_A) >= 0` and `|T4A(f_A) - T4A(f_B)| <= (1 / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X`,
  we obtain `-(21 / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X <= T4(f_A) - T4(f_B)`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

section Term4BUpperBound

/-- Elementary exponential upper bound `Real.exp u <= 1001 / 1000` for `u <= 1 / 1001`. -/
lemma exp_le_1001_div_1000 {u : ℝ} (hu : u ≤ (1 : ℝ) / 1001) :
    Real.exp u ≤ (1001 : ℝ) / 1000 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have h := Real.add_one_le_exp (-u)
    linarith only [h]
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u
        ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      _ = Real.exp (-u + u) := (Real.exp_add (-u) u).symm
      _ = 1 := by simp
  have h3 : ((1000 : ℝ) / 1001) * Real.exp u ≤ (1 - u) * Real.exp u :=
    mul_le_mul_of_nonneg_right (by linarith only [hu]) (Real.exp_pos u).le
  have hexp_pos := (Real.exp_pos u).le
  linarith only [h2, h3, hexp_pos]

/-- Positive product `(oddPrimesList y₀).prod >= 1` for any `y₀ : ℕ`. -/
lemma oddPrimesList_prod_pos (y₀ : ℕ) : 1 ≤ (oddPrimesList y₀).prod := by
  have hpos : 0 < (oddPrimesList y₀).prod :=
    List.prod_pos (fun p hp => (oddPrimesList_props hp).1.pos)
  omega

/-- Injectivity and `siftSet` embedding for `(q, m) ↦ q * m` when `q >= z_s >= 2` is prime and
    `m in roughSet (Y / q) q`: for any `g : ℕ → ℝ` with `0 <= g n`, summing `g (q * m)` over
    primes `q in Q` (with `z_s <= q`) and `m in roughSet (Y / q) q` is at most
    `sum_{n in siftSet Y z_s} g n`. -/
lemma sum_prime_roughSet_le_siftSet {Y z_s : ℕ} {Q : Finset ℕ} {g : ℕ → ℝ}
    (hz_s : 2 ≤ z_s) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ z_s ≤ q) (hgnn : ∀ n, 0 ≤ g n) :
    (∑ q ∈ Q, ∑ m ∈ roughSet (Y / q) q, g (q * m)) ≤
    ∑ n ∈ siftSet Y z_s, g n := by
  set S_qm := Q.biUnion (fun q => (roughSet (Y / q) q).image (fun m => (q, m)))
  have hdisj : Set.PairwiseDisjoint (Q : Set ℕ)
      (fun q => (roughSet (Y / q) q).image (fun m => (q, m))) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hsum_eq :
      (∑ q ∈ Q, ∑ m ∈ roughSet (Y / q) q, g (q * m)) =
      ∑ qm ∈ S_qm, g (qm.1 * qm.2) := by
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  rw [hsum_eq]
  have hS_prop : ∀ qm ∈ S_qm,
      Nat.Prime qm.1 ∧ z_s ≤ qm.1 ∧ qm.2 ∈ roughSet (Y / qm.1) qm.1 := by
    intro qm hqm
    rcases Finset.mem_biUnion.mp hqm with ⟨q, hqQ, himg⟩
    rcases Finset.mem_image.mp himg with ⟨m, hmR, rfl⟩
    exact ⟨(hQ q hqQ).1, (hQ q hqQ).2, hmR⟩
  have hinj : Set.InjOn (fun qm : ℕ × ℕ => qm.1 * qm.2) (S_qm : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    rcases hS_prop x hx with ⟨hpx, _, hmx⟩
    rcases hS_prop y hy with ⟨hpy, _, hmy⟩
    have hqx_eq_qy : x.1 = y.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : x.1 ∣ y.1 * y.2 := ⟨x.2, hxy.symm⟩
        rcases hpx.dvd_mul.mp hdvd with h1 | h2
        · rcases hpy.eq_one_or_self_of_dvd x.1 h1 with h1' | h1'
          · exact hpx.ne_one h1'
          · omega
        · exact (mem_roughSet_iff.mp hmy).2 x.1 hpx hlt h2
      · have hdvd : y.1 ∣ x.1 * x.2 := ⟨y.2, hxy⟩
        rcases hpy.dvd_mul.mp hdvd with h1 | h2
        · rcases hpx.eq_one_or_self_of_dvd y.1 h1 with h1' | h1'
          · exact hpy.ne_one h1'
          · omega
        · exact (mem_roughSet_iff.mp hmx).2 y.1 hpy hgt h2
    have hmx_eq : x.2 = y.2 := by
      dsimp only at hxy
      have hmul : y.1 * x.2 = y.1 * y.2 := by rw [hqx_eq_qy] at hxy; exact hxy
      exact Nat.eq_of_mul_eq_mul_left hpy.pos hmul
    exact Prod.ext hqx_eq_qy hmx_eq
  have himg_sub : S_qm.image (fun qm => qm.1 * qm.2) ⊆ siftSet Y z_s := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨qm, hqm, rfl⟩
    rcases hS_prop qm hqm with ⟨hpq, hqz, hmR⟩
    rcases mem_roughSet_iff.mp hmR with ⟨hmIcc, hno⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hm_div⟩
    have hn_ge2 : 2 ≤ qm.1 * qm.2 := by nlinarith
    have hn_le_Y : qm.1 * qm.2 ≤ Y := by
      rw [mul_comm]; exact Nat.mul_le_of_le_div qm.1 qm.2 Y hm_div
    simp only [siftSet, Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨hn_ge2, hn_le_Y⟩, fun r hrp hrz hdvd => ?_⟩
    rcases hrp.dvd_mul.mp hdvd with hrq | hrm
    · rcases hpq.eq_one_or_self_of_dvd r hrq with hr1 | hreq
      · exact hrp.ne_one hr1
      · omega
    · exact hno r hrp (lt_of_lt_of_le hrz hqz) hrm
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => hgnn _)

/-- Reduction of Part 4B for `f` (`∀ n, 0 <= f n`) to `sum_{p in [p_lo, z₂ - 1]} sum_{m in siftSet (X/p) z_s} f (p * m)`
    whenever `p_lo * p_lo <= z_strip` and `z₂ * z_s <= z_strip`. -/
lemma term4B_le_sum_siftSet {X z₁ z₂ z_strip p_lo z_s : ℕ} {f : ℕ → ℝ}
    (hz_s : 2 ≤ z_s) (hp_sq : p_lo * p_lo ≤ z_strip) (hz₂_zs : z₂ * z_s ≤ z_strip)
    (hf_nn : ∀ n, 0 ≤ f n) :
    (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
      ∑ q ∈ ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
          (fun q => z_strip < p * q),
        ∑ m ∈ roughSet ((X / p) / q) q, f (p * (q * m))) ≤
    ∑ p ∈ (Finset.Icc p_lo (z₂ - 1)).filter Nat.Prime,
      ∑ m ∈ siftSet (X / p) z_s, f (p * m) := by
  set Q_of : ℕ → Finset ℕ := fun p =>
    ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
      (fun q => z_strip < p * q)
  have hempty_below : ∀ p < p_lo, Q_of p = ∅ := by
    intro p hplt
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hgt⟩
    have hq_hi : q ≤ p - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqI).1).2
    have hmul : p * q ≤ p_lo * p_lo := Nat.mul_le_mul hplt.le (by omega)
    omega
  have hrestrict_p :
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ q ∈ Q_of p, ∑ m ∈ roughSet ((X / p) / q) q, f (p * (q * m))) ≤
      ∑ p ∈ (Finset.Icc p_lo (z₂ - 1)).filter Nat.Prime,
        ∑ q ∈ Q_of p, ∑ m ∈ roughSet ((X / p) / q) q, f (p * (q * m)) := by
    set P₁ := (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime
    set P₂ := (Finset.Icc p_lo (z₂ - 1)).filter Nat.Prime
    have heq_inter :
        (∑ p ∈ P₁, ∑ q ∈ Q_of p, ∑ m ∈ roughSet ((X / p) / q) q, f (p * (q * m))) =
        ∑ p ∈ P₁ ∩ P₂, ∑ q ∈ Q_of p, ∑ m ∈ roughSet ((X / p) / q) q, f (p * (q * m)) := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp1 hp_not
      have hplt : p < p_lo := by
        by_contra hge
        rcases Finset.mem_filter.mp hp1 with ⟨hI, hpp⟩
        exact hp_not (Finset.mem_inter.mpr
          ⟨hp1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩, hpp⟩⟩)
      rw [hempty_below p hplt, Finset.sum_empty]
    rw [heq_inter]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf_nn _)))
  refine le_trans hrestrict_p (Finset.sum_le_sum (fun p hp => ?_))
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨_, hp_hi⟩
  have hp_pos : 1 ≤ p := (Finset.mem_filter.mp hp).2.pos
  have hp_lt_z₂ : p < z₂ := by omega
  have hQ_prop : ∀ q ∈ Q_of p, Nat.Prime q ∧ z_s ≤ q := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hgt⟩
    have hqp := (Finset.mem_filter.mp hqI).2
    have hzs_lt_q : z_s < q := by
      by_contra hle
      have hmul : p * q ≤ z₂ * z_s := Nat.mul_le_mul hp_lt_z₂.le (by omega)
      omega
    exact ⟨hqp, hzs_lt_q.le⟩
  exact sum_prime_roughSet_le_siftSet (Y := X / p) (g := fun n => f (p * n))
    hz_s hQ_prop (fun n => hf_nn (p * n))

/-- Key Rosser-Mertens cancellation per prime `p`: when `3 <= y₀ <= z_s <= Nat.sqrt X + 1`,
    `5 <= z_s <= D'`, and `D' <= z_s ^ 3`, the product
    `sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s)` is at most
    `(21 / 5) * exp(C_r * z_s^(-7/32)) * (log(Nat.sqrt X + 1) / log D') * sieveProd (Nat.sqrt X + 1)`. -/
lemma rosser_mertens_factor_le {X y₀ z_s D' : ℕ} {C_r : ℝ}
    (hy₀3 : 3 ≤ y₀) (hz_s5 : 5 ≤ z_s) (hy₀_zs : y₀ ≤ z_s)
    (_hzs_sqrt : z_s ≤ Nat.sqrt X + 1) (hzs_D' : z_s ≤ D')
    (hD'_cub : (D' : ℝ) ≤ (z_s : ℝ) ^ 3)
    (hrosser : rosserErrPlus D' (oddPrimesListBetween y₀ z_s) ≤
      U_plus (Real.log (D' : ℝ) / Real.log (z_s : ℝ)) * sieveProdBetween y₀ z_s)
    (hratio : sieveProd z_s / sieveProd (Nat.sqrt X + 1) ≤
      Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) *
        (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (z_s : ℝ))) :
    sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s) ≤
    ((21 : ℝ) / 5) * Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) *
      (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) *
      sieveProd (Nat.sqrt X + 1) := by
  have hzs_pos : (0 : ℝ) < (z_s : ℝ) := by exact_mod_cast (by omega : 0 < z_s)
  have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
  have hlog_zs_pos : 0 < Real.log (z_s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z_s))
  have hlog_D'_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
  set s := Real.log (D' : ℝ) / Real.log (z_s : ℝ)
  have hs_pos : 0 < s := div_pos hlog_D'_pos hlog_zs_pos
  have hs_le3 : s ≤ 3 := by
    dsimp only [s]
    rw [div_le_iff₀ hlog_zs_pos]
    have h1 := Real.log_le_log hD'_pos hD'_cub
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h1_plus_U : 1 + U_plus s = ((21 : ℝ) / 5) * (Real.log (z_s : ℝ) / Real.log (D' : ℝ)) := by
    unfold U_plus
    simp only [hs_le3, ↓reduceIte]
    dsimp only [s]
    field_simp [hlog_zs_pos.ne', hlog_D'_pos.ne']
    ring
  have hrosser_sum :
      rosserSum true D' (oddPrimesListBetween y₀ z_s) ≤
      (1 + U_plus s) * sieveProdBetween y₀ z_s := by
    have hdef : rosserSum true D' (oddPrimesListBetween y₀ z_s) =
        sieveProdBetween y₀ z_s + rosserErrPlus D' (oddPrimesListBetween y₀ z_s) := by
      unfold rosserErrPlus sieveProdBetween; ring
    rw [hdef]
    have h1 : sieveProdBetween y₀ z_s + U_plus s * sieveProdBetween y₀ z_s =
        (1 + U_plus s) * sieveProdBetween y₀ z_s := by ring
    linarith only [hrosser, h1]
  have hsp_mul :
      sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s) ≤
      (1 + U_plus s) * sieveProd z_s := by
    have hm := mul_le_mul_of_nonneg_left hrosser_sum (sieveProd_pos y₀).le
    have hsplit := sieveProd_eq_mul_sieveProdBetween hy₀3 hy₀_zs
    have heq : sieveProd y₀ * ((1 + U_plus s) * sieveProdBetween y₀ z_s) =
        (1 + U_plus s) * (sieveProd y₀ * sieveProdBetween y₀ z_s) := by ring
    rw [heq, ← hsplit] at hm
    exact hm
  have hsp_zs_le :
      sieveProd z_s ≤
      Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) *
        (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (z_s : ℝ)) *
        sieveProd (Nat.sqrt X + 1) := by
    have hpos_sq := sieveProd_pos (Nat.sqrt X + 1)
    rwa [div_le_iff₀ hpos_sq] at hratio
  have h1U_nn : 0 ≤ 1 + U_plus s := by
    have := U_plus_pos hs_pos
    linarith only [this]
  calc sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s)
      ≤ (1 + U_plus s) * sieveProd z_s := hsp_mul
    _ ≤ (1 + U_plus s) *
          (Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) *
            (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (z_s : ℝ)) *
            sieveProd (Nat.sqrt X + 1)) :=
        mul_le_mul_of_nonneg_left hsp_zs_le h1U_nn
    _ = ((21 : ℝ) / 5) * Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) *
          (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) *
          sieveProd (Nat.sqrt X + 1) := by
        rw [h1_plus_U]
        field_simp [hlog_zs_pos.ne', hlog_D'_pos.ne']

/-- Atomic parameter & scale verification for Part 4B when `K_const <= X^(1/100000)` and `0 < δ <= 1/10000`. -/
lemma term4B_scale_bounds {X y₀ : ℕ} {δ C_r C_m : ℝ}
    (hX100 : 100000 ≤ X) (hy₀_big : 1000000 ≤ y₀)
    (_hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 10000)
    (_hCr_pos : 0 < C_r) (_hCm_pos : 0 < C_m)
    (hK : max 16 (max (4 * ((oddPrimesList y₀).prod : ℝ))
      (max ((y₀ : ℝ) + 16) (max (1001 * C_r + 1) (100000 * C_m + 1)))) ≤
      (X : ℝ) ^ ((1 : ℝ) / 100000)) :
    let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
    let z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
    let p_lo := Nat.floor ((X : ℝ) ^ ((24994 : ℝ) / 100000))
    let z_s := Nat.floor ((X : ℝ) ^ ((24 : ℝ) / 100))
    let D_B := Nat.floor ((X : ℝ) ^ ((4996 : ℝ) / 10000))
    let P₀ := (oddPrimesList y₀).prod
    y₀ ≤ z_s ∧ z_s ≤ p_lo ∧ z_s ≤ Nat.sqrt X + 1 ∧
    p_lo * p_lo ≤ z_strip ∧ z₂ * z_s ≤ z_strip ∧
    Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) ≤ (1001 : ℝ) / 1000 ∧
    C_m * (p_lo : ℝ) ^ (-(7 : ℝ) / 32) ≤ (1 : ℝ) / 100000 ∧
    (X : ℝ) ^ ((24993 : ℝ) / 100000) ≤ (p_lo : ℝ) ∧
    ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((5005 : ℝ) / 10000) ∧
    (∀ p : ℕ, p_lo ≤ p → p ≤ z₂ - 1 →
      P₀ ≤ D_B / p ∧ z_s ≤ (D_B / p) / P₀ ∧
      ((D_B / p) / P₀ : ℕ) ≤ (z_s : ℝ) ^ 3 ∧
      (X : ℝ) ^ ((2490 : ℝ) / 10000) ≤ (((D_B / p) / P₀ : ℕ) : ℝ)) := by
  dsimp only
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  set z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set p_lo := Nat.floor ((X : ℝ) ^ ((24994 : ℝ) / 100000))
  set z_s := Nat.floor ((X : ℝ) ^ ((24 : ℝ) / 100))
  set D_B := Nat.floor ((X : ℝ) ^ ((4996 : ℝ) / 10000))
  set P₀ := (oddPrimesList y₀).prod
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := le_trans (le_max_left _ _) hK
  have h4P₀ : 4 * (P₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hy₀16 : (y₀ : ℝ) + 16 ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  have hCr_K : 1001 * C_r + 1 ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hK
  have hCm_K : 100000 * C_m + 1 ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hK
  -- 1. y₀ <= z_s, z_s <= p_lo, z_s <= Nat.sqrt X + 1
  have hy₀_le_zs : y₀ ≤ z_s := by
    apply Nat.le_floor
    calc (y₀ : ℝ) ≤ (y₀ : ℝ) + 16 := by linarith
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := hy₀16
      _ ≤ (X : ℝ) ^ ((24 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hzs_le_plo : z_s ≤ p_lo :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have hzs_le_sqrt : z_s ≤ Nat.sqrt X + 1 := by
    have h1 : z_s ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2)) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
    have h2 : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2)) ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      set m := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2))
      have hm : (m : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
      have hsq : (m : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
      have hr : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      rw [hr] at hsq
      have hmul_r : ((m * m : ℕ) : ℝ) ≤ (X : ℝ) := by
        have : ((m * m : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
        linarith only [hsq, this]
      exact_mod_cast hmul_r
    omega
  -- 2. z_strip >= (1/2) * X^(49990 / 100000), giving p_lo^2 <= z_strip and z₂ * z_s <= z_strip
  have hz_strip_gt : (X : ℝ) ^ ((49989 : ℝ) / 100000) < (z_strip : ℝ) := by
    have hfl : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 < (z_strip : ℝ) := Nat.sub_one_lt_floor _
    have hexp : (49990 : ℝ) / 100000 ≤ (1 : ℝ) / 2 - δ := by linarith only [hδ_le]
    have hr1 : (X : ℝ) ^ ((49990 : ℝ) / 100000) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp
    have hmul : 2 * (X : ℝ) ^ ((49989 : ℝ) / 100000) ≤ (X : ℝ) ^ ((49990 : ℝ) / 100000) := by
      calc 2 * (X : ℝ) ^ ((49989 : ℝ) / 100000)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) * (X : ℝ) ^ ((49989 : ℝ) / 100000) :=
            mul_le_mul_of_nonneg_right (by linarith only [h16]) (by positivity)
        _ = (X : ℝ) ^ ((49990 : ℝ) / 100000) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((49989 : ℝ) / 100000) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith only [hfl, hr1, hmul, hge1]
  have hp_sq_le : p_lo * p_lo ≤ z_strip := by
    have hp_fl : (p_lo : ℝ) ≤ (X : ℝ) ^ ((24994 : ℝ) / 100000) := Nat.floor_le (by positivity)
    have hm := mul_le_mul hp_fl hp_fl (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add hX_pos] at hm
    have hr : (X : ℝ) ^ (((24994 : ℝ) / 100000) + ((24994 : ℝ) / 100000)) ≤
        (X : ℝ) ^ ((49989 : ℝ) / 100000) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hlt_r : ((p_lo * p_lo : ℕ) : ℝ) < (z_strip : ℝ) := by
      push_cast; linarith only [hm, hr, hz_strip_gt]
    exact (Nat.cast_lt.mp hlt_r).le
  have hz₂_zs_le : z₂ * z_s ≤ z_strip := by
    have hz₂_fl : (z₂ : ℝ) ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) := Nat.floor_le (by positivity)
    have hzs_fl : (z_s : ℝ) ≤ (X : ℝ) ^ ((24 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hm := mul_le_mul hz₂_fl hzs_fl (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add hX_pos] at hm
    have hr : (X : ℝ) ^ (((2505 : ℝ) / 10000) + ((24 : ℝ) / 100)) ≤
        (X : ℝ) ^ ((49989 : ℝ) / 100000) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hlt_r : ((z₂ * z_s : ℕ) : ℝ) < (z_strip : ℝ) := by
      push_cast; linarith only [hm, hr, hz_strip_gt]
    exact (Nat.cast_lt.mp hlt_r).le
  -- 3. Lower bounds on z_s and p_lo
  have hzs_rpow_lo : (X : ℝ) ^ ((239 : ℝ) / 1000) ≤ (z_s : ℝ) := by
    have hfl : (X : ℝ) ^ ((24 : ℝ) / 100) - 1 < (z_s : ℝ) := Nat.sub_one_lt_floor _
    have hmul : 2 * (X : ℝ) ^ ((239 : ℝ) / 1000) ≤ (X : ℝ) ^ ((24 : ℝ) / 100) := by
      calc 2 * (X : ℝ) ^ ((239 : ℝ) / 1000)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((239 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right
              (le_trans (by linarith only [h16])
                (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 : ℝ) / 100000 ≤ 1 / 1000)))
              (by positivity)
        _ = (X : ℝ) ^ ((24 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((239 : ℝ) / 1000) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith only [hfl, hmul, hge1]
  have hplo_rpow_lo : (X : ℝ) ^ ((24993 : ℝ) / 100000) ≤ (p_lo : ℝ) := by
    have hfl : (X : ℝ) ^ ((24994 : ℝ) / 100000) - 1 < (p_lo : ℝ) := Nat.sub_one_lt_floor _
    have hmul : 2 * (X : ℝ) ^ ((24993 : ℝ) / 100000) ≤ (X : ℝ) ^ ((24994 : ℝ) / 100000) := by
      calc 2 * (X : ℝ) ^ ((24993 : ℝ) / 100000)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) * (X : ℝ) ^ ((24993 : ℝ) / 100000) :=
            mul_le_mul_of_nonneg_right (by linarith only [h16]) (by positivity)
        _ = (X : ℝ) ^ ((24994 : ℝ) / 100000) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((24993 : ℝ) / 100000) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith only [hfl, hmul, hge1]
  -- 4. Exponential and Mertens tail bounds
  have hzs_7_32 : (X : ℝ) ^ ((1 : ℝ) / 100000) ≤ (z_s : ℝ) ^ ((7 : ℝ) / 32) := by
    have h1 := Real.rpow_le_rpow (by positivity) hzs_rpow_lo (by norm_num : (0 : ℝ) ≤ (7 : ℝ) / 32)
    rw [← Real.rpow_mul hX_pos.le] at h1
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) h1
  have hexp_Cr : Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) ≤ (1001 : ℝ) / 1000 := by
    apply exp_le_1001_div_1000
    have hzs_pos : (0 : ℝ) < (z_s : ℝ) := by exact_mod_cast (by omega : 0 < z_s)
    rw [show (-(7 : ℝ) / 32) = -((7 : ℝ) / 32) by ring,
        Real.rpow_neg hzs_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hge : 1001 * C_r + 1 ≤ (z_s : ℝ) ^ ((7 : ℝ) / 32) := le_trans hCr_K hzs_7_32
    linarith only [hge]
  have htail_Cm : C_m * (p_lo : ℝ) ^ (-(7 : ℝ) / 32) ≤ (1 : ℝ) / 100000 := by
    have hplo_ge_zs : (z_s : ℝ) ≤ (p_lo : ℝ) := by exact_mod_cast hzs_le_plo
    have hplo_pos : (0 : ℝ) < (p_lo : ℝ) := by exact_mod_cast (by omega : 0 < p_lo)
    have hzs_pos : (0 : ℝ) < (z_s : ℝ) := by exact_mod_cast (by omega : 0 < z_s)
    have hpow_ge : (z_s : ℝ) ^ ((7 : ℝ) / 32) ≤ (p_lo : ℝ) ^ ((7 : ℝ) / 32) :=
      Real.rpow_le_rpow hzs_pos.le hplo_ge_zs (by norm_num)
    rw [show (-(7 : ℝ) / 32) = -((7 : ℝ) / 32) by ring,
        Real.rpow_neg hplo_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hge : 100000 * C_m + 1 ≤ (p_lo : ℝ) ^ ((7 : ℝ) / 32) :=
      le_trans hCm_K (le_trans hzs_7_32 hpow_ge)
    linarith only [hge]
  -- 5. Nat.sqrt X + 1 <= X^(5005 / 10000)
  have hsqrt_rpow : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((5005 : ℝ) / 10000) := by
    have hsq_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : ((Nat.sqrt X : ℝ)) ^ 2 ≤ (X : ℝ) := by
        have : ((Nat.sqrt X * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le X
        have hcast : ((Nat.sqrt X * Nat.sqrt X : ℕ) : ℝ) = (Nat.sqrt X : ℝ) ^ 2 := by push_cast; ring
        linarith only [this, hcast]
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt X))]
      exact Real.sqrt_le_sqrt hsq
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX_ge1 (by norm_num)
    have h2 : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have hcast : ((Nat.sqrt X + 1 : ℕ) : ℝ) = (Nat.sqrt X : ℝ) + 1 := by push_cast; ring
      linarith only [hcast, hsq_le, hge1]
    calc ((Nat.sqrt X + 1 : ℕ) : ℝ)
        ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := h2
      _ ≤ (X : ℝ) ^ ((5 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (le_trans (by linarith only [h16])
              (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 : ℝ) / 100000 ≤ 5 / 10000)))
            (by positivity)
      _ = (X : ℝ) ^ ((5005 : ℝ) / 10000) := by rw [← Real.rpow_add hX_pos]; norm_num
  -- 6. Per-prime D' := (D_B / p) / P₀ bounds
  refine ⟨hy₀_le_zs, hzs_le_plo, hzs_le_sqrt, hp_sq_le, hz₂_zs_le, hexp_Cr, htail_Cm,
    hplo_rpow_lo, hsqrt_rpow, fun p hp_lo_le hp_hi => ?_⟩
  have hP₀_pos : 1 ≤ P₀ := oddPrimesList_prod_pos y₀
  have hp_pos : 1 ≤ p := le_trans (by omega : 1 ≤ z_s) (le_trans hzs_le_plo hp_lo_le)
  have hpP₀_pos : 0 < p * P₀ := Nat.mul_pos hp_pos hP₀_pos
  set D' := (D_B / p) / P₀
  have hD'_eq : D' = D_B / (p * P₀) := Nat.div_div_eq_div_mul D_B p P₀
  have hD'_rpow_lo : (X : ℝ) ^ ((2490 : ℝ) / 10000) ≤ (D' : ℝ) := by
    have hdiv_lt : D_B < (D' + 1) * (p * P₀) := by
      rw [hD'_eq]
      have h := Nat.lt_div_mul_add hpP₀_pos (a := D_B)
      linarith
    have hDB_lo : ((1 : ℝ) / 2) * (X : ℝ) ^ ((4996 : ℝ) / 10000) ≤ (D_B : ℝ) := by
      have hfl : (X : ℝ) ^ ((4996 : ℝ) / 10000) - 1 < (D_B : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((4996 : ℝ) / 10000) :=
        le_trans (by linarith only [h16])
          (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      linarith only [hfl, h2]
    have hp_le_z₂ : p ≤ z₂ := by omega
    have hp_rpow : (p : ℝ) ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) :=
      le_trans (by exact_mod_cast hp_le_z₂) (Nat.floor_le (by positivity))
    have hpP₀_hi : ((p * P₀ : ℕ) : ℝ) ≤ ((1 : ℝ) / 4) * (X : ℝ) ^ ((2506 : ℝ) / 10000) := by
      have hP₀_rpow : (P₀ : ℝ) ≤ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 10000) := by
        have hr : (X : ℝ) ^ ((1 : ℝ) / 100000) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        linarith only [h4P₀, hr]
      have hm := mul_le_mul hp_rpow hP₀_rpow (Nat.cast_nonneg _) (by positivity)
      have hcast : ((p * P₀ : ℕ) : ℝ) = (p : ℝ) * (P₀ : ℝ) := by push_cast; ring
      have hr : (X : ℝ) ^ ((2505 : ℝ) / 10000) * (((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 10000)) =
          ((1 : ℝ) / 4) * ((X : ℝ) ^ ((2505 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 10000)) := by ring
      have hr2 : (X : ℝ) ^ ((2505 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 10000) =
          (X : ℝ) ^ ((2506 : ℝ) / 10000) := by rw [← Real.rpow_add hX_pos]; norm_num
      rw [hr, hr2] at hm
      linarith only [hcast, hm]
    have hDB_lt_r : (D_B : ℝ) < ((D' : ℝ) + 1) * (((1 : ℝ) / 4) * (X : ℝ) ^ ((2506 : ℝ) / 10000)) := by
      have h1 : (D_B : ℝ) < (((D' + 1) * (p * P₀) : ℕ) : ℝ) := by exact_mod_cast hdiv_lt
      have hcast : (((D' + 1) * (p * P₀) : ℕ) : ℝ) = ((D' : ℝ) + 1) * ((p * P₀ : ℕ) : ℝ) := by
        push_cast; ring
      have hm := mul_le_mul_of_nonneg_left hpP₀_hi (by positivity : (0 : ℝ) ≤ (D' : ℝ) + 1)
      linarith only [h1, hcast, hm]
    have hsplit : (X : ℝ) ^ ((4996 : ℝ) / 10000) =
        (X : ℝ) ^ ((2490 : ℝ) / 10000) * (X : ℝ) ^ ((2506 : ℝ) / 10000) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    rw [hsplit] at hDB_lo
    have hpos_factor : 0 < ((1 : ℝ) / 4) * (X : ℝ) ^ ((2506 : ℝ) / 10000) := by positivity
    have hineq : 2 * (X : ℝ) ^ ((2490 : ℝ) / 10000) * (((1 : ℝ) / 4) * (X : ℝ) ^ ((2506 : ℝ) / 10000)) <
        ((D' : ℝ) + 1) * (((1 : ℝ) / 4) * (X : ℝ) ^ ((2506 : ℝ) / 10000)) := by
      have heq : ((1 : ℝ) / 2) * ((X : ℝ) ^ ((2490 : ℝ) / 10000) * (X : ℝ) ^ ((2506 : ℝ) / 10000)) =
          2 * (X : ℝ) ^ ((2490 : ℝ) / 10000) * (((1 : ℝ) / 4) * (X : ℝ) ^ ((2506 : ℝ) / 10000)) := by ring
      linarith only [hDB_lo, hDB_lt_r, heq]
    have hlt2 := lt_of_mul_lt_mul_right hineq hpos_factor.le
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2490 : ℝ) / 10000) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith only [hlt2, hge1]
  have hzs_le_D' : z_s ≤ D' := by
    have hzs_r : (z_s : ℝ) ≤ (D' : ℝ) :=
      le_trans (Nat.floor_le (by positivity))
        (le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (24 : ℝ) / 100 ≤ 2490 / 10000))
          hD'_rpow_lo)
    exact_mod_cast hzs_r
  have hP₀_le_Dp : P₀ ≤ D_B / p := by
    have hD'1 : 1 ≤ D' := le_trans (by omega : 1 ≤ z_s) hzs_le_D'
    calc P₀ = 1 * P₀ := (one_mul P₀).symm
      _ ≤ D' * P₀ := Nat.mul_le_mul_right P₀ hD'1
      _ ≤ D_B / p := Nat.div_mul_le_self (D_B / p) P₀
  have hD'_le_cub : (D' : ℝ) ≤ (z_s : ℝ) ^ 3 := by
    have hD'_le_DB : D' ≤ D_B := by rw [hD'_eq]; exact Nat.div_le_self D_B (p * P₀)
    have hDB_r : (D' : ℝ) ≤ (X : ℝ) ^ ((4996 : ℝ) / 10000) :=
      le_trans (by exact_mod_cast hD'_le_DB) (Nat.floor_le (by positivity))
    have hcub : (X : ℝ) ^ ((717 : ℝ) / 1000) ≤ (z_s : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hzs_rpow_lo 3
      have hr : ((X : ℝ) ^ ((239 : ℝ) / 1000)) ^ 3 = (X : ℝ) ^ ((717 : ℝ) / 1000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      rwa [hr] at h1
    exact le_trans hDB_r (le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) hcub)
  exact ⟨hP₀_le_Dp, hzs_le_D', hD'_le_cub, hD'_rpow_lo⟩

/-- Part 4B upper bound on `f_B = boxRoughSeqPiecewise X z₀ H` for `0 < δ <= 1 / 10000`:
    `T4B(f_B) <= (20 / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X`. -/
theorem harman_term4B_rough_upper (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 10000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      let z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ q ∈ ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
            (fun q => z_strip < p * q),
          ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) ≤
      ((20 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
  rcases rosser_err_between_bounds with ⟨y₀, hy₀_big, hrosser_all⟩
  rcases sieveProd_ratio_bounds with ⟨C_r, hCr_pos, hratio_all⟩
  rcases sum_rho_div_p_asymptotic with ⟨C_m, hCm_pos, hmert⟩
  rcases eventually_rpow_three_quarters_lt_boxP1_pow4 with ⟨X₁, hX₁, hpow4_gt⟩
  rcases boxMainTerm_lower with ⟨X₂, hX₂, hbox_lo⟩
  rcases boxRoughSeqPiecewise_typeI_subhalf_bound ((4 : ℝ) / 10000) δ ((5 : ℝ) / 10000)
      (by norm_num) (by norm_num) hδ (by norm_num) with ⟨X₃, hX₃, htypeI_B⟩
  set K_const : ℝ := max 16 (max (4 * ((oddPrimesList y₀).prod : ℝ))
    (max ((y₀ : ℝ) + 16) (max (1001 * C_r + 1) (100000 * C_m + 1))))
  rcases eventually_mul_log_add_one_pow_le_rpow K_const 0
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 100000) with ⟨X₄, hX₄, hK_ev⟩
  refine ⟨max X₁ (max X₂ (max X₃ X₄)), le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge3 : X₃ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_ge4 : X₄ ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog_ge10]
  have hK : K_const ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := by simpa using hK_ev X hX_ge4
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  set z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set p_lo := Nat.floor ((X : ℝ) ^ ((24994 : ℝ) / 100000))
  set z_s := Nat.floor ((X : ℝ) ^ ((24 : ℝ) / 100))
  set D_B := Nat.floor ((X : ℝ) ^ ((4996 : ℝ) / 10000))
  set P₀ := (oddPrimesList y₀).prod
  set f_B := boxRoughSeqPiecewise X z₀ H
  rcases term4B_scale_bounds hX100 hy₀_big hδ hδ_le hCr_pos hCm_pos hK with
    ⟨hy₀_zs, hzs_plo, hzs_sqrt, hp_sq, hz₂_zs, hexp_Cr, htail_Cm, hplo_rpow, hsqrt_rpow, hper_p_D⟩
  -- Step 1: Embed Part 4B into sum_{p in P_4B} sum_{m in siftSet (X/p) z_s} f_B (p * m)
  have hzs_ge5 : 5 ≤ z_s := by omega
  have hstep1 := term4B_le_sum_siftSet (X := X) (z₁ := z₁) (z₂ := z₂) (z_strip := z_strip)
    (p_lo := p_lo) (z_s := z_s) (f := f_B) (by omega) hp_sq hz₂_zs
    (boxRoughSeqPiecewise_nonneg X z₀ H)
  -- Step 2: Apply two_stage_rosser_shifted_bounds + rosser_mertens_factor_le for each p in P_4B
  set P_4B := (Finset.Icc p_lo (z₂ - 1)).filter Nat.Prime
  have hz₀_ge3 : 3 ≤ z₀ := by
    apply Nat.le_floor
    have h1 : (10 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) hlog_ge10 30
    have h2 : ((3 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
    linarith only [h1, h2]
  have hbox_pos : 0 < boxMainTerm X := lt_of_lt_of_le (by positivity) (hbox_lo X hX_ge2)
  have hper_p : ∀ p ∈ P_4B,
      (∑ m ∈ siftSet (X / p) z_s, f_B (p * m)) ≤
      ((846 : ℝ) / 100) * ((rho p : ℝ) / (p : ℝ)) *
        sieveProd (Nat.sqrt X + 1) * boxMainTerm X +
      shiftedTypeIErr X p (D_B / p) f_B (boxMainTerm X) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpp⟩
    rcases Finset.mem_Icc.mp hpIcc with ⟨hp_lo_le, hp_hi⟩
    have hp3 : 3 ≤ p := by omega
    have hzs_le_p : z_s ≤ p := le_trans hzs_plo hp_lo_le
    rcases hper_p_D p hp_lo_le hp_hi with ⟨hP₀_Dp, hzs_D', hD'_cub, hD'_rpow⟩
    have hfp0 : f_B p = 0 := by
      have hp_le_fl : p ≤ Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) := by
        have hp_le_z₂ : p ≤ z₂ := by omega
        exact le_trans hp_le_z₂
          (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)))
      exact harman_boxRoughSeqPiecewise_eq_zero_of_lt_boxP1_pow4 hX100
        (lt_of_le_of_lt hp_le_fl (hpow4_gt X hX_ge1))
    have hsh := (two_stage_rosser_shifted_bounds (X := X) (p := p) (y₀ := y₀) (z' := z_s)
      (D_p := D_B / p) hpp hp3 (by omega) hy₀_zs hzs_le_p hP₀_Dp f_B
      (boxRoughSeqPiecewise_nonneg X z₀ H)
      (fun n hn => boxRoughSeqPiecewise_eq_zero_of_even hz₀_ge3 hn)
      hfp0 (boxMainTerm X)).2
    set D' := (D_B / p) / P₀
    have hD'1 : 1 ≤ D' := by omega
    have hrosser := (hrosser_all z_s hy₀_zs D' hD'1).1 (by omega)
    have hratio := (hratio_all z_s (Nat.sqrt X + 1) hzs_ge5 hzs_sqrt).2
    have hrm := rosser_mertens_factor_le (X := X) (y₀ := y₀) (z_s := z_s) (D' := D')
      (by omega) hzs_ge5 hy₀_zs hzs_sqrt hzs_D' hD'_cub hrosser hratio
    -- Bound (21 / 5) * exp(...) * (log(sqrt X + 1) / log D') <= 846 / 100
    have hlog_D'_lo : ((2490 : ℝ) / 10000) * Real.log (X : ℝ) ≤ Real.log (D' : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hD'_rpow
      rwa [Real.log_rpow hX_pos] at h1
    have hlog_sqrt_hi : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((5005 : ℝ) / 10000) * Real.log (X : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hsqrt_rpow
      rwa [Real.log_rpow hX_pos] at h1
    have hlog_ratio_le :
        Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) ≤ (5005 : ℝ) / 2490 := by
      have hlogD_pos : 0 < Real.log (D' : ℝ) := by linarith only [hlog_D'_lo, hlog_pos]
      rw [div_le_div_iff₀ hlogD_pos (by norm_num)]
      have hm1 := mul_le_mul_of_nonneg_right hlog_sqrt_hi (by norm_num : (0 : ℝ) ≤ 2490)
      have hm2 := mul_le_mul_of_nonneg_left hlog_D'_lo (by norm_num : (0 : ℝ) ≤ 5005)
      linarith only [hm1, hm2]
    have hcoeff_846 :
        ((21 : ℝ) / 5) * Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) *
          (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) ≤
        (846 : ℝ) / 100 := by
      have hlog_nn : 0 ≤ Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.sqrt X + 1)))
          (Real.log_nonneg (by exact_mod_cast hD'1))
      have hexp_Cr' : Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) ≤ (1001 : ℝ) / 1000 := hexp_Cr
      have hm1 := mul_le_mul hexp_Cr' hlog_ratio_le hlog_nn (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 21 / 5)
      rw [← mul_assoc] at hm2
      have hnum : ((21 : ℝ) / 5) * (((1001 : ℝ) / 1000) * ((5005 : ℝ) / 2490)) ≤ (846 : ℝ) / 100 := by
        norm_num
      exact le_trans hm2 hnum
    have hrm_846 :
        sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s) ≤
        ((846 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) :=
      le_trans hrm (mul_le_mul_of_nonneg_right hcoeff_846 (sieveProd_pos _).le)
    have hmain_p := mul_le_mul_of_nonneg_left hrm_846
      (by positivity : 0 ≤ boxMainTerm X * ((rho p : ℝ) / (p : ℝ)))
    have hassoc1 :
        boxMainTerm X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
          rosserSum true D' (oddPrimesListBetween y₀ z_s) =
        (boxMainTerm X * ((rho p : ℝ) / (p : ℝ))) *
          (sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s)) := by ring
    have hassoc2 :
        (boxMainTerm X * ((rho p : ℝ) / (p : ℝ))) *
          (((846 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1)) =
        ((846 : ℝ) / 100) * ((rho p : ℝ) / (p : ℝ)) *
          sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by ring
    linarith only [hsh, hmain_p, hassoc1, hassoc2]
  -- Step 3: Sum over p in P_4B
  have hsum_P4B :
      (∑ p ∈ P_4B, ∑ m ∈ siftSet (X / p) z_s, f_B (p * m)) ≤
      ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
        sieveProd (Nat.sqrt X + 1) * boxMainTerm X +
      (∑ p ∈ P_4B, shiftedTypeIErr X p (D_B / p) f_B (boxMainTerm X)) := by
    calc (∑ p ∈ P_4B, ∑ m ∈ siftSet (X / p) z_s, f_B (p * m))
        ≤ ∑ p ∈ P_4B,
            (((846 : ℝ) / 100) * ((rho p : ℝ) / (p : ℝ)) *
              sieveProd (Nat.sqrt X + 1) * boxMainTerm X +
             shiftedTypeIErr X p (D_B / p) f_B (boxMainTerm X)) :=
          Finset.sum_le_sum hper_p
      _ = (∑ p ∈ P_4B, ((rho p : ℝ) / (p : ℝ)) *
            (((846 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X)) +
          (∑ p ∈ P_4B, shiftedTypeIErr X p (D_B / p) f_B (boxMainTerm X)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro p _; ring
      _ = _ := by rw [← Finset.sum_mul]; ring
  -- Step 4: Bound prime sum sum_{p in P_4B} rho p / p <= 23 / 10000
  have hprime_sum_le : (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) ≤ (23 : ℝ) / 10000 := by
    by_cases hplo_z₂ : p_lo ≤ z₂
    · have hplo5 : 5 ≤ p_lo := le_trans hzs_ge5 hzs_plo
      have hm := (abs_le.mp (hmert p_lo z₂ hplo5 hplo_z₂)).2
      have hlog_plo_lo : ((24993 : ℝ) / 100000) * Real.log (X : ℝ) ≤ Real.log (p_lo : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hplo_rpow
        rwa [Real.log_rpow hX_pos] at h1
      have hlog_z₂_hi : Real.log (z₂ : ℝ) ≤ ((25050 : ℝ) / 100000) * Real.log (X : ℝ) := by
        have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
        have h1 := Real.log_le_log hz₂_pos (Nat.floor_le (by positivity))
        rw [Real.log_rpow hX_pos] at h1
        linarith only [h1]
      have hlog_plo_pos : 0 < Real.log (p_lo : ℝ) := by linarith only [hlog_plo_lo, hlog_pos]
      have hlog_z₂_pos : 0 < Real.log (z₂ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < z₂))
      have hratio_log : Real.log (z₂ : ℝ) / Real.log (p_lo : ℝ) ≤ (25050 : ℝ) / 24993 := by
        rw [div_le_div_iff₀ hlog_plo_pos (by norm_num)]
        have hm1 := mul_le_mul_of_nonneg_right hlog_z₂_hi (by norm_num : (0 : ℝ) ≤ 24993)
        have hm2 := mul_le_mul_of_nonneg_left hlog_plo_lo (by norm_num : (0 : ℝ) ≤ 25050)
        linarith only [hm1, hm2]
      have hlog_log :
          Real.log (Real.log (z₂ : ℝ) / Real.log (p_lo : ℝ)) ≤ (229 : ℝ) / 100000 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_z₂_pos hlog_plo_pos)
        have hnum : (25050 : ℝ) / 24993 - 1 ≤ (229 : ℝ) / 100000 := by norm_num
        linarith only [h1, hratio_log, hnum]
      have hnum2 : (229 : ℝ) / 100000 + (1 : ℝ) / 100000 = (23 : ℝ) / 10000 := by norm_num
      have htail_Cm' : C_m * (p_lo : ℝ) ^ (-(7 : ℝ) / 32) ≤ (1 : ℝ) / 100000 := htail_Cm
      dsimp only [P_4B]
      linarith only [hm, hlog_log, htail_Cm', hnum2]
    · have hempty : P_4B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
        omega
      rw [hempty, Finset.sum_empty]
      norm_num
  -- Step 5: Bound shifted Type I sum via sum_shiftedTypeIErr_le_typeI + boxRoughSeqPiecewise_typeI_subhalf_bound
  have hP4B_odd : ∀ p ∈ P_4B, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
    have h1 := (Finset.mem_Icc.mp hI).1
    exact ⟨hpp, by omega⟩
  have hDB_pos : 1 ≤ D_B := Nat.le_floor (Real.one_le_rpow hX_ge1_r (by norm_num))
  have hDB_le : D_B ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - (4 : ℝ) / 10000)) := by
    dsimp only [D_B]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num))
  have herr_sum :
      (∑ p ∈ P_4B, shiftedTypeIErr X p (D_B / p) f_B (boxMainTerm X)) ≤
      ((5 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X :=
    le_trans (sum_shiftedTypeIErr_le_typeI P_4B hP4B_odd f_B (boxMainTerm X))
      (htypeI_B X hX_ge3 D_B hDB_pos hDB_le)
  -- Combine main term (<= 195 / 10000) + remainder (<= 5 / 10000) = 20 / 1000
  have hmain_195 :
      ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
        sieveProd (Nat.sqrt X + 1) * boxMainTerm X ≤
      ((195 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
    have hT_nn : 0 ≤ sieveProd (Nat.sqrt X + 1) * boxMainTerm X :=
      mul_nonneg (sieveProd_pos _).le hbox_pos.le
    have hc : ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) ≤ (195 : ℝ) / 10000 := by
      have hm := mul_le_mul_of_nonneg_left hprime_sum_le (by norm_num : (0 : ℝ) ≤ 846 / 100)
      have hnum : ((846 : ℝ) / 100) * ((23 : ℝ) / 10000) ≤ (195 : ℝ) / 10000 := by norm_num
      linarith only [hm, hnum]
    have hm2 := mul_le_mul_of_nonneg_right hc hT_nn
    have heq1 : ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
        (sieveProd (Nat.sqrt X + 1) * boxMainTerm X) =
        ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
          sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by ring
    have heq2 : ((195 : ℝ) / 10000) * (sieveProd (Nat.sqrt X + 1) * boxMainTerm X) =
        ((195 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by ring
    linarith only [hm2, heq1, heq2]
  have htot_20 :
      ((195 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X +
      ((5 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X =
      ((20 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by ring
  linarith only [hstep1, hsum_P4B, hmain_195, herr_sum, htot_20]

/-- Combined Term 4 lower bound for `0 < δ <= 1 / 10000`:
    `-(21 / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X <= T4(f_A) - T4(f_B)`. -/
theorem harman_term4_lower_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 10000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      (-((21 : ℝ) / 1000)) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X ≤
        (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
          ∑ q ∈ (Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime,
            ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) -
        (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
          ∑ q ∈ (Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime,
            ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) := by
  rcases harman_term4A_bound δ hδ (by linarith only [hδ_le]) with ⟨X₁, hX₁, h4A⟩
  rcases harman_term4B_rough_upper δ hδ hδ_le with ⟨X₂, hX₂, h4B⟩
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hA := h4A X (le_trans (le_max_left _ _) hX)
  have hB := h4B X (le_trans (le_max_right _ _) hX)
  dsimp only at hA hB ⊢
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  set z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set P_set := (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime
  set Q_set : ℕ → Finset ℕ := fun p =>
    (Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime
  -- Split T4(f_A) - T4(f_B) into Part 4A (p * q <= z_strip) + Part 4B (z_strip < p * q)
  have hsplit_sum :
      (∑ p ∈ P_set, ∑ q ∈ Q_set p,
          ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) -
      (∑ p ∈ P_set, ∑ q ∈ Q_set p,
          ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) =
      (∑ p ∈ P_set, ∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
          ∑ m ∈ roughSet ((X / p) / q) q,
            ((boxPrimeCount X (p * (q * m)) : ℝ) - boxRoughSeqPiecewise X z₀ H (p * (q * m)))) +
      (∑ p ∈ P_set, ∑ q ∈ (Q_set p).filter (fun q => z_strip < p * q),
          ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) -
      (∑ p ∈ P_set, ∑ q ∈ (Q_set p).filter (fun q => z_strip < p * q),
          ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) := by
    have hper_p : ∀ p ∈ P_set,
        (∑ q ∈ Q_set p, ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) -
        (∑ q ∈ Q_set p, ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) =
        (∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
            ∑ m ∈ roughSet ((X / p) / q) q,
              ((boxPrimeCount X (p * (q * m)) : ℝ) - boxRoughSeqPiecewise X z₀ H (p * (q * m)))) +
        (∑ q ∈ (Q_set p).filter (fun q => z_strip < p * q),
            ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) -
        (∑ q ∈ (Q_set p).filter (fun q => z_strip < p * q),
            ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) := by
      intro p _
      have hunion : Q_set p =
          ((Q_set p).filter (fun q => p * q ≤ z_strip)) ∪
          ((Q_set p).filter (fun q => z_strip < p * q)) := by
        ext q
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hq
          by_cases h : p * q ≤ z_strip
          · exact Or.inl ⟨hq, h⟩
          · exact Or.inr ⟨hq, by omega⟩
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      have hdisj : Disjoint ((Q_set p).filter (fun q => p * q ≤ z_strip))
                            ((Q_set p).filter (fun q => z_strip < p * q)) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hA_split :
          (∑ q ∈ Q_set p, ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) =
          (∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
              ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) +
          (∑ q ∈ (Q_set p).filter (fun q => z_strip < p * q),
              ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) := by
        conv_lhs => rw [hunion]
        exact Finset.sum_union hdisj
      have hB_split :
          (∑ q ∈ Q_set p, ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) =
          (∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
              ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) +
          (∑ q ∈ (Q_set p).filter (fun q => z_strip < p * q),
              ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) := by
        conv_lhs => rw [hunion]
        exact Finset.sum_union hdisj
      rw [hA_split, hB_split]
      have hdiff4A :
          (∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
              ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ)) -
          (∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
              ∑ m ∈ roughSet ((X / p) / q) q, boxRoughSeqPiecewise X z₀ H (p * (q * m))) =
          ∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
              ∑ m ∈ roughSet ((X / p) / q) q,
                ((boxPrimeCount X (p * (q * m)) : ℝ) - boxRoughSeqPiecewise X z₀ H (p * (q * m))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.sum_sub_distrib]
      linarith only [hdiff4A]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hper_p,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit_sum]
  have h4A_lo : -(((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X) ≤
      ∑ p ∈ P_set, ∑ q ∈ (Q_set p).filter (fun q => p * q ≤ z_strip),
        ∑ m ∈ roughSet ((X / p) / q) q,
          ((boxPrimeCount X (p * (q * m)) : ℝ) - boxRoughSeqPiecewise X z₀ H (p * (q * m))) :=
    (abs_le.mp hA).1
  have h4B_A_nn : (0 : ℝ) ≤
      ∑ p ∈ P_set, ∑ q ∈ (Q_set p).filter (fun q => z_strip < p * q),
        ∑ m ∈ roughSet ((X / p) / q) q, (boxPrimeCount X (p * (q * m)) : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
  have h21 :
      -((21 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X =
      -(((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X) -
        ((20 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by ring
  linarith only [h4A_lo, h4B_A_nn, hB, h21]

end Term4BUpperBound

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
