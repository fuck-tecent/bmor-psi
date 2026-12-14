import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.SelbergStripBridgeFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedAssemblyFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.ComparisonSequenceWeighted
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation

/-!
# Selberg Narrow-Strip Upper Bound Around `x^(1/4)` for Friedlander-Iwaniec (1998)

Establishes unconditional Selberg narrow-strip upper bounds on the Buchstab sum over primes
`p ∈ [⌊x^(1/4 - 2δ)⌋₊, ⌊x^(1/4 + δ)⌋₊)` for both `fiOddRep` (using the unconditionally proved
`TypeIExtendedAssemblyFI.fiCongCount_typeI_extended`) and `fiCompWeight` (using
`ComparisonSequenceWeighted.abs_sum_fiCompWeight_dvd_sub_main_le`):

1. `fiOddRep_quarter_strip_upper`:
   `buchstabTerm (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ ⌊x^(1/4 - 2δ)⌋₊ ⌊x^(1/4 + δ)⌋₊ ≤ C * δ * (x^(3/4) / log x)`.
2. `fiCompWeight_quarter_strip_upper`:
   `buchstabTerm fiCompWeight ⌊x⌋₊ ⌊x^(1/4 - 2δ)⌋₊ ⌊x^(1/4 + δ)⌋₊ ≤ C * δ * (x^(3/4) / log x)`.

Together with `HarmanTreeFI` (at `A = ⌊x^(1/4 - 2δ)⌋₊`, `V = ⌊x^(1/4 + δ)⌋₊`, so `V * A ≤ x^(1/2 - δ)`),
these bounds completely discharge the narrow strip around `x^(1/4)` and push all remaining Type II
terms strictly inside `[⌊x^(1/4 + δ)⌋₊, ⌊x^(1/2 - δ)⌋₊]`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Generic Selberg Pointwise Upper Bound for Any Nonnegative Weight -/

private lemma siftedCongSum_le_selberg_quad {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n)
    {N D_s p : ℕ} (hDs1 : 1 ≤ D_s) (hp_pr : Nat.Prime p) (hp_gt_Ds : D_s < p) :
    siftedCongSum w N p p ≤
      ∑ d₁ ∈ selbergSupportFI D_s, ∑ d₂ ∈ selbergSupportFI D_s,
        selbergLam_FI D_s d₁ * selbergLam_FI D_s d₂ *
          ∑ m ∈ Finset.Icc 1 (N / (p * Nat.lcm d₁ d₂)), w ((p * Nat.lcm d₁ d₂) * m) := by
  set S_D := selbergSupportFI D_s
  let lam : ℕ → ℝ := selbergLam_FI D_s
  have hlam_rough : ∀ m : ℕ, isRough p m →
      (1 : ℝ) = (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 := by
    intro m hrough
    have hsingleton : S_D.filter (fun d => d ∣ m) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hdS, hdm⟩
        by_contra hne1
        have hd_pos : 1 ≤ d := (mem_selbergSupportFI_iff.mp hdS).1
        have hd_le : d ≤ D_s := (mem_selbergSupportFI_iff.mp hdS).2.1
        have hmf_pr : d.minFac.Prime := Nat.minFac_prime hne1
        have hmf_le : d.minFac ≤ d := Nat.minFac_le (by omega)
        exact hrough d.minFac (by omega) hmf_pr (dvd_trans (Nat.minFac_dvd d) hdm)
      · rintro rfl
        exact ⟨one_mem_selbergSupportFI hDs1, one_dvd m⟩
    rw [hsingleton, Finset.sum_singleton]
    dsimp only [lam]
    rw [selbergLam_FI_one hDs1]; norm_num
  have hstep_sq :
      siftedCongSum w N p p ≤
      ∑ m ∈ Finset.Icc 1 (N / p), w (p * m) *
        (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 := by
    unfold siftedCongSum
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum; intro m _
    by_cases hr : isRough p m
    · simp only [hr, ↓reduceIte]
      rw [← hlam_rough m hr, mul_one]
    · simp only [hr, ↓reduceIte]
      exact mul_nonneg (hw_nn _) (sq_nonneg _)
  have hswap_m :
      ∑ m ∈ Finset.Icc 1 (N / p), w (p * m) *
        (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 =
      ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ *
        (∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => Nat.lcm d₁ d₂ ∣ m), w (p * m)) := by
    have hexp_m : ∀ m ∈ Finset.Icc 1 (N / p),
        w (p * m) * (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 =
        ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D,
          if Nat.lcm d₁ d₂ ∣ m then lam d₁ * lam d₂ * w (p * m) else 0 := by
      intro m _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d₁ _
      by_cases h1 : d₁ ∣ m
      · simp only [h1, ↓reduceIte]
        apply Finset.sum_congr rfl; intro d₂ _
        by_cases h2 : d₂ ∣ m
        · have hlcm : Nat.lcm d₁ d₂ ∣ m := Nat.lcm_dvd h1 h2
          simp only [h2, hlcm, ↓reduceIte]; ring
        · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h2 ((Nat.lcm_dvd_iff.mp h).2)
          simp only [h2, hlcm, ↓reduceIte]
      · have hnot : ∀ d₂, ¬ Nat.lcm d₁ d₂ ∣ m := fun d₂ h => h1 ((Nat.lcm_dvd_iff.mp h).1)
        simp only [h1, ↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro d₂ _; simp only [hnot d₂, ↓reduceIte]
    rw [Finset.sum_congr rfl hexp_m]
    trans (∑ d₁ ∈ S_D, ∑ m ∈ Finset.Icc 1 (N / p), ∑ d₂ ∈ S_D,
      if Nat.lcm d₁ d₂ ∣ m then lam d₁ * lam d₂ * w (p * m) else 0)
    · exact Finset.sum_comm
    · apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₂ _
      rw [← Finset.sum_filter, Finset.mul_sum]
  have hinner_eq : ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D,
      (∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => Nat.lcm d₁ d₂ ∣ m), w (p * m)) =
      ∑ k ∈ Finset.Icc 1 (N / (p * Nat.lcm d₁ d₂)), w ((p * Nat.lcm d₁ d₂) * k) := by
    intro d₁ hd₁ d₂ hd₂
    set L := Nat.lcm d₁ d₂
    have hL1 : 1 ≤ L := (mem_selbergSupportFI_iff.mp (lcm_mem_and_fiLocalDensity_eq hd₁ hd₂).1).1
    have hpL_pos : 0 < p * L := Nat.mul_pos hp_pr.pos (by omega)
    refine Finset.sum_bij (fun m _ => m / L) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hLm⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmN⟩
      have h1 : 1 ≤ m / L := Nat.div_pos (Nat.le_of_dvd (by omega) hLm) (by omega)
      have h2 : m / L ≤ N / (p * L) := by
        rw [Nat.le_div_iff_mul_le hpL_pos]
        have hpm : p * m ≤ N := by
          have := (Nat.le_div_iff_mul_le hp_pr.pos).mp hmN
          rwa [mul_comm] at this
        have hm_eq : L * (m / L) = m := Nat.mul_div_cancel' hLm
        calc (m / L) * (p * L) = p * (L * (m / L)) := by ring
          _ = p * m := by rw [hm_eq]
          _ ≤ N := hpm
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : L ∣ m₁ := (Finset.mem_filter.mp hm₁).2
      have h2 : L ∣ m₂ := (Finset.mem_filter.mp hm₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
      refine ⟨L * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hL1 hk1, ?_⟩, dvd_mul_right L k⟩
      rw [Nat.le_div_iff_mul_le hp_pr.pos]
      have h1 : k * (p * L) ≤ N := (Nat.le_div_iff_mul_le hpL_pos).mp hkN
      linarith [show (L * k) * p = k * (p * L) by ring]
    · intro m hm
      have hLm : L ∣ m := (Finset.mem_filter.mp hm).2
      rw [mul_assoc, Nat.mul_div_cancel' hLm]
  refine hstep_sq.trans ?_
  rw [hswap_m]
  apply le_of_eq
  apply Finset.sum_congr rfl; intro d₁ hd₁
  apply Finset.sum_congr rfl; intro d₂ hd₂
  rw [hinner_eq d₁ hd₁ d₂ hd₂]

private lemma sum_Icc_fiOddRep_mul_eq_fiCongCount (x : ℝ) (q : ℕ) (hq : 1 ≤ q) :
    (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / q), (fiOddRep (q * m) : ℝ)) = fiCongCount x q := by
  rw [← congSum_fiOddRep_eq_fiCongCount x q]
  unfold congSum
  refine Finset.sum_bij (fun m _ => q * m) ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hqm : q * m ≤ ⌊x⌋₊ := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hmN
      rwa [mul_comm] at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hm1, hqm⟩, dvd_mul_right q m⟩
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hqn⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
    refine ⟨n / q, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqn) (by omega), Nat.div_le_div_right hnN⟩,
      Nat.mul_div_cancel' hqn⟩
  · intro _ _; rfl

private lemma rho_le_divisors_card_sqf {d : ℕ} (hd_sqf : Squarefree d) :
    rho d ≤ d.divisors.card := by
  rw [rho_squarefree_eq_prod hd_sqf]
  have hcard : d.divisors.card = ∏ _p ∈ d.primeFactors, 2 := by
    rw [Nat.card_divisors hd_sqf.ne_zero]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hpos : 0 < d.factorization p := (hp_pr.dvd_iff_one_le_factorization hd_sqf.ne_zero).mp hpd
    have hle1 : d.factorization p ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsq : p ^ 2 ∣ d := (hp_pr.pow_dvd_iff_le_factorization hd_sqf.ne_zero).mpr (by omega)
      exact (Nat.squarefree_iff_prime_squarefree.mp hd_sqf) p hp_pr (by simpa [sq] using hsq)
    omega
  rw [hcard]
  exact Finset.prod_le_prod (fun p hp => rho_prime_le_two (Nat.mem_primeFactors.mp hp).1)

/-! ### Section 2: Quarter-Strip Upper Bound for `fiOddRep` -/

set_option maxHeartbeats 800000 in
/-- Unconditional narrow-strip Buchstab upper bound around `x^(1/4)` for `fiOddRep`:
there exists `C_qtr_odd > 0` such that for every `0 < δ ≤ 1 / 40`, for all sufficiently large `x`,
`buchstabTerm (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ ⌊x^(1/4 - 2δ)⌋₊ ⌊x^(1/4 + δ)⌋₊ ≤
  C_qtr_odd * δ * (x^(3/4) / log x)`. -/
theorem fiOddRep_quarter_strip_upper :
    ∃ C_qtr_odd : ℝ, 0 < C_qtr_odd ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
        ∃ X_q : ℝ, 16 ≤ X_q ∧
          ∀ x : ℝ, X_q ≤ x →
            buchstabTerm (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊
              ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤
              C_qtr_odd * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
  obtain ⟨C_ext, X_ext, hCext_pos, hXext16, hExt⟩ := fiCongCount_typeI_extended
  obtain ⟨C_psi, hCpsi1, hpsi⟩ := exists_psi_linear_upper
  obtain ⟨D₀, hD0_16, hG_low⟩ := exists_selbergSumG_FI_lower
  refine ⟨10000000 * C_psi + 10, by positivity, fun δ hδ_pos hδ_le => ?_⟩
  obtain ⟨M_req, hM_pos, hM_ge⟩ : ∃ M_req : ℝ, 0 < M_req ∧ 1000 * C_ext / δ ≤ M_req :=
    ⟨1000 * C_ext / δ + 1, by positivity, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨X_q, hXq_ext, hXq_4096, hXq_200k, hXq_inv, hXq_D0, hXq_M⟩ :
      ∃ X_q : ℝ, X_ext ≤ X_q ∧ (4096 : ℝ) ≤ X_q ∧
        Real.exp 200000 ≤ X_q ∧
        Real.exp (4 / δ) ≤ X_q ∧
        Real.exp (2000 * Real.log ((D₀ : ℝ) + 4)) ≤ X_q ∧
        Real.exp (1000 * Real.log M_req) ≤ X_q := by
    let L1 := max (200000 : ℝ) (4 / δ)
    let L2 := max (2000 * Real.log ((D₀ : ℝ) + 4)) (1000 * Real.log M_req)
    let L := max L1 L2
    refine ⟨max (max X_ext 4096) (Real.exp L),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)⟩
  refine ⟨X_q, le_trans hXext16 hXq_ext, fun x hx => ?_⟩
  have hx_ext : X_ext ≤ x := hXq_ext.trans hx
  have hx4096 : (4096 : ℝ) ≤ x := hXq_4096.trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_of_exp : ∀ a : ℝ, Real.exp a ≤ x → a ≤ Real.log x := fun a ha => by
    have h := Real.log_le_log (Real.exp_pos a) ha
    rwa [Real.log_exp] at h
  have hlogx_ge200k : (200000 : ℝ) ≤ Real.log x := hlog_of_exp _ (hXq_200k.trans hx)
  have hlogx_ge_inv : 4 / δ ≤ Real.log x := hlog_of_exp _ (hXq_inv.trans hx)
  have hlogx_ge_D0 : 2000 * Real.log ((D₀ : ℝ) + 4) ≤ Real.log x := hlog_of_exp _ (hXq_D0.trans hx)
  have hlogx_ge_M : 1000 * Real.log M_req ≤ Real.log x := hlog_of_exp _ (hXq_M.trans hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  set N : ℕ := ⌊x⌋₊
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊
  set V : ℕ := ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  set B : ℕ := V - 1
  set D_s : ℕ := ⌊x ^ ((1 : ℝ) / 2000)⌋₊
  have hDs_le : (D_s : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
  have hx2000_ge_D0 : (D₀ : ℝ) + 4 ≤ x ^ ((1 : ℝ) / 2000) := by
    have h1 : Real.exp (Real.log ((D₀ : ℝ) + 4)) ≤ x ^ ((1 : ℝ) / 2000) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log (by positivity)] at h1
  have hDs_big : D₀ ≤ D_s :=
    Nat.le_floor (le_trans (by linarith : (D₀ : ℝ) ≤ (D₀ : ℝ) + 4) hx2000_ge_D0)
  have hDs1 : 1 ≤ D_s := le_trans (by omega : 1 ≤ 16) (le_trans hD0_16 hDs_big)
  have hexp_lb : (1 : ℝ) / 5 ≤ (1 : ℝ) / 4 - 2 * δ := by linarith
  have hDs2_lt_A : D_s * D_s < A := by
    have hDs2_le : ((D_s * D_s : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
      push_cast
      calc (D_s : ℝ) * (D_s : ℝ) ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) :=
            mul_le_mul hDs_le hDs_le (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hgap : x ^ ((1 : ℝ) / 1000) + 2 ≤ x ^ ((1 : ℝ) / 5) := by
      have hfactor : x ^ ((1 : ℝ) / 5) = x ^ ((1 : ℝ) / 1000) * x ^ ((199 : ℝ) / 1000) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx199 : (4 : ℝ) ≤ x ^ ((199 : ℝ) / 1000) := by
        have h1 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) :=
          le_trans (le_add_of_nonneg_left (Nat.cast_nonneg D₀)) hx2000_ge_D0
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      have hx1000_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := Real.one_le_rpow hx1 (by norm_num)
      rw [hfactor]; nlinarith
    have hxA_ge : x ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 4 - 2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp_lb
    have hltA := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 - 2 * δ))
    have hltR : ((D_s * D_s : ℕ) : ℝ) < (A : ℝ) := by linarith
    exact_mod_cast hltR
  have hA_ge16 : 16 ≤ A := by
    have h16_Ds : 16 ≤ D_s * D_s := by nlinarith [hD0_16, hDs_big]
    omega
  have hA_gt_half : x ^ ((1 : ℝ) / 4 - 2 * δ) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 - 2 * δ))
    have hge16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 4 - 2 * δ) := by
      have : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge16
      exact this.trans (Nat.floor_le (by positivity))
    linarith
  have hB_le_rpow : (B : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
    have hBV : B ≤ V := Nat.sub_le V 1
    exact (by exact_mod_cast hBV : (B : ℝ) ≤ (V : ℝ)).trans (Nat.floor_le (by positivity))
  by_cases hAB : A ≤ B
  · unfold buchstabTerm
    set P_st := (Finset.Icc A B).filter Nat.Prime
    set S_D := selbergSupportFI D_s
    let lam : ℕ → ℝ := selbergLam_FI D_s
    have hselberg_p : ∀ p ∈ P_st,
        siftedCongSum (fun n => (fiOddRep n : ℝ)) N p p ≤
        ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, _⟩
      have hp_gt_Ds : D_s < p := by nlinarith [hDs1, hDs2_lt_A]
      have h1 := siftedCongSum_le_selberg_quad (w := fun n => (fiOddRep n : ℝ))
        (fun _ => Nat.cast_nonneg _) (N := N) hDs1 hpr hp_gt_Ds
      refine h1.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro d₁ hd₁
      apply Finset.sum_congr rfl; intro d₂ hd₂
      have hL1 : 1 ≤ Nat.lcm d₁ d₂ :=
        (mem_selbergSupportFI_iff.mp (lcm_mem_and_fiLocalDensity_eq hd₁ hd₂).1).1
      rw [sum_Icc_fiOddRep_mul_eq_fiCongCount x (p * Nat.lcm d₁ d₂) (Nat.mul_pos hpr.pos hL1)]
    have hpL_props : ∀ p ∈ P_st, ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D,
        let L := Nat.lcm d₁ d₂
        (p * L) ∈ Finset.Icc 1 ⌊x ^ ((251 : ℝ) / 500)⌋₊ ∧
        Squarefree (p * L) ∧ Odd (p * L) ∧
        fiLocalDensity (p * L) = fiLocalDensity p * fiLocalDensity L := by
      intro p hp d₁ hd₁ d₂ hd₂
      dsimp only
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
      have hL_S := (lcm_mem_and_fiLocalDensity_eq hd₁ hd₂).1
      rcases mem_selbergSupportFI_iff.mp hL_S with ⟨hL1, hL_le, hL_odd, hL_sqf, _⟩
      have hp_ge16 : 16 ≤ p := le_trans hA_ge16 hpA
      have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
      have hL_lt_p : Nat.lcm d₁ d₂ < p := lt_of_le_of_lt hL_le (lt_of_lt_of_le hDs2_lt_A hpA)
      have hcop : Nat.Coprime p (Nat.lcm d₁ d₂) :=
        hpr.coprime_iff_not_dvd.mpr (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega)
      have hpL_pos : 1 ≤ p * Nat.lcm d₁ d₂ := Nat.mul_pos hpr.pos hL1
      have hpL_le : p * Nat.lcm d₁ d₂ ≤ ⌊x ^ ((251 : ℝ) / 500)⌋₊ := by
        apply Nat.le_floor
        push_cast
        have hpR : (p : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
          (by exact_mod_cast hpB : (p : ℝ) ≤ (B : ℝ)).trans hB_le_rpow
        have hLR : (Nat.lcm d₁ d₂ : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
          calc (Nat.lcm d₁ d₂ : ℝ) ≤ ((D_s * D_s : ℕ) : ℝ) := by exact_mod_cast hL_le
            _ = (D_s : ℝ) * (D_s : ℝ) := by push_cast; ring
            _ ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) :=
                mul_le_mul hDs_le hDs_le (Nat.cast_nonneg _) (by positivity)
            _ = x ^ ((1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
        calc (p : ℝ) * (Nat.lcm d₁ d₂ : ℝ)
            ≤ x ^ ((1 : ℝ) / 4 + δ) * x ^ ((1 : ℝ) / 1000) :=
              mul_le_mul hpR hLR (Nat.cast_nonneg _) (by positivity)
          _ = x ^ ((1 : ℝ) / 4 + δ + (1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]
          _ ≤ x ^ ((251 : ℝ) / 500) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      exact ⟨Finset.mem_Icc.mpr ⟨hpL_pos, hpL_le⟩,
        (Nat.squarefree_mul hcop).mpr ⟨hpr.squarefree, hL_sqf⟩,
        hp_odd.mul hL_odd,
        fiLocalDensity_mul_of_coprime hcop hp_odd hL_odd⟩
    have hsplit_main_err :
        (∑ p ∈ P_st, ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂)) ≤
        (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s) +
        ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
          |fiCongCount x (p * Nat.lcm d₁ d₂) -
            fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x| := by
      let E_fn : ℕ → ℝ := fun d => fiCongCount x d - fiLocalDensity d * fiMainScale x
      have hdecomp :
          (∑ p ∈ P_st, ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂)) =
          ((∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x *
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiLocalDensity (Nat.lcm d₁ d₂))) +
          (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)) := by
        have h1 : ∀ p ∈ P_st,
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂)) =
            fiLocalDensity p * fiMainScale x *
              (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiLocalDensity (Nat.lcm d₁ d₂)) +
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)) := by
          intro p hp
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro d₁ hd₁
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro d₂ hd₂
          have hdens := (hpL_props p hp d₁ hd₁ d₂ hd₂).2.2.2
          dsimp only [E_fn]
          rw [hdens]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        · simp_rw [← Finset.sum_mul]
        · trans (∑ d₁ ∈ S_D, ∑ p ∈ P_st, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂))
          · exact Finset.sum_comm
          · apply Finset.sum_congr rfl; intro _ _; exact Finset.sum_comm
      rw [hdecomp, selbergFI_quadratic_form_eq_inv hDs1]
      refine add_le_add le_rfl ?_
      apply Finset.sum_le_sum; intro d₁ hd₁
      apply Finset.sum_le_sum; intro d₂ hd₂
      calc ∑ p ∈ P_st, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)
          ≤ ∑ p ∈ P_st, |lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)| :=
            Finset.sum_le_sum (fun _ _ => le_abs_self _)
        _ ≤ ∑ p ∈ P_st, |E_fn (p * Nat.lcm d₁ d₂)| := by
            apply Finset.sum_le_sum; intro p _
            rw [abs_mul, abs_mul]
            have h1 : |lam d₁| ≤ 1 := abs_selbergLam_FI_le_one hDs1 hd₁
            have h2 : |lam d₂| ≤ 1 := abs_selbergLam_FI_le_one hDs1 hd₂
            have h12 : |lam d₁| * |lam d₂| ≤ 1 := by
              calc |lam d₁| * |lam d₂| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            simpa using mul_le_mul_of_nonneg_right h12 (abs_nonneg (E_fn (p * Nat.lcm d₁ d₂)))
    -- Main term bound
    have hinv_sum : ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ) ≤ 50 * C_psi * δ := by
      have h1 := sum_primes_Icc_inv_le (by omega : 2 ≤ A) hAB (by linarith) hpsi
      have hlogB : Real.log (B : ℝ) ≤ ((1 : ℝ) / 4 + δ) * Real.log x := by
        have h := Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < A) hAB)) hB_le_rpow
        rwa [Real.log_rpow hx_pos] at h
      have hlogA : ((1 : ℝ) / 4 - 2 * δ) * Real.log x - Real.log 2 ≤ Real.log (A : ℝ) := by
        have h := Real.log_le_log (by positivity) hA_gt_half
        rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
          Real.log_rpow hx_pos] at h
        exact h
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlogA_lb : (1 / 10 : ℝ) * Real.log x ≤ Real.log (A : ℝ) := by
        nlinarith [hexp_lb, hlogx_ge200k]
      have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
      have hnum_ub : 1 + Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 5 * δ * Real.log x := by
        have h2_le : (2 : ℝ) ≤ 2 * δ * Real.log x := by
          have := (div_le_iff₀ hδ_pos).mp hlogx_ge_inv; linarith
        linarith
      calc ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ)
          ≤ C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) := h1
        _ ≤ C_psi * (5 * δ * Real.log x) / ((1 / 10 : ℝ) * Real.log x) := by
            have hmul_num : C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) ≤
                C_psi * (5 * δ * Real.log x) :=
              mul_le_mul_of_nonneg_left hnum_ub (by linarith)
            exact (div_le_div_of_nonneg_right hmul_num hlogA_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_lb)
        _ = 50 * C_psi * δ := by field_simp [hlogx_pos.ne']; ring
    have hdens_sum : ∑ p ∈ P_st, fiLocalDensity p ≤ 100 * C_psi * δ := by
      calc ∑ p ∈ P_st, fiLocalDensity p
          ≤ ∑ p ∈ P_st, 2 * ((1 : ℝ) / (p : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
            have hp_ge16 : 16 ≤ p := le_trans hA_ge16 (Finset.mem_Icc.mp hpI).1
            have hle := fiLocalDensity_odd_prime_le hpr (hpr.odd_of_ne_two (by omega))
            exact hle.trans (le_of_eq (by ring))
        _ = 2 * ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (50 * C_psi * δ) := mul_le_mul_of_nonneg_left hinv_sum (by norm_num)
        _ = 100 * C_psi * δ := by ring
    have hG_lb : (1 / 64000 : ℝ) * Real.log x ≤ selbergSumG_FI D_s := by
      have hG1 := hG_low D_s hDs_big
      have hDs_gt_half : x ^ ((1 : ℝ) / 2000) / 2 ≤ (D_s : ℝ) := by
        have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2000))
        have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) :=
          le_trans (by have : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀; linarith) hx2000_ge_D0
        linarith
      have hlogDs : (1 / 4000 : ℝ) * Real.log x ≤ Real.log (D_s : ℝ) := by
        have hl := Real.log_le_log (by positivity) hDs_gt_half
        rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
          Real.log_rpow hx_pos] at hl
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith
      linarith
    have hinvG : 1 / selbergSumG_FI D_s ≤ 64000 / Real.log x :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hG_lb |> fun h => by
        have heq : (1 : ℝ) / ((1 / 64000 : ℝ) * Real.log x) = 64000 / Real.log x := by
          field_simp [hlogx_pos.ne']
        rwa [heq] at h
    have hms_le : fiMainScale x ≤ x ^ ((3 : ℝ) / 4) := by
      unfold fiMainScale
      have hI : fiIntegral ≤ 1 := fiIntegral_le_one
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hcoeff : 4 / Real.pi ^ 2 * fiIntegral ≤ 1 := by
        have h4 : 4 / Real.pi ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
        nlinarith [fiIntegral_pos]
      have hx34 : 0 ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hx_pos.le _
      nlinarith
    have hmain_term_le :
        (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s) ≤
        (10000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hms_nn : 0 ≤ fiMainScale x := (fiMainScale_pos hx1).le
      calc (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s)
          ≤ (100 * C_psi * δ) * x ^ ((3 : ℝ) / 4) * (64000 / Real.log x) := by
            have hm1 := mul_le_mul hdens_sum hms_le hms_nn (by positivity)
            exact mul_le_mul hm1 hinvG (div_nonneg zero_le_one (selbergSumG_FI_pos hDs1).le) (by positivity)
        _ = (6400000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
        _ ≤ (10000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
            have : 0 ≤ C_psi * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by positivity
            linarith
    -- Error term bound via `hExt`
    have herr_term_le :
        (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
          |fiCongCount x (p * Nat.lcm d₁ d₂) -
            fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) ≤
        10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hper_pair : ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D,
          ∑ p ∈ P_st,
            |fiCongCount x (p * Nat.lcm d₁ d₂) -
              fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x| ≤
          C_ext * x ^ ((373 : ℝ) / 500) := by
        intro d₁ hd₁ d₂ hd₂
        set L := Nat.lcm d₁ d₂
        have hL_pos : 1 ≤ L := (mem_selbergSupportFI_iff.mp (lcm_mem_and_fiLocalDensity_eq hd₁ hd₂).1).1
        set img := P_st.image (fun p => p * L)
        have hinj : Set.InjOn (fun p : ℕ => p * L) (↑P_st : Set ℕ) :=
          fun p₁ _ p₂ _ h => Nat.eq_of_mul_eq_mul_right hL_pos h
        have himg_cond : ∀ d ∈ img, d ∈ Finset.Icc 1 ⌊x ^ ((251 : ℝ) / 500)⌋₊ ∧ Squarefree d ∧ Odd d := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
          rcases hpL_props p hp d₁ hd₁ d₂ hd₂ with ⟨hI, hsqf, hodd, _⟩
          exact ⟨hI, hsqf, hodd⟩
        rw [← Finset.sum_image (f := fun d => |fiCongCount x d - fiLocalDensity d * fiMainScale x|)
          (fun x hx y hy h => hinj hx hy h)]
        exact hExt x hx_ext img himg_cond
      have hcard_SD : (S_D.card : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := by
        have hsub : S_D ⊆ Finset.Icc 1 D_s := fun d hd =>
          Finset.mem_Icc.mpr ⟨(mem_selbergSupportFI_iff.mp hd).1, (mem_selbergSupportFI_iff.mp hd).2.1⟩
        have hc : S_D.card ≤ D_s := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        exact (by exact_mod_cast hc : (S_D.card : ℝ) ≤ (D_s : ℝ)).trans hDs_le
      have htot_747 :
          (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
            |fiCongCount x (p * Nat.lcm d₁ d₂) -
              fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) ≤
          C_ext * x ^ ((747 : ℝ) / 1000) := by
        calc (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
                |fiCongCount x (p * Nat.lcm d₁ d₂) -
                  fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|)
            ≤ ∑ _d₁ ∈ S_D, ∑ _d₂ ∈ S_D, (C_ext * x ^ ((373 : ℝ) / 500)) :=
              Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hper_pair d₁ hd₁ d₂ hd₂))
          _ = (S_D.card : ℝ) * (S_D.card : ℝ) * (C_ext * x ^ ((373 : ℝ) / 500)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) * (C_ext * x ^ ((373 : ℝ) / 500)) := by
              have hm := mul_le_mul hcard_SD hcard_SD (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hm (by positivity)
          _ = C_ext * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) * x ^ ((373 : ℝ) / 500)) := by ring
          _ = C_ext * x ^ ((747 : ℝ) / 1000) := by
              congr 1; rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      have hlog_1000 : Real.log x ≤ 1000 * x ^ ((1 : ℝ) / 1000) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 1000))
        rw [Real.log_rpow hx_pos] at h; linarith
      have hx1000_ge : 1000 * C_ext / δ ≤ x ^ ((1 : ℝ) / 1000) := by
        have h1 : Real.exp (Real.log M_req) ≤ x ^ ((1 : ℝ) / 1000) := by
          rw [Real.rpow_def_of_pos hx_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_log hM_pos] at h1
        exact hM_ge.trans h1
      have hcoeff : 1000 * C_ext ≤ δ * x ^ ((1 : ℝ) / 1000) := by
        have := (div_le_iff₀ hδ_pos).mp hx1000_ge; linarith
      rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
      have hx_prod : x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000) ≤
          x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hnn_term : 0 ≤ δ * x ^ ((3 : ℝ) / 4) := by positivity
      calc (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
              |fiCongCount x (p * Nat.lcm d₁ d₂) -
                fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) * Real.log x
          ≤ (C_ext * x ^ ((747 : ℝ) / 1000)) * (1000 * x ^ ((1 : ℝ) / 1000)) :=
            mul_le_mul htot_747 hlog_1000 hlogx_pos.le (by positivity)
        _ = (1000 * C_ext) * (x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000)) := by ring
        _ ≤ (δ * x ^ ((1 : ℝ) / 1000)) * (x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = δ * (x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000)) := by ring
        _ ≤ δ * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hx_prod hδ_pos.le
        _ ≤ 10 * δ * x ^ ((3 : ℝ) / 4) := by linarith
    have hsum_sel := Finset.sum_le_sum hselberg_p
    have htot := hsum_sel.trans (hsplit_main_err.trans (add_le_add hmain_term_le herr_term_le))
    have hrew : (10000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) +
        10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) =
        (10000000 * C_psi + 10) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
    rwa [hrew] at htot
  · unfold buchstabTerm
    have hemp : (Finset.Icc A B).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

/-! ### Section 3: Quarter-Strip Upper Bound for `fiCompWeight` -/

set_option maxHeartbeats 800000 in
/-- Unconditional narrow-strip Buchstab upper bound around `x^(1/4)` for `fiCompWeight`:
there exists `C_qtr_comp > 0` such that for every `0 < δ ≤ 1 / 40`, for all sufficiently large `x`,
`buchstabTerm fiCompWeight ⌊x⌋₊ ⌊x^(1/4 - 2δ)⌋₊ ⌊x^(1/4 + δ)⌋₊ ≤
  C_qtr_comp * δ * (x^(3/4) / log x)`. -/
theorem fiCompWeight_quarter_strip_upper :
    ∃ C_qtr_comp : ℝ, 0 < C_qtr_comp ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
        ∃ X_q : ℝ, 16 ≤ X_q ∧
          ∀ x : ℝ, X_q ≤ x →
            buchstabTerm fiCompWeight ⌊x⌋₊
              ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤
              C_qtr_comp * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
  obtain ⟨C_d, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 200) (by norm_num)
  obtain ⟨C_psi, hCpsi1, hpsi⟩ := exists_psi_linear_upper
  obtain ⟨D₀, hD0_16, hG_low⟩ := exists_selbergSumG_FI_lower
  refine ⟨10000000 * C_psi + 10, by positivity, fun δ hδ_pos hδ_le => ?_⟩
  set C_err : ℝ := 50000 * C_d ^ 2 + 100
  have hCerr_pos : 0 < C_err := by positivity
  obtain ⟨M_req, hM_pos, hM_ge⟩ : ∃ M_req : ℝ, 0 < M_req ∧ 1000 * C_err / δ ≤ M_req :=
    ⟨1000 * C_err / δ + 1, by positivity, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨X_q, hXq_4096, hXq_200k, hXq_inv, hXq_D0, hXq_M⟩ :
      ∃ X_q : ℝ, (4096 : ℝ) ≤ X_q ∧
        Real.exp 200000 ≤ X_q ∧
        Real.exp (4 / δ) ≤ X_q ∧
        Real.exp (2000 * Real.log ((D₀ : ℝ) + 4)) ≤ X_q ∧
        Real.exp (100 * Real.log M_req) ≤ X_q := by
    let L1 := max (200000 : ℝ) (4 / δ)
    let L2 := max (2000 * Real.log ((D₀ : ℝ) + 4)) (100 * Real.log M_req)
    let L := max L1 L2
    refine ⟨max 4096 (Real.exp L),
      le_max_left _ _,
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)⟩
  refine ⟨X_q, by linarith, fun x hx => ?_⟩
  have hx4096 : (4096 : ℝ) ≤ x := hXq_4096.trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_of_exp : ∀ a : ℝ, Real.exp a ≤ x → a ≤ Real.log x := fun a ha => by
    have h := Real.log_le_log (Real.exp_pos a) ha
    rwa [Real.log_exp] at h
  have hlogx_ge200k : (200000 : ℝ) ≤ Real.log x := hlog_of_exp _ (hXq_200k.trans hx)
  have hlogx_ge_inv : 4 / δ ≤ Real.log x := hlog_of_exp _ (hXq_inv.trans hx)
  have hlogx_ge_D0 : 2000 * Real.log ((D₀ : ℝ) + 4) ≤ Real.log x := hlog_of_exp _ (hXq_D0.trans hx)
  have hlogx_ge_M : 100 * Real.log M_req ≤ Real.log x := hlog_of_exp _ (hXq_M.trans hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  set N : ℕ := ⌊x⌋₊
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊
  set V : ℕ := ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  set B : ℕ := V - 1
  set D_s : ℕ := ⌊x ^ ((1 : ℝ) / 2000)⌋₊
  have hDs_le : (D_s : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
  have hx2000_ge_D0 : (D₀ : ℝ) + 4 ≤ x ^ ((1 : ℝ) / 2000) := by
    have h1 : Real.exp (Real.log ((D₀ : ℝ) + 4)) ≤ x ^ ((1 : ℝ) / 2000) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log (by positivity)] at h1
  have hDs_big : D₀ ≤ D_s :=
    Nat.le_floor (le_trans (by linarith : (D₀ : ℝ) ≤ (D₀ : ℝ) + 4) hx2000_ge_D0)
  have hDs1 : 1 ≤ D_s := le_trans (by omega : 1 ≤ 16) (le_trans hD0_16 hDs_big)
  have hexp_lb : (1 : ℝ) / 5 ≤ (1 : ℝ) / 4 - 2 * δ := by linarith
  have hDs2_lt_A : D_s * D_s < A := by
    have hDs2_le : ((D_s * D_s : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
      push_cast
      calc (D_s : ℝ) * (D_s : ℝ) ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) :=
            mul_le_mul hDs_le hDs_le (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hgap : x ^ ((1 : ℝ) / 1000) + 2 ≤ x ^ ((1 : ℝ) / 5) := by
      have hfactor : x ^ ((1 : ℝ) / 5) = x ^ ((1 : ℝ) / 1000) * x ^ ((199 : ℝ) / 1000) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx199 : (4 : ℝ) ≤ x ^ ((199 : ℝ) / 1000) := by
        have h1 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) :=
          le_trans (le_add_of_nonneg_left (Nat.cast_nonneg D₀)) hx2000_ge_D0
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      have hx1000_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := Real.one_le_rpow hx1 (by norm_num)
      rw [hfactor]; nlinarith
    have hxA_ge : x ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 4 - 2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp_lb
    have hltA := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 - 2 * δ))
    have hltR : ((D_s * D_s : ℕ) : ℝ) < (A : ℝ) := by linarith
    exact_mod_cast hltR
  have hA_ge16 : 16 ≤ A := by
    have h16_Ds : 16 ≤ D_s * D_s := by nlinarith [hD0_16, hDs_big]
    omega
  have hA_gt_half : x ^ ((1 : ℝ) / 4 - 2 * δ) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 - 2 * δ))
    have hge16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 4 - 2 * δ) := by
      have : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge16
      exact this.trans (Nat.floor_le (by positivity))
    linarith
  have hB_le_rpow : (B : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
    have hBV : B ≤ V := Nat.sub_le V 1
    exact (by exact_mod_cast hBV : (B : ℝ) ≤ (V : ℝ)).trans (Nat.floor_le (by positivity))
  by_cases hAB : A ≤ B
  · unfold buchstabTerm
    set P_st := (Finset.Icc A B).filter Nat.Prime
    set S_D := selbergSupportFI D_s
    let lam : ℕ → ℝ := selbergLam_FI D_s
    let C_fn : ℕ → ℝ := fun q => ∑ m ∈ Finset.Icc 1 (N / q), fiCompWeight (q * m)
    have hselberg_p : ∀ p ∈ P_st,
        siftedCongSum fiCompWeight N p p ≤
        ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * C_fn (p * Nat.lcm d₁ d₂) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, _⟩
      have hp_gt_Ds : D_s < p := by nlinarith [hDs1, hDs2_lt_A]
      exact siftedCongSum_le_selberg_quad fiCompWeight_nonneg hDs1 hpr hp_gt_Ds
    have hpL_props : ∀ p ∈ P_st, ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D,
        let L := Nat.lcm d₁ d₂
        1 ≤ p * L ∧ ((p * L : ℕ) : ℝ) ≤ x ^ ((3 : ℝ) / 10) ∧
        Squarefree (p * L) ∧ Odd (p * L) ∧
        fiLocalDensity (p * L) = fiLocalDensity p * fiLocalDensity L := by
      intro p hp d₁ hd₁ d₂ hd₂
      dsimp only
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
      have hL_S := (lcm_mem_and_fiLocalDensity_eq hd₁ hd₂).1
      rcases mem_selbergSupportFI_iff.mp hL_S with ⟨hL1, hL_le, hL_odd, hL_sqf, _⟩
      have hp_ge16 : 16 ≤ p := le_trans hA_ge16 hpA
      have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
      have hL_lt_p : Nat.lcm d₁ d₂ < p := lt_of_le_of_lt hL_le (lt_of_lt_of_le hDs2_lt_A hpA)
      have hcop : Nat.Coprime p (Nat.lcm d₁ d₂) :=
        hpr.coprime_iff_not_dvd.mpr (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega)
      have hpL_pos : 1 ≤ p * Nat.lcm d₁ d₂ := Nat.mul_pos hpr.pos hL1
      have hpL_le : ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ x ^ ((3 : ℝ) / 10) := by
        push_cast
        have hpR : (p : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
          (by exact_mod_cast hpB : (p : ℝ) ≤ (B : ℝ)).trans hB_le_rpow
        have hLR : (Nat.lcm d₁ d₂ : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
          calc (Nat.lcm d₁ d₂ : ℝ) ≤ ((D_s * D_s : ℕ) : ℝ) := by exact_mod_cast hL_le
            _ = (D_s : ℝ) * (D_s : ℝ) := by push_cast; ring
            _ ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) :=
                mul_le_mul hDs_le hDs_le (Nat.cast_nonneg _) (by positivity)
            _ = x ^ ((1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
        calc (p : ℝ) * (Nat.lcm d₁ d₂ : ℝ)
            ≤ x ^ ((1 : ℝ) / 4 + δ) * x ^ ((1 : ℝ) / 1000) :=
              mul_le_mul hpR hLR (Nat.cast_nonneg _) (by positivity)
          _ = x ^ ((1 : ℝ) / 4 + δ + (1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]
          _ ≤ x ^ ((3 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      exact ⟨hpL_pos, hpL_le,
        (Nat.squarefree_mul hcop).mpr ⟨hpr.squarefree, hL_sqf⟩,
        hp_odd.mul hL_odd,
        fiLocalDensity_mul_of_coprime hcop hp_odd hL_odd⟩
    have hsplit_main_err :
        (∑ p ∈ P_st, ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * C_fn (p * Nat.lcm d₁ d₂)) ≤
        (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s) +
        ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
          |C_fn (p * Nat.lcm d₁ d₂) -
            fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x| := by
      let E_fn : ℕ → ℝ := fun d => C_fn d - fiLocalDensity d * fiMainScale x
      have hdecomp :
          (∑ p ∈ P_st, ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * C_fn (p * Nat.lcm d₁ d₂)) =
          ((∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x *
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiLocalDensity (Nat.lcm d₁ d₂))) +
          (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)) := by
        have h1 : ∀ p ∈ P_st,
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * C_fn (p * Nat.lcm d₁ d₂)) =
            fiLocalDensity p * fiMainScale x *
              (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiLocalDensity (Nat.lcm d₁ d₂)) +
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)) := by
          intro p hp
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro d₁ hd₁
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro d₂ hd₂
          have hdens := (hpL_props p hp d₁ hd₁ d₂ hd₂).2.2.2.2
          dsimp only [E_fn]
          rw [hdens]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        · simp_rw [← Finset.sum_mul]
        · trans (∑ d₁ ∈ S_D, ∑ p ∈ P_st, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂))
          · exact Finset.sum_comm
          · apply Finset.sum_congr rfl; intro _ _; exact Finset.sum_comm
      rw [hdecomp, selbergFI_quadratic_form_eq_inv hDs1]
      refine add_le_add le_rfl ?_
      apply Finset.sum_le_sum; intro d₁ hd₁
      apply Finset.sum_le_sum; intro d₂ hd₂
      calc ∑ p ∈ P_st, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)
          ≤ ∑ p ∈ P_st, |lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)| :=
            Finset.sum_le_sum (fun _ _ => le_abs_self _)
        _ ≤ ∑ p ∈ P_st, |E_fn (p * Nat.lcm d₁ d₂)| := by
            apply Finset.sum_le_sum; intro p _
            rw [abs_mul, abs_mul]
            have h1 : |lam d₁| ≤ 1 := abs_selbergLam_FI_le_one hDs1 hd₁
            have h2 : |lam d₂| ≤ 1 := abs_selbergLam_FI_le_one hDs1 hd₂
            have h12 : |lam d₁| * |lam d₂| ≤ 1 := by
              calc |lam d₁| * |lam d₂| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            simpa using mul_le_mul_of_nonneg_right h12 (abs_nonneg (E_fn (p * Nat.lcm d₁ d₂)))
    -- Main term bound (identical to Section 2)
    have hinv_sum : ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ) ≤ 50 * C_psi * δ := by
      have h1 := sum_primes_Icc_inv_le (by omega : 2 ≤ A) hAB (by linarith) hpsi
      have hlogB : Real.log (B : ℝ) ≤ ((1 : ℝ) / 4 + δ) * Real.log x := by
        have h := Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < A) hAB)) hB_le_rpow
        rwa [Real.log_rpow hx_pos] at h
      have hlogA : ((1 : ℝ) / 4 - 2 * δ) * Real.log x - Real.log 2 ≤ Real.log (A : ℝ) := by
        have h := Real.log_le_log (by positivity) hA_gt_half
        rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
          Real.log_rpow hx_pos] at h
        exact h
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlogA_lb : (1 / 10 : ℝ) * Real.log x ≤ Real.log (A : ℝ) := by
        nlinarith [hexp_lb, hlogx_ge200k]
      have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
      have hnum_ub : 1 + Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 5 * δ * Real.log x := by
        have h2_le : (2 : ℝ) ≤ 2 * δ * Real.log x := by
          have := (div_le_iff₀ hδ_pos).mp hlogx_ge_inv; linarith
        linarith
      calc ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ)
          ≤ C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) := h1
        _ ≤ C_psi * (5 * δ * Real.log x) / ((1 / 10 : ℝ) * Real.log x) := by
            have hmul_num : C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) ≤
                C_psi * (5 * δ * Real.log x) :=
              mul_le_mul_of_nonneg_left hnum_ub (by linarith)
            exact (div_le_div_of_nonneg_right hmul_num hlogA_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_lb)
        _ = 50 * C_psi * δ := by field_simp [hlogx_pos.ne']; ring
    have hdens_sum : ∑ p ∈ P_st, fiLocalDensity p ≤ 100 * C_psi * δ := by
      calc ∑ p ∈ P_st, fiLocalDensity p
          ≤ ∑ p ∈ P_st, 2 * ((1 : ℝ) / (p : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
            have hp_ge16 : 16 ≤ p := le_trans hA_ge16 (Finset.mem_Icc.mp hpI).1
            have hle := fiLocalDensity_odd_prime_le hpr (hpr.odd_of_ne_two (by omega))
            exact hle.trans (le_of_eq (by ring))
        _ = 2 * ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (50 * C_psi * δ) := mul_le_mul_of_nonneg_left hinv_sum (by norm_num)
        _ = 100 * C_psi * δ := by ring
    have hG_lb : (1 / 64000 : ℝ) * Real.log x ≤ selbergSumG_FI D_s := by
      have hG1 := hG_low D_s hDs_big
      have hDs_gt_half : x ^ ((1 : ℝ) / 2000) / 2 ≤ (D_s : ℝ) := by
        have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2000))
        have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) :=
          le_trans (by have : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀; linarith) hx2000_ge_D0
        linarith
      have hlogDs : (1 / 4000 : ℝ) * Real.log x ≤ Real.log (D_s : ℝ) := by
        have hl := Real.log_le_log (by positivity) hDs_gt_half
        rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
          Real.log_rpow hx_pos] at hl
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith
      linarith
    have hinvG : 1 / selbergSumG_FI D_s ≤ 64000 / Real.log x :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hG_lb |> fun h => by
        have heq : (1 : ℝ) / ((1 / 64000 : ℝ) * Real.log x) = 64000 / Real.log x := by
          field_simp [hlogx_pos.ne']
        rwa [heq] at h
    have hms_le : fiMainScale x ≤ x ^ ((3 : ℝ) / 4) := by
      unfold fiMainScale
      have hI : fiIntegral ≤ 1 := fiIntegral_le_one
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hcoeff : 4 / Real.pi ^ 2 * fiIntegral ≤ 1 := by
        have h4 : 4 / Real.pi ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
        nlinarith [fiIntegral_pos]
      have hx34 : 0 ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hx_pos.le _
      nlinarith
    have hmain_term_le :
        (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s) ≤
        (10000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hms_nn : 0 ≤ fiMainScale x := (fiMainScale_pos hx1).le
      calc (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s)
          ≤ (100 * C_psi * δ) * x ^ ((3 : ℝ) / 4) * (64000 / Real.log x) := by
            have hm1 := mul_le_mul hdens_sum hms_le hms_nn (by positivity)
            exact mul_le_mul hm1 hinvG (div_nonneg zero_le_one (selbergSumG_FI_pos hDs1).le) (by positivity)
        _ = (6400000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
        _ ≤ (10000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
            have : 0 ≤ C_psi * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by positivity
            linarith
    -- Error term bound via `abs_sum_fiCompWeight_dvd_sub_main_le`
    have herr_term_le :
        (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
          |C_fn (p * Nat.lcm d₁ d₂) -
            fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) ≤
        10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hlog_100 : Real.log x + 1 ≤ 200 * x ^ ((1 : ℝ) / 100) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 100))
        rw [Real.log_rpow hx_pos] at h
        have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := Real.one_le_rpow hx1 (by norm_num)
        linarith
      have hpt : ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D, ∀ p ∈ P_st,
          |C_fn (p * Nat.lcm d₁ d₂) -
            fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x| ≤
          C_err * x ^ ((3 : ℝ) / 10) := by
        intro d₁ hd₁ d₂ hd₂ p hp
        set q := p * Nat.lcm d₁ d₂
        rcases hpL_props p hp d₁ hd₁ d₂ hd₂ with ⟨hq1, hq_le, hq_sqf, hq_odd, _⟩
        have hb := abs_sum_fiCompWeight_dvd_sub_main_le hx1 hq1 hq_odd hq_sqf
        have hrho_le : (rho q : ℝ) ≤ (q.divisors.card : ℝ) := by
          exact_mod_cast rho_le_divisors_card_sqf hq_sqf
        have hdiv_q : (q.divisors.card : ℝ) ≤ C_d * x ^ ((1 : ℝ) / 200) := by
          have h1 := hdiv q hq1
          have hq_le_x : (q : ℝ) ≤ x :=
            hq_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 : ℝ) / 10 ≤ 1)).trans
              (le_of_eq (Real.rpow_one x)))
          have h2 : (q : ℝ) ^ ((1 : ℝ) / 200) ≤ x ^ ((1 : ℝ) / 200) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le_x (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd_pos.le)
        have hprod_le : (rho q : ℝ) * (q.divisors.card : ℝ) ≤ C_d ^ 2 * x ^ ((1 : ℝ) / 100) := by
          have hsq : (q.divisors.card : ℝ) * (q.divisors.card : ℝ) ≤
              (C_d * x ^ ((1 : ℝ) / 200)) * (C_d * x ^ ((1 : ℝ) / 200)) :=
            mul_le_mul hdiv_q hdiv_q (Nat.cast_nonneg _) (by positivity)
          have hr : (rho q : ℝ) * (q.divisors.card : ℝ) ≤
              (q.divisors.card : ℝ) * (q.divisors.card : ℝ) :=
            mul_le_mul_of_nonneg_right hrho_le (Nat.cast_nonneg _)
          have hpow : (C_d * x ^ ((1 : ℝ) / 200)) * (C_d * x ^ ((1 : ℝ) / 200)) =
              C_d ^ 2 * x ^ ((1 : ℝ) / 100) := by
            calc (C_d * x ^ ((1 : ℝ) / 200)) * (C_d * x ^ ((1 : ℝ) / 200))
                = C_d ^ 2 * (x ^ ((1 : ℝ) / 200) * x ^ ((1 : ℝ) / 200)) := by ring
              _ = C_d ^ 2 * x ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hx_pos]; norm_num
          linarith
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg q)]
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          nlinarith
        have hdiv_sqrt : (rho q : ℝ) * (q.divisors.card : ℝ) / Real.sqrt (q : ℝ) ≤
            C_d ^ 2 * x ^ ((1 : ℝ) / 100) :=
          (div_le_self (by positivity) hsqrt_ge1).trans hprod_le
        have ht1 : 36 * ((rho q : ℝ) * (q.divisors.card : ℝ) / Real.sqrt (q : ℝ)) *
              x ^ ((1 : ℝ) / 4) * (Real.log x + 1) ≤
            7200 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) := by
          calc 36 * ((rho q : ℝ) * (q.divisors.card : ℝ) / Real.sqrt (q : ℝ)) *
                x ^ ((1 : ℝ) / 4) * (Real.log x + 1)
              ≤ 36 * (C_d ^ 2 * x ^ ((1 : ℝ) / 100)) * x ^ ((1 : ℝ) / 4) * (200 * x ^ ((1 : ℝ) / 100)) := by
                have hm1 : 36 * ((rho q : ℝ) * (q.divisors.card : ℝ) / Real.sqrt (q : ℝ)) ≤
                    36 * (C_d ^ 2 * x ^ ((1 : ℝ) / 100)) :=
                  mul_le_mul_of_nonneg_left hdiv_sqrt (by norm_num)
                have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 4))
                exact mul_le_mul hm2 hlog_100 (by linarith) (by positivity)
            _ = 7200 * C_d ^ 2 * (x ^ ((1 : ℝ) / 100) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 100)) := by ring
            _ = 7200 * C_d ^ 2 * x ^ ((27 : ℝ) / 100) := by
                congr 1; rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
            _ ≤ 7200 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
        have ht2 : 10 * (rho q : ℝ) * (q.divisors.card : ℝ) ≤ 10 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) := by
          have h1 : x ^ ((1 : ℝ) / 100) ≤ x ^ ((3 : ℝ) / 10) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          calc 10 * (rho q : ℝ) * (q.divisors.card : ℝ)
              = 10 * ((rho q : ℝ) * (q.divisors.card : ℝ)) := by ring
            _ ≤ 10 * (C_d ^ 2 * x ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
            _ ≤ 10 * (C_d ^ 2 * x ^ ((3 : ℝ) / 10)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg C_d)) (by norm_num)
            _ = 10 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) := by ring
        have ht3 : (4 : ℝ) ≤ 4 * x ^ ((3 : ℝ) / 10) := by
          have := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 3 / 10); linarith
        have htot_pt : 7200 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) +
            10 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) + 4 * x ^ ((3 : ℝ) / 10) ≤
            C_err * x ^ ((3 : ℝ) / 10) := by
          dsimp only [C_err]
          have : 0 ≤ C_d ^ 2 * x ^ ((3 : ℝ) / 10) := by positivity
          have : 0 ≤ x ^ ((3 : ℝ) / 10) := by positivity
          linarith
        dsimp only [C_fn]
        linarith [hb, ht1, ht2, ht3, htot_pt]
      have hcard_SD : (S_D.card : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := by
        have hsub : S_D ⊆ Finset.Icc 1 D_s := fun d hd =>
          Finset.mem_Icc.mpr ⟨(mem_selbergSupportFI_iff.mp hd).1, (mem_selbergSupportFI_iff.mp hd).2.1⟩
        have hc : S_D.card ≤ D_s := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        exact (by exact_mod_cast hc : (S_D.card : ℝ) ≤ (D_s : ℝ)).trans hDs_le
      have hcard_P : (P_st.card : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
        have hsub : P_st ⊆ Finset.Icc 1 B := fun p hp => by
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hpA, hpB⟩
          exact Finset.mem_Icc.mpr ⟨by omega, hpB⟩
        have hc : P_st.card ≤ B := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        exact (by exact_mod_cast hc : (P_st.card : ℝ) ≤ (B : ℝ)).trans hB_le_rpow
      have htot_7 :
          (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
            |C_fn (p * Nat.lcm d₁ d₂) -
              fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) ≤
          C_err * x ^ ((7 : ℝ) / 10) := by
        calc (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
                |C_fn (p * Nat.lcm d₁ d₂) -
                  fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|)
            ≤ ∑ _d₁ ∈ S_D, ∑ _d₂ ∈ S_D, ∑ _p ∈ P_st, (C_err * x ^ ((3 : ℝ) / 10)) :=
              Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ =>
                Finset.sum_le_sum (fun p hp => hpt d₁ hd₁ d₂ hd₂ p hp)))
          _ = (S_D.card : ℝ) * (S_D.card : ℝ) * (P_st.card : ℝ) * (C_err * x ^ ((3 : ℝ) / 10)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 4 + δ) *
                (C_err * x ^ ((3 : ℝ) / 10)) := by
              have hm1 := mul_le_mul hcard_SD hcard_SD (Nat.cast_nonneg _) (by positivity)
              have hm2 := mul_le_mul hm1 hcard_P (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hm2 (by positivity)
          _ = C_err * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) *
                x ^ ((1 : ℝ) / 4 + δ) * x ^ ((3 : ℝ) / 10)) := by ring
          _ = C_err * x ^ ((1 : ℝ) / 2000 + (1 : ℝ) / 2000 + ((1 : ℝ) / 4 + δ) + (3 : ℝ) / 10) := by
              congr 1; rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          _ ≤ C_err * x ^ ((7 : ℝ) / 10) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hCerr_pos.le
      have hx100_ge : 1000 * C_err / δ ≤ x ^ ((1 : ℝ) / 100) := by
        have h1 : Real.exp (Real.log M_req) ≤ x ^ ((1 : ℝ) / 100) := by
          rw [Real.rpow_def_of_pos hx_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_log hM_pos] at h1
        exact hM_ge.trans h1
      have hcoeff : 1000 * C_err ≤ δ * x ^ ((1 : ℝ) / 100) := by
        have := (div_le_iff₀ hδ_pos).mp hx100_ge; linarith
      have hlog_le : Real.log x ≤ 200 * x ^ ((1 : ℝ) / 100) := by linarith
      rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
      have hx_prod : x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 100) * x ^ ((1 : ℝ) / 100) ≤
          x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hnn_term : 0 ≤ δ * x ^ ((3 : ℝ) / 4) := by positivity
      calc (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
              |C_fn (p * Nat.lcm d₁ d₂) -
                fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) * Real.log x
          ≤ (C_err * x ^ ((7 : ℝ) / 10)) * (200 * x ^ ((1 : ℝ) / 100)) :=
            mul_le_mul htot_7 hlog_le hlogx_pos.le (by positivity)
        _ ≤ (1000 * C_err) * (x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 100)) := by
            have hnn : 0 ≤ C_err * (x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 100)) := by positivity
            linarith
        _ ≤ (δ * x ^ ((1 : ℝ) / 100)) * (x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = δ * (x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 100) * x ^ ((1 : ℝ) / 100)) := by ring
        _ ≤ δ * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hx_prod hδ_pos.le
        _ ≤ 10 * δ * x ^ ((3 : ℝ) / 4) := by linarith
    have hsum_sel := Finset.sum_le_sum hselberg_p
    have htot := hsum_sel.trans (hsplit_main_err.trans (add_le_add hmain_term_le herr_term_le))
    have hrew : (10000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) +
        10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) =
        (10000000 * C_psi + 10) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
    rwa [hrew] at htot
  · unfold buchstabTerm
    have hemp : (Finset.Icc A B).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
