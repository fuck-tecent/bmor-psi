import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SingularSeries
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SingularIntegral
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5MajorArcs1

/-!
# Major Arcs Lower Bound for `Cyc5`

Exports:
* `measurableSet_majorUnion`: measurability of the 4D major-arc union `majorUnion Q δ`
* `major_arcs_lower_bound`: unconditional lower bound `c_maj * N^2` on the real part
  of the 4D major-arc integral assuming `BoxSiegelWalfiszProp`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory intervalIntegral
open scoped Classical

/-- Measurability of the 4D major-arc union `majorUnion Q δ`. -/
theorem measurableSet_majorUnion (Q : ℕ) (δ : ℝ) :
    MeasurableSet (majorUnion Q δ) := by
  unfold majorUnion
  refine MeasurableSet.biUnion (Set.to_countable _) fun q _ => ?_
  refine MeasurableSet.biUnion (Set.to_countable _) fun a _ => ?_
  exact maj_measurableSet_majorArc q a.1 a.2.1 a.2.2.1 a.2.2.2 δ


/-- Pure real arithmetic bound for the phase oscillation inside each sub-box. -/
lemma maj_phase_osc_aux {Q N4 L M logN : ℝ}
    (hQ_nn : 0 ≤ Q) (hN4_pos : 0 < N4) (hL_nn : 0 ≤ L) (hM_pos : 0 < M)
    (hlog_pos : 0 < logN)
    (hL_le : L ≤ N4) (hQ_le : Q ≤ logN ^ 120)
    (hM_ge : logN ^ 1300 ≤ M) (hN4_ge : logN ^ 1300 ≤ N4) :
    8 * Real.pi * ((Q / N4) * (L / M + 1)) ≤ 60 / logN ^ 1180 := by
  have hpow1300 : logN ^ 120 / logN ^ 1300 = 1 / logN ^ 1180 := by
    have hpow : logN ^ 1300 = logN ^ 120 * logN ^ 1180 := by rw [← pow_add]
    rw [hpow]; field_simp [hlog_pos.ne']
  have h1 : (Q / N4) * (L / M) ≤ 1 / logN ^ 1180 := by
    have hstep1 : (Q / N4) * (L / M) ≤ Q / M := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hN4_pos hM_pos) hM_pos]
      calc Q * L * M = (Q * M) * L := by ring
        _ ≤ (Q * M) * N4 := mul_le_mul_of_nonneg_left hL_le (mul_nonneg hQ_nn hM_pos.le)
        _ = Q * (N4 * M) := by ring
    have hstep2 : Q / M ≤ logN ^ 120 / logN ^ 1300 :=
      div_le_div₀ (by positivity) hQ_le (by positivity) hM_ge
    linarith [hstep1, hstep2, hpow1300]
  have h2 : Q / N4 ≤ 1 / logN ^ 1180 := by
    have hstep2 : Q / N4 ≤ logN ^ 120 / logN ^ 1300 :=
      div_le_div₀ (by positivity) hQ_le (by positivity) hN4_ge
    linarith [hstep2, hpow1300]
  have hsum : (Q / N4) * (L / M + 1) ≤ 2 / logN ^ 1180 := by
    calc (Q / N4) * (L / M + 1) = (Q / N4) * (L / M) + Q / N4 := by ring
      _ ≤ 1 / logN ^ 1180 + 1 / logN ^ 1180 := add_le_add h1 h2
      _ = 2 / logN ^ 1180 := by ring
  have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
  have hnn : 0 ≤ (Q / N4) * (L / M + 1) := by positivity
  calc 8 * Real.pi * ((Q / N4) * (L / M + 1))
      ≤ 8 * 3.15 * ((Q / N4) * (L / M + 1)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hnn
    _ ≤ 8 * 3.15 * (2 / logN ^ 1180) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 50.4 / logN ^ 1180 := by ring
    _ ≤ 60 / logN ^ 1180 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Pure real arithmetic bound for the total Siegel-Walfisz error across `M^4` sub-boxes. -/
lemma maj_SW_total_aux {M q C_SW N logN : ℝ}
    (hM_nn : 0 ≤ M) (hq_nn : 0 ≤ q) (hCSW_nn : 0 ≤ C_SW) (hN_nn : 0 ≤ N)
    (hlog_gt1 : 1 < logN)
    (hM_le : M ≤ 2 * logN ^ 1300) (hq_le : q ≤ logN ^ 120) :
    M ^ 4 * (q ^ 4 * (C_SW * N / logN ^ 7000)) ≤ 16 * C_SW * N / logN ^ 1179 := by
  have hlog_pos : 0 < logN := by linarith
  have hM4 : M ^ 4 ≤ 16 * logN ^ 5200 := by
    calc M ^ 4 ≤ (2 * logN ^ 1300) ^ 4 := pow_le_pow_left₀ hM_nn hM_le 4
      _ = 16 * logN ^ 5200 := by ring
  have hq4 : q ^ 4 ≤ logN ^ 480 := by
    calc q ^ 4 ≤ (logN ^ 120) ^ 4 := pow_le_pow_left₀ hq_nn hq_le 4
      _ = logN ^ 480 := by ring
  have hpow_le : logN ^ 1179 * (logN ^ 5200 * logN ^ 480) ≤ logN ^ 7000 := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hlog_gt1.le (by decide)
  calc M ^ 4 * (q ^ 4 * (C_SW * N / logN ^ 7000))
      ≤ (16 * logN ^ 5200) * (logN ^ 480 * (C_SW * N / logN ^ 7000)) :=
        mul_le_mul hM4 (mul_le_mul_of_nonneg_right hq4 (by positivity))
          (by positivity) (by positivity)
    _ = (16 * C_SW * N) * ((logN ^ 5200 * logN ^ 480) / logN ^ 7000) := by ring
    _ ≤ (16 * C_SW * N) * (1 / logN ^ 1179) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        exact hpow_le
    _ = 16 * C_SW * N / logN ^ 1179 := by ring

/-- Pointwise major-arc approximation of `primeExpSum` using `BoxSiegelWalfiszProp`
and the `M^4` sub-box partition. -/
lemma maj_pointwise_approx {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    {C_SW : ℝ} (hCSW_pos : 0 < C_SW)
    (hSW_z : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 : ℤ),
      rectBox4 a0 b0 a1 b1 a2 b2 a3 b3 ⊆ primeBox z →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ 120 →
        ∀ (r : Cyc5), IsCoprime r (q : Cyc5) →
          |(∑ x ∈ (rectBox4 a0 b0 a1 b1 a2 b2 a3 b3).filter
              (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
            ((rectBox4 a0 b0 a1 b1 a2 b2 a3 b3).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))| ≤
            C_SW * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 7000)
    (hlog_ge : (Real.log (cyc5Norm z : ℝ)) ^ 1300 ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ))
    (hncop_le : 2 * 10 ^ 6 * (Real.log (cyc5Norm z : ℝ)) ^ 480 *
        (Real.log (cyc5Norm z : ℝ) + 2) ^ 2 ≤
      (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 1179)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ circleQ z)
    {a0 a1 a2 a3 : ℕ} {β0 β1 β2 β3 : ℝ}
    (hβ0 : |β0| ≤ circleDelta z) (hβ1 : |β1| ≤ circleDelta z)
    (hβ2 : |β2| ≤ circleDelta z) (hβ3 : |β3| ≤ circleDelta z) :
    ‖primeExpSum z ((a0 : ℝ) / q + β0) ((a1 : ℝ) / q + β1)
        ((a2 : ℝ) / q + β2) ((a3 : ℝ) / q + β3) -
      (1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) *
        sing_localGaussSum q a0 a1 a2 a3 * sing_boxKernel z β0 β1 β2 β3‖ ≤
      (60 * (1 + 1 / cyc5Rho) + 16 * C_SW + 1) *
        (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 1179 := by
  have hrho : 0 < cyc5Rho := cyc5Rho_pos
  set N := cyc5Norm z
  set L := 2 * boxHalfWidth z + 1
  set M := ⌊(Real.log (N : ℝ)) ^ 1300⌋₊ + 1
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hL1 : 1 ≤ L := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_gt1 : (1 : ℝ) < Real.log (N : ℝ) := by
    have : Real.exp 1 < (N : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hN8 : (10 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hq_le_log : (q : ℝ) ≤ (Real.log (N : ℝ)) ^ 120 :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (by positivity))
  have hQ_le_log : (circleQ z : ℝ) ≤ (Real.log (N : ℝ)) ^ 120 := Nat.floor_le (by positivity)
  have hM_ge : (Real.log (N : ℝ)) ^ 1300 ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 1300)
    exact_mod_cast this.le
  have hM_le : (M : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 1300 := by
    have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 1300 := one_le_pow₀ hlog_gt1.le
    have hfl : (⌊(Real.log (N : ℝ)) ^ 1300⌋₊ : ℝ) ≤ (Real.log (N : ℝ)) ^ 1300 :=
      Nat.floor_le (by positivity)
    change ((⌊(Real.log (N : ℝ)) ^ 1300⌋₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast; linarith
  -- Partition primeBox z into M^4 disjoint rectBox4 sub-boxes
  let c := boxCenter z
  let H : ℤ := (boxHalfWidth z : ℤ)
  let lo : ℤ → ℕ → ℤ := fun ci j => (ci - H) + ((j * L / M : ℕ) : ℤ)
  let hi : ℤ → ℕ → ℤ := fun ci j => (ci - H) + (((j + 1) * L / M : ℕ) : ℤ) - 1
  let Jset := ((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M) ×ˢ Finset.range M
  let B : (((ℕ × ℕ) × ℕ) × ℕ) → Finset Cyc5 := fun J =>
    rectBox4 (lo c.c0 J.1.1.1) (hi c.c0 J.1.1.1)
             (lo c.c1 J.1.1.2) (hi c.c1 J.1.1.2)
             (lo c.c2 J.1.2)   (hi c.c2 J.1.2)
             (lo c.c3 J.2)     (hi c.c3 J.2)
  let xJ : (((ℕ × ℕ) × ℕ) × ℕ) → Cyc5 := fun J =>
    ⟨lo c.c0 J.1.1.1, lo c.c1 J.1.1.2, lo c.c2 J.1.2, lo c.c3 J.2⟩
  have hp0 := maj_partition_1D (c.c0 - H) L M hL1 hM1
  have hp1 := maj_partition_1D (c.c1 - H) L M hL1 hM1
  have hp2 := maj_partition_1D (c.c2 - H) L M hL1 hM1
  have hp3 := maj_partition_1D (c.c3 - H) L M hL1 hM1
  have hIcc_eq : ∀ ci : ℤ, ci - H + (L : ℤ) - 1 = ci + H := fun ci => by omega
  have hB_union : Jset.biUnion B = primeBox z := by
    ext x
    simp only [Finset.mem_biUnion, Jset, Finset.mem_product, Finset.mem_range, B, mem_rectBox4,
      mem_primeBox]
    have hmem_coord : ∀ (ci xi : ℤ),
        (∃ j < M, lo ci j ≤ xi ∧ xi ≤ hi ci j) ↔ ci - H ≤ xi ∧ xi ≤ ci + H := by
      intro ci xi
      have hp := (maj_partition_1D (ci - H) L M hL1 hM1).1
      have hiff : xi ∈ (Finset.range M).biUnion (fun j => Finset.Icc (lo ci j) (hi ci j)) ↔
          xi ∈ Finset.Icc (ci - H) (ci + H) := by
        rw [hp, hIcc_eq]
      simpa only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc] using hiff
    constructor
    · rintro ⟨⟨⟨⟨j0, j1⟩, j2⟩, j3⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hb0, hb0', hb1, hb1', hb2, hb2', hb3, hb3'⟩
      have c0' := (hmem_coord c.c0 x.c0).mp ⟨j0, h0, hb0, hb0'⟩
      have c1' := (hmem_coord c.c1 x.c1).mp ⟨j1, h1, hb1, hb1'⟩
      have c2' := (hmem_coord c.c2 x.c2).mp ⟨j2, h2, hb2, hb2'⟩
      have c3' := (hmem_coord c.c3 x.c3).mp ⟨j3, h3, hb3, hb3'⟩
      exact ⟨c0'.1, c0'.2, c1'.1, c1'.2, c2'.1, c2'.2, c3'.1, c3'.2⟩
    · rintro ⟨h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩
      obtain ⟨j0, hj0, hb0⟩ := (hmem_coord c.c0 x.c0).mpr ⟨h0l, h0u⟩
      obtain ⟨j1, hj1, hb1⟩ := (hmem_coord c.c1 x.c1).mpr ⟨h1l, h1u⟩
      obtain ⟨j2, hj2, hb2⟩ := (hmem_coord c.c2 x.c2).mpr ⟨h2l, h2u⟩
      obtain ⟨j3, hj3, hb3⟩ := (hmem_coord c.c3 x.c3).mpr ⟨h3l, h3u⟩
      exact ⟨(((j0, j1), j2), j3), ⟨⟨⟨hj0, hj1⟩, hj2⟩, hj3⟩,
        hb0.1, hb0.2, hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2⟩
  have hB_disj : Set.PairwiseDisjoint (Jset : Set (((ℕ × ℕ) × ℕ) × ℕ)) B := by
    intro J1 _ J2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_rectBox4] at hx1 hx2
    apply hne
    have heq_coord : ∀ (ci : ℤ) (j1 j2 : ℕ) (xi : ℤ),
        lo ci j1 ≤ xi → xi ≤ hi ci j1 → lo ci j2 ≤ xi → xi ≤ hi ci j2 → j1 = j2 := by
      intro ci j1 j2 xi a1 b1 a2 b2
      by_contra hjne
      have hd := (maj_partition_1D (ci - H) L M hL1 hM1).2.1 hjne
      exact Finset.disjoint_left.mp hd (Finset.mem_Icc.mpr ⟨a1, b1⟩) (Finset.mem_Icc.mpr ⟨a2, b2⟩)
    have h0 := heq_coord c.c0 J1.1.1.1 J2.1.1.1 x.c0 hx1.1 hx1.2.1 hx2.1 hx2.2.1
    have h1 := heq_coord c.c1 J1.1.1.2 J2.1.1.2 x.c1 hx1.2.2.1 hx1.2.2.2.1 hx2.2.2.1 hx2.2.2.2.1
    have h2 := heq_coord c.c2 J1.1.2 J2.1.2 x.c2 hx1.2.2.2.2.1 hx1.2.2.2.2.2.1 hx2.2.2.2.2.1 hx2.2.2.2.2.2.1
    have h3 := heq_coord c.c3 J1.2 J2.2 x.c3 hx1.2.2.2.2.2.2.1 hx1.2.2.2.2.2.2.2 hx2.2.2.2.2.2.2.1 hx2.2.2.2.2.2.2.2
    rcases J1 with ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩; rcases J2 with ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩
    simp only at h0 h1 h2 h3; rw [h0, h1, h2, h3]
  have hB_sub : ∀ J ∈ Jset, B J ⊆ primeBox z := fun J hJ => by
    rw [← hB_union]; exact Finset.subset_biUnion_of_mem B hJ
  -- Phase oscillation bound inside every B J
  have hL_le_N4 : (L : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hr4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hr_ge : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (100 : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by rw [hr4]; exact_mod_cast hN
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h1
    have hH_le : (boxHalfWidth z : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 40 := Nat.floor_le (by positivity)
    change ((2 * boxHalfWidth z + 1 : ℕ) : ℝ) ≤ _
    push_cast; linarith
  have hphase_osc : ∀ J ∈ Jset, ∀ x ∈ B J,
      ‖e4 β0 β1 β2 β3 x - e4 β0 β1 β2 β3 (xJ J)‖ ≤ 60 / (Real.log (N : ℝ)) ^ 1180 := by
    intro J hJ x hx
    simp only [Jset, Finset.mem_product, Finset.mem_range] at hJ
    rw [mem_rectBox4] at hx
    have h0 := hp0.2.2 J.1.1.1 hJ.1.1.1 x.c0 (Finset.mem_Icc.mpr ⟨hx.1, hx.2.1⟩)
    have h1 := hp1.2.2 J.1.1.2 hJ.1.1.2 x.c1 (Finset.mem_Icc.mpr ⟨hx.2.2.1, hx.2.2.2.1⟩)
    have h2 := hp2.2.2 J.1.2 hJ.1.2 x.c2 (Finset.mem_Icc.mpr ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩)
    have h3 := hp3.2.2 J.2 hJ.2 x.c3 (Finset.mem_Icc.mpr ⟨hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2⟩)
    have hd_abs : ∀ d : ℤ, 0 ≤ d → d ≤ ((L / M + 1 : ℕ) : ℤ) →
        |(d : ℝ)| ≤ (L : ℝ) / (M : ℝ) + 1 := by
      intro d hd0 hd1
      rw [abs_of_nonneg (by exact_mod_cast hd0)]
      have hdiv : ((L / M : ℕ) : ℝ) ≤ (L : ℝ) / (M : ℝ) := Nat.cast_div_le
      have hd1' : d ≤ ((L / M : ℕ) : ℤ) + 1 := by omega
      have hcast : (d : ℝ) ≤ ((((L / M : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast hd1'
      have hd1R : (d : ℝ) ≤ ((L / M : ℕ) : ℝ) + 1 := by
        simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hcast
      linarith
    have hδ_nn : 0 ≤ circleDelta z := by unfold circleDelta; positivity
    have hosc_sum :
        |β0| * |((x.c0 - (xJ J).c0 : ℤ) : ℝ)| + |β1| * |((x.c1 - (xJ J).c1 : ℤ) : ℝ)| +
        |β2| * |((x.c2 - (xJ J).c2 : ℤ) : ℝ)| + |β3| * |((x.c3 - (xJ J).c3 : ℤ) : ℝ)| ≤
        4 * circleDelta z * ((L : ℝ) / (M : ℝ) + 1) := by
      have ha0 := hd_abs _ h0.1 h0.2
      have ha1 := hd_abs _ h1.1 h1.2
      have ha2 := hd_abs _ h2.1 h2.2
      have ha3 := hd_abs _ h3.1 h3.2
      have hb0 := mul_le_mul hβ0 ha0 (abs_nonneg _) hδ_nn
      have hb1 := mul_le_mul hβ1 ha1 (abs_nonneg _) hδ_nn
      have hb2 := mul_le_mul hβ2 ha2 (abs_nonneg _) hδ_nn
      have hb3 := mul_le_mul hβ3 ha3 (abs_nonneg _) hδ_nn
      linarith
    calc ‖e4 β0 β1 β2 β3 x - e4 β0 β1 β2 β3 (xJ J)‖
        ≤ 2 * Real.pi * (4 * circleDelta z * ((L : ℝ) / (M : ℝ) + 1)) :=
          (maj_norm_e4_sub_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hosc_sum (by positivity))
      _ = 8 * Real.pi * (circleDelta z * ((L : ℝ) / (M : ℝ) + 1)) := by ring
      _ ≤ 60 / (Real.log (N : ℝ)) ^ 1180 := by
          unfold circleDelta
          exact maj_phase_osc_aux (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hNpos _)
            (Nat.cast_nonneg _) hM_pos hlog_pos hL_le_N4 hQ_le_log hM_ge hlog_ge
  -- Now split primeExpSum and main term over J ∈ Jset and compare!
  let coeff : ℂ := (1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) * sing_localGaussSum q a0 a1 a2 a3
  have hnorm_coeff : ‖coeff‖ ≤ 1 / cyc5Rho := by
    simp only [coeff, norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg cyc5Rho_pos.le, Complex.norm_natCast]
    have htot_pos : (0 : ℝ) < (cTotientNat q : ℝ) := by exact_mod_cast cTotientNat_pos hq1
    calc 1 / (cyc5Rho * (cTotientNat q : ℝ)) * ‖sing_localGaussSum q a0 a1 a2 a3‖
        ≤ 1 / (cyc5Rho * (cTotientNat q : ℝ)) * (cTotientNat q : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_sing_localGaussSum_le q a0 a1 a2 a3) (by positivity)
      _ = 1 / cyc5Rho := by field_simp [cyc5Rho_pos.ne', htot_pos.ne']
  -- Re-express primeExpSum and coeff * sing_boxKernel as sums over J ∈ Jset
  have hS_split : primeExpSum z ((a0 : ℝ) / q + β0) ((a1 : ℝ) / q + β1)
        ((a2 : ℝ) / q + β2) ((a3 : ℝ) / q + β3) =
      ∑ J ∈ Jset, ∑ x ∈ B J,
        (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x *
          e4 β0 β1 β2 β3 x := by
    unfold primeExpSum
    rw [← hB_union, Finset.sum_biUnion hB_disj]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun x _ => ?_
    have he4 : e4 ((a0 : ℝ) / q + β0) ((a1 : ℝ) / q + β1)
          ((a2 : ℝ) / q + β2) ((a3 : ℝ) / q + β3) x =
        e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x * e4 β0 β1 β2 β3 x := by
      unfold e4; rw [← e1_add]; congr 1; ring
    rw [he4]; ring
  have hM_split : coeff * sing_boxKernel z β0 β1 β2 β3 =
      ∑ J ∈ Jset, ∑ x ∈ B J, coeff * e4 β0 β1 β2 β3 x := by
    unfold sing_boxKernel
    rw [← hB_union, Finset.sum_biUnion hB_disj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.mul_sum _ _ _
  -- Frozen sums with e4 β x replaced by e4 β (xJ J)
  let S_froz := ∑ J ∈ Jset, e4 β0 β1 β2 β3 (xJ J) *
    ∑ x ∈ B J, (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x
  let M_froz := ∑ J ∈ Jset, e4 β0 β1 β2 β3 (xJ J) * (coeff * ((B J).card : ℂ))
  -- 1. Bound ‖S - S_froz‖ ≤ 60 * N / (log N)^1179
  have herr_S : ‖primeExpSum z ((a0 : ℝ) / q + β0) ((a1 : ℝ) / q + β1)
      ((a2 : ℝ) / q + β2) ((a3 : ℝ) / q + β3) - S_froz‖ ≤
      60 * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
    rw [hS_split]
    simp only [S_froz, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ J ∈ Jset, ∑ x ∈ B J,
            ((cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x *
              e4 β0 β1 β2 β3 x -
             e4 β0 β1 β2 β3 (xJ J) *
              ((cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x))‖
        ≤ ∑ J ∈ Jset, ∑ x ∈ B J,
            ‖(cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x *
              (e4 β0 β1 β2 β3 x - e4 β0 β1 β2 β3 (xJ J))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => le_of_eq ?_)
          congr 1; ring
      _ ≤ ∑ J ∈ Jset, ∑ x ∈ B J, Real.log (N : ℝ) * (60 / (Real.log (N : ℝ)) ^ 1180) := by
          refine Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun x hx => ?_
          rw [norm_mul, norm_mul, norm_e4, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (cLambda_nonneg x)]
          have hxbox : x ∈ primeBox z := hB_sub J hJ hx
          have hlam : cLambda x ≤ Real.log (N : ℝ) :=
            (cLambda_le_log_cyc5Norm x).trans
              (Real.log_le_log (by exact_mod_cast cyc5Norm_pos (ne_zero_of_mem_primeBox hz hN hxbox))
                (by exact_mod_cast (cyc5Norm_bounds_of_mem_primeBox hz hN hxbox).2))
          exact mul_le_mul hlam (hphase_osc J hJ x hx) (norm_nonneg _) hlog_pos.le
      _ = ((primeBox z).card : ℝ) * (Real.log (N : ℝ) * (60 / (Real.log (N : ℝ)) ^ 1180)) := by
          rw [← Finset.sum_biUnion hB_disj, hB_union, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (Real.log (N : ℝ) * (60 / (Real.log (N : ℝ)) ^ 1180)) :=
          mul_le_mul_of_nonneg_right (card_primeBox_le z hN) (by positivity)
      _ = 60 * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
          have hpow : (Real.log (N : ℝ)) ^ 1180 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 1179 := by
            rw [← pow_succ']
          rw [hpow]; field_simp [hlog_pos.ne']
  -- 2. Bound ‖M - M_froz‖ ≤ (60 / cyc5Rho) * N / (log N)^1179
  have herr_M : ‖coeff * sing_boxKernel z β0 β1 β2 β3 - M_froz‖ ≤
      (60 / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
    rw [hM_split]
    have hM_froz_eq : M_froz = ∑ J ∈ Jset, ∑ _x ∈ B J, coeff * e4 β0 β1 β2 β3 (xJ J) := by
      simp only [M_froz, Finset.sum_const, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun J _ => by ring
    rw [hM_froz_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ J ∈ Jset, ((∑ x ∈ B J, coeff * e4 β0 β1 β2 β3 x) -
            (∑ _x ∈ B J, coeff * e4 β0 β1 β2 β3 (xJ J)))‖
        ≤ ∑ J ∈ Jset, ∑ x ∈ B J, ‖coeff * (e4 β0 β1 β2 β3 x - e4 β0 β1 β2 β3 (xJ J))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => le_of_eq ?_)
          congr 1; ring
      _ ≤ ∑ J ∈ Jset, ∑ _x ∈ B J, (1 / cyc5Rho) * (60 / (Real.log (N : ℝ)) ^ 1180) := by
          refine Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun x hx => ?_
          rw [norm_mul]
          exact mul_le_mul hnorm_coeff (hphase_osc J hJ x hx) (norm_nonneg _) (by positivity)
      _ = ((primeBox z).card : ℝ) * ((1 / cyc5Rho) * (60 / (Real.log (N : ℝ)) ^ 1180)) := by
          rw [← Finset.sum_biUnion hB_disj, hB_union, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((1 / cyc5Rho) * (60 / (Real.log (N : ℝ)) ^ 1180)) :=
          mul_le_mul_of_nonneg_right (card_primeBox_le z hN) (by positivity)
      _ ≤ (60 / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
          have hpow : (Real.log (N : ℝ)) ^ 1179 ≤ (Real.log (N : ℝ)) ^ 1180 :=
            pow_le_pow_right₀ hlog_gt1.le (by decide)
          have hinv : 1 / (Real.log (N : ℝ)) ^ 1180 ≤ 1 / (Real.log (N : ℝ)) ^ 1179 :=
            one_div_le_one_div_of_le (by positivity) hpow
          calc (N : ℝ) * ((1 / cyc5Rho) * (60 / (Real.log (N : ℝ)) ^ 1180))
              = (60 / cyc5Rho) * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ 1180) := by ring
            _ ≤ (60 / cyc5Rho) * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ 1179) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = (60 / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by ring
  -- 3. Bound ‖S_froz - M_froz‖ via BoxSiegelWalfiszProp + non-coprime bound!
  have herr_SW : ‖S_froz - M_froz‖ ≤
      (16 * C_SW + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
    simp only [S_froz, M_froz, ← Finset.sum_sub_distrib]
    have hsplit_J : ∀ J ∈ Jset,
        ‖e4 β0 β1 β2 β3 (xJ J) *
          (∑ x ∈ B J, (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x) -
         e4 β0 β1 β2 β3 (xJ J) * (coeff * ((B J).card : ℂ))‖ ≤
        (q : ℝ) ^ 4 * (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000) +
        ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x := by
      intro J hJ
      rw [← mul_sub, norm_mul, norm_e4, one_mul]
      -- Split B J into coprime to q and non-coprime to q
      have hpart : ∑ x ∈ B J,
            (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x =
          (∑ x ∈ (B J).filter (fun x => IsCoprime x (q : Cyc5)),
            (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x) +
          (∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)),
            (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      -- Group coprime x ∈ B J by residue r ∈ sing_unitsQ q
      have hgroup : ∑ x ∈ (B J).filter (fun x => IsCoprime x (q : Cyc5)),
            (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x =
          ∑ r ∈ sing_unitsQ q,
            e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r *
              ((∑ x ∈ (B J).filter (fun x => (q : Cyc5) ∣ (x - r)), cLambda x : ℝ) : ℂ) := by
        have hfib : (B J).filter (fun x => IsCoprime x (q : Cyc5)) =
            (sing_unitsQ q).biUnion (fun r => (B J).filter (fun x => (q : Cyc5) ∣ (x - r))) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_biUnion, sing_unitsQ]
          constructor
          · rintro ⟨hxB, hxcop⟩
            refine ⟨sing_modQ q x, ⟨sing_modQ_mem_boxQ (by omega) x,
              (sing_isCoprime_of_dvd_sub (sing_dvd_sub_modQ q x)).mp hxcop⟩,
              hxB, sing_dvd_sub_modQ q x⟩
          · rintro ⟨r, ⟨_, hrcop⟩, hxB, hd⟩
            exact ⟨hxB, (sing_isCoprime_of_dvd_sub hd).mpr hrcop⟩
        have hdisj_r : Set.PairwiseDisjoint (sing_unitsQ q : Set Cyc5)
            (fun r => (B J).filter (fun x => (q : Cyc5) ∣ (x - r))) := by
          intro r1 hr1 r2 hr2 hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          simp only [Finset.mem_coe, sing_unitsQ, Finset.mem_filter] at hr1 hr2
          have hd : (q : Cyc5) ∣ (r1 - r2) := by
            have : r1 - r2 = (x - r2) - (x - r1) := by ring
            rw [this]; exact dvd_sub hx2.2 hx1.2
          exact hne (sing_eq_of_dvd_sub_mem_boxQ hr1.1 hr2.1 hd)
        rw [hfib, Finset.sum_biUnion hdisj_r]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hd : (q : Cyc5) ∣ (x - r) := (Finset.mem_filter.mp hx).2
        rw [sing_e4_eq_of_dvd_sub (by omega) a0 a1 a2 a3 hd, mul_comm]
      have hcoeff_expand : coeff * ((B J).card : ℂ) =
          ∑ r ∈ sing_unitsQ q,
            e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r *
              ((((B J).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ)) : ℝ) : ℂ) := by
        simp only [coeff, sing_localGaussSum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast; ring
      rw [hpart, hgroup, hcoeff_expand]
      have hrearr :
          ((∑ r ∈ sing_unitsQ q,
              e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r *
                ((∑ x ∈ (B J).filter (fun x => (q : Cyc5) ∣ (x - r)), cLambda x : ℝ) : ℂ)) +
           ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)),
              (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x) -
          ∑ r ∈ sing_unitsQ q,
            e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r *
              ((((B J).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ)) : ℝ) : ℂ) =
          (∑ r ∈ sing_unitsQ q,
            e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r *
              (((∑ x ∈ (B J).filter (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
                ((B J).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ)) : ℝ) : ℂ)) +
          ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)),
            (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x := by
        rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Complex.ofReal_sub, mul_sub]
      rw [hrearr]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖∑ r ∈ sing_unitsQ q,
              e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r *
                (((∑ x ∈ (B J).filter (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
                  ((B J).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ)) : ℝ) : ℂ)‖
            ≤ ∑ r ∈ sing_unitsQ q,
                ‖e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r *
                  (((∑ x ∈ (B J).filter (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
                    ((B J).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ)) : ℝ) : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _r ∈ sing_unitsQ q, (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000) := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [norm_mul, norm_e4, one_mul, Complex.norm_real, Real.norm_eq_abs]
              have hrcop : IsCoprime r (q : Cyc5) := (Finset.mem_filter.mp hr).2
              exact hSW_z _ _ _ _ _ _ _ _ (hB_sub J hJ) q hq1 hq_le_log r hrcop
          _ = ((sing_unitsQ q).card : ℝ) * (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000) := by simp
          _ ≤ (q : ℝ) ^ 4 * (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : (sing_unitsQ q).card ≤ (sing_boxQ q).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
              rw [card_sing_boxQ] at hle
              exact_mod_cast hle
      · calc ‖∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)),
              (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x‖
            ≤ ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)),
                ‖(cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x‖ :=
              norm_sum_le _ _
          _ = ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [norm_mul, norm_e4, mul_one, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x)]
    have hsum_ncop : ∑ J ∈ Jset, ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x =
        ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x := by
      have hdisj_f : Set.PairwiseDisjoint (Jset : Set (((ℕ × ℕ) × ℕ) × ℕ))
          (fun J => (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5))) := by
        intro J1 h1 J2 h2 hne
        exact (hB_disj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.sum_biUnion hdisj_f]
      congr 1
      rw [← hB_union]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨J, hJ, hx, hp⟩ => ⟨⟨J, hJ, hx⟩, hp⟩, fun ⟨⟨J, hJ, hx⟩, hp⟩ => ⟨J, hJ, hx, hp⟩⟩
    have hJset_card : (Jset.card : ℝ) = (M : ℝ) ^ 4 := by
      simp only [Jset, Finset.card_product, Finset.card_range]; push_cast; ring
    have hSW_total : (M : ℝ) ^ 4 * ((q : ℝ) ^ 4 * (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000)) ≤
        16 * C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 :=
      maj_SW_total_aux (Nat.cast_nonneg M) (Nat.cast_nonneg q) hCSW_pos.le (Nat.cast_nonneg N)
        hlog_gt1 hM_le hq_le_log
    have hncop_bound : ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
      have hq4 : (q : ℝ) ^ 4 ≤ (Real.log (N : ℝ)) ^ 480 := by
        calc (q : ℝ) ^ 4 ≤ ((Real.log (N : ℝ)) ^ 120) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_log 4
          _ = (Real.log (N : ℝ)) ^ 480 := by ring
      calc ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x
          ≤ 2 * 10 ^ 6 * (q : ℝ) ^ 4 * (Real.log (N : ℝ) + 2) ^ 2 := maj_noncoprime_sum_le hz hN hq1
        _ ≤ 2 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 480 * (Real.log (N : ℝ) + 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left hq4 (by positivity)
        _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := hncop_le
    calc ‖∑ J ∈ Jset, (e4 β0 β1 β2 β3 (xJ J) *
            (∑ x ∈ B J, (cLambda x : ℂ) * e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) x) -
            e4 β0 β1 β2 β3 (xJ J) * (coeff * ((B J).card : ℂ)))‖
        ≤ ∑ J ∈ Jset, ((q : ℝ) ^ 4 * (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000) +
            ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hsplit_J)
      _ = (Jset.card : ℝ) * ((q : ℝ) ^ 4 * (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000)) +
            ∑ J ∈ Jset, ∑ x ∈ (B J).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (M : ℝ) ^ 4 * ((q : ℝ) ^ 4 * (C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 7000)) +
            ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x := by
          rw [hJset_card, hsum_ncop]
      _ ≤ 16 * C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 + (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
          exact add_le_add hSW_total hncop_bound
      _ = (16 * C_SW + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by ring
  -- Combine the 3 errors by triangle inequality
  have htri : primeExpSum z ((a0 : ℝ) / q + β0) ((a1 : ℝ) / q + β1)
        ((a2 : ℝ) / q + β2) ((a3 : ℝ) / q + β3) - coeff * sing_boxKernel z β0 β1 β2 β3 =
      (primeExpSum z ((a0 : ℝ) / q + β0) ((a1 : ℝ) / q + β1)
        ((a2 : ℝ) / q + β2) ((a3 : ℝ) / q + β3) - S_froz) +
      (S_froz - M_froz) - (coeff * sing_boxKernel z β0 β1 β2 β3 - M_froz) := by ring
  change ‖primeExpSum z _ _ _ _ - coeff * sing_boxKernel z β0 β1 β2 β3‖ ≤ _
  rw [htri]
  calc ‖(primeExpSum z _ _ _ _ - S_froz) + (S_froz - M_froz) - (coeff * sing_boxKernel z β0 β1 β2 β3 - M_froz)‖
      ≤ ‖(primeExpSum z _ _ _ _ - S_froz) + (S_froz - M_froz)‖ +
          ‖coeff * sing_boxKernel z β0 β1 β2 β3 - M_froz‖ := norm_sub_le _ _
    _ ≤ ‖primeExpSum z _ _ _ _ - S_froz‖ + ‖S_froz - M_froz‖ +
          ‖coeff * sing_boxKernel z β0 β1 β2 β3 - M_froz‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 60 * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 +
          (16 * C_SW + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 +
          (60 / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by linarith [herr_S, herr_SW, herr_M]
    _ = (60 * (1 + 1 / cyc5Rho) + 16 * C_SW + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by ring

/-! ### Section 4: Asymptotic Log-vs-Power Thresholds and Main Major Arcs Lower Bound -/

/-- Elementary threshold: for any `C > 0`, `k : ℕ`, `α > 0`, eventually `C * (log N)^k ≤ N^α`. -/
lemma maj_exists_log_pow_le (C : ℝ) (hC : 0 < C) (k : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ N0 : ℕ, 10 ^ 8 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → C * (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ α := by
  by_cases hk : k = 0
  · subst hk
    let N0 : ℕ := max (10 ^ 8) (Nat.ceil (C ^ (1 / α)) + 1)
    refine ⟨N0, le_max_left _ _, fun N hN => ?_⟩
    simp only [pow_zero, mul_one]
    have hle : C ^ (1 / α) ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (C ^ (1 / α)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (by omega : Nat.ceil (C ^ (1 / α)) ≤ N0) hN
      exact (Nat.le_ceil _).trans h1
    have hpow := Real.rpow_le_rpow (by positivity) hle hα.le
    rw [← Real.rpow_mul hC.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
    exact hpow
  · let ε : ℝ := α / (2 * (k : ℝ))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hε_pos : 0 < ε := div_pos hα (by positivity)
    let B : ℝ := C * (1 / ε) ^ k
    have hB_pos : 0 < B := by positivity
    let N0 : ℕ := max (10 ^ 8) (Nat.ceil (B ^ (2 / α)) + 1)
    refine ⟨N0, le_max_left _ _, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ ε / ε := by
      have hlog_y : Real.log ((N : ℝ) ^ ε) ≤ (N : ℝ) ^ ε :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos ε)).trans (by linarith)
      rw [Real.log_rpow hNpos] at hlog_y
      exact (le_div_iff₀ hε_pos).mpr (by linarith)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hpow_k : (Real.log (N : ℝ)) ^ k ≤ (1 / ε) ^ k * (N : ℝ) ^ (α / 2) := by
      calc (Real.log (N : ℝ)) ^ k
          ≤ ((N : ℝ) ^ ε / ε) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
        _ = (1 / ε) ^ k * ((N : ℝ) ^ ε) ^ k := by rw [div_pow, one_div_pow]; ring
        _ = (1 / ε) ^ k * (N : ℝ) ^ (α / 2) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
            congr 1
            simp only [ε]; field_simp [hk_pos.ne']
    have hB_le : B ≤ (N : ℝ) ^ (α / 2) := by
      have hle : B ^ (2 / α) ≤ (N : ℝ) := by
        have h1 : (Nat.ceil (B ^ (2 / α)) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (by omega : Nat.ceil (B ^ (2 / α)) ≤ N0) hN
        exact (Nat.le_ceil _).trans h1
      have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ α / 2)
      rw [← Real.rpow_mul hB_pos.le] at hpow
      have hmul : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
      rw [hmul, Real.rpow_one] at hpow
      exact hpow
    calc C * (Real.log (N : ℝ)) ^ k
        ≤ C * ((1 / ε) ^ k * (N : ℝ) ^ (α / 2)) := mul_le_mul_of_nonneg_left hpow_k hC.le
      _ = B * (N : ℝ) ^ (α / 2) := by simp only [B]; ring
      _ ≤ (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right hB_le (by positivity)
      _ = (N : ℝ) ^ α := by
          rw [← Real.rpow_add hNpos]; congr 1; ring

/-- Bound the 4D integral of a continuous function `G` over `[-δ, δ]^4` by `(2δ)^4 * B`. -/
lemma maj_norm_integral4D_le {δ B : ℝ} (hδ : 0 ≤ δ)
    {G : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hG : ∀ β0 β1 β2 β3, |β0| ≤ δ → |β1| ≤ δ → |β2| ≤ δ → |β3| ≤ δ →
      ‖G β0 β1 β2 β3‖ ≤ B) :
    ‖∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ, G β0 β1 β2 β3‖ ≤
      (2 * δ) ^ 4 * B := by
  have habs_uIoc : ∀ β : ℝ, β ∈ Set.uIoc (-δ) δ → |β| ≤ δ := by
    intro β hβ
    rw [Set.uIoc_of_le (by linarith)] at hβ
    exact abs_le.mpr ⟨hβ.1.le, hβ.2⟩
  have h1 : ∀ β0 β1 β2, |β0| ≤ δ → |β1| ≤ δ → |β2| ≤ δ →
      ‖∫ β3 in (-δ)..δ, G β0 β1 β2 β3‖ ≤ (2 * δ) * B := by
    intro β0 β1 β2 h0 h1 h2
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ) (C := B)
      (f := fun β3 => G β0 β1 β2 β3) (fun β3 h3 => hG β0 β1 β2 β3 h0 h1 h2 (habs_uIoc β3 h3))
    have hlen : |δ - (-δ)| = 2 * δ := by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
    rw [hlen] at hle; linarith
  have h2 : ∀ β0 β1, |β0| ≤ δ → |β1| ≤ δ →
      ‖∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ, G β0 β1 β2 β3‖ ≤ (2 * δ) ^ 2 * B := by
    intro β0 β1 h0 h1'
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
      (C := (2 * δ) * B) (f := fun β2 => ∫ β3 in (-δ)..δ, G β0 β1 β2 β3)
      (fun β2 h2' => h1 β0 β1 β2 h0 h1' (habs_uIoc β2 h2'))
    have hlen : |δ - (-δ)| = 2 * δ := by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
    rw [hlen] at hle; nlinarith
  have h3 : ∀ β0, |β0| ≤ δ →
      ‖∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ, G β0 β1 β2 β3‖ ≤ (2 * δ) ^ 3 * B := by
    intro β0 h0
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
      (C := (2 * δ) ^ 2 * B) (f := fun β1 => ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ, G β0 β1 β2 β3)
      (fun β1 h1' => h2 β0 β1 h0 (habs_uIoc β1 h1'))
    have hlen : |δ - (-δ)| = 2 * δ := by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
    rw [hlen] at hle; nlinarith
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
    (C := (2 * δ) ^ 3 * B)
    (f := fun β0 => ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ, G β0 β1 β2 β3)
    (fun β0 h0 => h3 β0 (habs_uIoc β0 h0))
  have hlen : |δ - (-δ)| = 2 * δ := by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
  rw [hlen] at hle; nlinarith

/-- Linearity of 4D iterated interval integrals for jointly continuous functions. -/
lemma maj_integral4D_sub {a b : ℝ} {A B : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hA : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => A p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hB : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => B p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫ β0 in a..b, ∫ β1 in a..b, ∫ β2 in a..b, ∫ β3 in a..b, A β0 β1 β2 β3) -
    (∫ β0 in a..b, ∫ β1 in a..b, ∫ β2 in a..b, ∫ β3 in a..b, B β0 β1 β2 β3) =
    ∫ β0 in a..b, ∫ β1 in a..b, ∫ β2 in a..b, ∫ β3 in a..b, (A β0 β1 β2 β3 - B β0 β1 β2 β3) := by
  have hA3 : Continuous (fun p : ℝ × ℝ × ℝ => ∫ β3 in a..b, A p.1 p.2.1 p.2.2 β3) :=
    maj_continuous_param_integral (F := fun (p : ℝ × ℝ × ℝ) β3 => A p.1 p.2.1 p.2.2 β3)
      (hA.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk ((continuous_fst.comp continuous_snd).comp continuous_fst)
          (Continuous.prodMk ((continuous_snd.comp continuous_snd).comp continuous_fst) continuous_snd))))
  have hB3 : Continuous (fun p : ℝ × ℝ × ℝ => ∫ β3 in a..b, B p.1 p.2.1 p.2.2 β3) :=
    maj_continuous_param_integral (F := fun (p : ℝ × ℝ × ℝ) β3 => B p.1 p.2.1 p.2.2 β3)
      (hB.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk ((continuous_fst.comp continuous_snd).comp continuous_fst)
          (Continuous.prodMk ((continuous_snd.comp continuous_snd).comp continuous_fst) continuous_snd))))
  have hA2 : Continuous (fun p : ℝ × ℝ => ∫ β2 in a..b, ∫ β3 in a..b, A p.1 p.2 β2 β3) :=
    maj_continuous_param_integral (F := fun (p : ℝ × ℝ) β2 => ∫ β3 in a..b, A p.1 p.2 β2 β3)
      (hA3.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hB2 : Continuous (fun p : ℝ × ℝ => ∫ β2 in a..b, ∫ β3 in a..b, B p.1 p.2 β2 β3) :=
    maj_continuous_param_integral (F := fun (p : ℝ × ℝ) β2 => ∫ β3 in a..b, B p.1 p.2 β2 β3)
      (hB3.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hA1 : Continuous (fun β0 => ∫ β1 in a..b, ∫ β2 in a..b, ∫ β3 in a..b, A β0 β1 β2 β3) :=
    maj_continuous_param_integral (F := fun β0 β1 => ∫ β2 in a..b, ∫ β3 in a..b, A β0 β1 β2 β3) hA2
  have hB1 : Continuous (fun β0 => ∫ β1 in a..b, ∫ β2 in a..b, ∫ β3 in a..b, B β0 β1 β2 β3) :=
    maj_continuous_param_integral (F := fun β0 β1 => ∫ β2 in a..b, ∫ β3 in a..b, B β0 β1 β2 β3) hB2
  rw [← intervalIntegral.integral_sub (hA1.intervalIntegrable (μ := volume) _ _)
        (hB1.intervalIntegrable (μ := volume) _ _)]
  congr 1; ext β0
  have hA2' : Continuous (fun β1 => ∫ β2 in a..b, ∫ β3 in a..b, A β0 β1 β2 β3) :=
    maj_continuous_snd_slice (f := fun x y => ∫ β2 in a..b, ∫ β3 in a..b, A x y β2 β3) hA2 β0
  have hB2' : Continuous (fun β1 => ∫ β2 in a..b, ∫ β3 in a..b, B β0 β1 β2 β3) :=
    maj_continuous_snd_slice (f := fun x y => ∫ β2 in a..b, ∫ β3 in a..b, B x y β2 β3) hB2 β0
  rw [← intervalIntegral.integral_sub (hA2'.intervalIntegrable (μ := volume) _ _)
        (hB2'.intervalIntegrable (μ := volume) _ _)]
  congr 1; ext β1
  have hA3' : Continuous (fun β2 => ∫ β3 in a..b, A β0 β1 β2 β3) :=
    maj_continuous_snd_slice (f := fun (p : ℝ × ℝ) β2 => ∫ β3 in a..b, A p.1 p.2 β2 β3)
      (hA3.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))) (β0, β1)
  have hB3' : Continuous (fun β2 => ∫ β3 in a..b, B β0 β1 β2 β3) :=
    maj_continuous_snd_slice (f := fun (p : ℝ × ℝ) β2 => ∫ β3 in a..b, B p.1 p.2 β2 β3)
      (hB3.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))) (β0, β1)
  rw [← intervalIntegral.integral_sub (hA3'.intervalIntegrable (μ := volume) _ _)
        (hB3'.intervalIntegrable (μ := volume) _ _)]
  congr 1; ext β2
  have hA' : Continuous (fun β3 => A β0 β1 β2 β3) :=
    maj_continuous_snd_slice (f := fun (p : ℝ × ℝ × ℝ) β3 => A p.1 p.2.1 p.2.2 β3)
      (hA.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk ((continuous_fst.comp continuous_snd).comp continuous_fst)
          (Continuous.prodMk ((continuous_snd.comp continuous_snd).comp continuous_fst) continuous_snd))))
      (β0, β1, β2)
  have hB' : Continuous (fun β3 => B β0 β1 β2 β3) :=
    maj_continuous_snd_slice (f := fun (p : ℝ × ℝ × ℝ) β3 => B p.1 p.2.1 p.2.2 β3)
      (hB.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk ((continuous_fst.comp continuous_snd).comp continuous_fst)
          (Continuous.prodMk ((continuous_snd.comp continuous_snd).comp continuous_fst) continuous_snd))))
      (β0, β1, β2)
  rw [← intervalIntegral.integral_sub (hA'.intervalIntegrable (μ := volume) _ _)
        (hB'.intervalIntegrable (μ := volume) _ _)]

/-- Continuity of `p ↦ e4 (f0 p) (f1 p) (f2 p) (f3 p) z` without 4-tuple composition overhead. -/
lemma maj_continuous_e4_comp (z : Cyc5) {f0 f1 f2 f3 : ℝ × ℝ × ℝ × ℝ → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun p => e4 (f0 p) (f1 p) (f2 p) (f3 p) z) := by
  have he1 : Continuous e1 := by
    unfold e1
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hlin : Continuous (fun p => f0 p * (z.c0 : ℝ) + f1 p * (z.c1 : ℝ) +
      f2 p * (z.c2 : ℝ) + f3 p * (z.c3 : ℝ)) :=
    (((h0.mul continuous_const).add (h1.mul continuous_const)).add
      (h2.mul continuous_const)).add (h3.mul continuous_const)
  exact he1.comp hlin

/-- Continuity of `p ↦ primeExpSum z (f0 p) (f1 p) (f2 p) (f3 p)` directly via `Finset.induction_on`. -/
lemma maj_continuous_primeExpSum_comp (z : Cyc5) {f0 f1 f2 f3 : ℝ × ℝ × ℝ × ℝ → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun p => primeExpSum z (f0 p) (f1 p) (f2 p) (f3 p)) := by
  unfold primeExpSum
  induction (primeBox z) using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ × ℝ => (0 : ℂ))
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (continuous_const.mul (maj_continuous_e4_comp x h0 h1 h2 h3)).add ih

/-- Continuity of the circle-method integrand `(primeExpSum z t)^3 * e4 (-t) z`. -/
lemma maj_continuous_integrand (z : Cyc5) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 * e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z) := by
  have he4_neg : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z) :=
    maj_continuous_e4_comp z continuous_fst.neg
      (continuous_fst.comp continuous_snd).neg
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).neg
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).neg
  exact ((continuous_primeExpSum z).pow 3).mul he4_neg

/-- Parametric power cancellation avoiding large literal exponent expansion. -/
lemma maj_div_cancel_sq (A B N x : ℝ) (hx : x ≠ 0) (m n : ℕ) (hmn : m = n + 2) :
    (A * N / x ^ m) * (B * (N * x) ^ 2) = A * B * N ^ 3 / x ^ n := by
  subst hmn
  have hpow : x ^ (n + 2) = x ^ 2 * x ^ n := by rw [pow_add, mul_comm]
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  rw [hpow]
  field_simp [hx, hxn]

/-- Pure complex algebraic bound for `‖u^3 - v^3‖` given `‖u - v‖ ≤ E`, `‖u‖ ≤ M`, `‖v‖ ≤ R * M`. -/
lemma maj_cube_sub_norm_le {u v : ℂ} {E M R : ℝ}
    (hM : 0 ≤ M) (huv : ‖u - v‖ ≤ E) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ R * M) :
    ‖u ^ 3 - v ^ 3‖ ≤ E * ((1 + R + R ^ 2) * M ^ 2) := by
  have hE : 0 ≤ E := le_trans (norm_nonneg _) huv
  have hcube_id : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
  rw [hcube_id, norm_mul]
  have hquad : ‖u ^ 2 + u * v + v ^ 2‖ ≤ (1 + R + R ^ 2) * M ^ 2 := by
    calc ‖u ^ 2 + u * v + v ^ 2‖
        ≤ ‖u ^ 2 + u * v‖ + ‖v ^ 2‖ := norm_add_le _ _
      _ ≤ ‖u ^ 2‖ + ‖u * v‖ + ‖v ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ = ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
      _ ≤ M ^ 2 + M * (R * M) + (R * M) ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg u) hu 2
          have h2 := mul_le_mul hu hv (norm_nonneg v) hM
          have h3 := pow_le_pow_left₀ (norm_nonneg v) hv 2
          linarith
      _ = (1 + R + R ^ 2) * M ^ 2 := by ring
  exact mul_le_mul huv hquad (norm_nonneg _) hE

/-- Trivial bound `‖primeExpSum z t‖ ≤ N * log N`. -/
lemma maj_norm_primeExpSum_le {z : Cyc5} (hz : IsPrimary z) (hN8 : 10 ^ 8 ≤ cyc5Norm z)
    (t0 t1 t2 t3 : ℝ) :
    ‖primeExpSum z t0 t1 t2 t3‖ ≤ (cyc5Norm z : ℝ) * Real.log (cyc5Norm z : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (cyc5Norm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z))
  unfold primeExpSum
  calc ‖∑ x ∈ primeBox z, (cLambda x : ℂ) * e4 t0 t1 t2 t3 x‖
      ≤ ∑ x ∈ primeBox z, ‖(cLambda x : ℂ) * e4 t0 t1 t2 t3 x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ primeBox z, Real.log (cyc5Norm z : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [norm_mul, norm_e4, mul_one, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x)]
        exact (cLambda_le_log_cyc5Norm x).trans
          (Real.log_le_log (by exact_mod_cast cyc5Norm_pos (ne_zero_of_mem_primeBox hz hN8 hx))
            (by exact_mod_cast (cyc5Norm_bounds_of_mem_primeBox hz hN8 hx).2))
    _ = ((primeBox z).card : ℝ) * Real.log (cyc5Norm z : ℝ) := by simp
    _ ≤ (cyc5Norm z : ℝ) * Real.log (cyc5Norm z : ℝ) :=
        mul_le_mul_of_nonneg_right (card_primeBox_le z hN8) hlog_nn

/-- Trivial bound on the major-arc approximant `‖(1/(ρ φ(q))) G(q,a) K(β)‖ ≤ (1/ρ) * (N * log N)`. -/
lemma maj_norm_approx_le {z : Cyc5} (hN8 : 10 ^ 8 ≤ cyc5Norm z)
    {q : ℕ} (hq1 : 1 ≤ q) (a0 a1 a2 a3 : ℕ) (β0 β1 β2 β3 : ℝ) :
    ‖(1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) *
      sing_localGaussSum q a0 a1 a2 a3 * sing_boxKernel z β0 β1 β2 β3‖ ≤
      (1 / cyc5Rho) * ((cyc5Norm z : ℝ) * Real.log (cyc5Norm z : ℝ)) := by
  have hrho : 0 < cyc5Rho := cyc5Rho_pos
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hlog_gt1 : (1 : ℝ) < Real.log (cyc5Norm z : ℝ) := by
    have : Real.exp 1 < (cyc5Norm z : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hN8R : (10 ^ 8 : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast hN8
      linarith
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
  have htot_pos : (0 : ℝ) < (cTotientNat q : ℝ) := by exact_mod_cast cTotientNat_pos hq1
  have hcoeff : ‖(1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) *
      sing_localGaussSum q a0 a1 a2 a3‖ ≤ 1 / cyc5Rho := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrho.le, Complex.norm_natCast]
    calc 1 / (cyc5Rho * (cTotientNat q : ℝ)) * ‖sing_localGaussSum q a0 a1 a2 a3‖
        ≤ 1 / (cyc5Rho * (cTotientNat q : ℝ)) * (cTotientNat q : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_sing_localGaussSum_le q _ _ _ _) (by positivity)
      _ = 1 / cyc5Rho := by field_simp [hrho.ne', htot_pos.ne']
  have hker : ‖sing_boxKernel z β0 β1 β2 β3‖ ≤ (cyc5Norm z : ℝ) * Real.log (cyc5Norm z : ℝ) := by
    calc ‖sing_boxKernel z β0 β1 β2 β3‖ ≤ ((primeBox z).card : ℝ) := norm_sing_boxKernel_le _ _ _ _ _
      _ ≤ (cyc5Norm z : ℝ) := card_primeBox_le z hN8
      _ ≤ (cyc5Norm z : ℝ) * Real.log (cyc5Norm z : ℝ) := le_mul_of_one_le_right hNpos.le hlog_gt1.le
  rw [norm_mul]
  exact mul_le_mul hcoeff hker (norm_nonneg _) (by positivity)

/-- Per-arc 4D difference integral bound on `[-δ, δ]^4`. -/
lemma maj_arc_cube_diff_le {z : Cyc5} (hz : IsPrimary z) (hN8 : 10 ^ 8 ≤ cyc5Norm z)
    {C_SW : ℝ} (hCSW_pos : 0 < C_SW)
    (hSW_z : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 : ℤ),
      rectBox4 a0 b0 a1 b1 a2 b2 a3 b3 ⊆ primeBox z →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ 120 →
        ∀ (r : Cyc5), IsCoprime r (q : Cyc5) →
          |(∑ x ∈ (rectBox4 a0 b0 a1 b1 a2 b2 a3 b3).filter
              (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
            ((rectBox4 a0 b0 a1 b1 a2 b2 a3 b3).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))| ≤
            C_SW * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 7000)
    (hlog1300 : (Real.log (cyc5Norm z : ℝ)) ^ 1300 ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ))
    (hncop_le : 2 * 10 ^ 6 * (Real.log (cyc5Norm z : ℝ)) ^ 480 *
        (Real.log (cyc5Norm z : ℝ) + 2) ^ 2 ≤
      (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 1179)
    (hδ_pos : 0 < circleDelta z)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ circleQ z) (a : ℕ × ℕ × ℕ × ℕ) :
    ‖(∫ β0 in (-circleDelta z)..(circleDelta z), ∫ β1 in (-circleDelta z)..(circleDelta z),
        ∫ β2 in (-circleDelta z)..(circleDelta z), ∫ β3 in (-circleDelta z)..(circleDelta z),
          (primeExpSum z ((a.1 : ℝ) / q + β0) ((a.2.1 : ℝ) / q + β1)
            ((a.2.2.1 : ℝ) / q + β2) ((a.2.2.2 : ℝ) / q + β3)) ^ 3 *
            e4 (-((a.1 : ℝ) / q + β0)) (-((a.2.1 : ℝ) / q + β1))
               (-((a.2.2.1 : ℝ) / q + β2)) (-((a.2.2.2 : ℝ) / q + β3)) z) -
      (∫ β0 in (-circleDelta z)..(circleDelta z), ∫ β1 in (-circleDelta z)..(circleDelta z),
        ∫ β2 in (-circleDelta z)..(circleDelta z), ∫ β3 in (-circleDelta z)..(circleDelta z),
          ((1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) *
            sing_localGaussSum q a.1 a.2.1 a.2.2.1 a.2.2.2 *
            sing_boxKernel z β0 β1 β2 β3) ^ 3 *
            e4 (-((a.1 : ℝ) / q + β0)) (-((a.2.1 : ℝ) / q + β1))
               (-((a.2.2.1 : ℝ) / q + β2)) (-((a.2.2.2 : ℝ) / q + β3)) z)‖ ≤
      (2 * circleDelta z) ^ 4 *
        ((60 * (1 + 1 / cyc5Rho) + 16 * C_SW + 1) * (1 + 1 / cyc5Rho + 1 / cyc5Rho ^ 2) *
          (cyc5Norm z : ℝ) ^ 3 / (Real.log (cyc5Norm z : ℝ)) ^ 1177) := by
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hlog_pos : 0 < Real.log (cyc5Norm z : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < cyc5Norm z))
  have h0_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (a.1 : ℝ) / q + p.1) :=
    continuous_const.add continuous_fst
  have h1_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (a.2.1 : ℝ) / q + p.2.1) :=
    continuous_const.add (continuous_fst.comp continuous_snd)
  have h2_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (a.2.2.1 : ℝ) / q + p.2.2.1) :=
    continuous_const.add (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h3_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (a.2.2.2 : ℝ) / q + p.2.2.2) :=
    continuous_const.add (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have he4_neg : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      e4 (-((a.1 : ℝ) / q + p.1)) (-((a.2.1 : ℝ) / q + p.2.1))
         (-((a.2.2.1 : ℝ) / q + p.2.2.1)) (-((a.2.2.2 : ℝ) / q + p.2.2.2)) z) :=
    maj_continuous_e4_comp z h0_c.neg h1_c.neg h2_c.neg h3_c.neg
  have hA_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (primeExpSum z ((a.1 : ℝ) / q + p.1) ((a.2.1 : ℝ) / q + p.2.1)
        ((a.2.2.1 : ℝ) / q + p.2.2.1) ((a.2.2.2 : ℝ) / q + p.2.2.2)) ^ 3 *
        e4 (-((a.1 : ℝ) / q + p.1)) (-((a.2.1 : ℝ) / q + p.2.1))
           (-((a.2.2.1 : ℝ) / q + p.2.2.1)) (-((a.2.2.2 : ℝ) / q + p.2.2.2)) z) :=
    ((maj_continuous_primeExpSum_comp z h0_c h1_c h2_c h3_c).pow 3).mul he4_neg
  have hB_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) *
        sing_localGaussSum q a.1 a.2.1 a.2.2.1 a.2.2.2 *
        sing_boxKernel z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 *
        e4 (-((a.1 : ℝ) / q + p.1)) (-((a.2.1 : ℝ) / q + p.2.1))
           (-((a.2.2.1 : ℝ) / q + p.2.2.1)) (-((a.2.2.2 : ℝ) / q + p.2.2.2)) z) :=
    ((continuous_const.mul (continuous_sing_boxKernel z)).pow 3).mul he4_neg
  rw [maj_integral4D_sub hA_cont hB_cont]
  refine maj_norm_integral4D_le hδ_pos.le fun β0 β1 β2 β3 h0 h1 h2 h3 => ?_
  rw [← sub_mul, norm_mul, norm_e4, mul_one]
  have hstep := maj_cube_sub_norm_le (mul_nonneg hNpos.le hlog_pos.le)
    (maj_pointwise_approx hz hN8 hCSW_pos hSW_z hlog1300 hncop_le hq1 hqQ h0 h1 h2 h3)
    (maj_norm_primeExpSum_le hz hN8 _ _ _ _)
    (maj_norm_approx_le hN8 hq1 a.1 a.2.1 a.2.2.1 a.2.2.2 β0 β1 β2 β3)
  have h1div : (1 / cyc5Rho) ^ 2 = 1 / cyc5Rho ^ 2 := one_div_pow cyc5Rho 2
  rw [← h1div]
  exact hstep.trans_eq (maj_div_cancel_sq (60 * (1 + 1 / cyc5Rho) + 16 * C_SW + 1)
    (1 + 1 / cyc5Rho + (1 / cyc5Rho) ^ 2) (cyc5Norm z : ℝ) (Real.log (cyc5Norm z : ℝ))
    hlog_pos.ne' 1179 1177 (by decide))

/-- Lower bound on the main term `(1 / cyc5Rho^3) * sing_series (circleQ z) z * sing_integral4D z (circleDelta z)`. -/
lemma maj_main_term_lower (z : Cyc5) (hN12 : 10 ^ 12 ≤ cyc5Norm z)
    (hQ_ge : 10 ^ 10 ≤ circleQ z) (hδ_pos : 0 < circleDelta z) (hδ_half : circleDelta z ≤ 1 / 2) :
    (1 / (10 * cyc5Rho ^ 3 * (10 ^ 16 : ℝ))) * (cyc5Norm z : ℝ) ^ 2 ≤
      ((1 / (cyc5Rho : ℂ) ^ 3) * sing_series (circleQ z) z * sing_integral4D z (circleDelta z)).re := by
  have hrho : 0 < cyc5Rho := cyc5Rho_pos
  set N := cyc5Norm z
  set Q := circleQ z
  set δ := circleDelta z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hr_ge : (1000 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1000 : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by rw [hr4]; exact_mod_cast hN12
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h1
  have hH_ge4 : 4 ≤ boxHalfWidth z := by
    unfold boxHalfWidth
    exact Nat.le_floor (by linarith)
  have hH_lo : (N : ℝ) ^ (1 / 4 : ℝ) / 50 ≤ (boxHalfWidth z : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 4 : ℝ) / 40)
    change _ ≤ (⌊(N : ℝ) ^ (1 / 4 : ℝ) / 40⌋₊ : ℝ)
    linarith
  have htail : 1 / (8 * δ ^ 2) ≤ (boxHalfWidth z : ℝ) ^ 2 / 4 := by
    unfold δ circleDelta
    have hQ100 : (100 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 100 ≤ Q)
    have hH2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / 2500 ≤ (boxHalfWidth z : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hH_lo 2
      have hcalc : ((N : ℝ) ^ (1 / 4 : ℝ) / 50) ^ 2 = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / 2500 := by ring
      linarith
    have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
    have hlhs : 1 / (8 * ((Q : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2) =
        ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / (8 * (Q : ℝ) ^ 2) := by
      field_simp [hQpos.ne', (Real.rpow_pos_of_pos hNpos (1 / 4 : ℝ)).ne']
    rw [hlhs]
    have hden : (10000 : ℝ) ≤ 8 * (Q : ℝ) ^ 2 := by
      have hQ2 : (10000 : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hQ100 2
        linarith
      linarith
    calc ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / (8 * (Q : ℝ) ^ 2)
        ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / 10000 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
      _ ≤ (boxHalfWidth z : ℝ) ^ 2 / 4 := by linarith
  have hS_lo := sing_series_lower_bound hQ_ge z
  have hI_lo := sing_integral4D_lower_bound z hH_ge4 hδ_pos hδ_half htail
  have hI_N2 : (N : ℝ) ^ 2 / (10 ^ 16 : ℝ) ≤ (sing_integral4D z δ).re := by
    have hH8 : ((N : ℝ) ^ (1 / 4 : ℝ) / 50) ^ 2 / 4 ≤ (boxHalfWidth z : ℝ) ^ 2 / 4 := by
      have := pow_le_pow_left₀ (by positivity) hH_lo 2
      linarith
    have hpow4 := pow_le_pow_left₀ (by positivity) hH8 4
    have hcalc : (((N : ℝ) ^ (1 / 4 : ℝ) / 50) ^ 2 / 4) ^ 4 = (N : ℝ) ^ 2 / (10 ^ 16 : ℝ) := by
      have h8 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 8 = (N : ℝ) ^ 2 := by
        calc ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 8 = (((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ^ 2 := by ring
          _ = (N : ℝ) ^ 2 := by rw [hr4]
      calc (((N : ℝ) ^ (1 / 4 : ℝ) / 50) ^ 2 / 4) ^ 4
          = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 8 / 10 ^ 16 := by ring
        _ = (N : ℝ) ^ 2 / (10 ^ 16 : ℝ) := by rw [h8]
    rw [hcalc] at hpow4
    exact hpow4.trans hI_lo.1
  have hMain_re :
      ((1 / (cyc5Rho : ℂ) ^ 3) * sing_series Q z * sing_integral4D z δ).re =
      (1 / cyc5Rho ^ 3) * (sing_series Q z).re * (sing_integral4D z δ).re := by
    have hcast : (1 / (cyc5Rho : ℂ) ^ 3) = (((1 / cyc5Rho ^ 3 : ℝ) : ℂ)) := by push_cast; rfl
    simp only [hcast, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hS_lo.2, hI_lo.2]
    ring
  rw [hMain_re]
  have hmul1 : (1 / cyc5Rho ^ 3) * (1 / 10) ≤ (1 / cyc5Rho ^ 3) * (sing_series Q z).re :=
    mul_le_mul_of_nonneg_left hS_lo.1 (by positivity)
  have hS_nn : 0 ≤ (sing_series Q z).re := by linarith [hS_lo.1]
  have hmul2 : ((1 / cyc5Rho ^ 3) * (1 / 10)) * ((N : ℝ) ^ 2 / (10 ^ 16 : ℝ)) ≤
      ((1 / cyc5Rho ^ 3) * (sing_series Q z).re) * (sing_integral4D z δ).re :=
    mul_le_mul hmul1 hI_N2 (by positivity) (by positivity)
  calc (1 / (10 * cyc5Rho ^ 3 * (10 ^ 16 : ℝ))) * (N : ℝ) ^ 2
      = ((1 / cyc5Rho ^ 3) * (1 / 10)) * ((N : ℝ) ^ 2 / (10 ^ 16 : ℝ)) := by ring
    _ ≤ _ := hmul2

/-- Pure real separation & small-radius bounds for `δ = Q / N^(1/4)`. -/
lemma maj_sep_aux {Q N4 logN : ℝ} (k : ℕ)
    (hQ1 : 1 ≤ Q) (hN4_pos : 0 < N4) (hlog_pos : 0 < logN)
    (hQ_le : Q ≤ logN ^ k) (hN4_ge : 4 * logN ^ (3 * k) ≤ N4) :
    2 * (Q / N4) < 1 / Q ^ 2 ∧ Q / N4 < 1 / 2 := by
  have hQpos : 0 < Q := by linarith
  have hQ3 : Q ^ 3 ≤ logN ^ (3 * k) := by
    calc Q ^ 3 ≤ (logN ^ k) ^ 3 := pow_le_pow_left₀ hQpos.le hQ_le 3
      _ = logN ^ (k * 3) := (pow_mul logN k 3).symm
      _ = logN ^ (3 * k) := by rw [Nat.mul_comm]
  have hpos3 : 0 < logN ^ (3 * k) := pow_pos hlog_pos (3 * k)
  have hsep : 2 * (Q / N4) < 1 / Q ^ 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hN4_pos (sq_pos_of_pos hQpos), one_mul]
    calc 2 * Q * Q ^ 2 = 2 * Q ^ 3 := by ring
      _ ≤ 2 * logN ^ (3 * k) := mul_le_mul_of_nonneg_left hQ3 (by norm_num)
      _ < 4 * logN ^ (3 * k) := by linarith
      _ ≤ N4 := hN4_ge
  have hhalf : Q / N4 < 1 / 2 := by
    have h1 : 1 / Q ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hQ1) (sq_nonneg Q)
    linarith
  exact ⟨hsep, hhalf⟩

/-- Pure real arithmetic bound for the summed major-arc error. -/
lemma maj_total_err_aux {Q N logN C_cube c0 : ℝ}
    (hQ_nn : 0 ≤ Q) (hNpos : 0 < N) (hlog_gt1 : 1 < logN)
    (hCcube_pos : 0 < C_cube) (hc0_pos : 0 < c0)
    (hQ_le : Q ≤ logN ^ 120) (hlog_ge : 32 * C_cube / c0 ≤ logN) :
    Q ^ 5 * (16 * Q ^ 4 / N * (C_cube * N ^ 3 / logN ^ 1177)) ≤ (c0 / 2) * N ^ 2 := by
  have hlog_pos : 0 < logN := by linarith
  have hQ9 : Q ^ 9 ≤ logN ^ 1080 := by
    calc Q ^ 9 ≤ (logN ^ 120) ^ 9 := pow_le_pow_left₀ hQ_nn hQ_le 9
      _ = logN ^ 1080 := by ring
  have hlog97 : logN ≤ logN ^ 97 := by
    calc logN = logN ^ 1 := (pow_one _).symm
      _ ≤ logN ^ 97 := pow_le_pow_right₀ hlog_gt1.le (by decide)
  have h32 : 16 * C_cube / logN ≤ c0 / 2 := by
    rw [div_le_iff₀ hlog_pos]
    have hmul : 32 * C_cube ≤ logN * c0 := (div_le_iff₀ hc0_pos).mp hlog_ge
    linarith
  calc Q ^ 5 * (16 * Q ^ 4 / N * (C_cube * N ^ 3 / logN ^ 1177))
      = (16 * C_cube * N ^ 2) * (Q ^ 9 / logN ^ 1177) := by
        field_simp [hNpos.ne']
    _ ≤ (16 * C_cube * N ^ 2) * (logN ^ 1080 / logN ^ 1177) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right hQ9 (by positivity)
    _ = (16 * C_cube / logN ^ 97) * N ^ 2 := by
        have hpow : logN ^ 1177 = logN ^ 1080 * logN ^ 97 := by rw [← pow_add]
        rw [hpow]; field_simp [hlog_pos.ne']
    _ ≤ (16 * C_cube / logN) * N ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog97
    _ ≤ (c0 / 2) * N ^ 2 := mul_le_mul_of_nonneg_right h32 (sq_nonneg _)

/-- Main Pillar 1 theorem: unconditional lower bound on the 4D major-arc integral
assuming `BoxSiegelWalfiszProp`. -/
theorem major_arcs_lower_bound (hSW : BoxSiegelWalfiszProp) :
    ∃ c_maj : ℝ, 0 < c_maj ∧ ∃ N_maj : ℕ, 10 ^ 8 ≤ N_maj ∧
      ∀ z : Cyc5, IsPrimary z → N_maj ≤ cyc5Norm z →
        c_maj * (cyc5Norm z : ℝ) ^ 2 ≤
          (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
            if (t0, t1, t2, t3) ∈ majorUnion (circleQ z) (circleDelta z)
            then (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z
            else 0).re := by
  have hrho : 0 < cyc5Rho := cyc5Rho_pos
  obtain ⟨C_SW, hCSW_pos, N_SW, _, hSW_bound⟩ := hSW 7000 120
  let c0 : ℝ := 1 / (10 * cyc5Rho ^ 3 * (10 ^ 16 : ℝ))
  have hc0_pos : 0 < c0 := by unfold c0; positivity
  let c_maj : ℝ := c0 / 2
  have hcmaj_pos : 0 < c_maj := by positivity
  let C_app : ℝ := 60 * (1 + 1 / cyc5Rho) + 16 * C_SW + 1
  have hCapp_pos : 0 < C_app := by unfold C_app; positivity
  let C_cube : ℝ := C_app * (1 + 1 / cyc5Rho + 1 / cyc5Rho ^ 2)
  have hCcube_pos : 0 < C_cube := by unfold C_cube; positivity
  obtain ⟨N1, _, hN1⟩ := maj_exists_log_pow_le 1 one_pos 1300 (1 / 4 : ℝ) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := maj_exists_log_pow_le (18 * 10 ^ 6) (by positivity) 1661 1 one_pos
  obtain ⟨N3, _, hN3⟩ := maj_exists_log_pow_le 4 (by norm_num) 360 (1 / 4 : ℝ) (by norm_num)
  let N_log : ℕ := max (10 ^ 12) (Nat.ceil (Real.exp ((32 * C_cube / c0) + 10)) + 1)
  let N_maj : ℕ := max (max N_SW N_log) (max (max N1 N2) N3)
  have hNmaj_ge : 10 ^ 8 ≤ N_maj := by
    have : 10 ^ 8 ≤ N_log := le_trans (by decide : 10 ^ 8 ≤ 10 ^ 12) (le_max_left _ _)
    exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨c_maj, hcmaj_pos, N_maj, hNmaj_ge, fun z hz hNz => ?_⟩
  set N := cyc5Norm z
  set Q := circleQ z
  set δ := circleDelta z
  have hN_SW : N_SW ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNz
  have hN_log : N_log ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNz
  have hN_1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hNz
  have hN_2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hNz
  have hN_3 : N3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNz
  have hN12 : 10 ^ 12 ≤ N := le_trans (le_max_left _ _) hN_log
  have hN8 : 10 ^ 8 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hlog_ge_10 : (32 * C_cube / c0) + 10 ≤ Real.log (N : ℝ) := by
    have hce : Real.exp ((32 * C_cube / c0) + 10) ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (Real.exp ((32 * C_cube / c0) + 10)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (by omega : Nat.ceil (Real.exp ((32 * C_cube / c0) + 10)) ≤ N_log) hN_log
      exact (Nat.le_ceil _).trans h1
    rw [← Real.log_exp ((32 * C_cube / c0) + 10)]
    exact Real.log_le_log (Real.exp_pos _) hce
  have hlog_gt1 : (1 : ℝ) < Real.log (N : ℝ) := by
    have : 0 < 32 * C_cube / c0 := by positivity
    linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have : 0 < 32 * C_cube / c0 := by positivity
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hQ_ge : 10 ^ 10 ≤ Q := by
    unfold Q circleQ
    refine Nat.le_floor ?_
    have h2 : (2 : ℝ) ^ 120 ≤ (Real.log (N : ℝ)) ^ 120 := pow_le_pow_left₀ (by norm_num) hlog_ge2 120
    have h10 : ((10 ^ 10 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 120 := by norm_num
    exact h10.trans h2
  have hQ1 : 1 ≤ Q := by omega
  have hQ_le : (Q : ℝ) ≤ (Real.log (N : ℝ)) ^ 120 := Nat.floor_le (by positivity)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hδ_pos : 0 < δ := by unfold δ circleDelta; exact div_pos hQpos (Real.rpow_pos_of_pos hNpos _)
  have hsep_half : 2 * δ < 1 / (Q : ℝ) ^ 2 ∧ δ < 1 / 2 := by
    unfold δ circleDelta
    exact maj_sep_aux 120 (by exact_mod_cast hQ1) (Real.rpow_pos_of_pos hNpos _) hlog_pos
      hQ_le (hN3 N hN_3)
  have hsep : 2 * δ < 1 / (Q : ℝ) ^ 2 := hsep_half.1
  have hδ_half : δ < 1 / 2 := hsep_half.2
  let F : ℝ → ℝ → ℝ → ℝ → ℂ := fun t0 t1 t2 t3 =>
    (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z
  have hF_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    maj_continuous_integrand z
  have hper_S : ∀ k0 k1 k2 k3 : ℤ, ∀ t0 t1 t2 t3 : ℝ,
      primeExpSum z (t0 + k0) (t1 + k1) (t2 + k2) (t3 + k3) = primeExpSum z t0 t1 t2 t3 := by
    intro k0 k1 k2 k3 t0 t1 t2 t3
    unfold primeExpSum
    refine Finset.sum_congr rfl fun x _ => by rw [e4_add_int]
  have hper_e : ∀ k0 k1 k2 k3 : ℤ, ∀ t0 t1 t2 t3 : ℝ,
      e4 (-(t0 + k0)) (-(t1 + k1)) (-(t2 + k2)) (-(t3 + k3)) z = e4 (-t0) (-t1) (-t2) (-t3) z := by
    intro k0 k1 k2 k3 t0 t1 t2 t3
    have h : ∀ u : ℝ, ∀ k : ℤ, -(u + (k : ℝ)) = -u + ((-k : ℤ) : ℝ) := fun u k => by push_cast; ring
    rw [h t0 k0, h t1 k1, h t2 k2, h t3 k3, e4_add_int]
  have hF_per0 : ∀ t0 t1 t2 t3, F (t0 + 1) t1 t2 t3 = F t0 t1 t2 t3 := fun t0 t1 t2 t3 => by
    simp only [F]
    have h1 := hper_S 1 0 0 0 t0 t1 t2 t3
    have h2 := hper_e 1 0 0 0 t0 t1 t2 t3
    simp only [Int.cast_one, Int.cast_zero, add_zero] at h1 h2
    rw [h1, h2]
  have hF_per1 : ∀ t0 t1 t2 t3, F t0 (t1 + 1) t2 t3 = F t0 t1 t2 t3 := fun t0 t1 t2 t3 => by
    simp only [F]
    have h1 := hper_S 0 1 0 0 t0 t1 t2 t3
    have h2 := hper_e 0 1 0 0 t0 t1 t2 t3
    simp only [Int.cast_one, Int.cast_zero, add_zero] at h1 h2
    rw [h1, h2]
  have hF_per2 : ∀ t0 t1 t2 t3, F t0 t1 (t2 + 1) t3 = F t0 t1 t2 t3 := fun t0 t1 t2 t3 => by
    simp only [F]
    have h1 := hper_S 0 0 1 0 t0 t1 t2 t3
    have h2 := hper_e 0 0 1 0 t0 t1 t2 t3
    simp only [Int.cast_one, Int.cast_zero, add_zero] at h1 h2
    rw [h1, h2]
  have hF_per3 : ∀ t0 t1 t2 t3, F t0 t1 t2 (t3 + 1) = F t0 t1 t2 t3 := fun t0 t1 t2 t3 => by
    simp only [F]
    have h1 := hper_S 0 0 0 1 t0 t1 t2 t3
    have h2 := hper_e 0 0 0 1 t0 t1 t2 t3
    simp only [Int.cast_one, Int.cast_zero, add_zero] at h1 h2
    rw [h1, h2]
  have hsum_eq := maj_integral_majorUnion_eq_sum hQ1 hδ_pos hδ_half hsep
    hF_cont hF_per0 hF_per1 hF_per2 hF_per3
  change c_maj * (N : ℝ) ^ 2 ≤
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      if (t0, t1, t2, t3) ∈ majorUnion Q δ then F t0 t1 t2 t3 else 0).re
  rw [hsum_eq]
  let MainTerm : ℂ := (1 / (cyc5Rho : ℂ) ^ 3) * sing_series Q z * sing_integral4D z δ
  have hmain_eq : MainTerm =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ majorCenters q,
        ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
          ((1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) *
            sing_localGaussSum q a.1 a.2.1 a.2.2.1 a.2.2.2 *
            sing_boxKernel z β0 β1 β2 β3) ^ 3 *
            e4 (-((a.1 : ℝ) / q + β0)) (-((a.2.1 : ℝ) / q + β1))
               (-((a.2.2.1 : ℝ) / q + β2)) (-((a.2.2.2 : ℝ) / q + β3)) z := by
    simp only [MainTerm, sing_series, sing_term, Finset.mul_sum, Finset.sum_mul, sing_integral4D]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    simp_rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β0 _ =>
      intervalIntegral.integral_congr fun β1 _ =>
      intervalIntegral.integral_congr fun β2 _ =>
      intervalIntegral.integral_congr fun β3 _ => ?_
    have he4 : e4 (-((a.1 : ℝ) / q + β0)) (-((a.2.1 : ℝ) / q + β1))
          (-((a.2.2.1 : ℝ) / q + β2)) (-((a.2.2.2 : ℝ) / q + β3)) z =
        e4 (-((a.1 : ℝ) / q)) (-((a.2.1 : ℝ) / q)) (-((a.2.2.1 : ℝ) / q)) (-((a.2.2.2 : ℝ) / q)) z *
        e4 (-β0) (-β1) (-β2) (-β3) z := by
      unfold e4; rw [← e1_add]; congr 1; ring
    rw [he4]; ring
  have hlog1300 : (Real.log (N : ℝ)) ^ 1300 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using hN1 N hN_1
  have hncop_le : 2 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 480 * (Real.log (N : ℝ) + 2) ^ 2 ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ 1179 := by
    have hadd : (Real.log (N : ℝ) + 2) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : Real.log (N : ℝ) + 2 ≤ 3 * Real.log (N : ℝ) := by linarith
      calc (Real.log (N : ℝ) + 2) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
        _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
    have hmul : 2 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 480 * (Real.log (N : ℝ) + 2) ^ 2 ≤
        18 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 482 := by
      have : 2 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 480 * (9 * (Real.log (N : ℝ)) ^ 2) =
          18 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 482 := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hadd (by positivity)
    have hN2' : 18 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 1661 ≤ (N : ℝ) := by
      simpa using hN2 N hN_2
    rw [le_div_iff₀ (by positivity)]
    calc (2 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 480 * (Real.log (N : ℝ) + 2) ^ 2) *
          (Real.log (N : ℝ)) ^ 1179
        ≤ (18 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 482) * (Real.log (N : ℝ)) ^ 1179 :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 18 * 10 ^ 6 * (Real.log (N : ℝ)) ^ 1661 := by ring
      _ ≤ (N : ℝ) := hN2'
  have herr_total :
      ‖(∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ majorCenters q,
          ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
            F ((a.1 : ℝ) / q + β0) ((a.2.1 : ℝ) / q + β1)
              ((a.2.2.1 : ℝ) / q + β2) ((a.2.2.2 : ℝ) / q + β3)) - MainTerm‖ ≤
      (c0 / 2) * (N : ℝ) ^ 2 := by
    rw [hmain_eq, ← Finset.sum_sub_distrib]
    have hmc_card : ∀ q ∈ Finset.Icc 1 Q, ((majorCenters q).card : ℝ) ≤ (Q : ℝ) ^ 4 := by
      intro q hq
      have hle1 : (majorCenters q).card ≤ q ^ 4 := by
        unfold majorCenters
        refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
        simp only [Finset.card_product, Finset.card_range]
        exact le_of_eq (by ring)
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
      exact_mod_cast hle1.trans (Nat.pow_le_pow_left hqQ 4)
    have hsum_err :
        ‖∑ q ∈ Finset.Icc 1 Q, ((∑ a ∈ majorCenters q,
            ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
              F ((a.1 : ℝ) / q + β0) ((a.2.1 : ℝ) / q + β1)
                ((a.2.2.1 : ℝ) / q + β2) ((a.2.2.2 : ℝ) / q + β3)) -
          ∑ a ∈ majorCenters q,
            ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
              ((1 / ((cyc5Rho : ℂ) * (cTotientNat q : ℂ))) *
                sing_localGaussSum q a.1 a.2.1 a.2.2.1 a.2.2.2 *
                sing_boxKernel z β0 β1 β2 β3) ^ 3 *
                e4 (-((a.1 : ℝ) / q + β0)) (-((a.2.1 : ℝ) / q + β1))
                   (-((a.2.2.1 : ℝ) / q + β2)) (-((a.2.2.2 : ℝ) / q + β3)) z)‖ ≤
        (Q : ℝ) ^ 5 * ((2 * δ) ^ 4 * (C_cube * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 1177)) := by
      calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ majorCenters q,
              ((2 * δ) ^ 4 * (C_cube * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 1177)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [Finset.mem_Icc] at hq
            exact maj_arc_cube_diff_le hz hN8 hCSW_pos (hSW_bound z hz hN_SW)
              hlog1300 hncop_le hδ_pos hq.1 hq.2 a
        _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (Q : ℝ) ^ 4 *
              ((2 * δ) ^ 4 * (C_cube * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 1177)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hmc_card q hq) (by positivity)
        _ = ((Finset.Icc 1 Q).card : ℝ) * ((Q : ℝ) ^ 4 *
              ((2 * δ) ^ 4 * (C_cube * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 1177))) := by simp
        _ = (Q : ℝ) ^ 5 * ((2 * δ) ^ 4 * (C_cube * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 1177)) := by
            simp only [Nat.card_Icc, Nat.add_sub_cancel]; ring
    refine hsum_err.trans ?_
    have h2δ4 : (2 * δ) ^ 4 = 16 * (Q : ℝ) ^ 4 / (N : ℝ) := by
      unfold δ circleDelta
      rw [← mul_div_assoc, div_pow, mul_pow, hr4]
      ring
    rw [h2δ4]
    exact maj_total_err_aux (Nat.cast_nonneg Q) hNpos hlog_gt1 hCcube_pos hc0_pos
      hQ_le (by linarith [hlog_ge_10])
  have hmain_lo : c0 * (N : ℝ) ^ 2 ≤ MainTerm.re :=
    maj_main_term_lower z hN12 hQ_ge hδ_pos hδ_half.le
  have hre_diff :
      |(∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ majorCenters q,
          ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
            F ((a.1 : ℝ) / q + β0) ((a.2.1 : ℝ) / q + β1)
              ((a.2.2.1 : ℝ) / q + β2) ((a.2.2.2 : ℝ) / q + β3)).re - MainTerm.re| ≤
      (c0 / 2) * (N : ℝ) ^ 2 := by
    have := Complex.abs_re_le_norm ((∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ majorCenters q,
          ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
            F ((a.1 : ℝ) / q + β0) ((a.2.1 : ℝ) / q + β1)
              ((a.2.2.1 : ℝ) / q + β2) ((a.2.2.2 : ℝ) / q + β3)) - MainTerm)
    simpa using this.trans herr_total
  have hlo_act := (abs_le.mp hre_diff).1
  change (c0 / 2) * (N : ℝ) ^ 2 ≤ _
  linarith

end Cyc5Mitsui
