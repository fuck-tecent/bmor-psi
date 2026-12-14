import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDecouplingBlocksFI

/-!
# Master Type II Decoupling Reduction to Dyadic Boxes (`frozen_main_of_typeII_box`)

Splits the decoupling of `buchstabTerm Δ N V u` and `harmanBoundary z₀ A V` into two
standalone modular theorems (`buchstabTerm_decouple_bound` and `harmanBoundary_decouple_bound`)
parameterized by a lightweight `DecoupleEnv`, and assembles
`frozen_main_of_typeII_box : TypeIIBoxBoundFI → FrozenMainStatementFI`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- Bundled analytic scale and Type I hypotheses at a fixed `(x, δ, z₀)` for modular decoupling
of `buchstabTerm` and `harmanBoundary`. -/
structure DecoupleEnv (x δ C_ext C_cw : ℝ) (z₀ : ℕ) : Prop where
  hδ_pos : 0 < δ
  hδ_le40 : δ ≤ 1 / 40
  hCext_pos : 0 < C_ext
  hCcw_pos : 0 < C_cw
  hx_exp1600 : Real.exp 1600 ≤ x
  hx_pos : 0 < x
  hx1 : (1 : ℝ) ≤ x
  hx4096 : (4096 : ℝ) ≤ x
  hL_ge2000 : (2000 : ℝ) ≤ Real.log x
  hL_pos : 0 < Real.log x
  hz16 : 16 ≤ z₀
  hz_le_A : z₀ ≤ ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊
  hA_le_V : ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊ ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  hV_le_u : ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  hu_le_N : ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ ≤ ⌊x⌋₊
  hN_ge1 : 1 ≤ ⌊x⌋₊
  hV_lb : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ)
  hV_ge3 : 3 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  hY_lt_V : ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ < ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  hη_pos : 0 < 1 / (Real.log x) ^ 4
  hη_le : 1 / (Real.log x) ^ 4 ≤ 1 / 1000
  h2η_le_z0 : 2 / (1 / (Real.log x) ^ 4) ≤ (z₀ : ℝ)
  h2η_le_V : 2 / (1 / (Real.log x) ^ 4) ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ)
  hlogN_le : Real.log (⌊x⌋₊ : ℝ) + 1 ≤ 2 * Real.log x
  hx373_le : x ^ ((373 : ℝ) / 500) ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 2
  hx58_le : x ^ ((5 : ℝ) / 8) ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 2
  hK_le : ∀ b : ℕ, 1 ≤ b → b ≤ ⌊x⌋₊ + 1 →
      ((⌊(2 / (1 / (Real.log x) ^ 4)) * Real.log (b : ℝ)⌋₊ + 2 : ℕ) : ℝ) ≤ 3 * (Real.log x) ^ 5
  hSmall_win : ∀ S : Finset ℕ,
      (∀ d ∈ S, 1 ≤ d ∧ d ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ ∧ Squarefree d ∧ Odd d) →
      ∑ d ∈ S, ∑ m ∈ Finset.Icc 1 (⌊x / (Real.log x) ^ 8⌋₊ / d),
          ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) ≤
        (C_ext + C_cw + 10) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 2)
  hHyp_win : ∀ S : Finset ℕ,
      (∀ d ∈ S, 1 ≤ d ∧ d ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ ∧ Squarefree d ∧ Odd d) →
      ∑ d ∈ S, ∑ m ∈ Finset.Icc (⌊(1 - 4 * (1 / (Real.log x) ^ 4)) * x⌋₊ / d + 1) (⌊x⌋₊ / d),
          ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) ≤
        (2 * C_ext + 2 * C_cw + 40) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 2)
  hSmooth_win :
      ∑ d ∈ (harmanBoundary z₀ ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊).filter
          (fun d => maxPrimeFac d ≤ ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊),
        |(-(ArithmeticFunction.moebius d : ℝ)) *
          siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ d d.minFac| ≤
        (C_ext + C_cw + 2) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 2)
  hblk_inc : ∀ D₀ D₁ d : ℕ, 1 ≤ D₀ → D₀ ≤ D₁ →
      (D₁ : ℝ) ≤ (1 + 2 * (1 / (Real.log x) ^ 4)) * (D₀ : ℝ) →
      D₀ ≤ d → d ≤ D₁ →
      ⌊x / ((D₁ : ℝ) * (Real.log x) ^ 8)⌋₊ ≤ ⌊x / (Real.log x) ^ 8⌋₊ / d ∧
      ⌊(1 - 4 * (1 / (Real.log x) ^ 4)) * x⌋₊ / d ≤ ⌊x⌋₊ / D₁ ∧
      ⌊x / ((D₁ : ℝ) * (Real.log x) ^ 8)⌋₊ ≤ ⌊x⌋₊ / D₁
  hBox_x : ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
      ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
      D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
      1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
      D₁ * M₁ ≤ ⌊x⌋₊ →
      x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
      (∀ m, |β m| ≤ 1) →
      |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20

/-! ### Section 1: Decoupling `buchstabTerm Δ N V u` -/

set_option maxHeartbeats 600000 in
theorem buchstabTerm_decouple_bound {x δ C_ext C_cw : ℝ} {z₀ : ℕ}
    (env : DecoupleEnv x δ C_ext C_cw z₀) :
    |buchstabTerm (fun n => (fiOddRep n : ℝ) - fiCompWeight n)
        ⌊x⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊| ≤
      (3 * C_ext + 3 * C_cw + 10000) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 2) := by
  classical
  set L : ℝ := Real.log x
  set N : ℕ := ⌊x⌋₊
  set V : ℕ := ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  set u : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set Y : ℕ := ⌊Real.exp (L ^ ((2 : ℝ) / 3))⌋₊
  set η : ℝ := 1 / L ^ 4
  set y_sm : ℝ := x / L ^ 8
  set y_hyp : ℝ := (1 - 4 * η) * x
  let Δ : ℕ → ℝ := fun n => (fiOddRep n : ℝ) - fiCompWeight n
  have hL_pos : 0 < L := env.hL_pos
  have hη_pos : 0 < η := env.hη_pos
  have hη_le : η ≤ 1 / 1000 := env.hη_le
  have hη_le1 : η ≤ 1 := hη_le.trans (by norm_num)
  have hV1 : 1 ≤ V := by have := env.hV_ge3; omega
  set K_p : ℕ := ⌊(2 / η) * Real.log (u : ℝ)⌋₊ + 2
  set P_p : ℕ → ℕ := geomPt V u η
  have hP0 : P_p 0 = V := geomPt_zero env.hV_le_u
  have hPK : P_p K_p = u :=
    geomPt_end_eq hV1 env.hV_le_u hη_pos hη_le1 (by
      have := Nat.lt_floor_add_one ((2 / η) * Real.log (u : ℝ))
      dsimp only [K_p]; push_cast; linarith)
  set S_pr : Finset ℕ := (Finset.Icc V (u - 1)).filter Nat.Prime
  have hSpr_spec : ∀ d ∈ S_pr, 1 ≤ d ∧ d ≤ u ∧ Squarefree d ∧ Odd d := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, hpr⟩
    rcases Finset.mem_Icc.mp hdI with ⟨h1, h2⟩
    have hV3 := env.hV_ge3
    exact ⟨by omega, by omega, hpr.squarefree, hpr.odd_of_ne_two (by omega)⟩
  have hbt_part : buchstabTerm Δ N V u =
      ∑ k ∈ Finset.range K_p,
        ∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime,
          siftedCongSum Δ N p p := by
    unfold buchstabTerm
    have h1 := sum_Icc_eq_sum_monotone_blocks P_p (geomPt_mono hη_pos.le) (by rw [hP0]; omega) K_p
      (fun p => if p.Prime then siftedCongSum Δ N p p else 0)
    rw [hP0, hPK] at h1
    rw [Finset.sum_filter, h1]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_filter]
  have hper_k : ∀ k ∈ Finset.range K_p,
      |∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime, siftedCongSum Δ N p p| ≤
        (∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime,
          ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m))) +
        (∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime,
          ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / p + 1) (N / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m))) +
        2 * (x ^ ((3 : ℝ) / 4) / L ^ 19) +
        1600 * η * x ^ ((3 : ℝ) / 4) *
          (∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime, (fiModelWeight p : ℝ) / (p : ℝ)) := by
    intro k _
    by_cases hlt : P_p k < P_p (k + 1)
    · set D₀ := P_p k
      set D₁ := P_p (k + 1) - 1
      set S_k := (Finset.Icc D₀ D₁).filter Nat.Prime
      have hD₀_ge_V : V ≤ D₀ := a_le_geomPt env.hV_le_u hη_pos.le k
      have hD₁_le_u : D₁ ≤ u := by
        have h1 : P_p (k + 1) ≤ u := geomPt_le_b V u η (k + 1)
        exact le_trans (Nat.sub_le _ 1) h1
      have hrat : (D₁ : ℝ) ≤ (1 + 2 * η) * (D₀ : ℝ) := by
        have h1 := geomPt_step_ratio env.hV_le_u hη_pos hη_le1 env.h2η_le_V k
        exact (by exact_mod_cast Nat.sub_le _ 1 : (D₁ : ℝ) ≤ (P_p (k + 1) : ℝ)).trans h1
      have hD_dy : D₁ ≤ 2 * D₀ := by
        have hR : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by nlinarith only [hrat, hη_le, Nat.cast_nonneg (α := ℝ) D₀]
        exact_mod_cast hR
      set M_lo : ℕ := ⌊x / ((D₁ : ℝ) * L ^ 8)⌋₊ + 1
      set M_hi : ℕ := N / D₁
      have hMlo_sub : M_lo - 1 = ⌊x / ((D₁ : ℝ) * L ^ 8)⌋₊ := Nat.add_sub_cancel _ 1
      have hsp_sum :
          (∑ p ∈ S_k, siftedCongSum Δ N p p) =
          (∑ p ∈ S_k, ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough p), Δ (p * m)) +
          (∑ p ∈ S_k, (1 : ℝ) * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough p), Δ (p * m)) +
          (∑ p ∈ S_k, ∑ m ∈ (Finset.Icc (M_hi + 1) (N / p)).filter (isRough p), Δ (p * m)) := by
        simp_rw [one_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p hp
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp0, hp1⟩
        have hinc := env.hblk_inc D₀ D₁ p (by omega) (by omega) hrat hp0 hp1
        exact siftedCongSum_split_three Δ N p p M_lo M_hi (by omega) (hMlo_sub.symm ▸ hinc.2.2)
          (Nat.div_le_div_left hp1 (by omega))
      have hsm_le :
          |∑ p ∈ S_k, ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough p), Δ (p * m)| ≤
          ∑ p ∈ S_k, ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp0, hp1⟩
        have hinc := env.hblk_inc D₀ D₁ p (by omega) (by omega) hrat hp0 hp1
        calc |∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough p), Δ (p * m)|
            ≤ ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough p), |Δ (p * m)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m)) :=
              Finset.sum_le_sum (fun m _ => by
                dsimp only [Δ]; rw [abs_le]
                constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fiOddRep (p * m)), fiCompWeight_nonneg (p * m)])
          _ ≤ ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m)) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
                  le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (hMlo_sub.symm ▸ hinc.1)⟩)
                (fun m _ _ => add_nonneg (Nat.cast_nonneg _) (fiCompWeight_nonneg _))
      have hhyp_le :
          |∑ p ∈ S_k, ∑ m ∈ (Finset.Icc (M_hi + 1) (N / p)).filter (isRough p), Δ (p * m)| ≤
          ∑ p ∈ S_k, ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / p + 1) (N / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp0, hp1⟩
        have hinc := env.hblk_inc D₀ D₁ p (by omega) (by omega) hrat hp0 hp1
        calc |∑ m ∈ (Finset.Icc (M_hi + 1) (N / p)).filter (isRough p), Δ (p * m)|
            ≤ ∑ m ∈ (Finset.Icc (M_hi + 1) (N / p)).filter (isRough p), |Δ (p * m)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ (Finset.Icc (M_hi + 1) (N / p)).filter (isRough p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m)) :=
              Finset.sum_le_sum (fun m _ => by
                dsimp only [Δ]; rw [abs_le]
                constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fiOddRep (p * m)), fiCompWeight_nonneg (p * m)])
          _ ≤ ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / p + 1) (N / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m)) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm => Finset.mem_Icc.mpr ⟨le_trans (Nat.add_le_add_right hinc.2.1 1)
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
                  (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩)
                (fun m _ _ => add_nonneg (Nat.cast_nonneg _) (fiCompWeight_nonneg _))
      have hpf_eq : (fun d : ℕ => if d ∈ S_k then (1 : ℝ) else 0) =
          (fun d : ℕ => if D₀ ≤ d ∧ d ≤ D₁ ∧ d.Prime then (1 : ℝ) else 0) := by
        ext d; simp only [S_k, Finset.mem_filter, Finset.mem_Icc, and_assoc]
      have hpf : PrimeFactoredCoeff Y D₀ D₁ (fun d => if d ∈ S_k then (1 : ℝ) else 0) := by
        rw [hpf_eq]
        have hV3 := env.hV_ge3
        exact primes_primeFactored (lt_of_lt_of_le env.hY_lt_V hD₀_ge_V) (by omega) (by omega)
      have hmid_le := block_decouple_bound env.hx_exp1600 env.hBox_x (Q₀ := D₀) (Q₁ := P_p (k + 1))
        (S_blk := S_k) (w := fun _ => 1) (q := fun p => p)
        hD₀_ge_V (by omega) hD_dy hD₁_le_u (by omega) (Finset.filter_subset _ _)
        (fun d hd => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
        (fun _ _ => by norm_num)
        (fun d hd => by
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨h1, h2⟩
          exact ⟨h1, le_trans h2 (Nat.sub_le _ 1)⟩)
        (by omega) hpf hpf
      have hharm := sum_inv_geomBlock_le hV1 env.hV_le_u hη_pos hη_le1 env.h2η_le_V k
      have hmid_simp :
          800 * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_k, (fiModelWeight p : ℝ) / (p : ℝ)) *
            (∑ p ∈ Finset.Icc D₀ (P_p (k + 1) - 1), (1 : ℝ) / (p : ℝ)) ≤
          1600 * η * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_k, (fiModelWeight p : ℝ) / (p : ℝ)) := by
        have hx_pos := env.hx_pos
        have hnn : 0 ≤ 800 * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_k, (fiModelWeight p : ℝ) / (p : ℝ)) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
        calc 800 * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_k, (fiModelWeight p : ℝ) / (p : ℝ)) *
              (∑ p ∈ Finset.Icc D₀ (P_p (k + 1) - 1), (1 : ℝ) / (p : ℝ))
            ≤ 800 * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_k, (fiModelWeight p : ℝ) / (p : ℝ)) * (2 * η) :=
              mul_le_mul_of_nonneg_left hharm hnn
          _ = 1600 * η * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_k, (fiModelWeight p : ℝ) / (p : ℝ)) := by ring
      rw [hsp_sum]
      have ht1 := abs_add_le
        ((∑ p ∈ S_k, ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough p), Δ (p * m)) +
         (∑ p ∈ S_k, (1 : ℝ) * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough p), Δ (p * m)))
        (∑ p ∈ S_k, ∑ m ∈ (Finset.Icc (M_hi + 1) (N / p)).filter (isRough p), Δ (p * m))
      have ht2 := abs_add_le
        (∑ p ∈ S_k, ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough p), Δ (p * m))
        (∑ p ∈ S_k, (1 : ℝ) * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough p), Δ (p * m))
      linarith
    · have hPk1 : 1 ≤ P_p k := le_trans hV1 (a_le_geomPt env.hV_le_u hη_pos.le k)
      have hemp : Finset.Icc (P_p k) (P_p (k + 1) - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [hemp, Finset.filter_empty, Finset.sum_empty, abs_zero, zero_add, mul_zero]
      have hx_pos := env.hx_pos; positivity
  have hreasm : ∀ f : ℕ → ℝ,
      (∑ k ∈ Finset.range K_p, ∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime, f p) =
      ∑ p ∈ S_pr, f p := by
    intro f
    have h1 := sum_Icc_eq_sum_monotone_blocks P_p (geomPt_mono hη_pos.le) (by rw [hP0]; omega) K_p
      (fun p => if p.Prime then f p else 0)
    rw [hP0, hPK] at h1
    have hlhs : (∑ p ∈ Finset.Icc V (u - 1), if p.Prime then f p else 0) = ∑ p ∈ S_pr, f p :=
      (Finset.sum_filter _ _).symm
    rw [← hlhs, h1]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_filter]
  have hsum_mw : ∑ p ∈ S_pr, (fiModelWeight p : ℝ) / (p : ℝ) ≤ 4 * L ^ 2 := by
    calc ∑ p ∈ S_pr, (fiModelWeight p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ S_pr, (p.divisors.card : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum (fun p _ => div_le_div_of_nonneg_right
            (by exact_mod_cast fiModelWeight_le_divisors_card p) (Nat.cast_nonneg p))
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => Finset.mem_Icc.mpr ⟨(hSpr_spec p hp).1, le_trans (hSpr_spec p hp).2.1 env.hu_le_N⟩)
            (fun _ _ _ => by positivity)
      _ ≤ (Real.log (N : ℝ) + 1) ^ 2 := sum_divisors_div_le N env.hN_ge1
      _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀
          (by have := Real.log_nonneg (by exact_mod_cast env.hN_ge1 : (1 : ℝ) ≤ (N : ℝ)); linarith)
          env.hlogN_le 2
      _ = 4 * L ^ 2 := by ring
  have hKp_le : (K_p : ℝ) ≤ 3 * L ^ 5 := env.hK_le u (le_trans hV1 env.hV_le_u) (by have := env.hu_le_N; omega)
  have hx_pos := env.hx_pos
  have hL_ge2000 := env.hL_ge2000
  have hbox_tot : (K_p : ℝ) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19)) ≤ 6 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
    have hL14 : L ^ 2 ≤ L ^ 14 := by
      have : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ (by linarith)
      calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L ^ 12 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = L ^ 14 := by ring
    calc (K_p : ℝ) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19))
        ≤ (3 * L ^ 5) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19)) := mul_le_mul_of_nonneg_right hKp_le (by positivity)
      _ = 6 * (x ^ ((3 : ℝ) / 4) / L ^ 14) := by field_simp [hL_pos.ne']; ring
      _ ≤ 6 * (x ^ ((3 : ℝ) / 4) / L ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hL14) (by norm_num)
  have hrough_tot : 1600 * η * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_pr, (fiModelWeight p : ℝ) / (p : ℝ)) ≤
      6400 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
    calc 1600 * η * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_pr, (fiModelWeight p : ℝ) / (p : ℝ))
        ≤ 1600 * (1 / L ^ 4) * x ^ ((3 : ℝ) / 4) * (4 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_mw (by positivity)
      _ = 6400 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by field_simp [hL_pos.ne']; ring
  rw [hbt_part]
  calc |∑ k ∈ Finset.range K_p, ∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime, siftedCongSum Δ N p p|
      ≤ ∑ k ∈ Finset.range K_p,
          |∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime, siftedCongSum Δ N p p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K_p,
          ((∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime,
              ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m))) +
           (∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime,
              ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / p + 1) (N / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m))) +
           2 * (x ^ ((3 : ℝ) / 4) / L ^ 19) +
           1600 * η * x ^ ((3 : ℝ) / 4) *
             (∑ p ∈ (Finset.Icc (P_p k) (P_p (k + 1) - 1)).filter Nat.Prime, (fiModelWeight p : ℝ) / (p : ℝ))) :=
        Finset.sum_le_sum hper_k
    _ = (∑ p ∈ S_pr, ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m))) +
        (∑ p ∈ S_pr, ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / p + 1) (N / p), ((fiOddRep (p * m) : ℝ) + fiCompWeight (p * m))) +
        (K_p : ℝ) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19)) +
        1600 * η * x ^ ((3 : ℝ) / 4) * (∑ p ∈ S_pr, (fiModelWeight p : ℝ) / (p : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hreasm, hreasm]
        congr 1
        · congr 1
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        · rw [← Finset.mul_sum, hreasm]
    _ ≤ (3 * C_ext + 3 * C_cw + 10000) * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
        have h1 := env.hSmall_win S_pr hSpr_spec
        have h2 := env.hHyp_win S_pr hSpr_spec
        have hnn : 0 ≤ x ^ ((3 : ℝ) / 4) / L ^ 2 := by positivity
        linarith

/-! ### Section 2: Decoupling `harmanBoundary z₀ A V` -/

set_option maxHeartbeats 800000 in
theorem harmanBoundary_decouple_bound {x δ C_ext C_cw : ℝ} {z₀ : ℕ}
    (env : DecoupleEnv x δ C_ext C_cw z₀) :
    |∑ d ∈ harmanBoundary z₀ ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊,
        (-(ArithmeticFunction.moebius d : ℝ)) *
          siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ d d.minFac| ≤
      (4 * C_ext + 4 * C_cw + 10000) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 2) := by
  classical
  set L : ℝ := Real.log x
  set N : ℕ := ⌊x⌋₊
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊
  set V : ℕ := ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  set u : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set Y : ℕ := ⌊Real.exp (L ^ ((2 : ℝ) / 3))⌋₊
  set η : ℝ := 1 / L ^ 4
  set y_sm : ℝ := x / L ^ 8
  set y_hyp : ℝ := (1 - 4 * η) * x
  let Δ : ℕ → ℝ := fun n => (fiOddRep n : ℝ) - fiCompWeight n
  have hL_pos : 0 < L := env.hL_pos
  have hη_pos : 0 < η := env.hη_pos
  have hη_le : η ≤ 1 / 1000 := env.hη_le
  have hη_le1 : η ≤ 1 := hη_le.trans (by norm_num)
  have hV1 : 1 ≤ V := by have := env.hV_ge3; omega
  have hx_pos := env.hx_pos
  have hL_ge2000 := env.hL_ge2000
  set B_all := harmanBoundary z₀ A V
  set B_sm := B_all.filter (fun d => maxPrimeFac d ≤ Y)
  set B_lg := B_all.filter (fun d => Y < maxPrimeFac d)
  have hB_spec : ∀ d ∈ B_all, 1 ≤ d ∧ d ≤ u ∧ Squarefree d ∧ Odd d ∧ V ≤ d ∧ z₀ ≤ d.minFac ∧ d.minFac < A := by
    intro d hd
    have hwin := harmanBoundary_in_typeII_window env.hx4096 env.hδ_pos env.hδ_le40 hd
    rcases mem_harmanBoundary_iff.mp hd with ⟨_, hsqf, hrough, hltA, _⟩
    have hV3 := env.hV_ge3
    have hd2 : 2 ≤ d := by omega
    have hmin_ge : z₀ ≤ d.minFac := by
      by_contra hlt; push Not at hlt
      exact hrough d.minFac hlt (Nat.minFac_prime (by omega)) (Nat.minFac_dvd d)
    have hmin_lt : d.minFac < A := hltA d.minFac
      (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩)
    exact ⟨by omega, hwin.2, hsqf, odd_of_isRough_ge_three (by have := env.hz16; omega) hrough, hwin.1, hmin_ge, hmin_lt⟩
  have hsplit_B :
      (∑ d ∈ B_all, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac) =
      (∑ d ∈ B_sm, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac) +
      (∑ d ∈ B_lg, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not B_all (fun d => maxPrimeFac d ≤ Y)
      (fun d => (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac)).symm
    rw [h1]; congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d; simp only [B_lg, Finset.mem_filter, not_le]
  have hBsm_bound :
      |∑ d ∈ B_sm, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac| ≤
        (C_ext + C_cw + 2) * (x ^ ((3 : ℝ) / 4) / L ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans env.hSmooth_win
  -- Non-smooth boundary leaves `B_lg`: 2D geometric grid `(d ∈ I_j, d.minFac ∈ K_r)`
  have hBlg_bound :
      |∑ d ∈ B_lg, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac| ≤
        (3 * C_ext + 3 * C_cw + 9000) * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
    set K_d : ℕ := ⌊(2 / η) * Real.log ((u + 1 : ℕ) : ℝ)⌋₊ + 2
    set K_q : ℕ := ⌊(2 / η) * Real.log (A : ℝ)⌋₊ + 2
    set P_d : ℕ → ℕ := geomPt V (u + 1) η
    set P_q : ℕ → ℕ := geomPt z₀ A η
    have hPd0 : P_d 0 = V := geomPt_zero (by have := env.hV_le_u; omega)
    have hPdK : P_d K_d = u + 1 := geomPt_end_eq hV1 (by have := env.hV_le_u; omega) hη_pos hη_le1 (by
      have hlt := Nat.lt_floor_add_one ((2 / η) * Real.log ((u + 1 : ℕ) : ℝ))
      have hcast : (K_d : ℝ) = (⌊(2 / η) * Real.log ((u + 1 : ℕ) : ℝ)⌋₊ : ℝ) + 2 := by
        dsimp only [K_d]; exact_mod_cast rfl
      linarith)
    have hPq0 : P_q 0 = z₀ := geomPt_zero env.hz_le_A
    have hPqK : P_q K_q = A := geomPt_end_eq (by have := env.hz16; omega) env.hz_le_A hη_pos hη_le1 (by
      have := Nat.lt_floor_add_one ((2 / η) * Real.log (A : ℝ))
      dsimp only [K_q]; push_cast; linarith)
    let B_cell (j r : ℕ) : Finset ℕ :=
      B_lg.filter (fun d => P_d j ≤ d ∧ d ≤ P_d (j + 1) - 1 ∧ P_q r ≤ d.minFac ∧ d.minFac ≤ P_q (r + 1) - 1)
    have hpart_2d : ∀ f : ℕ → ℝ,
        (∑ d ∈ B_lg, f d) = ∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q, ∑ d ∈ B_cell j r, f d := by
      intro f
      have hstep1 : (∑ d ∈ B_lg, f d) =
          ∑ j ∈ Finset.range K_d, ∑ d ∈ B_lg.filter (fun d => P_d j ≤ d ∧ d ≤ P_d (j + 1) - 1), f d := by
        have h1 := sum_Icc_eq_sum_monotone_blocks P_d (geomPt_mono hη_pos.le) (by rw [hPd0]; omega) K_d
          (fun d => if d ∈ B_lg then f d else 0)
        rw [hPd0, hPdK, Nat.add_sub_cancel] at h1
        have hsub : B_lg ⊆ Finset.Icc V u := fun d hd => by
          have h := hB_spec d (Finset.mem_filter.mp hd).1; exact Finset.mem_Icc.mpr ⟨h.2.2.2.2.1, h.2.1⟩
        have hlhs : (∑ d ∈ Finset.Icc V u, if d ∈ B_lg then f d else 0) = ∑ d ∈ B_lg, f d := by
          rw [← Finset.sum_filter]
          have : (Finset.Icc V u).filter (fun d => d ∈ B_lg) = B_lg := by
            ext d; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hd => hsub hd
          rw [this]
        rw [← hlhs, h1]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc]; tauto
      rw [hstep1]
      apply Finset.sum_congr rfl; intro j _
      set B_j := B_lg.filter (fun d => P_d j ≤ d ∧ d ≤ P_d (j + 1) - 1)
      have h2 := sum_Icc_eq_sum_monotone_blocks P_q (geomPt_mono hη_pos.le) (by rw [hPq0]; have := env.hz16; omega) K_q
        (fun q => ∑ d ∈ B_j.filter (fun d => d.minFac = q), f d)
      rw [hPq0, hPqK] at h2
      have hfib : (∑ d ∈ B_j, f d) =
          ∑ q ∈ Finset.Icc z₀ (A - 1), ∑ d ∈ B_j.filter (fun d => d.minFac = q), f d := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := Finset.Icc z₀ (A - 1))]
        intro d hd
        have h := hB_spec d (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        exact Finset.mem_Icc.mpr ⟨h.2.2.2.2.2.1, by omega⟩
      rw [hfib, h2]
      apply Finset.sum_congr rfl; intro r _
      have hsub_r : ∀ d ∈ B_cell j r, d.minFac ∈ Finset.Icc (P_q r) (P_q (r + 1) - 1) := by
        intro d hd; have h := (Finset.mem_filter.mp hd).2.2.2; exact Finset.mem_Icc.mpr ⟨h.1, h.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hsub_r]
      apply Finset.sum_congr rfl; intro q hq
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d; simp only [B_cell, B_j, Finset.mem_filter]
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
      constructor
      · rintro ⟨⟨hd, hdj⟩, hmin⟩; exact ⟨⟨hd, hdj.1, hdj.2, hmin ▸ hq1, hmin ▸ hq2⟩, hmin⟩
      · rintro ⟨⟨hd, h1, h2, _, _⟩, hmin⟩; exact ⟨⟨hd, h1, h2⟩, hmin⟩
    have hper_cell : ∀ j ∈ Finset.range K_d, ∀ r ∈ Finset.range K_q,
        |∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac| ≤
          (∑ d ∈ B_cell j r, ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))) +
          (∑ d ∈ B_cell j r, ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / d + 1) (N / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))) +
          2 * (x ^ ((3 : ℝ) / 4) / L ^ 19) +
          1600 * η * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ)) := by
      intro j _ r _
      by_cases hlt_d : P_d j < P_d (j + 1)
      · by_cases hlt_q : P_q r < P_q (r + 1)
        · set D₀ := P_d j
          set D₁ := P_d (j + 1) - 1
          set Q₀ := P_q r
          set Q₁ := P_q (r + 1) - 1
          have hD₀_ge_V : V ≤ D₀ := a_le_geomPt (by have := env.hV_le_u; omega) hη_pos.le j
          have hD₁_le_u : D₁ ≤ u := by
            have h1 : P_d (j + 1) ≤ u + 1 := geomPt_le_b V (u + 1) η (j + 1)
            omega
          have hrat : (D₁ : ℝ) ≤ (1 + 2 * η) * (D₀ : ℝ) := by
            have h1 := geomPt_step_ratio (by have := env.hV_le_u; omega : V ≤ u + 1) hη_pos hη_le1 env.h2η_le_V j
            exact (by exact_mod_cast Nat.sub_le _ 1 : (D₁ : ℝ) ≤ (P_d (j + 1) : ℝ)).trans h1
          have hD_dy : D₁ ≤ 2 * D₀ := by
            have hR : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by nlinarith only [hrat, hη_le, Nat.cast_nonneg (α := ℝ) D₀]
            exact_mod_cast hR
          set M_lo : ℕ := ⌊x / ((D₁ : ℝ) * L ^ 8)⌋₊ + 1
          set M_hi : ℕ := N / D₁
          have hMlo_sub : M_lo - 1 = ⌊x / ((D₁ : ℝ) * L ^ 8)⌋₊ := Nat.add_sub_cancel _ 1
          have hsp_sum :
              (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac) =
              (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                  ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough d.minFac), Δ (d * m)) +
              (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                  ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough d.minFac), Δ (d * m)) +
              (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                  ∑ m ∈ (Finset.Icc (M_hi + 1) (N / d)).filter (isRough d.minFac), Δ (d * m)) := by
            simp_rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro d hd
            rcases (Finset.mem_filter.mp hd).2 with ⟨hd0, hd1, _, _⟩
            have hinc := env.hblk_inc D₀ D₁ d (by omega) (by omega) hrat hd0 hd1
            rw [siftedCongSum_split_three Δ N d d.minFac M_lo M_hi (by omega) (hMlo_sub.symm ▸ hinc.2.2)
              (Nat.div_le_div_left hd1 (by omega))]; ring
          have hsm_le :
              |∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                  ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough d.minFac), Δ (d * m)| ≤
              ∑ d ∈ B_cell j r, ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
            rcases (Finset.mem_filter.mp hd).2 with ⟨hd0, hd1, _, _⟩
            have hinc := env.hblk_inc D₀ D₁ d (by omega) (by omega) hrat hd0 hd1
            rw [abs_mul, abs_neg]
            refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one d)).trans ?_
            calc |∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough d.minFac), Δ (d * m)|
                ≤ ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough d.minFac), |Δ (d * m)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough d.minFac), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) :=
                  Finset.sum_le_sum (fun m _ => by
                    dsimp only [Δ]; rw [abs_le]
                    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fiOddRep (d * m)), fiCompWeight_nonneg (d * m)])
              _ ≤ ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
                      le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (hMlo_sub.symm ▸ hinc.1)⟩)
                    (fun m _ _ => add_nonneg (Nat.cast_nonneg _) (fiCompWeight_nonneg _))
          have hhyp_le :
              |∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                  ∑ m ∈ (Finset.Icc (M_hi + 1) (N / d)).filter (isRough d.minFac), Δ (d * m)| ≤
              ∑ d ∈ B_cell j r, ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / d + 1) (N / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
            rcases (Finset.mem_filter.mp hd).2 with ⟨hd0, hd1, _, _⟩
            have hinc := env.hblk_inc D₀ D₁ d (by omega) (by omega) hrat hd0 hd1
            rw [abs_mul, abs_neg]
            refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one d)).trans ?_
            calc |∑ m ∈ (Finset.Icc (M_hi + 1) (N / d)).filter (isRough d.minFac), Δ (d * m)|
                ≤ ∑ m ∈ (Finset.Icc (M_hi + 1) (N / d)).filter (isRough d.minFac), |Δ (d * m)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m ∈ (Finset.Icc (M_hi + 1) (N / d)).filter (isRough d.minFac), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) :=
                  Finset.sum_le_sum (fun m _ => by
                    dsimp only [Δ]; rw [abs_le]
                    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fiOddRep (d * m)), fiCompWeight_nonneg (d * m)])
              _ ≤ ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / d + 1) (N / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun m hm => Finset.mem_Icc.mpr ⟨le_trans (Nat.add_le_add_right hinc.2.1 1)
                        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
                      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩)
                    (fun m _ _ => add_nonneg (Nat.cast_nonneg _) (fiCompWeight_nonneg _))
          have hmem_iff : ∀ d : ℕ, d ∈ B_cell j r ↔
              (d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧ Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d) := by
            intro d; simp only [B_cell, B_lg, B_all, Finset.mem_filter]; tauto
          have hpf1_eq : (fun d => if d ∈ B_cell j r then -(ArithmeticFunction.moebius d : ℝ) else 0) =
              (fun d => if d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧ Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d
                then (if true then -(ArithmeticFunction.moebius d : ℝ) else 1) else 0) := by
            ext d; simp only [↓reduceIte, hmem_iff d]
          have hpf2_eq : (fun d => if d ∈ B_cell j r then (1 : ℝ) else 0) =
              (fun d => if d ∈ harmanBoundary z₀ A V ∧ D₀ ≤ d ∧ d ≤ D₁ ∧ Q₀ ≤ d.minFac ∧ d.minFac ≤ Q₁ ∧ Y < maxPrimeFac d
                then (if false then -(ArithmeticFunction.moebius d : ℝ) else 1) else 0) := by
            ext d; simp only [Bool.false_eq_true, ↓reduceIte, hmem_iff d]
          have hpf1 : PrimeFactoredCoeff Y D₀ D₁ (fun d => if d ∈ B_cell j r then -(ArithmeticFunction.moebius d : ℝ) else 0) := by
            rw [hpf1_eq]; exact harmanBoundary_primeFactored env.hz16 env.hA_le_V hD₀_ge_V (by omega) true
          have hpf2 : PrimeFactoredCoeff Y D₀ D₁ (fun d => if d ∈ B_cell j r then (1 : ℝ) else 0) := by
            rw [hpf2_eq]; exact harmanBoundary_primeFactored env.hz16 env.hA_le_V hD₀_ge_V (by omega) false
          have hQ0_pos : 1 ≤ Q₀ := le_trans (by have := env.hz16; omega : 1 ≤ z₀) (a_le_geomPt env.hz_le_A hη_pos.le r)
          have hmid_le := block_decouple_bound env.hx_exp1600 env.hBox_x (Q₀ := Q₀) (Q₁ := P_q (r + 1))
            (S_blk := B_cell j r) (w := fun d => -(ArithmeticFunction.moebius d : ℝ)) (q := Nat.minFac)
            hD₀_ge_V (by omega) hD_dy hD₁_le_u (by omega)
            (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hd).2.1, (Finset.mem_filter.mp hd).2.2.1⟩)
            (fun d hd => (hB_spec d (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1)
            (fun d _ => by rw [abs_neg]; exact abs_moebius_le_one d)
            (fun d hd => by
              rcases (Finset.mem_filter.mp hd).2 with ⟨_, _, hq1, hq2⟩
              exact ⟨hq1, by omega⟩)
            hQ0_pos hpf1 hpf2
          have hharm := sum_inv_geomBlock_le (by have := env.hz16; omega) env.hz_le_A hη_pos hη_le1 env.h2η_le_z0 r
          have hmid_simp :
              800 * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ)) *
                (∑ p ∈ Finset.Icc Q₀ (P_q (r + 1) - 1), (1 : ℝ) / (p : ℝ)) ≤
              1600 * η * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ)) := by
            have hnn : 0 ≤ 800 * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ)) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
            calc 800 * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ)) *
                  (∑ p ∈ Finset.Icc Q₀ (P_q (r + 1) - 1), (1 : ℝ) / (p : ℝ))
                ≤ 800 * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ)) * (2 * η) :=
                  mul_le_mul_of_nonneg_left hharm hnn
              _ = 1600 * η * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ)) := by ring
          rw [hsp_sum]
          have ht1 := abs_add_le
            ((∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough d.minFac), Δ (d * m)) +
             (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough d.minFac), Δ (d * m)))
            (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                ∑ m ∈ (Finset.Icc (M_hi + 1) (N / d)).filter (isRough d.minFac), Δ (d * m))
          have ht2 := abs_add_le
            (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                ∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough d.minFac), Δ (d * m))
            (∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) *
                ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough d.minFac), Δ (d * m))
          linarith
        · have hPq1 : 1 ≤ P_q r := le_trans (by have := env.hz16; omega : 1 ≤ z₀) (a_le_geomPt env.hz_le_A hη_pos.le r)
          have hemp : B_cell j r = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
            have := (Finset.mem_filter.mp hd).2; omega
          simp only [hemp, Finset.sum_empty, abs_zero, zero_add, mul_zero]; positivity
      · have hPd1 : 1 ≤ P_d j := le_trans hV1 (a_le_geomPt (by have := env.hV_le_u; omega) hη_pos.le j)
        have hemp : B_cell j r = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
          have := (Finset.mem_filter.mp hd).2; omega
        simp only [hemp, Finset.sum_empty, abs_zero, zero_add, mul_zero]; positivity
    have hKd_le : (K_d : ℝ) ≤ 3 * L ^ 5 := env.hK_le (u + 1) (by omega) (by have := env.hu_le_N; omega)
    have hKq_le : (K_q : ℝ) ≤ 3 * L ^ 5 := env.hK_le A (by have := env.hz16; have := env.hz_le_A; omega)
      (by have := env.hA_le_V; have := env.hV_le_u; have := env.hu_le_N; omega)
    have hBlg_spec : ∀ d ∈ B_lg, 1 ≤ d ∧ d ≤ u ∧ Squarefree d ∧ Odd d := fun d hd => by
      have h := hB_spec d (Finset.mem_filter.mp hd).1; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hsum_mw : ∑ d ∈ B_lg, (fiModelWeight d : ℝ) / (d : ℝ) ≤ 4 * L ^ 2 := by
      calc ∑ d ∈ B_lg, (fiModelWeight d : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ B_lg, (d.divisors.card : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum (fun d _ => div_le_div_of_nonneg_right
              (by exact_mod_cast fiModelWeight_le_divisors_card d) (Nat.cast_nonneg d))
        _ ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun d hd => Finset.mem_Icc.mpr ⟨(hBlg_spec d hd).1, le_trans (hBlg_spec d hd).2.1 env.hu_le_N⟩)
              (fun _ _ _ => by positivity)
        _ ≤ (Real.log (N : ℝ) + 1) ^ 2 := sum_divisors_div_le N env.hN_ge1
        _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast env.hN_ge1 : (1 : ℝ) ≤ (N : ℝ)); linarith)
            env.hlogN_le 2
        _ = 4 * L ^ 2 := by ring
    have hbox_tot : (K_d : ℝ) * (K_q : ℝ) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19)) ≤
        18 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
      have hL9 : L ^ 2 ≤ L ^ 9 := by
        have : (1 : ℝ) ≤ L ^ 7 := one_le_pow₀ (by linarith)
        calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
          _ ≤ L ^ 2 * L ^ 7 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = L ^ 9 := by ring
      calc (K_d : ℝ) * (K_q : ℝ) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19))
          ≤ (3 * L ^ 5) * (3 * L ^ 5) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKd_le hKq_le (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 18 * (x ^ ((3 : ℝ) / 4) / L ^ 9) := by field_simp [hL_pos.ne']; ring
        _ ≤ 18 * (x ^ ((3 : ℝ) / 4) / L ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hL9) (by norm_num)
    have hrough_tot : 1600 * η * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_lg, (fiModelWeight d : ℝ) / (d : ℝ)) ≤
        6400 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
      calc 1600 * η * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_lg, (fiModelWeight d : ℝ) / (d : ℝ))
          ≤ 1600 * (1 / L ^ 4) * x ^ ((3 : ℝ) / 4) * (4 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_mw (by positivity)
        _ = 6400 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by field_simp [hL_pos.ne']; ring
    rw [hpart_2d (fun d => (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac)]
    calc |∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q,
            ∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac|
        ≤ ∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q,
            |∑ d ∈ B_cell j r, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q,
            ((∑ d ∈ B_cell j r, ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))) +
             (∑ d ∈ B_cell j r, ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / d + 1) (N / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))) +
             2 * (x ^ ((3 : ℝ) / 4) / L ^ 19) +
             1600 * η * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_cell j r, (fiModelWeight d : ℝ) / (d : ℝ))) :=
          Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun r hr => hper_cell j hj r hr))
      _ = (∑ d ∈ B_lg, ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))) +
          (∑ d ∈ B_lg, ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / d + 1) (N / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))) +
          (K_d : ℝ) * (K_q : ℝ) * (2 * (x ^ ((3 : ℝ) / 4) / L ^ 19)) +
          1600 * η * x ^ ((3 : ℝ) / 4) * (∑ d ∈ B_lg, (fiModelWeight d : ℝ) / (d : ℝ)) := by
          have h2d_split : ∀ (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℝ),
              (∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q, (f₁ j r + f₂ j r + f₃ j r + f₄ j r)) =
              (∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q, f₁ j r) +
              (∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q, f₂ j r) +
              (∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q, f₃ j r) +
              (∑ j ∈ Finset.range K_d, ∑ r ∈ Finset.range K_q, f₄ j r) := by
            intro f₁ f₂ f₃ f₄
            simp_rw [Finset.sum_add_distrib]
          rw [h2d_split]
          rw [← hpart_2d (fun d => ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))),
              ← hpart_2d (fun d => ∑ m ∈ Finset.Icc (⌊y_hyp⌋₊ / d + 1) (N / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)))]
          congr 1
          · congr 1
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          · simp_rw [← Finset.mul_sum]
            rw [← hpart_2d (fun d => (fiModelWeight d : ℝ) / (d : ℝ))]
      _ ≤ (3 * C_ext + 3 * C_cw + 9000) * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
          have h1 := env.hSmall_win B_lg hBlg_spec
          have h2 := env.hHyp_win B_lg hBlg_spec
          have hnn : 0 ≤ x ^ ((3 : ℝ) / 4) / L ^ 2 := by positivity
          linarith
  rw [hsplit_B]
  have htri := abs_add_le
    (∑ d ∈ B_sm, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac)
    (∑ d ∈ B_lg, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac)
  have hnn : 0 ≤ x ^ ((3 : ℝ) / 4) / L ^ 2 := by positivity
  linarith

/-! ### Section 3: Master Theorem `frozen_main_of_typeII_box` -/

set_option maxHeartbeats 800000 in
/-- **Master Unconditional Type II Decoupling Theorem**:
`TypeIIBoxBoundFI` implies `FrozenMainStatementFI`. -/
theorem frozen_main_of_typeII_box (hBox : TypeIIBoxBoundFI) : FrozenMainStatementFI := by
  obtain ⟨C_ext, X_ext, hCext_pos, hXext16, hExt⟩ := fiCongCount_typeI_extended
  obtain ⟨C_cw, hCcw_pos, hCw⟩ := sum_fiCompWeight_typeI_err_le
  obtain ⟨X_rk, hXrk_ge, hRk⟩ := sum_harmanBoundary_smooth_fiLocalDensity_le
  apply frozen_main_of_typeII_window
  intro δ hδ_pos hδ_le40 ε hε
  obtain ⟨X_box, hXbox16, hBox_δ⟩ := hBox δ hδ_pos hδ_le40
  set C_all : ℝ := 100000 * (C_ext + C_cw + 1)
  have hCall_pos : 0 < C_all := by positivity
  set L_thr : ℝ := max (max 2000 (C_all / ε + 100)) (max ((200 / δ) ^ 2) ((100000 : ℝ) ^ 2))
  set X_II : ℝ := max (max (max (X_ext ^ 2) X_rk) X_box) (Real.exp L_thr)
  refine ⟨X_II, le_trans (by nlinarith [hXext16] : 16 ≤ X_ext ^ 2)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun x hx z₀ hz16 hz_log hz_ub => ?_⟩
  classical
  have hx_ext2 : X_ext ^ 2 ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx_rk : X_rk ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx_box : X_box ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_exp : Real.exp L_thr ≤ x := (le_max_right _ _).trans hx
  have hx_ext : X_ext ≤ x := by nlinarith [hXext16]
  have hL_ge : L_thr ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L_thr) hx_exp; rwa [Real.log_exp] at this
  have hL_ge2000 : (2000 : ℝ) ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hL_ge_eps : C_all / ε + 100 ≤ Real.log x :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have hL_ge_δsq : (200 / δ) ^ 2 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_ge_1e10 : (100000 : ℝ) ^ 2 ≤ Real.log x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  have hx_exp1600 : Real.exp 1600 ≤ x := by
    have h1600_le : (1600 : ℝ) ≤ L_thr :=
      le_trans (by norm_num : (1600 : ℝ) ≤ 2000) ((le_max_left _ _).trans (le_max_left _ _))
    exact (Real.exp_le_exp.mpr h1600_le).trans hx_exp
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1600) hx_exp1600
  have hx1 : (1 : ℝ) ≤ x := by have := Real.add_one_le_exp (1600 : ℝ); linarith
  have hx16 : (16 : ℝ) ≤ x := by have := Real.add_one_le_exp (1600 : ℝ); linarith
  have hx4096 : (4096 : ℝ) ≤ x := by
    have h1 : (4096 : ℝ) ≤ Real.exp 10 := by
      have h2 := Real.exp_one_gt_d9
      have h3 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have h4 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      linarith [show (4096 : ℝ) ≤ (2.7 : ℝ) ^ 10 by norm_num]
    exact h1.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hx_exp1600)
  set L : ℝ := Real.log x
  have hL_pos : 0 < L := by linarith
  set N : ℕ := ⌊x⌋₊
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊
  set V : ℕ := ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  set u : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set Y : ℕ := ⌊Real.exp (L ^ ((2 : ℝ) / 3))⌋₊
  set η : ℝ := 1 / L ^ 4
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 1000 := by
    dsimp only [η]; rw [div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    linarith [show (1000 : ℝ) ≤ (10 : ℝ) ^ 4 by norm_num]
  have hL8_le_x_pow : L ^ 8 ≤ x ^ (min (δ / 2) ((1 : ℝ) / 1000)) := by
    set α := min (δ / 2) ((1 : ℝ) / 1000)
    have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
    have hsqrt_ge : 100 / α ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by positivity) hL_pos.le]
      by_cases hcmp : δ / 2 ≤ 1 / 1000
      · have hα_eq : α = δ / 2 := min_eq_left hcmp
        rw [hα_eq, show (100 : ℝ) / (δ / 2) = 200 / δ by ring]
        exact hL_ge_δsq
      · push Not at hcmp
        have hα_eq : α = 1 / 1000 := min_eq_right (le_of_lt hcmp)
        rw [hα_eq, show (100 : ℝ) / (1 / 1000) = 100000 by norm_num]
        exact hL_ge_1e10
    have hlogL_le : Real.log L ≤ 2 * Real.sqrt L := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      have h2 : Real.log (Real.sqrt L) = Real.log L / 2 := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hL_pos]; ring
      linarith
    have h16sqrt : 16 * Real.sqrt L ≤ α * L := by
      have h1 := (div_le_iff₀ hα_pos).mp hsqrt_ge
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      nlinarith [Real.sqrt_pos.mpr hL_pos]
    have hL8 : L ^ (8 : ℕ) = Real.exp (8 * Real.log L) := by
      rw [show (8 : ℝ) * Real.log L = ((8 : ℕ) : ℝ) * Real.log L by norm_num,
          Real.exp_nat_mul, Real.exp_log hL_pos]
    rw [hL8, Real.rpow_def_of_pos hx_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hL8_le_xδ2 : L ^ 8 ≤ x ^ (δ / 2) :=
    hL8_le_x_pow.trans (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _))
  have hL8_le_x1000 : L ^ 8 ≤ x ^ ((1 : ℝ) / 1000) :=
    hL8_le_x_pow.trans (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _))
  set y_sm : ℝ := x / L ^ 8
  set y_hyp : ℝ := (1 - 4 * η) * x
  have hy_sm_ge_sqrt : Real.sqrt x ≤ y_sm := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : L ^ 8 ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact hL8_le_x1000.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    calc Real.sqrt x * L ^ 8 ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hy_sm_ge_Xext : X_ext ≤ y_sm := by
    have h1 : X_ext ≤ Real.sqrt x := by rw [Real.le_sqrt (by linarith) hx_pos.le]; exact hx_ext2
    exact h1.trans hy_sm_ge_sqrt
  have hy_sm_ge16 : 16 ≤ y_sm := le_trans hXext16 hy_sm_ge_Xext
  have hy_sm_le_hyp : y_sm ≤ y_hyp := by
    have hL8_ge2 : (2 : ℝ) ≤ L ^ 8 := by
      have : (2 : ℝ) ^ 8 ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
      linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 8 by norm_num]
    have h1 : y_sm ≤ x / 2 := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hL8_ge2
    have h2 : x / 2 ≤ y_hyp := by dsimp only [y_hyp]; nlinarith [hη_le]
    linarith
  have hy_hyp_le_x : y_hyp ≤ x := by dsimp only [y_hyp]; nlinarith [hη_pos]
  have hy_sm_le_x : y_sm ≤ x := hy_sm_le_hyp.trans hy_hyp_le_x
  have hy_hyp_ge_Xext : X_ext ≤ y_hyp := hy_sm_ge_Xext.trans hy_sm_le_hyp
  have hy_hyp_ge16 : 16 ≤ y_hyp := le_trans hXext16 hy_hyp_ge_Xext
  have hu_le_ysm_half : u ≤ ⌊y_sm ^ ((1 : ℝ) / 2)⌋₊ := by
    apply Nat.floor_mono
    have h1 : y_sm ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2) / (L ^ 8) ^ ((1 : ℝ) / 2) :=
      Real.div_rpow hx_pos.le (by positivity) ((1 : ℝ) / 2)
    have hL8_ge1 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ (by linarith)
    have h2 : (L ^ 8) ^ ((1 : ℝ) / 2) ≤ x ^ (δ / 2) := by
      calc (L ^ 8) ^ ((1 : ℝ) / 2) ≤ (L ^ 8) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL8_ge1 (by norm_num)
        _ = L ^ 8 := Real.rpow_one _
        _ ≤ x ^ (δ / 2) := hL8_le_xδ2
    rw [h1, le_div_iff₀ (by positivity)]
    calc x ^ ((1 : ℝ) / 2 - δ) * (L ^ 8) ^ ((1 : ℝ) / 2)
        ≤ x ^ ((1 : ℝ) / 2 - δ) * x ^ (δ / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = x ^ ((1 : ℝ) / 2 - δ / 2) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hu_le_ysm_ext : u ≤ ⌊y_sm ^ ((251 : ℝ) / 500)⌋₊ :=
    hu_le_ysm_half.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
  have hu_le_yhyp_half : u ≤ ⌊y_hyp ^ ((1 : ℝ) / 2)⌋₊ :=
    hu_le_ysm_half.trans (Nat.floor_mono (Real.rpow_le_rpow (by linarith) hy_sm_le_hyp (by norm_num)))
  have hu_le_yhyp_ext : u ≤ ⌊y_hyp ^ ((251 : ℝ) / 500)⌋₊ :=
    hu_le_ysm_ext.trans (Nat.floor_mono (Real.rpow_le_rpow (by linarith) hy_sm_le_hyp (by norm_num)))
  have hu_le_x_half : u ≤ ⌊x ^ ((1 : ℝ) / 2)⌋₊ :=
    hu_le_ysm_half.trans (Nat.floor_mono (Real.rpow_le_rpow (by linarith) hy_sm_le_x (by norm_num)))
  have hu_le_x_ext : u ≤ ⌊x ^ ((251 : ℝ) / 500)⌋₊ :=
    hu_le_ysm_ext.trans (Nat.floor_mono (Real.rpow_le_rpow (by linarith) hy_sm_le_x (by norm_num)))
  have hx14_ge10 : (10 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 : Real.exp 400 ≤ x ^ ((1 : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hx_pos]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 := Real.add_one_le_exp (400 : ℝ); linarith
  have hV_lb : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (V : ℝ) := by
    have h1 := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 + δ))
    have h2 : x ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4 + δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have hV_ge3 : 3 ≤ V := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (V : ℝ))
  have hY_lt_V : Y < V := by
    have hL23_lt : L ^ ((2 : ℝ) / 3) ≤ (1 / 8 : ℝ) * L := by
      have hL13 : (8 : ℝ) ≤ L ^ ((1 : ℝ) / 3) := by
        have h1 : (8 : ℝ) ^ (3 : ℕ) ≤ L := by linarith
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
        norm_num at h2; exact h2
      have hmul : L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) = L := by rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hL_pos ((2 : ℝ) / 3)]
    have hY_ub : (Y : ℝ) ≤ x ^ ((1 : ℝ) / 8) := by
      calc (Y : ℝ) ≤ Real.exp (L ^ ((2 : ℝ) / 3)) := Nat.floor_le (Real.exp_pos _).le
        _ ≤ Real.exp ((1 / 8 : ℝ) * L) := Real.exp_le_exp.mpr hL23_lt
        _ = x ^ ((1 : ℝ) / 8) := by rw [Real.rpow_def_of_pos hx_pos]; dsimp only [L]; ring_nf
    have hx18_lt : x ^ ((1 : ℝ) / 8) < (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) := by
      have hx18_gt2 : (2 : ℝ) < x ^ ((1 : ℝ) / 8) := by
        have h1 : Real.exp 200 ≤ x ^ ((1 : ℝ) / 8) := by
          rw [Real.rpow_def_of_pos hx_pos]; exact Real.exp_le_exp.mpr (by nlinarith)
        have h2 := Real.add_one_le_exp (200 : ℝ); linarith
      have hsq : x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 8) = x ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      nlinarith
    exact_mod_cast (lt_of_le_of_lt hY_ub (lt_of_lt_of_le hx18_lt hV_lb))
  have hz_le_A : z₀ ≤ A := Nat.le_floor (hz_ub.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  have hA_le_V : A ≤ V := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hV_le_u : V ≤ u := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hu_le_N : u ≤ N := Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (1 : ℝ) / 2 - δ ≤ 1)).trans (le_of_eq (Real.rpow_one x)))
  have hN_ge1 : 1 ≤ N := Nat.le_floor hx1
  have h2η_le_z0 : 2 / η ≤ (z₀ : ℝ) := by
    have h1 : 2 / η = 2 * L ^ 4 := by dsimp only [η]; field_simp [hL_pos.ne']
    rw [h1]
    have h2 : 2 * L ^ 4 ≤ L ^ 20 := by
      have hL16 : (2 : ℝ) ≤ L ^ 16 := by
        have : (2 : ℝ) ^ 16 ≤ L ^ 16 := pow_le_pow_left₀ (by norm_num) (by linarith) 16
        linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
      calc 2 * L ^ 4 ≤ L ^ 16 * L ^ 4 := mul_le_mul_of_nonneg_right hL16 (by positivity)
        _ = L ^ 20 := by ring
    exact h2.trans hz_log
  have h2η_le_V : 2 / η ≤ (V : ℝ) := h2η_le_z0.trans (by exact_mod_cast le_trans hz_le_A hA_le_V)
  have hL2_le_x1000 : L ^ 2 ≤ x ^ ((1 : ℝ) / 1000) := by
    have h1 : L ^ 2 ≤ L ^ 8 := by
      have hL6 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
      calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L ^ 6 := mul_le_mul_of_nonneg_left hL6 (by positivity)
        _ = L ^ 8 := by ring
    exact h1.trans hL8_le_x1000
  have hx373_le : x ^ ((373 : ℝ) / 500) ≤ x ^ ((3 : ℝ) / 4) / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc x ^ ((373 : ℝ) / 500) * L ^ 2
        ≤ x ^ ((373 : ℝ) / 500) * x ^ ((1 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hL2_le_x1000 (by positivity)
      _ = x ^ ((747 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hx58_le : x ^ ((5 : ℝ) / 8) ≤ x ^ ((3 : ℝ) / 4) / L ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hx373_le
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ 2 * L := by
    have h1 : Real.log (N : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hN_ge1) (Nat.floor_le hx_pos.le)
    linarith
  have hms_le : ∀ z : ℝ, 1 ≤ z → fiMainScale z ≤ z ^ ((3 : ℝ) / 4) := by
    intro z hz1; unfold fiMainScale
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [hpi]
    have hrat : (4 / Real.pi ^ 2) * fiIntegral ≤ 1 := by
      have h1 : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi2
      nlinarith only [h1, fiIntegral_pos, fiIntegral_le_one]
    calc (4 / Real.pi ^ 2) * fiIntegral * z ^ ((3 : ℝ) / 4)
        ≤ 1 * z ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_right hrat (Real.rpow_nonneg (by linarith only [hz1]) _)
      _ = z ^ ((3 : ℝ) / 4) := one_mul _
  -- Build `env : DecoupleEnv x δ C_ext C_cw z₀`
  have henv : DecoupleEnv x δ C_ext C_cw z₀ :=
    { hδ_pos := hδ_pos
      hδ_le40 := hδ_le40
      hCext_pos := hCext_pos
      hCcw_pos := hCcw_pos
      hx_exp1600 := hx_exp1600
      hx_pos := hx_pos
      hx1 := hx1
      hx4096 := hx4096
      hL_ge2000 := hL_ge2000
      hL_pos := hL_pos
      hz16 := hz16
      hz_le_A := hz_le_A
      hA_le_V := hA_le_V
      hV_le_u := hV_le_u
      hu_le_N := hu_le_N
      hN_ge1 := hN_ge1
      hV_lb := hV_lb
      hV_ge3 := hV_ge3
      hY_lt_V := hY_lt_V
      hη_pos := hη_pos
      hη_le := hη_le
      h2η_le_z0 := h2η_le_z0
      h2η_le_V := h2η_le_V
      hlogN_le := hlogN_le
      hx373_le := hx373_le
      hx58_le := hx58_le
      hK_le := fun b hb1 hbN => by
        have hlogb : Real.log (b : ℝ) ≤ L + 1 := by
          have hb_le : (b : ℝ) ≤ 2 * x := by
            have : (b : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hbN
            have := Nat.floor_le hx_pos.le; linarith
          have h1 := Real.log_le_log (by exact_mod_cast hb1) hb_le
          rw [Real.log_mul (by norm_num) hx_pos.ne'] at h1
          have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          linarith
        have hfl : (⌊(2 / η) * Real.log (b : ℝ)⌋₊ : ℝ) ≤ (2 / η) * Real.log (b : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hb1)))
        have h2η : 2 / η = 2 * L ^ 4 := by dsimp only [η]; field_simp [hL_pos.ne']
        push_cast
        have h2η_mul : (2 / η) * Real.log (b : ℝ) ≤ 2 * L ^ 4 * (L + 1) := by
          rw [h2η]; exact mul_le_mul_of_nonneg_left hlogb (by positivity)
        have hL4_le : 2 * L ^ 4 + 2 ≤ L ^ 5 := by
          have hL4_ge1 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL_ge2000])
          calc 2 * L ^ 4 + 2 ≤ 4 * L ^ 4 := by linarith only [hL4_ge1]
            _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hL_ge2000]) (by positivity)
            _ = L ^ 5 := by ring
        have hstep : 2 * L ^ 4 * (L + 1) + 2 = 2 * L ^ 5 + (2 * L ^ 4 + 2) := by ring
        change (⌊(2 / η) * Real.log (b : ℝ)⌋₊ : ℝ) + 2 ≤ 3 * L ^ 5
        linarith only [hfl, h2η_mul, hL4_le, hstep]
      hSmall_win := fun S hS => by
        have he1 := hExt y_sm hy_sm_ge_Xext S (fun d hd =>
          ⟨Finset.mem_Icc.mpr ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_ysm_ext⟩, (hS d hd).2.2.1, (hS d hd).2.2.2⟩)
        have he2 := hCw y_sm hy_sm_ge16 S (fun d hd =>
          ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_ysm_half, (hS d hd).2.2.1, (hS d hd).2.2.2⟩)
        have hdens : ∑ d ∈ S, fiLocalDensity d ≤ 4 * L ^ 2 := by
          have h1 := sum_fiLocalDensity_subset_le hN_ge1 (fun d hd =>
            ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_N, (hS d hd).2.2.1, (hS d hd).2.2.2⟩)
          have h2 : (Real.log (N : ℝ) + 1) ^ 2 ≤ (2 * L) ^ 2 :=
            pow_le_pow_left₀ (by have h := Real.log_nonneg (by exact_mod_cast hN_ge1 : (1 : ℝ) ≤ (N : ℝ)); linarith only [h]) hlogN_le 2
          linarith only [h1, h2]
        have hms_ysm : fiMainScale y_sm ≤ x ^ ((3 : ℝ) / 4) / L ^ 6 := by
          have h1 := hms_le y_sm (by linarith only [hy_sm_ge16])
          have h2 : y_sm ^ ((3 : ℝ) / 4) = x ^ ((3 : ℝ) / 4) / L ^ 6 := by
            dsimp only [y_sm]
            rw [Real.div_rpow hx_pos.le (by positivity)]
            congr 1; rw [← Real.rpow_natCast L 8, ← Real.rpow_mul hL_pos.le]; norm_num
          linarith only [h1, h2]
        have hmain : 2 * (∑ d ∈ S, fiLocalDensity d) * fiMainScale y_sm ≤ 10 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
          have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := by
            have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith only [hL_ge2000])
            calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
              _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hL2_ge1 (by positivity)
              _ = L ^ 4 := by ring
          calc 2 * (∑ d ∈ S, fiLocalDensity d) * fiMainScale y_sm
              ≤ 2 * (4 * L ^ 2) * (x ^ ((3 : ℝ) / 4) / L ^ 6) := by
                have hnn1 : 0 ≤ ∑ d ∈ S, fiLocalDensity d := Finset.sum_nonneg (fun d _ => fiLocalDensity_nonneg d)
                have hnn2 : 0 ≤ fiMainScale y_sm := (fiMainScale_pos (by linarith only [hy_sm_ge16])).le
                exact mul_le_mul (mul_le_mul_of_nonneg_left hdens (by norm_num)) hms_ysm hnn2 (by positivity)
            _ = 8 * (x ^ ((3 : ℝ) / 4) / L ^ 4) := by field_simp [hL_pos.ne']; ring
            _ ≤ 8 * (x ^ ((3 : ℝ) / 4) / L ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hL2_le_L4) (by norm_num)
            _ ≤ 10 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
                have hnn : 0 ≤ x ^ ((3 : ℝ) / 4) / L ^ 2 := by positivity
                linarith only [hnn]
        have hpt : ∀ d ∈ S,
            ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) ≤
              2 * fiLocalDensity d * fiMainScale y_sm +
              |fiCongCount y_sm d - fiLocalDensity d * fiMainScale y_sm| +
              |∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale y_sm| := by
          intro d hd
          rw [Finset.sum_add_distrib, sum_Icc_fiOddRep_eq_fiCongCount y_sm d (hS d hd).1]
          have h1 := (abs_le.mp (le_refl |fiCongCount y_sm d - fiLocalDensity d * fiMainScale y_sm|)).2
          have h2 := (abs_le.mp (le_refl |∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), fiCompWeight (d * m) -
              fiLocalDensity d * fiMainScale y_sm|)).2
          linarith only [h1, h2]
        have hy373 : y_sm ^ ((373 : ℝ) / 500) ≤ x ^ ((373 : ℝ) / 500) := Real.rpow_le_rpow (by linarith only [hy_sm_ge16]) hy_sm_le_x (by norm_num)
        have hy58 : y_sm ^ ((5 : ℝ) / 8) ≤ x ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow (by linarith only [hy_sm_ge16]) hy_sm_le_x (by norm_num)
        calc ∑ d ∈ S, ∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))
            ≤ ∑ d ∈ S, (2 * fiLocalDensity d * fiMainScale y_sm +
                |fiCongCount y_sm d - fiLocalDensity d * fiMainScale y_sm| +
                |∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale y_sm|) :=
              Finset.sum_le_sum hpt
          _ = 2 * (∑ d ∈ S, fiLocalDensity d) * fiMainScale y_sm +
              (∑ d ∈ S, |fiCongCount y_sm d - fiLocalDensity d * fiMainScale y_sm|) +
              (∑ d ∈ S, |∑ m ∈ Finset.Icc 1 (⌊y_sm⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale y_sm|) := by
              simp_rw [Finset.sum_add_distrib]; congr 2; rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (C_ext + C_cw + 10) * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
              have h1 := mul_le_mul_of_nonneg_left (hy373.trans hx373_le) hCext_pos.le
              have h2 := mul_le_mul_of_nonneg_left (hy58.trans hx58_le) hCcw_pos.le
              linarith only [hmain, he1, he2, h1, h2]
      hHyp_win := fun S hS => by
        have hdiff := sum_cong_diff_le_of_typeI_extended hCext_pos hCcw_pos hy_hyp_ge16 hy_hyp_le_x
          (fun d hd => ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_yhyp_half, (hS d hd).2.2.1, (hS d hd).2.2.2⟩)
          (hExt x hx_ext S (fun d hd => ⟨Finset.mem_Icc.mpr ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_x_ext⟩, (hS d hd).2.2.1, (hS d hd).2.2.2⟩))
          (hExt y_hyp hy_hyp_ge_Xext S (fun d hd => ⟨Finset.mem_Icc.mpr ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_yhyp_ext⟩, (hS d hd).2.2.1, (hS d hd).2.2.2⟩))
          (hCw x hx16 S (fun d hd => ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_x_half, (hS d hd).2.2.1, (hS d hd).2.2.2⟩))
          (hCw y_hyp hy_hyp_ge16 S (fun d hd => ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_yhyp_half, (hS d hd).2.2.1, (hS d hd).2.2.2⟩))
        have hdens : ∑ d ∈ S, fiLocalDensity d ≤ 4 * L ^ 2 := by
          have h1 := sum_fiLocalDensity_subset_le hN_ge1 (fun d hd =>
            ⟨(hS d hd).1, le_trans (hS d hd).2.1 hu_le_N, (hS d hd).2.2.1, (hS d hd).2.2.2⟩)
          have h2 : (Real.log (N : ℝ) + 1) ^ 2 ≤ (2 * L) ^ 2 :=
            pow_le_pow_left₀ (by have h := Real.log_nonneg (by exact_mod_cast hN_ge1 : (1 : ℝ) ≤ (N : ℝ)); linarith only [h]) hlogN_le 2
          linarith only [h1, h2]
        have hms_diff : fiMainScale x - fiMainScale y_hyp ≤ 4 * η * x ^ ((3 : ℝ) / 4) :=
          fiMainScale_sub_le hx1 (by positivity) (by linarith only [hη_le])
        have hmain : 2 * (∑ d ∈ S, fiLocalDensity d) * (fiMainScale x - fiMainScale y_hyp) ≤
            40 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
          have hnn1 : 0 ≤ ∑ d ∈ S, fiLocalDensity d := Finset.sum_nonneg (fun d _ => fiLocalDensity_nonneg d)
          have hnn2 : 0 ≤ fiMainScale x - fiMainScale y_hyp := by
            unfold fiMainScale
            have h1 : y_hyp ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by linarith only [hy_hyp_ge16]) hy_hyp_le_x (by norm_num)
            have hrat_nn : 0 ≤ (4 / Real.pi ^ 2) * fiIntegral := by have := fiIntegral_pos; positivity
            nlinarith only [h1, hrat_nn]
          calc 2 * (∑ d ∈ S, fiLocalDensity d) * (fiMainScale x - fiMainScale y_hyp)
              ≤ 2 * (4 * L ^ 2) * (4 * (1 / L ^ 4) * x ^ ((3 : ℝ) / 4)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdens (by norm_num)) hms_diff hnn2 (by positivity)
            _ = 32 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by field_simp [hL_pos.ne']; ring
            _ ≤ 40 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
                have hnn : 0 ≤ x ^ ((3 : ℝ) / 4) / L ^ 2 := by positivity
                linarith only [hnn]
        have h1 := mul_le_mul_of_nonneg_left hx373_le (by positivity : 0 ≤ 2 * C_ext)
        have h2 := mul_le_mul_of_nonneg_left hx58_le (by positivity : 0 ≤ 2 * C_cw)
        linarith only [hdiff, hmain, h1, h2]
      hSmooth_win := by
        set B_sm := (harmanBoundary z₀ A V).filter (fun d => maxPrimeFac d ≤ Y)
        have hrk := hRk x hx_rk z₀ A V hz16 hV_lb
        have hBsm_spec : ∀ d ∈ B_sm, 1 ≤ d ∧ d ≤ u ∧ Squarefree d ∧ Odd d := by
          intro d hd
          have hwin := harmanBoundary_in_typeII_window hx4096 hδ_pos hδ_le40 (Finset.mem_filter.mp hd).1
          rcases mem_harmanBoundary_iff.mp (Finset.mem_filter.mp hd).1 with ⟨_, hsqf, hrough, _, _⟩
          exact ⟨by omega, hwin.2, hsqf, odd_of_isRough_ge_three (by omega) hrough⟩
        have he1 := hExt x hx_ext B_sm (fun d hd =>
          ⟨Finset.mem_Icc.mpr ⟨(hBsm_spec d hd).1, le_trans (hBsm_spec d hd).2.1 hu_le_x_ext⟩, (hBsm_spec d hd).2.2.1, (hBsm_spec d hd).2.2.2⟩)
        have he2 := hCw x hx16 B_sm (fun d hd =>
          ⟨(hBsm_spec d hd).1, le_trans (hBsm_spec d hd).2.1 hu_le_x_half, (hBsm_spec d hd).2.2.1, (hBsm_spec d hd).2.2.2⟩)
        have hpt : ∀ d ∈ B_sm,
            |(-(ArithmeticFunction.moebius d : ℝ)) *
              siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) N d d.minFac| ≤
              2 * fiLocalDensity d * fiMainScale x +
              |fiCongCount x d - fiLocalDensity d * fiMainScale x| +
              |∑ m ∈ Finset.Icc 1 (N / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x| := by
          intro d hd
          have hd1 := (hBsm_spec d hd).1
          rw [abs_mul, abs_neg]
          refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one d)).trans ?_
          calc |siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) N d d.minFac|
              ≤ ∑ m ∈ (Finset.Icc 1 (N / d)).filter (isRough d.minFac), |(fiOddRep (d * m) : ℝ) - fiCompWeight (d * m)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ m ∈ (Finset.Icc 1 (N / d)).filter (isRough d.minFac), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) :=
                Finset.sum_le_sum (fun m _ => by
                  rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fiOddRep (d * m)), fiCompWeight_nonneg (d * m)])
            _ ≤ ∑ m ∈ Finset.Icc 1 (N / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun m _ _ => add_nonneg (Nat.cast_nonneg _) (fiCompWeight_nonneg _))
            _ = fiCongCount x d + ∑ m ∈ Finset.Icc 1 (N / d), fiCompWeight (d * m) := by
                rw [Finset.sum_add_distrib, sum_Icc_fiOddRep_eq_fiCongCount x d hd1]
            _ ≤ 2 * fiLocalDensity d * fiMainScale x +
                |fiCongCount x d - fiLocalDensity d * fiMainScale x| +
                |∑ m ∈ Finset.Icc 1 (N / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x| := by
                have h1 := (abs_le.mp (le_refl |fiCongCount x d - fiLocalDensity d * fiMainScale x|)).2
                have h2 := (abs_le.mp (le_refl |∑ m ∈ Finset.Icc 1 (N / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x|)).2
                linarith only [h1, h2]
        have hL2_le_L20 : L ^ 2 ≤ L ^ 20 := by
          have hL18 : (1 : ℝ) ≤ L ^ 18 := one_le_pow₀ (by linarith only [hL_ge2000])
          calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
            _ ≤ L ^ 2 * L ^ 18 := mul_le_mul_of_nonneg_left hL18 (by positivity)
            _ = L ^ 20 := by ring
        have hmain : 2 * (∑ d ∈ B_sm, fiLocalDensity d) * fiMainScale x ≤ 2 * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
          have hnn1 : 0 ≤ ∑ d ∈ B_sm, fiLocalDensity d := Finset.sum_nonneg (fun d _ => fiLocalDensity_nonneg d)
          calc 2 * (∑ d ∈ B_sm, fiLocalDensity d) * fiMainScale x
              ≤ 2 * (1 / L ^ 20) * x ^ ((3 : ℝ) / 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hrk (by norm_num)) (hms_le x hx1) (fiMainScale_pos hx1).le (by positivity)
            _ = 2 * (x ^ ((3 : ℝ) / 4) / L ^ 20) := by ring
            _ ≤ 2 * (x ^ ((3 : ℝ) / 4) / L ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hL2_le_L20) (by norm_num)
        calc ∑ d ∈ B_sm, |(-(ArithmeticFunction.moebius d : ℝ)) *
                siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) N d d.minFac|
            ≤ ∑ d ∈ B_sm, (2 * fiLocalDensity d * fiMainScale x +
                |fiCongCount x d - fiLocalDensity d * fiMainScale x| +
                |∑ m ∈ Finset.Icc 1 (N / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x|) :=
              Finset.sum_le_sum hpt
          _ = 2 * (∑ d ∈ B_sm, fiLocalDensity d) * fiMainScale x +
              (∑ d ∈ B_sm, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) +
              (∑ d ∈ B_sm, |∑ m ∈ Finset.Icc 1 (N / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x|) := by
              simp_rw [Finset.sum_add_distrib]; congr 2; rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (C_ext + C_cw + 2) * (x ^ ((3 : ℝ) / 4) / L ^ 2) := by
              have h1 := mul_le_mul_of_nonneg_left hx373_le hCext_pos.le
              have h2 := mul_le_mul_of_nonneg_left hx58_le hCcw_pos.le
              linarith only [hmain, he1, he2, h1, h2]
      hblk_inc := fun D₀ D₁ d hD₀1 hD₀₁ hrat hd0 hd1 => by
        have hd_pos : 0 < d := by omega
        have hD1_pos : 0 < D₁ := by omega
        have h1 : ⌊x / ((D₁ : ℝ) * L ^ 8)⌋₊ ≤ ⌊y_sm⌋₊ / d := by
          rw [Nat.le_div_iff_mul_le hd_pos]
          apply Nat.le_floor
          have hmul : ((⌊x / ((D₁ : ℝ) * L ^ 8)⌋₊ * d : ℕ) : ℝ) ≤ (x / ((D₁ : ℝ) * L ^ 8)) * (D₁ : ℝ) := by
            push_cast
            exact mul_le_mul (Nat.floor_le (by positivity)) (by exact_mod_cast hd1) (Nat.cast_nonneg d) (by positivity)
          have hsimp : x / ((D₁ : ℝ) * L ^ 8) * (D₁ : ℝ) = y_sm := by
            dsimp only [y_sm]; have hne : (D₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : D₁ ≠ 0)
            field_simp [hne, hL_pos.ne']
          linarith
        have h2 : ⌊y_hyp⌋₊ / d ≤ N / D₁ := by
          rw [Nat.le_div_iff_mul_le hD1_pos]
          have hR : ((⌊y_hyp⌋₊ / d * D₁ : ℕ) : ℝ) ≤ (N : ℝ) := by
            have hdiv : ((⌊y_hyp⌋₊ / d : ℕ) : ℝ) ≤ y_hyp / (d : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
              exact (by exact_mod_cast Nat.div_mul_le_self ⌊y_hyp⌋₊ d : ((⌊y_hyp⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊y_hyp⌋₊ : ℝ)).trans
                (Nat.floor_le (by linarith only [hy_hyp_ge16]))
            have hD1_d : (D₁ : ℝ) / (d : ℝ) ≤ 1 + 2 * η := by
              rw [div_le_iff₀ (by exact_mod_cast hd_pos)]
              exact hrat.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd0) (by positivity))
            have hprod : (y_hyp / (d : ℝ)) * (D₁ : ℝ) ≤ (1 - 2 * η) * x := by
              have hmul : (y_hyp / (d : ℝ)) * (D₁ : ℝ) = y_hyp * ((D₁ : ℝ) / (d : ℝ)) := by ring
              rw [hmul]
              calc y_hyp * ((D₁ : ℝ) / (d : ℝ)) ≤ ((1 - 4 * η) * x) * (1 + 2 * η) :=
                    mul_le_mul_of_nonneg_left hD1_d (by dsimp only [y_hyp]; nlinarith only [hη_le, hx_pos])
                _ = (1 - 2 * η - 8 * η ^ 2) * x := by ring
                _ ≤ (1 - 2 * η) * x := by nlinarith only [sq_nonneg η, hx_pos]
            have h2ηx : 2 ≤ 2 * η * x := by
              have hL4 : L ^ 4 ≤ x := by
                have hL48 : L ^ 4 ≤ L ^ 8 := by
                  have hL41 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL_ge2000])
                  calc L ^ 4 = L ^ 4 * 1 := (mul_one _).symm
                    _ ≤ L ^ 4 * L ^ 4 := mul_le_mul_of_nonneg_left hL41 (by positivity)
                    _ = L ^ 8 := by ring
                exact hL48.trans (hL8_le_x1000.trans
                  ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 1000 ≤ 1)).trans (le_of_eq (Real.rpow_one x))))
              have heq2 : 2 * η * x = 2 * (x / L ^ 4) := by dsimp only [η]; ring
              rw [heq2]
              have hge1 : (1 : ℝ) ≤ x / L ^ 4 := (one_le_div (by positivity)).mpr hL4
              linarith only [hge1]
            have hN_gt : x - 1 < (N : ℝ) := by have hlt := Nat.lt_floor_add_one x; linarith only [hlt]
            have hcast_mul : ((⌊y_hyp⌋₊ / d * D₁ : ℕ) : ℝ) = ((⌊y_hyp⌋₊ / d : ℕ) : ℝ) * (D₁ : ℝ) := Nat.cast_mul _ _
            rw [hcast_mul]
            have hle := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg D₁)
            have hexp : (1 - 2 * η) * x = x - 2 * η * x := by ring
            linarith only [hle, hprod, hexp, h2ηx, hN_gt]
          exact_mod_cast hR
        exact ⟨h1, h2, h1.trans ((Nat.div_le_div_right (Nat.floor_mono hy_sm_le_hyp)).trans h2)⟩
      hBox_x := hBox_δ x hx_box }
  have hPart1 := buchstabTerm_decouple_bound henv
  have hPart2 := harmanBoundary_decouple_bound henv
  have hfinal_le : (7 * C_ext + 7 * C_cw + 20000) * (x ^ ((3 : ℝ) / 4) / L ^ 2) ≤
      ε * (x ^ ((3 : ℝ) / 4) / L) := by
    have h1 : 7 * C_ext + 7 * C_cw + 20000 ≤ C_all := by dsimp only [C_all]; linarith only [hCext_pos, hCcw_pos]
    have h2 : C_all / L ≤ ε := by
      rw [div_le_iff₀ hL_pos]
      have hdiv := (div_le_iff₀ hε).mp (by linarith only [hL_ge_eps] : C_all / ε ≤ L)
      linarith only [hdiv]
    calc (7 * C_ext + 7 * C_cw + 20000) * (x ^ ((3 : ℝ) / 4) / L ^ 2)
        ≤ C_all * (x ^ ((3 : ℝ) / 4) / L ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (C_all / L) * (x ^ ((3 : ℝ) / 4) / L) := by field_simp [hL_pos.ne']
      _ ≤ ε * (x ^ ((3 : ℝ) / 4) / L) := mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith only [hPart1, hPart2, hfinal_le]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
