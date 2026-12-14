import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MainTheoremBridgeFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.HarmanTreeFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.NarrowStripQuarterFI

/-!
# Unconditional Harman-Window Reduction to `[x^(1/4 + δ), x^(1/2 - δ)]`

Combines all unconditionally proved Type I, Fundamental Lemma, Harman reverse-Buchstab tree,
and Selberg narrow-strip theorems:
- `TypeIExtendedAssemblyFI.fiCongCount_typeI_extended` (extended L1 Type I up to `D = x^(251/500)`),
- `SelbergStripBridgeFI.fiOddRep_selberg_strip_upper_of_typeI_extended` & `MainTheoremBridgeFI.fiCompWeight_strip_upper` (narrow strip `[x^(1/2 - δ), √x + 1)`),
- `NarrowStripQuarterFI.fiOddRep_quarter_strip_upper` & `fiCompWeight_quarter_strip_upper` (narrow strip `[x^(1/4 - 2δ), x^(1/4 + δ))`),
- `HarmanTreeFI.harman_tree_buchstab_identity` & `harman_interior_fundamental_lemma` (discharging `siftedSum Δ N z₀` and all `harmanInterior z₀ A V`),

to reduce `FrozenMainStatementFI` unconditionally (with zero remaining Type I or strip hypotheses)
to Type II bilinear cancellation strictly inside the balanced window `[⌊x^(1/4 + δ)⌋₊, ⌊x^(1/2 - δ)⌋₊]`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- Every leaf `d ∈ harmanBoundary z₀ ⌊x^(1/4 - 2δ)⌋₊ ⌊x^(1/4 + δ)⌋₊` lies strictly inside the
balanced Type II window `[⌊x^(1/4 + δ)⌋₊, ⌊x^(1/2 - δ)⌋₊]` for all `x ≥ 4096` and `0 < δ ≤ 1/40`. -/
lemma harmanBoundary_in_typeII_window {x δ : ℝ} {z₀ d : ℕ}
    (hx : (4096 : ℝ) ≤ x) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 40)
    (hd : d ∈ harmanBoundary z₀ ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊) :
    ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ d ∧ d ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊
  set V : ℕ := ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  set u : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  have hx15_ge2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
    have h4096 : (4096 : ℝ) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by norm_num) hx (by norm_num)
    have h2 : (2 : ℝ) ≤ (4096 : ℝ) ^ ((1 : ℝ) / 5) := by
      have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (4096 : ℝ) := by norm_num
      have h1 := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    exact h2.trans h4096
  have hA2 : 2 ≤ A := Nat.le_floor (hx15_ge2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  have hV2 : 2 ≤ V := Nat.le_floor (hx15_ge2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  have hVA_lt : (V - 1) * (A - 1) < u + 1 := by
    have hV_le : ((V - 1 : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      (by exact_mod_cast Nat.sub_le V 1 : ((V - 1 : ℕ) : ℝ) ≤ (V : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hA_le : ((A - 1 : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 4 - 2 * δ) :=
      (by exact_mod_cast Nat.sub_le A 1 : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hprod : (((V - 1) * (A - 1) : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) := by
      push_cast
      calc ((V - 1 : ℕ) : ℝ) * ((A - 1 : ℕ) : ℝ)
          ≤ x ^ ((1 : ℝ) / 4 + δ) * x ^ ((1 : ℝ) / 4 - 2 * δ) :=
            mul_le_mul hV_le hA_le (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((1 : ℝ) / 4 + δ + ((1 : ℝ) / 4 - 2 * δ)) := by rw [← Real.rpow_add hx_pos]
        _ = x ^ ((1 : ℝ) / 2 - δ) := by congr 1; ring
    have hu_lt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - δ))
    have hltR : (((V - 1) * (A - 1) : ℕ) : ℝ) < ((u + 1 : ℕ) : ℝ) := by
      have hu_lt' : x ^ ((1 : ℝ) / 2 - δ) < ((u + 1 : ℕ) : ℝ) := by push_cast; exact hu_lt
      linarith
    exact_mod_cast hltR
  have hwin := harmanBoundary_lt_of_mul_le hV2 hA2 hd hVA_lt
  exact ⟨hwin.1, by omega⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Master Window Reduction to `FrozenMainStatementFI`**:
with ALL Type I (`fiCongCount_typeI_extended`), Fundamental Lemma (`harman_interior_fundamental_lemma`),
quarter-strip (`NarrowStripQuarterFI`), and half-strip (`SelbergStripBridgeFI` + `MainTheoremBridgeFI`)
bounds unconditionally discharged, `FrozenMainStatementFI` reduces solely to Type II bilinear
cancellation strictly inside the balanced window `[⌊x^(1/4 + δ)⌋₊, ⌊x^(1/2 - δ)⌋₊]`. -/
theorem frozen_main_of_typeII_window
    (hTypeIIWin : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∀ ε : ℝ, 0 < ε →
        ∃ X_II : ℝ, 16 ≤ X_II ∧
          ∀ x : ℝ, X_II ≤ x →
            ∀ z₀ : ℕ, 16 ≤ z₀ → (Real.log x) ^ 20 ≤ (z₀ : ℝ) → (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) →
              |∑ d ∈ harmanBoundary z₀ ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊,
                  (-(ArithmeticFunction.moebius d : ℝ)) *
                    siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ d d.minFac| +
              |buchstabTerm (fun n => (fiOddRep n : ℝ) - fiCompWeight n)
                ⌊x⌋₊ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊| ≤
                ε * (x ^ ((3 : ℝ) / 4) / Real.log x)) :
    FrozenMainStatementFI := by
  obtain ⟨X_ht, hXht16, hHT⟩ := harman_interior_fundamental_lemma
  obtain ⟨C_odd, hCodd_pos, hOdd⟩ :=
    fiOddRep_selberg_strip_upper_of_typeI_extended fiCongCount_typeI_extended
  obtain ⟨C_comp, hCcomp_pos, hComp⟩ := fiCompWeight_strip_upper
  obtain ⟨C_qo, hCqo_pos, hQO⟩ := fiOddRep_quarter_strip_upper
  obtain ⟨C_qc, hCqc_pos, hQC⟩ := fiCompWeight_quarter_strip_upper
  apply frozen_main_of_siftedSum_sqrt_diff
  intro ε hε
  set C_tot : ℝ := C_odd + C_comp + C_qo + C_qc + 1
  have hCtot_pos : 0 < C_tot := by positivity
  set δ : ℝ := min (1 / 40 : ℝ) (ε / (4 * C_tot))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le40 : δ ≤ 1 / 40 := min_le_left _ _
  have hδ_le12 : δ ≤ 1 / 12 := hδ_le40.trans (by norm_num)
  have hδ_ub : (C_odd + C_comp + C_qo + C_qc) * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * C_tot) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_tot)).mp h1
    dsimp only [C_tot] at h2
    nlinarith [hδ_pos]
  obtain ⟨X_o, hXo16, hXo⟩ := hOdd δ hδ_pos hδ_le12
  obtain ⟨X_c, hXc16, hXc⟩ := hComp δ hδ_pos hδ_le12
  obtain ⟨X_qo, hXqo16, hXqo⟩ := hQO δ hδ_pos hδ_le40
  obtain ⟨X_qc, hXqc16, hXqc⟩ := hQC δ hδ_pos hδ_le40
  obtain ⟨X_II, hXII16, hXII⟩ := hTypeIIWin δ hδ_pos hδ_le40 (ε / 4) (by positivity)
  set X_all : ℝ :=
    max (max (max X_ht X_II) (max X_o X_c))
        (max (max X_qo X_qc) (Real.exp (max 100 ((16 / ε) + 4)) + 4096))
  refine ⟨X_all, le_trans hXht16 ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))),
    fun x hx => ?_⟩
  have hx_ht : X_ht ≤ x := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))).trans hx
  have hx_II : X_II ≤ x := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))).trans hx
  have hx_o : X_o ≤ x := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))).trans hx
  have hx_c : X_c ≤ x := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))).trans hx
  have hx_qo : X_qo ≤ x := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))).trans hx
  have hx_qc : X_qc ≤ x := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))).trans hx
  have hx_exp_add : Real.exp (max 100 ((16 / ε) + 4)) + 4096 ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx4096 : (4096 : ℝ) ≤ x := by linarith [Real.exp_pos (max 100 ((16 / ε) + 4))]
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max 100 ((16 / ε) + 4) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (max 100 ((16 / ε) + 4)) ≤ x)
    rwa [Real.log_exp] at h
  have hlogx_ge100 : (100 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hlogx_ge_eps : (16 / ε) + 4 ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  obtain ⟨z₀, hz16, hz_log, hz_ub, hfl_z0, hfl_int⟩ := hHT x hx_ht
  set N : ℕ := ⌊x⌋₊
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 4 - 2 * δ)⌋₊
  set V : ℕ := ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊
  set u : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set Z : ℕ := Nat.sqrt N + 1
  let Δ : ℕ → ℝ := fun n => (fiOddRep n : ℝ) - fiCompWeight n
  -- Ordering `2 ≤ z₀ ≤ A ≤ V ≤ u ≤ Z` and `(V : ℝ) ≤ x^(3/10)`
  have hz2 : 2 ≤ z₀ := by omega
  have hz_le_A : z₀ ≤ A := Nat.le_floor (hz_ub.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  have hA_le_V : A ≤ V := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hV_le_u : V ≤ u := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hu_le_Z : u ≤ Z := by
    have huR : (u : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hZR : x ^ ((1 : ℝ) / 2) < ((Z : ℕ) : ℝ) + 1 := by
      have hsq : x < ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 + 1 := by
        have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
        have h2 : (N : ℝ) + 1 ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
        have h3 := Nat.lt_floor_add_one x
        linarith
      rw [← Real.sqrt_eq_rpow]
      have hZ_nn : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
      have hsq2 : x < ((Z : ℝ) + 1) ^ 2 := by dsimp only [Z] at hZ_nn ⊢; nlinarith
      exact (Real.sqrt_lt' (by positivity)).mpr hsq2
    have hu_lt : (u : ℝ) < (Z : ℝ) + 1 := lt_of_le_of_lt huR hZR
    have : u < Z + 1 := by exact_mod_cast hu_lt
    omega
  have hV_le_310 : (V : ℝ) ≤ x ^ ((3 : ℝ) / 10) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  -- Apply Buchstab telescoping: `z₀ → A → V → u → Z`, then Harman tree on `[z₀, A)`
  have hb1 := buchstab_identity Δ N z₀ A hz2 hz_le_A
  have hb2 := buchstab_identity Δ N A V (le_trans hz2 hz_le_A) hA_le_V
  have hb3 := buchstab_identity Δ N V u (le_trans hz2 (le_trans hz_le_A hA_le_V)) hV_le_u
  have hb4 := buchstab_identity Δ N u Z (le_trans hz2 (le_trans hz_le_A (le_trans hA_le_V hV_le_u))) hu_le_Z
  rw [siftedSum_sub, siftedSum_sub] at hb1 hb2 hb3 hb4
  have htree := harman_tree_buchstab_identity Δ N z₀ A V hz2 hz_le_A hA_le_V
  -- Bound the 2 Fundamental Lemma pieces: each ≤ (ε / 8) * (x^(3/4) / log x)
  have hfl_scale : 2 * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) ≤ (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    have hlog3 : 16 / ε ≤ (Real.log x) ^ 3 := by
      have h1 : 16 / ε ≤ Real.log x := by linarith
      have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
      have hsplit : (Real.log x) ^ 3 = Real.log x * (Real.log x) ^ 2 := by ring
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 16) hε]
    have hden : (16 / ε) * Real.log x ≤ (Real.log x) ^ 4 := by
      have hsplit : (Real.log x) ^ 4 = (Real.log x) ^ 3 * Real.log x := by ring
      rw [hsplit]; exact mul_le_mul_of_nonneg_right hlog3 hlogx_pos.le
    calc 2 * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4)
        ≤ 2 * (x ^ ((3 : ℝ) / 4) / ((16 / ε) * Real.log x)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) (by positivity) hden)
            (by norm_num)
      _ = (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by field_simp [hε.ne', hlogx_pos.ne']; ring
  have hpiece_z0 : |siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀| ≤
      (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := hfl_z0.trans hfl_scale
  have hpiece_int :
      |∑ d ∈ harmanInterior z₀ A V, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d z₀| ≤
      (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := (hfl_int A V hz_le_A hA_le_V hV_le_310).trans hfl_scale
  -- Bound the 2 narrow strips `[A, V)` and `[u, Z)` combined ≤ (ε / 4) * (x^(3/4) / log x)
  have hpiece_strips :
      |buchstabTerm Δ N A V| + |buchstabTerm Δ N u Z| ≤ (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    have habs_bt : ∀ a b : ℕ, |buchstabTerm Δ N a b| ≤
        buchstabTerm (fun n => (fiOddRep n : ℝ)) N a b + buchstabTerm fiCompWeight N a b := by
      intro a b
      have hsub := buchstabTerm_sub (fun n => (fiOddRep n : ℝ)) fiCompWeight N a b
      have h1 : 0 ≤ buchstabTerm (fun n => (fiOddRep n : ℝ)) N a b :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      have h2 : 0 ≤ buchstabTerm fiCompWeight N a b :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => fiCompWeight_nonneg _))
      dsimp only [Δ]
      rw [hsub, abs_le]; constructor <;> linarith
    have hq1 := hXqo x hx_qo
    have hq2 := hXqc x hx_qc
    have hs1 := hXo x hx_o
    have hs2 := hXc x hx_c
    calc |buchstabTerm Δ N A V| + |buchstabTerm Δ N u Z|
        ≤ (C_qo * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) + C_qc * δ * (x ^ ((3 : ℝ) / 4) / Real.log x)) +
          (C_odd * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) + C_comp * δ * (x ^ ((3 : ℝ) / 4) / Real.log x)) := by
          linarith [habs_bt A V, habs_bt u Z, hq1, hq2, hs1, hs2]
      _ = ((C_odd + C_comp + C_qo + C_qc) * δ) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
      _ ≤ (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) :=
          mul_le_mul_of_nonneg_right hδ_ub (by positivity)
  -- Bound the 2 Type II window pieces ≤ (ε / 4) * (x^(3/4) / log x)
  have hpiece_II := hXII x hx_II z₀ hz16 hz_log hz_ub
  -- Combine all pieces: ε/8 + ε/8 + ε/4 + ε/4 = (3/4)ε ≤ ε
  set S0 := siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀
  set TI := ∑ d ∈ harmanInterior z₀ A V, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d z₀
  set TB := ∑ d ∈ harmanBoundary z₀ A V, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum Δ N d d.minFac
  set TQ := buchstabTerm Δ N A V
  set TM := buchstabTerm Δ N V u
  set TS := buchstabTerm Δ N u Z
  have hrel :
      (siftedSum (fun n => (fiOddRep n : ℝ)) N Z - siftedSum fiCompWeight N Z) =
      S0 - TI - TB - TQ - TM - TS := by
    linarith [hb1, hb2, hb3, hb4, htree]
  rw [hrel]
  have h1 := abs_sub (S0 - TI - TB - TQ - TM) TS
  have h2 := abs_sub (S0 - TI - TB - TQ) TM
  have h3 := abs_sub (S0 - TI - TB) TQ
  have h4 := abs_sub (S0 - TI) TB
  have h5 := abs_sub S0 TI
  have hnn : 0 ≤ ε * (x ^ ((3 : ℝ) / 4) / Real.log x) := by positivity
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
