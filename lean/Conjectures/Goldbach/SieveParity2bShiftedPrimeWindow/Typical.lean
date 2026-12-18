import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.TypeI
import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Vaughan

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/SignedTitchmarshGrhClosure.lean
Commit 9ceab88e854e5bfe7d77d07ac1ac39e82c2204fa.
Changes include splitting out the required lemmas into a new namespace for the window problem.
This implication isolates the two analytic hypotheses at a single height H.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

def SecondBound (K H : ℕ) (ε C_β A C : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ X : ℕ, X ≤ H →
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    ∀ (J : Finset ℕ), J ∈ (Finset.range B).powersetCard (3 * K) →
    ∀ (b : ℕ → ℝ), (∀ r, |b r| ≤ L ^ C_β) →
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤
        C * (H : ℝ) / L ^ A

set_option maxHeartbeats 4000000 in
lemma typical_bound (k K : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (ε' : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (C_ap C_II : ℝ) (hCap : 1 ≤ C_ap) (hCII : 0 < C_II) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
      ∀ g : ℕ → ℝ, (∀ u, |g u| ≤ (tauK k u : ℝ)) →
        (∀ X, X ≤ H → APBound C_ap H X g) →
        SecondBound K H ε' 1 (13 + (k : ℝ)) C_II g →
        |∑ p ∈ (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)),
          g (H - p)| ≤ C * ((H : ℝ) / (Real.log (H : ℝ)) ^ (9 + (k : ℝ))) := by
  obtain ⟨C_I, hCI, H_I, _, hI_prop⟩ :=
    reflected_typeI_bound C_ap hCap k K hk hK ε' (14 + (k : ℝ)) hε'0 hε'1 (by positivity)
  obtain ⟨M_div, hM_div1, htau_rpow⟩ := tauK_div_rpow_le k ((1 : ℝ) / 4) (by norm_num)
  obtain ⟨L_cut, _, hLcut⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)
    (by positivity : (0 : ℝ) ≤ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)))
  let L_thr : ℝ := max L_cut (max 256 ((2 : ℝ) ^ (k ^ 2)))
  let H₀ : ℕ := max H_I (max 256 (Nat.ceil (Real.exp L_thr)))
  let C_typ : ℝ := 1 + 2 * M_div + 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)
  refine ⟨C_typ, by simp only [C_typ]; positivity, H₀, by omega, ?_⟩
  intro H hH_ge g hg hap hII_prop
  have hH256 : 256 ≤ H := le_trans (le_trans (le_max_left 256 _) (le_max_right _ _)) hH_ge
  have hH4 : 4 ≤ H := by omega
  have hH_I : H_I ≤ H := le_trans (le_max_left _ _) hH_ge
  set L := Real.log (H : ℝ)
  set z := Real.exp (L ^ ((3 : ℝ) / 4))
  set W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
  set Y₀ := ⌊(H : ℝ) / L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ))⌋₊
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (H : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH_ge)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL256 : (256 : ℝ) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL2k2 : (2 : ℝ) ^ (k ^ 2) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hLcut_H : L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)) ≤ z := hLcut L (le_trans (le_max_left _ _) hL_ge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL34_le : L ^ ((3 : ℝ) / 4) ≤ L / 4 := by
    have h4 : (4 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
      have h4pow : (4 : ℝ) ^ (4 : ℕ) ≤ (L ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hLpos.le]; norm_num; linarith
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.rpow_pos_of_pos hLpos _).le h4pow
    have hmul : 4 * L ^ ((3 : ℝ) / 4) ≤ L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hLpos _).le
    rw [← Real.rpow_add hLpos, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have hz_le_H14 : z ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hHpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hH14_ge4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hHpos]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact le_trans hexp2 (Real.exp_le_exp.mpr (by linarith))
  have hH12_ge16 : (16 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (H : ℝ) ^ ((1 : ℝ) / 2) = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
    rw [hsq]; nlinarith
  have hY0_ge_H12 : (H : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y₀ : ℝ) := by
    have hH34 : (H : ℝ) ^ ((3 : ℝ) / 4) ≤ (H : ℝ) / L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have hmul : (H : ℝ) ^ ((3 : ℝ) / 4) * L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)) ≤
          (H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (le_trans hLcut_H hz_le_H14) (Real.rpow_pos_of_pos hHpos _).le
      rwa [← Real.rpow_add hHpos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at hmul
    have h34_ge : (H : ℝ) ^ ((1 : ℝ) / 2) + 1 ≤ (H : ℝ) ^ ((3 : ℝ) / 4) := by
      have hprod : (H : ℝ) ^ ((3 : ℝ) / 4) = (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hHpos]; congr 1; norm_num
      rw [hprod]; nlinarith
    have hlt := Nat.lt_floor_add_one ((H : ℝ) / L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)))
    linarith
  have hY0_ge16 : 16 ≤ Y₀ := by exact_mod_cast le_trans hH12_ge16 hY0_ge_H12
  have hY0_le_div : (Y₀ : ℝ) ≤ (H : ℝ) / L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)) := Nat.floor_le (by positivity)
  have hY0_lt_H : Y₀ + 1 < H := by
    have hexp_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ) := by nlinarith
    have hLbig : (256 : ℝ) ≤ L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)) :=
      le_trans hL256 (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge1)
    have hdiv : (H : ℝ) / L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)) ≤ (H : ℝ) / 256 :=
      div_le_div_of_nonneg_left hHpos.le (by norm_num) hLbig
    have hY0R : (Y₀ : ℝ) + 1 < (H : ℝ) := by
      have hH256R : (256 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH256
      linarith
    exact_mod_cast hY0R
  have hlogY0 : L / 2 ≤ Real.log (Y₀ : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hHpos _) hY0_ge_H12
    rwa [Real.log_rpow hHpos, show (1 : ℝ) / 2 * L = L / 2 by ring] at h1
  have hz_lt_Y0 : z < (Y₀ : ℝ) := by
    have h1 : (H : ℝ) ^ ((1 : ℝ) / 4) < (H : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (H : ℝ) ^ ((1 : ℝ) / 2) = ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
        rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
      rw [hsq]; nlinarith
    linarith
  have hW_ge1 : 1 ≤ W := by
    have hH100 : (2 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [Real.rpow_def_of_pos hHpos]
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 2
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      exact le_trans hexp1 (Real.exp_le_exp.mpr (by linarith))
    have hlt := Nat.lt_floor_add_one ((H : ℝ) ^ ((1 : ℝ) / 100))
    have : (1 : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast this
  have hW4_lt_Y0 : W ^ 4 < Y₀ := by
    have hWle : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
    have h1 : ((W ^ 4 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 25) := by
      push_cast
      calc (W : ℝ) ^ 4 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWle 4
        _ = (H : ℝ) ^ ((1 : ℝ) / 25) := by
          rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 100)), ← Real.rpow_mul hHpos.le]; congr 1; norm_num
    have h2 : (H : ℝ) ^ ((1 : ℝ) / 25) < (H : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < H)) (by norm_num)
    exact_mod_cast lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hY0_ge_H12)
  have hW2_lt_Y0 : W ^ 2 < Y₀ := lt_of_le_of_lt (by
    have : W ^ 4 = W ^ 2 * W ^ 2 := by ring
    nlinarith) hW4_lt_Y0
  have hsplit_Y0 :
      ∑ p ∈ (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p) =
      (∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)) +
      (∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)) := by
    have hunion : (Finset.Ioo 1 H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) =
        (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) ∪
        (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, hH⟩, hP⟩
        by_cases hle : p ≤ Y₀
        · exact Or.inl ⟨⟨h1, by omega⟩, hP⟩
        · exact Or.inr ⟨⟨by omega, hH⟩, hP⟩
      · rintro (⟨⟨h1, hY⟩, hP⟩ | ⟨⟨hY, hH⟩, hP⟩)
        · exact ⟨⟨h1, by omega⟩, hP⟩
        · exact ⟨⟨by omega, hH⟩, hP⟩
    have hdisj : Disjoint
        ((Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)))
        ((Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have ha1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h1).1).2
      have ha2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hPartA : |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)),
        g (H - p)| ≤ (H : ℝ) / L ^ (9 + (k : ℝ)) := by
    have h1 : |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)),
          g (H - p)| ≤
        ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK k (H - p) : ℝ) := by
      have hsub : (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)) ⊆
          (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩; exact Finset.mem_filter.mpr ⟨hI, hpr⟩
      calc |∑ p ∈ _, _|
          ≤ ∑ p ∈ _, |g (H - p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ _, (tauK k (H - p) : ℝ) := Finset.sum_le_sum fun p _ => hg _
        _ ≤ ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK k (H - p) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have hsh := short_interval_tauK_bound k H Y₀ hk hH4 (by omega)
    have hsqrtY : Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) ≤ (H : ℝ) / L ^ ((k : ℝ) ^ 2 + 10 + (k : ℝ)) := by
      have hsq : Real.sqrt (Y₀ : ℝ) ≤ Real.sqrt ((H : ℝ) / L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ))) :=
        Real.sqrt_le_sqrt hY0_le_div
      have hpow2 : L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)) = (L ^ ((k : ℝ) ^ 2 + 10 + (k : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast (L ^ ((k : ℝ) ^ 2 + 10 + (k : ℝ))), ← Real.rpow_mul hLpos.le]; congr 1; ring
      have heq : Real.sqrt ((H : ℝ) / L ^ (2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ))) * Real.sqrt (H : ℝ) =
          (H : ℝ) / L ^ ((k : ℝ) ^ 2 + 10 + (k : ℝ)) := by
        rw [hpow2, Real.sqrt_div hHpos.le, Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le, div_mul_eq_mul_div,
          Real.mul_self_sqrt hHpos.le]
      exact (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)).trans_eq heq
    have hLp : (L + 1) ^ (k ^ 2) ≤ L ^ ((k : ℝ) ^ 2 + 1) := by
      have h1 : (L + 1) ^ (k ^ 2) ≤ (2 : ℝ) ^ (k ^ 2) * L ^ (k ^ 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
      calc (L + 1) ^ (k ^ 2) ≤ (2 : ℝ) ^ (k ^ 2) * L ^ (k ^ 2) := h1
        _ ≤ L * L ^ (k ^ 2) := mul_le_mul_of_nonneg_right hL2k2 (by positivity)
        _ = L ^ ((k : ℝ) ^ 2 + 1) := by
            rw [← Real.rpow_natCast L (k ^ 2), show L * L ^ ((k ^ 2 : ℕ) : ℝ) =
              L ^ (1 : ℝ) * L ^ ((k ^ 2 : ℕ) : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hLpos]
            congr 1; push_cast; ring
    have hratio : ((H : ℝ) / L ^ ((k : ℝ) ^ 2 + 10 + (k : ℝ))) * L ^ ((k : ℝ) ^ 2 + 1) = (H : ℝ) / L ^ (9 + (k : ℝ)) := by
      have hsplit10 : L ^ ((k : ℝ) ^ 2 + 10 + (k : ℝ)) = L ^ ((k : ℝ) ^ 2 + 1) * L ^ (9 + (k : ℝ)) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hsplit10]
      have hne1 : L ^ ((k : ℝ) ^ 2 + 1) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      have hne2 : L ^ (9 + (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      field_simp [hne1, hne2]
    calc |∑ p ∈ _, _|
        ≤ Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k ^ 2) := le_trans h1 hsh
      _ ≤ ((H : ℝ) / L ^ ((k : ℝ) ^ 2 + 10 + (k : ℝ))) * L ^ ((k : ℝ) ^ 2 + 1) :=
          mul_le_mul hsqrtY hLp (by positivity) (by positivity)
      _ = (H : ℝ) / L ^ (9 + (k : ℝ)) := hratio
  have hL12 : L ^ (12 + (k : ℝ)) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith : (12 + (k : ℝ)) ≤ 2 * (k : ℝ) ^ 2 + 20 + 2 * (k : ℝ)))
      (le_trans hLcut_H hz_le_H14)
  have hPartB_tot := typical_titchmarsh_hi_bound (K := K) hH4 hε'0 hε'1 hM_div1 hCI hCII
    hY0_ge16 hY0_lt_H hW_ge1 hW4_lt_Y0 hW2_lt_Y0 hL1 hL12 hlogY0 hz_lt_Y0 htau_rpow g hg
    (fun X hX J hJ a ha => hI_prop H X hH_I hX g hg (hap X hX) J hJ a ha)
    (fun X hX J hJ b hb => hII_prop X hX J hJ b hb)
  rw [hsplit_Y0]
  have htri_tot := abs_add_le
    (∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p))
    (∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p))
  have hsum_le : |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)| +
      |∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)| ≤
      C_typ * ((H : ℝ) / L ^ (9 + (k : ℝ))) := by
    simp only [C_typ]; linarith [hPartA, hPartB_tot]
  calc |∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p) +
        ∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)|
      ≤ C_typ * ((H : ℝ) / L ^ (9 + (k : ℝ))) := le_trans htri_tot hsum_le

end ShiftedPrimeWindow
