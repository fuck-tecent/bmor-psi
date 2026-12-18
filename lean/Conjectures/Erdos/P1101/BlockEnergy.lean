import Mathlib
import Conjectures.Erdos.P1101.BlockSampling

open scoped Classical BigOperators RealInnerProductSpace

namespace Conjectures.Erdos.P1101
noncomputable section
namespace BlockEnergy

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {A S : Finset ι} {v : ι → V} {u : V} {j h k r t : ℕ} {δ : ℝ}

def dyadic (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹

theorem dyadic_zpow (j : ℕ) : dyadic j = (2 : ℝ) ^ (-(j : ℤ)) := by
  rw [zpow_neg, zpow_natCast, dyadic]

theorem dyadic_pos (j : ℕ) : 0 < dyadic j := by unfold dyadic; positivity

theorem dyadic_succ (j : ℕ) : 2 * dyadic (j + 1) = dyadic j := by
  unfold dyadic
  rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

theorem dyadic_budget (j : ℕ) : (4 : ℝ) ^ j * dyadic j ^ 2 = 1 := by
  rw [dyadic, inv_pow, ← pow_mul, mul_comm j, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_inv_cancel₀ (by positivity)

abbrev SignedLetter (A : Finset ι) := Option (Bool × ↥A)

theorem alphabet_card (A : Finset ι) : Fintype.card (SignedLetter A) = 2 * A.card + 1 := by
  simp [SignedLetter]

theorem word_card (A : Finset ι) (j : ℕ) :
    Fintype.card (Fin (4 ^ j) → SignedLetter A) = (2 * A.card + 1) ^ (4 ^ j) := by
  rw [Fintype.card_fun, alphabet_card, Fintype.card_fin]

def letterVec (v : ι → V) (δ : ℝ) : SignedLetter A → V
  | none => 0
  | some (true, y) => δ • v y.val
  | some (false, y) => δ • (-v y.val)

def wordEval (v : ι → V) (δ : ℝ) (w : Fin t → SignedLetter A) : V :=
  ∑ idx, letterVec v δ (w idx)

def markSet (v : ι → V) (δ : ℝ) (w : Fin t → SignedLetter A) : Finset ι :=
  A.filter fun y => δ < |⟪v y, wordEval v δ w⟫|

def extendWord (w : Fin t → SignedLetter A) (letter : SignedLetter A) :
    Fin (t + 1) → SignedLetter A := Fin.cons letter w

theorem eval_extend (v : ι → V) (δ : ℝ) (w : Fin t → SignedLetter A) (letter : SignedLetter A) :
    wordEval v δ (extendWord w letter) = wordEval v δ w + letterVec v δ letter := by
  rw [wordEval, Fin.sum_univ_succ]
  simp [extendWord, wordEval, add_comm]

theorem energy_drop {res vec : V} (hv : ‖vec‖ ≤ 1) (hδ : 0 < δ) (herr : δ < ⟪vec, res⟫) :
    ‖res - δ • vec‖ ^ 2 < ‖res‖ ^ 2 - δ ^ 2 := by
  have hv' : ‖δ • vec‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hv
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm vec res]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv' 2, mul_lt_mul_of_pos_left herr hδ]

theorem improving_letter (hv : ∀ y ∈ A, ‖v y‖ ≤ 1) (hδ : 0 < δ) (res : V)
    {y : ι} (hy : y ∈ A) (herr : δ < |⟪v y, res⟫|) :
    ∃ letter : SignedLetter A, ‖res - letterVec v δ letter‖ ^ 2 < ‖res‖ ^ 2 - δ ^ 2 := by
  rcases lt_abs.mp herr with hpos | hneg
  · exact ⟨some (true, ⟨y, hy⟩), energy_drop (hv y hy) hδ hpos⟩
  · refine ⟨some (false, ⟨y, hy⟩), energy_drop (vec := -v y) ?_ hδ ?_⟩
    · simpa using hv y hy
    · rw [inner_neg_left]
      linarith

theorem greedy_progress (hv : ∀ y ∈ A, ‖v y‖ ≤ 1) (hδ : 0 < δ) (u : V) (t : ℕ) :
    ∃ w : Fin t → SignedLetter A,
      (∀ y ∈ A, |⟪v y, u - wordEval v δ w⟫| ≤ δ) ∨
      ‖u - wordEval v δ w‖ ^ 2 + (t : ℝ) * δ ^ 2 ≤ ‖u‖ ^ 2 := by
  induction t with
  | zero => exact ⟨fun _ => none, Or.inr (by simp [wordEval])⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases hgood : ∀ y ∈ A, |⟪v y, u - wordEval v δ w⟫| ≤ δ
    · refine ⟨extendWord w none, Or.inl ?_⟩
      simpa only [eval_extend, letterVec, add_zero] using hgood
    · have hold := hw.resolve_left hgood
      push Not at hgood
      obtain ⟨y, hy, herr⟩ := hgood
      obtain ⟨letter, hdrop⟩ := improving_letter hv hδ _ hy herr
      refine ⟨extendWord w letter, Or.inr ?_⟩
      rw [eval_extend, ← sub_sub, Nat.cast_succ]
      linarith

theorem greedy_word (hv : ∀ y ∈ A, ‖v y‖ ≤ 1) (hu : ‖u‖ ≤ 1) (j : ℕ) :
    ∃ w : Fin (4 ^ j) → SignedLetter A, ∀ y ∈ A,
      |⟪v y, u - wordEval v (dyadic j) w⟫| ≤ dyadic j := by
  obtain ⟨w, hw⟩ := greedy_progress hv (dyadic_pos j) u (4 ^ j)
  refine ⟨w, ?_⟩
  rcases hw with hgood | hbudget
  · exact hgood
  · push_cast at hbudget
    rw [dyadic_budget] at hbudget
    have he : u - wordEval v (dyadic j) w = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hu 2]
    intro y _
    rw [he, inner_zero_right, abs_zero]
    exact (dyadic_pos j).le

theorem mark_subset {w : Fin t → SignedLetter A}
    (hw : ∀ y ∈ A, |⟪v y, u - wordEval v δ w⟫| ≤ δ)
    (hs : ∀ y ∈ A, y ∉ S → ⟪v y, u⟫ = 0) : markSet v δ w ⊆ S := by
  intro y hy
  obtain ⟨ha, hmark⟩ := Finset.mem_filter.mp hy
  by_contra hn
  have he := hw y ha
  rw [inner_sub_right, hs y ha hn, zero_sub, abs_neg] at he
  exact hmark.not_ge he

theorem large_marked {w : Fin t → SignedLetter A}
    (hw : ∀ y ∈ A, |⟪v y, u - wordEval v δ w⟫| ≤ δ)
    {y : ι} (hy : y ∈ A) (hbig : 2 * δ < |⟪v y, u⟫|) : y ∈ markSet v δ w := by
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  have he := hw y hy
  rw [inner_sub_right] at he
  linarith [abs_sub_abs_le_abs_sub ⟪v y, u⟫ ⟪v y, wordEval v δ w⟫]

theorem greedy_marks (hv : ∀ y ∈ A, ‖v y‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hs : ∀ y ∈ A, y ∉ S → ⟪v y, u⟫ = 0) (j : ℕ) :
    ∃ w : Fin (4 ^ j) → SignedLetter A, markSet v (dyadic j) w ⊆ S ∧
      A.filter (fun y => 2 * dyadic j < |⟪v y, u⟫|) ⊆ markSet v (dyadic j) w := by
  obtain ⟨w, hw⟩ := greedy_word hv hu j
  refine ⟨w, mark_subset hw hs, ?_⟩
  intro y hy
  exact large_marked hw (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2

def shell (j : ℕ) (z : ℝ) : ℝ :=
  (4 * dyadic j) ^ 2 * (if 2 * dyadic j < |z| then (1 : ℝ) else 0)

theorem shell_nonneg (j : ℕ) (z : ℝ) : 0 ≤ shell j z := by
  unfold shell
  split <;> positivity

theorem shell_bound {z : ℝ} (hz : |z| ≤ 1) (h : ℕ) :
    z ^ 2 ≤ (2 * dyadic h) ^ 2 + ∑ j ∈ Finset.Icc 1 h, shell j z := by
  induction h with
  | zero =>
    have hb := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at hb
    norm_num [dyadic]
    linarith
  | succ h ih =>
    by_cases hs : 2 * dyadic (h + 1) < |z|
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ h + 1)]
      have hw : shell (h + 1) z = (2 * dyadic h) ^ 2 := by
        rw [shell, ite_eq_left hs, mul_one, ← dyadic_succ h]
        ring
      rw [hw]
      linarith [sq_nonneg (2 * dyadic (h + 1))]
    · have hb := pow_le_pow_left₀ (abs_nonneg z) (le_of_not_gt hs) 2
      rw [sq_abs] at hb
      exact hb.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => shell_nonneg _ _)))

theorem dyadic_shell {z : ℝ} (hz : |z| ≤ 1) (h : ℕ) :
    z ^ 2 ≤ (2 * (2 : ℝ) ^ (-(h : ℤ))) ^ 2 + ∑ j ∈ Finset.Icc 1 h,
      (2 * (2 : ℝ) ^ (1 - (j : ℤ))) ^ 2 *
        (if 2 * (2 : ℝ) ^ (-(j : ℤ)) < |z| then (1 : ℝ) else 0) := by
  refine (shell_bound hz h).trans_eq ?_
  rw [dyadic_zpow]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [shell, dyadic_zpow, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

theorem fraction_union {α β : Type*} (pool : Finset α) (indices : Finset β)
    (bad : α → Prop) (event : β → α → Prop) [DecidablePred bad] [∀ idx, DecidablePred (event idx)]
    {bound : ℝ} (hcover : ∀ pt ∈ pool, bad pt → ∃ idx ∈ indices, event idx pt)
    (hprob : ∀ idx ∈ indices, ((pool.filter (event idx)).card : ℝ) / pool.card ≤ bound) :
    ((pool.filter bad).card : ℝ) / pool.card ≤ indices.card * bound := by
  have hsub : pool.filter bad ⊆ indices.biUnion (fun idx => pool.filter (event idx)) := by
    intro pt hp
    obtain ⟨hpt, hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨idx, hi, he⟩ := hcover pt hpt hb
    exact Finset.mem_biUnion.mpr ⟨idx, hi, Finset.mem_filter.mpr ⟨hpt, he⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ((∑ idx ∈ indices, (pool.filter (event idx)).card : ℕ) : ℝ) / pool.card :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
    _ = ∑ idx ∈ indices, ((pool.filter (event idx)).card : ℝ) / pool.card := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _idx ∈ indices, bound := Finset.sum_le_sum hprob
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem dyadic_anti {small large : ℕ} (hle : small ≤ large) : dyadic large ≤ dyadic small :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)

theorem word_budget (ha : 2 * A.card + 1 ≤ 2 ^ h) (j : ℕ) :
    (Fintype.card (Fin (4 ^ j) → SignedLetter A) : ℝ) * dyadic (2 * h * 4 ^ j) ≤ dyadic h := by
  have hc : (Fintype.card (Fin (4 ^ j) → SignedLetter A) : ℝ) ≤ (2 : ℝ) ^ (h * 4 ^ j) := by
    rw [word_card, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left ha (4 ^ j)
  have hle : h ≤ h * 4 ^ j := Nat.le_mul_of_pos_right h (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ (h * 4 ^ j) * dyadic (2 * h * 4 ^ j) :=
      mul_le_mul_of_nonneg_right hc (dyadic_pos _).le
    _ = dyadic (h * 4 ^ j) := by
      rw [show 2 * h * 4 ^ j = h * 4 ^ j + h * 4 ^ j by ring, dyadic, dyadic, pow_add,
        mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ _ := dyadic_anti hle

def BadScale (A : Finset ι) (v : ι → V) (h j : ℕ) (S : Finset ι) : Prop :=
  ∃ w : Fin (4 ^ j) → SignedLetter A,
    2 * h * 4 ^ j < (markSet v (dyadic j) w).card ∧ markSet v (dyadic j) w ⊆ S

theorem marked_fraction (hk : 2 * k ≤ A.card) (marked : Finset ι) (limit : ℕ) :
    (((A.powersetCard k).filter (fun S => limit < marked.card ∧ marked ⊆ S)).card : ℝ) /
      (A.powersetCard k).card ≤ dyadic limit := by
  by_cases hb : limit < marked.card
  · simp only [hb, true_and]
    have hp := BlockSampling.containing_bound A marked hk
    rw [inv_pow] at hp
    exact hp.trans (dyadic_anti hb.le)
  · simpa [hb] using (dyadic_pos limit).le

theorem scale_fraction (hk : 2 * k ≤ A.card) (ha : 2 * A.card + 1 ≤ 2 ^ h) (v : ι → V) (j : ℕ) :
    (((A.powersetCard k).filter (BadScale A v h j)).card : ℝ) / (A.powersetCard k).card ≤ dyadic h := by
  have hb := fraction_union (A.powersetCard k) (Finset.univ : Finset (Fin (4 ^ j) → SignedLetter A))
    (BadScale A v h j) (fun w S => 2 * h * 4 ^ j < (markSet v (dyadic j) w).card ∧
      markSet v (dyadic j) w ⊆ S)
    (fun _ _ ⟨w, hw⟩ => ⟨w, Finset.mem_univ _, hw⟩)
    (fun w _ => marked_fraction hk (markSet v (dyadic j) w) (2 * h * 4 ^ j))
  rw [Finset.card_univ] at hb
  exact hb.trans (word_budget ha j)

theorem shell_sum (values : ι → ℝ)
    (hc : (A.filter (fun y => 2 * dyadic j < |values y|)).card ≤ 2 * h * 4 ^ j) :
    ∑ y ∈ A, shell j (values y) ≤ 32 * (h : ℝ) := by
  unfold shell
  rw [← Finset.mul_sum, Finset.sum_boole]
  calc
    _ ≤ (4 * dyadic j) ^ 2 * ((2 * h * 4 ^ j : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (sq_nonneg _)
    _ = 32 * (h : ℝ) * (4 ^ j * dyadic j ^ 2) := by push_cast; ring
    _ = _ := by rw [dyadic_budget, mul_one]

theorem energy_of_shells (values : ι → ℝ) (ha : 2 * A.card + 1 ≤ 2 ^ h)
    (hv : ∀ y ∈ A, |values y| ≤ 1)
    (hc : ∀ j ∈ Finset.Icc 1 h,
      (A.filter (fun y => 2 * dyadic j < |values y|)).card ≤ 2 * h * 4 ^ j) :
    ∑ y ∈ A, (values y) ^ 2 ≤ 4 + 32 * (h : ℝ) ^ 2 := by
  have hcard : (A.card : ℝ) ≤ (4 : ℝ) ^ h := by
    exact_mod_cast (show A.card ≤ 4 ^ h from
      le_trans (by omega : A.card ≤ 2 ^ h) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) h))
  have hres : (A.card : ℝ) * (2 * dyadic h) ^ 2 ≤ 4 := by
    apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans
    rw [mul_pow, mul_left_comm, dyadic_budget]
    norm_num
  calc
    _ ≤ ∑ y ∈ A, ((2 * dyadic h) ^ 2 + ∑ j ∈ Finset.Icc 1 h, shell j (values y)) :=
      Finset.sum_le_sum (fun y hy => shell_bound (hv y hy) h)
    _ = (A.card : ℝ) * (2 * dyadic h) ^ 2 + ∑ j ∈ Finset.Icc 1 h, ∑ y ∈ A, shell j (values y) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ 4 + ∑ _j ∈ Finset.Icc 1 h, 32 * (h : ℝ) := by
      exact add_le_add hres (Finset.sum_le_sum fun j hj => shell_sum values (hc j hj))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring

theorem scalar_unit (hv : ∀ y ∈ A, ‖v y‖ ≤ 1) (ha : 2 * A.card + 1 ≤ 2 ^ h)
    (hgood : ∀ j ∈ Finset.Icc 1 h, ¬BadScale A v h j S) (hu : ‖u‖ ≤ 1)
    (hs : ∀ y ∈ A, y ∉ S → ⟪v y, u⟫ = 0) :
    ∑ y ∈ A, ⟪v y, u⟫ ^ 2 ≤ 4 + 32 * (h : ℝ) ^ 2 := by
  apply energy_of_shells (fun y => ⟪v y, u⟫) ha
  · intro y hy
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans (hv y hy))
  · intro j hj
    obtain ⟨w, hsub, hc⟩ := greedy_marks hv hu hs j
    exact (Finset.card_le_card hc).trans (le_of_not_gt fun hbig => hgood j hj ⟨w, hbig, hsub⟩)

def ScalarEnergy (A S : Finset ι) (v : ι → V) (h : ℕ) : Prop :=
  ∀ u : V, (∀ y ∈ A, y ∉ S → ⟪v y, u⟫ = 0) →
    ∑ y ∈ A, ⟪v y, u⟫ ^ 2 ≤ (4 + 32 * (h : ℝ) ^ 2) * ‖u‖ ^ 2

theorem scalar_of_good (hv : ∀ y ∈ A, ‖v y‖ ≤ 1) (ha : 2 * A.card + 1 ≤ 2 ^ h)
    (hgood : ∀ j ∈ Finset.Icc 1 h, ¬BadScale A v h j S) : ScalarEnergy A S v h := by
  intro u hs
  by_cases hu : u = 0
  · simp [hu]
  have hp := norm_pos_iff.mpr hu
  have hunit : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hz : ∀ y ∈ A, y ∉ S → ⟪v y, ‖u‖⁻¹ • u⟫ = 0 := by
    intro y hy hn
    rw [real_inner_smul_right, hs y hy hn, mul_zero]
  have hb := scalar_unit hv ha hgood hunit hz
  simp only [real_inner_smul_right, mul_pow, inv_pow, ← Finset.mul_sum] at hb
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hb
  exact hb

theorem scalar_energy (hk : 2 * k ≤ A.card) (_hh : 1 ≤ h) (ha : 2 * A.card + 1 ≤ 2 ^ h)
    (hv : ∀ y ∈ A, ‖v y‖ ≤ 1) :
    (((A.powersetCard k).filter (fun S => ¬ScalarEnergy A S v h)).card : ℝ) /
      (A.powersetCard k).card ≤ (h : ℝ) * (2 : ℝ) ^ (-(h : ℤ)) := by
  have hcover : ∀ S ∈ A.powersetCard k, ¬ScalarEnergy A S v h → ∃ j ∈ Finset.Icc 1 h, BadScale A v h j S := by
    intro S _ hbad
    by_contra! hgood
    exact hbad (scalar_of_good hv ha hgood)
  have hp := fraction_union (A.powersetCard k) (Finset.Icc 1 h) (fun S => ¬ScalarEnergy A S v h)
    (BadScale A v h) hcover (fun j _ => scale_fraction hk ha v j)
  rw [Nat.card_Icc, Nat.add_sub_cancel, dyadic_zpow] at hp
  exact hp

section Planes

variable [FiniteDimensional ℝ V] {W : ι → Submodule ℝ V}

def padded (r : ℕ) (W : ι → Submodule ℝ V) (col : Fin r) (y : ι) : V :=
  if hc : col.val < Module.finrank ℝ (W y) then
    (stdOrthonormalBasis ℝ (W y) ⟨col.val, hc⟩ : W y).val
  else 0

theorem padded_norm (W : ι → Submodule ℝ V) (col : Fin r) (y : ι) : ‖padded r W col y‖ ≤ 1 := by
  unfold padded
  split
  · rename_i hc
    exact ((stdOrthonormalBasis ℝ (W y)).orthonormal.1 ⟨col.val, hc⟩).le
  · simp

theorem padded_mem (W : ι → Submodule ℝ V) (col : Fin r) (y : ι) : padded r W col y ∈ W y := by
  unfold padded
  split
  · exact Subtype.property _
  · exact (W y).zero_mem

theorem padded_zero (W : ι → Submodule ℝ V) (col : Fin r) (y : ι) (x : V)
    (hz : (W y).starProjection x = 0) : ⟪padded r W col y, x⟫ = 0 := by
  have he := (W y).inner_starProjection_left_eq_right (padded r W col y) x
  rw [Submodule.starProjection_eq_self_iff.mpr (padded_mem W col y), hz, inner_zero_right] at he
  exact he

theorem padded_sum (W : ι → Submodule ℝ V) (y : ι) (hr : Module.finrank ℝ (W y) ≤ r) (x : V) :
    ‖(W y).starProjection x‖ ^ 2 = ∑ col : Fin r, ⟪padded r W col y, x⟫ ^ 2 := by
  let basis := stdOrthonormalBasis ℝ (W y)
  let embed := Fin.castLEEmb hr
  let active := Finset.univ.image embed
  have hactive : ∀ col : Fin r, col ∉ active → padded r W col y = 0 := by
    intro col hn
    have hlt : ¬col.val < Module.finrank ℝ (W y) := fun hc =>
      hn (Finset.mem_image.mpr ⟨⟨col.val, hc⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padded, hlt]
  have he : ∀ idx, padded r W (embed idx) y = (basis idx).val := by
    intro idx
    unfold padded
    rw [dite_eq_left (show (embed idx).val < Module.finrank ℝ (W y) from idx.isLt)]
    rfl
  calc
    _ = ‖(W y).orthogonalProjectionOnto x‖ ^ 2 := rfl
    _ = ∑ idx, ⟪basis idx, (W y).orthogonalProjectionOnto x⟫ ^ 2 := (basis.sum_sq_inner_right _).symm
    _ = ∑ col ∈ active, ⟪padded r W col y, x⟫ ^ 2 := by
      rw [show active = Finset.univ.image embed from rfl, Finset.sum_image embed.injective.injOn]
      apply Finset.sum_congr rfl
      intro idx _
      rw [he, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro col _ hn
      simp [hactive col hn]

theorem padded_columns (hr : ∀ y ∈ A, Module.finrank ℝ (W y) ≤ r) :
    ∃ cols : Fin r → ι → V, (∀ col y, ‖cols col y‖ ≤ 1) ∧
      (∀ y ∈ A, ∀ x : V, ‖(W y).starProjection x‖ ^ 2 = ∑ col, ⟪cols col y, x⟫ ^ 2) ∧
      ∀ y (x : V), (W y).starProjection x = 0 → ∀ col, ⟪cols col y, x⟫ = 0 :=
  ⟨padded r W, padded_norm W, fun y hy => padded_sum W y (hr y hy),
    fun y x hz col => padded_zero W col y x hz⟩

def PlaneEnergy (A S : Finset ι) (W : ι → Submodule ℝ V) (r h : ℕ) : Prop :=
  ∀ x : V, (∀ y ∈ A, y ∉ S → (W y).starProjection x = 0) →
    ∑ y ∈ A, ‖(W y).starProjection x‖ ^ 2 ≤ (r : ℝ) * (4 + 32 * (h : ℝ) ^ 2) * ‖x‖ ^ 2

theorem plane_of_columns (hr : ∀ y ∈ A, Module.finrank ℝ (W y) ≤ r)
    (hcols : ∀ col : Fin r, ScalarEnergy A S (padded r W col) h) : PlaneEnergy A S W r h := by
  intro x hz
  calc
    _ = ∑ y ∈ A, ∑ col : Fin r, ⟪padded r W col y, x⟫ ^ 2 :=
      Finset.sum_congr rfl fun y hy => padded_sum W y (hr y hy) x
    _ = ∑ col : Fin r, ∑ y ∈ A, ⟪padded r W col y, x⟫ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _col : Fin r, (4 + 32 * (h : ℝ) ^ 2) * ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro col _
      exact hcols col x (fun y hy hn => padded_zero W col y x (hz y hy hn))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem plane_energy (hk : 2 * k ≤ A.card) (hh : 1 ≤ h) (ha : 2 * A.card + 1 ≤ 2 ^ h)
    (hr : ∀ y ∈ A, Module.finrank ℝ (W y) ≤ r) :
    (((A.powersetCard k).filter (fun S => ¬PlaneEnergy A S W r h)).card : ℝ) /
      (A.powersetCard k).card ≤ (r : ℝ) * h * (2 : ℝ) ^ (-(h : ℤ)) := by
  have hcover : ∀ S ∈ A.powersetCard k, ¬PlaneEnergy A S W r h →
      ∃ col ∈ (Finset.univ : Finset (Fin r)), ¬ScalarEnergy A S (padded r W col) h := by
    intro S _ hb
    by_contra! hgood
    exact hb (plane_of_columns hr (fun col => hgood col (Finset.mem_univ _)))
  have hp := fraction_union (A.powersetCard k) Finset.univ (fun S => ¬PlaneEnergy A S W r h)
    (fun col S => ¬ScalarEnergy A S (padded r W col) h) hcover
    (fun col _ => scalar_energy hk hh ha (fun y _ => padded_norm W col y))
  rw [Finset.card_univ, Fintype.card_fin, ← mul_assoc] at hp
  exact hp

end Planes

open BlockSampling

theorem prob_partition {α β : Type*} [Fintype α] [Nonempty α] (key : α → β) (bad : α → Prop)
    {bound : ℝ} (hp : ∀ ref, prob (fun pt => key pt = key ref ∧ bad pt) ≤
      prob (fun pt => key pt = key ref) * bound) : prob bad ≤ bound := by
  let labels := Finset.univ.image key
  have hsum : ∀ event : α → Prop, prob event =
      ∑ label ∈ labels, prob (fun pt => key pt = label ∧ event pt) := by
    intro event
    unfold prob
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro pt _
    rw [Finset.sum_eq_single (key pt)]
    · by_cases he : event pt <;> simp [he]
    · intro label _ hne
      simp [Ne.symm hne]
    · exact fun hn => False.elim (hn (Finset.mem_image.mpr ⟨pt, Finset.mem_univ _, rfl⟩))
  have htotal : ∑ label ∈ labels, prob (fun pt => key pt = label) = 1 := by
    have ht := hsum (fun _ => True)
    simp only [and_true] at ht
    rw [← ht]
    simp [prob]
  rw [hsum bad]
  calc
    _ ≤ ∑ label ∈ labels, prob (fun pt => key pt = label) * bound := by
      apply Finset.sum_le_sum
      intro label hl
      obtain ⟨ref, _, rfl⟩ := Finset.mem_image.mp hl
      exact hp ref
    _ = bound := by rw [← Finset.sum_mul, htotal, one_mul]

end BlockEnergy

namespace BlockSchedule
open BlockEnergy BlockSampling

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : Finset ℕ} (B : BlockSchedule) {j d h r : ℕ}

def backgroundKey (noise : B.Noise) (j d : ℕ) (π : PoolOrder U) :=
  (B.A_set π noise j d, fun pos : {pos : Fin U.card //
    pos ∉ slicePos U.card (B.l_pos j) (B.endPt noise j d)} => elem π pos.val)

theorem backgroundKey_eq (noise : B.Noise) (π ref : PoolOrder U) :
    B.backgroundKey noise j d π = B.backgroundKey noise j d ref ↔ B.sameBackground π ref noise j d := by
  rw [backgroundKey, backgroundKey, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, he⟩
    exact ⟨ha, fun pos hp => congrFun he ⟨pos, hp⟩⟩
  · rintro ⟨ha, he⟩
    exact ⟨ha, funext (fun pos => he pos.val pos.property)⟩

theorem reorder_of_background {π ref : PoolOrder U} {noise : B.Noise}
    (hb : B.sameBackground π ref noise j d) :
    ∃ σ : Equiv.Perm (Fin U.card), Supported σ (B.l_pos j) (B.endPt noise j d) ∧ reorder σ ref = π := by
  refine ⟨π.trans ref.symm, ?_, ?_⟩
  · intro pos hp
    have he : π pos = ref pos := Subtype.ext (hb.2 pos hp)
    rw [Equiv.trans_apply, he, Equiv.symm_apply_apply]
  · apply Equiv.ext
    intro pos
    exact ref.apply_symm_apply (π pos)

theorem conditional_energy (ref : PoolOrder U) (noise : B.Noise) (hu : B.m ≤ U.card)
    (hj : j ≤ B.J) (hd : d ≤ B.J + 1) (hh : 1 ≤ h)
    (ha : 2 * (B.A_set ref noise j d).card + 1 ≤ 2 ^ h)
    (W : PoolOrder U → ℕ → Submodule ℝ V)
    (hstable : ∀ σ, Supported σ (B.l_pos j) (B.endPt noise j d) → W (reorder σ ref) = W ref)
    (hr : ∀ y ∈ B.A_set ref noise j d, Module.finrank ℝ (W ref y) ≤ r) :
    prob (fun π => B.sameBackground π ref noise j d ∧
      ¬PlaneEnergy (B.A_set π noise j d) (B.S_set π j) (W π) r h) ≤
    prob (fun π => B.sameBackground π ref noise j d) * ((r : ℝ) * h * (2 : ℝ) ^ (-(h : ℤ))) := by
  let bad := fun S => ¬PlaneEnergy (B.A_set ref noise j d) S (W ref) r h
  have himp : ∀ π, (B.sameBackground π ref noise j d ∧
      ¬PlaneEnergy (B.A_set π noise j d) (B.S_set π j) (W π) r h) →
      B.sameBackground π ref noise j d ∧ bad (B.S_set π j) := by
    rintro π ⟨hb, hbad⟩
    obtain ⟨σ, hs, he⟩ := B.reorder_of_background hb
    have hw : W π = W ref := he ▸ hstable σ hs
    rw [hb.1, hw] at hbad
    exact ⟨hb, hbad⟩
  refine (prob_mono himp).trans ?_
  rw [B.conditional_S ref noise hu hj hd bad, mul_div_assoc]
  have hk := B.S_half_A ref noise hu hj hd
  rw [B.S_card ref hu] at hk
  exact mul_le_mul_of_nonneg_left (plane_energy hk hh ha hr) (prob_nonneg _)

theorem stage_energy (hu : B.m ≤ U.card) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) (hh : 1 ≤ h)
    (ha : ∀ (π : PoolOrder U) noise, 2 * (B.A_set π noise j d).card + 1 ≤ 2 ^ h)
    (W : PoolOrder U → B.Noise → ℕ → Submodule ℝ V)
    (hstable : ∀ π noise σ, Supported σ (B.l_pos j) (B.endPt noise j d) →
      W (reorder σ π) noise = W π noise)
    (hr : ∀ π noise, ∀ y ∈ B.A_set π noise j d, Module.finrank ℝ (W π noise y) ≤ r) :
    prob (fun pt : PoolOrder U × B.Noise =>
      ¬PlaneEnergy (B.A_set pt.1 pt.2 j d) (B.S_set pt.1 j) (W pt.1 pt.2) r h) ≤
      (r : ℝ) * h * (2 : ℝ) ^ (-(h : ℤ)) := by
  let _ : Nonempty (PoolOrder U) := ⟨U.equivFin.symm⟩
  rw [prob_pair]
  apply Finset.expect_le Finset.univ_nonempty
  intro noise _
  apply prob_partition (B.backgroundKey noise j d)
  intro ref
  simp_rw [B.backgroundKey_eq]
  exact B.conditional_energy ref noise hu hj hd hh (ha ref noise) (fun π => W π noise)
    (hstable ref noise) (hr ref noise)

theorem A_card_le_m (π : PoolOrder U) (noise : B.Noise) (hu : B.m ≤ U.card) (hj : j ≤ B.J) (d : ℕ) :
    (B.A_set π noise j d).card ≤ B.m := by
  have he := B.end_le noise hj d
  rw [A_set, card_slice π (he.trans hu)]
  exact (Nat.sub_le _ _).trans he

theorem stage_energy_of_size (hu : B.m ≤ U.card) (hj : j ≤ B.J) (hd : d ≤ B.J + 1)
    (hh : 1 ≤ h) (hm : 2 * B.m + 1 ≤ 2 ^ h)
    (W : PoolOrder U → B.Noise → ℕ → Submodule ℝ V)
    (hstable : ∀ π noise σ, Supported σ (B.l_pos j) (B.endPt noise j d) →
      W (reorder σ π) noise = W π noise)
    (hr : ∀ π noise, ∀ y ∈ B.A_set π noise j d, Module.finrank ℝ (W π noise y) ≤ r) :
    prob (fun pt : PoolOrder U × B.Noise =>
      ¬PlaneEnergy (B.A_set pt.1 pt.2 j d) (B.S_set pt.1 j) (W pt.1 pt.2) r h) ≤
      (r : ℝ) * h * (2 : ℝ) ^ (-(h : ℤ)) := by
  apply B.stage_energy hu hj hd hh _ W hstable hr
  intro π noise
  have := B.A_card_le_m π noise hu hj d
  omega

end BlockSchedule

namespace BlockEnergy
open Filter

def energyHeight (m : ℕ) := Nat.clog 2 (2 * m + 1)

theorem energyHeight_pos {m : ℕ} (hm : 0 < m) : 1 ≤ energyHeight m :=
  Nat.clog_pos (by decide) (by omega)

theorem energyHeight_lower (m : ℕ) : 2 * m + 1 ≤ 2 ^ energyHeight m :=
  Nat.le_pow_clog (by decide) _

theorem energyHeight_upper {m : ℕ} (hm : 0 < m) : 2 ^ energyHeight m ≤ 4 * m := by
  have hp := energyHeight_pos hm
  have hl : 2 ^ (energyHeight m).pred < 2 * m + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  calc
    _ = 2 ^ ((energyHeight m).pred + 1) := by rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel hp]
    _ = 2 ^ (energyHeight m).pred * 2 := pow_succ _ _
    _ ≤ _ := by omega

theorem energyHeight_tendsto : Tendsto energyHeight atTop atTop := by
  apply tendsto_atTop.2
  intro bound
  filter_upwards [eventually_ge_atTop (2 ^ bound : ℕ)] with m hm
  exact le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ bound < 2 * m + 1))

theorem error_tendsto (r : ℕ) :
    Tendsto (fun m => (r : ℝ) * energyHeight m * (2 : ℝ) ^ (-(energyHeight m : ℤ))) atTop (nhds 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).comp
    energyHeight_tendsto
  simpa only [Function.comp_def, pow_one, mul_zero, zpow_neg, zpow_natCast, div_eq_mul_inv,
    mul_assoc] using ht.const_mul (r : ℝ)

theorem height_growth (coeff : ℝ) {power : ℝ} (hp : 0 < power) :
    ∀ᶠ m : ℕ in atTop, coeff * (energyHeight m : ℝ) ^ 2 ≤ (m : ℝ) ^ power := by
  have hbase := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hp
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 2 hbase).comp energyHeight_tendsto).const_mul
    ((4 : ℝ) ^ power * coeff)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with m hm hsmall
  change 4 ^ power * coeff * ((energyHeight m : ℝ) ^ 2 / ((2 : ℝ) ^ power) ^ energyHeight m) < 1 at hsmall
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hsmall
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 4 ^ power)
  rw [← mul_assoc]
  refine hsmall.le.trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm power,
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast energyHeight_upper hm) hp.le

theorem contraction_of_growth {m γ factor : ℝ} (hm : 0 < m) (hf : factor ≤ m ^ (2 * γ)) :
    (m ^ (-2 * γ)) ^ 2 * factor ≤ (m ^ (-γ)) ^ 2 := by
  refine (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hm.le, ← Real.rpow_mul_natCast hm.le, ← Real.rpow_add hm]
  congr 1
  push_cast
  ring

theorem energy_contraction (r : ℕ) {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ((m : ℝ) ^ (-2 * γ)) ^ 2 *
      (1 + (r : ℝ) * (4 + 32 * (energyHeight m : ℝ) ^ 2)) ≤ ((m : ℝ) ^ (-γ)) ^ 2 := by
  filter_upwards [eventually_gt_atTop 0, height_growth (1 + 36 * (r : ℝ))
    (show 0 < 2 * γ by positivity)] with m hm hb
  apply contraction_of_growth (by exact_mod_cast hm)
  have hh : (1 : ℝ) ≤ energyHeight m := by exact_mod_cast energyHeight_pos hm
  have hs := one_le_pow₀ hh (n := 2)
  refine le_trans ?_ hb
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) r)]

theorem energy_threshold (r : ℕ) {γ ε : ℝ} (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ energyHeight m ∧ 2 * m + 1 ≤ 2 ^ energyHeight m ∧
      (r : ℝ) * energyHeight m * (2 : ℝ) ^ (-(energyHeight m : ℤ)) ≤ ε ∧
      ((m : ℝ) ^ (-2 * γ)) ^ 2 * (1 + (r : ℝ) * (4 + 32 * (energyHeight m : ℝ) ^ 2)) ≤
        ((m : ℝ) ^ (-γ)) ^ 2 := by
  filter_upwards [eventually_gt_atTop 0, (error_tendsto r).eventually (gt_mem_nhds he),
    energy_contraction r hg] with m hm herr hcontract
  exact ⟨energyHeight_pos hm, energyHeight_lower m, le_of_lt herr, hcontract⟩

end BlockEnergy

namespace BlockSchedule
open BlockEnergy BlockSampling

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : Finset ℕ} (B : BlockSchedule) {j d r : ℕ} {ε : ℝ}

theorem stage_energy_le (hu : B.m ≤ U.card) (hj : j ≤ B.J) (hd : d ≤ B.J + 1)
    (he : (r : ℝ) * energyHeight B.m * (2 : ℝ) ^ (-(energyHeight B.m : ℤ)) ≤ ε)
    (W : PoolOrder U → B.Noise → ℕ → Submodule ℝ V)
    (hstable : ∀ π noise σ, Supported σ (B.l_pos j) (B.endPt noise j d) →
      W (reorder σ π) noise = W π noise)
    (hr : ∀ π noise, ∀ y ∈ B.A_set π noise j d, Module.finrank ℝ (W π noise y) ≤ r) :
    prob (fun pt : PoolOrder U × B.Noise => ¬PlaneEnergy (B.A_set pt.1 pt.2 j d)
      (B.S_set pt.1 j) (W pt.1 pt.2) r (energyHeight B.m)) ≤ ε := by
  have hm : 0 < B.m := by have := B.hm; have := B.M_pos; omega
  exact (B.stage_energy_of_size hu hj hd (energyHeight_pos hm) (energyHeight_lower B.m) W hstable hr).trans he

theorem main_energy (hu : B.m ≤ U.card)
    (he : (r : ℝ) * energyHeight B.m * (2 : ℝ) ^ (-(energyHeight B.m : ℤ)) ≤ ε)
    (W : ℕ → PoolOrder U → B.Noise → ℕ → Submodule ℝ V)
    (hstable : ∀ j < B.J, ∀ π noise σ, Supported σ (B.l_pos j) (B.endPt noise j 0) →
      W j (reorder σ π) noise = W j π noise)
    (hr : ∀ j < B.J, ∀ π noise, ∀ y ∈ B.A_set π noise j 0, Module.finrank ℝ (W j π noise y) ≤ r) :
    prob (fun pt : PoolOrder U × B.Noise => ∃ j < B.J, ¬PlaneEnergy (B.A_set pt.1 pt.2 j 0)
      (B.S_set pt.1 j) (W j pt.1 pt.2) r (energyHeight B.m)) ≤ (B.J : ℝ) * ε := by
  have hb := prob_any (Finset.range B.J) (fun j (pt : PoolOrder U × B.Noise) =>
    ¬PlaneEnergy (B.A_set pt.1 pt.2 j 0) (B.S_set pt.1 j) (W j pt.1 pt.2) r (energyHeight B.m))
    (fun j hj => B.stage_energy_le hu (Finset.mem_range.mp hj).le (Nat.zero_le _) he (W j)
      (hstable j (Finset.mem_range.mp hj)) (hr j (Finset.mem_range.mp hj)))
  simpa only [Finset.card_range, Finset.mem_range] using hb

end BlockSchedule

end
end Conjectures.Erdos.P1101
