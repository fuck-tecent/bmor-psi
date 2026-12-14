import Mathlib


namespace Bogolyubov1939Aux

variable {p : ℕ} [NeZero p]

lemma orth (y : ZMod p) :
    ∑ r : ZMod p, ZMod.stdAddChar (r * y) = if y = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

noncomputable def D (A : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ u ∈ A ×ˢ A, ZMod.stdAddChar (r * (u.1 - u.2))

lemma mul_conj_eq_D (A : Finset (ZMod p)) (r : ZMod p) :
    (∑ a ∈ A, ZMod.stdAddChar (r * a)) * (starRingEnd ℂ) (∑ a ∈ A, ZMod.stdAddChar (r * a)) =
      D A r := by
  rw [map_sum, Finset.sum_mul_sum, D, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma sum_D (A : Finset (ZMod p)) : ∑ r : ZMod p, D A r = (p : ℂ) * A.card := by
  unfold D
  rw [Finset.sum_comm]
  simp_rw [orth, sub_eq_zero]
  rw [Finset.sum_product]
  dsimp only
  calc ∑ a ∈ A, ∑ b ∈ A, (if a = b then (p : ℂ) else 0) = ∑ a ∈ A, (p : ℂ) :=
        Finset.sum_congr rfl fun a ha => by rw [Finset.sum_ite_eq, if_pos ha]
    _ = (p : ℂ) * A.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma sum_D_sq (A : Finset (ZMod p)) (x : ZMod p)
    (h : ∀ u ∈ A ×ˢ A, ∀ v ∈ A ×ˢ A, u.1 - u.2 + (v.1 - v.2) + x ≠ 0) :
    ∑ r : ZMod p, D A r ^ 2 * ZMod.stdAddChar (r * x) = 0 := by
  have e : ∀ r : ZMod p, D A r ^ 2 * ZMod.stdAddChar (r * x) =
      ∑ u ∈ A ×ˢ A, ∑ v ∈ A ×ˢ A, ZMod.stdAddChar (r * (u.1 - u.2 + (v.1 - v.2) + x)) := by
    intro r
    rw [D, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [orth]
  simp [h u hu v hv]

lemma re_stdAddChar (y : ZMod p) :
    (ZMod.stdAddChar y : ℂ).re = Real.cos (2 * Real.pi * ((y.val : ℕ) : ℝ) / (p : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  convert Complex.exp_ofReal_mul_I_re (2 * Real.pi * ((y.val : ℕ) : ℝ) / (p : ℝ)) using 2
  push_cast
  ring

end Bogolyubov1939Aux

theorem Conjectures.Goldbach.Bogolyubov1939BohrSetIn4FoldSumset : (letI := Classical.propDecidable;
∀ (p : ℕ) (hp : Nat.Prime p),
  haveI : Fact (Nat.Prime p) := ⟨hp⟩;
  ∀ (A : Finset (ZMod p)) (α : ℝ),
    0 < α → α * (p : ℝ) ≤ (A.card : ℝ) →
    ∃ R : Finset (ZMod p),
      (R.card : ℝ) ≤ 1 / (α ^ 2) ∧
      ∀ x : ZMod p,
        (∀ r ∈ R, 0 ≤ Real.cos (2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (p : ℝ))) →
        ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ a3 ∈ A, ∃ a4 ∈ A, x = a1 + a2 - a3 - a4) := by
  intro p hp A α hα hA
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨Nr, hNr⟩ : ∃ Nr : ZMod p → ℝ, ∀ r, Nr r =
      Complex.normSq (∑ a ∈ A, ZMod.stdAddChar (r * a)) := ⟨_, fun r => rfl⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hDN : ∀ r, Bogolyubov1939Aux.D A r = (Nr r : ℂ) := fun r => by
    rw [hNr, ← Complex.mul_conj, Bogolyubov1939Aux.mul_conj_eq_D]
  have hsumN : ∑ r : ZMod p, Nr r = (p : ℝ) * A.card := by
    have h := Bogolyubov1939Aux.sum_D A
    simp_rw [hDN] at h
    exact_mod_cast h
  have hN0 : Nr 0 = (A.card : ℝ) ^ 2 := by
    rw [hNr]
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Complex.normSq_apply]
    simp
    ring_nf
  have hNnn : ∀ r, 0 ≤ Nr r := fun r => by rw [hNr]; exact Complex.normSq_nonneg _
  have hApos : 0 < (A.card : ℝ) := lt_of_lt_of_le (mul_pos hα hp0) hA
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (A.card : ℝ) ^ 3 / p := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨Finset.univ.filter (fun r => T ≤ Nr r), ?_, ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Finset.univ.filter (fun r => T ≤ Nr r)).card : ℝ) :=
      ⟨_, rfl⟩
    rw [← hc]
    have h1 : c * T ≤ (p : ℝ) * A.card := by
      rw [hc]
      calc ((Finset.univ.filter (fun r => T ≤ Nr r)).card : ℝ) * T
          = ∑ r ∈ Finset.univ.filter (fun r => T ≤ Nr r), T := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r => T ≤ Nr r), Nr r :=
            Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
        _ ≤ ∑ r : ZMod p, Nr r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun r _ _ => hNnn r)
        _ = (p : ℝ) * A.card := hsumN
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have e1 : c * (A.card : ℝ) ^ 3 = (c * T) * p := by
      rw [hT]; field_simp
    have h2 : (c * (A.card : ℝ) ^ 2) * A.card ≤ (p : ℝ) ^ 2 * A.card := by
      calc (c * (A.card : ℝ) ^ 2) * A.card = (c * T) * p := by rw [← e1]; ring
        _ ≤ ((p : ℝ) * A.card) * p := mul_le_mul_of_nonneg_right h1 hp0.le
        _ = (p : ℝ) ^ 2 * A.card := by ring
    have h3 : c * (A.card : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := le_of_mul_le_mul_right h2 hApos
    have h4 : (α * p) ^ 2 ≤ (A.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
    have h5 : c * (α * p) ^ 2 ≤ (p : ℝ) ^ 2 := le_trans (mul_le_mul_of_nonneg_left h4 hc0) h3
    rw [le_div_iff₀ (by positivity)]
    have h6 : (c * α ^ 2) * (p : ℝ) ^ 2 ≤ 1 * (p : ℝ) ^ 2 := by
      calc (c * α ^ 2) * (p : ℝ) ^ 2 = c * (α * p) ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 2 := h5
        _ = 1 * (p : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right h6 (by positivity)
  · intro x hx
    by_contra hcon
    have hno : ∀ u ∈ A ×ˢ A, ∀ v ∈ A ×ˢ A, u.1 - u.2 + (v.1 - v.2) + x ≠ 0 := by
      intro u hu v hv heq
      rw [Finset.mem_product] at hu hv
      apply hcon
      exact ⟨u.2, hu.2, v.2, hv.2, u.1, hu.1, v.1, hv.1, by linear_combination heq⟩
    have hS := Bogolyubov1939Aux.sum_D_sq A x hno
    simp_rw [hDN] at hS
    have hre : ∑ r : ZMod p, Nr r ^ 2 *
        Real.cos (2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (p : ℝ)) = 0 := by
      have h := congrArg Complex.re hS
      rw [Complex.re_sum, Complex.zero_re] at h
      rw [← h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Bogolyubov1939Aux.re_stdAddChar]
    obtain ⟨g, hg⟩ : ∃ g : ZMod p → ℝ, g = fun r => Nr r ^ 2 *
        Real.cos (2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (p : ℝ)) := ⟨_, rfl⟩
    have hgsum : ∑ r : ZMod p, g r = 0 := by rw [hg]; exact hre
    have hg0 : g 0 = (A.card : ℝ) ^ 4 := by
      rw [hg]
      simp only [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
        mul_one, hN0]
      ring
    have hgr : ∀ r ∈ Finset.univ.erase (0 : ZMod p), -(T * Nr r) ≤ g r := by
      intro r _
      have hN := hNnn r
      have hcos := Real.neg_one_le_cos (2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (p : ℝ))
      rw [hg]
      dsimp only
      by_cases hr : T ≤ Nr r
      · have hc := hx r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        have h1 : 0 ≤ Nr r ^ 2 * Real.cos (2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (p : ℝ)) :=
          mul_nonneg (sq_nonneg _) hc
        have h2 : 0 ≤ T * Nr r := mul_nonneg hT0 hN
        linarith
      · push Not at hr
        have key := mul_nonneg (sq_nonneg (Nr r))
          (show (0 : ℝ) ≤ Real.cos (2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (p : ℝ)) + 1 by
            linarith)
        have h3 : Nr r * Nr r ≤ T * Nr r := mul_le_mul_of_nonneg_right hr.le hN
        nlinarith [key, h3]
    have hlow : ∑ r ∈ Finset.univ.erase (0 : ZMod p), -(T * Nr r) ≤
        ∑ r ∈ Finset.univ.erase (0 : ZMod p), g r := Finset.sum_le_sum hgr
    have hE : ∑ r ∈ Finset.univ.erase (0 : ZMod p), -(T * Nr r) =
        -(T * ((p : ℝ) * A.card - (A.card : ℝ) ^ 2)) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_erase_eq_sub (Finset.mem_univ _), hsumN, hN0]
    have htot : g 0 + ∑ r ∈ Finset.univ.erase (0 : ZMod p), g r = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
      exact hgsum
    have hTval : T * ((p : ℝ) * A.card - (A.card : ℝ) ^ 2) =
        (A.card : ℝ) ^ 4 - (A.card : ℝ) ^ 5 / p := by
      rw [hT]; field_simp
    have hpos : 0 < (A.card : ℝ) ^ 5 / p := by positivity
    linarith [hg0, htot, hlow, hE, hTval]
