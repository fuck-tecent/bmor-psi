import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CharacterSumBound

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- Complex exponential e(θ) = exp(2πiθ). -/
noncomputable def eExp (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

lemma eExp_zero : eExp 0 = 1 := by
  simp [eExp]

lemma eExp_add (x y : ℝ) : eExp (x + y) = eExp x * eExp y := by
  unfold eExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eExp_neg (x : ℝ) : eExp (-x) = starRingEnd ℂ (eExp x) := by
  unfold eExp
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_mul, Complex.conj_I, map_ofNat]

lemma eExp_int (k : ℤ) : eExp (k : ℝ) = 1 := by
  unfold eExp
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eExp_add_int (x : ℝ) (k : ℤ) : eExp (x + (k : ℝ)) = eExp x := by
  rw [eExp_add, eExp_int, mul_one]

lemma eExp_norm (x : ℝ) : ‖eExp x‖ = 1 := by
  unfold eExp
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eExp_mul_nat (x : ℝ) (n : ℕ) : eExp ((n : ℝ) * x) = (eExp x) ^ n := by
  induction n with
  | zero => simp [eExp_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eExp_add, ih, pow_succ]

/-- Distance from a real number to the nearest integer, in [0, 1/2]. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases h : k = round x
  · subst h; exact le_rfl
  · have hdiff : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have h1 : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
      exact_mod_cast h1
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]
      have := abs_sub (x - (k : ℝ)) (x - (round x : ℝ))
      linarith
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    linarith

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-(round x))
    have heq : -x - ((-(round x) : ℤ) : ℝ) = -(x - (round x : ℝ)) := by push_cast; ring
    rw [heq, abs_neg] at h
    exact h
  · have h := distInt_le_abs_sub_int x (-(round (-x)))
    have heq : x - ((-(round (-x)) : ℤ) : ℝ) = -(-x - (round (-x) : ℝ)) := by push_cast; ring
    rw [heq, abs_neg] at h
    exact h

/-- Lower bound ‖e(θ) - 1‖ >= 4 * distInt θ. -/
lemma norm_eExp_sub_one_ge (θ : ℝ) : 4 * distInt θ ≤ ‖eExp θ - 1‖ := by
  set k : ℤ := round θ
  set u : ℝ := θ - (k : ℝ)
  have heq : eExp θ = eExp u := by
    have hθ : θ = u + (k : ℝ) := by dsimp only [u]; ring
    rw [hθ, eExp_add_int]
  rw [heq]
  have hnorm : ‖eExp u - 1‖ = 2 * |Real.sin (Real.pi * u)| := norm_exp_two_pi_I_sub_one u
  rw [hnorm]
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round θ
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
      have h1 : 0 ≤ Real.pi * u := by positivity
      have h2 : Real.pi * u ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_nonneg hu]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)
    · have hu_lt : u < 0 := lt_of_not_ge hu
      rw [abs_of_neg hu_lt]
      have h1 : Real.pi * (-u) = -(Real.pi * u) := by ring
      have h2 : 0 ≤ Real.pi * (-u) := by nlinarith [Real.pi_pos]
      have h3 : Real.pi * (-u) ≤ Real.pi := by
        have : -u ≤ 1 / 2 := by linarith [abs_of_neg hu_lt]
        nlinarith [Real.pi_pos]
      have hsn : 0 ≤ Real.sin (Real.pi * (-u)) := Real.sin_nonneg_of_nonneg_of_le_pi h2 h3
      rw [h1, Real.sin_neg] at hsn ⊢
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs]
  have hml : 2 / Real.pi * (Real.pi * |u|) ≤ Real.sin (Real.pi * |u|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
  rw [hsimp] at hml
  have hdist : distInt θ = |u| := rfl
  rw [hdist]
  linarith

/-- Fejer kernel F_L(θ) = (1/L) * ‖∑_{k < L} e(k θ)‖^2. -/
noncomputable def fejerKernel (L : ℕ) (θ : ℝ) : ℝ :=
  (‖∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)‖ ^ 2) / (L : ℝ)

lemma fejerKernel_nonneg (L : ℕ) (θ : ℝ) : 0 ≤ fejerKernel L θ := by
  unfold fejerKernel
  positivity

lemma fejerKernel_zero {L : ℕ} (hL : 0 < L) : fejerKernel L 0 = (L : ℝ) := by
  unfold fejerKernel
  simp only [mul_zero, eExp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

lemma fejerKernel_bound {L : ℕ} (hL : 0 < L) {θ : ℝ} (hθ : 0 < distInt θ) :
    fejerKernel L θ ≤ 1 / (4 * (L : ℝ) * (distInt θ) ^ 2) := by
  unfold fejerKernel
  set r : ℂ := eExp θ
  have hr_norm : ‖r‖ = 1 := eExp_norm θ
  have hr_sub : 4 * distInt θ ≤ ‖r - 1‖ := norm_eExp_sub_one_ge θ
  have hr_sub_pos : 0 < ‖r - 1‖ := lt_of_lt_of_le (by positivity) hr_sub
  have hr_ne : r ≠ 1 := by
    intro h1; rw [h1, sub_self, norm_zero] at hr_sub_pos; exact lt_irrefl 0 hr_sub_pos
  have hsum : ∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ) = ∑ k ∈ Finset.range L, r ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    exact eExp_mul_nat θ k
  rw [hsum, geom_sum_eq hr_ne]
  have hnum : ‖r ^ L - 1‖ ≤ 2 := by
    calc ‖r ^ L - 1‖ ≤ ‖r ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖r‖ ^ L + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hr_norm, one_pow]; norm_num
  have hgeom : ‖(r ^ L - 1) / (r - 1)‖ ≤ 1 / (2 * distInt θ) := by
    rw [norm_div]
    calc ‖r ^ L - 1‖ / ‖r - 1‖
        ≤ 2 / (4 * distInt θ) := div_le_div₀ (by norm_num) hnum (by positivity) hr_sub
      _ = 1 / (2 * distInt θ) := by ring
  have hsq : ‖(r ^ L - 1) / (r - 1)‖ ^ 2 ≤ (1 / (2 * distInt θ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgeom 2
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  calc ‖(r ^ L - 1) / (r - 1)‖ ^ 2 / (L : ℝ)
      ≤ (1 / (2 * distInt θ)) ^ 2 / (L : ℝ) := div_le_div_of_nonneg_right hsq hLpos.le
    _ = 1 / (4 * (L : ℝ) * (distInt θ) ^ 2) := by ring

/-- Exact Fourier expansion of the Fejer kernel as a finite sum over [-(L-1), L-1]. -/
lemma fejerKernel_eq_sum {L : ℕ} (hL : 0 < L) (θ : ℝ) :
    (fejerKernel L θ : ℂ) =
      ∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (((1 : ℝ) - (|n| : ℝ) / (L : ℝ) : ℝ) : ℂ) * eExp ((n : ℝ) * θ) := by
  have hLposC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hnorm_sq : ((‖∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ Finset.range L, eExp ((j : ℝ) * θ)) *
        starRingEnd ℂ (∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdouble : (∑ j ∈ Finset.range L, eExp ((j : ℝ) * θ)) *
      starRingEnd ℂ (∑ k ∈ Finset.range L, eExp ((k : ℝ) * θ)) =
      ∑ jk ∈ Finset.range L ×ˢ Finset.range L,
        eExp ((((jk.1 : ℤ) - (jk.2 : ℤ) : ℤ) : ℝ) * θ) := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [← eExp_neg, ← eExp_add]
    congr 1
    push_cast
    ring
  have hfiber : (∑ jk ∈ Finset.range L ×ˢ Finset.range L,
      eExp ((((jk.1 : ℤ) - (jk.2 : ℤ) : ℤ) : ℝ) * θ)) =
      ∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (((L : ℤ) - |n| : ℤ) : ℂ) * eExp ((n : ℝ) * θ) := by
    have hmap : ∀ jk ∈ Finset.range L ×ˢ Finset.range L,
        ((jk.1 : ℤ) - (jk.2 : ℤ)) ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := by
      intro jk hjk
      simp only [Finset.mem_product, Finset.mem_range] at hjk
      simp only [Finset.mem_Icc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hconst : ∀ jk ∈ (Finset.range L ×ˢ Finset.range L).filter
        (fun jk => (jk.1 : ℤ) - (jk.2 : ℤ) = n),
        eExp ((((jk.1 : ℤ) - (jk.2 : ℤ) : ℤ) : ℝ) * θ) = eExp ((n : ℝ) * θ) := by
      intro jk hjk
      simp only [Finset.mem_filter] at hjk
      rw [hjk.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.range L ×ˢ Finset.range L).filter
        (fun jk => (jk.1 : ℤ) - (jk.2 : ℤ) = n)).card = L - n.natAbs := by
      by_cases hnn : 0 ≤ n
      · set m : ℕ := n.natAbs
        have hm_eq : (m : ℤ) = n := Int.natAbs_of_nonneg hnn
        have hm_lt : m < L := by omega
        have hbij : ((Finset.range L ×ˢ Finset.range L).filter
            (fun jk => (jk.1 : ℤ) - (jk.2 : ℤ) = n)).card = (Finset.range (L - m)).card := by
          refine Finset.card_bij (fun jk _ => jk.2) ?_ ?_ ?_
          · intro jk hjk
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk
            simp only [Finset.mem_range]; omega
          · intro a ha b hb hab
            simp only [Finset.mem_filter] at ha hb
            ext
            · omega
            · exact hab
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨(k + m, k), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        rw [hbij, Finset.card_range]
      · have hneg : n < 0 := lt_of_not_ge hnn
        set m : ℕ := n.natAbs
        have hm_eq : -(m : ℤ) = n := by omega
        have hm_lt : m < L := by omega
        have hbij : ((Finset.range L ×ˢ Finset.range L).filter
            (fun jk => (jk.1 : ℤ) - (jk.2 : ℤ) = n)).card = (Finset.range (L - m)).card := by
          refine Finset.card_bij (fun jk _ => jk.1) ?_ ?_ ?_
          · intro jk hjk
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk
            simp only [Finset.mem_range]; omega
          · intro a ha b hb hab
            simp only [Finset.mem_filter] at ha hb
            ext
            · exact hab
            · omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨(k, k + m), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        rw [hbij, Finset.card_range]
    rw [hcard]
    have hle : n.natAbs ≤ L := by omega
    have hcast : ((L - n.natAbs : ℕ) : ℤ) = (L : ℤ) - |n| := by
      rw [Nat.cast_sub hle, Int.natCast_natAbs]
    exact_mod_cast hcast
  unfold fejerKernel
  rw [Complex.ofReal_div, hnorm_sq, hdouble, hfiber, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_div_right_comm]
  congr 1
  have h1 : (((L : ℤ) - |n| : ℤ) : ℂ) = (L : ℂ) - ((|n| : ℝ) : ℂ) := by
    have habs : ((|n| : ℤ) : ℝ) = |(n : ℝ)| := Int.cast_abs
    rw [Int.cast_sub, Int.cast_natCast, ← habs, Complex.ofReal_intCast]
  rw [h1]
  push_cast
  field_simp

/-- Telescoping bound ∑_{k=1}^K 1/k^2 <= 2. -/
lemma sum_inv_sq_le_two (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hbound : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ t ih =>
        by_cases ht : t = 0
        · subst ht; norm_num
        · have hsp : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hprev := ih (by omega)
          have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
          have ht1pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
          have hstep : (1 : ℝ) / (((t + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := by
            push_cast
            have hdiff : 1 / (t : ℝ) - 1 / ((t : ℝ) + 1) = 1 / ((t : ℝ) * ((t : ℝ) + 1)) := by
              field_simp; ring
            rw [hdiff]
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          linarith
    have hb := hbound K (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

/-- Well-spaced sum of 1 / distInt(α_r - α_s)^2 over s ≠ r is at most 4 / δ^2. -/
lemma sum_inv_distInt_sq_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (α : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ ≤ distInt (α r - α s))
    {r : ι} (hr : r ∈ S) :
    (∑ s ∈ S.erase r, 1 / (distInt (α r - α s)) ^ 2) ≤ 4 / δ ^ 2 := by
  set T := S.erase r
  set x : ι → ℝ := fun s => (α s - α r) - (round (α s - α r) : ℝ)
  have hx_abs : ∀ s ∈ T, |x s| = distInt (α r - α s) := by
    intro s _
    have h1 : |x s| = distInt (α s - α r) := rfl
    rw [h1, ← distInt_neg, neg_sub]
  have hx_ge : ∀ s ∈ T, δ ≤ |x s| := by
    intro s hs
    rw [hx_abs s hs]
    exact hsep r hr s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs).symm
  have hx_le : ∀ s ∈ T, |x s| ≤ 1 / 2 := fun s _ => abs_sub_round _
  have hx_diff : ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → δ ≤ |x s₁ - x s₂| := by
    intro s₁ hs₁ s₂ hs₂ hne
    have h1 := hsep s₁ (Finset.mem_of_mem_erase hs₁) s₂ (Finset.mem_of_mem_erase hs₂) hne
    have hdiff : x s₁ - x s₂ = (α s₁ - α s₂) -
        (((round (α s₁ - α r) - round (α s₂ - α r) : ℤ)) : ℝ) := by
      dsimp only [x]; push_cast; ring
    rw [hdiff]
    exact le_trans h1 (distInt_le_abs_sub_int (α s₁ - α s₂) _)
  set Tpos := T.filter (fun s => 0 ≤ x s)
  set Tneg := T.filter (fun s => x s < 0)
  have hpart : T = Tpos ∪ Tneg := by
    ext s; simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hs; by_cases h : 0 ≤ x s
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, lt_of_not_ge h⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hdisj : Disjoint Tpos Tneg := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Tpos, Tneg, Finset.mem_filter] at h1 h2
    linarith
  set K : ℕ := Nat.floor (1 / (2 * δ)) + 1
  have hpos_bound : (∑ s ∈ Tpos, 1 / (distInt (α r - α s)) ^ 2) ≤ 2 / δ ^ 2 := by
    set bin : ι → ℕ := fun s => Nat.floor (x s / δ)
    have hbin_ge : ∀ s ∈ Tpos, 1 ≤ bin s := by
      intro s hs
      have hst : s ∈ T := (Finset.mem_filter.mp hs).1
      have h0 : 0 ≤ x s := (Finset.mem_filter.mp hs).2
      have hge := hx_ge s hst
      rw [abs_of_nonneg h0] at hge
      exact Nat.le_floor ((one_le_div hδ).mpr hge)
    have hbin_le : ∀ s ∈ Tpos, bin s ≤ K := by
      intro s hs
      have hst : s ∈ T := (Finset.mem_filter.mp hs).1
      have h0 : 0 ≤ x s := (Finset.mem_filter.mp hs).2
      have hle := hx_le s hst
      rw [abs_of_nonneg h0] at hle
      have h1 : x s / δ ≤ 1 / (2 * δ) := by
        rw [div_le_div_iff₀ hδ (by positivity)]; nlinarith
      have h2 : Nat.floor (x s / δ) ≤ Nat.floor (1 / (2 * δ)) := Nat.floor_mono h1
      exact le_trans h2 (Nat.le_succ _)
    have hbin_inj : Set.InjOn bin (Tpos : Set ι) := by
      intro s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      have hst₁ : s₁ ∈ T := (Finset.mem_filter.mp hs₁).1
      have hst₂ : s₂ ∈ T := (Finset.mem_filter.mp hs₂).1
      have h0₁ : 0 ≤ x s₁ := (Finset.mem_filter.mp hs₁).2
      have h0₂ : 0 ≤ x s₂ := (Finset.mem_filter.mp hs₂).2
      have hlt₁ : x s₁ / δ < (bin s₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hge₁ : (bin s₁ : ℝ) ≤ x s₁ / δ := Nat.floor_le (by positivity)
      have hlt₂ : x s₂ / δ < (bin s₂ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hge₂ : (bin s₂ : ℝ) ≤ x s₂ / δ := Nat.floor_le (by positivity)
      have hclose : |x s₁ / δ - x s₂ / δ| < 1 := by
        rw [heq] at hlt₁ hge₁
        rw [abs_lt]
        constructor <;> linarith
      have hfar := hx_diff s₁ hst₁ s₂ hst₂ hne
      have hfar2 : 1 ≤ |x s₁ / δ - x s₂ / δ| := by
        have hrew : x s₁ / δ - x s₂ / δ = (x s₁ - x s₂) / δ := by ring
        rw [hrew, abs_div, abs_of_pos hδ]
        exact (one_le_div hδ).mpr hfar
      linarith
    have hterm : ∀ s ∈ Tpos, 1 / (distInt (α r - α s)) ^ 2 ≤
        (1 / δ ^ 2) * (1 / ((bin s : ℝ) ^ 2)) := by
      intro s hs
      have hst : s ∈ T := (Finset.mem_filter.mp hs).1
      have h0 : 0 ≤ x s := (Finset.mem_filter.mp hs).2
      rw [← hx_abs s hst, abs_of_nonneg h0]
      have hb1 : (1 : ℝ) ≤ (bin s : ℝ) := by exact_mod_cast hbin_ge s hs
      have hge : (bin s : ℝ) * δ ≤ x s := by
        have := Nat.floor_le (show 0 ≤ x s / δ by positivity)
        exact (le_div_iff₀ hδ).mp this
      have hsq : ((bin s : ℝ) * δ) ^ 2 ≤ (x s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      calc 1 / (x s) ^ 2 ≤ 1 / ((bin s : ℝ) * δ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hsq
        _ = (1 / δ ^ 2) * (1 / ((bin s : ℝ) ^ 2)) := by ring
    calc ∑ s ∈ Tpos, 1 / (distInt (α r - α s)) ^ 2
        ≤ ∑ s ∈ Tpos, (1 / δ ^ 2) * (1 / ((bin s : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (1 / δ ^ 2) * ∑ s ∈ Tpos, 1 / ((bin s : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ = (1 / δ ^ 2) * ∑ k ∈ Tpos.image bin, 1 / ((k : ℝ) ^ 2) := by
            rw [Finset.sum_image (fun a ha b hb hab => hbin_inj ha hb hab)]
      _ ≤ (1 / δ ^ 2) * ∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
              exact Finset.mem_Icc.mpr ⟨hbin_ge s hs, hbin_le s hs⟩
            · intro _ _ _; positivity
      _ ≤ (1 / δ ^ 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by positivity)
      _ = 2 / δ ^ 2 := by ring
  have hneg_bound : (∑ s ∈ Tneg, 1 / (distInt (α r - α s)) ^ 2) ≤ 2 / δ ^ 2 := by
    set bin : ι → ℕ := fun s => Nat.floor ((-x s) / δ)
    have hbin_ge : ∀ s ∈ Tneg, 1 ≤ bin s := by
      intro s hs
      have hst : s ∈ T := (Finset.mem_filter.mp hs).1
      have h0 : x s < 0 := (Finset.mem_filter.mp hs).2
      have hge := hx_ge s hst
      rw [abs_of_neg h0] at hge
      exact Nat.le_floor ((one_le_div hδ).mpr hge)
    have hbin_le : ∀ s ∈ Tneg, bin s ≤ K := by
      intro s hs
      have hst : s ∈ T := (Finset.mem_filter.mp hs).1
      have h0 : x s < 0 := (Finset.mem_filter.mp hs).2
      have hle := hx_le s hst
      rw [abs_of_neg h0] at hle
      have h1 : (-x s) / δ ≤ 1 / (2 * δ) := by
        rw [div_le_div_iff₀ hδ (by positivity)]; nlinarith
      have h2 : Nat.floor ((-x s) / δ) ≤ Nat.floor (1 / (2 * δ)) := Nat.floor_mono h1
      exact le_trans h2 (Nat.le_succ _)
    have hbin_inj : Set.InjOn bin (Tneg : Set ι) := by
      intro s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      have hst₁ : s₁ ∈ T := (Finset.mem_filter.mp hs₁).1
      have hst₂ : s₂ ∈ T := (Finset.mem_filter.mp hs₂).1
      have h0₁ : x s₁ < 0 := (Finset.mem_filter.mp hs₁).2
      have h0₂ : x s₂ < 0 := (Finset.mem_filter.mp hs₂).2
      have hlt₁ : (-x s₁) / δ < (bin s₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hge₁ : (bin s₁ : ℝ) ≤ (-x s₁) / δ := Nat.floor_le (div_nonneg (by linarith) hδ.le)
      have hlt₂ : (-x s₂) / δ < (bin s₂ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hge₂ : (bin s₂ : ℝ) ≤ (-x s₂) / δ := Nat.floor_le (div_nonneg (by linarith) hδ.le)
      have hclose : |(-x s₁) / δ - (-x s₂) / δ| < 1 := by
        rw [heq] at hlt₁ hge₁
        rw [abs_lt]
        constructor <;> linarith
      have hfar := hx_diff s₁ hst₁ s₂ hst₂ hne
      have hfar2 : 1 ≤ |(-x s₁) / δ - (-x s₂) / δ| := by
        have hrew : (-x s₁) / δ - (-x s₂) / δ = -(x s₁ - x s₂) / δ := by ring
        rw [hrew, abs_div, abs_neg, abs_of_pos hδ]
        exact (one_le_div hδ).mpr hfar
      linarith
    have hterm : ∀ s ∈ Tneg, 1 / (distInt (α r - α s)) ^ 2 ≤
        (1 / δ ^ 2) * (1 / ((bin s : ℝ) ^ 2)) := by
      intro s hs
      have hst : s ∈ T := (Finset.mem_filter.mp hs).1
      have h0 : x s < 0 := (Finset.mem_filter.mp hs).2
      rw [← hx_abs s hst, abs_of_neg h0]
      have hb1 : (1 : ℝ) ≤ (bin s : ℝ) := by exact_mod_cast hbin_ge s hs
      have hge : (bin s : ℝ) * δ ≤ -x s := by
        have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ -x s) hδ.le)
        exact (le_div_iff₀ hδ).mp this
      have hsq : ((bin s : ℝ) * δ) ^ 2 ≤ (-x s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      calc 1 / (-x s) ^ 2 ≤ 1 / ((bin s : ℝ) * δ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hsq
        _ = (1 / δ ^ 2) * (1 / ((bin s : ℝ) ^ 2)) := by ring
    calc ∑ s ∈ Tneg, 1 / (distInt (α r - α s)) ^ 2
        ≤ ∑ s ∈ Tneg, (1 / δ ^ 2) * (1 / ((bin s : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (1 / δ ^ 2) * ∑ s ∈ Tneg, 1 / ((bin s : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ = (1 / δ ^ 2) * ∑ k ∈ Tneg.image bin, 1 / ((k : ℝ) ^ 2) := by
            rw [Finset.sum_image (fun a ha b hb hab => hbin_inj ha hb hab)]
      _ ≤ (1 / δ ^ 2) * ∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
              exact Finset.mem_Icc.mpr ⟨hbin_ge s hs, hbin_le s hs⟩
            · intro _ _ _; positivity
      _ ≤ (1 / δ ^ 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by positivity)
      _ = 2 / δ ^ 2 := by ring
  rw [hpart, Finset.sum_union hdisj]
  calc (∑ s ∈ Tpos, 1 / (distInt (α r - α s)) ^ 2) +
        (∑ s ∈ Tneg, 1 / (distInt (α r - α s)) ^ 2)
      ≤ 2 / δ ^ 2 + 2 / δ ^ 2 := add_le_add hpos_bound hneg_bound
    _ = 4 / δ ^ 2 := by ring

/-- Dual form of the additive large sieve via Fejer kernel. -/
lemma additive_large_sieve_dual {ι : Type*} [DecidableEq ι] (S : Finset ι) (α : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ ≤ distInt (α r - α s))
    (N : ℕ) (c : ι → ℂ) :
    (∑ n ∈ Finset.range N, ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2) ≤
      (4 * (N : ℝ) + 4 / δ + 4) * ∑ r ∈ S, ‖c r‖ ^ 2 := by
  set L : ℕ := max (2 * N) (Nat.ceil (1 / δ) + 1)
  have hL_pos : 0 < L := by omega
  have hL_ge_2N : 2 * N ≤ L := le_max_left _ _
  have hL_ge_inv : 1 / δ ≤ (L : ℝ) := by
    have h1 : Nat.ceil (1 / δ) ≤ L := by omega
    calc 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      _ ≤ (L : ℝ) := by exact_mod_cast h1
  have hL_le : (L : ℝ) ≤ 2 * (N : ℝ) + 1 / δ + 2 := by
    have hmax : L ≤ 2 * N + (Nat.ceil (1 / δ) + 1) := by omega
    have hceil : (Nat.ceil (1 / δ) : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcast : (L : ℝ) ≤ 2 * (N : ℝ) + (Nat.ceil (1 / δ) : ℝ) + 1 := by exact_mod_cast hmax
    linarith
  have hstep1 : (∑ n ∈ Finset.range N, ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2) ≤
      2 * ∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (1 - (|n| : ℝ) / (L : ℝ)) * ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 := by
    have hsub : Finset.image (fun n : ℕ => (n : ℤ)) (Finset.range N) ⊆
        Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_Icc]; omega
    have hnonneg : ∀ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        0 ≤ (1 - (|n| : ℝ) / (L : ℝ)) * ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have habs : (|n| : ℝ) ≤ (L : ℝ) := by
        have : |n| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      have h1 : 0 ≤ 1 - (|n| : ℝ) / (L : ℝ) := by
        rw [sub_nonneg, div_le_one hLposR]; exact habs
      positivity
    have hsum_img : ∑ n ∈ Finset.range N, ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 ≤
        2 * ∑ n ∈ Finset.image (fun n : ℕ => (n : ℤ)) (Finset.range N),
          (1 - (|n| : ℝ) / (L : ℝ)) * ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 := by
      rw [Finset.sum_image (f := fun z : ℤ =>
          (1 - (|z| : ℝ) / (L : ℝ)) * ‖∑ r ∈ S, c r * eExp ((z : ℝ) * α r)‖ ^ 2)
        (g := fun n : ℕ => (n : ℤ))
        (fun a _ b _ h => Nat.cast_injective h), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      simp only [Finset.mem_range] at hn
      have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hcast_eq : (((n : ℤ) : ℝ)) = (n : ℝ) := Int.cast_natCast n
      have hhalf : (1 : ℝ) / 2 ≤ 1 - |(n : ℝ)| / (L : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg n)]
        have hnL : 2 * (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 2 * n ≤ L by omega)
        have hdiv : (n : ℝ) / (L : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hLposR (by norm_num : (0 : ℝ) < 2)]; linarith
        linarith
      have hsq_nn : 0 ≤ ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 := sq_nonneg _
      simp only [hcast_eq]
      nlinarith
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hnonneg z hz)
    linarith
  have hfejer_id : (∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
      (1 - (|n| : ℝ) / (L : ℝ)) * ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2) =
      (∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ)).re := by
    have hC : ((∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (1 - (|n| : ℝ) / (L : ℝ)) * ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ) := by
      have hexp : ∀ n : ℤ,
          ((‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
            ∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) * eExp ((n : ℝ) * (α r - α s)) := by
        intro n
        have hmulc : ((‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
            (∑ r ∈ S, c r * eExp ((n : ℝ) * α r)) *
              starRingEnd ℂ (∑ s ∈ S, c s * eExp ((n : ℝ) * α s)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hmulc, map_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        rw [map_mul, ← eExp_neg]
        have hmul : c r * eExp ((n : ℝ) * α r) * (starRingEnd ℂ (c s) * eExp (-((n : ℝ) * α s))) =
            c r * starRingEnd ℂ (c s) * (eExp ((n : ℝ) * α r) * eExp (-((n : ℝ) * α s))) := by ring
        rw [hmul, ← eExp_add]
        congr 2; ring
      rw [Complex.ofReal_sum]
      calc ∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            ((((1 : ℝ) - (|n| : ℝ) / (L : ℝ)) * ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ)
          = ∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
              ∑ r ∈ S, ∑ s ∈ S,
                (c r * starRingEnd ℂ (c s)) *
                  ((((1 : ℝ) - (|n| : ℝ) / (L : ℝ) : ℝ) : ℂ) * eExp ((n : ℝ) * (α r - α s))) := by
              apply Finset.sum_congr rfl; intro n _
              rw [Complex.ofReal_mul, hexp n, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro r _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro s _; ring
        _ = ∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) *
              ∑ n ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
                (((1 : ℝ) - (|n| : ℝ) / (L : ℝ) : ℝ) : ℂ) * eExp ((n : ℝ) * (α r - α s)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro r _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              rw [Finset.mul_sum]
        _ = ∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ) := by
              apply Finset.sum_congr rfl; intro r _
              apply Finset.sum_congr rfl; intro s _
              rw [fejerKernel_eq_sum hL_pos]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    exact hre
  have hstep2 : (∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ)).re ≤
      ((L : ℝ) + 1 / ((L : ℝ) * δ ^ 2)) * ∑ r ∈ S, ‖c r‖ ^ 2 := by
    have hre_le : (∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ)).re ≤
        ∑ r ∈ S, ∑ s ∈ S, ((‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2) * fejerKernel L (α r - α s) := by
      rw [Complex.re_sum]
      apply Finset.sum_le_sum; intro r _
      rw [Complex.re_sum]
      apply Finset.sum_le_sum; intro s _
      have h1 : (c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ)).re ≤
          ‖c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ)‖ := Complex.re_le_norm _
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (fejerKernel_nonneg L _)] at h1
      have ham : ‖c r‖ * ‖c s‖ ≤ (‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖c r‖ - ‖c s‖)]
      have hfk : 0 ≤ fejerKernel L (α r - α s) := fejerKernel_nonneg L _
      nlinarith
    have hsym : ∀ r ∈ S, ∀ s ∈ S, fejerKernel L (α s - α r) = fejerKernel L (α r - α s) := by
      intro r _ s _
      unfold fejerKernel
      have hconj : ∑ k ∈ Finset.range L, eExp ((k : ℝ) * (α s - α r)) =
          starRingEnd ℂ (∑ k ∈ Finset.range L, eExp ((k : ℝ) * (α r - α s))) := by
        rw [map_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [← eExp_neg]; congr 1; ring
      rw [hconj, Complex.norm_conj]
    have hcollapse : (∑ r ∈ S, ∑ s ∈ S, ((‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2) * fejerKernel L (α r - α s)) =
        ∑ r ∈ S, ‖c r‖ ^ 2 * ∑ s ∈ S, fejerKernel L (α r - α s) := by
      have hsplit : (∑ r ∈ S, ∑ s ∈ S, ((‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2) * fejerKernel L (α r - α s)) =
          (1 / 2) * (∑ r ∈ S, ∑ s ∈ S, ‖c r‖ ^ 2 * fejerKernel L (α r - α s)) +
          (1 / 2) * (∑ r ∈ S, ∑ s ∈ S, ‖c s‖ ^ 2 * fejerKernel L (α r - α s)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _; ring
      have hswap : (∑ r ∈ S, ∑ s ∈ S, ‖c s‖ ^ 2 * fejerKernel L (α r - α s)) =
          ∑ r ∈ S, ∑ s ∈ S, ‖c r‖ ^ 2 * fejerKernel L (α r - α s) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r hr
        apply Finset.sum_congr rfl; intro s hs
        rw [hsym r hr s hs]
      rw [hsplit, hswap]
      have h2 : (1 / 2 : ℝ) * (∑ r ∈ S, ∑ s ∈ S, ‖c r‖ ^ 2 * fejerKernel L (α r - α s)) +
          (1 / 2 : ℝ) * (∑ r ∈ S, ∑ s ∈ S, ‖c r‖ ^ 2 * fejerKernel L (α r - α s)) =
          ∑ r ∈ S, ∑ s ∈ S, ‖c r‖ ^ 2 * fejerKernel L (α r - α s) := by ring
      rw [h2]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
    have hrow : ∀ r ∈ S, (∑ s ∈ S, fejerKernel L (α r - α s)) ≤ (L : ℝ) + 1 / ((L : ℝ) * δ ^ 2) := by
      intro r hr
      rw [← Finset.add_sum_erase S _ hr, sub_self, fejerKernel_zero hL_pos]
      have hoff : (∑ s ∈ S.erase r, fejerKernel L (α r - α s)) ≤
          (1 / (4 * (L : ℝ))) * ∑ s ∈ S.erase r, 1 / (distInt (α r - α s)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro s hs
        have hdist : 0 < distInt (α r - α s) :=
          lt_of_lt_of_le hδ (hsep r hr s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs).symm)
        calc fejerKernel L (α r - α s)
            ≤ 1 / (4 * (L : ℝ) * (distInt (α r - α s)) ^ 2) := fejerKernel_bound hL_pos hdist
          _ = 1 / (4 * (L : ℝ)) * (1 / (distInt (α r - α s)) ^ 2) := by ring
      have hsum4 := sum_inv_distInt_sq_le S α hδ hsep hr
      have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hmul : (1 / (4 * (L : ℝ))) * (4 / δ ^ 2) = 1 / ((L : ℝ) * δ ^ 2) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hsum4 (by positivity : (0 : ℝ) ≤ 1 / (4 * (L : ℝ)))]
    calc (∑ r ∈ S, ∑ s ∈ S, c r * starRingEnd ℂ (c s) * (fejerKernel L (α r - α s) : ℂ)).re
        ≤ ∑ r ∈ S, ‖c r‖ ^ 2 * ∑ s ∈ S, fejerKernel L (α r - α s) := by
            rw [← hcollapse]; exact hre_le
      _ ≤ ∑ r ∈ S, ‖c r‖ ^ 2 * ((L : ℝ) + 1 / ((L : ℝ) * δ ^ 2)) :=
            Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hrow r hr) (sq_nonneg _))
      _ = ((L : ℝ) + 1 / ((L : ℝ) * δ ^ 2)) * ∑ r ∈ S, ‖c r‖ ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
  have hconst : 2 * ((L : ℝ) + 1 / ((L : ℝ) * δ ^ 2)) ≤ 4 * (N : ℝ) + 4 / δ + 4 := by
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hinv : 1 / ((L : ℝ) * δ ^ 2) ≤ 1 / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ]
      have h1 : 1 ≤ (L : ℝ) * δ := by
        have := mul_le_mul_of_nonneg_right hL_ge_inv hδ.le
        rwa [one_div_mul_cancel hδ.ne'] at this
      nlinarith
    calc 2 * ((L : ℝ) + 1 / ((L : ℝ) * δ ^ 2))
        ≤ 2 * ((2 * (N : ℝ) + 1 / δ + 2) + 1 / δ) := by linarith
      _ = 4 * (N : ℝ) + 4 / δ + 4 := by ring
  have hc_nn : 0 ≤ ∑ r ∈ S, ‖c r‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc (∑ n ∈ Finset.range N, ‖∑ r ∈ S, c r * eExp ((n : ℝ) * α r)‖ ^ 2)
      ≤ 2 * ((L : ℝ) + 1 / ((L : ℝ) * δ ^ 2)) * ∑ r ∈ S, ‖c r‖ ^ 2 := by
          rw [hfejer_id] at hstep1; nlinarith
    _ ≤ (4 * (N : ℝ) + 4 / δ + 4) * ∑ r ∈ S, ‖c r‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hconst hc_nn

/-- Additive Large Sieve Inequality for δ-well-spaced frequencies on any interval [M+1, M+N]. -/
theorem additive_large_sieve {ι : Type*} [DecidableEq ι] (S : Finset ι) (α : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ ≤ distInt (α r - α s))
    (M N : ℕ) (a : ℕ → ℂ) :
    (∑ r ∈ S, ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * α r)‖ ^ 2) ≤
      (4 * (N : ℝ) + 4 / δ + 4) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  set b : ℕ → ℂ := fun k => a (M + 1 + k)
  have hshift : ∀ r ∈ S,
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * α r)‖ =
        ‖∑ k ∈ Finset.range N, b k * eExp ((k : ℝ) * α r)‖ := by
    intro r _
    have hsum : (∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * α r)) =
        eExp (((M + 1 : ℕ) : ℝ) * α r) * ∑ k ∈ Finset.range N, b k * eExp ((k : ℝ) * α r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - (M + 1)) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨M + 1 + k, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        dsimp only [b]
        have heq : M + 1 + (n - (M + 1)) = n := by omega
        rw [heq]
        have hexp : eExp (((M + 1 : ℕ) : ℝ) * α r) * eExp (((n - (M + 1) : ℕ) : ℝ) * α r) =
            eExp ((n : ℝ) * α r) := by
          rw [← eExp_add]; congr 1
          have hcast : ((M + 1 : ℕ) : ℝ) + ((n - (M + 1) : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast heq
          rw [← hcast]; ring
        calc a n * eExp ((n : ℝ) * α r)
            = a n * (eExp (((M + 1 : ℕ) : ℝ) * α r) * eExp (((n - (M + 1) : ℕ) : ℝ) * α r)) := by
                rw [hexp]
          _ = eExp (((M + 1 : ℕ) : ℝ) * α r) * (a n * eExp (((n - (M + 1) : ℕ) : ℝ) * α r)) := by
                ring
    rw [hsum, norm_mul, eExp_norm, one_mul]
  have hshift_a : (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2) =
      ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := by
    refine Finset.sum_bij (fun n _ => n - (M + 1)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨M + 1 + k, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; dsimp only [b]
      have : M + 1 + (n - (M + 1)) = n := by omega
      rw [this]
  rw [Finset.sum_congr rfl (fun r hr => by rw [hshift r hr]), hshift_a]
  set T : ι → ℂ := fun r => ∑ k ∈ Finset.range N, b k * eExp ((k : ℝ) * α r)
  set c : ι → ℂ := fun r => starRingEnd ℂ (T r)
  set W : ℝ := ∑ r ∈ S, ‖T r‖ ^ 2
  by_cases hW0 : W = 0
  · change W ≤ _
    rw [hW0]
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    positivity
  have hW_pos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hW0)
  have hW_eq : (W : ℂ) = ∑ k ∈ Finset.range N, b k * (∑ r ∈ S, c r * eExp ((k : ℝ) * α r)) := by
    have h1 : (W : ℂ) = ∑ r ∈ S, c r * T r := by
      dsimp only [W, c]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    calc ∑ r ∈ S, c r * ∑ k ∈ Finset.range N, b k * eExp ((k : ℝ) * α r)
        = ∑ r ∈ S, ∑ k ∈ Finset.range N, b k * (c r * eExp ((k : ℝ) * α r)) := by
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k ∈ Finset.range N, ∑ r ∈ S, b k * (c r * eExp ((k : ℝ) * α r)) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range N, b k * ∑ r ∈ S, c r * eExp ((k : ℝ) * α r) := by
            apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
  have hW_le : W ≤ ∑ k ∈ Finset.range N, ‖b k‖ * ‖∑ r ∈ S, c r * eExp ((k : ℝ) * α r)‖ := by
    calc W = ‖(W : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
      _ = ‖∑ k ∈ Finset.range N, b k * ∑ r ∈ S, c r * eExp ((k : ℝ) * α r)‖ := by rw [hW_eq]
      _ ≤ ∑ k ∈ Finset.range N, ‖b k * ∑ r ∈ S, c r * eExp ((k : ℝ) * α r)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, ‖b k‖ * ‖∑ r ∈ S, c r * eExp ((k : ℝ) * α r)‖ := by
            apply Finset.sum_congr rfl; intro k _; exact norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun k => ‖b k‖) (fun k => ‖∑ r ∈ S, c r * eExp ((k : ℝ) * α r)‖)
  have hdual := additive_large_sieve_dual S α hδ hsep N c
  have hc_norm : ∑ r ∈ S, ‖c r‖ ^ 2 = W := by
    apply Finset.sum_congr rfl; intro r _; simp [c]
  rw [hc_norm] at hdual
  have hWsq : W ^ 2 ≤ (4 * (N : ℝ) + 4 / δ + 4) * (∑ k ∈ Finset.range N, ‖b k‖ ^ 2) * W := by
    calc W ^ 2 ≤ (∑ k ∈ Finset.range N, ‖b k‖ * ‖∑ r ∈ S, c r * eExp ((k : ℝ) * α r)‖) ^ 2 :=
            pow_le_pow_left₀ hW_pos.le hW_le 2
      _ ≤ (∑ k ∈ Finset.range N, ‖b k‖ ^ 2) *
            (∑ k ∈ Finset.range N, ‖∑ r ∈ S, c r * eExp ((k : ℝ) * α r)‖ ^ 2) := hcs
      _ ≤ (∑ k ∈ Finset.range N, ‖b k‖ ^ 2) * ((4 * (N : ℝ) + 4 / δ + 4) * W) :=
            mul_le_mul_of_nonneg_left hdual (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ = (4 * (N : ℝ) + 4 / δ + 4) * (∑ k ∈ Finset.range N, ‖b k‖ ^ 2) * W := by ring
  nlinarith

/-- Additive Large Sieve for Farey fractions a/q with 1 <= q <= Q and gcd(a, q) = 1. -/
theorem additive_large_sieve_farey {Q : ℕ} (hQ : 1 ≤ Q) (M N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2) ≤
      (4 * (N : ℝ) + 4 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  set S' : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 Q) ×ˢ (Finset.range Q)).filter (fun qr => qr.2 < qr.1 ∧ Nat.Coprime qr.2 qr.1)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  set δ : ℝ := 1 / ((Q : ℝ) ^ 2)
  have hδ : 0 < δ := by positivity
  have hsep : ∀ p₁ ∈ S', ∀ p₂ ∈ S', p₁ ≠ p₂ →
      δ ≤ distInt ((p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
    set k : ℤ := round ((p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ))
    have hq₁ : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.1)
    have hq₂ : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.1)
    set num : ℤ := (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) - k * (p₁.1 : ℤ) * (p₂.1 : ℤ)
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hdiv1 : (p₁.1 : ℤ) ∣ (p₁.2 : ℤ) * (p₂.1 : ℤ) := by
        refine ⟨(p₂.2 : ℤ) + k * (p₂.1 : ℤ), ?_⟩; linarith
      have hdiv2 : (p₂.1 : ℤ) ∣ (p₂.2 : ℤ) * (p₁.1 : ℤ) := by
        refine ⟨(p₁.2 : ℤ) - k * (p₁.1 : ℤ), ?_⟩; linarith
      have hcop1 : IsCoprime (p₁.1 : ℤ) (p₁.2 : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hp₁.2.2.symm
      have hcop2 : IsCoprime (p₂.1 : ℤ) (p₂.2 : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hp₂.2.2.symm
      have hd1 : (p₁.1 : ℤ) ∣ (p₂.1 : ℤ) := hcop1.dvd_of_dvd_mul_left hdiv1
      have hd2 : (p₂.1 : ℤ) ∣ (p₁.1 : ℤ) := hcop2.dvd_of_dvd_mul_left hdiv2
      have hqeq_nat : p₁.1 = p₂.1 :=
        Nat.dvd_antisymm (Int.ofNat_dvd.mp hd1) (Int.ofNat_dvd.mp hd2)
      have hnum2 : ((p₁.2 : ℤ) - (p₂.2 : ℤ) - k * (p₁.1 : ℤ)) * (p₁.1 : ℤ) = 0 := by
        dsimp only [num] at h0
        rw [hqeq_nat] at h0 ⊢; linarith
      have hq1z : (p₁.1 : ℤ) ≠ 0 := by omega
      have hsub0 : (p₁.2 : ℤ) - (p₂.2 : ℤ) = k * (p₁.1 : ℤ) := by
        rcases mul_eq_zero.mp hnum2 with h | h
        · linarith
        · exact absurd h hq1z
      have hlt : |(p₁.2 : ℤ) - (p₂.2 : ℤ)| < (p₁.1 : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hk0 : k = 0 := by
        by_contra hkn
        have hk1 : 1 ≤ |k| := Int.one_le_abs hkn
        have habs : |(p₁.2 : ℤ) - (p₂.2 : ℤ)| = |k| * (p₁.1 : ℤ) := by
          rw [hsub0, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ p₁.1)]
        nlinarith
      have hreq : p₁.2 = p₂.2 := by rw [hk0, zero_mul] at hsub0; omega
      exact hne (Prod.ext hqeq_nat hreq)
    have habs_num : (1 : ℝ) ≤ |(num : ℝ)| := by
      have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hdiff_eq : (p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ) - (k : ℝ) =
        (num : ℝ) / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      dsimp only [num]; push_cast; field_simp
    have hdist_eq : distInt ((p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)) =
        |(num : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      unfold distInt
      change |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ) - (k : ℝ)| = _
      rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hq₁ hq₂)]
    rw [hdist_eq]
    have hprod_le : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (p₁.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hp₁.1.1.2
      have h2 : (p₂.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hp₂.1.1.2
      nlinarith
    calc δ = 1 / ((Q : ℝ) ^ 2) := rfl
      _ ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := one_div_le_one_div_of_le (mul_pos hq₁ hq₂) hprod_le
      _ ≤ |(num : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
            div_le_div_of_nonneg_right habs_num (mul_pos hq₁ hq₂).le
  have hls := additive_large_sieve S' (fun qr => (qr.2 : ℝ) / (qr.1 : ℝ)) hδ hsep M N a
  have hsum_eq : (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2) =
      ∑ qr ∈ S',
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 := by
    have hsig : (∑ x ∈ (Finset.Icc 1 Q).sigma
        (fun q => (Finset.range q).filter (fun r => Nat.Coprime r q)),
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))‖ ^ 2) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 :=
      (Finset.sum_sigma' (Finset.Icc 1 Q)
        (fun q => (Finset.range q).filter (fun r => Nat.Coprime r q))
        (fun q r =>
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2)).symm
    rw [← hsig]
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
      simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨hx.1, by omega⟩, hx.2.1, hx.2.2⟩
    · intro x₁ _ x₂ _ h
      have h1 : x₁.1 = x₂.1 := congrArg Prod.fst h
      have h2 : x₁.2 = x₂.2 := congrArg Prod.snd h
      cases x₁; cases x₂; simp only at h1 h2; subst h1; subst h2; rfl
    · intro qr hqr
      simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hqr
      refine ⟨⟨qr.1, qr.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      exact ⟨hqr.1.1, hqr.2.1, hqr.2.2⟩
    · intro x _; rfl
  rw [hsum_eq]
  have h4δ : 4 / δ = 4 * (Q : ℝ) ^ 2 := by dsimp only [δ]; field_simp
  rw [h4δ] at hls
  exact hls

/-- Per-modulus bound converting primitive character sums into additive sums via Gauss sums. -/
private lemma multiplicative_large_sieve_per_mod {q : ℕ} (hq_pos_nat : 0 < q) (M N : ℕ) (a : ℕ → ℂ) :
    ((q : ℝ) / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 := by
    have : NeZero q := ⟨hq_pos_nat.ne'⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr hq_pos_nat)
    set S_add : ZMod q → ℂ := fun r =>
      ∑ n ∈ Finset.Icc (M + 1) (M + N), a n * ZMod.stdAddChar (r * (n : ZMod q))
    have hgauss_id : ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        (q : ℝ) * ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2 =
          ‖∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2 := by
      intro χ hprim
      have hprim_inv : (χ⁻¹).IsPrimitive := by
        rw [DirichletCharacter.isPrimitive_def] at hprim ⊢
        rw [DirichletCharacter.conductor_inv]
        exact hprim
      have hgs_norm : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = Real.sqrt (q : ℝ) :=
        DirichletCharacter.norm_gaussSum_stdAddChar hprim_inv
      have hsum_eq : gaussSum χ⁻¹ ZMod.stdAddChar *
          (∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)) =
          ∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * S_add (r : ZMod q) := by
        rw [Finset.mul_sum]
        have hterm : ∀ n ∈ Finset.Icc (M + 1) (M + N),
            gaussSum χ⁻¹ ZMod.stdAddChar * (a n * χ (n : ZMod q)) =
              ∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * (a n * ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q))) := by
          intro n _
          have hgs_shift : gaussSum χ⁻¹ ZMod.stdAddChar * χ (n : ZMod q) =
              ∑ x : ZMod q, χ⁻¹ x * ZMod.stdAddChar (x * (n : ZMod q)) := by
            have hgm := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim_inv (n : ZMod q)
            rw [inv_inv] at hgm
            rw [mul_comm, ← hgm, gaussSum]
            apply Finset.sum_congr rfl; intro x _
            rw [AddChar.mulShift_apply, mul_comm (n : ZMod q) x]
          have hsum_units : (∑ x : ZMod q, χ⁻¹ x * ZMod.stdAddChar (x * (n : ZMod q))) =
              ∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q)) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod q)ˣ → ZMod q)))]
            · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
            · intro x _ hx
              have hnu : ¬ IsUnit x := by
                intro ⟨u, hu⟩; apply hx; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
              rw [MulChar.map_nonunit _ hnu, zero_mul]
          calc gaussSum χ⁻¹ ZMod.stdAddChar * (a n * χ (n : ZMod q))
              = a n * (gaussSum χ⁻¹ ZMod.stdAddChar * χ (n : ZMod q)) := by ring
            _ = a n * ∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q)) := by
                rw [hgs_shift, hsum_units]
            _ = ∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * (a n * ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q))) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        dsimp only [S_add]
        rw [Finset.mul_sum]
      rw [← hsum_eq, norm_mul, mul_pow, hgs_norm, Real.sq_sqrt hq_pos.le]
    have hparseval : (∑ χ : DirichletCharacter ℂ q,
        ‖∑ r : (ZMod q)ˣ, χ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2) =
        (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ, ‖S_add (r : ZMod q)‖ ^ 2 := by
      have hC : ((∑ χ : DirichletCharacter ℂ q,
          ‖∑ r : (ZMod q)ˣ, χ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
          (Nat.totient q : ℂ) * ∑ r : (ZMod q)ˣ, ((‖S_add (r : ZMod q)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        have hexp : ∀ χ : DirichletCharacter ℂ q,
            ((‖∑ r : (ZMod q)ˣ, χ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
              ∑ r : (ZMod q)ˣ, ∑ s : (ZMod q)ˣ,
                (χ (r : ZMod q) * starRingEnd ℂ (χ (s : ZMod q))) *
                  (S_add (r : ZMod q) * starRingEnd ℂ (S_add (s : ZMod q))) := by
          intro χ
          have hmc : ((‖∑ r : (ZMod q)ˣ, χ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
              (∑ r : (ZMod q)ˣ, χ (r : ZMod q) * S_add (r : ZMod q)) *
                starRingEnd ℂ (∑ s : (ZMod q)ˣ, χ (s : ZMod q) * S_add (s : ZMod q)) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hmc, map_sum, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro s _
          rw [map_mul]; ring
        rw [Finset.sum_congr rfl (fun χ _ => hexp χ), Finset.sum_comm]
        have hswap2 : (∑ r : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, ∑ s : (ZMod q)ˣ,
            (χ (r : ZMod q) * starRingEnd ℂ (χ (s : ZMod q))) *
              (S_add (r : ZMod q) * starRingEnd ℂ (S_add (s : ZMod q)))) =
            ∑ r : (ZMod q)ˣ, ∑ s : (ZMod q)ˣ,
              (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q) * starRingEnd ℂ (χ (s : ZMod q))) *
                (S_add (r : ZMod q) * starRingEnd ℂ (S_add (s : ZMod q))) := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_mul]
        rw [hswap2, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have horth : ∀ s : (ZMod q)ˣ,
            (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q) * starRingEnd ℂ (χ (s : ZMod q))) =
              if r = s then (Nat.totient q : ℂ) else 0 := by
          intro s
          have hrew : (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q) * starRingEnd ℂ (χ (s : ZMod q))) =
              ∑ χ : DirichletCharacter ℂ q, χ ((r * s⁻¹ : (ZMod q)ˣ) : ZMod q) := by
            apply Finset.sum_congr rfl; intro χ _
            have hstar : starRingEnd ℂ (χ (s : ZMod q)) = χ ((s⁻¹ : (ZMod q)ˣ) : ZMod q) := by
              have hpow : (χ (s : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
                rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
              have hunit_norm : ‖χ (s : ZMod q)‖ = 1 := by
                have hnp : ‖χ (s : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
                  rw [← norm_pow, hpow, norm_one]
                have hpos_card : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
                have hnn : 0 ≤ ‖χ (s : ZMod q)‖ := norm_nonneg _
                by_contra hne1
                rcases lt_or_gt_of_ne hne1 with hlt | hgt
                · have : ‖χ (s : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
                    pow_lt_pow_left₀ hlt hnn hpos_card.ne'
                  rw [one_pow] at this; linarith
                · have : 1 ^ Fintype.card (ZMod q)ˣ < ‖χ (s : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
                    pow_lt_pow_left₀ hgt (by norm_num) hpos_card.ne'
                  rw [one_pow] at this; linarith
              have hmul1 : χ (s : ZMod q) * starRingEnd ℂ (χ (s : ZMod q)) = 1 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit_norm]; norm_num
              have hmul2 : χ (s : ZMod q) * χ ((s⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
                rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
              have hne0 : χ (s : ZMod q) ≠ 0 := by
                intro h0; rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
              exact mul_left_cancel₀ hne0 (hmul1.trans hmul2.symm)
            rw [hstar, Units.val_mul, map_mul]
          rw [hrew, DirichletCharacter.sum_characters_eq ℂ]
          by_cases hrs : r = s
          · subst hrs
            simp only [mul_inv_cancel, Units.val_one, ↓reduceIte]
          · have hne1 : ((r * s⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ 1 := by
              intro h; exact hrs (mul_inv_eq_one.mp (Units.ext h))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
                ite_eq_right_iff.mpr (fun h => absurd h hrs)]
        have hcol : (∑ s : (ZMod q)ˣ,
            (∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q) * starRingEnd ℂ (χ (s : ZMod q))) *
              (S_add (r : ZMod q) * starRingEnd ℂ (S_add (s : ZMod q)))) =
            (Nat.totient q : ℂ) * (S_add (r : ZMod q) * starRingEnd ℂ (S_add (r : ZMod q))) := by
          rw [Finset.sum_congr rfl (fun s _ => by rw [horth s])]
          simp
        rw [hcol, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hC
      rw [Complex.ofReal_re] at hre
      have hrhs : ((Nat.totient q : ℂ) * ∑ r : (ZMod q)ˣ, ((‖S_add (r : ZMod q)‖ ^ 2 : ℝ) : ℂ)).re =
          (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ, ‖S_add (r : ZMod q)‖ ^ 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hrhs] at hre
      exact hre
    have hstep_prim : (q : ℝ) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2) ≤
        (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ, ‖S_add (r : ZMod q)‖ ^ 2 := by
      let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _
      rw [Finset.mul_sum]
      calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            (q : ℝ) * ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2
          = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
              ‖∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro χ hχ
              exact hgauss_id χ (Finset.mem_filter.mp hχ).2
        _ ≤ ∑ χ : DirichletCharacter ℂ q,
              ‖∑ r : (ZMod q)ˣ, χ⁻¹ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        _ = ∑ χ : DirichletCharacter ℂ q,
              ‖∑ r : (ZMod q)ˣ, χ (r : ZMod q) * S_add (r : ZMod q)‖ ^ 2 := by
              refine Finset.sum_bij (fun χ _ => χ⁻¹) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => inv_injective h)
                (fun χ _ => ⟨χ⁻¹, Finset.mem_univ _, inv_inv χ⟩) (fun _ _ => rfl)
        _ = (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ, ‖S_add (r : ZMod q)‖ ^ 2 := hparseval
    have hunits_eq : (∑ r : (ZMod q)ˣ, ‖S_add (r : ZMod q)‖ ^ 2) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 := by
      refine Finset.sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
      · intro u _
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt (u : ZMod q), ?_⟩
        exact (ZMod.isUnit_iff_coprime _ q).mp (by simp [ZMod.natCast_zmod_val])
      · intro u₁ _ u₂ _ h
        apply Units.ext
        rw [← ZMod.natCast_zmod_val (u₁ : ZMod q), ← ZMod.natCast_zmod_val (u₂ : ZMod q), h]
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr.2
        refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
        simpa using ZMod.val_natCast_of_lt hr.1
      · intro u _
        dsimp only [S_add]
        have hsum_eq_u : (∑ n ∈ Finset.Icc (M + 1) (M + N),
            a n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) =
            ∑ n ∈ Finset.Icc (M + 1) (M + N),
              a n * eExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ))) := by
          apply Finset.sum_congr rfl; intro n _
          congr 1
          have hval : ((u : ZMod q) * (n : ZMod q)) = ((((u : ZMod q).val * n : ℕ) : ZMod q)) := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          rw [hval, ZMod.stdAddChar_apply]
          have htc := ZMod.toCircle_intCast (N := q) (((u : ZMod q).val * n : ℕ) : ℤ)
          rw [Int.cast_natCast] at htc
          rw [htc]
          unfold eExp
          congr 1
          have hmulR : (((u : ZMod q).val * n : ℕ) : ℝ) / (q : ℝ) =
              (n : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ)) := by
            rw [Nat.cast_mul]; ring
          have hmulC : ((((u : ZMod q).val * n : ℕ) : ℂ) / (q : ℂ)) =
              (((n : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
            rw [← hmulR]; push_cast; rfl
          calc 2 * Real.pi * Complex.I * ((((u : ZMod q).val * n : ℕ) : ℤ) : ℂ) / (q : ℂ)
              = 2 * Real.pi * Complex.I * (((((u : ZMod q).val * n : ℕ) : ℂ)) / (q : ℂ)) := by
                  rw [Int.cast_natCast, mul_div_assoc]
            _ = 2 * Real.pi * Complex.I * (((n : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
                  rw [hmulC]
        rw [hsum_eq_u]
    rw [hunits_eq] at hstep_prim
    rw [div_mul_eq_mul_div, div_le_iff₀ hphi_pos]
    linarith

/-- Multiplicative Large Sieve Inequality for primitive Dirichlet characters of modulus <= Q. -/
theorem multiplicative_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (M N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2)) ≤
      (4 * (N : ℝ) + 4 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  have hfarey := additive_large_sieve_farey hQ M N a
  calc ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro q hq
        simp only [Finset.mem_Icc] at hq
        exact multiplicative_large_sieve_per_mod (by omega) M N a
    _ ≤ (4 * (N : ℝ) + 4 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := hfarey

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
