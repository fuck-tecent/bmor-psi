import Mathlib
open Finset Filter

private lemma tw133_exp (p : ℝ) (hp : 0 < p) (u : ℝ) :
    (p : ℂ) ^ ((u : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((Real.log p * u : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le,
    Complex.ofReal_mul]
  congr 1
  ring

private lemma tw133_norm (p : ℝ) (hp : 0 < p) (u : ℝ) :
    ‖(p : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  rw [tw133_exp p hp u, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma tw133_phase (p : ℝ) (hp : 1 ≤ p) (u v : ℝ) :
    ‖(p : ℂ) ^ ((u : ℂ) * Complex.I) - (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤
      Real.log p * |u - v| := by
  have hpos : 0 < p := by linarith
  rw [tw133_exp p hpos u, tw133_exp p hpos v]
  have he :
      Complex.exp (Complex.I * ((Real.log p * u : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((Real.log p * v : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.log p * v : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((Real.log p * (u - v) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [he, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc
    _ ≤ ‖Real.log p * (u - v)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hp)]

private lemma tw133_dyadic (P : ℝ) (hp : 0 < P) :
    ∃ i : ℤ, (2 : ℝ) ^ i ≤ P ∧ P < 2 * (2 : ℝ) ^ i := by
  obtain ⟨i, h⟩ :=
    exists_mem_Ico_zpow hp (show (1 : ℝ) < 2 by norm_num)
  refine ⟨i, ?_, ?_⟩
  · exact_mod_cast h.1
  · have h' : P < (2 : ℝ) ^ (i + 1) := by exact_mod_cast h.2
    simpa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using h'

private lemma tw133_round {L K u : ℝ} (hL : 0 < L) (hu : |u| ≤ L ^ K) :
    ∃ j : ℤ, |(j : ℝ)| ≤ L ^ (2 * K + 1) + 1 ∧
      |u - (j : ℝ) * L ^ (-K - 1)| ≤ L ^ (-K - 1) := by
  let t := L ^ (K + 1)
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  have hri : L ^ (-K - 1) = t⁻¹ := by
    rw [show -K - 1 = -(K + 1) by ring, Real.rpow_neg hL.le]
  let j := ⌊u * t⌋
  have h1 : (j : ℝ) ≤ u * t := Int.floor_le _
  have h2 : u * t < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have ht' : L ^ K * t = L ^ (2 * K + 1) := by
    unfold t
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hu' := abs_le.mp hu
  refine ⟨j, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hu'.1 ht.le]
  · linarith [mul_le_mul_of_nonneg_right hu'.2 ht.le]
  · rw [hri, abs_le]
    constructor
    · apply (le_of_mul_le_mul_right _ ht)
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one, neg_mul,
        inv_mul_cancel₀ ht.ne']
      linarith
    · apply (le_of_mul_le_mul_right _ ht)
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
      linarith



private lemma tw133_card (s : Finset ℕ) {A B : ℝ} (hAB : A ≤ B)
    (h : ∀ p ∈ s, A ≤ (p : ℝ) ∧ (p : ℝ) ≤ B) :
    (s.card : ℝ) ≤ B - A + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with he | hs
  · simp [he]
    linarith
  let a := s.min' hs
  let b := s.max' hs
  have ha : a ∈ s := s.min'_mem hs
  have hb : b ∈ s := s.max'_mem hs
  have hab : a ≤ b + 1 := (s.min'_le _ hb).trans (Nat.le_succ _)
  have hc := card_le_card (t := Icc a b)
    (fun c hc => mem_Icc.mpr ⟨s.min'_le _ hc, s.le_max' _ hc⟩)
  rw [Nat.card_Icc] at hc
  have hc' : (s.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
    apply (le_trans (Nat.cast_le.mpr hc))
    simp [Nat.cast_sub hab]
  linarith [(h a ha).1, (h b hb).2]

private lemma tw133_normsum (s : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ p ∈ s, ‖f p‖ ≤ 1) : ‖∑ p ∈ s, f p‖ ≤ (s.card : ℝ) := by
  calc
    _ ≤ ∑ p ∈ s, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ s, (1 : ℝ) := sum_le_sum hf
    _ = _ := by simp

-- Use one grid sum per dyadic block and bound only the two endpoint fringes.
private lemma tw133_block (B : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ p ∈ B, ‖f p‖ ≤ 1)
    {D R a b : ℝ} (hD : 0 < D) (hR : 0 ≤ R) {m : ℕ} (hm : 0 < m)
    (hgrid : ∀ i j : ℕ, i < j → j ≤ m →
      ‖∑ p ∈ B.filter (fun (p : ℕ) =>
        D * (1 + (i : ℝ) / m) < (p : ℝ) ∧ (p : ℝ) ≤ D * (1 + (j : ℝ) / m)), f p‖ ≤ D * R) :
    ‖∑ p ∈ B.filter (fun (p : ℕ) =>
        a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D), f p‖
      ≤ D * R + (2 * (D / m) + 2) := by
  classical
  let S := B.filter fun (p : ℕ) => a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D
  change ‖∑ p ∈ S, f p‖ ≤ _
  rcases S.eq_empty_or_nonempty with he | hs
  · simp only [he, sum_empty, norm_zero]
    positivity
  let p₀ := S.min' hs
  let p₁ := S.max' hs
  have hp₀ : p₀ ∈ S := S.min'_mem hs
  have hp₁ : p₁ ∈ S := S.max'_mem hs
  have hpm : p₀ ≤ p₁ := S.min'_le _ hp₁
  let g := D / (m : ℝ)
  have hg : 0 < g := div_pos hD (by exact_mod_cast hm)
  have hgm : g * m = D := div_mul_cancel₀ _ (by positivity)
  let z (p : ℕ) := ((p : ℝ) - D) / g
  let y (k : ℕ) := D * (1 + (k : ℝ) / m)
  have hy (k) : y k = D + (k : ℝ) * g := by simp [y,g]; ring
  have hz (p : ℕ) : z p * g = (p : ℝ) - D := div_mul_cancel₀ _ hg.ne'
  have h0 : 0 < z p₀ := div_pos (sub_pos.mpr (mem_filter.mp hp₀).2.2.2.1) hg
  have h1 : 0 ≤ z p₁ := div_nonneg (sub_nonneg.mpr (mem_filter.mp hp₁).2.2.2.1.le) hg.le
  have hzm : z p₀ ≤ z p₁ := by
    exact div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hpm) D) hg.le
  have hzM : z p₁ ≤ (m : ℝ) := by
    apply (div_le_iff₀ hg).mpr
    rw [mul_comm, hgm]
    linarith [(mem_filter.mp hp₁).2.2.2.2]
  let i := ⌈z p₀⌉₊ - 1
  let j := ⌈z p₁⌉₊
  have hjm : j ≤ m := Nat.ceil_le.mpr hzM
  have hic : i + 1 = ⌈z p₀⌉₊ := by
    have := Nat.lt_ceil.mpr (by simpa using h0 : (0 : ℝ) < z p₀)
    omega
  have hij : i < j := by
    have h := Nat.ceil_mono hzm
    omega
  have hil : y i < (p₀ : ℝ) := by
    have hi : (i : ℝ) < z p₀ := Nat.lt_ceil.mp (by omega)
    rw [hy]
    linarith [mul_lt_mul_of_pos_right hi hg, hz p₀]
  have higu : (p₀ : ℝ) - y i ≤ g := by
    have h : z p₀ ≤ (i : ℝ) + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, hic]
      exact Nat.le_ceil _
    rw [hy]
    linarith [mul_le_mul_of_nonneg_right h hg.le, hz p₀]
  have hjl : (p₁ : ℝ) ≤ y j := by
    rw [hy]
    linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (z p₁)) hg.le, hz p₁]
  have hjgu : y j - (p₁ : ℝ) ≤ g := by
    rw [hy]
    linarith [mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h1) hg, hz p₁]
  let G := B.filter fun (p : ℕ) => y i < (p : ℝ) ∧ (p : ℝ) ≤ y j
  let L := G.filter fun p => p < p₀
  let H := G.filter fun p => p₁ < p
  have hS : S ⊆ G := by
    intro p hp
    have hmin : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast S.min'_le _ hp
    have hmax : (p : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast S.le_max' _ hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hil.trans_le hmin, hmax.trans hjl⟩
  have hE : G \ S ⊆ L ∪ H := by
    intro p hp
    obtain ⟨hpG,hpS⟩ := mem_sdiff.mp hp
    by_cases hleft : p < p₀
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hpG,hleft⟩))
    by_cases hright : p₁ < p
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hpG,hright⟩))
    exfalso
    apply hpS
    have hlo : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hleft)
    have hhi : (p : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (le_of_not_gt hright)
    have h0' := (mem_filter.mp hp₀).2
    have h1' := (mem_filter.mp hp₁).2
    exact mem_filter.mpr ⟨(mem_filter.mp hpG).1, h0'.1.trans hlo, hhi.trans h1'.2.1,
      h0'.2.2.1.trans_le hlo, hhi.trans h1'.2.2.2⟩
  have hcL : (L.card : ℝ) ≤ g + 1 := by
    refine (tw133_card L hil.le (fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1.le, ?_⟩)).trans ?_
    · exact_mod_cast (mem_filter.mp hp).2.le
    · linarith
  have hcH : (H.card : ℝ) ≤ g + 1 := by
    refine (tw133_card H hjl (fun p hp => ⟨?_, (mem_filter.mp (mem_filter.mp hp).1).2.2⟩)).trans ?_
    · exact_mod_cast (mem_filter.mp hp).2.le
    · linarith
  have hc : ((G \ S).card : ℝ) ≤ 2 * g + 2 := by
    have hh : ((G \ S).card : ℝ) ≤ (L.card : ℝ) + H.card := by
      exact_mod_cast (card_le_card hE).trans (card_union_le L H)
    linarith
  have hsum := sum_sdiff (f := f) hS
  have heq : (∑ p ∈ S, f p) = (∑ p ∈ G, f p) - ∑ p ∈ G \ S, f p := by
    rw [← hsum]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add (hgrid i j hij hjm)
    ((tw133_normsum _ f (fun p hp => hf p (mem_filter.mp (mem_sdiff.mp hp).1).1)).trans hc))

private lemma tw133_growth (K : ℝ) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → 2 ≤ Real.exp (L ^ ((4 : ℝ) / 5)) * L ^ (-K) := by
  have h :=
    (tendsto_exp_div_rpow_atTop (K / ((4 : ℝ) / 5))).comp
      (tendsto_rpow_atTop (show 0 < ((4 : ℝ) / 5) by norm_num))
  obtain ⟨L₁, h₁⟩ := (tendsto_atTop_atTop.mp h) (2 : ℝ)
  refine ⟨max 2 L₁, le_max_left _ _, fun L hL => ?_⟩
  have hLpos : 0 < L := by linarith [(le_max_left 2 L₁).trans hL]
  have hh := h₁ L ((le_max_right 2 L₁).trans hL)
  change 2 ≤ Real.exp (L ^ ((4 : ℝ) / 5)) / (L ^ ((4 : ℝ) / 5)) ^ (K / ((4 : ℝ) / 5)) at hh
  rwa [← Real.rpow_mul hLpos.le, show (4 : ℝ) / 5 * (K / (4 / 5)) = K by ring,
    div_eq_mul_inv, ← Real.rpow_neg hLpos.le] at hh

theorem Conjectures.Goldbach.KcTargetLem133LongPrimesTwists : (∀ K : ℝ, 1 ≤ K → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 3 ≤ X →
  let ℓ := Real.log X;
  let Kc := Nat.ceil (ℓ ^ K);
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (∀ (i : ℤ), (1 / 2 : ℝ) * Real.exp (ℓ ^ ((4 : ℝ) / 5)) < (2 : ℝ) ^ i → (2 : ℝ) ^ i ≤ 4 * X →
      ∀ (k₁ k₂ : ℕ), k₁ < k₂ → k₂ ≤ Kc → ∀ (j : ℤ), |(j : ℝ)| ≤ ℓ ^ (2 * K + 1) + 1 →
        ‖∑ p ∈ (Finset.Icc 1 (Nat.ceil (8 * X))).filter (fun p : ℕ => p.Prime ∧
            (2 : ℝ) ^ i * (1 + (k₁ : ℝ) / (Kc : ℝ)) < (p : ℝ) ∧
            (p : ℝ) ≤ (2 : ℝ) ^ i * (1 + (k₂ : ℝ) / (Kc : ℝ))),
          χ (p : ZMod q) * (p : ℂ) ^ ((((j : ℝ) * ℓ ^ (-K - 1) : ℝ) : ℂ) * Complex.I)‖ ≤
          (2 : ℝ) ^ i * ℓ ^ (-K)) →
    ∀ P : ℝ, Real.exp (ℓ ^ ((4 : ℝ) / 5)) ≤ P → P ≤ 2 * X →
      ∀ a b : ℕ, a ≤ b → P < (a : ℝ) → (b : ℝ) ≤ 2 * P →
        ∀ u : ℝ, |u| ≤ ℓ ^ K →
          ‖∑ p ∈ (Finset.Icc a b).filter (fun p : ℕ => p.Prime),
            χ (p : ZMod q) * (p : ℂ) ^ (((u : ℝ) : ℂ) * Complex.I)‖ ≤ 15 * P * ℓ ^ (-K)) := by
  classical
  intro K hK
  obtain ⟨L₀,hL₀,hgrow⟩ := tw133_growth K
  refine ⟨Real.exp L₀, ?_⟩
  intro X hX hX3 ℓ Kc q _inst χ hχ hgrid P hP hPX a b hab ha hb u hu
  have hXp : 0 < X := by linarith
  have hL : L₀ ≤ ℓ := by
    have h := Real.log_le_log (Real.exp_pos L₀) hX
    rwa [Real.log_exp] at h
  have hℓ : 0 < ℓ := by linarith
  let R := ℓ ^ (-K)
  have hR : 0 < R := Real.rpow_pos_of_pos hℓ _
  have hPR : 2 ≤ P * R :=
    (hgrow ℓ hL).trans (mul_le_mul_of_nonneg_right hP hR.le)
  have hPone : 1 ≤ P := (Real.one_le_exp (Real.rpow_nonneg hℓ.le _)).trans hP
  have hPp : 0 < P := by linarith
  have hKc : 0 < Kc := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hℓ _)
  have hstep (T : ℝ) (hT : 0 ≤ T) : T / (Kc : ℝ) ≤ T * R := by
    have hh : ℓ ^ K ≤ (Kc : ℝ) := Nat.le_ceil _
    rw [div_eq_mul_one_div, show R = (ℓ ^ K)⁻¹ from Real.rpow_neg hℓ.le K, ← one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hℓ K) hh) hT
  obtain ⟨j,hj,huv⟩ := tw133_round hℓ hu
  let v := (j : ℝ) * ℓ ^ (-K - 1)
  let F (w : ℝ) (p : ℕ) := χ (p : ZMod q) * (p : ℂ) ^ ((w : ℂ) * Complex.I)
  let B := (Icc 1 (Nat.ceil (8 * X))).filter Nat.Prime
  let S := (Icc a b).filter Nat.Prime
  have hS : S ⊆ B := by
    intro p hp
    obtain ⟨hpb,hprime⟩ := mem_filter.mp hp
    have hpb' : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_Icc.mp hpb).2
    have hpp : (p : ℝ) ≤ 8 * X := by linarith
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_lt.le, (Nat.cast_le.mp (hpp.trans (Nat.le_ceil _)))⟩,hprime⟩
  have hF (p : ℕ) (hp : p ∈ B) : ‖F v p‖ ≤ 1 := by
    have hpp : 0 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have htw := tw133_norm _ hpp v
    dsimp [F]
    rw [norm_mul, show ‖(p : ℂ) ^ ((v : ℂ) * Complex.I)‖ = 1 by simpa using htw, mul_one]
    exact χ.norm_le_one _
  have hcard : (S.card : ℝ) ≤ 2 * P := by
    refine (tw133_card S (A := P) (B := 2 * P) (by linarith) (fun p hp => ?_)).trans (by linarith)
    obtain ⟨hp1,hp2⟩ := mem_Icc.mp (mem_filter.mp hp).1
    have h1 : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have h2 : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp2
    exact ⟨ha.le.trans h1, h2.trans hb⟩
  have hlog4 : Real.log 4 ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hpw : ℓ * ℓ ^ (-K - 1) = R := by
    calc
      _ = ℓ ^ (1 : ℝ) * ℓ ^ (-K - 1) := by rw [Real.rpow_one]
      _ = R := by rw [← Real.rpow_add hℓ, show (1 : ℝ) + (-K - 1) = -K by ring]
  have hphase : ∀ p ∈ S, ‖F u p - F v p‖ ≤ 2 * R := by
    intro p hp
    have hpp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    have hppb : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2
    have hp4 : (p : ℝ) ≤ 4 * X := by linarith
    have hlogp : Real.log p ≤ 2 * ℓ := by
      have h := Real.log_le_log (by linarith : 0 < (p : ℝ)) hp4
      rw [Real.log_mul (by norm_num) hXp.ne'] at h
      change L₀ ≤ Real.log X at hL
      change Real.log p ≤ 2 * Real.log X
      linarith
    have htw : ‖(p : ℂ) ^ ((u : ℂ) * Complex.I) - (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤ Real.log p * |u - v| :=
      by simpa using tw133_phase _ hpp1 u v
    rw [show F u p - F v p = χ (p : ZMod q) *
      ((p : ℂ) ^ ((u : ℂ) * Complex.I) - (p : ℂ) ^ ((v : ℂ) * Complex.I)) by simp [F,mul_sub],
      norm_mul]
    calc
      _ ≤ 1 * ‖(p : ℂ) ^ ((u : ℂ) * Complex.I) - (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
      _ ≤ Real.log p * |u - v| := by simpa only [one_mul] using htw
      _ ≤ (2 * ℓ) * ℓ ^ (-K - 1) :=
        mul_le_mul hlogp huv (abs_nonneg _) (by positivity)
      _ = 2 * R := by rw [mul_assoc, hpw]
  have herr : ‖(∑ p ∈ S, F u p) - ∑ p ∈ S, F v p‖ ≤ 4 * P * R := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ S, ‖F u p - F v p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S, (2 * R) := sum_le_sum hphase
      _ = (S.card : ℝ) * (2 * R) := by simp
      _ ≤ (2 * P) * (2 * R) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  obtain ⟨i, hiP, hPi⟩ := tw133_dyadic P hPp
  let D := (2 : ℝ) ^ i
  have hD : 0 < D := zpow_pos (by norm_num) _
  have hDi : (2 : ℝ) ^ (i + 1) = 2 * D := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  have hg (n : ℤ) (hlow : (1 / 2 : ℝ) * Real.exp (ℓ ^ ((4 : ℝ) / 5)) < (2 : ℝ) ^ n)
      (hhigh : (2 : ℝ) ^ n ≤ 4 * X) (k₁ k₂ : ℕ) (hlt : k₁ < k₂) (hkm : k₂ ≤ Kc) :
      ‖∑ p ∈ B.filter (fun (p : ℕ) =>
        (2 : ℝ) ^ n * (1 + (k₁ : ℝ) / Kc) < (p : ℝ) ∧
        (p : ℝ) ≤ (2 : ℝ) ^ n * (1 + (k₂ : ℝ) / Kc)), F v p‖ ≤ (2 : ℝ) ^ n * R := by
    simpa [B,F,v,R,filter_filter,and_assoc,and_left_comm,and_comm] using
      hgrid n hlow hhigh k₁ k₂ hlt hkm j hj
  let C (T : ℝ) := B.filter (fun (p : ℕ) =>
    (a : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (b : ℝ) ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ 2 * T)
  have hmin : (1 / 2 : ℝ) * Real.exp (ℓ ^ ((4 : ℝ) / 5)) < D := by linarith
  have hB₁ : ‖∑ p ∈ C D, F v p‖ ≤ D * R + (2 * (D / Kc) + 2) :=
    tw133_block B (F v) hF hD hR.le hKc (hg i hmin (by linarith))
  have hgrid₂ := hg (i + 1)
  rw [hDi] at hgrid₂
  have hB₂ : ‖∑ p ∈ C (2 * D), F v p‖ ≤ (2 * D) * R + (2 * ((2 * D) / Kc) + 2) :=
    tw133_block B (F v) hF (by positivity) hR.le hKc (hgrid₂ (by linarith) (by linarith))
  have hdis : Disjoint (C D) (C (2 * D)) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (not_lt_of_ge (mem_filter.mp hp).2.2.2.2) (mem_filter.mp hq).2.2.2.1
  have hsplit : C D ∪ C (2 * D) = S := by
    ext p
    constructor
    · intro hp
      rcases mem_union.mp hp with h | h <;>
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast (mem_filter.mp h).2.1,
          by exact_mod_cast (mem_filter.mp h).2.2.1⟩, (mem_filter.mp (mem_filter.mp h).1).2⟩
    · intro hp
      obtain ⟨hpab,hprime⟩ := mem_filter.mp hp
      have hpa : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp hpab).1
      have hpb : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_Icc.mp hpab).2
      have hlo : D < (p : ℝ) := hiP.trans_lt (ha.trans_le hpa)
      have hhi : (p : ℝ) ≤ 2 * (2 * D) := by linarith
      by_cases hh : (p : ℝ) ≤ 2 * D
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hS hp,hpa,hpb,hlo,hh⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hS hp,hpa,hpb,lt_of_not_ge hh,hhi⟩))
  have hvsum : ‖∑ p ∈ S, F v p‖ ≤ 9 * P * R + 4 := by
    rw [← hsplit, sum_union hdis]
    refine (norm_add_le _ _).trans ((add_le_add hB₁ hB₂).trans ?_)
    have hDR : D * R ≤ P * R := mul_le_mul_of_nonneg_right hiP hR.le
    linarith [hstep D hD.le, hstep (2 * D) (by positivity)]
  change ‖∑ p ∈ S, F u p‖ ≤ 15 * P * R
  have htri := norm_add_le ((∑ p ∈ S, F u p) - ∑ p ∈ S, F v p) (∑ p ∈ S, F v p)
  rw [sub_add_cancel] at htri
  linarith


