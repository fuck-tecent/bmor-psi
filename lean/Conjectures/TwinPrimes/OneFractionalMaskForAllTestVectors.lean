import Mathlib

theorem Conjectures.TwinPrimes.OneFractionalMaskForAllTestVectors : (by
  classical
  exact
    ∀ (n : ℕ) (D : Fin n → Fin n → ℂ) (T : Finset (Fin n × Fin n)) (b ε : ℝ),
    0 ≤ b → 0 ≤ ε →
    let good := fun W : Fin n → Fin n → ℝ =>
     (∀ i j, W i j ∈ Set.Icc (0:ℝ) 1) ∧ (∀ a ∈ T, W a.1 a.2 = 1) ∧
     (∀ i, (∑ j, W i j) ≤ b) ∧ (∀ j, (∑ i, W i j) ≤ b)
    let mul := fun W : Fin n → Fin n → ℝ => fun i j => D i j * (W i j : ℂ)
    let ball := fun (M : Fin n → Fin n → ℂ) (r : ℝ) =>
     ∀ x : Fin n → ℂ, (∑ i, ‖∑ j, M i j*x j‖^2) ≤ r^2 * ∑ j, ‖x j‖^2
    let pair := fun (C M : Fin n → Fin n → ℂ) =>
     ∑ i, ∑ j, ((C i j).re*(M i j).re + (C i j).im*(M i j).im)
    ((∀ C, (∀ M, ball M 1 → pair C M ≤ 1) → ∃ W, good W ∧ pair C (mul W) ≤ ε) ↔
     (∃ W, good W ∧ ball (mul W) ε))) := by
  classical
  intro n D T b ε _ hε good mul ball pair
  have entry (M : Fin n → Fin n → ℂ) (r : ℝ) (hr : 0 ≤ r) (h : ball M r)
      (i j : Fin n) : ‖M i j‖ ≤ r := by
    have hj := h (fun k => if k = j then 1 else 0)
    have hs : (∑ k, ‖M k j‖ ^ 2) ≤ r ^ 2 := by
      have hn (k : Fin n) : ‖(if k = j then (1 : ℂ) else 0)‖ ^ 2 =
          if k = j then (1 : ℝ) else 0 := by
        by_cases hkj : k = j
        · simp [hkj]
        · simp [hkj]
      simpa [mul_ite, hn] using hj
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp
      ((Finset.single_le_sum (f := fun k => ‖M k j‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hs)
  have scale (M : Fin n → Fin n → ℂ) (r a : ℝ) (h : ball M r) :
      ball (a • M) (a * r) := by
    intro x
    simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg a)
  constructor
  · intro test
    let S := {W | good W}
    let B := {M | ball M ε}
    have cs : IsClosed S := by
      simp only [S, good, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
        (isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) 1)).preimage
          (f := fun W : Fin n → Fin n → ℝ => W i j) (by fun_prop)) ?_
      refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const) ?_
      exact IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
        (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)
    have ks : IsCompact S := by
      refine (isCompact_Icc (a := (0 : Fin n → Fin n → ℝ)) (b := 1)).of_isClosed_subset cs ?_
      intro W h
      exact ⟨fun i j => (h.1 i j).1, fun i j => (h.1 i j).2⟩
    have kt : IsCompact (mul '' S) := ks.image (by unfold mul; fun_prop)
    have ct : Convex ℝ (mul '' S) := by
      rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ a c ha hc hac
      have bound (u v : Fin n → ℝ) (hu : ∑ i, u i ≤ b) (hv : ∑ i, v i ≤ b) :
          ∑ i, (a * u i + c * v i) ≤ b := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv hc)).trans_eq (by rw [← add_mul, hac, one_mul])
      refine ⟨a • U + c • V, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i j
        exact convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 (hU.1 i j) (hV.1 i j) ha hc hac
      · intro p hp
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hU.2.1 p hp,
          hV.2.1 p hp, mul_one, hac]
      · intro i
        exact bound (U i) (V i) (hU.2.2.1 i) (hV.2.2.1 i)
      · intro j
        exact bound (fun i => U i j) (fun i => V i j) (hU.2.2.2 j) (hV.2.2.2 j)
      · funext i j
        simp only [mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.real_smul]
        ring
    have cb : IsClosed B := by
      simp only [B, ball, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
    have vb : Convex ℝ B := by
      intro M hM N hN a c ha hc hac x
      let y := fun i => ∑ j, M i j * x j
      let z := fun i => ∑ j, N i j * x j
      simp only [Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_assoc,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      calc
        _ ≤ ∑ i, (a * ‖y i‖ ^ 2 + c * ‖z i‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hn := norm_add_le (a • y i) (c • z i)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc] at hn
          refine ((sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg _) hn)).mpr hn).trans ?_
          exact (convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg (y i)) (norm_nonneg (z i)) ha hc hac
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          exact (add_le_add (mul_le_mul_of_nonneg_left (hM x) ha)
            (mul_le_mul_of_nonneg_left (hN x) hc)).trans_eq (by rw [← add_mul, hac, one_mul])
    by_contra bad
    have hd : Disjoint B (mul '' S) := by
      rw [Set.disjoint_left]
      rintro _ hm ⟨W, hw, rfl⟩
      exact bad ⟨W, hw, hm⟩
    obtain ⟨f, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_closed_compact vb cb ct kt hd
    have up : 0 < u := by
      have hz : (0 : Fin n → Fin n → ℂ) ∈ B := by
        intro x
        have hnn : 0 ≤ ε ^ 2 * ∑ j, ‖x j‖ ^ 2 := by positivity
        simpa using hnn
      simpa using hu 0 hz
    obtain ⟨k, hk, hkε, hkf⟩ : ∃ k : ℝ, 0 < k ∧ ε * k < v ∧
        ∀ M, ball M 1 → f M ≤ k := by
      rcases hε.eq_or_lt with he | he
      · refine ⟨‖f‖ + 1, by positivity, by rw [← he, zero_mul]; exact up.trans huv, ?_⟩
        intro M hM
        have hn : ‖M‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => entry M 1 zero_le_one hM i j
        exact (le_abs_self _).trans ((f.le_opNorm M).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (le_add_of_nonneg_right zero_le_one)))
      · refine ⟨u / ε, div_pos up he, by rw [mul_div_cancel₀ _ he.ne']; exact huv, ?_⟩
        intro M hM
        have hm := scale M 1 ε hM
        rw [mul_one] at hm
        have hl := hu _ hm
        rw [map_smul, smul_eq_mul, mul_comm] at hl
        exact (le_div_iff₀ he).mpr hl.le
    let E := fun (i j : Fin n) (z : ℂ) (p q : Fin n) =>
      if i = p then if j = q then z else 0 else 0
    let C := fun i j => (⟨f (E i j 1) / k, f (E i j Complex.I) / k⟩ : ℂ)
    have repr (M : Fin n → Fin n → ℂ) : pair C M = f M / k := by
      have decomp : M = ∑ i, ∑ j, ((M i j).re • E i j 1 +
          (M i j).im • E i j Complex.I) := by
        funext p q
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · have diag (z : ℂ) : E p q z p q = z := by
              unfold E
              rw [ite_eq_left (Eq.refl p), ite_eq_left (Eq.refl q)]
            rw [diag 1, diag Complex.I, Complex.real_smul, Complex.real_smul, mul_one]
            exact (Complex.re_add_im (M p q)).symm
          · intro j _ hj
            simp [E, hj]
          · simp
        · intro i _ hi
          simp [E, hi]
        · simp
      conv => rhs; rw [decomp]
      simp only [map_sum, map_add, map_smul, smul_eq_mul, Finset.sum_div]
      unfold pair
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change f (E i j 1) / k * (M i j).re + f (E i j Complex.I) / k * (M i j).im = _
      ring
    obtain ⟨W, hw, h⟩ := test C fun M hm => by
      rw [repr, div_le_iff₀ hk, one_mul]
      exact hkf M hm
    rw [repr, div_le_iff₀ hk] at h
    exact (hv _ ⟨W, hw, rfl⟩).not_ge (h.trans hkε.le)
  · rintro ⟨W, hw, hm⟩ C hC
    refine ⟨W, hw, ?_⟩
    rcases hε.eq_or_lt with he | he
    · have hz : mul W = 0 := by
        funext i j
        exact norm_le_zero_iff.mp ((entry _ _ hε hm i j).trans_eq he.symm)
      rw [hz, ← he]
      simp [pair]
    · have hs := scale _ _ ε⁻¹ hm
      rw [inv_mul_cancel₀ he.ne'] at hs
      have hh := mul_le_mul_of_nonneg_left (hC _ hs) hε
      rw [mul_one] at hh
      refine le_trans (le_of_eq ?_) hh
      simp only [pair, Finset.mul_sum, Pi.smul_apply, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, mul_left_comm ε (C i j).re, mul_left_comm ε (C i j).im,
        mul_inv_cancel_left₀ he.ne', mul_inv_cancel_left₀ he.ne']
