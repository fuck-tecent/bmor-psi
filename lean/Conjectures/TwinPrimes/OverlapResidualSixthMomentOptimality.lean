import Mathlib

theorem Conjectures.TwinPrimes.OverlapResidualSixthMomentOptimality : (by
  classical
  exact
    ∀ (m n : ℕ), ∀ hm : 0 < m, 2 ≤ n →
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    ∀ (w : ZMod m → Fin n → ℝ), (∀ s i, w s i ∈ Set.Icc (0:ℝ) 1) →
    ∀ α β : ℝ, 0 < α → 0 < β →
    let pairs := fun (A : Finset (Fin n)) (y : Fin n → Fin n → ℝ) =>
     ∑ i ∈ A, ∑ j ∈ A, if i < j then y i j else 0
    let feas := fun (x : Fin n → ℝ) (y : Fin n → Fin n → ℝ) =>
     (∀ i, x i ∈ Set.Icc (0:ℝ) 2) ∧ (∀ i j, i < j → y i j ∈ Set.Icc (0:ℝ) 2) ∧
     ∀ A : Finset (Fin n), let k := (A.card:ℝ)
                           0 ≤ (k-1)*(k-2)/2 + (2-k)*(∑ i ∈ A, x i) + pairs A y
    let e := fun s => 1-(∑ i, w s i)+pairs Finset.univ (fun i j => w s i*w s j)-(∏ i, (1-w s i))
    let d := fun i s => w s i*(1-∑ j, if j ≠ i then w s j else 0)
    let R := fun (x : Fin n → ℝ) (y : Fin n → Fin n → ℝ) s =>
     e s + (∑ i, d i s*x i) + pairs Finset.univ (fun i j => w s i*w s j*y i j)
    let J := fun f : ZMod m → ℝ =>
     α*(∑ s, (f s)^2)^3 + β*∑ z : ZMod m, (∑ a, ∑ b, f a*f b*f (z-a-b))^2
    ((∀ x y, feas x y → J e ≤ J (R x y)) ↔
     (∀ i, 0 ≤ deriv (fun t : ℝ => J (fun s => e s + t*d i s)) 0))) := by
  classical
  set_option maxHeartbeats 4000000 in
    intro m n hm _
    let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
    intro w hw α β hα hβ pairs feas e d R J
    have hd : DifferentiableAt ℝ J e := by
      unfold J
      fun_prop
    let L := fderiv ℝ J e
    have hl (v : ZMod m → ℝ) : HasLineDerivAt ℝ J (L v) e v :=
      hd.hasFDerivAt.hasLineDerivAt v
    have de (i : Fin n) :
        deriv (fun t : ℝ => J (fun s => e s + t*d i s)) 0 = L (d i) := by
      have h : HasDerivAt (fun t : ℝ => J (fun s => e s + t*d i s)) (L (d i)) 0 :=
        hl (d i)
      exact h.deriv
    have pos (v : ZMod m → ℝ)
        (h : ∀ t : ℝ, 0 < t → t < 1 → J e ≤ J (e + t • v)) : 0 ≤ L v := by
      apply ge_of_tendsto ((hl v).tendsto_slope_zero_right)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
        (show (0 : ℝ) < 1 by norm_num))] with t (ht : 0 < t) (ht' : t < 1)
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (h t ht ht'))
    constructor
    · intro h i
      rw [de]
      apply pos
      intro t ht ht'
      let x := fun j : Fin n => if j = i then t else (0 : ℝ)
      let y := fun _ _ : Fin n => (0 : ℝ)
      have heq : R x y = e + t • d i := by
        funext s
        simp only [R, x, y, pairs, mul_ite, mul_zero, Fintype.sum_ite_eq', ite_self,
          Finset.sum_const_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm t]
      rw [← heq]
      apply h
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · simp [x, hj, ht.le, show t ≤ 2 by linarith]
        · simp [x, hj]
      · intro j k _
        simp [y]
      · intro A
        have hx : 0 ≤ ∑ j ∈ A, x j ∧ (∑ j ∈ A, x j) ≤ 1 := by
          by_cases hi : i ∈ A
          · simp [x, hi, ht.le, ht'.le]
          · simp [x, hi]
        have hy : pairs A y = 0 := by simp [pairs, y]
        dsimp only
        rw [hy, add_zero]
        by_cases ha : A.card ≤ 1
        · have hk : (A.card : ℝ) ≤ 1 := by exact_mod_cast ha
          exact add_nonneg (div_nonneg (mul_nonneg_of_nonpos_of_nonpos
            (by linarith) (by linarith)) (by norm_num)) (mul_nonneg (by linarith) hx.1)
        by_cases hb : A.card = 2
        · norm_num [hb]
        have hk : (3 : ℝ) ≤ A.card := by exact_mod_cast (show 3 ≤ A.card by omega)
        have hp := mul_nonneg (show 0 ≤ (A.card : ℝ) - 2 by linarith)
          (show 0 ≤ (A.card : ℝ) - 1 - 2 * (∑ j ∈ A, x j) by linarith [hx.2])
        linarith only [hp]
    intro h x y hf
    have he (s : ZMod m) : 0 ≤ e s := by
      have aux (A : Finset (Fin n)) :
          1 - (∑ i ∈ A, w s i) ≤ (∏ i ∈ A, (1 - w s i)) ∧
          (∏ i ∈ A, (1 - w s i)) ≤ 1 - (∑ i ∈ A, w s i) +
            pairs A (fun i j => w s i * w s j) := by
        induction A using Finset.induction_on_max with
        | empty => simp [pairs]
        | insert a A ha ih =>
          have hn : a ∉ A := fun hmem => (lt_irrefl a) (ha a hmem)
          have hp : pairs (insert a A) (fun i j => w s i * w s j) =
              (∑ i ∈ A, w s i) * w s a + pairs A (fun i j => w s i * w s j) := by
            unfold pairs
            rw [Finset.sum_insert hn, Finset.sum_insert hn]
            have hz : (∑ j ∈ A, if a < j then w s a * w s j else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              exact ite_eq_right (ha j hj).not_gt
            rw [hz, Finset.sum_mul, ← Finset.sum_add_distrib]
            simp only [lt_self_iff_false, ite_false, add_zero, zero_add]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_insert hn]
            rw [ite_eq_left (ha i hi)]
          rw [Finset.prod_insert hn, Finset.sum_insert hn, hp]
          have hs : 0 ≤ ∑ i ∈ A, w s i := Finset.sum_nonneg fun i _ => (hw s i).1
          constructor
          · linarith only [mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hw s a).2),
              mul_nonneg hs (hw s a).1]
          · linarith only [ih.2, mul_le_mul_of_nonneg_left ih.1 (hw s a).1]
      exact sub_nonneg.mpr (aux Finset.univ).2
    let C := fun (f : ZMod m → ℝ) (z : ZMod m) =>
      ∑ a, ∑ b, f a * f b * f (z-a-b)
    have hc (f g : ZMod m → ℝ) (hf0 : ∀ s, 0 ≤ f s) (hfg : ∀ s, f s ≤ g s)
        (z : ZMod m) : C f z ≤ C g z := by
      unfold C
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul (mul_le_mul (hfg a) (hfg b) (hf0 b) ((hf0 a).trans (hfg a)))
        (hfg _) (hf0 _) (mul_nonneg ((hf0 a).trans (hfg a)) ((hf0 b).trans (hfg b)))
    let q := fun s => pairs Finset.univ (fun i j => w s i * w s j * y i j)
    have hq : 0 ≤ L q := by
      apply pos
      intro t ht _
      have hle (s : ZMod m) : e s ≤ (e + t • q) s := by
        change e s ≤ e s + t * q s
        apply le_add_of_nonneg_right
        apply mul_nonneg ht.le
        unfold q pairs
        apply Finset.sum_nonneg
        intro i _
        apply Finset.sum_nonneg
        intro j _
        split
        · rename_i hij
          exact mul_nonneg (mul_nonneg (hw s i).1 (hw s j).1) (hf.2.1 i j hij).1
        · exact le_rfl
      unfold J
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ hα.le
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ 3
        exact Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (he s) (hle s) 2
      · apply mul_le_mul_of_nonneg_left _ hβ.le
        apply Finset.sum_le_sum
        intro z _
        have hz : 0 ≤ C e z := by
          exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
            mul_nonneg (mul_nonneg (he a) (he b)) (he _)
        exact pow_le_pow_left₀ hz (hc e _ he hle z) 2
    let v := (∑ i, x i • d i) + q
    have hv : 0 ≤ L v := by
      unfold v
      rw [map_add, map_sum]
      refine add_nonneg (Finset.sum_nonneg ?_) hq
      intro i _
      rw [map_smul, smul_eq_mul]
      rw [← de i]
      exact mul_nonneg (hf.1 i).1 (h i)
    have hr : R x y = e + v := by
      funext s
      simp only [R, v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q, add_assoc]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    let F := fun (f : ZMod m → ℝ) (χ : AddChar (ZMod m) ℂ) =>
      ∑ a, (f a : ℂ) * χ a
    have parse (f : ZMod m → ℝ) :
        ∑ χ, ‖F f χ‖ ^ 2 = (Fintype.card (ZMod m) : ℝ) * ∑ z, f z ^ 2 := by
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow, ← Complex.mul_conj']
      unfold F
      simp only [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
        Finset.sum_mul_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      have hh (b : ZMod m) :
          (∑ χ : AddChar (ZMod m) ℂ, (f a : ℂ) * χ a * ((f b : ℂ) * χ (-b))) =
            (f a : ℂ) * f b * (if a = b then (Fintype.card (ZMod m) : ℂ) else 0) := by
        have ho := AddChar.sum_apply_eq_ite (a - b)
        simp only [sub_eq_zero] at ho
        rw [← ho, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
      simp_rw [hh]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    have cube (f : ZMod m → ℝ) (χ : AddChar (ZMod m) ℂ) :
        F (C f) χ = F f χ ^ 3 := by
      unfold F C
      rw [pow_succ, pow_two, Finset.sum_mul_sum]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      symm
      apply Fintype.sum_equiv (Equiv.addRight (b + a))
      intro c
      change (f a : ℂ) * χ a * ((f b : ℂ) * χ b) * ((f c : ℂ) * χ c) =
        (f a : ℂ) * f b * f (c + (b + a) - a - b) * χ (c + (b + a))
      rw [show c + (b + a) - a - b = c by abel, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul]
      ring
    have energy (f : ZMod m → ℝ) :
        (Fintype.card (ZMod m) : ℝ) * (∑ z, C f z ^ 2) = ∑ χ, ‖F f χ‖ ^ 6 := by
      rw [← parse]
      apply Finset.sum_congr rfl
      intro χ _
      rw [cube, norm_pow, ← pow_mul]
    have h1 : ConvexOn ℝ Set.univ (fun f : ZMod m → ℝ => ∑ s, f s ^ 2) := by
      refine ⟨convex_univ, ?_⟩
      intro f _ g _ a b ha hb hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      exact (Even.convexOn_pow (𝕜 := ℝ) (show Even (2 : ℕ) from ⟨1, rfl⟩)).2
        (Set.mem_univ (f s)) (Set.mem_univ (g s)) ha hb hab
    have h2 : ConvexOn ℝ Set.univ (fun f : ZMod m → ℝ => ∑ z, C f z ^ 2) := by
      refine ⟨convex_univ, ?_⟩
      intro f _ g _ a b ha hb hab
      have hm' : 0 < (Fintype.card (ZMod m) : ℝ) := by exact_mod_cast Fintype.card_pos
      apply le_of_mul_le_mul_left _ hm'
      rw [energy, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm _ a, energy,
        mul_left_comm _ b, energy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro χ _
      have hlin : F (a • f + b • g) χ = a • F f χ + b • F g χ := by
        simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        ring
      rw [hlin]
      have hn := norm_add_le (a • F f χ) (b • F g χ)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb] at hn
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 6).trans
        ((convexOn_pow (𝕜 := ℝ) 6).2 (Set.mem_Ici.mpr (norm_nonneg (F f χ)))
          (Set.mem_Ici.mpr (norm_nonneg (F g χ))) ha hb hab)
    have hj : ConvexOn ℝ Set.univ J :=
      ((h1.pow (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) 3).smul hα.le).add
        (h2.smul hβ.le)
    rw [hr]
    have hs : L v ≤ J (e + v) - J e := by
      apply le_of_tendsto ((hl v).tendsto_slope_zero_right)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
        (show (0 : ℝ) < 1 by norm_num))] with t (ht : 0 < t) (ht' : t < 1)
      have hcv := hj.2 (Set.mem_univ e) (Set.mem_univ (e + v))
        (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_eq_mul,
        smul_eq_mul] at hcv
      rw [smul_eq_mul, inv_mul_le_iff₀ ht]
      linarith only [hcv]
    exact sub_nonneg.mp (hv.trans hs)
