import Conjectures.Goldbach.AlreadFieldsFixed.WittUnitsAndDerivatives
import Conjectures.Goldbach.AlreadFieldsFixed.SquareZeroLifts

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 清除分母后估计剩余类覆盖的大小，为后续递推给出基数界。 -/

/- P.M47614 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial Arithmetic.One
namespace ArithVariantsCond_11
section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 由整数约束推出derivativeAux等条件同时成立。 -/
theorem monicEqN [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hc : ∀ m, (derivativeAux n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (derivativeAux n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have hdegAux : (derivativeAux n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdegAux, hn], hdegAux⟩
/-- 改写后证明aevalDerivative等条件同时成立。 -/
theorem monicEqN_2 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem coeffMemAdd_4 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ rangeCoeff_2 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
/-- 化简后证明属于rangeCoeff_2。 -/
theorem sMemAdd_2 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) :
    s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append]
  exact Or.inl (Or.inr hs)
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem sMemAdd {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩
end Ring
variable {L : Type} [Field L]
/-- 由整数约束推出系数为零。 -/
theorem coeffEqZero_6 [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeffMemAdd_4 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- 分情形证明系数恒等式。 -/
theorem ps9 {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * powerSeriesCoeff s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [powerSeriesCoeff]
    field_simp
/-- 改写后证明系数恒等式。 -/
theorem powerSeriesEq_22 (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]
/-- 由整数约束推出求值恒等式。 -/
theorem derivativeEqRange (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
/-- 用归纳法证明和式的上界。 -/
theorem sumLeCard_4 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
/-- 由多项式不等式推出m.factorial为一。 -/
theorem factorialEqOne_3 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (hmdImpl : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmdImpl
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]
end ArithVariantsCond_11
/-- 用反证法证明ArithVariantsCond_11。 -/
theorem hunitPowerSeries : ArithVariantsCond_11 := by
  intro hCB hUInclusion hIdealEq hNCImpl scaleAux_5 L _ _ _ w d n hnd hna hdfImpl hB g hg hdegAux hS x hx hx0
  have hmdImpl := ArithVariantsCond_11.monicEqN hg hdegAux
  have hDerivativeEq_12 : PowerSeriesCoeffCond_2 w n (derivativeAux n g) :=
    fun s hs => hS s (ArithVariantsCond_11.sMemAdd_2 hs)
  have hunit : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := hdegAux ▸ hg.coeff_natDegree
  have hPowerSeriesDistinct_3 : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (ArithVariantsCond_11.coeffEqZero_6 hg hdegAux hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, valuationAlgebraMap_5, hc, hcvImpl⟩ := scaleAux_5 L w n g x hg hdegAux hunit hx
  have hjaImpl : w (powerSeriesCoeff a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, powerSeriesCoeff]
    · exact hB _ hmdImpl.1 hmdImpl.2 hDerivativeEq_12 a (ha.resolve_left ha0) ha0
  have ha1Aux : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * powerSeriesCoeff a := by
    refine ArithVariantsCond_11.ps9 fun h0 => ?_
    by_contra ha0
    exact hUInclusion L _ a hmdImpl.1 (ArithVariantsCond_11.coeffEqZero_6 hmdImpl.1 hmdImpl.2 fun s hs => (hDerivativeEq_12 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy valuationAlgebraMap_5
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact hjaImpl
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (powerSeriesCoeff ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hknAux : k = n + 1
    · subst hknAux
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [powerSeriesCoeff]
    have hk' : k ≤ n := by omega
    by_cases hTotalLePow : (hasseDeriv k g).eval a = 0
    · rw [hTotalLePow]
      simp [powerSeriesCoeff]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (ArithVariantsCond_11.coeffMemAdd_4 g (by omega))).2
    · have hcmImpl := ArithVariantsCond_11.monicEqN_2 n k g
      exact hB _ hcmImpl.1 hcmImpl.2 (fun s hs => hS s (ArithVariantsCond_11.sMemAdd hk' hs)) _
        (hcvImpl ha0 k hk') hTotalLePow
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have htRank : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [ArithVariantsCond_11.powerSeriesEq_22, hx, map_zero]
  have hNeA : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨hG1Aux, differentiableAt33, hFinrankEqBy_11, hfarAux, hCoeffMemSubring⟩ := hNCImpl L w (g.map PowerSeries.constantCoeff) _ _ htRank hNeA
    fun b hb => by rw [hsub]; exact valuationAlgebraMap_5 b hb
  rw [hsub] at hG1Aux differentiableAt33 hfarAux hCoeffMemSubring
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [hCoeffMemSubring, hasseDeriv_map, ArithVariantsCond_11.powerSeriesEq_22]
  have hRenameEq : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [differentiableAt33]
    exact mul_ne_zero hy0 hFinrankEqBy_11
  have hfac : w ((n + 1).factorial : L) = 1 := ArithVariantsCond_11.factorialEqOne_3 w hna hnd hdfImpl
  have hzDImpl : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k hRenameEq hG1Aux hfarAux).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := hIdealEq L g a y hx hy0 hc
  rw [hdegAux] at hT
  simp only [hz] at hT
  rw [← ArithVariantsCond_11.derivativeEqRange G (n + 1) hRenameEq] at hT
  have hjy : w (powerSeriesCoeff y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * powerSeriesCoeff y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine ArithVariantsCond_11.sumLeCard_4 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (powerSeriesCoeff ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (hzDImpl k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * powerSeriesCoeff y :=
      ArithVariantsCond_11.ps9 fun h => absurd h hy0
  have hLogLeLx : powerSeriesCoeff (a + y) =
      (PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 y * powerSeriesCoeff y) / PowerSeries.coeff 0
          (a + y) := by
    rw [powerSeriesCoeff, map_add, ha1Aux, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos hPowerSeriesDistinct_3
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [hLogLeLx, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa hjaImpl (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy hjy (w.nonneg _) hxpos.le).trans (mul_one _).le
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial Arithmetic.One
/-- 改写后证明求值恒等式。 -/
private lemma evalEqRange_3 {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]
/-- 分情形证明系数恒等式。 -/
private lemma powerSeriesEq_17 {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * powerSeriesCoeff y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * powerSeriesCoeff c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [powerSeriesCoeff, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
/-- 改写后证明PowerSeriesEvalCond。 -/
theorem powerSeriesCoeff_2 : PowerSeriesEvalCond := by
  intro L _ g a y hg hy hc
  have hsum := evalEqRange_3 g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [powerSeriesEq_17 _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Finset
/-- 用归纳法证明和式的上界。 -/
private theorem sumLtM {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))
/-- 用反证法证明所需的a存在。 -/
private theorem existsRangeExistsMaxImage {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have hMatrixBound_9 : w (t N) ≤ w (t m) := hmax N (by simp)
  have hMPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) hMatrixBound_9
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hMPos
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      sumLtM hna _ t hMPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hrestA : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hrestA, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, injRingHom⟩ := key
  have hKNeIdeal : k ≠ m := ne_of_mem_erase hk
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have hk0Aux : t k ≠ 0 := fun h => by simp [h] at injRingHom; linarith
  rcases lt_or_gt_of_ne hKNeIdeal with h | h
  · exact ⟨k, m, h, hmN, hk0Aux, hm0, injRingHom⟩
  · exact ⟨m, k, h, hkN, hm0, hk0Aux, injRingHom.symm⟩
/-- 改写后证明den。 -/
private theorem denDivisibility_6 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (hvAux : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact hvAux h
  · exact hn h
/-- 清分母后证明AbsValPrimeCond_2。 -/
theorem posMulNeZero : AbsValPrimeCond_2 := by
  intro L _ w q N c e y hq hLogBd45 hna hy cardAux_126 hsum hvalAux
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, isIntAdj72, ha0, hb0Aux, heq⟩ :=
    existsRangeExistsMaxImage hna N (fun k => c k * y ^ k) (mul_ne_zero cardAux_126 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hb0Aux
  obtain ⟨hda, hwa⟩ := hvalAux a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hvalAux (a + n + 1) isIntAdj72 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), denDivisibility_6 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hpowA : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), hpowA,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial
namespace PowerSeriesMonicCond
variable {L : Type} [Field L]
/-- 改写后证明幂恒等式。 -/
theorem orderEqMul {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl
end PowerSeriesMonicCond
open PowerSeriesMonicCond in
/-- 用反证法证明PowerSeriesMonicCond。 -/
theorem hunitOrder : PowerSeriesMonicCond := by
  intro L _ P y hP hunit oneLeExpExp hy
  by_contra h0
  set m := y.order.toNat
  have hymImpl : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [hymImpl, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have hPowerSeriesDistinct : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := orderEqMul (hPowerSeriesDistinct k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) hymImpl k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk hNeA
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm hNeA)
      apply PowerSeries.coeff_of_lt_order
      rw [orderEqMul (hPowerSeriesDistinct k hk) hymImpl k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [oneLeExpExp, map_zero] at key
  exact key rfl
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end

/- P.M21241 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace CharZeroIsAlgClosedCond_12
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ)
/-- 由比值定义multisetAux_2。 -/
def multisetAux_2 (b : L) : L[X] := C (b / (b - 1)) + C (-(b - 1)⁻¹) * X
/-- 整理多项式得系数的上界。 -/
theorem coeffLeMul_3 {P : L[X]} {M : ℝ} (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L}
    (ha : w a ≤ 2)
    (hc : w c ≤ 1) (i : ℕ) : w (((C a + C c * X) * P).coeff i) ≤ 3 * M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ 2 * M := by
    rw [map_mul]; exact mul_le_mul ha (hP i) (w.nonneg _) (by norm_num)
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  calc _ ≤ w (a * P.coeff i) + w (c * (X * P).coeff i) := w.add_le _ _
    _ ≤ 2 * M + M := add_le_add h1 h2
    _ = 3 * M := by ring
/-- 逐步推得系数的上界。 -/
theorem coeffLeM (hw : IsNonarchimedean w) {P : L[X]} {M : ℝ}
    (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L} (ha : w a ≤ 1) (hc : w c ≤ 1) (i : ℕ) :
    w (((C a + C c * X) * P).coeff i) ≤ M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ M := by
    rw [map_mul]
    calc w a * w (P.coeff i) ≤ 1 * M := mul_le_mul ha (hP i) (w.nonneg _) zero_le_one
      _ = M := one_mul M
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  exact (hw _ _).trans (max_le h1 h2)
/-- 改写后证明差至多为一。 -/
theorem subLeOne_3 {b : L} (hb : 1 ≤ w (b - 1)) : w (-(b - 1)⁻¹) ≤ 1 := by
  rw [AbsoluteValue.map_neg, map_inv₀]
  exact inv_le_one_of_one_le₀ hb
/-- 改写后证明差非零。 -/
theorem subNeZero_6 {b : L} (hb : 1 ≤ w (b - 1)) : b - 1 ≠ 0 := by
  intro h
  rw [h, map_zero] at hb
  norm_num at hb
/-- 清分母后证明商恒等式。 -/
theorem subEqAdd_3 {b : L} (hb : b - 1 ≠ 0) : b / (b - 1) = 1 + (b - 1)⁻¹ := by
  field_simp
  ring
/-- 逐步推得商的上界。 -/
theorem subBound_31 {b : L} (hb : 1 ≤ w (b - 1)) : w (b / (b - 1)) ≤ 2 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  calc _ ≤ w 1 + w (b - 1)⁻¹ := w.add_le _ _
    _ ≤ 1 + 1 := by rw [map_one]; exact add_le_add le_rfl h
    _ = 2 := by norm_num
/-- 改写后证明商至多为一。 -/
theorem subLeOne_2 (hw : IsNonarchimedean w) {b : L} (hb : 1 ≤ w (b - 1)) :
    w (b / (b - 1)) ≤ 1 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  exact (hw _ _).trans (max_le (map_one w).le h)
/-- 用归纳法证明系数的上界。 -/
theorem prodLeMultiset_3 (s : Multiset L) (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetAux_2).prod.coeff i) ≤ 3 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm _ (3 : ℝ)]
    exact coeffLeMul_3 w ih' (subBound_31 w hb) (subLeOne_3 w hb) i
/-- 用归纳法证明系数至多为一。 -/
theorem prodLeOne_3 (hw : IsNonarchimedean w) (s : Multiset L)
    (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetAux_2).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact coeffLeM w hw ih' (subLeOne_2 w hw hb)
        (subLeOne_3 w hb) i
/-- 清分母后证明差恒等式。 -/
theorem subEqMul_3 {b : L} (hb : b - 1 ≠ 0) : X - C b = C (1 - b) * multisetAux_2 b := by
  have h1 : (1 - b) * (b / (b - 1)) = -b := by field_simp; ring
  have h2 : (1 - b) * (-(b - 1)⁻¹) = 1 := by field_simp; ring
  rw [multisetAux_2, mul_add, ← mul_assoc, ← C_mul, ← C_mul, h1, h2, C_neg, C_1, one_mul]
  ring
/-- 用归纳法证明差恒等式。 -/
theorem prodEq_32 (s : Multiset L) (hs : ∀ b ∈ s, b - 1 ≠ 0) :
    (s.map fun b => X - C b).prod = C ((s.map fun b => 1 - b).prod) *
        (s.map multisetAux_2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun x hx => hs x (Multiset.mem_cons_of_mem hx),
      subEqMul_3 (hs b (Multiset.mem_cons_self b s)), Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, C_mul]
    ring
/-- 清分母后证明求值为一。 -/
theorem evalEqOne_3 {b : L} (hb : b - 1 ≠ 0) : (multisetAux_2 b).eval 1 = 1 := by
  simp only [multisetAux_2, eval_add, eval_C, eval_mul, eval_X, mul_one]
  field_simp
  ring
/-- 改写后证明求值恒等式。 -/
theorem dEqEval [IsAlgClosed L] {D : L[X]} (hD : ∀ b ∈ D.roots, b - 1 ≠ 0) :
    D = C (D.eval 1) * (D.roots.map multisetAux_2).prod := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := D))
  rw [prodEq_32 D.roots hD, ← mul_assoc, ← C_mul] at hsplit
  have honeA : ((D.roots.map multisetAux_2).prod).eval 1 = 1 := by
    rw [eval_multiset_prod, Multiset.map_map]
    have hmapAux : D.roots.map (eval 1 ∘ multisetAux_2) = D.roots.map fun _ => (1 : L) :=
      Multiset.map_congr rfl fun b hb => evalEqOne_3 (hD b hb)
    rw [hmapAux]
    simp
  have heval : D.eval 1 = D.leadingCoeff * (D.roots.map fun b => 1 - b).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, honeA, mul_one]
  rw [heval]
  exact hsplit.symm
/-- 由整数约束推出n.factorial的上界。 -/
theorem factorialBound_23 [CharZero L] (hw : ∀ m : ℕ, w (m : L) ≤ 1) {k n : ℕ} (hk : 1 ≤ k)
    (hknAux : k ≤ n) :
    (w (k : L))⁻¹ ≤ (w (n.factorial : L))⁻¹ := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hk hknAux
  have hk0Aux : 0 < w (k : L) := w.pos (Nat.cast_ne_zero.mpr (by omega))
  apply inv_anti₀ (w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  rw [hm, Nat.cast_mul, map_mul]
  calc w (k : L) * w (m : L) ≤ w (k : L) * 1 := mul_le_mul_of_nonneg_left (hw m) hk0Aux.le
    _ = w (k : L) := mul_one _
/-- 分情形证明max的上界。 -/
theorem maxBound_19 [CharZero L] {k n : ℕ} (hk : 1 ≤ k) (hknAux : k ≤ n) :
    (w (k : L))⁻¹ ≤ max 1 (w (n.factorial : L))⁻¹ := by
  by_cases hb : ∀ m : ℕ, w (m : L) ≤ 1
  · exact (factorialBound_23 w hb hk hknAux).trans (le_max_right _ _)
  · refine le_max_of_le_left (inv_le_one_of_one_le₀ ?_)
    let f : AbsoluteValue ℚ ℝ := w.comp (algebraMap ℚ L).injective
    have hf : ∀ m : ℕ, f m = w (m : L) := fun m => by simp [f]
    have hnb : ¬ ∀ m : ℕ, f m ≤ 1 := by simpa [hf] using hb
    rcases (show k = 1 ∨ 1 < k by omega) with rfl | h1
    · simp
    · rw [← hf]
      exact (Rat.AbsoluteValue.one_lt_of_not_bounded hnb h1).le
/-- 用归纳法证明幂的上界。 -/
theorem powBoundAux_501 (n : ℕ) : ((n : ℝ) + 1) * 3 ^ n ≤ 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h3 : (3 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    push_cast
    calc ((n : ℝ) + 1 + 1) * 3 ^ (n + 1) = 3 * (((n : ℝ) + 1) * 3 ^ n) + 3 ^ (n + 1) := by ring
      _ ≤ 3 * 4 ^ (n + 1) + 4 ^ (n + 1) := by gcongr
      _ = 4 ^ (n + 1 + 1) := by ring
/-- 化简后证明幂的上界。 -/
theorem powBoundAux_427 (n : ℕ) : (n : ℝ) * 3 ^ (n - 1) ≤ 4 ^ n := by
  cases n with
  | zero => simp
  | succ n => simpa using powBoundAux_501 n
/-- 逐步推得幂的上界。 -/
theorem powBoundAux_84 (n : ℕ) : (3 : ℝ) ^ (n - 1) ≤ 4 ^ n :=
  calc (3 : ℝ) ^ (n - 1) ≤ 4 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEqRange_2 {G : L[X]} {n : ℕ} (hdegAux : G.natDegree ≤ n) (h1 : G.eval 1 = 0) :
    G.coeff 0 = -∑ i ∈ Finset.range n, G.coeff (i + 1) := by
  rw [eval_eq_sum_range' (n := n + 1) (by omega)] at h1
  simp only [one_pow, mul_one] at h1
  rw [Finset.sum_range_succ'] at h1
  linear_combination h1
/-- 清分母后证明系数恒等式。 -/
theorem coeffEqDerivative_4 [CharZero L] (G : L[X]) (j : ℕ) :
    G.coeff (j + 1) = (derivative G).coeff j * (((j + 1 : ℕ) : L))⁻¹ := by
  have hj : ((j + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [coeff_derivative]
  push_cast at hj ⊢
  field_simp
end CharZeroIsAlgClosedCond_12
open CharZeroIsAlgClosedCond_12 in
/-- 分情形证明该结论。 -/
theorem hcritDerivative : CharZeroIsAlgClosedCond_12 := by
  intro L _ _ _ w G n k hdegAux h1 hcrit
  set D := derivative G
  have hD0 : D ≠ 0 := by
    intro h
    have h' := hcrit 1 (by rw [h, eval_zero])
    rw [sub_self, map_zero] at h'
    norm_num at h'
  have hroots : ∀ b ∈ D.roots, 1 ≤ w (b - 1) := fun b hb => hcrit b ((mem_roots hD0).1 hb)
  have hfac := dEqEval (D := D) fun b hb => subNeZero_6 w (hroots b hb)
  have hcard : Multiset.card D.roots ≤ n - 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact (natDegree_derivative_le G).trans (Nat.sub_le_sub_right hdegAux 1)
  set c := w (D.eval 1)
  set B := max 1 (w (n.factorial : L))⁻¹
  have hc0 : 0 ≤ c := w.nonneg _
  have hB0 : 0 ≤ B := le_max_of_le_left zero_le_one
  have hF0 : 0 ≤ (w (n.factorial : L))⁻¹ := inv_nonneg.mpr (w.nonneg _)
  have hDrestrict : ∀ j, w (D.coeff j) ≤ c * 3 ^ (n - 1) := by
    intro j
    rw [hfac, coeff_C_mul, map_mul]
    refine mul_le_mul_of_nonneg_left ((prodLeMultiset_3 w _ hroots j).trans ?_) hc0
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hLamEq_13 : IsNonarchimedean w → ∀ j, w (D.coeff j) ≤ c := by
    intro hw j
    rw [hfac, coeff_C_mul, map_mul]
    calc _ ≤ c * 1 := mul_le_mul_of_nonneg_left (prodLeOne_3 w hw _ hroots j) hc0
      _ = c := mul_one c
  have hpos : ∀ j, w (G.coeff (j + 1)) ≤ c * 3 ^ (n - 1) * B := by
    intro j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      exact mul_le_mul (hDrestrict j) (maxBound_19 w (by omega) hj)
          (inv_nonneg.mpr (w.nonneg _))
        (mul_nonneg hc0 (by positivity))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  have injectivePos_2 : IsNonarchimedean w → ∀ j, w (G.coeff (j + 1)) ≤ c * (w (n.factorial : L))⁻¹ := by
    intro hw j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      have hnatImpl : ∀ m : ℕ, w (m : L) ≤ 1 := fun m => hw.apply_natCast_le_one (by simp) (by simp)
      exact mul_le_mul (hLamEq_13 hw j) (factorialBound_23 w hnatImpl (by omega) hj)
          (inv_nonneg.mpr (w.nonneg _)) hc0
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  constructor
  · cases k with
    | zero =>
      rw [coeffEqRange_2 hdegAux h1, AbsoluteValue.map_neg]
      calc _ ≤ ∑ i ∈ Finset.range n, w (G.coeff (i + 1)) := w.sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, c * 3 ^ (n - 1) * B := Finset.sum_le_sum fun i _ => hpos i
        _ = ((n : ℝ) * 3 ^ (n - 1)) * B * c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundAux_427 n
    | succ j =>
      calc _ ≤ c * 3 ^ (n - 1) * B := hpos j
        _ = 3 ^ (n - 1) * B * c := by ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundAux_84 n
  · intro hw
    cases k with
    | zero =>
      rw [coeffEqRange_2 hdegAux h1, AbsoluteValue.map_neg, mul_comm]
      refine Finset.sum_induction _ (fun x => w x ≤ c * (w (n.factorial : L))⁻¹) ?_ ?_ ?_
      · exact fun a b ha hb => (hw a b).trans (max_le ha hb)
      · rw [map_zero]; positivity
      · exact fun i _ => injectivePos_2 hw i
    | succ j => rw [mul_comm]; exact injectivePos_2 hw j
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
namespace NumFieldAbsValCond_3
open UniformSpace
/-- 由toFun构造absoluteValueAux_2。 -/
def absoluteValueAux_2 {K L : Type*} [NormedField K] [Field L] [Algebra K L]
    (f : MulAlgebraNorm K L) : AbsoluteValue L ℝ :=
  { toFun := f
    map_mul' := map_mul f
    nonneg' := apply_nonneg f
    eq_zero' _ := map_eq_zero_iff_eq_zero f
  , add_le' := map_add_le_add f }
/-- 分情形证明IsNonarchimedean。 -/
theorem isNonarchimedeanAbsVal {L : Type*} [Field L] [DecidableEq L] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue L ℝ) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]
    by_cases hxy : x + y = 0
    · simp [hxy]
    · rw [AbsoluteValue.trivial_apply hxy]
      exact le_max_left _ _
/-- 分情形证明所需的L存在。 -/
theorem isNonarchimedeanEq_2 {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : ¬ w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  classical
  refine ⟨AlgebraicClosure F, inferInstance,
    (RingHom.charZero_iff (algebraMap F (AlgebraicClosure F)).injective).mp inferInstance,
        inferInstance,
    algebraMap F (AlgebraicClosure F), AbsoluteValue.trivial, isNonarchimedeanAbsVal, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · rw [AbsoluteValue.trivial_apply ((map_ne_zero _).mpr hz),
        AbsoluteValue.not_isNontrivial_apply hw hz]
/-- 用归纳法证明IsUltrametricDist。 -/
theorem isUltrametricDistCompletion {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) :
    IsUltrametricDist (UniformSpace.Completion (WithAbs w)) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    exact hw a.ofAbs b.ofAbs
/-- 由线性关系推出所需的L存在。 -/
theorem isNonarchimedeanEq {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w)
    (hnt : w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  have : IsUltrametricDist (UniformSpace.Completion (WithAbs w)) := isUltrametricDistCompletion w hw
  obtain ⟨x, hx⟩ := hnt.exists_abv_gt_one
  have hnorm : ‖((WithAbs.toAbs w x : WithAbs w) : (UniformSpace.Completion (WithAbs w)))‖ = w x := by
    rw [Completion.norm_coe, WithAbs.norm_toAbs_eq]
  let _ : NontriviallyNormedField (UniformSpace.Completion (WithAbs w)) := NontriviallyNormedField.ofNormNeOne
    ⟨_, norm_ne_zero_iff.mp (by rw [hnorm]; linarith), by rw [hnorm]; exact hx.ne'⟩
  let ι : F →+* AlgebraicClosure (UniformSpace.Completion (WithAbs w)) := (algebraMap (UniformSpace.Completion (WithAbs w)) _).comp
    (Completion.coeRingHom.comp (WithAbs.equiv w).symm.toRingHom)
  refine ⟨AlgebraicClosure (UniformSpace.Completion (WithAbs w)), inferInstance,
      (RingHom.charZero_iff ι.injective).mp inferInstance,
    inferInstance, ι, absoluteValueAux_2 (spectralMulAlgNorm (UniformSpace.Completion (WithAbs w)) _),
    isNonarchimedean_spectralNorm, fun z => ?_⟩
  change spectralNorm (UniformSpace.Completion (WithAbs w)) _ (algebraMap (UniformSpace.Completion (WithAbs w)) _ _) = w z
  rw [spectralNorm_extends]
  exact (Completion.norm_coe _).trans (WithAbs.norm_toAbs_eq w z)
end NumFieldAbsValCond_3
open NumFieldAbsValCond_3 in
/-- 分情形证明NumFieldAbsValCond_3。 -/
theorem isNontrivialAux : NumFieldAbsValCond_3 := by
  intro F _ _ w hw
  by_cases hnt : w.IsNontrivial
  · exact isNonarchimedeanEq w hw hnt
  · exact isNonarchimedeanEq_2 w hnt
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end

/- P.M43054 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.WittTaylorExpansion.ModelIdealCond_3 Arithmetic.V.WittTaylorExpansion.FiltrationWeightTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open APF.ResGeo (PFC)
section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
/-- 改写后证明wittVector_13恒等式。 -/
private theorem unitsEq_4 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    wittVector_13 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (wittVector_13 v u μ) := by
  simp only [wittVector_13, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]
/-- 整理多项式得乘积恒等式。 -/
private theorem mulEq_486 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    wittVector_13 (v * w) u μ = wittVector_13 v u μ * wittVector_13 w 1 μ := by
  simp only [wittVector_13, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring
/-- 化简后证明mvPolyAux_81恒等式。 -/
private theorem mvPolyEq_138 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.mvPolyAux_81 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.mvPolyAux_81 b D v u f) := by
  simp only [WittVectorData.mvPolyAux_81, WittVectorData.mvP4, unitsEq_4, map_mul, map_pow]
/-- 整理多项式得乘积恒等式。 -/
private theorem mvPolyEq_180 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mvPolyAux_81 b D (v * w) u f = 𝒞.mvPolyAux_81 b D v u f * 𝒞.mvPolyAux_81 b D w 1 f := by
  simp only [WittVectorData.mvPolyAux_81, WittVectorData.mvP4, mulEq_486, Pi.mul_apply]
  ring
/-- 整理多项式得和式恒等式。 -/
private theorem mvPolyEq_86 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mvPolyAux_81 b (D + D') v u f = 𝒞.mvPolyAux_81 b D v u f * v f.2 ^ D' := by
  simp only [WittVectorData.mvPolyAux_81, pow_add]
  ring
/-- 化简后证明elimEvalEq恒等式。 -/
private theorem unitsEq_6 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.elimEvalEq inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.elimEvalEq inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inl, WittVectorData.evalE2]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, unitsEq_4]
  · simp [WittVectorData.elimEvalEq]
  · simp [WittVectorData.elimEvalEq]
/-- 整理多项式得乘积恒等式。 -/
private theorem mulEq_479 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.elimEvalEq inv (v * w) u f i = 𝒞.elimEvalEq inv v u f i * 𝒞.elimEvalEq inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inl, WittVectorData.evalE2]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, mulEq_486]
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem elimInlEvalEq {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WVD.MulSubgroups S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WVD.AnalyticAtH Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    WVD.AnalyticAtH Ψ 0 m (𝒞.elimEvalEq inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [WittVectorData.elimEvalEq, Sum.elim_inl, WittVectorData.evalE2]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [wittVector_13] using hw μ.1
  · simpa [WittVectorData.elimEvalEq] using hw (inv f.2)
  · simpa [WittVectorData.elimEvalEq] using (hw g).mul (hw (inv f.2))
/-- 整理多项式得WVD.AnalyticAtH。 -/
private theorem mvPolyAux_411 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WVD.MulSubgroups S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WVD.AnalyticAtH Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WVD.AnalyticAtH Ψ 0 m (𝒞.mvPolyAux_81 b D w 1 f) := by
  simp only [WittVectorData.mvPolyAux_81, WittVectorData.mvP4, wittVector_13, Pi.one_apply, one_zpow, Finset.prod_const_one,
      Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).ofeqA (by ring)
end Classes
/-- 逐点定义SubfieldCarrier_4。 -/
private abbrev SubfieldCarrier_4 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Fin s => n
/-- 逐点定义SubfieldCarrier_3。 -/
private abbrev SubfieldCarrier_3 (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  psIdl (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n
section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}
/-- 逐点定义subfieldCarrier_8。 -/
private def subfieldCarrier_8 (ι : Type) (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) :
    Pt p Φ (SubfieldCarrier_3 p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)
variable (p Φ s n) in
/-- 逐点定义subfieldCarrier_7。 -/
private def subfieldCarrier_7 (ι : Type) : Pt p ι (SubfieldCarrier_3 p Φ ι s n) :=
  Pt.map C (aevalId p (fun _ : ι => n) (psIdl (PFC p) fun _ : Φ => n))
/-- 由整数约束推出WVD.AnalyticAtH。 -/
private theorem subfieldSubfieldCarrier (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 (N * idlEqP p 1 J)) (f : Φ) :
    WVD.AnalyticAtH (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1)
        (subfieldCarrier_8 ι ρ f) :=
  WVD.AnalyticAtH.ackMem.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact mvPolyMemAddSubgroup (hρ f j (by omega))
/-- 由整数约束推出WVD.AnalyticAtH。 -/
private theorem subfieldSubfieldCarrier_2 (hn : 0 < n) (N : ℝ) (i : ι) :
    WVD.AnalyticAtH (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1)
        (subfieldCarrier_7 p Φ s n ι i) :=
  fun j hj => by
    rw [subfieldCarrier_7, Pt.map, WittVector.map_coeff, DepVec.aevalIdL (by omega : j < n),
        one_mul]
    exact addSubgroupMembership_5 _
/-- 由整数约束推出属于addSubgroupLeRfl。 -/
private theorem subfieldSubmodDep (hn : 0 < n) (N : ℝ)
    {z : Pt p ι (SubfieldCarrier_3 p Φ ι s n)}
    (hz : ∀ i, WVD.AnalyticAtH (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : psIdl (PFC p) fun _ : ι => n} (hR : R ∈ smDep p _ (PFC p) 1 k) :
    ev (PFC p) _ z R ∈
      (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WVD.MulSubgroups.mvPLeSupp _ monotoneAux_15 algebraMapMembership_8 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (finsuppIff p hn a k).1 (depIffSupp.1 hR a ha)
    change Arithmetic.V.WittTaylorExpansion.FiltrationWeightTheory.depAux_2 p a ≤ _
    exact_mod_cast this
variable (p Φ n) in
/-- 由aevalTower构造subfieldAux_52。 -/
private def subfieldAux_52 : (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[PFC p] psIdl (PFC p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (PFC p) _) X
/-- 改写后证明subfieldAux_52恒等式。 -/
private theorem subfieldEqMonom (a : ProjH fun _ : Φ => n) (r : psIdl (PFC p) fun _ : Φ => n) :
    subfieldAux_52 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (PFC p) (psIdl (PFC p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl
/-- 用反证法证明属于smDep。 -/
private theorem subfieldMemSubmodDep_9 (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ smDep p _ (PFC p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < Arithmetic.V.WittTaylorExpansion.FiltrationWeightTheory.depAux_2 p a → H.coeff a = 0)) :
    subfieldAux_52 p Φ n H ∈ smDep p _ (PFC p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : idlEqP p 1 a ≤ k := by
    rw [finsuppIff p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : psIdl (PFC p) fun _ : Φ => n) ∈ smDep p _ (PFC p) 1 k := by
    rw [depIffSupp]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [subfieldEqMonom]
  exact mulDep (hH a).1 h1
variable (p s n) in
/-- 由subfieldAux_52构造coeffImpl。 -/
private def coeffImpl (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (J : ProjH fun _ : Fin s => n)
    (P : psIdl (PFC p) fun _ : Φ => n) : psIdl (PFC p) fun _ : Φ => n :=
  subfieldAux_52 p Φ n ((ev (PFC p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P).coeff J)
/-- 整理多项式得属于smDep。 -/
private theorem coeffMemMvPoly (hn : 0 < n) {N : ℕ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 (N * idlEqP p 1 J)) {t : ℕ}
    (J : ProjH fun _ : Fin s => n) (hJA : idlEqP p 1 J ≤ t) {k : ℕ} {P : psIdl (PFC p) fun _ : Φ => n}
    (hP : P ∈ smDep p _ (PFC p) 1 k) : coeffImpl p s n ρ J P ∈ smDep p _ (PFC p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := subfieldSubmodDep hn (N : ℝ)
    (fun f => ((subfieldSubfieldCarrier_2 (s := s) hn (N : ℝ) f).mul (subfieldSubfieldCarrier (ι := Φ) hn hρ f)).ofeqA
        (by ring)) hP
  refine subfieldMemSubmodDep_9 hn _ fun a => ⟨?_, (hW J a).2⟩
  exact depIffSupp.2 fun b hb => ((depIffSupp.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg N))
variable (p s n) in
/-- 用幂运算定义subfieldCarrier_6。 -/
private def subfieldCarrier_6 {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : ψ × Φ)
    (R : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n) :
    SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.mvPolyAux_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (PFC p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalEq inv
        (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R
/-- 整理多项式得属于addSubgroupLeRfl。 -/
private theorem subfieldCarrierMembership (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 (N * idlEqP p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ smDep p _ (PFC p) 1 k) :
    subfieldCarrier_6 p s n 𝒞 inv b E ρ f R ∈
      (addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := addSubgroupLeRfl (K := PFC p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, WVD.AnalyticAtH Ψ 0 (n - 1) (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g) := subfieldSubfieldCarrier hn hρ
  have hEq34 : (𝒞.mvPolyAux_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    powMembership_3 Ψ (by simpa using mvPolyAux_411 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have htRank := subfieldSubmodDep hn N (z := subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) *
    𝒞.elimEvalEq inv (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((subfieldSubfieldCarrier_2 hn N i).mul (elimInlEvalEq 𝒞 inv hw f i)).ofeqA (by ring)) hR
  unfold subfieldCarrier_6
  simpa only [zero_add] using Ψ.mul hEq34 htRank
end Universal
section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PFC p) S]
variable (n) in
/-- 逐点定义subfieldAux_64。 -/
private def subfieldAux_64 (v : Pt p Φ S) (y : Pt p ι S) :
    (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ι => n) →ₐ[PFC p] S :=
  aevalTower (ev (PFC p) _ v) fun x => (y x.1.1).coeff x.1.2
variable (s t) in
/-- 由Ideal.Quotient.mkₐ构造该量。 -/
private def subfieldCarrierSubfield (v : Pt p Φ S) (y : Pt p ι S) :
    (SubfieldCarrier_3 p Φ ι s n) →ₐ[PFC p] IdealCarrier p S s n t :=
  (Ideal.Quotient.mkₐ (PFC p) _).comp (mapAlgHom (subfieldAux_64 n v y))
/-- 由定义得Ideal.Quotient.mk恒等式。 -/
private theorem idealEq_27 (v : Pt p Φ S) (y : Pt p ι S)
    (P : SubfieldCarrier_3 p Φ ι s n) :
    subfieldCarrierSubfield s t v y P = Ideal.Quotient.mk (idealAux_13 p S s n t)
      (MvPolynomial.map (subfieldAux_64 n v y : (psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl
/-- 改写后证明MvPolynomial.map恒等式。 -/
private theorem mvPolyEqEval_12 (v : Pt p Φ S) (y : Pt p ι S) (P : SubfieldCarrier_4 p Φ s n) :
    subfieldCarrierSubfield s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (PFC p) _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t))
          (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) P := by
  have h : (subfieldCarrierSubfield (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (PFC p) _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t))
          (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, subfieldAux_64,
          aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
      exact (sfE (IsScalarTower.toAlgHom (PFC p) S (IdealCarrier p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
          idealCarrier, Pt.map,
        WittVector.map_coeff, DepVec.aevalIdEqZero]
  exact DFunLike.congr_fun h P
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEqIdealCarrier (v : Pt p Φ S) (y : Pt p ι S)
    (ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)) (f : Φ) :
    WittVector.map (subfieldCarrierSubfield s t v y).toRingHom (subfieldCarrier_8 ι ρ f) =
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) f := by
  rw [subfieldCarrier_8, map_add, map_one, wittVectorEval_2]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact mvPolyEqEval_12 v y _
/-- 改写后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_72 (v : Pt p Φ S) (y : Pt p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (subfieldCarrierSubfield s t v y).toRingHom
        (subfieldCarrier_7 p Φ s n ι i)) =
      WittVector.truncate n (wittVectorIdealCarrier p S s n t (y i)) := by
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittVectorIdealCarrier, WittVector.map_coeff, subfieldCarrier_7, Pt.map,
      WittVector.map_coeff,
    DepVec.aevalIdL (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    subfieldCarrierSubfield, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, subfieldAux_64,
        aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
  rfl
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEq_5 {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    {v' : Pt p Φ (IdealCarrier p S s n t)}
    (hv' : ∀ g, rowAux n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g))
    (P : psIdl (PFC p) fun _ : Φ => n) :
    ev (PFC p) _ v' P = subfieldCarrierSubfield s t v v
        (ev (PFC p) _ (subfieldCarrier_7 p Φ s n Φ * subfieldCarrier_8 Φ ρ) P) := by
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun g => ?_) P
  rw [DepVec.wittIffCoeff.2 (hv' g)]
  simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [wittVectorEq_72, wittVectorEqIdealCarrier]
/-- 化简后证明subfieldAux_64恒等式。 -/
private theorem subfieldEq_6 (v : Pt p Φ S)
    (H : psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : Φ => n) :
    subfieldAux_64 n v v H = ev (PFC p) _ v (subfieldAux_52 p Φ n H) := by
  have h : subfieldAux_64 n v v = (ev (PFC p) _ v).comp (subfieldAux_52 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldAux_64, subfieldAux_52, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, subfieldAux_64, subfieldAux_52, aevalTower_X, depEqCoeff]
  exact DFunLike.congr_fun h H
/-- 逐点验证mvPolyAux_81恒等式。 -/
private theorem mvPolyEqAlgebraMap_9 (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : Pt p Φ (SubfieldCarrier_4 p Φ s n)} (v : Pt p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : Pt p Φ (IdealCarrier p S s n t)}
    (hv' : ∀ g, rowAux n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g))
    (f : ψ × Φ) (R : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n) :
    mvPolyIteratedPreimage (𝒞.mvPolyAux_81 b E v'
        (fun j => Units.map (wittVectorIdealCarrier p S s n t :
            WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) f) R
        (𝒞.elimEvalEq inv v'
          (fun j => Units.map (wittVectorIdealCarrier p S s n t :
              WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) f) =
      algebraMap S (IdealCarrier p S s n t) ((𝒞.mvPolyAux_81 b E v u f).coeff 0 ^ p ^ (n - 1)) *
        subfieldCarrierSubfield s t v (𝒞.elimEvalEq inv v u f) (subfieldCarrier_6 p s n 𝒞 inv b E ρ f R) := by
  set Ψ := subfieldCarrierSubfield s t v (𝒞.elimEvalEq inv v u f) with hΨ
  set w := wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) with starAux_8
  set u' := fun j =>
    Units.map (wittVectorIdealCarrier p S s n t : WittVector p S →* WittVector p (IdealCarrier p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => wittVectorEqIdealCarrier v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (SubfieldCarrier_3 p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (IdealCarrier p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.mvPolyAux_81 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.mvPolyAux_81 b E v u f).coeff 0) *
        Ψ ((𝒞.mvPolyAux_81 b E (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.mvPolyAux_81 b E v' u' f).coeff 0 =
        (𝒞.mvPolyAux_81 b E ((fun g => wittVectorIdealCarrier p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← mvPolyEq_138, ← mvPolyEq_138]
      refine congrArg (fun x => 𝒞.mvPolyAux_81 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, mvPolyEq_180, WittVector.mul_coeff_zero, hu', mvPolyEq_138, wittVectorIdealCarrier, WittVector.map_coeff,
        ← hw, ← h1,
      mvPolyEq_138, WittVector.map_coeff]
    rfl
  have he : ev (PFC p) _ (𝒞.elimEvalEq inv v' u' f) R =
      Ψ (ev (PFC p) _ (subfieldCarrier_7 p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimEvalEq inv
          (subfieldCarrier_8 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [sfE]
    refine DFunLike.congr_fun (evalId5L fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.elimEvalEq inv v' u' f i) =
        WittVector.truncate n (𝒞.elimEvalEq inv
            ((fun g => wittVectorIdealCarrier p S s n t (v g)) * w) u' f i) := by
      rw [← unitsEq_6, ← unitsEq_6]
      refine congrArg (fun x => 𝒞.elimEvalEq inv x _ f i) (funext fun g => ?_)
      exact DepVec.wittIffCoeff.2 (hv' g)
    rw [e1, mulEq_479, map_mul, hu', unitsEq_6]
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [wittVectorEq_72]
    congr 1
    all_goals first | rfl | rw [unitsEq_6] | rw [← hw, ← h1, unitsEq_6]
  rw [mvPolyIteratedPreimage, hg, he, subfieldCarrier_6, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc
section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}
variable (p n) in
/-- 逐点定义subfieldAux_81。 -/
private def subfieldAux_81 (ζ : Type) : psIdl (PFC p) (fun _ : Option Φ => n) →ₐ[PFC p] psIdl (PFC p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (PFC p) _ fun o => aevalId p (fun _ : ζ ⊕ Option Φ => n) (PFC p) (Sum.inr o)
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEq_12 {ζ S : Type} [CommRing S] [Algebra (PFC p) S] (z : Pt p (ζ ⊕ Option Φ) S)
    (X : psIdl (PFC p) fun _ : Option Φ => n) :
    ev (PFC p) _ z (subfieldAux_81 p n ζ X) = ev (PFC p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (PFC p) _ z).comp (subfieldAux_81 p n ζ) = ev (PFC p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, subfieldAux_81, depEqCoeff]
    rw [DepVec.aevalIdL (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X
/-- 改写后证明属于smDep。 -/
private theorem subfieldMemSubmodDep_8 {ζ : Type} (hn : 0 < n) {X : psIdl (PFC p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ smDep p _ (PFC p) 1 c) : subfieldAux_81 p n ζ X ∈ smDep p _ (PFC p) 1 c := by
  have h : aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : ζ ⊕ Option Φ => n) (PFC p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WVD.mvP14 (PFC p) fun v : inrE (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ a)
      (fun v : inrE (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [DepVec.aevalIdL v.2]
      exact WVD.mvPMem2 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (finsuppIff p hn a c).1 (depIffSupp.1 hX a ha))
  have e : subfieldAux_81 p n ζ X = aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : ζ ⊕ Option Φ => n) (PFC p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, depIffSupp]
  intro b hb
  rw [finsuppIff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)
/-- 用反证法证明所需的R'存在。 -/
private theorem wittVectorEqCoeff_16 [Finite Φ] (clear : PrimeCharPCond_8) (hn : 0 < n) {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : WittVectorData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : psIdl (psIdl (PFC p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ smDep p _ (PFC p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < Arithmetic.V.WittTaylorExpansion.FiltrationWeightTheory.depAux_2 p a → H.coeff a = 0)) :
    ∃ R' : psIdl (PFC p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ smDep p _ (PFC p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (v : Pt p Φ S) (u : η → (WittVector p S)ˣ),
        ev (PFC p) _ (𝒞.elimEvalEq inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          subfieldAux_64 n v (𝒞.elimEvalEq inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : psIdl (PFC p) fun _ : Φ => n) (hh : h ∈ smDep p _ (PFC p) 1 c) =>
      clear p (PFC p) Φ n c h hn hh
  choose unpairPair hDegLeMul hSubalgebraEnd using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * subfieldAux_81 p n ζ (unpairPair (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : idlEqP p 1 a ≤ k := by
      rw [finsuppIff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n) ∈ smDep p _ (PFC p) 1 k := by
      rw [depIffSupp]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := subfieldMemSubmodDep_8 (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (depIffSupp.2 fun b hb => le_of_eq (depIffSupp2.1 (hDegLeMul (H.coeff a) (hH a).1) b hb))
    simpa using mulDep h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : ProjH fun _ : ζ ⊕ Option Φ => n) (r : psIdl (PFC p) fun _ : Φ => n),
        subfieldAux_64 n v (𝒞.elimEvalEq inv v u f) (monomial a r) =
          ev (PFC p) _ v r * ev (PFC p) _ (𝒞.elimEvalEq inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (PFC p) (fun _ : Φ => n) v).toRingHom
          (fun x : inrE (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.elimEvalEq inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.elimEvalEq inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, subfieldEq_12, e, hSubalgebraEnd _ _ S (v (inv f.2)) v, hm]
    ring
end Clear
/-- 由整数约束推出乘积的上界。 -/
private theorem unifLeCard {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (hcastAux y))
  have hidAux : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le hidAux 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := hitAux _
section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PFC p) S]
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEqAeval (T : Pt p (Fin s) S) (N : psIdl (PFC p) fun _ : Fin s => n) :
    ev (PFC p) _ ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) N =
      Ideal.Quotient.mk _ (ev (PFC p) _ (Pt.map C T + aevalId p _ S) N) := by
  have e : (fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t =
      Pt.map (Ideal.Quotient.mkₐ (PFC p) (idealAux_13 p S s n t) :
        (psIdl S fun _ : Fin s => n) →+* IdealCarrier p S s n t) (Pt.map C T + aevalId p _ S) := by
    rw [Pt.add41]
    congr 1
  rw [e, ← sfE, Ideal.Quotient.mkₐ_eq_mk]
/-- 改写后证明系数恒等式。 -/
private theorem subfieldEq_17 (T : Pt p (Fin s) S) (N : psIdl (PFC p) fun _ : Fin s => n)
    (J : ProjH fun _ : Fin s => n) :
    (ev (PFC p) _ (Pt.map C T + aevalId p _ S) N).coeff J = ev (PFC p) _ T (D p _ J N) := by
  classical
  rw [eval10 (Pt.map C T) (aevalId p _ S) N (s := insert J (isRelBind p _ (PFC p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [depEqMvPoly, map_monomial, map_one, depEq_5, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [depEqMvPoly, map_monomial, map_one, depEq_5, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift
/-- 用外延性验证WittVectorCond_4。 -/
theorem clearHstep : WittVectorCond_4 := by
  intro clear a G G' hstepA wittVector_9 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨elimPos, hcomp, hbdAux⟩ := hvalid
  obtain ⟨N, hMulBound_25, hN⟩ := wittVector_9 γ Φ Unit s 𝓜 I g elimPos hcomp hbdAux
  refine ⟨n * N * t, unifLeCard hstepA hMulBound_25, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, hdefAux⟩ := hN p (PFC p) n (t + 1) c hn hc
  have hLamBd4 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ (PFC p) 1 ((N : ℝ) * idlEqP p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have hSubfieldWittVector_2 : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v → ∃ (carrierA : WittVector p (IdealCarrier p S s n t))
        (v' : Pt p Φ (IdealCarrier p S s n t)),
        IsPointWittVectorCond 𝓜 p c ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) carrierA v' ∧
        ∀ g, rowAux n (v' g) (wittVectorIdealCarrier p S s n t (v g) *
          wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) g) := by
    intro S _ _ T Θ v hptAux
    have hc' : ∀ g, wittVectorIdealCarrier p S s n t (WittVector.map (algebraMap (PFC p) S) (c g)) =
        WittVector.map (algebraMap (PFC p) (IdealCarrier p S s n t)) (c g) := fun g => by
      ext j
      simp only [wittVectorIdealCarrier, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (PFC p) S (IdealCarrier p S s n t) _).symm
    have hWiEq := isPointGt 𝓜 (wittVectorIdealCarrier p S s n t) hptAux
    simp only [hc'] at hWiEq
    have hValEqValUnit : ∀ J' : ProjH fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ idlEqP p 1 J' →
        ev (PFC p) _ (idealCarrier p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [idealCarrierEqIdeal, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact hdefAux (IdealCarrier p S s n t) (fun i => wittVectorIdealCarrier p S s n t (T i))
      (idealCarrier p S s n t) (wittVectorIdealCarrier p S s n t Θ) (fun f => wittVectorIdealCarrier p S s n t (v f)) hWiEq hValEqValUnit
  refine ⟨fun J P => coeffImpl p s n ρ J P, fun J hJA => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := coeffMemMvPoly hn hLamBd4 J hJA hP
    refine depIffSupp.2 fun b hb => ((depIffSupp.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, hSubalgebraEndMembership⟩ := hP f
    have hY := subfieldCarrierMembership (s := s) hn hLamBd4 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        smDep p _ (PFC p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < Arithmetic.V.WittTaylorExpansion.FiltrationWeightTheory.depAux_2 p a →
          ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨depIffSupp.2 fun b hb => ((depIffSupp.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', hUnivEq_3, hClear_2⟩ := wittVectorEqCoeff_16 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at hUnivEq_3, ?_⟩
    intro S _ _ T Θ v u hptAux
    obtain ⟨carrierA, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptAux
    have hform := hSubalgebraEndMembership (IdealCarrier p S s n t) _ carrierA v'
      (fun j => Units.map (wittVectorIdealCarrier p S s n t :
          WittVector p S →* WittVector p (IdealCarrier p S s n t)) (u j)) hpt'
    rw [subfieldEq_5 v hv', mvPolyEqAlgebraMap_9 hn 𝒞 𝓜.inv b E v u hv' f R, idealEq_27,
      idealEq_27, ← idealEqAlgebraMap, ← map_mul] at hform
    have hcoeff := coeffEq_18 hform hJA
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        subfieldEq_6] at hcoeff
    have hh := (elimPos (WittVector p S) _ T Θ v (wittVectorGt _ hc) hptAux.1 hptAux.2.1 hptAux.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have hpowA : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (PFC p) _ v (subfieldAux_52 p Φ n _) = _
    rw [hcoeff, mvPolyIteratedPreimage, hClear_2 S v u, mvPolyEq_86, WittVector.mul_coeff_zero, hpowA]
    linear_combination (-((𝒞.mvPolyAux_81 b E v u f).coeff 0 ^ p ^ (n - 1) *
      subfieldAux_64 n v (𝒞.elimEvalEq 𝓜.inv v u f)
          ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro submodAux_35 P P' hprodA S _ _ T Θ v hptAux
    obtain ⟨carrierA, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptAux
    have h := hprodA _ _ carrierA v' hpt'
    rw [subfieldEq_5 v hv', subfieldEq_5 v hv', ← map_mul, wittVectorEqAeval, idealEq_27] at h
    have hcoeff := coeffEq_18 h hJA
    rw [subfieldEq_17, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, subfieldEq_6, subfieldEq_6]
    rfl
end Arithmetic.V.SubIffFam
end
end
end

/- P.M10128 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
  Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section PairComm
variable {σ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def supportCoeff_2 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, supportCoeff (q.coeff k)
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff_3 {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : supportCoeff_2 q = ∑ k ∈ t, supportCoeff (q.coeff k) := by
  unfold supportCoeff_2
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, supportCoeffEqZero]
/-- 分情形证明系数的上界。 -/
private theorem supportCoeffBound_15 (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    supportCoeff (q.coeff k) ≤ supportCoeff_2 q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => supportCoeff (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, supportCoeffEqZero]
    exact Nat.zero_le _
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_6 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (p + q) ≤ supportCoeff_2 p + supportCoeff_2 q := by
  classical
  rw [supportCoeffEqCoeff_3 (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    supportCoeffEqCoeff_3 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    supportCoeffEqCoeff_3 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact supportCoeffBound_3 _ _
/-- 用归纳法证明和式的上界。 -/
private theorem supportCoeffBound_4 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, supportCoeff_2 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 改写后证明supportCoeff_2的上界。 -/
private theorem supportCoeffLeNatAbs_2 (n : ℕ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (Polynomial.monomial n P) ≤ supportCoeff P := by
  classical
  rw [supportCoeffEqCoeff_3 (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]
/-- 逐步推得乘积的上界。 -/
private theorem supportCoeffBound_8 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (p * q) ≤ supportCoeff_2 p * supportCoeff_2 q := by
  calc supportCoeff_2 (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, supportCoeff (p.coeff i) * supportCoeff (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (supportCoeffLeNatAbs_2 _ _).trans (supportCoeffBound_2 _ _)
    _ = supportCoeff_2 p * supportCoeff_2 q := by unfold supportCoeff_2; rw [Finset.sum_mul_sum]
/-- 要求q.natDegree的上界。 -/
private def Sized (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ supportCoeff_2 q ≤ 2 ^ w
/-- 由h.1.trans推出Sized。 -/
private theorem Sized.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : Sized d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩
/-- 改写后证明Sized。 -/
private theorem Sized.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w p)
    (h' : Sized d' t' w' q) : Sized (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (supportCoeffBound_8 p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)
/-- 改写后证明Sized。 -/
private theorem sizedPoly {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : supportCoeff P ≤
    2 ^ w) :
    Sized 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (supportCoeffLeNatAbs_2 0 P).trans hw
/-- 用归纳法证明Sized。 -/
private theorem Sized.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t w q) (n :
    ℕ) :
    Sized (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using sizedPoly (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [supportCoeffEqOne]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge
/-- 逐步推得Sized。 -/
private theorem sizedAux_10 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBddDegreeCond g
    q) :
    Sized g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc supportCoeff_2 q = ∑ k ∈ Finset.range (g + 1), supportCoeff (q.coeff k) :=
        supportCoeffEqCoeff_3 fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]
/-- 由h.1.trans推出该结论。 -/
private theorem Sized.powLePowRightTwoPos_2 {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : NatDegreeBddDegreeCond B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((supportCoeffBound_15 q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩
/-- 改写后证明supportCoeff的上界。 -/
private theorem supportCoeffBound_9 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    supportCoeff (rename f P) ≤ supportCoeff P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, supportCoeffLeNatAbs]
/-- 改写后证明Sized。 -/
private theorem Sized.sizedRename {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : Sized d t w q) : Sized d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [supportCoeffEqCoeff_3 (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact supportCoeffBound_9 _ _
/-- 改写后证明supportCoeff为一。 -/
private theorem supportCoeffEqOne_2 (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, supportCoeffLeNatAbs]
  rfl
end PairComm
section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}
/-- 取elimInr_28为Sum.map id Sum.inl。 -/
private def elimInr_28 (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl
/-- 由q.map构造mvPolyAux_162。 -/
private def mvPolyAux_162 (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (elimInr_28 η)).toRingHom
/-- 以乘积定义mvPolyAux_432。 -/
private def mvPolyAux_432 (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j
/-- 逐点定义mvPolyAux_387。 -/
private def mvPolyAux_387 (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (elimInr_28 η) dl ^ (g + 2) * mvPolyAux_432 (fun _ => g * g + g + 1)
/-- 逐点定义polynomialMvPoly_4。 -/
private def polynomialMvPoly_4 (𝓜 : BinGauss γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  mvPolyAux_162 η (𝓜.el φ₁) ^ a₁ * mvPolyAux_162 η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (elimInr_28 η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      mvPolyAux_432 fun j => (k j + (g * g + g + 1 : ℕ)).toNat)
/-- 逐点定义mvPolyElim。 -/
private def mvPolyElim (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (b D g : ℕ) :
    UniformlyEncardCond γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := mvPolyAux_387 η 𝓜.dl g
  W := mvPolyAux_162 η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (polynomialMvPoly_4 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => polynomialMvPoly_4 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := polynomialMvPoly_4 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _
section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)
omit [Fintype η] in
/-- 逐点验证derivationAux_2恒等式。 -/
private theorem derivationEq_41 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationAux_2 c x (rename (elimInr_28 η) P) = derivationAux_2 c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ elimInr_28 η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [derivationAux_2, coe_eval₂Hom, eval₂_rename, h]
omit [Fintype η] in
/-- 用外延性验证evalDerivation恒等式。 -/
private theorem evalDerivationEq (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation c x Θ (mvPolyAux_162 η q) = evalDerivation c (fun l => x (.inl l)) Θ q := by
  unfold evalDerivation mvPolyAux_162
  rw [Polynomial.eval₂_map, show (derivationAux_2 c x).comp (rename (elimInr_28 η)).toRingHom =
    derivationAux_2 c (fun l => x (.inl l)) from RingHom.ext fun P => derivationEq_41 c x P]
/-- 化简后证明derivationAux_2恒等式。 -/
private theorem derivationEqInr (k : η → ℕ) : derivationAux_2 c x (mvPolyAux_432 k) = ∏ j, x (.inr j) ^ k j := by
  simp only [mvPolyAux_432, map_prod, map_pow, derivationAux_2, eval₂Hom_X', Sum.elim_inr]
/-- 改写后证明derivationAux_2恒等式。 -/
private theorem derivationEq_39 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    derivationAux_2 c x (mvPolyAux_387 η dl g) =
      derivationAux_2 c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [mvPolyAux_387, map_mul, map_pow, derivationEq_41, derivationEqInr]
omit [Fintype η] in
/-- 由eval₂_mul推出乘积恒等式。 -/
private theorem mulEq_228 (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    evalDerivation c x Θ (p * q) = evalDerivation c x Θ p * evalDerivation c x Θ q := Polynomial.eval₂_mul _ _
omit [Fintype η] in
/-- 由eval₂_pow推出幂恒等式。 -/
private theorem powEq_116 (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    evalDerivation c x Θ (p ^ n) = evalDerivation c x Θ p ^ n := Polynomial.eval₂_pow _ _ _
omit [Fintype η] in
/-- 由eval₂_C推出evalDerivation恒等式。 -/
private theorem evalDerivationEqDerivation_2 (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    evalDerivation c x Θ (Polynomial.C P) = derivationAux_2 c x P := Polynomial.eval₂_C _ _
variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx
omit [Fintype η] in
/-- 改写后证明幂恒等式。 -/
private theorem inrEq_13 {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]
/-- 由整数约束推出evalDerivation恒等式。 -/
private theorem derivationEq_18 (𝓜 : BinGauss γ s Φ Unit) (g : ℕ)
    (hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f = evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) : S)) := by
  have hprodA : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (inrEq_13 x u hx k hk j).symm
  have hK : derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ a₁ * derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [polynomialMvPoly_4, mulEq_228, mulEq_228, powEq_116, powEq_116, evalDerivationEqDerivation_2, evalDerivationEq,
    evalDerivationEq, map_mul, map_pow, derivationEq_41, derivationEqInr, derivationEq_39, ←
        hvAux, ← hvAux,
    hprodA, hK]
  ring
variable [Fintype ψ] [Fintype ζ]
/-- 由整数约束推出evalDerivation恒等式。 -/
private theorem evalDerivationEqDerivation_3 (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.CardAbs g)
    (algebraMapAux_157 : b + D ≤ g)
    (hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f = evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    evalDerivation c x Θ ((mvPolyElim 𝓜 𝒞 b D g).β f) =
      derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) * 𝒞.mvPolyAux_81 b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have hpowA : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) hk]
  unfold WittVectorData.mvPolyAux_81 WittVectorData.mvP4 wittVector_13
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hpowA]
  ring
/-- 由整数约束推出evalDerivation恒等式。 -/
private theorem evalDerivationEqDerivation_4 (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.CardAbs g)
    (hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f = evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    evalDerivation c x Θ ((mvPolyElim 𝓜 𝒞 b D g).z f i) =
      derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) * 𝒞.elimEvalEq 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change evalDerivation c x Θ ((𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.evalE2 v u
      f.1 i
    unfold WittVectorData.evalE2
    cases hz : 𝒞.z f.1 i with
    | none => simp [evalDerivation]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) hk, wittVector_13]
      ring
  · cases o with
    | none =>
      change evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv f.2))
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) h0]
      simp
end Values
end Construction
section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}
omit [Fintype γ] [Fintype Φ] in
/-- 改写后证明mvPolyAux_432的上界。 -/
private theorem mvPolyAux_405 (k : η → ℕ) :
    (mvPolyAux_432 (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))
omit [Fintype γ] [Fintype Φ] in
/-- 改写后证明supportCoeff至多为一。 -/
private theorem supportCoeffMvPoly (k : η → ℕ) : supportCoeff (mvPolyAux_432 (γ := γ) (s := s) k) ≤ 1 :=
  (supportCoeffBound_5 _ _).trans ((Finset.prod_le_prod fun j _ =>
    (supportCoeffBound_7 _ _).trans (by rw [supportCoeffEqOne_2, one_pow])).trans (by rw [Finset.prod_const_one]))
/-- 逐步推得幂的上界。 -/
private theorem renameLeSupportCoeff (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (elimInr_28 η) 𝓜.dl ^ r * mvPolyAux_432 k).totalDegree ≤ r * g + ∑ j, k j ∧
      supportCoeff (rename (elimInr_28 η) 𝓜.dl ^ r * mvPolyAux_432 k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans constructionAux.2.1.1))) (mvPolyAux_405
        k)), ?_⟩
  calc _ ≤ supportCoeff (rename (elimInr_28 η) 𝓜.dl ^ r) * supportCoeff (mvPolyAux_432 (γ := γ) (s := s) k) :=
      supportCoeffBound_2 _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((supportCoeffBound_7 _ _).trans
        (Nat.pow_le_pow_left ((supportCoeffBound_9 _ _).trans constructionAux.2.1.2) r)) (supportCoeffMvPoly k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]
/-- 由hOneEq_13推出Sized。 -/
private theorem sizedToNat (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Sized (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hOneEq_13 : ∀ f, Sized g g (2 * g) (mvPolyAux_162 η (𝓜.el f)) := fun f =>
    (sizedAux_10 (constructionAux.2.2.2.1 f)).sizedRename _
  have hC := renameLeSupportCoeff 𝓜 constructionAux (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((hOneEq_13 φ₁).pow a₁).mul ((hOneEq_13 φ₂).pow a₂)).mul (sizedPoly hC.1 hC.2)
/-- 由多项式不等式推出polynomialMvPoly_4。 -/
private theorem toNatSumLeSum (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    NatDegreeBddDegreeCond (8 * (g + 2) ^ 3) (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (sizedToNat 𝓜 constructionAux φ₁ a₁ φ₂ a₂ k).powLePowRightTwoPos_2 ?_ ?_ ?_ <;> omega
/-- 由多项式不等式推出BddDegA。 -/
private theorem boundedDegreeMvPoly_31 (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜)
    (hη : Fintype.card η ≤ g) : BddDegA (8 * (g + 2) ^ 3) (mvPolyAux_387 η 𝓜.dl g) := by
  have h := renameLeSupportCoeff (η := η) 𝓜 constructionAux (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩
end Bounds
/-- 由h.1.trans推出该结论。 -/
private theorem boundedDegree_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    NatDegreeBddDegreeCond a q)
    (hab : a ≤ b) : NatDegreeBddDegreeCond b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩
/-- 用归纳法证明幂的上界。 -/
private theorem sqrtLeExp {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, hcastAux⟩, hiterImpl⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold arithmeticAux; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (hcastAux y)
  have hitAux : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hself _)
  have h8Aux : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have h6Aux : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ h8Aux
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) h6Aux
    _ ≤ arithmeticAux a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := hcastAux g
    _ ≤ G (G^[8] g) := hmono (hitAux 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hiterImpl g
/-- 逐点验证ModelPrimeCond。 -/
theorem hstepCard : IntermediateFieldSubmodMatrixData ModelPrimeCond := by
  intro a G G' hstepA γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g constructionAux h𝒞 algebraMapAux_157
  have hN := sqrtLeExp hstepA g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨mvPolyElim 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := boundedDegreeMvPoly_31 𝓜 constructionAux hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((sizedAux_10 constructionAux.2.2.1).sizedRename _).powLePowRightTwoPos_2 (by omega) (by omega) hg
  · refine boundedDegree_7 ?_ hN
    rcases i with i | _ | φ
    · change NatDegreeBddDegreeCond _ ((𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => by simp
    · exact toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => by simp
  · refine boundedDegree_7 (toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) = 0
      rw [derivationEq_39, h0, zero_pow (by omega), zero_mul]
    have hW' : evalDerivation c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (evalDerivationEq c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el f) /
      derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change evalDerivation c x Θ (Polynomial.derivative (mvPolyAux_162 η 𝓜.W)) ≠ 0
    rw [mvPolyAux_162, Polynomial.derivative_map, ← mvPolyAux_162, evalDerivationEq]
    exact h1.ne_zero
  · intro p _ n e c hfam
    obtain ⟨m, A, P, h, hh, hdegAux, setAux_2, hsum⟩ := hfam
    choose R hR hRP using fun i => (setAux_2 i).2
    refine ⟨m, A, R, h, hh, hdegAux, fun i => ⟨(setAux_2 i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    have hValEqOne : IsUnit (derivationAux_2 c' x (mvPolyAux_387 η 𝓜.dl g)) := WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have hIsUnitEq := hValEqOne
    rw [derivationEq_39] at hIsUnitEq
    have hdl : IsUnit (derivationAux_2 c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) hIsUnitEq
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) hIsUnitEq
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : Pt p Φ S := fun f => ↑hdl.unit⁻¹ * evalDerivation c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have hvAux : ∀ f, derivationAux_2 c' (fun l => x (.inl l)) 𝓜.dl * v f =
        evalDerivation c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have hptAux : IsPointWittVectorCond 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (evalDerivationEq c' x Θ 𝓜.W).symm.trans hW, hvAux⟩
    refine ⟨fun i => ev (PFC p) _ v (P i), fun i f => ?_, hsum S _ Θ v hptAux⟩
    change ev (PFC p) _ v (P i) = _
    rw [hRP i f S _ Θ v u hptAux]
    have hAevalEqMultiset : β f = 𝒞.mvPolyAux_81 b D v u f :=
      hValEqOne.mul_left_cancel ((hβ f).trans (evalDerivationEqDerivation_3 c' x u hx Θ v 𝓜 𝒞 h𝒞 algebraMapAux_157 hvAux f))
    have hAlgIndependentGt : ∀ i, Z f i = 𝒞.elimEvalEq 𝓜.inv v u f i := fun i => by
      have h1 : derivationAux_2 c' x (mvPolyAux_387 η 𝓜.dl g) * Z f i = evalDerivation c' x Θ ((mvPolyElim 𝓜 𝒞 b D
          g).z f i) :=
        hZImpl f i
      rw [evalDerivationEqDerivation_4 c' x u hx Θ v 𝓜 𝒞 h𝒞 hvAux f i] at h1
      exact hValEqOne.mul_left_cancel h1
    have hSubsetEq : Z f = 𝒞.elimEvalEq 𝓜.inv v u f := funext hAlgIndependentGt
    rw [hAevalEqMultiset, hSubsetEq]
  · intro F _ c t ϑ v u hP x
    have hdl : derivationAux_2 c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f =
        evalDerivation c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) ≠ 0 := by
      rw [derivationEq_39]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (evalDerivationEq c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [evalDerivationEqDerivation_4 c x u hx ϑ v 𝓜 𝒞 h𝒞 hvAux f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [evalDerivationEqDerivation_3 c x u hx ϑ v 𝓜 𝒞 h𝒞 algebraMapAux_157 hvAux f]
      exact mul_div_cancel_left₀ _ hD0
end Arithmetic.V.SubIffFam
end
end
end

/- P.M37724 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
  Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
/-- 用反证法证明所需的ρ存在。 -/
private theorem monomialEqWittVector (hfix : PrimeMvPolyCond) (hlift : PolyMonicCond_2)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : AevalCondIsUnitCond 𝓜 I) (hC : AevalCondIsUnitCond_2 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : AevalCond_2 I c) :
    ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (univSup_7 𝓜 * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
        (v : Pt p Φ A), IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧
          ∀ f, rowAux n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, ringHomEqMatrix, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set hDifferentiableAtEqBy := dep4 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have hNatDegreeLeG : Monotone hDifferentiableAtEqBy.F := WVD.monotoneMvP _
  set v₀ : Pt p Φ (MatCoeffCarrier K (m + 1) Φ) := aevalId p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (MatCoeffCarrier K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (MatCoeffCarrier K (m + 1) Φ)) (c g) with wittVectorAlgebraMap_4
  have hv₀ : ∀ f, v₀ f ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun f =>
    (depMem3 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).ofeqA
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun g =>
    monotoneWittVector_2 hNatDegreeLeG m zero_le_one (WVD.AnalyticAtH.coeffEqSupp (S := MatCoeffCarrier K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun i => hv₀ _
  have cardAux_129 : v₀ fa - v₀ fa' ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hcoefA : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ)),
      N ∈ (mvPolyAux_29 (wittVector_33 hDifferentiableAtEqBy m) (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) →
        ∀ a, WVD.AnalyticAtH hDifferentiableAtEqBy (maxSupportSup 𝓜) m (N.coeff a) := fun N hN a => by
    have := (mvPolyIffCoeff _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolyAux_144 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ ringHomEqMatrix)) hNatDegreeLeG
    (fun _ => hcoefA _ (mvPolyMembership_11 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ cardAux_129
      (hv₀ ringHomEqMatrix)))
    (fun _ a ha => mvPolyMembership_10 𝓜 _ _ _ _ a ha)
  obtain ⟨η', existsCongr⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolyAux_152 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) hNatDegreeLeG
    (fun _ => hcoefA _ (mvPolyMembership_9 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => mvPolyMembership_8 𝓜 _ _ _ a ha)
  set isUnitAux_125 := aevalId p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) with aevalEq_911
  set toAffinePoint_15 : WittVector p (MatCoeffCarrier K (m + 1) Φ) →+*
      WittVector p (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with hWittVectorEqToRingHom
  set ρ : Pt p Φ (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => matZMod 𝓜 (toAffinePoint_15 ∘ c₀)
    (fun i => toAffinePoint_15 (v₀ (𝓜.fr 𝓜.root i))) (toAffinePoint_15 (v₀ fa - v₀ fa')) (toAffinePoint_15 (v₀ fb)) (toAffinePoint_15 ∘ v₀) isUnitAux_125
    (η ()) (η' ()) f
    with faAux_2
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := mvPolyAux_29 hDifferentiableAtEqBy (Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p : inrE (fun _ : Fin s => m + 1) → ℕ) (2 * (maxSupportSup 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := monotoneMvPoly_2 hNatDegreeLeG _ _
    have hC' : ∀ {w γ'}, w ∈ (wittVector_33 hDifferentiableAtEqBy m).F γ' → toAffinePoint_15 w ∈ (wittVector_33 Ψ m).F γ' := fun hw j hj => by
      change (toAffinePoint_15 _).coeff j ∈ Ψ.F _
      rw [hWittVectorEqToRingHom, WittVector.map_coeff]; exact mvPolyMembership_4 _ _ (hw j hj)
    have hWittVectorEq_6 : ∀ i, isUnitAux_125 i ∈ (wittVector_33 Ψ m).F 0 := fun i j hj => by
      have h : (isUnitAux_125 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [aevalEq_911, aevalId, hj]
      change (isUnitAux_125 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact mvPolyMembership_3 hNatDegreeLeG _ (by positivity) _
    have hFaAux_2 : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ hDifferentiableAtEqBy.F (2 * (maxSupportSup 𝓜 : ℤ) * ∑ k, (domDeg p J k : ℤ))) →
          ζ () ∈ (wittVector_33 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (domDeg p J k : ℤ)) = (Finsupp.weight (Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℤ) := by
        rw [← sumEqFinsupp, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have hWittVectorEq_7 : ∀ f, ρ f ∈ (wittVector_33 Ψ m).F (1 + (supportSup_3 (𝓜.el f) + 1)) := fun f =>
      matrixZModMemSupportSup 𝓜 (wittVector_33 Ψ m) (monotoneWittVector_2 hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' cardAux_129)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) hWittVectorEq_6 (hFaAux_2 η fun j hj => (hη () j hj).2.1)
        (hFaAux_2 η' fun j hj => (existsCongr () j hj).2.1) f
    set G := depAux_28 p (MatCoeffCarrier K (m + 1) Φ) (Fin s) (m + 1) with circleMapAux_7
    have htop : ∀ w, w ∈ (wittVector_33 (p := p) G m).F 0 := fun w j _ => by
      simpa using pMemDep_2 (w.coeff j)
    set idealWittVector_3 := idealAux_14 (wittVector_33 G m) htop (-1)
    have hIntegerEq_2 : ∀ i, isUnitAux_125 i ∈ idealWittVector_3 := fun i j hj => aevalEqMemDep_2 i hj
    have hFaAux : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ idealWittVector_3 := fun ζ h j hj => pMemDep_3 (h j hj)
    have hMulEqMulMem : ∀ f, ρ f ∈ idealWittVector_3 := fun f => matrixZModMemI 𝓜 idealWittVector_3 _ _ _ _ _ hIntegerEq_2
      (hFaAux η fun j hj => (hη () j hj).1) (hFaAux η' fun j hj => (existsCongr () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) a := by
      have h1 := hMulEqMulMem f j hj'
      have h2 : (ρ f).coeff j ∈ (WVD.mvP14 (MatCoeffCarrier K (m + 1) Φ) fun v : inrE (fun _ : Fin s => m + 1) =>
          -(Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [circleMapAux_7, depAux_28] using h1
      exact (WVD.mvPolyIff_3).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hJA : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hJA]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℤ) := by
        exact_mod_cast hG J hJA
      have hjd : (supportSup_3 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => supportSup_3 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          hDifferentiableAtEqBy.F ((univSup_7 𝓜 * Finsupp.weight (Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℕ) : ℤ) := by
        refine hNatDegreeLeG ?_ (hWittVectorEq_7 f j hj' J)
        push_cast at hw ⊢
        simp only [univSup_7]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (supportSup_3 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (supportSup_3 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℤ))
        nlinarith
      have hValEqBy_2 := (WVD.mvPolyIffPolyCond (w := dep3 p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [smDep, mem_restrictSupport_iff]
      intro a ha
      have h1 := hValEqBy_2 a (Finset.mem_coe.1 ha)
      have h2 := finsuppEqPow (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := powEqFinsupp (p := p) J
      have hind : valLtOne2 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [valLtOne2]
      rw [hind] at h2
      change idlEqP p 1 a ≤ (univSup_7 𝓜 : ℝ) * idlEqP p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (dep3 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          univSup_7 𝓜 * (Finsupp.weight (Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℝ) := by exact_mod_cast h1
      have h5 : idlEqP p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((univSup_7 𝓜 : ℝ) * idlEqP p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set isAdicIdeal2 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hCNotMemAdjoin
    set aevalEqEval_4 : MatCoeffCarrier K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with hMulEqMapMul_3
    set E : (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom aevalEqEval_4 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hsatAux : AevalCond_2 I isAdicIdeal2 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hH (WittVector p A) isAdicIdeal2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    obtain ⟨hPowEqMulLeMulOfNonnegRight, hb, he⟩ := hC (WittVector p A) isAdicIdeal2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (toAffinePoint_15 w) = WittVector.map aevalEqEval_4 w := fun w =>
      WittVector.ext fun j => by simp [hE, hWittVectorEqToRingHom, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map aevalEqEval_4 (c₀ g) = isAdicIdeal2 g := fun g =>
      WittVector.ext fun j => by simp [wittVectorAlgebraMap_4, hCNotMemAdjoin, hMulEqMapMul_3, WittVector.map_coeff]
    have s3A : ∀ f, tr (WittVector.map aevalEqEval_4 (v₀ f)) = tr (v f) := fun f =>
      wittVecE2 (K := K) (dep := fun _ : Φ => m + 1) v f
    have s4A : ∀ i, tr (WittVector.map E (isUnitAux_125 i)) = tr (ε i) := fun i =>
      wittVectorEq_10 aevalEqEval_4 ε i
    have synthInstanceCheckSynthOrder : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, hPowEqMulLeMulOfNonnegRight]
    have hkill : ∀ P ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hJA => ?_
      have hdegAux : (t : ℝ) ≤ idlEqP p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hJA)
      have h0 := hε J hdegAux
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have isNilpotentAux_21 : ∀ x : inrE (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      isNilpotentCoeff (K := K) ε hε
    have hSupportDistinct : ∀ P : psIdl (MatCoeffCarrier K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hspanA : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (isNilpotentAux_21 x)
      exact mem_nilradical.1 (hle hspanA)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have isNilpotentCoeff_2 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine hSupportDistinct _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hd0Aux : idlEqP p 1 (0 : ProjH fun _ : Fin s => m + 1) = 0 := by simp [idlEqP]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hd0Aux] at h
      linarith
    have hSubmodMatrixEqBy : ∀ (ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitAux_125) N).coeff j ∈ smDep3 p _ (MatCoeffCarrier K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp toAffinePoint_15)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ isUnitAux_125 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitAux_125) N)) = tr 0 :=
          WVD.wittIffCoeff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hkill _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have algebraMapAux_165 : tr (WittVector.map E (η ())) = tr (-v ringHomEqMatrix * (evalDerivation isAdicIdeal2 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - evalDerivation isAdicIdeal2 T Θ 𝓜.W -
        evalDerivation isAdicIdeal2 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [hSubmodMatrixEqBy η _ fun j hj => (hη () j hj).2.2, evalEqMatrix_2]
      simp only [map_mul, map_neg, map_sub, map_add, elimEq, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp, synthInstanceCheckSynthOrder]
    have hWittVectorEqDerivation : tr (WittVector.map E (η' ())) = tr (-v fb * (derivationAux_2 isAdicIdeal2 (fun i => T i + ε i) 𝓜.dl -
        derivationAux_2 isAdicIdeal2 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [hSubmodMatrixEqBy η' _ fun j hj => (existsCongr () j hj).2.2, evalEqDerivation_2]
      simp only [map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp]
    have hMem_27 : ∀ f, tr (WittVector.map E (ρ f)) = tr (matZMod 𝓜 isAdicIdeal2 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [faAux_2, matrixZModEq_7, Function.comp_def, s1, s2, s3A, s4A, oneLeExpExp, map_sub, synthInstanceCheckSynthOrder]
    obtain ⟨carrierA, v', hP', hEqAux⟩ := existsWittVectorIsPoint 𝓜 hlift m fb ringHomEqMatrix hP hinv hb he
      (fun i => isNilpotentAux_21 ⟨(i, 0), Nat.succ_pos m⟩) isNilpotentCoeff_2 algebraMapAux_165 hWittVectorEqDerivation
    refine ⟨carrierA, v', hP', fun f => ?_⟩
    have h := hEqAux f
    rw [addIffWittVector] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, hMem_27]
/-- 由整数约束推出supportSup_3的上界。 -/
private theorem mulBoundAux_67 {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBddDegreeCond g a) : supportSup_3 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega
/-- 由整数约束推出supportSup_3的上界。 -/
private theorem polynomialLeMul_2 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBddDegreeCond g a) :
    supportSup_3 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hNeA : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hNeA
    have h3 := h.1
    omega
/-- 由整数约束推出univSup_7的上界。 -/
private theorem addBound_97 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : BinGauss γ s Φ B} (h : CardBddDegreeCond g 𝓜) : univSup_7 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, hOneEq_13, -⟩ := h
  have he : Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => mulBoundAux_67 (hOneEq_13 f)
  have hf : maxSupportSup 𝓜 ≤ 2 * g + 2 := by
    have := mulBoundAux_67 hW
    have := polynomialLeMul_2 hW
    have := hdl.1
    simp only [maxSupportSup]
    omega
  simp only [univSup_7]
  omega
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_89 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := hG
  have toIntegerAux : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hcastAux b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (toIntegerAux b)
  have hPowEqHmono : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have aevalEqEvalEval : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := aevalEqEvalEval
    _ ≤ G g := toIntegerAux g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hPowEqHmono
    _ ≤ G' g := hitAux g
/-- 由G'推出ModelIdealCond。 -/
theorem HeightResidueShortCoversData.addBoundNatDegree : IntermediateFieldSubmodMatrixData ModelIdealCond := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨univSup_7 𝓜, (addBound_97 hB).trans (addBound_89 hG g),
    monomialEqWittVector hsuppWittVector PolyMonicCond_2.natDegreeAux 𝓜 I hH hC⟩
end Arithmetic.V.SubIffFam
end
end
end
