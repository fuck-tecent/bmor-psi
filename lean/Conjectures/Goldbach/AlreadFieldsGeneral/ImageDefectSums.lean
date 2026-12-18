import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M90938 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCond
open AbcStatement NumberField MvPolynomial Module
/-- 要求所需的List存在。 -/
def CutWt : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), AevalPderivCond T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    AevalPderivCond (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x
end Arithmetic.V.EffectiveForm.PrimeCharPCond
end
end
end

/- P.M64108 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCond
open MvPolynomial
namespace CutWt
/-- 改写后证明和式恒等式。 -/
private lemma finsuppEqSum_2 {σ : Type} (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
/-- 由整数约束推出和式的上界。 -/
private lemma mvPolyLtTotalDegree {σ R : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    rw [← finsuppEqSum_2]
    exact le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  have hpos : 1 ≤ p.totalDegree := le_trans (Nat.le_add_left 1 _) (key m hm)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega
/-- 用反证法证明所需的i存在。 -/
private lemma aevalEqMvPoly_2 {σ F : Type} [Field F] [CharZero F] (p : MvPolynomial σ F)
    (h : p.totalDegree ≠ 0) : ∃ i, pderiv i p ≠ 0 := by
  classical
  have hNeA : ¬ ∀ m ∈ p.support, (m.sum fun _ e => e) = 0 :=
    fun H => h (Finset.sup_eq_bot_iff _ _ |>.2 H)
  push Not at hNeA
  obtain ⟨m, hm, hm0⟩ := hNeA
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! H
    exact hm0 (Finset.sum_eq_zero fun i _ => H i)
  refine ⟨i, fun h0 => ?_⟩
  have hc := congrArg (fun q : MvPolynomial σ F => q.coeff (m - Finsupp.single i 1)) h0
  rw [coeff_pderiv,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at hc
  exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))
/-- 改写后证明p.totalDegree非零。 -/
private lemma totalDegreeNeZero {σ F : Type} [Field F] (y : σ → F) (p : MvPolynomial σ F)
    (hp : p ≠ 0)
    (hy : eval y p = 0) : p.totalDegree ≠ 0 := by
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, eval_C] at hy
  exact hp (by rw [h0, hy, C_0])
/-- 用归纳法证明所需的List存在。 -/
private lemma evalEqTotalDeg {σ F : Type} [Field F] [CharZero F] (y : σ → F) (n : ℕ) :
    ∀ p : MvPolynomial σ F, p.totalDegree ≤ n → p ≠ 0 → eval y p = 0 →
      ∃ (ℓ : List σ) (j : σ), ℓ.length + 1 ≤ p.totalDegree ∧
          eval y (ℓ.foldr (fun i P => pderiv i P) p) = 0 ∧
        eval y (pderiv j (ℓ.foldr (fun i P => pderiv i P) p)) ≠ 0 := by
  induction n with
  | zero =>
    intro p hn hp hy
    exact absurd (Nat.le_zero.1 hn) (totalDegreeNeZero y p hp hy)
  | succ n ih =>
    intro p hn hp hy
    have hdegAux := totalDegreeNeZero y p hp hy
    by_cases hj : ∃ j, eval y (pderiv j p) ≠ 0
    · obtain ⟨j, hj⟩ := hj
      exact ⟨[], j, by simpa using Nat.one_le_iff_ne_zero.2 hdegAux, hy, hj⟩
    · push Not at hj
      obtain ⟨i, hi⟩ := aevalEqMvPoly_2 p hdegAux
      have hlt := mvPolyLtTotalDegree p i hi
      obtain ⟨ℓ, j, hl, h1, h2⟩ := ih (pderiv i p) (by omega) hi (hj i)
      refine ⟨ℓ ++ [i], j, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simpa [List.foldr_append] using h1
      · simpa [List.foldr_append] using h2
/-- 用归纳法证明map恒等式。 -/
private lemma foldrEq_3 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : List σ)
    (p : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i P => pderiv i P) p) = ℓ.foldr (fun i P => pderiv i P) (map φ p) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, ← ih, pderiv_map]
/-- 改写后证明求值恒等式。 -/
private lemma aevalEq_115 {ι R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    [DecidableEq ι]
    {T : Finset ι} (P : MvPolynomial T R) (x : ι → F) (l : ι) :
    aeval x (pderiv l (rename Subtype.val P)) =
      if h : l ∈ T then aeval (fun t : T => x t) (pderiv ⟨l, h⟩ P) else 0 := by
  split_ifs with h
  · rw [show pderiv l (rename Subtype.val P) = rename Subtype.val (pderiv ⟨l, h⟩ P) from
      pderiv_rename Subtype.val_injective ⟨l, h⟩ P, aeval_rename]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hvAux
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hvAux)
    exact h t.2
end CutWt
open CutWt in
/-- 分情形证明CutWt。 -/
theorem evRange : CutWt := by
  intro ι R F _ _ _ _ _ _ T ρ x μ hρ hμ hx
  have hy : eval (fun t : T => x t) (map (algebraMap R F) μ) = 0 := by rwa [eval_map, ← aeval_def]
  obtain ⟨ℓ, j, hl, h1, h2⟩ := evalEqTotalDeg (fun t : T => x t) _
      (map (algebraMap R F) μ) le_rfl hμ hy
  refine ⟨ℓ, j, ?_, ?_⟩
  · have : (map (algebraMap R F) μ).totalDegree ≤ μ.totalDegree :=
        Finset.sup_mono (support_map_subset _ μ)
    omega
  have hP : aeval (fun t : T => x t) (ℓ.foldr (fun i P => pderiv i P) μ) = 0 := by
    rw [aeval_def, ← eval_map, foldrEq_3]
    exact h1
  have hdP : aeval (fun t : T => x t) (pderiv j (ℓ.foldr (fun i P => pderiv i P) μ)) ≠ 0 := by
    rw [aeval_def, ← eval_map, ← pderiv_map, foldrEq_3]
    exact h2
  obtain ⟨algMap148, algebraMapAux_151⟩ := hρ
  constructor
  · intro i hi
    by_cases hij : i = j
    · rw [hij, Function.update_self, aeval_rename]
      exact hP
    · rw [Function.update_of_ne hij]
      exact algMap148 i fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩)
  · intro v hvAux hsum
    have hvj : v j = 0 := by
      have hj := hsum j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι)] at hj
      · simp only [aevalEq_115, j.2, ↓reduceDIte] at hj
        exact (mul_eq_zero.1 hj).resolve_right hdP
      · intro l _ hl
        rw [aevalEq_115]
        split_ifs with hLogBound_42
        · rw [hvAux l (Finset.mem_erase.2 ⟨hl, hLogBound_42⟩), zero_mul]
        · rw [mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by
      by_cases hlj : l = j
      · rw [hlj]
        exact hvj
      · exact hvAux l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    refine algebraMapAux_151 v hvT fun i hi => ?_
    have hij : i ≠ j := fun h => hi (h ▸ j.2)
    have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
    rwa [Function.update_of_ne hij] at this
end Arithmetic.V.EffectiveForm.PrimeCharPCond
end
end
end

/- P.M34000 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
section Defs
variable {L : Type} [Field L] [CharZero L]
/-- 要求所需的e存在。 -/
def RangeCoeffPowerSeriesCond (w : AbsoluteValue L ℝ) (N : ℝ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (powerSeriesCoeff s - ρ * e) < 1
/-- 要求所需的e存在。 -/
def PowerSeriesMonicCond_2 (w : AbsoluteValue L ℝ) (q : ℕ) (N : ℝ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g →
      RangeCoeffPowerSeriesCond w N ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff x - ρ * e) < 1
end Defs
/-- 要求两项为一。 -/
def AbsoluteValuePrimeCond : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ), q.Prime →
    IsNonarchimedean w →
  w (q : L) < 1 → ¬ q ∣ m → w (m : L) = 1
/-- 要求所需的f存在。 -/
def AbsoluteValuePrimeCond_3 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ) (N : ℝ)
    (c : ℕ → L) (e : ℕ → ℚ)
  (y : L), q.Prime → m < q → IsNonarchimedean w → 1 < N → y ≠ 0 → c m ≠ 0 →
  ∑ k ∈ Finset.range (m + 1), c k * y ^ k = 0 →
  (∀ k ≤ m, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = N ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = N ^ (-(f : ℝ))
/-- 要求乘积小于一。 -/
def CharZeroAbsoluteValueCond_5 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q m : ℕ)
    (N : ℝ) (ρ j : L)
  (z padicAlgCl_2 : ℕ → L) (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) < 1 → 1 < N →
      w ρ ≤ 1 →
  ¬ q ∣ f.den → ∑ i ∈ Finset.range (m + 1), z i = 0 → ∑ i ∈ Finset.range (m + 1),
      (i : L) * z i ≠ 0 →
  (∀ k ≤ m, w (z k) ≤ w (∑ i ∈ Finset.range (m + 1), (i : L) * z i)) →
  (∀ k ≤ m, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (padicAlgCl_2 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (m + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (m + 1), z i * padicAlgCl_2 i = 0 →
  w (j - ρ * (f : L)) < 1
/-- 要求该结论。 -/
def CharZeroIsAlgClosedCond_75 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ)
  (N : ℝ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) < 1 → 1 < N → w ρ ≤ 1 →
    PowerSeriesMonicCond_2 w q N ρ n → PowerSeriesMonicCond_2 w q N ρ (n + 1)
/-- 要求该结论。 -/
def ArithRelativeFormCond_14 : Prop := AbsoluteValuePrimeCond → CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsoluteValueEvalCond →
    CharZeroIsAlgClosedCond_50 →
  AbsoluteValuePrimeCond_3 → CharZeroAbsoluteValueCond_5 → CharZeroIsAlgClosedCond_75
end Arithmetic.RelativeForm
end
end
end

/- P.M27158 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.RelativeForm
/-- 逐步推得该结论。 -/
theorem applyIntCastLeOneMapNeg : AbsoluteValuePrimeCond := by
  intro L _ w q m hq hw hwq hm
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : w (q : L) * w (m.gcdB q : L) < 1 :=
    calc _ ≤ w (q : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hwq
  exact absurd hmax (not_le.mpr (max_lt ha hb'))
end Arithmetic.RelativeForm
end
end
section
noncomputable section
namespace Arithmetic.RelativeForm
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
    (hna : IsNonarchimedean w) (n : ℕ)
    (t : ℕ → L) (hn : t n ≠ 0) (hsum : ∑ k ∈ range (n + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (n + 1)).exists_max_image (fun k => w (t k)) ⟨n, by simp⟩
  have hnm : w (t n) ≤ w (t m) := hmax n (by simp)
  have hMPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hn) hnm
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hMPos
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (n + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (n + 1)).erase m, t k) < w (t m) :=
      sumLtM hna _ t hMPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hrestA : ∑ k ∈ (range (n + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hrestA, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, injRingHom⟩ := key
  have hKNeIdeal : k ≠ m := ne_of_mem_erase hk
  have hknAux : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have hk0Aux : t k ≠ 0 := fun h => by simp [h] at injRingHom; linarith
  rcases lt_or_gt_of_ne hKNeIdeal with h | h
  · exact ⟨k, m, h, hmn, hk0Aux, hm0, injRingHom⟩
  · exact ⟨m, k, h, hknAux, hm0, hk0Aux, injRingHom.symm⟩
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
/-- 清分母后证明该结论。 -/
theorem inlInrLtTrans : AbsoluteValuePrimeCond_3 := by
  intro L _ w q m N c e y hq hmqCore hna hN hy hcmCore hsum hvalAux
  have inlInr : (0 : ℝ) < N := lt_trans one_pos hN
  obtain ⟨a, b, hab, hbmCore, ha0, hb0Aux, heq⟩ :=
    existsRangeExistsMaxImage hna m (fun k => c k * y ^ k) (mul_ne_zero hcmCore (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hb0Aux
  obtain ⟨hda, hwa⟩ := hvalAux a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hvalAux (a + n + 1) hbmCore hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), denDivisibility_6 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hpowA : w y ^ (n + 1) = N ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : N ^ (-(e a : ℝ)) = N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : N ^ (-(e a : ℝ)) * w y ^ a =
          (N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : N ^ ((e (a + n + 1) : ℝ) - e a) = N ^ (-(e a : ℝ)) / N ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub inlInr]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos inlInr _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos inlInr _).le (Nat.succ_ne_zero n), hpowA,
    ← Real.rpow_natCast, ← Real.rpow_mul inlInr.le]
  congr 1
  push_cast
  field_simp
  ring
end Arithmetic.RelativeForm
end
end
section
noncomputable section
namespace Arithmetic.RelativeForm
/-- 化简后证明至多为一。 -/
private lemma algebraMapLeOne_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 用反证法证明该量至少为一。 -/
private lemma oneBound_77 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hrootsAux_8 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hrootsAux_8
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hrootsAux_8
    push_cast at h
    exact h
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hwq
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)
/-- 由线性关系推出至多为一。 -/
private lemma oneBound_23 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := oneBound_77 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (algebraMapLeOne_3 hw r.num).trans hden
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_4 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_5 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
/-- 化简后证明den。 -/
private lemma denDivisibility_3 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine denDivisibility_4 hq he (denDivisibility_5 hq ?_ hf)
  simpa using hq.one_lt.ne'
/-- 由hb推出和式的上界。 -/
private lemma sumEqRange_2 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)
/-- 用反证法证明该结论。 -/
theorem rangeHGdef_2 : CharZeroAbsoluteValueCond_5 := by
  intro L _ _ w q m N ρ j z padicAlgCl_2 e f hq hw hwq hN hρ hf hz0Aux hG hPowerSeriesBound hzkCore heq
  set G := ∑ i ∈ Finset.range (m + 1), (i : L) * z i with hGdef
  have hNeA : (Finset.range (m + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun k => w (z k)) hNeA
  have hGcdB : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hMemRangeSuccIffEq : k₀ ≤ m := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hzkCore k₀ hMemRangeSuccIffEq hGcdB
  have hMatrixEq_2 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (padicAlgCl_2 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (m + 1), t i
      = ∑ i ∈ Finset.range (m + 1), z i * padicAlgCl_2 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (m + 1),
          z i := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hz0Aux, mul_zero, sub_zero] at hsum
  have hkeyAux : G * (j - ρ * f) = -∑ i ∈ Finset.range (m + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hkeyAux, w.map_neg]
    refine sumEqRange_2 hw ⟨0, by simp⟩ t fun i hi => ?_
    have himAux : i ≤ m := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hMatrixEq_2
    obtain ⟨heiCore, hviCore, hAlgOfSizeEq_3⟩ := hzkCore i himAux hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (padicAlgCl_2 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hAlgOfSizeEq_3) (hPowerSeriesBound i himAux)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hvAux : e i + i * f = μ
      · simpa [hvAux] using hMatrixEq_2
      have hExpEqBy_6 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hweqCore => hvAux ?_
        rw [hviCore, hv₀] at hweqCore
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hN).mp hweqCore.le)
          ((Real.rpow_le_rpow_left_iff hN).mp hweqCore.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine oneBound_23 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine denDivisibility_4 hq (denDivisibility_3 hq i heiCore hf) ?_
        rw [Rat.neg_den]
        exact denDivisibility_3 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hExpEqBy_6
        _ ≤ w G := hPowerSeriesBound k₀ hMemRangeSuccIffEq
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hMatrixEq_2).mp hlt
end Arithmetic.RelativeForm
end
end
end

/- P.M87814 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
open Polynomial Arithmetic.One
namespace ArithVariantsCond_4
section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 逐步推得两项为一。 -/
theorem oneEq_24 (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ q ∣ m) : w (m : L) = 1 := by
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hq1Aux : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul, hwq] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : (q : ℝ)⁻¹ * w (m.gcdB q : L) < 1 :=
    calc _ ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
      _ < 1 := by rw [mul_one]; exact hq1Aux
  exact absurd hmax (not_le.mpr (max_lt ha hb'))
/-- 改写后证明至多为一。 -/
theorem oneBound_23 [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹)
    {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, oneEq_24 w hw hq hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 由整数约束推出m.factorial为一。 -/
theorem factorialEqOne (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : m < q) : w (m.factorial : L) = 1 :=
  oneEq_24 w hw hq hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)
end Values
section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem coeffMemAdd_4 {n k : ℕ} (g : R[X]) (hk : k ≤ n) : g.coeff k ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))
/-- 改写后证明属于rangeCoeff_2。 -/
theorem sMemAdd_2 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) :
    s ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_left _ (List.mem_append_right _ hs)
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem sMemAdd {n k : ℕ} {g : R[X]} (hk : k ≤ n) {s : R}
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hs⟩)
/-- 改写后证明derivativeAux等条件同时成立。 -/
theorem monicEqN [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hcoeff : ∀ m, (derivativeAux n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * (m + 1)) := fun m => by
    rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative]
  have htop : (derivativeAux n g).coeff n = 1 := by
    rw [hcoeff, ← hd, hg.coeff_natDegree, one_mul, Algebra.smul_def,
      show ((n : R) + 1) = algebraMap ℚ R (n + 1) by
        simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
        zero_mul, smul_zero]
  have hdegAux : (derivativeAux n g).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdegAux, htop], hdegAux⟩
/-- 改写后证明aevalDerivative等条件同时成立。 -/
theorem monicEqN_2 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
end Symbols
section Hasse
variable {R : Type} [CommRing R]
/-- 用外延性验证和式为一。 -/
theorem hasseDerivEqOne {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  ext m
  rw [hasseDeriv_coeff, coeff_one]
  rcases m with _ | m
  · simp [← hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
/-- 改写后证明求值恒等式。 -/
theorem hasseDerivEqCoeff (k : ℕ) (g : R[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp
end Hasse
section IdealEqRangeBoundCond
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 逐步推得乘积小于一。 -/
theorem valuationLtOne_22 {u v : L} (hu : w u ≤ 1) (hvAux : w v < 1) : w (u * v) < 1 := by
  rw [map_mul]
  calc w u * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hu (w.nonneg _)
    _ < 1 := by rw [one_mul]; exact hvAux
/-- 由整数约束推出求值恒等式。 -/
theorem derivativeEqRange {G : L[X]} {N : ℕ} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ i ∈ Finset.range (N + 1), (i : L) * G.coeff i := by
  rw [derivative_eval, sum_over_range' G (fun _ => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one]; ring
/-- 清分母后证明所需的e存在。 -/
theorem denEqPow [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {ρ : L}
    (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {singleIdentity f : ℚ} (hSingleEqDivisibility : ¬ q ∣ singleIdentity.den) (hf : ¬ q ∣ f.den)
    (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = (q : ℝ) ^ (-(singleIdentity : ℝ)))
    (hy : w y₀ = (q : ℝ) ^ (-(f : ℝ)))
    (hjaCore : w (a₁ / a₀ - ρ * singleIdentity) < 1) (hjy : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = (q : ℝ) ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1Aux : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos hq0Aux _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos hq0Aux _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * singleIdentity) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (singleIdentity - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have hvAux : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (oneBound_23 w hw hq hwq hr)
        (by rw [w.map_neg]; exact oneBound_23 w hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hyeq : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hyeq]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (valuationLtOne_22 w hu hjaCore) (valuationLtOne_22 w hvAux hjy) (valuationLtOne_22 w hρ ?_)
    rw [mul_comm]
    exact valuationLtOne_22 w (hdiff singleIdentity f hSingleEqDivisibility hf) hu'
  · refine ⟨singleIdentity, hSingleEqDivisibility, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (valuationLtOne_22 w hu hjaCore) (valuationLtOne_22 w hvAux hjy) (valuationLtOne_22 w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hyeq
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact valuationLtOne_22 w (hdiff f singleIdentity hf hSingleEqDivisibility) hv'
    · have hfe : (q : ℝ) ^ (-(f : ℝ)) = (q : ℝ) ^ (-(singleIdentity : ℝ)) := by rw [← hy, ← ha, hyeq, heq]
      have h := congrArg (Real.logb q) hfe
      rw [Real.logb_rpow hq0Aux hq1Aux.ne', Real.logb_rpow hq0Aux hq1Aux.ne', neg_inj] at h
      have h' : f = singleIdentity := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos
end IdealEqRangeBoundCond
end ArithVariantsCond_4
open ArithVariantsCond_4 in
/-- 分情形证明ArithVariantsCond_4。 -/
theorem posPowerSeries : ArithVariantsCond_4 := by
  intro hB hU hT hN hP h2 hJA L _ _ _ w q n ρ hq hnq hw hwq hρ ih g hg hd hsbAux hscAux x hx hx0
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have htLeRk : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hsbAux s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hcvCore⟩ := hP L w n g x hg hd htLeRk hx
  have charZeroSubEqZero := monicEqN hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff a - ρ * e) < 1 := fun ha0 =>
    ih _ charZeroSubEqZero.1 charZeroSubEqZero.2 (fun s hs => hsbAux s (sMemAdd_2 hs))
      (fun s hs => hscAux s (sMemAdd_2 hs)) a (ha.resolve_left ha0) ha0
  have hC : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasseDerivEqCoeff] at hc0 ⊢
        obtain ⟨e, he1, he2Core⟩ := hscAux _ (coeffMemAdd_4 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using he2Core⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hmcCore := monicEqN_2 n k g
        exact ih _ hmcCore.1 hmcCore.2 (fun s hs => hsbAux s (sMemAdd (by omega) hs))
          (fun s hs => hscAux s (sMemAdd (by omega) hs)) _
              (hcvCore ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasseDerivEqOne hg hd, powerSeriesCoeff]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with hydef
  have hXEqHydef : x = a + y := by rw [hydef]; ring
  obtain ⟨hsum, matrixAux_954⟩ := hT L g a y (by rw [← hXEqHydef]; exact hx) hy1 hcz
  rw [hd] at hsum matrixAux_954
  have htRank : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨hG1Core, differentiableAtAux_33, hgx, hfarAux, hCoeffMemSubring⟩ := hN L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [htRank, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have hRenameEq : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have hCoeffEqPowerSeries : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hCoeffMemSubring k, hasseDeriv_map, htRank, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivativeEqRange hRenameEq]
    simp_rw [hCoeffEqPowerSeries]
  have hSumMemRange_3 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', differentiableAtAux_33]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hPowerSeriesBound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hRenameEq hG1Core hfarAux).2 hw
    rwa [factorialEqOne w hw hq hwq hnq, inv_one, one_mul, hCoeffEqPowerSeries, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hC k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasseDerivEqOne hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1)
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hk0Aux => ⟨(he k hk hk0Aux).1, (he k hk hk0Aux).2.1⟩)
  have hPowerSeriesDistinct_5 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hz0Aux
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hz0Aux)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul hq0Aux.le, ← Real.rpow_add hq0Aux]
    congr 1
    push_cast
    ring
  have hjy := hJA L w q (n + 1) ρ (powerSeriesCoeff y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => powerSeriesCoeff ((hasseDeriv k g).eval a)) e f hq hw hwq hρ hf1 hsum hSumMemRange_3 hPowerSeriesBound hPowerSeriesDistinct_5 matrixAux_954
  by_cases ha0 : a = 0
  · rw [hXEqHydef, ha0, zero_add]
    exact ⟨f, hf1, hf2, hjy⟩
  obtain ⟨singleIdentity, hSingleEq_17, hAddEqBy_11, hSingleEq_19⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hXEqHydef]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := denEqPow w hw hq hwq hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hSingleEq_17 hf1 hyx' hAddEqBy_11 hf2 hSingleEq_19 hjy
  refine ⟨ex, h1, by rw [hXEqHydef, map_add]; exact h2, ?_⟩
  rw [powerSeriesCoeff, hXEqHydef, map_add, map_add]
  exact h3
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M86576 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
namespace ArithRelativeFormCond_14
section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 改写后证明至多为一。 -/
theorem oneBound_23 [CharZero L] (hC : AbsoluteValuePrimeCond) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, hC L w q r.den hq hw hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 由整数约束推出m.factorial为一。 -/
theorem factorialEqOne (hC : AbsoluteValuePrimeCond) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1)
    {m : ℕ} (hm : m < q) : w (m.factorial : L) = 1 :=
  hC L w q _ hq hw hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)
/-- 清分母后证明所需的e存在。 -/
theorem denEqPow [CharZero L] (hC : AbsoluteValuePrimeCond) (hw : IsNonarchimedean w)
    (hq : q.Prime)
    (hwq : w (q : L) < 1) {N : ℝ} (hN : 1 < N) {ρ : L} (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {singleIdentity f : ℚ}
    (hSingleEqDivisibility : ¬ q ∣ singleIdentity.den) (hf : ¬ q ∣ f.den) (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = N ^ (-(singleIdentity : ℝ)))
    (hy : w y₀ = N ^ (-(f : ℝ))) (hjaCore : w (a₁ / a₀ - ρ * singleIdentity) < 1) (hjy : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = N ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have inlInr : (0 : ℝ) < N := one_pos.trans hN
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos inlInr _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos inlInr _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * singleIdentity) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (singleIdentity - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have hvAux : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (oneBound_23 w hC hw hq hwq hr)
      (by rw [w.map_neg]; exact oneBound_23 w hC hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hyeq : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hyeq]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (ArithVariantsCond_4.valuationLtOne_22 w hu hjaCore) (ArithVariantsCond_4.valuationLtOne_22 w hvAux hjy)
      (ArithVariantsCond_4.valuationLtOne_22 w hρ ?_)
    rw [mul_comm]
    exact ArithVariantsCond_4.valuationLtOne_22 w (hdiff singleIdentity f hSingleEqDivisibility hf) hu'
  · refine ⟨singleIdentity, hSingleEqDivisibility, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (ArithVariantsCond_4.valuationLtOne_22 w hu hjaCore) (ArithVariantsCond_4.valuationLtOne_22 w hvAux hjy)
      (ArithVariantsCond_4.valuationLtOne_22 w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hyeq
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact ArithVariantsCond_4.valuationLtOne_22 w (hdiff f singleIdentity hf hSingleEqDivisibility) hv'
    · have hfe : N ^ (-(f : ℝ)) = N ^ (-(singleIdentity : ℝ)) := by rw [← hy, ← ha, hyeq, heq]
      have h := congrArg (Real.logb N) hfe
      rw [Real.logb_rpow inlInr hN.ne', Real.logb_rpow inlInr hN.ne', neg_inj] at h
      have h' : f = singleIdentity := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos
end Values
end ArithRelativeFormCond_14
open ArithRelativeFormCond_14 ArithVariantsCond_4 in
/-- 分情形证明该结论。 -/
theorem inlInrOnePos : ArithRelativeFormCond_14 := by
  intro hC hB hU hT hNCImpl hP h2 hJA L _ _ _ w q n N ρ hq hnq hw hwq hN hρ ih g hg hd hsbAux hscAux x hx hx0
  have inlInr : (0 : ℝ) < N := one_pos.trans hN
  have htLeRk : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hsbAux s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hcvCore⟩ := hP L w n g x hg hd htLeRk hx
  have charZeroSubEqZero := monicEqN hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff a - ρ * e) < 1 := fun ha0 =>
    ih _ charZeroSubEqZero.1 charZeroSubEqZero.2 (fun s hs => hsbAux s (sMemAdd_2 hs))
      (fun s hs => hscAux s (sMemAdd_2 hs)) a (ha.resolve_left ha0) ha0
  have hE0 : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasseDerivEqCoeff] at hc0 ⊢
        obtain ⟨e, he1, he2Core⟩ := hscAux _ (coeffMemAdd_4 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using he2Core⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hmcCore := monicEqN_2 n k g
        exact ih _ hmcCore.1 hmcCore.2 (fun s hs => hsbAux s (sMemAdd (by omega) hs))
          (fun s hs => hscAux s (sMemAdd (by omega) hs)) _
              (hcvCore ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasseDerivEqOne hg hd, powerSeriesCoeff]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with hydef
  have hXEqHydef : x = a + y := by rw [hydef]; ring
  obtain ⟨hsum, matrixAux_954⟩ := hT L g a y (by rw [← hXEqHydef]; exact hx) hy1 hcz
  rw [hd] at hsum matrixAux_954
  have htRank : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨hG1Core, differentiableAtAux_33, hgx, hfarAux, hCoeffMemSubring⟩ := hNCImpl L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [htRank, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have hRenameEq : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have hCoeffEqPowerSeries : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hCoeffMemSubring k, hasseDeriv_map, htRank, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivativeEqRange hRenameEq]
    simp_rw [hCoeffEqPowerSeries]
  have hSumMemRange_3 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', differentiableAtAux_33]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hPowerSeriesBound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hRenameEq hG1Core hfarAux).2 hw
    rwa [factorialEqOne w hC hw hq hwq hnq, inv_one, one_mul, hCoeffEqPowerSeries, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hE0 k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasseDerivEqOne hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1) N
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hN hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hk0Aux => ⟨(he k hk hk0Aux).1, (he k hk hk0Aux).2.1⟩)
  have hPowerSeriesDistinct_5 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hz0Aux
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hz0Aux)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul inlInr.le, ← Real.rpow_add inlInr]
    congr 1
    push_cast
    ring
  have hjy := hJA L w q (n + 1) N ρ (powerSeriesCoeff y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => powerSeriesCoeff ((hasseDeriv k g).eval a)) e f hq hw hwq hN hρ hf1 hsum hSumMemRange_3 hPowerSeriesBound hPowerSeriesDistinct_5 matrixAux_954
  by_cases ha0 : a = 0
  · rw [hXEqHydef, ha0, zero_add]
    exact ⟨f, hf1, hf2, hjy⟩
  obtain ⟨singleIdentity, hSingleEq_17, hAddEqBy_11, hSingleEq_19⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hXEqHydef]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := denEqPow w hC hw hq hwq hN hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hSingleEq_17 hf1 hyx' hAddEqBy_11 hf2 hSingleEq_19 hjy
  refine ⟨ex, h1, by rw [hXEqHydef, map_add]; exact h2, ?_⟩
  rw [powerSeriesCoeff, hXEqHydef, map_add, map_add]
  exact h3
end Arithmetic.RelativeForm
end
end
end

/- 有限坐标上的近似界沿用公共证明。以下估计各个素数对应的像缺损。 -/
/- P.M85545 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求A.StepGen等条件同时成立。 -/
def PrimesSubgroupEquivCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (g : APF.Ultralimits.sgEquiv) (n : A.X q),
      (∀ T, A.StepGen T → A.poly2 q (g • n) (A.cardPos2 g T) = A.poly2 q n T) ∧
    ∀ y, A.IsFinGenerated y → A.logAux_2 q (g • n) (g • y) = A.logAux_2 q n y
/-- 要求A.poly2等条件同时成立。 -/
def PrimesIntegralEqCond_5 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n n' : A.X q), (A.natNeEval2 q).intE n = 0 → (A.natNeEval2 q).intE n' = 0 →
    (∀ T, |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o
/-- 要求A.logAux_2恒等式。 -/
def PrimesSubCond_6 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natNeEval2 q).intE n = 0 →
    A.logAux_2 q n (x • L2F.ofLatEl T) = -(x * A.poly2 q n T)
/-- 要求A.logAux_2的上界。 -/
def PrimesIntegralEqCond_4 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natNeEval2 q).intE n = 0 → 1 ≤ R →
      A.IsFinGenerated y →
    A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    A.logAux_2 q n ((APF.RMA.box (y) (z))) ≤ A.logAux_2 q n y + A.logAux_2 q n z + 2000 * R * Real.log (2 * R)
/-- 要求交非负。 -/
def PrimesSubCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.StepGen S → A.StepGen T → 0 ≤
      A.B.boundCondPrimesLog q S T ∧
    A.poly2 q n S + A.poly2 q n T + A.B.boundCondPrimesLog q S T ≤ A.poly2 q n (S ⊔ T) + A.poly2 q n (S ⊓ T) + 4
/-- 要求A.FamInter等条件同时成立。 -/
def PrimesIntegralEqCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natNeEval2 q).intE n = 0 →
      A.IsFinGenerated y →
    BinFm.IntStep y R → 0 < L → A.FamInter (R + L) (A.D y) (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
    (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) =
        Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logAux_2 q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - A.logAux_2 q n y ≤ L * A.poly2 q n (y.step l)
/-- 要求乘积的上界。 -/
def PrimesMatrixCond_6 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (x Θ T : A.M.F), (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval x) + cPair T.negShift Θ.negShift -
    radius T.negShift * √(2 * A.B.matrixSupportMonomial q Θ x) ≤ (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((APF.RMA.box (x) (Θ))))
/-- 要求幂的上界。 -/
def PrimesSupportMonomialCond_2 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ →
      BinFm.IntStep w R →
    BinFm.IntStep Θ R → 0 < N →
    A.B.matrixSupportMonomial q (m • Θ) (m • w) ≤ m *
        (A.B.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M21912 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求和式的上界。 -/
def SubCond_5 : Prop :=
  ∀ (A : SmMask) (S S' : A.M.Sub Unit), A.StepGen S → A.StepGen S' →
    A.idlEqP S + A.idlEqP S' + A.B.withZeroMultiplicative S S' - 4 ≤ A.idlEqP (S ⊔ S') + A.idlEqP (S ⊓ S')
/-- 要求Summable。 -/
def SubSummableCond : Prop :=
  ∀ (A : SmMask) (S S' : A.M.Sub Unit), A.StepGen S → A.StepGen S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ S S'
/-- 要求和式的上界。 -/
def PrimesSubCond_7 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.StepGen S → A.StepGen S' →
    A.B.grpPrimes q S n + A.B.grpPrimes q S' n - A.B.locJoinDefect q S S' ≤ A.B.grpPrimes q (S ⊔ S') n + A.B.grpPrimes q (S ⊓ S') n
/-- 要求积分恒等式。 -/
def SubStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ), BinFm.IntStep y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ =
      0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
end
end

/- P.M15566 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Matrix
/-- 由Matrix.map_mul推出乘积恒等式。 -/
private theorem mulEq_694 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
/-- 由Matrix.map_one推出matZ为一。 -/
private theorem matrixEqOne_73 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matZ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
private theorem matrixEq_108 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    mvPolyFractionRing (matZ (𝓞 F) t) = matZ F t := by
  ext k i
  simp [mvPolyFractionRing, matZ]
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F]
/-- 由tsum_nonneg推出B.globalDefect非负。 -/
private theorem valNonneg29 (B : NumberFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.globalDefect t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 逐步推得B.realize的上界。 -/
private theorem grpOverBound_5 (B : NumberFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.realize ℓ S).map t ≤ B.realize ℓ (S.map (matZ F t)) :=
  calc (B.realize ℓ S).map t = B.op ℓ (matZ (𝓞 F) t) (B.realize ℓ S) := (B.matrixAux_101 ℓ t _).symm
    _ ≤ B.realize ℓ (S.map (mvPolyFractionRing (matZ (𝓞 F) t))) := B.matrixSub_2 ℓ _ S
    _ = B.realize ℓ (S.map (matZ F t)) := by rw [matrixEq_108]
/-- 逐步推得B.realize的上界。 -/
private theorem grpOverBound_8 (B : NumberFieldPrimesPlaceDegData A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.realize ℓ (S.map (matZ F u)) ≤ (B.realize ℓ S).map u := by
  have h := grpOverBound_5 B ℓ v (S.map (matZ F u))
  rw [SMS.Sub.hIdL, ← mulEq_694, hvu, matrixEqOne_73, SMS.Sub.matEqS] at h
  calc B.realize ℓ (S.map (matZ F u)) = ((B.realize ℓ (S.map (matZ F u))).map v).map u := by
        rw [SMS.Sub.hIdL, huv, SMS.Sub.matEqS]
    _ ≤ (B.realize ℓ S).map u := SMS.Sub.monoE u h
/-- 取mvPDvdEval为fromBlocks 1 1 0 1。 -/
private def mvPDvdEval : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1
/-- 由fromBlocks构造mvPolyAux_72。 -/
private def mvPolyAux_72 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1
/-- 化简后证明乘积为一。 -/
private theorem mvPolyEqOne_9 : mvPolyAux_72 * mvPDvdEval = 1 := by
  simp [mvPDvdEval, mvPolyAux_72, fromBlocks_multiply]
/-- 化简后证明乘积为一。 -/
private theorem mvPolyEqOne_16 : mvPDvdEval * mvPolyAux_72 = 1 := by
  simp [mvPDvdEval, mvPolyAux_72, fromBlocks_multiply]
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEqFromCols : projLeftMat Unit Unit * mvPDvdEval = fromCols 1 1 := by
  ext k (i | i) <;> simp [mvPDvdEval, Matrix.mul_apply, projLeftMat]
/-- 用外延性验证matZ恒等式。 -/
private theorem fromBlocksEq_20 (R : Type) [CommRing R] : matZ R mvPDvdEval = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [mvPDvdEval, matZ]
/-- 用外延性验证matZ恒等式。 -/
private theorem mat150 (R : Type) [CommRing R] :
    matZ R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [matZ]
/-- 用外延性验证arAct恒等式。 -/
private theorem arithActionMatrix {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    arAct W (matZ R (inclRightMat Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [arEqSum, inclRightMat, matZ]
/-- 改写后证明S.directSum恒等式。 -/
private theorem directSumSubmsEq_22 (B : NumberFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (matZ F mvPDvdEval)).map (matZ F (projLeftMat Unit Unit)) = S ⊔ S' := by
  rw [SMS.Sub.hIdL, ← mulEq_694, matrixEqFromCols, mat150, SMS.Sub.directSumSubmsId,
      SMS.Sub.matEqS,
    SMS.Sub.matEqS]
/-- 逐点验证S.directSum恒等式。 -/
private theorem directSumSubmsEq_19 (B : NumberFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (matZ F mvPDvdEval)).comap (matZ F (inclRightMat Unit Unit)) = S ⊓ S' :=
        SMS.Sub.aEqB fun y => by
  simp only [SMS.Sub.sysActIff, SMS.Sub.specIffTop, SMS.Sub.iffIff, SMS.Sub.dirIffInl, arithActionMatrix,
      fromBlocksEq_20,
    arEqElim2, arEqEval, arEqZero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp
/-- 逐步推得B.locJoinDefect的上界。 -/
private theorem matrixBound_146 (B : NumberFieldPrimesPlaceDegData A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞) :
    B.locJoinDefect ℓ S S' ≤ (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal := by
  have hle : (B.realize ℓ ((S.directSum S').map (matZ F mvPDvdEval))).map (projLeftMat Unit Unit) ≤
      B.realize ℓ S ⊔ B.realize ℓ S' :=
    calc (B.realize ℓ ((S.directSum S').map (matZ F mvPDvdEval))).map (projLeftMat Unit Unit)
        ≤ ((B.realize ℓ (S.directSum S')).map mvPDvdEval).map (projLeftMat Unit Unit) :=
          SMS.Sub.monoE _ (grpOverBound_8 B ℓ mvPolyEqOne_9 mvPolyEqOne_16 _)
      _ = B.realize ℓ S ⊔ B.realize ℓ S' := by
          rw [SMS.Sub.hIdL, matrixEqFromCols, B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS,
              SMS.Sub.matEqS]
  unfold NumberFieldPrimesPlaceDegData.localReal at h ⊢
  rw [directSumSubmsEq_22] at h ⊢
  exact ENNReal.toReal_mono h (MSys.relBd _ _ hle)
/-- 改写后证明S'的上界。 -/
private theorem relBound_45 (B : NumberFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit)
    (h : B.globalReal (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞) :
    B.withZeroMultiplicative S S' ≤ B.globalDefect (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) := by
  have fin : ∀ ℓ : Nat.Primes, B.localReal ℓ (projLeftMat Unit Unit)
      ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.locJoinDefect ℓ S S' ≤
      Real.log ℓ * (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (matrixBound_146 B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have houseNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.locJoinDefect ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le houseNonneg hle) hsum
/-- 化简后证明maxAbs至多为一。 -/
private theorem univSupLeOne : maxAbs mvPDvdEval ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [mvPDvdEval]
/-- 改写后证明logCost的上界。 -/
private theorem logUnivLeLog_2 : logCost mvPDvdEval ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : mvPDvdEval = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := MatCalculus.cardBd11 (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := MatCalculus.cardBd11 (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, MatCalculus.matEqAdd9]
  exact_mod_cast add_le_add h₁ h₂
/-- 由线性关系推出SubCond_5。 -/
theorem subCond_2 : SubCond_5 := by
  intro A S S' hS hS'
  have hX : A.B.StepGen (S.directSum S') := SMS.GeneratedBy.dirSubmodules hS hS'
  have hSmSF2 : A.B.StepGen ((S.directSum S').map (matZ A.F mvPDvdEval)) := SMS.GeneratedBy.map _ hX
  have inj : Function.Injective mvPDvdEval.mulVec := fun x y e => by
    have := congrArg mvPolyAux_72.mulVec e
    simpa [mulVec_mulVec, mvPolyEqOne_9] using this
  have himgAux := A.dg.evalNe mvPDvdEval _ hX inj
  have hCutEqMin := A.dg.cut _ hSmSF2
  rw [directSumSubmsEq_22, directSumSubmsEq_19] at hCutEqMin
  rw [A.dg.directSum _ _ hS hS'] at himgAux
  have hUnfoldE := valNonneg29 A.B mvPDvdEval (S.directSum S')
  have hRelBoundEq_4 := relBound_45 A.B S S' (A.dg.summable (projLeftMat Unit Unit) _ hSmSF2)
  have hnorm : Real.log (maxAbs mvPDvdEval) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast univSupLeOne)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (FMS.valNonneg5 (S.directSum S')) hnorm
  have hrows := logUnivLeLog_2
  have oneLeLog_6 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have existsAdjoinRange_2 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have hFromCols := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at hCutEqMin
  simp only [SmMask.idlEqP]
  push_cast at hCutEqMin
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
end
end

/- P.M14609 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace CardIocSumNonpos
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero5 (A : SmMask) (q : Nat.Primes) (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero4 (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subE2, top]
  exact mul_eq_zero_of_right _ hn
/-- 化简后证明A.natNeEval2恒等式。 -/
theorem stepE5 (A : SmMask) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.natNeEval2 q).intE n = 0) : (A.natNeEval2 q).b y n = ∫ c, A.B.grpPrimes q (y.step c) n := by
  simp only [(A.natNeEval2 q).grpOver2 y hy n hn, NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
/-- 逐点验证sumSm2恒等式。 -/
theorem constEq_7 (A : SmMask) (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c : A.M.F) = L2F.const (max (min c a) (c + -(k : ℝ))) := by
  apply L2F.ext
  funext t
  rw [Ultralimits.AMAlg.step10, L2F.constEqBot, L2F.constEqBot, L2F.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith
/-- 逐步推得radius的上界。 -/
theorem subCenterLe (A : SmMask) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    radius (Ultralimits.AMAlg.sumSm2 a k y).negShift ≤ radius y.negShift := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have center : dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
    have e := L2F.distEqPow3 hm y (L2F.mom1 y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
  calc radius (Ultralimits.AMAlg.sumSm2 a k y).negShift
      ≤ dist (Ultralimits.AMAlg.sumSm2 a k y) (L2F.const
          (max (min (L2F.mom1 y) a) (L2F.mom1 y + -(k : ℝ)))) :=
        L2F.distBd72 hm _ _
    _ = dist (Ultralimits.AMAlg.sumSm2 a k y) (Ultralimits.AMAlg.sumSm2 a k (L2F.const (L2F.mom1 y) : A.M.F)) := by
        rw [constEq_7]
    _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
    _ = radius y.negShift := center
end CardIocSumNonpos
open CardIocSumNonpos in
/-- 逐点验证该结论。 -/
theorem subBound_19 (split : SummableNeTopOfTsumNeTop.SubStepCond) : PrimesIntegralEqCond_3 := by
  intro A q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.subBd6 Ultralimits.AMAlg.stepCond_5
  have hStepEqEq := split A y R hlab a L (fun S => A.idlEqP S) A.degEqZero A.degEqZero2
  have fEqSum := split A y R hlab a L (fun S => A.B.grpPrimes q S n) (subEqZero5 A q n) (subEqZero4 A q hn)
  have hIocEq : ∑ i ∈ Finset.Ioc a (a + L), A.idlEqP (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.sMonNonpos (hfin.2 _)
  refine ⟨⟨existsRangeAtTop, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_⟩, subCenterLe A _ _ y, ?_, ?_⟩
  · simp only [SmMask.D]
    linarith
  · intro P
    apply L2F.ext
    funext c
    rw [SmMask.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨l, hl, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.poly2 q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have hSumLeCardNsmulEq := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.poly2 q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulEq
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.poly2 q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.idlEqP (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpPrimes q (y.step (i : ℝ)) n := by
      simp only [SmMask.poly2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.grpPrimes q (y.step c) n) =
        Real.log q * (∫ c, A.B.grpPrimes q ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [SmMask.logAux_2, SmMask.D]
    rw [stepE5 A q existsRangeAtTop.1 hn, stepE5 A q hfin.1 hn]
    linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M41450 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
open APF RMA Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 改写后证明属于Finset.Ioc。 -/
private theorem iocEq_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]
/-- 改写后证明属于Finset.Ioc。 -/
private theorem iocEq_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl
/-- 改写后证明sumSm2恒等式。 -/
private theorem stepEq_31 {A : SmMask} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]
/-- 由线性关系推出SubStepCond。 -/
theorem supportMonomialNatAbs : SubStepCond := by
  intro A y R hy a L χ h₀ h₁
  have toExtAux_19 : BinFm.IntStep y (R + L + a.natAbs) := hy.lam2 (by omega)
  have hrM : BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega)
  have hyI := toExtAux_19.stepEqIoc χ h₀ h₁
  have hCircleMapEq_2 : ∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapEq_2
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCond_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exComputableCase.high _ hj', h₀]
    have hyS := iocEq_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocEqEq_2 := iocEq_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocEqEq := iocEq_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocEq_7 (fun i =>
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocEq_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [stepEq_31, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapEq_2).symm
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SumLeTsumH
/-- 由线性关系推出boundCondPrimesLog非负。 -/
theorem valueNonneg_120 (A : SmMask) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ S T) : 0 ≤ A.B.boundCondPrimesLog q S T := by
  have h' : Real.log q * A.B.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.locJoinDefect ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold NumberFieldPrimesPlaceDegData.boundCondPrimesLog NumberFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith
end SumLeTsumH
/-- 由线性关系推出PrimesSubCond_3。 -/
theorem valueNonnegSummable (deg : SummableNeTopOfTsumNeTop.SubCond_5) (summable : SummableNeTopOfTsumNeTop.SubSummableCond)
    (hAux_4 : SummableNeTopOfTsumNeTop.PrimesSubCond_7) : PrimesSubCond_3 := by
  intro A q n S T hS hT
  refine ⟨SumLeTsumH.valueNonneg_120 A q (summable A S T hS hT), ?_⟩
  have hdegAux := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (hAux_4 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold SmMask.poly2 NumberFieldPrimesPlaceDegData.boundCondPrimesLog
  linarith [hb, hdegAux]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
end

/- P.M35938 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesSubCond_6
/-- 改写后证明A.D恒等式。 -/
theorem mulEq_820 (A : SmMask) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • L2F.ofLatEl T) = -(x * A.idlEqP T) := by
  have h := A.natAbsEqMul2 x 0 (L2F.ofLatEl T)
  rw [L2F.natAbsEqX, A.degE] at h
  rw [h, mul_neg]
/-- 逐点验证A.natNeEval2恒等式。 -/
theorem rangeStepGrpOverEq (A : SmMask) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.natNeEval2 q).intE n = 0) :
    (A.natNeEval2 q).b (L2F.ofLatEl T) n = A.B.grpPrimes q T n := by
  rw [(A.natNeEval2 q).grpOver2 _ (ValBotLiminfLe.rangeStep_5 T) n h0]
  have htop : (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ⊤) n.pt.1 = 0 := by
    have h := (A.natNeEval2 q).T.card6 (ι := Unit) n.pt.2
    rw [SMS.Sub.nId] at h
    rw [(A.natNeEval2 q).subE2, h, show (A.natNeEval2 q).T.toLatSys.logIdx n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ⊥) n.pt.1 = 0 := by
    rw [(A.natNeEval2 q).subEqBot]
    exact (A.natNeEval2 q).T.subEqZero2 n.pt.2
  have e : (fun β => (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ((L2F.ofLatEl T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, htop, Set.indicator_of_notMem fun h : a ∈ Set.Ioc (0 : ℝ) 1 => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, hbot, Set.indicator_of_notMem fun h : a ∈ Set.Ioc (0 : ℝ) 1 => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
end PrimesSubCond_6
/-- 整理多项式得PrimesSubCond_6。 -/
theorem logPoly : PrimesSubCond_6 := by
  intro A q n T x h0
  have hb := (A.natNeEval2 q).natAbsEqMul x 0 (L2F.ofLatEl T) n
  rw [L2F.natAbsEqX] at hb
  rw [SmMask.logAux_2, SmMask.poly2, PrimesSubCond_6.mulEq_820, hb, PrimesSubCond_6.rangeStepGrpOverEq A q n T h0]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M15042 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF RMA Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesIntegralEqCond_5
/-- 由A.natNeEval2推出A.natNeEval2为零。 -/
theorem boundedDegreeMvPoly_7 (A : SmMask) (q : Nat.Primes) (n : A.X q) : (A.natNeEval2 q).b 0 n = 0 := by
  have h := (A.natNeEval2 q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h
/-- 整理多项式得差的上界。 -/
theorem polynomialLog_2 (A : SmMask) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n' := by
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := CSys.ClCmp.distUnit (T := (A.natNeEval2 q).T) (A.B.isPurerank q T).1 n n'
  rw [SmMask.poly2, SmMask.poly2, show A.idlEqP T + Real.log q * A.B.grpPrimes q T
      n - (A.idlEqP T + Real.log q * A.B.grpPrimes q T n') =
      Real.log q * (A.B.grpPrimes q T n - A.B.grpPrimes q T n') by ring, abs_mul, abs_of_nonneg diffExp]
  exact mul_le_mul_of_nonneg_left h diffExp
/-- 整理多项式得差的上界。 -/
theorem logDist (A : SmMask) (q : Nat.Primes) (n n' : A.X q) (hn : (A.natNeEval2 q).intE n = 0)
    (hn' : (A.natNeEval2 q).intE n' = 0) (y : A.M.F) :
    |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n') := by
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.natNeEval2 q).intgIdL y 0).2.2.2.2 n n' hn hn'
  rw [boundedDegreeMvPoly_7, boundedDegreeMvPoly_7, sub_zero, sub_zero, L2F.valEqZero42] at h
  rw [SmMask.logAux_2, SmMask.logAux_2, show A.D y - Real.log q *
      (A.natNeEval2 q).b y n - (A.D y - Real.log q * (A.natNeEval2 q).b y n') =
      -(Real.log q * ((A.natNeEval2 q).b y n - (A.natNeEval2 q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg diffExp]
  exact mul_le_mul_of_nonneg_left h diffExp
/-- 改写后证明差的上界。 -/
theorem distSubZero_2 (A : SmMask) (q : Nat.Primes) (n : A.X q) (hn : (A.natNeEval2 q).intE n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o := by
  have h := ((A.natNeEval2 q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.natNeEval2 q).intEqZero
  rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, sub_zero, sub_zero, PrimesSubCond_6.rangeStepGrpOverEq A q n S hn,
    PrimesSubCond_6.rangeStepGrpOverEq A q n T hn] at h
  have hc : dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
    refine (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one _ _).trans_eq ?_
    rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
end PrimesIntegralEqCond_5
/-- 由n'推出该结论。 -/
theorem hnPolyLog : PrimesIntegralEqCond_5 := fun A q n n' hn hn' =>
  ⟨PrimesIntegralEqCond_5.polynomialLog_2 A q n n', PrimesIntegralEqCond_5.logDist A q n n' hn hn',
      PrimesIntegralEqCond_5.distSubZero_2 A q n hn⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M81962 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 化简后证明交恒等式。 -/
private theorem comapMatEq (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.realize q (S ⊓ S') = A.B.realize q S ⊓ A.B.realize q S' := by
  classical
  simpa only [InfRows.matEqOne10, SMS.Sub.comapIffVal4] using A.B.realize_inf_comap q 1 S S'
/-- 用外延性验证A.B.localReal恒等式。 -/
private theorem matEqRel (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') =
      (A.B.pl q).T.rel (A.B.realize q (S ⊔ S')) (A.B.realize q S ⊔ A.B.realize q S') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumberFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS]
/-- 改写后证明并不等。 -/
private theorem relNe15 (A : SmMask) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.StepGen S)
    (hS' : A.StepGen S') : (A.B.pl q).T.rel (A.B.realize q (S ⊔ S')) (A.B.realize q S ⊔ A.B.realize q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S')
      (SMS.GeneratedBy.dirSubmodules hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← matEqRel]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])
/-- 化简后证明PrimesSubCond_7。 -/
theorem hSClosed : PrimesSubCond_7 := by
  intro A q S S' n hS hS'
  simp only [NumberFieldPrimesPlaceDegData.grpPrimes, NumberFieldPrimesPlaceDegData.locJoinDefect, comapMatEq]
  exact CSys.relLeS (A.B.isPurerank q S).1 (A.B.isPurerank q S').1 (A.B.isPurerank q _).1
    ((A.B.realize q).mono.le_map_sup S S') (relNe15 A q hS hS') n.pt.2
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
end
end

/- P.M59795 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubSummableCond
/-- 用外延性验证A.B.localReal恒等式。 -/
theorem matrixEqRel_3 (A : SmMask) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.directSum S') =
      (A.B.pl ℓ).T.rel (A.B.realize ℓ (S ⊔ S')) (A.B.realize ℓ S ⊔ A.B.realize ℓ S') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [NumberFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.directSumSubmsId,
      SMS.Sub.matEqS,
    SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.matEqS]
/-- 改写后证明对数恒等式。 -/
theorem logEqENNReal (A : SmMask) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.locJoinDefect ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.directSum S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrixEqRel_3]
  rfl
end SubSummableCond
/-- 化简后证明SubSummableCond。 -/
theorem finSummable : SubSummableCond := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.directSum S')
    (SMS.GeneratedBy.dirSubmodules h h')
  simpa only [SubSummableCond.logEqENNReal] using ENNReal.summable_toReal fin
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
end
end

/- P.M80086 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 逐点验证T.limTop2恒等式。 -/
private theorem appEq_41 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  have hX : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.scaleC _ _ hS)
  simp only [SMS.Sub.nId]
  rw [← a.scale g _ S hS, ← a.degLeN g hn (T.scaleC _ _ hS)]
  unfold CSys.comapNe
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]
/-- 改写后证明基数恒等式。 -/
private theorem unfoldAppEqEq (A : SmMask) (q : Nat.Primes) (g : APF.Ultralimits.sgEquiv) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.grpPrimes q (A.cardPos2 g T) (g • n) = A.B.grpPrimes q T n := by
  unfold NumberFieldPrimesPlaceDegData.grpPrimes
  rw [← A.B.localAct_realize q g Unit T]
  exact appEq_41 (A.B.localAct q) g (A.B.isPurerank q T).1.1 ((A.natNeEval2 q).T.L_le_C _ n.pt.2)
/-- 改写后证明该结论。 -/
theorem polynomialLog : PrimesSubgroupEquivCond_3 := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [SmMask.poly2, SmMask.poly2, A.cardPosEq g hT, unfoldAppEqEq]
  · rw [SmMask.logAux_2, SmMask.logAux_2]
    change A.D (A.toGsGeo.actFil g y) - Real.log q * (A.natNeEval2 q).b (A.toGsGeo.actFil g y) (g • n) = _
    rw [A.actAbsEq g hy, (A.placeEq q g y y n).2]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M53062 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
/-- 由subCond_2推出PrimesSubCond_3。 -/
theorem finSummableHSClosed : PrimesSubCond_3 :=
  valueNonnegSummable subCond_2 finSummable hSClosed
/-- 由subBound_19推出该结论。 -/
theorem subBound_26 : PrimesIntegralEqCond_3 := subBound_19 supportMonomialNatAbs
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTop
end

/- P.M96749 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求PrimePadicValNatCond等条件同时成立。 -/
def LogLog : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D ((APF.RMA.box (y) (z))) + 2000 * R * Real.log (2 * R)) ∧
    A.BelowA (fun P => dist (A.reduceFil P ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))) ^ 2)
        (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)
/-- 要求PrimePadicValNatCond等条件同时成立。 -/
def SubBelowCond : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
    PrimePadicValNatCond (fun ℓ => A.B.locJoinDefect ℓ U U') (4 - A.idlEqP U - A.idlEqP U') ∧
    A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊔ U') ∧ A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊓ U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U')
/-- 要求A.idlEqP的上界。 -/
def SupportMonomialStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ) (l : ℤ), A.IsFinGenerated y → BinFm.IntStep y R → -A.idlEqP (y.step l) ≤ A.D y
/-- 要求A.FamInter。 -/
def SupportMonomialDerivationCond : Prop :=
  ∀ (A : SmMask) (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFinGenerated y → BinFm.IntStep y R → A.FamInter R (A.d₀.D y) (A.B.derivationAux_8 y)
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M42406 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由A.M.Sub构造InrInlH3。 -/
abbrev InrInlH3 (A : SmMask) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.natNeEval2 ℓ).T.toSMS.Sub Unit
/-- 给出IsModularLattice的实例。 -/
instance (A : SmMask) : IsModularLattice (InrInlH3 A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩
variable {A : SmMask}
/-- 逐点定义cutWtGt。 -/
def cutWtGt (S : A.M.Sub Unit) : InrInlH3 A := (S, fun ℓ => A.B.realize ℓ S)
namespace InrInlH3
/-- 由A.natNeEval2构造index。 -/
def index (a : InrInlH3 A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ a.1) (a.2 ℓ)
/-- 汇集word、le等数据。 -/
structure ValH (a : InrInlH3 A) : Prop where
  word : A.StepGen a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.realize ℓ a.1
  fin : PrimesReal (index a)
end InrInlH3
/-- 逐点定义convA。 -/
def convA (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : InrInlH3 A :=
  NumRk10.conv r (fun j => cutWtGt (Y j)) (fun j => cutWtGt (Z j)) i
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
end

/- P.M99587 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求A.M.Sub等条件同时成立。 -/
def SubValuationCondCond : Prop :=
  ∀ A : SmMask, (∀ S : A.M.Sub Unit, A.StepGen S → InrInlH3.ValH (cutWtGt S)) ∧
    ∀ a b : InrInlH3 A, InrInlH3.ValH a → InrInlH3.ValH b → InrInlH3.ValH (a ⊔ b) ∧ InrInlH3.ValH (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (InrInlH3.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (InrInlH3.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (InrInlH3.index a ℓ).toReal + ∑' ℓ, w ℓ * (InrInlH3.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ a.1 b.1
/-- 要求属于Finset.Ioc。 -/
def SubPrimesCond_2 : Prop :=
  ∀ (A : SmMask) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, NumRk10.AntiTopInfLeRightLe r Y → NumRk10.AntiTopInfLeRightLe r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.StepGen (Y j) ∧ A.StepGen (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.StepGen S → A.StepGen S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (InrInlH3.index (convA r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i)
/-- 要求A.B.scalarIm恒等式。 -/
def PrimesScalarColumnImageCond : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → StepLog y δ R → StepLog z δ R →
    A.B.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal
/-- 要求属于Finset.Ioc。 -/
def SubPrimesCond : Prop :=
  ∀ (A : SmMask) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → StepLog y δ R → StepLog z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.StepGen S → A.StepGen S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.scalarIm ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ (((APF.RMA.box (y) (z))).step (i * δ))
/-- 要求和式的上界。 -/
def PrimesIntegralEqCond_2 : Prop :=
  ∀ (A : SmMask) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.IsFinGenerated y → A.IsFinGenerated z → StepLog y δ R → StepLog z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.natNeEval2 ℓ).intE n = 0 →
      (A.natNeEval2 ℓ).b y n + (A.natNeEval2 ℓ).b z n - A.B.scalarIm ℓ y z ≤ (A.natNeEval2 ℓ).b ((APF.RMA.box (y) (z))) n
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
end

/- P.M53901 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求A.BelowA等条件同时成立。 -/
def SubBelowCond_2 : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U')
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M11260 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
/-- 要求SubCond_5等条件同时成立。 -/
def SubCondCond_3 : Prop := SummableNeTopOfTsumNeTop.SubCond_5 ∧ SummableNeTopOfTsumNeTop.SubSummableCond ∧ SubBelowCond_2
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end

/- P.M00037 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 逐点定义relGrpOver_6。 -/
def relGrpOver_6 (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (((APF.RMA.box (y) (z))).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.realize ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))
/-- 要求A.B.scalarIm恒等式。 -/
def PrimesSupportMonomialCond_3 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), BinFm.IntStep y R → BinFm.IntStep z R →
    A.B.scalarIm ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (relGrpOver_6 A ℓ y z R i).toReal
/-- 要求relGrpOver_6等条件同时成立。 -/
def SupportMonomialSummableCond : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (i : ℤ), A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    (∀ ℓ, relGrpOver_6 A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (relGrpOver_6 A ℓ y z R i).toReal
/-- 要求PrimePadicValNatCond。 -/
def SupportMonomialScalarColumnImage : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D ((APF.RMA.box (y) (z))) + 2000 * R * Real.log (2 * R))
/-- 要求属于RLat.rel。 -/
def PrimesSupportMonomialCond_5 : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittField P)) (i : ℤ), A.IsFinGenerated y →
    A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    ∑ τ ∈ s, RLat.rel ((A.reduceFil ⟨P, τ⟩ ((APF.RMA.box (y) (z)))).step (i : ℝ)) (((APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z))).step (i : ℝ)) ≤
      A.dim * (relGrpOver_6 A P y z R i).toReal
/-- 要求属于p.1。 -/
def PrimesSupportMonomialCond_4 : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittField P)), A.IsFinGenerated y → A.IsFinGenerated z →
    BinFm.IntStep y R → BinFm.IntStep z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil ⟨P, τ⟩ ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z))) ≤
      A.dim * (2 * A.B.scalarIm P y z)
/-- 要求A.BelowA等条件同时成立。 -/
def SupportMonomialBelowCond : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    A.BelowA (fun P => dist (A.reduceFil P ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))) ^ 2) (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M14903 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesSupportMonomialCond_5
/-- 用外延性验证matZ恒等式。 -/
theorem finrankBoundEq_10 (A : SmMask) (π : A.prodMes) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (matZ (𝓞 A.F) t).map π.rkBd = matZ _ t := by
  ext k i
  simp
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 (A : SmMask) {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext k i
  simp
/-- 化简后证明A.B.red的上界。 -/
theorem redBd2 (A : SmMask) (π : A.prodMes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (matZ _ t) ≤ A.B.red π (S.map (matZ A.F t)) := by
  simpa only [finrankBoundEq_10, matrixEq_108] using A.B.pairMatrix π (matZ (𝓞 A.F) t) S
/-- 化简后证明A.B.realize的上界。 -/
theorem grpOverBound_8 (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.realize ℓ S).map t ≤ A.B.realize ℓ (S.map (matZ A.F t)) := by
  simpa only [A.B.matrixAux_101, matrixEq_108] using A.B.matrixSub_2 ℓ (matZ (𝓞 A.F) t) S
/-- 由matE112推出matZ恒等式。 -/
theorem castRingHomEq_5 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matZ R (mat76 ℤ f) = mat76 R f :=
  matE112 (Int.castRingHom R) f
/-- 改写后证明matZ恒等式。 -/
theorem transposeEq_3 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castRingHomEq_5 R]
  rfl
/-- 逐点验证matZ恒等式。 -/
theorem castOneGt (R : Type) [CommRing R] (J : Type) :
    matZ R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one
/-- 改写后证明A.B.red的上界。 -/
theorem redLeSubmSystem (A : SmMask) (π : A.prodMes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (SMS.Sub.pi S) ≤ SMS.Sub.pi fun j => A.B.red π (S j) := by
  rw [SMS.Sub.prodEqUniv fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => SMS.Sub.comapSmIff3.1 ?_
  have h := redBd2 A π (mat76 ℤ fun i : Unit => (i, j)) (SMS.Sub.pi S)
  rw [castRingHomEq_5, castRingHomEq_5] at h
  refine h.trans ((A.B.red π).mono (SMS.Sub.comapSmIff3.2 ?_))
  rw [SMS.Sub.prodEqUniv S]
  exact Finset.inf_le (Finset.mem_univ j)
/-- 用外延性验证A.B.realize的上界。 -/
theorem grpOverBound_13 (A : SmMask) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.realize ℓ (S j) ≤ (A.B.realize ℓ (SMS.Sub.pi S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (mat76 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, mat76]
  have inc : (S j).map (matZ A.F (mat76 ℤ fun i : Unit => (i, j)).transpose) ≤ SMS.Sub.pi S := by
    rw [transposeEq_3]
    exact SMS.Sub.matLeProdSubms S j
  have key := SMS.Sub.monoE (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((grpOverBound_8 A ℓ _ (S j)).trans ((A.B.realize ℓ).mono inc))
  rwa [SMS.Sub.hIdL, one, SMS.Sub.matEqS] at key
/-- 改写后证明属于s'。 -/
theorem resLeFinrank (A : SmMask) (P : Nat.Primes) (s' : Finset (A.psIdl →+* WittField P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.realize P (s.sup S)) (s.sup fun j => A.B.realize P (S j)) := by
  have h := A.B.polyIdBd P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SMS.Sub.pi fun j : s => S j)
  rw [castOneGt, SMS.Sub.smsEqUniv, Finset.univ_eq_attach, Finset.sup_attach s S, castOneGt] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.relBd _ ((SMS.Sub.monoE _ (redLeSubmSystem A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [SMS.Sub.smsEqUniv, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.relBd _ (Finset.sup_le fun j hj => grpOverBound_13 A P (fun j : s => S j) (⟨j, hj⟩ : s))
end PrimesSupportMonomialCond_5
open PrimesSupportMonomialCond_5 in
/-- 改写后证明该结论。 -/
theorem stepSupportMonomial (fin : SupportMonomialSummableCond) : PrimesSupportMonomialCond_5 := by
  intro A y z R P s' i xEqZero sr8 hy hz
  have step : ∀ {K : Type} [Field K] {M : FMS.{0} K} {y z : M.F}, BinFm.IntStep y R → BinFm.IntStep z R →
      ((APF.RMA.box (y) (z))).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (suppMonomialIff.2 hy).stepEqIcc one_pos (suppMonomialIff.2 hz) i
  have hfin := (fin A y z R i xEqZero sr8 hy hz).1 P
  rw [relGrpOver_6, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (resLeFinrank A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.polyE ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.polyE ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.polyE ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [SmMask.resEqRed, step hy hz, step (SmMask.suppRes _ hy) (SmMask.suppRes _ hz)]
  simp only [SmMask.resEqRed]
  refine (RLat.relBd _ (Finset.sup_mono_fun fun j _ => (A.polyE ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [RLat.rel, inf_eq_right.2 low, FMS.subCardEq, FMS.subCardEq, ← FMS.relEqSub low]
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M47155 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesScalarColumnImageCond
variable {A : SmMask} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
/-- 改写后证明交恒等式。 -/
theorem comapMatEq (S S' : A.M.Sub Unit) : A.B.realize ℓ (S ⊓ S') = A.B.realize ℓ S ⊓ A.B.realize ℓ S' := by
  have h := A.B.realize_inf_comap ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SMS.Sub.comapIffVal4] using h
/-- 改写后证明A.B.realize恒等式。 -/
theorem subEqBot : A.B.realize ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot]
/-- 逐点验证cutWtGt恒等式。 -/
theorem subEqBot13 : cutWtGt (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => subEqBot ℓ)
/-- 由A.B.realize推出Monotone。 -/
theorem monotoneSub2 : Monotone (cutWtGt : A.M.Sub Unit → InrInlH3 A) := fun _ _ h => ⟨h, fun ℓ => (A.B.realize ℓ).mono h⟩
/-- 改写后证明AntiTopInfLeRightLe。 -/
theorem monotoneAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumRk10.AntiTopInfLeRightLe r Y) :
    NumRk10.AntiTopInfLeRightLe r fun j => cutWtGt (Y j) :=
  ⟨monotoneSub2.comp_antitone hY.anti, fun j => monotoneSub2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot13]⟩
/-- 由定义得convA恒等式。 -/
theorem convE {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (convA r Y Z i).1 = NumRk10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.1) (fun _ _ => rfl) rfl
/-- 化简后证明convA恒等式。 -/
theorem convEqIcc {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convA r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.realize ℓ (Y j ⊓ Z (i - j)) := by
  simp only [comapMatEq]
  exact Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.2 ℓ) (fun _ _ => rfl) rfl
/-- 用下确界定义relOver9。 -/
def relOver9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (((APF.RMA.box (y) (z))).step c)) (s.sup fun a => A.B.realize ℓ (y.step a ⊓ z.step (c - a)))
/-- 由定义得A.B.scalarIm恒等式。 -/
theorem scalarEqReal (y z : A.M.F) : A.B.scalarIm ℓ y z = ∫ c, (relOver9 ℓ y z c).toReal := rfl
/-- 改写后证明relOver9恒等式。 -/
theorem conv2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) (c : ℝ) : relOver9 ℓ y z c =
    (convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [relOver9, InrInlH3.index, convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.natNeEval2 ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.step27 hδ, le_refl]
  · refine ((A.B.realize ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ, comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ
end PrimesScalarColumnImageCond
open PrimesScalarColumnImageCond in
/-- 由整数约束推出该结论。 -/
theorem hyLeRfl_2 : PrimesScalarColumnImageCond := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal, conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.natNeEval2 ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.realize ℓ).mono (le_top.trans hy'.ge))
      ((A.B.realize ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE, NumRk10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
end

/- P.M66437 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubValuationCondCond
variable {A : SmMask}
/-- 化简后证明交恒等式。 -/
theorem comapMatEq (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.realize ℓ (S ⊓ S') = A.B.realize ℓ S ⊓ A.B.realize ℓ S' := by
  have h1 : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, SMS.Sub.comapIffVal4] using A.B.realize_inf_comap ℓ 1 S S'
/-- 用外延性验证A.B.localReal恒等式。 -/
theorem matEqRel2 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') =
      (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (S ⊔ S')) (A.B.realize ℓ S ⊔ A.B.realize ℓ S') := by
  have : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matZ]
  rw [NumberFieldPrimesPlaceDegData.localReal, this, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.directSumSubmsId]
  simp only [SMS.Sub.matEqS]
/-- 化简后证明PrimesReal。 -/
theorem relGt_8 {S S' : A.M.Sub Unit} (h : A.StepGen S) (h' : A.StepGen S') :
    PrimesReal fun ℓ => (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (S ⊔ S')) (A.B.realize ℓ S ⊔ A.B.realize ℓ S') := by
  simp only [← matEqRel2]
  exact A.dg.summable _ _ (SMS.GeneratedBy.dirSubmodules h h')
/-- 由A.natNeEval2推出cutWtGt为零。 -/
theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutWtGt S).index ℓ = 0 :=
  (A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl
/-- 由mono推出cutWtGt。 -/
theorem val12 {S : A.M.Sub Unit} (h : A.StepGen S) : (cutWtGt S).ValH :=
  ⟨h, fun _ => le_rfl, PrimesReal.aevalIff.mono fun ℓ => (indexEqZero S ℓ).le⟩
variable {a b : InrInlH3 A}
/-- 改写后证明交恒等式。 -/
theorem indexEq_11 (ha : a.ValH) (hb : b.ValH) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (a.1 ⊔ b.1)) (A.B.realize ℓ a.1 ⊔ A.B.realize ℓ b.1) := by
  have hle : A.B.realize ℓ a.1 ⊔ A.B.realize ℓ b.1 ≤ A.B.realize ℓ (a.1 ⊔ b.1) := (A.B.realize ℓ).mono.le_map_sup _ _
  simp only [InrInlH3.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [comapMatEq, (A.natNeEval2 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.natNeEval2 ℓ).T.rel5 (ha.le ℓ) (hb.le ℓ), add_comm]
/-- 由sup推出ValH。 -/
theorem ValH.smEqTop (ha : a.ValH) (hb : b.ValH) : (a ⊔ b).ValH where
  word := SMS.GeneratedBy.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.realize ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (indexEq_11 ha hb ℓ).le
/-- 由inf推出ValH。 -/
theorem ValH.degLeN (ha : a.ValH) (hb : b.ValH) : (a ⊓ b).ValH where
  word := SMS.GeneratedBy.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (comapMatEq ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (indexEq_11 ha hb ℓ).le
/-- 改写后证明和式恒等式。 -/
theorem indexEq_6 (ha : a.ValH) (hb : b.ValH) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ a.1 b.1 := by
  have hs := relGt_8 ha.word hb.word
  have hsup := ValH.smEqTop ha hb
  have hinf := ValH.degLeN ha hb
  rw [← (hsup.fin.summGtToReal hw).tsum_add (hinf.fin.summGtToReal hw),
    ← (ha.fin.summGtToReal hw).tsum_add (hb.fin.summGtToReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summGtToReal hw).add (hb.fin.summGtToReal hw)).tsum_add (hs.summGtToReal hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.comapTop ℓ) (hinf.fin.comapTop ℓ),
    indexEq_11 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).comapTop ℓ) (hs.comapTop ℓ),
    ENNReal.toReal_add (ha.fin.comapTop ℓ) (hb.fin.comapTop ℓ), mul_add, mul_add]
  rfl
end SubValuationCondCond
open SubValuationCondCond in
/-- 由val12推出SubValuationCondCond。 -/
theorem valuationCondValuation : SubValuationCondCond := fun _ =>
  ⟨fun _ h => val12 h, fun _ _ ha hb =>
    ⟨ValH.smEqTop ha hb, ValH.degLeN ha hb, fun _ _ hw => indexEq_6 ha hb hw⟩⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
end

/- P.M55291 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubPrimesCond
variable {A : SmMask}
/-- 由整数约束推出InrInlH3.ValH。 -/
theorem convVal (good : SubValuationCondCond) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.StepGen (Y j) ∧ A.StepGen (Z j)) (i : ℤ) : InrInlH3.ValH (convA r Y Z i) := by
  have hNeA : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold convA NumRk10.conv
  rw [← Finset.sup'_eq_sup hNeA]
  exact Finset.sup'_induction hNeA _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1
/-- 改写后证明HasSum。 -/
theorem hasGtIm (good : SubValuationCondCond) (cellA : PrimesScalarColumnImageCond) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : StepLog y δ R) (hz : StepLog z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.scalarIm ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((convVal good (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) i).fin.summGtToReal
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [cellA A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]
end SubPrimesCond
open SubPrimesCond in
/-- 清分母后证明SubPrimesCond。 -/
theorem hyLeRfl (good : SubValuationCondCond) (polyLeLog : SubPrimesCond_2) (cellA : PrimesScalarColumnImageCond) : SubPrimesCond := by
  intro A y z δ R hδ hR xEqZero sr8 hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  obtain ⟨q, hq, hcountA⟩ := mulLeLog ((one_le_div hδ).2 hR)
  have hDistEqHcover := polyLeLog A hY hZImpl hq (hy'.trans hz'.symm) (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have hMulLeMulOfNonnegLeftEq_25 := mul_le_mul_of_nonneg_left hDistEqHcover hδ.le
  simp only [(hasGtIm good cellA hδ xEqZero sr8 hy hz hw).tsum_eq, hy.stepEqIcc hδ hz]
  simp only [NumRk10.conv, mul_sub, mul_add] at hMulLeMulOfNonnegLeftEq_25
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
end

/- P.M46197 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubBelowCond_2
/-- 用外延性验证matZ恒等式。 -/
theorem mat150 (K : Type) [CommRing K] :
    matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp
/-- 改写后证明A.B.localReal不等。 -/
theorem matNe (A : SmMask) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.StepGen U) (h' : A.StepGen U') :
    A.B.localReal P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') (SMS.GeneratedBy.dirSubmodules h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
/-- 改写后证明A.B.localReal恒等式。 -/
theorem matrixEqRel_4 (A : SmMask) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localReal P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') =
      (A.B.pl P).T.rel (A.B.realize P (U ⊔ U')) (A.B.realize P U ⊔ A.B.realize P U') := by
  rw [NumberFieldPrimesPlaceDegData.localReal, mat150, SMS.Sub.directSumSubmsId, A.B.realize_directSum, SMS.Sub.directSumSubmsId]
  simp only [SMS.Sub.matEqS]
/-- 改写后证明并恒等式。 -/
theorem polynomialEqEqFinrankBound_2 (A : SmMask) (P : A.prodMes) (U U' : A.M.Sub Unit) :
    RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U') =
      ((A.rkBd P).M.rel (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')).toReal := by
  have le : A.polyE P U ⊔ A.polyE P U' ≤ A.polyE P (U ⊔ U') := (A.polyE P).mono.le_map_sup U U'
  rw [FMS.subE3 le, FMS.relEqSub le]
/-- 由线性关系推出交恒等式。 -/
theorem polynomialEqEq_30 (A : SmMask) (P : A.prodMes) (U U' : A.M.Sub Unit) :
    RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U') =
      RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U') := by
  have le₁ : A.polyE P U ⊔ A.polyE P U' ≤ A.polyE P (U ⊔ U') := (A.polyE P).mono.le_map_sup U U'
  have le₂ : A.polyE P (U ⊓ U') ≤ A.polyE P U ⊓ A.polyE P U' := (A.polyE P).mono.map_inf_le U U'
  rw [RLat.supInfCommEq, FMS.subE3 le₁, FMS.subE3 le₂]
  have above := RLat.val_sup_add_val_inf U U'
  have below := RLat.val_sup_add_val_inf (A.polyE P U) (A.polyE P U')
  simp only [FMS.subCardEq, A.rank_red] at above below ⊢
  linarith
/-- 改写后证明属于RLat.rkDist。 -/
theorem infLeHt (A : SmMask) {U U' : A.M.Sub Unit} (h : A.StepGen U) (h' : A.StepGen U') (P : Nat.Primes)
    (s : Finset (A.psIdl →+* WittField P)) :
    ∑ τ ∈ s, RLat.rkDist (A.polyE ⟨P, τ⟩ (U ⊔ U')) (A.polyE ⟨P, τ⟩ U ⊔ A.polyE ⟨P, τ⟩ U') ≤ A.dim * A.B.locJoinDefect P U U' := by
  have bound := A.B.polyIdBd P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U')
  have fin := matNe A P h h'
  rw [← NumberFieldPrimesPlaceDegData.localReal] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    matrixEqRel_4] at real
  simp only [mat150, SMS.Sub.directSumSubmsId, A.B.red_directSum, SMS.Sub.matEqS] at real
  rw [Finset.sum_congr rfl fun τ _ => polynomialEqEqFinrankBound_2 A ⟨P, τ⟩ U U']
  exact real
end SubBelowCond_2
open SubBelowCond_2 in
/-- 化简后证明SubBelowCond_2。 -/
theorem supBelow : SubBelowCond_2 := by
  intro A U U' h h'
  have sup : A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') :=
    ⟨fun P => by simp only [polynomialEqEqFinrankBound_2]; exact ENNReal.toReal_nonneg, infLeHt A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [polynomialEqEq_30] using sup
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end
