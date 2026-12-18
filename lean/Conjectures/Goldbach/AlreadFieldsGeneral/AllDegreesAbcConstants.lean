import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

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

/- P.M26866 -/
/- 构造带有素数处作用的算术高斯几何。 -/
section
namespace APF
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
/-- 改写后证明所需的s存在。 -/
theorem mulEqFactorial_2 [Fintype κ] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ (s : Matrix ι κ ℤ) (q : ℤ), q ≠ 0 ∧ s * t = q • (1 : Matrix ι ι ℤ) := by
  refine ⟨(tᵀ * t).adjugate * tᵀ, (tᵀ * t).det, fun h => ?_, by rw [Matrix.mul_assoc, adjugate_mul]⟩
  obtain ⟨v, hvAux, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  refine hvAux (ht ?_)
  rw [mulVec_zero, ← dotProduct_self_eq_zero, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0,
    zero_dotProduct]
/-- 用归纳法证明该结论。 -/
theorem hdiagDiagonal (P : Matrix ι ι ℤ → Prop) (one : P 1)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (trans : ∀ i j c, i ≠ j → P (transvection i j c))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    (cancel : ∀ (c : ℤ) a, c ≠ 0 → a.det ≠ 0 → P (c • 1) → P (c • a) → P a)
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  have hdiag : ∀ d : ι → ℤ, (∀ i, d i ≠ 0) → P (diagonal d) := fun d hd => by
    have : ∀ s : Finset ι, P (diagonal fun i => if i ∈ s then d i else 1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using one
      | insert i s hi ih =>
        have := mul _ _ ?_ ?_ (diag i (d i) (hd i)) ih
        · rw [diagonal_mul_diagonal] at this
          convert this using 3 with k
          by_cases hk : k = i <;> simp [hk, hi]
        · simp [Finset.prod_update_of_mem, hd]
        · rw [det_diagonal]
          exact Finset.prod_ne_zero_iff.2 fun k _ => by split_ifs <;> simp [hd]
    simpa using this Finset.univ
  have hdetAux : ∀ (a : Matrix ι ι ℤ) (c : ℤ) (m : Matrix ι ι ℚ), c ≠ 0 → m.det ≠ 0 →
      a.map (Int.castRingHom ℚ) = (c : ℚ) • m → a.det ≠ 0 := fun a c m hc hm e h => by
    have := (Int.castRingHom ℚ).map_det a
    rw [h, map_zero, RingHom.mapMatrix_apply, e, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hc)) hm this.symm
  have main := diagonal_transvection_induction_of_det_ne_zero
    (fun m : Matrix ι ι ℚ => ∃ (c : ℤ) (a : Matrix ι ι ℤ), c ≠ 0 ∧ a.map (Int.castRingHom ℚ) = (c : ℚ) • m ∧ P a)
    (p.map (Int.castRingHom ℚ)) (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.2 hp) ?_ ?_ ?_
  · obtain ⟨c, a, hc, e, ha⟩ := main
    have : a = c • p := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [map_apply, Matrix.smul_apply, eq_intCast, smul_eq_mul] at this ⊢
      exact_mod_cast this
    exact cancel c p hc hp (by simpa [smul_one_eq_diagonal] using hdiag (fun _ => c) fun _ => hc) (this ▸ ha)
  · intro D hD
    obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) D
    choose d hd using hint
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    refine ⟨c, diagonal d, hc0, ?_, hdiag d fun i h => ?_⟩
    · rw [diagonal_map (map_zero _), ← diagonal_smul]
      congr 1
      funext i
      simpa using hd i
    · have := hd i
      rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
      simp [h, hc0, hD i] at this
  · rintro ⟨i, j, hij, x⟩
    have hb : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 x.den_nz
    have h₁ : ∀ k, Function.update (fun _ => (x.den : ℤ)) i 1 k ≠ 0 := fun k => by
      by_cases hk : k = i <;> simp [hk]
    have h₂ : (diagonal (Function.update (1 : ι → ℤ) i x.den)).det ≠ 0 := by
      simp [Finset.prod_update_of_mem]
    have h₃ : (transvection i j x.num).det ≠ 0 := by simp [det_transvection_of_ne i j hij]
    refine ⟨x.den, _, hb, ?_, mul _ _ (by simpa [Finset.prod_ne_zero_iff] using h₁)
      (by rw [det_mul]; exact mul_ne_zero h₃ h₂)
      (hdiag _ h₁) (mul _ _ h₃ h₂ (trans i j x.num hij) (diag i x.den hb))⟩
    ext k l
    simp only [TransvectionStruct.toMatrix, transvection, map_apply, diagonal_mul, mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, single_apply, Matrix.smul_apply, Function.update_apply, eq_intCast, smul_eq_mul, Pi.one_apply]
    by_cases hk : k = i <;> by_cases hl : l = i <;> by_cases hl' : l = j <;>
      simp [hk, hl, hl', hij, hij.symm, @eq_comm _ i, @eq_comm _ j, mul_comm, Rat.mul_den_eq_num]
  · rintro m m' hm hm' ⟨c, a, hc, e, ha⟩ ⟨c', a', hc', e', ha'⟩
    refine ⟨c * c', a * a', mul_ne_zero hc hc', ?_, mul _ _ (hdetAux a c m hc hm e) (hdetAux a' c' m' hc' hm' e') ha ha'⟩
    rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Int.cast_mul]
end APF
end

/- P.M58324 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Finset
namespace APF.Ultralimits.PrimesCard2
/-- 由线性关系推出基数的上界。 -/
theorem filterLeMul_3 (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) (f : ℕ → ℝ) (h0 : ∀ P ∈ S, 0 ≤ f P) {T ε : ℝ}
    (hε : 0 < ε) (h : ∑ P ∈ S, f P * Real.log P ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  have hlowAux : ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤
      ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    obtain ⟨err14, hf⟩ := mem_filter.1 hP
    exact mul_le_mul hf.le (logBd26 (hS P err14)) (by norm_num) (h0 P err14)
  have hsub : ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P ≤ ∑ P ∈ S, f P * Real.log P :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P hP _ =>
      mul_nonneg (h0 P hP) (Real.log_natCast_nonneg P)
  rw [le_div_iff₀ hε]
  linarith
/-- 用归纳法证明所需的B存在。 -/
theorem subLeRexp {α : Type*} [DecidableEq α] (f : α → ℝ) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (hf : ∀ a ∈ S, f a ≤ L) (hS : T ≤ ∑ a ∈ S, f a) : ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp at hS ⊢; exact ⟨by linarith, hT⟩⟩
  | insert a S ha ih =>
    by_cases h : T ≤ ∑ b ∈ S, f b
    · obtain ⟨B, hB, hENNRealGt⟩ := ih (fun b hb => hf b (mem_insert_of_mem hb)) h
      exact ⟨B, hB.trans (subset_insert _ _), hENNRealGt⟩
    · rw [sum_insert ha] at hS
      exact ⟨S, subset_insert _ _, by linarith [hf a (mem_insert_self _ _)], (not_le.1 h).le⟩
/-- 改写后证明所需的Q存在。 -/
theorem pairwiseEqK {α : Type*} [DecidableEq α] (S : Finset α) {m k : ℕ} (h : m * k ≤ S.card) :
    ∃ Q : Fin m → Finset α, (∀ b, Q b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (Q b) (Q b')) ∧ ∀ b, (Q b).card = k := by
  obtain ⟨e⟩ : Nonempty (Fin m × Fin k ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hinj : Function.Injective fun p => (e p : α) := Subtype.val_injective.comp e.injective
  refine ⟨fun b => univ.image fun j => (e (b, j) : α), fun b a ha => ?_, fun b b' hNeA => ?_, fun b => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact (e (b, j)).2
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j', -, hj⟩ := mem_image.1 ha'
    exact hNeA (congrArg Prod.fst (hinj hj)).symm
  · rw [card_image_of_injective _ fun j j' hj => (Prod.ext_iff.1 (hinj hj)).2]
    simp
/-- 由线性关系推出所需的B存在。 -/
theorem pairwiseLeLog (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (diffExp : ∀ P ∈ S, Real.log P ≤ L) (m : ℕ) (hcard : m * (2 * T + 1) ≤ S.card) :
    ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      ∀ b, T - L ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ T := by
  have hk : m * ⌈2 * T⌉₊ ≤ S.card := by
    have : ((m * ⌈2 * T⌉₊ : ℕ) : ℝ) ≤ m * (2 * T + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by linarith)).le (Nat.cast_nonneg _)
    exact_mod_cast this.trans hcard
  obtain ⟨Q, hAddLeS, hdisj, hQ⟩ := pairwiseEqK S hk
  have hENNRealGt : ∀ b, T ≤ ∑ P ∈ Q b, Real.log P := fun b => by
    have h1 := card_nsmul_le_sum (Q b) (fun P => Real.log P) (1 / 2) fun P hP => logBd26 (hS P (hAddLeS b hP))
    rw [hQ b, nsmul_eq_mul] at h1
    linarith [Nat.le_ceil (2 * T)]
  choose B hIsCoprimeEqOfMulLeftRight hB using fun b =>
    subLeRexp (fun P : ℕ => Real.log P) hT hL (Q b) (fun P hP => diffExp P (hAddLeS b hP)) (hENNRealGt b)
  refine ⟨B, fun b => (hIsCoprimeEqOfMulLeftRight b).trans (hAddLeS b), fun b b' hNeA => (hdisj hNeA).mono (hIsCoprimeEqOfMulLeftRight b) (hIsCoprimeEqOfMulLeftRight b'), fun b => ?_⟩
  rw [Nat.cast_prod, Real.log_prod fun P hP => by exact_mod_cast (hS P (hAddLeS b (hIsCoprimeEqOfMulLeftRight b hP))).ne_zero]
  exact hB b
end APF.Ultralimits.PrimesCard2
end

/- P.M48689 -/
/- 研究高度估计所需的辅助条件。 -/
section
open UniqueFactorizationMonoid
namespace APF.PPM.RadicalEqProdPrimeFactorsRadical
variable {r m : ℕ}
/-- 按条件分段定义idlInc。 -/
def idlInc (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
/-- 按条件分段定义pNeDeg。 -/
def pNeDeg (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
/-- 取ex为if j = 0 then r else j。 -/
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
/-- 以乘积定义zRange。 -/
def zRange (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with idlInc r (m.factorization l) = j, l ^ pNeDeg r (m.factorization l)
/-- 用外延性验证幂至少为一。 -/
theorem mulMemBall (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩
/-- 化简后证明ex恒等式。 -/
private theorem idealInclusionEq_17 {v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧ pNeDeg r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, pNeDeg, h, ↓reduceDIte, ↓reduceIte, this, and_self]
/-- 化简后证明ex恒等式。 -/
private theorem idealInclusionEq_14 {v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ pNeDeg r v = v / r := by
  simp only [ex, idlInc, pNeDeg, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
/-- 改写后证明乘积的上界。 -/
private theorem idealInclusionLeV {v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * pNeDeg r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
/-- 由线性关系推出乘积的上界。 -/
private theorem mulLeIdealInclusion (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * pNeDeg r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith
/-- 由Finset.prod_pos推出zRange为正。 -/
theorem clsPos (j : Fin (r ^ 2 + 1)) : 0 < zRange r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _
/-- 由pos_of_ne_zero推出m.factorization为正。 -/
private theorem factorizationPos {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)
/-- 改写后证明zRange。 -/
theorem powDvdM (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [zRange, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (idealInclusionLeV (factorizationPos hl'))
/-- 由dvd_pow_self推出zRange。 -/
theorem clsDvdNatAbs (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (mulMemBall hr j).1)).trans (powDvdM hm j)
/-- 由定义得Nat.Coprime。 -/
theorem coprimeAux_4 {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (zRange r m j) (zRange r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')
/-- 整理多项式得对数恒等式。 -/
private theorem logEqPrimeFactors_3 (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (zRange r m j) * g j =
    ∑ l ∈ m.primeFactors, g (idlInc r (m.factorization l)) * pNeDeg r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => idlInc r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zRange, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'
/-- 验证对数恒等式。 -/
private theorem logEqPrimeFactors (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m
/-- 改写后证明对数恒等式。 -/
private theorem logEqPrimeFactors_2 (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']
/-- 改写后证明对数的上界。 -/
theorem logBound_66 : ∑ j, Real.log (zRange r m j) * ex r j ≤ Real.log m := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast idealInclusionLeV (factorizationPos hl)
/-- 由线性关系推出对数的上界。 -/
theorem logBound_234 (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (zRange r m j) * ((ex r j : ℝ) - 1) := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors_2, logEqPrimeFactors, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (mulLeIdealInclusion hr (factorizationPos hl)) (Real.log_natCast_nonneg l)
  linarith
/-- 改写后证明对数恒等式。 -/
theorem logEq_55 {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']
end APF.PPM.RadicalEqProdPrimeFactorsRadical
end

/- P.M07174 -/
/- 研究高度估计所需的辅助条件。 -/
section
open UniqueFactorizationMonoid
namespace APF
/-- 要求所需的K存在。 -/
def RationalAbcWithUnspecifiedConstant : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)
end APF
end

/- P.M71087 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
/-- 要求所需的K存在。 -/
def QualitativeNaturalAbc : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt ε K
/-- 要求所需的K存在。 -/
def ComputableNaturalAbc : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)
variable {F : Type} [Field F] [NumberField F]
/-- 由比值定义ht。 -/
noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F
/-- 以求和定义logarithmicRadical。 -/
noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
/-- 要求ht的上界。 -/
def RelativeInequalityAt (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + log |(discr F : ℝ)|)
/-- 要求所需的A存在。 -/
def RelativeInequalityAllDegreesAt (ε : ℝ) : Prop := ∀ d, ∃ A, RelativeInequalityAt d ε A
/-- 要求该结论。 -/
def UniformCore : Prop := ∀ ε > 0, RelativeInequalityAllDegreesAt ε
/-- 要求所需的A存在。 -/
def ComputableRelativeAbc : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (A d n)
/-- 要求所需的ε存在。 -/
def ComputableRelativeAbcFixedExponent : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, RelativeInequalityAt d ε (A d)
end AbcStatement
end
end

/- P.M24050 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
section
namespace AbcStatement
open NumberField Real Module
/-- 要求ht的上界。 -/
def SharpInequalityAtCore (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C
/-- 要求所需的C存在。 -/
def SharpInequalityAtCond : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAtCore d ε C
/-- 要求所需的C存在。 -/
def ComputableSharpInequalityAtCond : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ,
    SharpInequalityAtCore d (1 / (n + 1)) (C d n)
end AbcStatement
end
end

/- P.M57941 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module
/-- 取对数定义logRootDiscriminant。 -/
def logRootDiscriminant (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F
/-- 取对数定义sizeMvPoly。 -/
def sizeMvPoly (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + logRootDiscriminant F)
/-- 要求RelativeInequalityAt。 -/
def RelativeInequality (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement.RelativeInequalityAt d (1 / (n + 1)) (A n)
/-- 以求和定义truncatedRadical。 -/
def truncatedRadical {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
end Arithmetic.AllDegreesForm
end
end

/- P.M83699 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace
/-- 要求所需的m存在。 -/
def ArithAllDegreesFormCond_5 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m
/-- 要求所需的x存在。 -/
def NormedAddCommGroupInnerProduct_8 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d →
      LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i,
        ‖InnerProductSpace.gramSchmidt ℝ b i‖
/-- 要求范数的上界。 -/
def SubmSpanCond_26 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖
/-- 要求所需的b'存在。 -/
def NormedAddCommGroupInnerProduct_11 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range b) ∧
      SubmSpanCond_26 b'
/-- 要求范数的上界。 -/
def NormedAddCommGroupInnerProduct_12 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ),
      LinearIndependent ℝ b →
    SubmSpanCond_26 b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ
/-- 要求范数的上界。 -/
def NormedAddCommGroupInnerProduct_10 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    SubmSpanCond_26 b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖
/-- 要求所需的x存在。 -/
def NormedAddCommGroupInnerProduct_17 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4
/-- 要求两项条件等条件同时成立。 -/
def ArithAllDegreesFormCond_18 {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0
/-- 要求所需的U存在。 -/
def MatrixCastCond_3 : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), ArithAllDegreesFormCond_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
      ArithAllDegreesFormCond_18 U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d
section Field
variable (F : Type) [Field F] [NumberField F]
/-- 用指数函数定义finrankExp。 -/
def finrankExp : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)
/-- 取对数定义expLog。 -/
def expLog : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)
/-- 汇集normLeHeight、hReprLeExpLog等数据。 -/
structure BasisFinrankHouseGramSchmidtData (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  normLeHeight : ∀ j, house ((ω j : 𝓞 F) : F) ≤ expLog F * Real.exp (logRootDiscriminant F)
  hReprLeExpLog : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ expLog F * house (a : F)
end Field
/-- 要求所需的u存在。 -/
def NumberFieldFractionalIdealCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F,
        ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ finrankExp F * N w
/-- 要求所需的u存在。 -/
def NumberFieldFractionalIdealCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp F * N w ≤ w u ∧ w u ≤ 3 * finrankExp F * N w
/-- 要求所需的c存在。 -/
def NumberFieldInfinitePlaceCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExp F * w (u : F)
/-- 要求所需的ω存在。 -/
def NumberFieldCond_13 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, BasisFinrankHouseGramSchmidtData F ω
/-- 按条件分段定义phaseAux。 -/
def phaseAux {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0
/-- 由比值定义CardCarrier_2。 -/
abbrev CardCarrier_2 (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}
end Arithmetic.AllDegreesForm
end
end

/- P.M26075 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
section
namespace AbcStatement
/-- 要求NaturalInequalityAt。 -/
def NaturalAbcWithCoarseTower : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)
/-- 要求RelativeInequalityAt。 -/
def RelativeAbcWithCoarseTower : Prop := ∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)
end AbcStatement
end
end

/- P.M51471 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 用归纳法证明两项为零。 -/
private lemma valueEqZero_685 {s : Set E} {v x : E} (hx : x ∈ span ℝ s)
    (h : ∀ y ∈ s, ⟪y, v⟫_ℝ = 0) : ⟪x, v⟫_ℝ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]
/-- 改写后证明属于span。 -/
private lemma gramSchmidtMemSpan {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (f : ι → E) (n : ι) :
    f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n]
  nth_rw 1 [gramSchmidt_def'' ℝ f n]
  rw [add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hk)))
/-- 改写后证明gramSchmidt恒等式。 -/
private lemma gramSchmidtEqV {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (f : ι → E) (n : ι) (v : E) (h₁ : f n - v ∈ span ℝ (f '' Set.Iio n))
    (h₂ : ∀ x ∈ f '' Set.Iio n, ⟪x, v⟫_ℝ = 0) : gramSchmidt ℝ f n = v := by
  have hg : ∀ x ∈ f '' Set.Iio n, ⟪x, gramSchmidt ℝ f n⟫_ℝ = 0 := by
    rintro _ ⟨k, hk, rfl⟩
    rw [real_inner_comm]
    exact gramSchmidt_inv_triangular ℝ f hk
  have hd : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    convert sub_mem h₁ (gramSchmidtMemSpan f n) using 1
    abel
  have h0 : ⟪gramSchmidt ℝ f n - v, gramSchmidt ℝ f n - v⟫_ℝ = 0 := by
    rw [inner_sub_right, valueEqZero_685 hd hg, valueEqZero_685 hd h₂,
      sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
/-- 分情形证明gramSchmidt恒等式。 -/
theorem gramSchmidtEq {d : ℕ} (b : Fin (d + 1) → E) (i : Fin d) :
    gramSchmidt ℝ b i.succ = gramSchmidt ℝ
        (fun j : Fin d => b j.succ - (⟪b 0, b j.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0) i := by
  set c : Fin d → E := fun j => b j.succ - (⟪b 0, b j.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0 with hc
  have hc0 : ∀ j, ⟪b 0, c j⟫_ℝ = 0 := by
    intro j
    by_cases h : b 0 = 0
    · simp [hc, h]
    · have hn : ‖b 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
      simp only [hc, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ hn, sub_self]
  have hb : ∀ k : Fin d, b k.succ = c k + (⟪b 0, b k.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0 := by
    intro k
    simp [hc]
  have h0 : b 0 ∈ span ℝ (b '' Set.Iio i.succ) := subset_span ⟨0, Fin.succ_pos i, rfl⟩
  have hg0 : ⟪b 0, gramSchmidt ℝ c i⟫_ℝ = 0 := by
    rw [real_inner_comm]
    refine valueEqZero_685 (gramSchmidt_mem_span ℝ c le_rfl) ?_
    rintro _ ⟨j, -, rfl⟩
    rw [real_inner_comm]
    exact hc0 j
  apply gramSchmidtEqV
  · have hK : span ℝ (c '' Set.Iio i) ≤ span ℝ (b '' Set.Iio i.succ) := by
      rw [span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact sub_mem (subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩) (smul_mem _ _ h0)
    have h2 : b i.succ - c i ∈ span ℝ (b '' Set.Iio i.succ) := by
      rw [hb i, add_sub_cancel_left]
      exact smul_mem _ _ h0
    convert add_mem h2 (hK (gramSchmidtMemSpan c i)) using 1
    abel
  · rintro _ ⟨k, hk, rfl⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · exact hg0
    · rw [hb k, inner_add_left, real_inner_smul_left, hg0, mul_zero, add_zero, real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ c (Fin.succ_lt_succ_iff.1 hk)
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 分情形证明所需的v存在。 -/
theorem normBoundAux_52 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (hd : 0 < d) :
    ∃ v ∈ span ℤ (Set.range b), v ≠ 0 ∧ ∀ x ∈ span ℤ (Set.range b), x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
  classical
  set f := Fintype.linearCombination ℝ b with eNNReal_17
  have hinj : Function.Injective f := hb.fintypeLinearCombination_injective
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz f).mp hinj
  have hmem : ∀ x, x ∈ span ℤ (Set.range b) ↔ ∃ c : Fin d → ℤ, f (fun i => (c i : ℝ)) = x := by
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp [eNNReal_17, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  set R := ‖b ⟨0, hd⟩‖
  set N : ℕ := ⌈(K : ℝ) * R⌉₊
  set box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with prodMulDistribHprod
  set T : Set E := {x | x ∈ span ℤ (Set.range b) ∧ x ≠ 0 ∧ ‖x‖ ≤ R}
  have hT : T.Finite := by
    refine ((box : Set (Fin d → ℤ)).toFinite.image (fun c => f (fun i => (c i : ℝ)))).subset ?_
    rintro x ⟨hx, -, hxR⟩
    obtain ⟨c, rfl⟩ := (hmem x).1 hx
    refine ⟨c, ?_, rfl⟩
    rw [Finset.mem_coe, prodMulDistribHprod, Fintype.mem_piFinset]
    intro i
    have h1 : ‖(fun i => (c i : ℝ))‖ ≤ K * ‖f (fun i => (c i : ℝ))‖ :=
      ZeroHomClass.bound_of_antilipschitz f hK _
    have h2 : |(c i : ℝ)| ≤ N := by
      calc |(c i : ℝ)| = ‖(fun i => (c i : ℝ)) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fun i => (c i : ℝ)‖ := norm_le_pi_norm (fun i => (c i : ℝ)) i
        _ ≤ K * R := h1.trans (by gcongr)
        _ ≤ N := Nat.le_ceil _
    have h3 : |c i| ≤ (N : ℤ) := by exact_mod_cast h2
    exact Finset.mem_Icc.mpr (abs_le.mp h3)
  have hNeA : T.Nonempty := ⟨b ⟨0, hd⟩, subset_span ⟨_, rfl⟩, hb.ne_zero _, le_rfl⟩
  obtain ⟨v, ⟨hvAux, hv0Aux, aevalPderiv_4⟩, hminAux⟩ := Set.exists_min_image T (fun x => ‖x‖) hT hNeA
  refine ⟨v, hvAux, hv0Aux, fun x hx hx0 => ?_⟩
  by_cases hxR : ‖x‖ ≤ R
  · exact hminAux x ⟨hx, hx0, hxR⟩
  · exact aevalPderiv_4.trans (le_of_not_ge hxR)
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 分情形证明所需的b'存在。 -/
theorem linearIndependentEqSpan_2 {d : ℕ} (b : Fin (d + 1) → E) (hb : LinearIndependent ℝ b) (v : E)
    (hvAux : v ∈ span ℤ (Set.range b)) (hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ,
             t = m) :
    ∃ b' : Fin (d + 1) → E, LinearIndependent ℝ b' ∧ span ℤ (Set.range b') = span ℤ (Set.range b) ∧
        b' 0 = v := by
  classical
  have hKMemSpan : LinearIndependent ℤ b := hb.restrict_scalars' ℤ
  have hv0Aux : v ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hprim (1 / 2) (by simp)
    have h2 : (2 : ℝ) * m = 1 := by rw [← hm]; norm_num
    have h2' : (2 : ℤ) * m = 1 := by exact_mod_cast h2
    omega
  let w : span ℤ (Set.range b) := ⟨v, hvAux⟩
  obtain ⟨n, bM, bN, f, a, snf⟩ := (span ℤ {w}).smithNormalForm (Basis.span hKMemSpan)
  have hn : n = 1 := by
    have hli : LinearIndependent ℤ (fun _ : Fin 1 => w) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      rw [Fin.sum_univ_one] at hg
      have hg' := congrArg Subtype.val hg
      rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, ZeroMemClass.coe_zero] at hg'
      exact_mod_cast (smul_eq_zero.mp hg').resolve_right hv0Aux
    have h1 := finrank_span_eq_card hli
    rw [Set.range_const, Fintype.card_fin] at h1
    rw [← h1, finrank_eq_card_basis bN, Fintype.card_fin]
  subst hn
  set c := bN.repr ⟨w, mem_span_singleton_self w⟩ 0
  set j := f 0
  set u := c * a 0
  have hwu : w = u • bM j := by
    have hs := bN.sum_repr ⟨w, mem_span_singleton_self w⟩
    rw [Fin.sum_univ_one] at hs
    have hs' := congrArg Subtype.val hs
    rw [Submodule.coe_smul, snf, smul_smul] at hs'
    exact hs'.symm
  have hvu : v = (u : ℝ) • (bM j : E) := by
    have := congrArg Subtype.val hwu
    rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] at this
    exact this
  have hu0 : (u : ℝ) ≠ 0 := by
    rintro h
    exact hv0Aux (by rw [hvu, h, zero_smul])
  have hunit : IsUnit u := by
    obtain ⟨m, hm⟩ := hprim (u : ℝ)⁻¹ (by
        rw [hvu, smul_smul, inv_mul_cancel₀ hu0, one_smul]; exact (bM j).2)
    have h1 : (u : ℝ) * m = 1 := by rw [← hm, mul_inv_cancel₀ hu0]
    have h1Core : u * m = 1 := by exact_mod_cast h1
    exact ⟨⟨u, m, h1Core, by rw [mul_comm]; exact h1Core⟩, rfl⟩
  let b'' := (bM.reindex (Equiv.swap 0 j)).isUnitSMul (w := fun i => if i = 0 then u else 1)
    (fun i => by by_cases h : i = 0 <;> simp [h, hunit])
  have hspanA : span ℤ (Set.range fun i => (b'' i : E)) = span ℤ (Set.range b) := by
    rw [Set.range_comp' Subtype.val b'',
      show Subtype.val '' Set.range b'' = (span ℤ (Set.range b)).subtype '' Set.range b'' from rfl,
      Submodule.span_image, b''.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨fun i => (b'' i : E), ?_, ?_, ?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, hspanA,
      span_span_of_tower, finrank_span_eq_card hb]
  · exact hspanA
  · simp only [b'', Basis.isUnitSMul_apply, Basis.reindex_apply, Equiv.symm_swap,
        Equiv.swap_apply_left,
      ↓reduceIte]
    rw [hvu, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 用幂运算定义toFunMapAdd_15。 -/
private noncomputable def toFunMapAdd_15 (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub,
                        RingHom.id_apply]
/-- 由定义得toFunMapAdd_15恒等式。 -/
private theorem normEq_54 (v x : E) : toFunMapAdd_15 v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl
/-- 改写后证明toFunMapAdd_15为零。 -/
private theorem valueEqZero_644 {v : E} (hvAux : v ≠ 0) (x : E) : ⟪v, toFunMapAdd_15 v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [normEq_54, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ this, sub_self]
/-- 改写后证明toFunMapAdd_15为零。 -/
private theorem valueEqZero_783 {v : E} (hvAux : v ≠ 0) : toFunMapAdd_15 v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [normEq_54, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]
/-- 改写后证明属于给定集合。 -/
private theorem subMembership_32 (v x : E) : x - toFunMapAdd_15 v x ∈ ℝ ∙ v := by
  rw [normEq_54, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩
/-- 由多项式不等式推出范数的上界。 -/
private theorem normBoundAux_60 {v : E} (hvAux : v ≠ 0) (x : E) : ‖toFunMapAdd_15 v x‖ ≤ ‖x‖ := by
  have h0 : ⟪toFunMapAdd_15 v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (toFunMapAdd_15 v x), valueEqZero_644 hvAux, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [normEq_54, sub_add_cancel, ← normEq_54] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]
/-- 用归纳法证明该结论。 -/
theorem succNormBound : NormedAddCommGroupInnerProduct_11 := by
  intro E _ _ d
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, algebraMapAux_161, hv0Aux, hTrivSqZeroExt_5⟩ := normBoundAux_52 b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ algebraMapAux_161)
      by_contra hNeA
      have h1 := hTrivSqZeroExt_5 _ hw (smul_ne_zero (sub_ne_zero.2 hNeA) hv0Aux)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv0Aux
      nlinarith
    obtain ⟨b', hb', hspanA, hMaxEqLeMaxRight⟩ := linearIndependentEqSpan_2 b hb v algebraMapAux_161 hprim
    rw [← hspanA] at algebraMapAux_161 hTrivSqZeroExt_5 hprim
    have hLinearIndependentEqBy_6 : LinearIndependent ℝ fun j : Fin d => toFunMapAdd_15 v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, hMaxEqLeMaxRight, normEq_54, smul_sub,
          Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', hGramSchmidt_3, hGramSchmidt, hGramSchmidt_2⟩ := ih _ hLinearIndependentEqBy_6
    have hSpanEqBy : ∀ x ∈ span ℤ (Set.range b'), toFunMapAdd_15 v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [hGramSchmidt]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [hMaxEqLeMaxRight, valueEqZero_783 hv0Aux]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => toFunMapAdd_15 v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), toFunMapAdd_15 v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l hAlgebraMapEqLL hliftSubsetSpan using fun j => hlift (c' j) (hGramSchmidt ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have hLaurentSeriesGt : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact algebraMapAux_161
        | succ j => rw [hBs]; exact hAlgebraMapEqLL j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (hSpanEqBy x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (hAlgebraMapEqLL j))
        have hy0 : toFunMapAdd_15 v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, hliftSubsetSpan, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← normEq_54]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have hLinearIndependentEqBy : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hproj := congrArg (toFunMapAdd_15 v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at hproj
      simp only [map_smul, hB0, hBs, valueEqZero_783 hv0Aux, hliftSubsetSpan, smul_zero, zero_add] at hproj
      have hs := Fintype.linearIndependent_iff.1 hGramSchmidt_3 _ hproj
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right hv0Aux
      | succ j => exact hs j
    have hGramSchmidtEqGramSchmidtBot : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have hGramSchmidtEq : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [gramSchmidtEq]
      congr 1
      funext k
      rw [hB0, hBs, ← normEq_54, hliftSubsetSpan]
    refine ⟨B, hLinearIndependentEqBy, hLaurentSeriesGt.trans hspanA, fun i x hx hxS y hy => ?_⟩
    rw [hLaurentSeriesGt] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [hGramSchmidtEqGramSchmidtBot, hy, sub_zero]
      exact hTrivSqZeroExt_5 x hx hxS
    | succ j =>
      rw [hGramSchmidtEq]
      have hvSCore : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have hmapS : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), toFunMapAdd_15 v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := toFunMapAdd_15 v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, valueEqZero_783 hv0Aux]; exact zero_mem _
        | succ k => rw [hBs, hliftSubsetSpan]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, toFunMapAdd_15 v z ∈ span ℝ (c' '' Set.Iio j) →
          z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (toFunMapAdd_15 v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, hliftSubsetSpan]⟩
        obtain ⟨s, hs, htLeRk⟩ := hT hz
        have hz' : z = s - (s - toFunMapAdd_15 v s) + (z - toFunMapAdd_15 v z) := by rw [htLeRk]; abel
        rw [hz']
        exact add_mem (sub_mem hs (hvSCore (subMembership_32 v s))) (hvSCore (subMembership_32 v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖toFunMapAdd_15 v x - toFunMapAdd_15 v y‖ :=
            hGramSchmidt_2 j _ (hSpanEqBy x hx) (fun h => hxS (hpre x h)) _ (hmapS y hy)
        _ = ‖toFunMapAdd_15 v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := normBoundAux_60 hv0Aux _
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open MeasureTheory
open Submodule
/-- 用外延性验证所需的x存在。 -/
theorem xNeMatrix (d : ℕ) (hd : 0 < d) (v : Fin d → Fin d → ℝ)
    (hvAux : LinearIndependent ℝ v) :
    ∃ x ∈ span ℤ (Set.range v), x ≠ 0 ∧ ∀ i, |x i| ^ d ≤ |(Matrix.of v).det| := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  set b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hvAux (by simp)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hvAux _
  set D : ℝ := |(Matrix.of v).det| with hD
  set c : ℝ := D ^ (1 / (d : ℝ)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have hcd : c ^ d = D := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  have : Countable (span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (Set.range b)))
  have impIndicator := ZSpan.isAddFundamentalDomain' b (volume : MeasureTheory.Measure (Fin d → ℝ))
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) ≤
      volume (Metric.closedBall (0 : Fin d → ℝ) c) := by
    rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_closedBall _ hc0, Module.finrank_fin_fun,
      Fintype.card_fin, hb, ← hD, mul_pow, hcd, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
  obtain ⟨x, hx0, hxs⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    impIndicator (fun y hy => by simpa using hy) (convex_closedBall _ _) (isCompact_closedBall _ _) hvol
  refine ⟨x, ?_, ?_, fun i => ?_⟩
  · rw [← hb]
    exact x.2
  · exact fun h => hx0 (Subtype.ext h)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hc0] at hxs
    rw [← hcd]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hxs i) d
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 改写后证明gramSchmidt恒等式。 -/
private lemma gramSchmidtEq_3 {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidt ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b i]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hk).ne', mul_zero]
/-- 清分母后证明gramSchmidtNormed恒等式。 -/
private lemma gramSchmidtNormedEqGramSchmidt {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidtNormed ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidtEq_3]
  rcases eq_or_ne ‖gramSchmidt ℝ b i‖ 0 with h | h
  · simp [h]
  · simp only [RCLike.ofReal_real_eq_id, id]
    field_simp
/-- 改写后证明Matrix.of恒等式。 -/
theorem matrixGramSchmidtNormed {d : ℕ} (b : Fin d → E) :
    |(Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).det| = ∏ i, ‖gramSchmidt ℝ b i‖ := by
  have hlowAux : (Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).IsLowerTriangular := by
    intro j i hji
    have hlt : j < i := hji
    simp only [Matrix.of_apply, gramSchmidtNormed, real_inner_smul_left,
      gramSchmidt_inv_triangular ℝ b hlt, mul_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlowAux]
  simp only [Matrix.of_apply, gramSchmidtNormedEqGramSchmidt]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)
end Arithmetic.AllDegreesForm
end

/- P.M64966 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
/-- 改写后证明范数恒等式。 -/
private theorem normEqGramSchmidtNormed {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) {x : E} (hx : x ∈ span ℝ (Set.range b)) :
    ‖x‖ ^ 2 = ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 := by
  have he := gramSchmidtNormed_orthonormal hb
  rw [← span_gramSchmidt ℝ b, ← span_gramSchmidtNormed_range] at hx
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, he.inner_right_fintype, pow_two]
/-- 逐点验证该结论。 -/
theorem gramSchmidtNormedGramSchmidt : NormedAddCommGroupInnerProduct_8 := by
  intro E _ _ d b hd hb
  set e := gramSchmidtNormed ℝ b
  set v : Fin d → Fin d → ℝ := fun j i => ⟪e i, b j⟫_ℝ with gramSchmidtNormedAux_2
  set P := ∏ i, ‖gramSchmidt ℝ b i‖
  have hdetAux : |(Matrix.of v).det| = P := matrixGramSchmidtNormed b
  have hpos : 0 < P := Finset.prod_pos fun i _ => norm_pos_iff.2 (gramSchmidt_ne_zero i hb)
  have hMatrixDistinct_8 : (Matrix.of v).det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdetAux
    exact hpos.ne' hdetAux.symm
  have hLinearIndependentEqMatrix : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_det_ne_zero hMatrixDistinct_8
  obtain ⟨y, hy, hy0, hMaxBound_3⟩ := xNeMatrix d hd v hLinearIndependentEqMatrix
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
  set x := ∑ j, c j • b j with gramSchmidtNormedAux
  have hcoord : ∀ i, ⟪e i, x⟫_ℝ = (∑ j, c j • v j) i := by
    intro i
    simp only [gramSchmidtNormedAux, gramSchmidtNormedAux_2, inner_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  have hxR : x ∈ span ℝ (Set.range b) :=
      sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  refine ⟨x, sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _, ?_, ?_⟩
  · intro h0
    apply hy0
    funext i
    rw [← hcoord i, h0, inner_zero_right, Pi.zero_apply]
  set y := ∑ j, c j • v j with cardAux_146
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
  have hsq : ‖x‖ ^ 2 ≤ (√d * |y i₀|) ^ 2 := by
    rw [normEqGramSchmidtNormed b hb hxR, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 = ∑ i, |y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq_abs, ← hcoord i]
      _ ≤ ∑ _i : Fin d, |y i₀| ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
      _ = d * |y i₀| ^ 2 := by simp
  have hle : ‖x‖ ≤ √d * |y i₀| :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  calc ‖x‖ ^ d ≤ (√d * |y i₀|) ^ d := pow_le_pow_left₀ (norm_nonneg _) hle d
    _ = √d ^ d * |y i₀| ^ d := mul_pow _ _ _
    _ ≤ √d ^ d * P := by
        rw [← hdetAux]
        exact mul_le_mul_of_nonneg_left (hMaxBound_3 i₀) (by positivity)
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 改写后证明属于span。 -/
private theorem gramSchmidtMemInitialSpan {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι]
    (f : ι → E) (n : ι) : f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n, gramSchmidt_def ℝ f n, sub_sub_cancel]
  refine Submodule.sum_mem _ fun l hl => ?_
  have hmem : gramSchmidt ℝ f l ∈ span ℝ (gramSchmidt ℝ f '' Set.Iio n) :=
    subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hl))
  exact (span_singleton_le_iff_mem _ _).2 hmem (starProjection_apply_mem _ _)
/-- 改写后证明gramSchmidt恒等式。 -/
private theorem gramSchmidtEqOrthogonal {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι]
    (f : ι → E) (n : ι) (v : E) (hvAux : f n - v ∈ span ℝ (f '' Set.Iio n))
    (ho : ∀ l < n, ⟪f l, v⟫_ℝ = 0) :
    gramSchmidt ℝ f n = v := by
  have hw : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    have h := (span ℝ (f '' Set.Iio n)).sub_mem hvAux (gramSchmidtMemInitialSpan f n)
    rwa [sub_sub_sub_cancel_left] at h
  have hK : span ℝ (f '' Set.Iio n) ≤ (ℝ ∙ (gramSchmidt ℝ f n - v))ᗮ := by
    rw [span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ), inner_sub_left,
      gramSchmidt_inv_triangular ℝ f hl, real_inner_comm, ho l hl, sub_self]
  have h := (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hK hw)
  rwa [inner_self_eq_zero, sub_eq_zero] at h
/-- 分情形证明范数的上界。 -/
theorem gramSchmidtLeIcc {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (hLogLeZ_2 : SubmSpanCond_26 b)
    (i j : Fin d) (hij : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ^ ((j : ℕ) - i + 1) ≤
      √((j : ℕ) - i + 1 : ℕ) ^ ((j : ℕ) - i + 1) * ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
  classical
  set m := (j : ℕ) - i + 1 with hm
  have hij' : (i : ℕ) ≤ j := hij
  have hjd : (j : ℕ) < d := j.2
  let s : Fin m → Fin d := fun k => ⟨i + k, by have := k.2; omega⟩
  have hsvCore : ∀ k, (s k : ℕ) = i + k := fun _ => rfl
  have hs : StrictMono s := fun a b h => by
    rw [Fin.lt_def, hsvCore, hsvCore]
    have : (a : ℕ) < b := h
    omega
  set K := span ℝ (b '' Set.Iio i) with hK
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio i).image b)
  let c : Fin m → E := fun k => Kᗮ.starProjection (b (s k))
  have evalEq_74 : ∀ k, c k = b (s k) - K.starProjection (b (s k)) :=
      fun k => starProjection_orthogonal_val _
  have hP : ∀ v, ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) v = v - K.starProjection v :=
    fun v => by rw [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
                  starProjection_orthogonal_val]
  have hSpanEq_2 : ∀ n : Fin d, ∀ w ∈ span ℝ (b '' Set.Iio n), ⟪w, gramSchmidt ℝ b n⟫_ℝ = 0 := by
    intro n w hw
    have hle : span ℝ (b '' Set.Iio n) ≤ (ℝ ∙ gramSchmidt ℝ b n)ᗮ := by
      rw [span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).2
          (gramSchmidt_inv_triangular ℝ b hl)
    rw [real_inner_comm]
    exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hle hw)
  have hKle : ∀ k, K ≤ span ℝ (b '' Set.Iio (s k)) := fun k =>
    span_mono (Set.image_mono (Set.Iio_subset_Iio (by rw [Fin.le_def, hsvCore]; omega)))
  have hgs : ∀ k, gramSchmidt ℝ c k = gramSchmidt ℝ b (s k) := by
    intro k
    apply gramSchmidtEqOrthogonal
    · have hfix : Kᗮ.starProjection (gramSchmidt ℝ b (s k)) = gramSchmidt ℝ b (s k) :=
        starProjection_eq_self_iff.2 ((mem_orthogonal _ _).2 fun u hu => hSpanEq_2 _ u (hKle k hu))
      have hle : span ℝ (b '' Set.Iio (s k)) ≤
          (span ℝ (c '' Set.Iio k)).comap (Kᗮ.starProjection : E →ₗ[ℝ] E) := by
        rw [span_le]
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe]
        by_cases hli : l < i
        · rw [starProjection_orthogonal_val, starProjection_eq_self_iff (K := K).2
              (subset_span (Set.mem_image_of_mem b hli)), sub_self]
          exact zero_mem _
        · have hl' : (l : ℕ) < s k := hl
          have linearIndependentAux_54 : (i : ℕ) ≤ l := not_lt.1 (fun h => hli (Fin.lt_def.2 h))
          rw [hsvCore] at hl'
          refine subset_span ⟨⟨l - i, by have := k.2; omega⟩, ?_, ?_⟩
          · show (l : ℕ) - i < k
            omega
          · show Kᗮ.starProjection (b (s _)) = _
            congr 2
            exact Fin.ext (by rw [hsvCore]; show (i : ℕ) + (l - i) = l; omega)
      have h := hle (gramSchmidtMemInitialSpan b (s k))
      rwa [mem_comap, ContinuousLinearMap.coe_coe, map_sub, hfix] at h
    · intro l hl
      rw [evalEq_74, inner_sub_left, hSpanEq_2 (s k) _ (subset_span ⟨s l, hs hl, rfl⟩),
        hSpanEq_2 (s k) _ (hKle k (K.starProjection_apply_mem _)), sub_zero]
  have hc : LinearIndependent ℝ c := by
    refine (hb.comp s hs.injective).map (f := (Kᗮ.starProjection : E →ₗ[ℝ] E)) ?_
    rw [Submodule.disjoint_def]
    intro v hvAux hv0Aux
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, starProjection_orthogonal_val,
        sub_eq_zero] at hv0Aux
    have hValueEqZero_23 : v ∈ K := by rw [hv0Aux]; exact K.starProjection_apply_mem v
    have hdis := hb.disjoint_span_image (s := Set.range s) (t := Set.Iio i) (by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ (h : s k < i)
      rw [Fin.lt_def, hsvCore] at h
      omega)
    rw [Set.range_comp] at hvAux
    exact Submodule.disjoint_def.1 hdis v hvAux hValueEqZero_23
  have hprodA : ∏ k, ‖gramSchmidt ℝ c k‖ = ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
    simp_rw [hgs]
    refine Finset.prod_nbij s (fun a _ => ?_) (fun a _ a' _ h => hs.injective h)
        (fun l hl => ?_) fun _ _ => rfl
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, hsvCore]
      have := a.2
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hl
      exact ⟨⟨l - i, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        Fin.ext (by rw [hsvCore]; show (i : ℕ) + (l - i) = l; omega)⟩
  obtain ⟨x, hx, hx0, hLamEq_2⟩ := gramSchmidtNormedGramSchmidt E m c (by omega) hc
  have hspanA : span ℤ (Set.range c) =
      (span ℤ (Set.range (b ∘ s))).map ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) := by
    rw [map_span, ← Set.range_comp]
    rfl
  rw [hspanA] at hx
  obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
  rw [hP] at hx0 hLamEq_2
  have hSpanEqSpanMono : x' ∈ span ℤ (Set.range b) := span_mono (Set.range_comp_subset_range s b) hx'
  have hMulMemEq_2 : x' ∉ K := fun h => hx0 (by rw [starProjection_eq_self_iff.2 h, sub_self])
  have hle := hLogLeZ_2 i x' hSpanEqSpanMono hMulMemEq_2 (K.starProjection x') (K.starProjection_apply_mem x')
  calc ‖gramSchmidt ℝ b i‖ ^ m ≤ ‖x' - K.starProjection x'‖ ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) hle m
    _ ≤ √(m : ℝ) ^ m * ∏ k, ‖gramSchmidt ℝ c k‖ := hLamEq_2
    _ = _ := by rw [hprodA]
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 改写后证明gramSchmidt恒等式。 -/
private lemma gramSchmidtEq_2 {d : ℕ} (b : Fin d → E) (n : Fin d) :
    ⟪gramSchmidt ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b n]
  rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
  intro k hk
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.1 hk).ne', mul_zero]
/-- 改写后证明gramSchmidtNormed为零。 -/
private lemma gramSchmidtNormedEqZero {d : ℕ} (b : Fin d → E) {j n : Fin d} (h : j < n) :
    ⟪gramSchmidtNormed ℝ b n, b j⟫_ℝ = 0 := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular ℝ b h, mul_zero]
/-- 清分母后证明gramSchmidtNormed恒等式。 -/
private lemma gramSchmidtNormedEqGramSchmidt_2 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (n : Fin d) :
    ⟪gramSchmidtNormed ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ := by
  have h : ‖gramSchmidt ℝ b n‖ ≠ 0 := norm_ne_zero_iff.2 (gramSchmidt_ne_zero n hb)
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidtEq_2,
      RCLike.ofReal_real_eq_id, id]
  field_simp
/-- 用归纳法证明所需的y存在。 -/
theorem yNeSpan {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (i : Fin d) :
    ∃ y ∈ span ℝ (Set.range b), y ≠ 0 ∧ ArithAllDegreesFormCond_5 (span ℤ (Set.range b)) y ∧
      ‖y‖ ^ (d - i : ℕ) * ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ ≤ √(d - i : ℕ) ^ (d - i : ℕ) := by
  classical
  set m : ℕ := d - (i : ℕ) with hm
  have hm0 : 0 < m := by omega
  let emb : Fin m → Fin d := fun k => ⟨i + k, by omega⟩
  have hembAux : Function.Injective emb := fun a c h => by
    simp only [emb, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  let e : Fin m → E := fun k => gramSchmidtNormed ℝ b (emb k)
  have hon : Orthonormal ℝ e := (gramSchmidtNormed_orthonormal hb).comp emb hembAux
  let P : ℝ := ∏ k, ‖gramSchmidt ℝ b (emb k)‖
  have hP : 0 < P := Finset.prod_pos fun k _ => norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have hprodA : ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ = P := by
    have hI : Finset.Ici i = Finset.univ.image emb := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_image, Finset.mem_univ, true_and, emb, Fin.ext_iff,
          Fin.le_def]
      constructor
      · intro h; exact ⟨⟨k - i, by omega⟩, by simp only; omega⟩
      · rintro ⟨a, ha⟩; omega
    rw [hI, Finset.prod_image fun a _ c _ h => hembAux h]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l => ⟪e l, b (emb j)⟫_ℝ
  have hdetA : A.det = P := by
    rw [Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_congr rfl fun k _ => gramSchmidtNormedEqGramSchmidt_2 b hb (emb k)
    · intro j l hjl
      exact gramSchmidtNormedEqZero b (show emb j < emb l from by
        have : j < l := hjl
        simp only [emb, Fin.lt_def] at this ⊢; omega)
  have hMulNonneg_2 : IsUnit A.transpose.det := by rw [Matrix.det_transpose, hdetA]; exact hP.ne'.isUnit
  let W : Matrix (Fin m) (Fin m) ℝ := (A.transpose)⁻¹
  have hAMembership : W * A.transpose = 1 := Matrix.nonsing_inv_mul _ hMulNonneg_2
  have hMatrixGt_4 : |W.det| = P⁻¹ := by
    have h := congrArg Matrix.det hAMembership
    rw [Matrix.det_mul, Matrix.det_transpose, hdetA, Matrix.det_one] at h
    rw [eq_inv_of_mul_eq_one_left h, abs_of_pos (inv_pos.2 hP)]
  have hW : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).2 (isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, abs_zero] at hMatrixGt_4; exact (inv_pos.2 hP).ne' hMatrixGt_4.symm)
  let v : Fin m → Fin m → ℝ := fun k l => W k l
  have hvAux : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_isUnit hW
  obtain ⟨x, hx, hx0, hLamEq_2⟩ := xNeMatrix m hm0 v hvAux
  have hvW : Matrix.of v = W := rfl
  rw [hvW, hMatrixGt_4] at hLamEq_2
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have hxn : ∀ l, x l = ∑ k, (n k : ℝ) * W k l := fun l => by
    rw [← hn, Finset.sum_apply]; simp [v, zsmul_eq_mul]
  refine ⟨∑ l, x l • e l, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact Submodule.smul_mem _ _ (span_mono (Set.image_subset_range _ _)
        (gramSchmidt_mem_span ℝ b le_rfl))
  · intro hy
    exact hx0 (funext fun l => by simpa using Fintype.linearIndependent_iff.1
                                    hon.linearIndependent x hy l)
  · intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      by_cases hij : (i : ℕ) ≤ j
      · let j' : Fin m := ⟨j - i, by omega⟩
        have hj : emb j' = j := Fin.ext (by simp only [emb, j']; omega)
        refine ⟨n j', ?_⟩
        have hc : ∀ k, ∑ l, W k l * A j' l = if k = j' then 1 else 0 := fun k => by
          have := congrFun (congrFun hAMembership k) j'
          rw [Matrix.mul_apply, Matrix.one_apply] at this
          simpa [Matrix.transpose_apply] using this
        rw [sum_inner]
        simp_rw [real_inner_smul_left, hxn, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hA : ∀ l, ⟪e l, b j⟫_ℝ = A j' l := fun l => by rw [← hj]; rfl
        simp_rw [hA, hc]
        simp
      · refine ⟨0, ?_⟩
        rw [sum_inner, Int.cast_zero]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [real_inner_smul_left, gramSchmidtNormedEqZero b (show j < emb l from by
          simp only [emb, Fin.lt_def]; omega), mul_zero]
    | zero => exact ⟨0, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha⟩ := hz; obtain ⟨c, hc⟩ := hw
      exact ⟨a + c, by rw [inner_add_right, ha, hc]; push_cast; ring⟩
    | smul a z _ hz =>
      obtain ⟨c, hc⟩ := hz
      exact ⟨a * c, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hc]; push_cast; ring⟩
  · obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l => |x l|)
      ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have hsq : ‖∑ l, x l • e l‖ ^ 2 ≤ (√m * |x l₀|) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hon.inner_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ l, (starRingEnd ℝ) (x l) * x l ≤ ∑ _l : Fin m, |x l₀| ^ 2 :=
            Finset.sum_le_sum fun l _ => by
            rw [starRingEnd_apply, star_trivial, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hl₀ l (Finset.mem_univ _)) 2
        _ = m * |x l₀| ^ 2 := by simp
    have hle : ‖∑ l, x l • e l‖ ≤ √m * |x l₀| :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    rw [hprodA]
    calc ‖∑ l, x l • e l‖ ^ m * P ≤ (√m * |x l₀|) ^ m * P :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle m) hP.le
      _ = √m ^ m * (|x l₀| ^ m * P) := by ring
      _ ≤ √m ^ m * (P⁻¹ * P) := by gcongr; exact hLamEq_2 l₀
      _ = √m ^ m := by rw [inv_mul_cancel₀ hP.ne', mul_one]
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
/-- 用反证法证明该结论。 -/
theorem isLtLeDef : NormedAddCommGroupInnerProduct_12 := by
  intro E _ _ d b ρ hb hLogLeZ_2 hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have hIccEqIco : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have icc_28 := gramSchmidtLeIcc b hb hLogLeZ_2 i j hij
  rw [hm, hIccEqIco] at icc_28
  obtain ⟨y, hyspan, hy0, hHyspan, hMaxBound_3⟩ := yNeSpan b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have hmpos : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hmpos.ne').mp key
  have h1 := hρ y hyspan hy0 hHyspan
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have hmdCore : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open Module Submodule
/-- 改写后证明U.det为一。 -/
private theorem detEqOne_4 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ}
    (hU : ArithAllDegreesFormCond_18 U) :
    U.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular U fun i j hij => hU.2 i j (OrderDual.toDual_lt_toDual.mp hij)]
  simp [hU.1]
/-- 改写后证明和式恒等式。 -/
private theorem spanEq_119 {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Fin d → E)
    {U : Matrix (Fin d) (Fin d) ℤ} (hU : ArithAllDegreesFormCond_18 U) :
    span ℤ (Set.range fun i => ∑ j, (U i j : ℝ) • b j) = span ℤ (Set.range b) := by
  have mulLeAdd : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ j, U i j • b j := fun i => by
    simp only [Int.cast_smul_eq_zsmul]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    rw [mulLeAdd]
    exact sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    have hV : U⁻¹ * U = 1 :=
      Matrix.nonsing_inv_mul U (by rw [detEqOne_4 hU]; exact isUnit_one)
    have hk : b k = ∑ i, U⁻¹ k i • ∑ j, (U i j : ℝ) • b j := by
      simp_rw [mulLeAdd, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hV, Matrix.one_apply, ite_smul, one_smul,
          zero_smul]
      simp
    rw [hk]
    exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _
/-- 改写后证明所需的ω存在。 -/
theorem sumEq_54 {M E ι : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {d : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Module.Basis ι ℤ M) (b : Fin d → E)
    (hb : LinearIndependent ℝ b)
    (hspanA : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range (ψ ∘ v)))
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : ArithAllDegreesFormCond_18 U) :
    ∃ ω : Module.Basis (Fin d) ℤ M, ∀ i, ψ (ω i) = ∑ j, (U i j : ℝ) • b j := by
  set r : Fin d → E := fun i => ∑ j, (U i j : ℝ) • b j
  have hsr : span ℤ (Set.range r) = span ℤ (Set.range b) := spanEq_119 b hU
  have hrR : LinearIndependent ℝ r := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have h1 : span ℝ (Set.range r) = span ℝ (Set.range b) := by
      rw [← span_span_of_tower ℤ ℝ (Set.range r), hsr, span_span_of_tower]
    rw [Set.finrank, h1]
    exact (finrank_span_eq_card hb).symm
  have realAux_42 : LinearIndependent ℤ r := hrR.restrict_scalars' ℤ
  let f : M →ₗ[ℤ] E := ψ.toIntLinearMap
  have hrange : LinearMap.range f = span ℤ (Set.range r) := by
    rw [hsr, hspanA, LinearMap.range_eq_map, ← v.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  let e : M ≃ₗ[ℤ] span ℤ (Set.range r) :=
    (LinearEquiv.ofInjective f hψ).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨(Basis.span realAux_42).map e.symm, fun i => ?_⟩
  have key : ∀ y, ((e y : span ℤ (Set.range r)) : E) = ψ y := fun y => rfl
  rw [Basis.map_apply, ← key, e.apply_symm_apply, Basis.coe_span_apply]
end Arithmetic.AllDegreesForm
end

/- P.M17899 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
/-- 用归纳法证明属于Finset.range。 -/
private lemma rangeLeHarmonic (g : ℝ) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤
        ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → ∑ l ∈ Finset.range (m + 1), w l ≤ g * ((m : ℝ) + 1) * harmonic m := by
  intro m
  induction m with
  | zero => intro _; simpa [harmonic_zero] using h0
  | succ m ih =>
    intro hm
    have hS := ih (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr ⊢
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * ((m : ℝ) + 1 + 1) * ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹)) =
        ((m : ℝ) + 1 + 1) * (g * ((m : ℝ) + 1) * harmonic m + g) := by
      field_simp
    have hm2Aux : (0 : ℝ) ≤ (m : ℝ) + 1 + 1 := by positivity
    have key := mul_le_mul_of_nonneg_left hS hm2Aux
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith
/-- 清分母后证明乘积的上界。 -/
private lemma harmonicBound (g : ℝ) (hg : 0 ≤ g) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤
        ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → w m ≤ g * (1 + harmonic m) := by
  intro m hm
  cases m with
  | zero => simpa [harmonic_zero] using h0.trans hg
  | succ m =>
    have hS := rangeLeHarmonic g w n h0 hrec m (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * (1 + ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹))) =
        ((m : ℝ) + 1 + 1) * g + g * ((m : ℝ) + 1) * harmonic m := by
      field_simp
      ring
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith
/-- 由多项式不等式推出该结论。 -/
theorem logGramSchmidt : NormedAddCommGroupInnerProduct_10 := by
  intro E _ _ d b hb hLogLeZ_2 i j hij
  set x : ℕ → ℝ := fun k => if h : k < d then Real.log ‖gramSchmidt ℝ b ⟨k, h⟩‖ else 0 with hx
  have hpos : ∀ k, 0 < ‖gramSchmidt ℝ b k‖ := fun k => norm_pos_iff.2 (gramSchmidt_ne_zero k hb)
  have hxk : ∀ k : Fin d, x k = Real.log ‖gramSchmidt ℝ b k‖ := fun k => by simp [hx, k.isLt]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  set g := Real.log d / 2 with hg
  have hg0 : 0 ≤ g := by have := Real.log_nonneg hd; positivity
  have icc_28 : ∀ k : Fin d, k ≤ j → ((((j : ℕ) - k + 1 : ℕ) : ℝ)) * x k ≤
      (((j : ℕ) - k + 1 : ℕ) : ℝ) * g + ∑ l ∈ Finset.Icc (k : ℕ) j, x l := by
    intro k hk
    have h := gramSchmidtLeIcc b hb hLogLeZ_2 k j hk
    have hM : (0 : ℝ) < (((j : ℕ) - k + 1 : ℕ) : ℝ) := by positivity
    have hl := Real.log_le_log (pow_pos (hpos k) _) h
    rw [Real.log_mul (pow_pos (Real.sqrt_pos.2 hM) _).ne' (Finset.prod_pos fun l _ => hpos l).ne',
      Real.log_pow, Real.log_pow, Real.log_sqrt hM.le,
      Real.log_prod fun l _ => (hpos l).ne'] at hl
    have hsum : ∑ l ∈ Finset.Icc k j, Real.log ‖gramSchmidt ℝ b l‖ = ∑ l ∈ Finset.Icc (k : ℕ) j,
        x l := by
      rw [← Fin.map_valEmbedding_Icc, Finset.sum_map]
      simp [hxk]
    have hMdCore : Real.log (((j : ℕ) - k + 1 : ℕ) : ℝ) / 2 ≤ g := by
      have : (((j : ℕ) - k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : (j : ℕ) - k + 1 ≤ d)
      have := Real.log_le_log hM this
      rw [hg]; linarith
    rw [hsum] at hl
    rw [hxk k]
    push_cast at hl hMdCore ⊢
    nlinarith [mul_le_mul_of_nonneg_left hMdCore hM.le]
  set w : ℕ → ℝ := fun m => x ((j : ℕ) - m) - x j with hw
  have hrec : ∀ m, m < (j : ℕ) + 1 → ((m : ℝ) + 1) * w m ≤
      ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l := by
    intro m hm
    have hk := icc_28 ⟨(j : ℕ) - m, by omega⟩ (by rw [Fin.le_def]; simp)
    have e1 : (j : ℕ) - ((j : ℕ) - m) + 1 = m + 1 := by omega
    simp only [e1] at hk
    have e2 : ∑ l ∈ Finset.range (m + 1), x ((j : ℕ) - l) = ∑ l ∈ Finset.Icc ((j : ℕ) - m) j,
        x l := by
      refine Finset.sum_nbij' (fun l => (j : ℕ) - l) (fun k => (j : ℕ) - k) ?_ ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range] at hl; omega
      · intro l hl; simp only [Finset.mem_Icc] at hl; omega
      · intro l _; rfl
    have e3A : ∑ l ∈ Finset.range (m + 1), w l = ∑ l ∈ Finset.range (m + 1),
        x ((j : ℕ) - l) - (m + 1) * x j := by
      simp [hw, Finset.sum_sub_distrib]
    have e4 : w m = x ((j : ℕ) - m) - x j := rfl
    rw [e3A, e2, e4]
    push_cast at hk
    nlinarith
  have h0 : w 0 ≤ 0 := by simp [hw]
  have hij' : (j : ℕ) - ((j : ℕ) - i) = i := by have := Fin.le_def.1 hij; omega
  have hmainA := harmonicBound g hg0 w ((j : ℕ) + 1) h0 hrec ((j : ℕ) - i) (by omega)
  have hH := harmonic_le_one_add_log ((j : ℕ) - i)
  have diffExp : Real.log (((j : ℕ) - i : ℕ) : ℝ) ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos ((j : ℕ) - i) with h | h
    · rw [h]; simpa using Real.log_nonneg hd
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (by omega : (j : ℕ) - i ≤ d))
  have hLogEqBy_122 : x i - x j ≤ Real.log d * (1 + Real.log d / 2) := by
    have e : w ((j : ℕ) - i) = x i - x j := by simp [hw, hij']
    rw [← e]
    calc w ((j : ℕ) - i) ≤ g * (1 + harmonic ((j : ℕ) - i)) := hmainA
      _ ≤ g * (2 + Real.log d) := by
        apply mul_le_mul_of_nonneg_left _ hg0; linarith
      _ = Real.log d * (1 + Real.log d / 2) := by rw [hg]; ring
  rw [hxk i, hxk j] at hLogEqBy_122
  calc ‖gramSchmidt ℝ b i‖ = Real.exp (Real.log ‖gramSchmidt ℝ b i‖) := (Real.exp_log (hpos i)).symm
    _ ≤ Real.exp (Real.log d * (1 + Real.log d / 2) + Real.log ‖gramSchmidt ℝ b j‖) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖gramSchmidt ℝ b j‖ := by
        rw [Real.exp_add, Real.exp_log (hpos j)]
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open Matrix
/-- 借助单调性证明乘积的上界。 -/
private lemma mulBoundAux_27 {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ}
    {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp
/-- 改写后证明N.det为一。 -/
private lemma realTriangularDetEqOne {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (h : ArithAllDegreesFormCond_18 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]
/-- 化简后证明U.map。 -/
private lemma castAux_37 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ}
    (h : ArithAllDegreesFormCond_18 U) :
    ArithAllDegreesFormCond_18 (U.map (Int.cast : ℤ → ℝ)) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩
/-- 由one_apply_eq推出Matrix。 -/
private lemma matrixAux_611 {d : ℕ} : ArithAllDegreesFormCond_18 (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩
/-- 用归纳法证明所需的U存在。 -/
private lemma mulLePow_50 (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, ArithAllDegreesFormCond_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
        ArithAllDegreesFormCond_18 U ∧
      ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ k ∧
        |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ k := by
  induction k with
  | zero =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0Aux
    · exact ⟨1, matrixAux_611, fun i => i.elim0⟩
    obtain rfl : d = 1 := by simp at hd; omega
    have hN1 : N = 1 := by
      ext i j
      rw [Subsingleton.elim i j, hN.1 j, one_apply_eq]
    subst hN1
    refine ⟨1, matrixAux_611, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp
  | succ k ih =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0Aux
    · exact ⟨1, matrixAux_611, fun i => i.elim0⟩
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, d = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := by
      rw [pow_succ] at hd
      exact ⟨(d + 1) / 2, d / 2, by omega, by omega, by omega⟩
    obtain ⟨A, hAEqAdd⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A =
        N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, hBdefCore⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B =
        N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C =
        N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : ArithAllDegreesFormCond_18 A := by
      subst hAEqAdd
      exact ⟨fun i => hN.1 _, fun i j hij =>
          hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : ArithAllDegreesFormCond_18 B := by
      subst hBdefCore
      exact ⟨fun i => hN.1 _, fun i j hij =>
          hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hNEqFromBlocks : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [hAEqAdd]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply,
              finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
          exact (hN.2 _ _ (by rw [Fin.lt_def]; simp; omega)).symm
        · simp [hCdef]
        · simp [hBdefCore]
      rw [h, submatrix_submatrix]
      simp
    obtain ⟨U₁, hU₁, hT₁⟩ := ih a ha A hA
    obtain ⟨U₂, hU₂, hT₂⟩ := ih b hb B hB
    obtain ⟨T₁, hCast_4⟩ : ∃ T, T = U₁.map (Int.cast : ℤ → ℝ) * A := ⟨_, rfl⟩
    obtain ⟨T₂, hCast_5⟩ : ∃ T, T = U₂.map (Int.cast : ℤ → ℝ) * B := ⟨_, rfl⟩
    rw [← hCast_4] at hT₁
    rw [← hCast_5] at hT₂
    have schemeAt_5 : IsUnit T₁.det := by
      rw [hCast_4, det_mul, realTriangularDetEqOne (castAux_37 hU₁),
        realTriangularDetEqOne hA]
      simp
    have schemeAt_6 : IsUnit T₂.det := by
      rw [hCast_5, det_mul, realTriangularDetEqOne (castAux_37 hU₂),
        realTriangularDetEqOne hB]
      simp
    obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) :=
        ⟨_, rfl⟩
    obtain ⟨Z, spaceAux_38⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have hZImpl : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [spaceAux_38, hWdef]
      rw [h']
      linarith
    obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V =
        fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) =
        W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have hEvalLeSingle : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map
        (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [spaceAux_38, Matrix.add_mul, hAlgebraMapEqAeval, Matrix.mul_assoc (U₂.map Int.cast * C),
          nonsing_inv_mul _ schemeAt_5,
        Matrix.mul_one, hCast_4, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [hVdef, fromBlocks_map, hWU, fromBlocks_multiply, hEvalLeSingle, hCast_4, hCast_5]
      simp
    obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [hAlgebraMapEqEval, fromBlocks_multiply, nonsing_inv_mul _ schemeAt_5, nonsing_inv_mul _ schemeAt_6,
          Matrix.neg_mul,
        Matrix.mul_assoc]
      simp
    have hd1Core : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hd0Aux
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have hpowA : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans
          (pow_le_pow_right₀ hd1Core (Nat.le_succ k)), ?_, ?_⟩
      · rw [Fintype.card_fin, mul_one, ← pow_succ']
        exact hpowA
      · rw [Fintype.card_fin, one_mul, ← pow_succ']
        exact hpowA
    obtain ⟨hla, hProdMemLa, hLeAddRight⟩ := hle a (Nat.le_add_right a b)
    obtain ⟨hlb, hLeAddLeft_2, hLeAddLeft⟩ := hle b (Nat.le_add_left b a)
    have hbound : ∀ x y, |fromBlocks T₁ 0 (Z * T₁) T₂ x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        |X x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := by
      rintro (p | p) (q | q)
      · exact ⟨(hT₁ p q).1.trans hla, by simpa [hAlgebraMapEqEval] using (hT₁ p q).2.trans hla⟩
      · simpa [hAlgebraMapEqEval] using (by positivity : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1))
      · refine ⟨(mulBoundAux_27 hZImpl (fun l j => (hT₁ l j).1) p q).trans hLeAddRight, ?_⟩
        simp only [hAlgebraMapEqEval, fromBlocks_apply₂₁, Matrix.neg_apply, abs_neg]
        exact (mulBoundAux_27 (fun i l => (hT₂ i l).2) hZImpl p q).trans hLeAddLeft_2
      · exact ⟨(hT₂ p q).1.trans hlb, by simpa [hAlgebraMapEqEval] using (hT₂ p q).2.trans hlb⟩
    refine ⟨V.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i j => ?_⟩
    · have hdiag : ∀ x, V x x = 1 := by
        rintro (p | p)
        · simp [hVdef, hU₁.1 p]
        · simp [hVdef, hU₂.1 p]
      have hLogBd50 : ∀ x y, finSumFinEquiv x < finSumFinEquiv y → V x y = 0 := by
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [hVdef, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [hVdef]
        · have := q.isLt
          omega
        · simp [hVdef, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => hLogBd50 _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, hNEqFromBlocks, submatrix_mul_equiv, hT, inv_submatrix_equiv,
          inv_eq_left_inv hX]
      exact hbound _ _
/-- 由hN推出MatrixCastCond_3。 -/
theorem clogLePowClog : MatrixCastCond_3 := fun d N hN =>
  mulLePow_50 (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open InnerProductSpace Matrix
open scoped InnerProductSpace
/-- 改写后证明N.det为一。 -/
private lemma detEqOne_8 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (h : ArithAllDegreesFormCond_18 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]
/-- 用外延性验证所需的U存在。 -/
theorem clogBound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E)
    {G g : ℝ} (hg : 0 < g) (hG : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ G)
    (hg' : ∀ k, g ≤ ‖gramSchmidt ℝ b k‖) : ∃ U : Matrix (Fin d) (Fin d) ℤ, ArithAllDegreesFormCond_18 U ∧
      (∀ i, ‖∑ j, (U i j : ℝ) • b j‖ ≤ d * (d : ℝ) ^ Nat.clog 2 d * G) ∧
      ∀ (c : Fin d → ℝ) i, |c i| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b j‖ / g := by
  classical
  have hexpAux := gramSchmidt_def'' ℝ b
  have hYEq_2 : ∀ k l : Fin d, k ≠ l → ⟪gramSchmidt ℝ b k, gramSchmidt ℝ b l⟫_ℝ = 0 :=
    fun k l h => gramSchmidt_orthogonal ℝ b h
  obtain ⟨e, he⟩ : ∃ e, e = gramSchmidt ℝ b := ⟨_, rfl⟩
  simp only [← he] at hexpAux hYEq_2 hG hg'
  have hEPos : ∀ k, 0 < ‖e k‖ := fun k => hg.trans_le (hg' k)
  obtain ⟨N, hXEq_2⟩ : ∃ N : Matrix (Fin d) (Fin d) ℝ, N = Matrix.of fun i k =>
      if k = i then 1 else if k < i then ⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hN : ArithAllDegreesFormCond_18 N :=
    ⟨fun i => by simp [hXEq_2], fun i k hik => by simp [hXEq_2, hik.ne', not_lt.mpr hik.le]⟩
  have isIntAdj72 : ∀ i, b i = ∑ k, N i k • e k := by
    intro i
    have hsplit : ∀ k, N i k • e k =
        (if k = i then e k else 0) + (if k < i then (⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2) • e k else 0) := by
      intro k
      rcases lt_trichotomy k i with h | rfl | h
      · simp [hXEq_2, h, h.ne]
      · simp [hXEq_2]
      · simp [hXEq_2, h.ne', not_lt.mpr h.le]
    conv_lhs => rw [hexpAux i]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true, RCLike.ofReal_real_eq_id, id]
    congr 2
    ext k
    simp
  obtain ⟨U, hU, hUbCore⟩ := clogLePowClog d N hN
  obtain ⟨M, hMdefA⟩ : ∃ M, M = U.map (Int.cast : ℤ → ℝ) * N := ⟨_, rfl⟩
  rw [← hMdefA] at hUbCore
  have hIsUnitEqIsUnitIffNeZero : IsUnit M.det := by
    rw [hMdefA, det_mul, detEqOne_8 hN,
      detEqOne_8 (⟨fun i => by simp [hU.1 i],
          fun i j hij => by simp [hU.2 i j hij]⟩ :
        ArithAllDegreesFormCond_18 (U.map (Int.cast : ℤ → ℝ)))]
    simp
  have mulLeAdd : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ k, M i k • e k := by
    intro i
    simp only [isIntAdj72, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, hMdefA, Matrix.mul_apply]
    simp
  refine ⟨U, hU, fun i => ?_, fun c i => ?_⟩
  · rw [mulLeAdd i]
    calc ‖∑ k, M i k • e k‖ ≤ ∑ k, ‖M i k • e k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (d : ℝ) ^ Nat.clog 2 d * G := by
        gcongr with k
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hUbCore i k).1 (hG k) (norm_nonneg _) (by positivity)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * G := by simp [mul_assoc]
  · simp only [mulLeAdd]
    obtain ⟨x, hxdef⟩ : ∃ x, x = ∑ k, c k • ∑ l, M k l • e l := ⟨_, rfl⟩
    rw [← hxdef]
    obtain ⟨t, htdef⟩ : ∃ t, t = c ᵥ* M := ⟨_, rfl⟩
    have hx : x = ∑ l, t l • e l := by
      rw [hxdef]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, htdef]
      simp [Matrix.vecMul, dotProduct]
    have ht : ∀ l, |t l| ≤ ‖x‖ / g := by
      intro l
      have hinner : ⟪e l, x⟫_ℝ = t l * ‖e l‖ ^ 2 := by
        rw [hx, inner_sum, Finset.sum_eq_single l]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        · intro m _ hml
          rw [real_inner_smul_right, hYEq_2 l m (Ne.symm hml), mul_zero]
        · simp
      have h1 := abs_real_inner_le_norm (e l) x
      rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖e l‖)] at h1
      have h2 : |t l| * ‖e l‖ ≤ ‖x‖ := by
        have h3 : |t l| * ‖e l‖ * ‖e l‖ ≤ ‖x‖ * ‖e l‖ := by nlinarith
        exact le_of_mul_le_mul_right h3 (hEPos l)
      rw [le_div_iff₀ hg]
      exact (mul_le_mul_of_nonneg_left (hg' l) (abs_nonneg _)).trans h2
    have hc : c = t ᵥ* M⁻¹ := by
      rw [htdef, vecMul_vecMul, mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero, vecMul_one]
    rw [show c i = (t ᵥ* M⁻¹) i from congrFun hc i]
    calc |(t ᵥ* M⁻¹) i| ≤ ∑ l, |t l * M⁻¹ l i| := by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin d, ‖x‖ / g * (d : ℝ) ^ Nat.clog 2 d := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (ht l) (hUbCore l i).2 (abs_nonneg _) (div_nonneg (norm_nonneg _) hg.le)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * ‖x‖ / g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
end Arithmetic.AllDegreesForm
end

/- P.M66337 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
noncomputable section
namespace APF.PPM.WCP.BinDeg3
variable {σ : Type} {w : σ → ℝ}
/-- 改写后证明Finsupp.weight非负。 -/
theorem logNonneg5 (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _
variable [Finite σ]
/-- 用归纳法证明乘积的上界。 -/
theorem cardNonneg_2 (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts4 (w := w) (P := (· ≤ T)) hT]
  | insert v s hvAux ih =>
    have hv0Aux := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hvAux, Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.factorial_succ]
    refine submFgIffFinDim hv0Aux fun T hrec hT => ?_
    rw [pts5 hw hvAux (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (pts w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : pts w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((logNonneg5 hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith
end APF.PPM.WCP.BinDeg3
end
end

/- P.M72677 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIcc
/-- 由多项式不等式推出幂的上界。 -/
theorem sizeBound_8 {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have hn : 2 * n * x ≤ 1 := by linarith
    have ih := mul_le_mul_of_nonneg_right (sizeBound_8 hx n hn) (by linarith : 0 ≤ 1 + x)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn hx]
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_126 {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ) (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n :=
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ (1 + 2 * n * ε) * Δ ^ n := mul_le_mul_of_nonneg_right (sizeBound_8 hε n hn) (pow_nonneg hΔ n)
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_143 {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n :=
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΔ n)
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -ε) (by linarith) n
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n
section Cells
variable {B : Type} [Fintype B] [DecidableEq B]
/-- 逐点定义framePre。 -/
def framePre (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊
variable {q : B → ℝ} {a Δ : ℝ}
/-- 改写后证明属于framePre。 -/
theorem frameIffMul (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ framePre q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  rw [framePre, Fintype.mem_piFinset]
  refine forall_congr' fun β => ?_
  have pos : 0 < q β := one_pos.trans_le (hq β)
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ pos, div_lt_iff₀ pos]
/-- 由线性关系推出基数至多为一。 -/
theorem icoCard {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (le_add_of_nonneg_right hy)), abs_le]
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one hx
  have h₃ := Nat.le_ceil (x + y)
  have h₄ := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith
/-- 由线性关系推出基数的上界。 -/
theorem insertLeSubfield (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((framePre q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => Nat.cast_nonneg _) fun β _ => ?_
  have pos : 0 ≤ q β := zero_le_one.trans (hq β)
  have h := (abs_le.1 (icoCard (mul_nonneg ha pos) (mul_nonneg hΔ pos))).2
  rw [add_mul]
  linarith [hq β]
/-- 由线性关系推出乘积的上界。 -/
theorem cardLeFramePre (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((framePre q a Δ).card : ℝ) := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have pos : ∀ β, 0 ≤ q β := fun β => zero_le_one.trans (hq β)
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (pos β) (sub_nonneg.2 hΔ)) fun β _ => ?_
  have h := (abs_le.1 (icoCard (mul_nonneg ha (pos β)) (mul_nonneg (zero_le_one.trans hΔ) (pos β)))).1
  rw [add_mul]
  linarith [hq β]
end Cells
section CastMatrixCond
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}
/-- 改写后证明所需的t存在。 -/
theorem sumBd12 (hV : 0 < V) (hT : V ≤ T.card) (hc : 0 ≤ c) (h : ∑ t ∈ T, f t ≤ V * c) : ∃ t ∈ T, f t ≤ c := by
  have ne : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (hV.trans_le hT))
  refine Finset.exists_le_of_sum_le ne (h.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
/-- 改写后证明所需的t存在。 -/
theorem cBound_31 (ne : T.Nonempty) (hT : T.card ≤ V) (hc : 0 ≤ c) (h : V * c ≤ ∑ t ∈ T, f t) :
    ∃ t ∈ T, c ≤ f t := by
  refine Finset.exists_le_of_sum_le ne (le_trans ?_ h)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
end CastMatrixCond
/-- 由多项式不等式推出所需的t存在。 -/
theorem jLeRk {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V) (hr : 0 < r)
    (hη : 0 ≤ η) (existsCongr : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (hCardLeExp_2 : T₁.card ≤ (1 + η) * V) (cellsAux_28 : (1 - η) * V ≤ T₂.card)
    (cells27 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (hSumLeAdd : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (hSumLeMul_2 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') :
    ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have hVr : 0 < V * r := mul_pos hV hr
  obtain ⟨t', ht', up⟩ : ∃ t' ∈ T₂, m t' ≤ (1 + 4 * η) * r := by
    refine sumBd12 (mul_pos (by linarith) hV) cellsAux_28 (by positivity) (hSumLeAdd.trans ?_)
    have : 1 + η ≤ (1 - η) * (1 + 4 * η) := by nlinarith
    nlinarith
  obtain ⟨t, ht, low⟩ : ∃ t ∈ T₁, ε * ((1 - 3 * η) * r) ≤ ε * m t - k t := by
    refine cBound_31 ne hCardLeExp_2 (mul_nonneg hε.le (mul_nonneg (by linarith) hr.le)) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left cells27 hε.le
    have h₂ : 0 ≤ η ^ 2 * (ε * (V * r)) := by positivity
    nlinarith
  have mid := (step t ht t' ht').trans up
  have hMulEqMulNonneg_4 : 0 ≤ η * r := mul_nonneg hη hr.le
  have small : k t ≤ η * r := by
    have h₁ := mul_le_mul_of_nonneg_left mid hε.le
    have h₂ := mul_le_mul_of_nonneg_right hε' (hk t)
    have h₃ := mul_le_mul_of_nonneg_right hε' hMulEqMulNonneg_4
    nlinarith
  have facBd : (1 - 3 * η) * r ≤ m t := le_of_mul_le_mul_left (by linarith [hk t]) hε
  exact ⟨t, ht, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
end APF.PPM.WittGeo.RPosPiUnivIcc
end
end

/- P.M20280 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 改写后证明PolyMvP7。 -/
theorem cardinalMkLeTrdegMvPoly : PolyMvP7 := by
  intro L σ _ _ v hvAux
  have h := hvAux.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp Submodule Module
noncomputable section
namespace Arithmetic.WittVan
section ContainsSpecialLinearTopCond
variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]
end ContainsSpecialLinearTopCond
section MvPolyAlgebraicIndependent
variable {σ L A : Type*} [Field L] [CommRing A] [Algebra L A]
end MvPolyAlgebraicIndependent
section Step
variable {K L A Y : Type} [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
  [Algebra L A] [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y]
end Step
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
section Graded
variable (K : Type) {O : Type} [Field K] [CommRing O] [Algebra K O]
/-- 由Polynomial.monomial构造polynomialAux_65。 -/
private def polynomialAux_65 (k : ℕ) : O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K
/-- 由定义得polynomialAux_65恒等式。 -/
private lemma polynomialEq_57 (k : ℕ) (u : O) :
    polynomialAux_65 K k u = Polynomial.monomial k u := rfl
variable {K}
/-- 化简后证明乘积恒等式。 -/
private lemma polynomialEq_97 (a b : ℕ) (x y : O) :
    polynomialAux_65 K (a + b) (x * y) = polynomialAux_65 K a x * polynomialAux_65 K b y := by
  simp [polynomialEq_57, Polynomial.monomial_mul_monomial]
/-- 改写后证明乘积恒等式。 -/
private lemma polynomialEq_77 (a b : ℕ) (P Q : Submodule K O) :
    (P * Q).map (polynomialAux_65 K (a + b)) = P.map (polynomialAux_65 K a) * Q.map (polynomialAux_65 K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, polynomialEq_97]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← polynomialEq_97]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)
/-- 用归纳法证明幂恒等式。 -/
private lemma polynomialEq_88 (U : Submodule K O) (k : ℕ) :
    U.map (polynomialAux_65 K 1) ^ k = (U ^ k).map (polynomialAux_65 K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [polynomialEq_57]
  | succ k ih => rw [pow_succ, pow_succ, ih, polynomialEq_77]
/-- 由整数约束推出系数为零。 -/
private lemma coeffEqZero_39 (U : Submodule K O) (s : ℕ) {z : Polynomial O}
    (hz : z ∈ ⨆ j ≤ s, U.map (polynomialAux_65 K 1) ^ j) : z.coeff (s + 1) = 0 := by
  have hle : (⨆ j ≤ s, U.map (polynomialAux_65 K 1) ^ j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s + 1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [polynomialEq_88, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, polynomialEq_57, Polynomial.coeff_monomial]
    simp [show j ≠ s + 1 by omega]
  simpa using hle hz
end Graded
/-- 用归纳法证明DepLiouville。 -/
theorem varArithHouse : DepLiouville := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let U : Submodule K (MvPolynomial σ K) := Submodule.span K (S : Set (MvPolynomial σ K))
  let V : Submodule K (Polynomial (MvPolynomial σ K)) := U.map (polynomialAux_65 K 1)
  have hSubmPolyEqSubm : V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, hVBound, hHnormPoly, -, hpowA⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ + 1) V 0 (hP K σ) hSubmPolyEqSubm
        (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at hpowA
  have hinj : Function.Injective (polynomialAux_65 K 1 : MvPolynomial σ K →
      Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (polynomialAux_65 K 1)
  have hPolyEq_31 : U'.map (polynomialAux_65 K 1) = V' :=
    Submodule.map_comap_eq_of_le (hVBound.trans (LinearMap.map_le_range (f := polynomialAux_65 K 1)))
  have hMatrixEq_26 : U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hVBound (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank : Module.finrank K U' ≤ Fintype.card σ + 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), hPolyEq_31]
    exact hHnormPoly
  have key : U ^ (s + 1) ≤ U' * U ^ s := by
    intro u hu
    have h1 : polynomialAux_65 K (s + 1) u ∈ V ^ (s + 1) := by
      rw [polynomialEq_88]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hpowA h1)
    rw [← hPolyEq_31, polynomialEq_88, ← polynomialEq_77] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hz0Aux := coeffEqZero_39 U s hz
    have hc : w = u := by
      have := congrArg (fun q : Polynomial (MvPolynomial σ K) => q.coeff (s + 1)) hyz
      simpa [polynomialEq_57, Polynomial.coeff_monomial, hz0Aux, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have hiterCore : ∀ j, U ^ (s + j) ≤ U' ^ j * U ^ s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U ^ (s + (j + 1)) = U ^ (s + j) * U := by rw [← add_assoc, pow_succ]
        _ ≤ U' ^ j * U ^ s * U := mul_le_mul' ih le_rfl
        _ = U' ^ j * U ^ (s + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ U' ^ j * (U' * U ^ s) := mul_le_mul' le_rfl key
        _ = U' ^ (j + 1) * U ^ s := by rw [pow_succ, mul_assoc]
  have : FiniteDimensional K U := FiniteDimensional.span_finset K S
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hMatrixEq_26
  let b := Module.finBasis K U'
  let g : Fin (Fintype.card σ + 1) → MvPolynomial σ K := fun i =>
    if h : (i : ℕ) < Module.finrank K U' then (b ⟨i, h⟩ : MvPolynomial σ K) else 0
  have hg : ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have hRestrictScalarsEqBy_2 : U' ≤ I.restrictScalars K := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have hpowI : ∀ j, U' ^ j ≤ (I ^ j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (hRestrictScalarsEqBy_2 hy)
  have hLe_75 : U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have hJU : J ≤ Ideal.span (↑U : Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span : (S : Set (MvPolynomial σ K)) ⊆ U)
  have hJpow : ∀ n, J ^ n ≤ Ideal.span (↑(U ^ n) : Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hJU).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => hLe_75 (hMatrixEq_26 (hg i)), fun j => (hJpow (s + j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin : U' ^ j * U ^ s ≤ (I ^ j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (hpowI j hy)
  exact hfin (hiterCore j hx)
end Arithmetic.WittVan
end
end
end
