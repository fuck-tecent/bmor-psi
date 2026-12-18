import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DistributionLimits2

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 用素数的对数加权局部秩，比较它与截断滤过的阿拉凯洛夫次数。 由有界滤过的阶梯积分估计局部次数，并比较相邻滤过的取值。 -/

/- P.M35359 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

open Classical in
/-- 用存在条件刻画与对数有关的性质。 -/
def resAtTop {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop) : Prop :=
  ∀ (n C₀ : ℕ) (C₁ : ℝ), 10 ≤ C₀ → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C : ℕ, ∀ᶠ J : ℝ in atTop,
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * winMass ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I →
            sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

end APF.ResGeo
end
end

/- P.M12066 -/
section
section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF
section
open RMA CAT0
open ArakDeg
section
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg {C : ℝ} (hC : 200 ≤ C) : d.PrimesIsCoprime C := by
  intro k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν (fun _ => 0) fun _ =>
        IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith

section CoprimeCardCondition
variable {k : ℕ} (E : SuppDeg A k) {p : ℤ × ℤ}

private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs)
      (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem oneBd4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩

private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H)
    (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using
          (Int.cast_le (R := ℝ)).2 le)

private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D :=
        fun v w h => by
  have ne : E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

/-- 逐步推得与对数有关的存在性结论。 -/
private theorem primesLeInt (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.negShift * radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) =>
        (neg_le_abs _).trans (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union disjointSpan]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]

variable {d C} in
private theorem APF.ArakDeg.Log6.logLeMul_6 (h : d.Log6 C) (ν : CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log
        (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

/-- 用线性估计证明半径的比较关系。 -/
private theorem sumBound_21 (hp : E.saMvP (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤
        t * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have inner : t * (E.sumR - (E.rHBd (atTopElim p)).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v,
      (E.R v - (E.z v).mom1) * ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith
end CoprimeCardCondition

/-- 逐步推得 d.IsCoprimeLog C。 -/
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.lowGam {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) : d.IsCoprimeLog C := by
  intro k E p hc hp
  have low := gam.logLeMul_6 E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp
      (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs))
      (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq),
      mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticLowGam {C : ℝ} (hC : 8 * 90 + 200 ≤ C) :
    d.IsCoprimeLog C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.lowGam d (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC

private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C)
    (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤
          log7 C k R H := by
  have expE : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]

/-- 分情况证明 d.IsCoprimeSupp C。 -/
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.dataShare {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) : d.IsCoprimeSupp C := by
  intro k E R p ν hR hc hp hν
  have dEqAdd : E.sumR = k * R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => hν ℓ hDecEq v ((share v).1 ℓ hℓ)
  have low := gam.logLeMul_6 E ν
  have err := dEqAdd ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualAux_3 : ∀ v, radius (E.z v).negShift * radius (E.rHBd (atTopElim p)).negShift ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v))
        (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, dEqAdd, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualAux_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMax3 : Fin k → ℝ, (∀ v, 0 ≤ hMax3 v) →
      (∀ v, ht p - hMax3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v,
          hMax3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v - (E.z v).mom1) * padicLog (𝔓 v) (E.u v p) + ∑ v,
              (E.R v - (E.z v).mom1) * ln v) := by
    intro ln hMax3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMax3 v + k * (2 * Real.log (2 * E.H)))
          (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMax3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 :=
      fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMax3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v) (E.rHBd (atTopElim p))
        (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dualAux_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0)
          (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMax3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k * R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [dEqAdd, hR]]
    linarith

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticDataShare {C : ℝ} (hC : 4 * 90 + 200 + 10 ≤ C) :
    d.IsCoprimeSupp C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.dataShare d (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC

end
end
end
end
end

/- P.M63992 -/
section
section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF
section
open RMA CAT0
open ArakDeg
section
variable {A : AGG} (d : ArakDeg A)
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.massFin {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.LogDeg C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.IsCoprimeMass C := by
  intro k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp),
      ResTriv.errBd d E h₀ gam hC hp⟩

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticMassFin {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.IsCoprimeMass C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.massFin d (h₀ := by norm_num)
      (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.finAux_7 {C₀ C : ℝ} (hC₀ : d.LogDeg C₀) (hC : C₀ + 96 ≤ C) :
    d.PrimesLog3 C := by
  intro k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticFin {C : ℝ} (hC : 90 + 96 ≤ C) : d.PrimesLog3 C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.finAux_7 d (hC₀ := Arithmetic.E.DoubleFactorialPiLeFourTheory.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC

/-- 利用单调性证明 d.SuppMonomialH C。 -/
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.finRangeAux {C₁ C₂ C₃ C : ℝ} (star : d.PrimesIsCoprime C₁)
    (hC₁ : 0 ≤ C₁) (gam : d.Log6 C₂) (hC₂ : 0 ≤ C₂) (hValuePos_31 : 0 ≤ C₃)
    (sections2 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
      d.ratDefect (AGG.sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.SuppMonomialH C := by
  intro a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
      (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  -- 用 n 代表上式，随后只需处理这个新变量。
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticFinRange {C : ℝ} (hC : 200 + 8 * 90 + 2 * 160 + 329 ≤ C) :
    d.SuppMonomialH C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.finRangeAux d (star := Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
      (hC₁ := by norm_num) (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 d (le_refl (90 : ℝ)))
          (hC₂ := by norm_num) (hValuePos_31 := by norm_num)
    (sections2 := fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx) hC

end
end
end
end
end

/- P.M66291 -/
section
section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF
section
open RMA CAT0
namespace APF.CastSeparable
/-- 给出 Λ / 2 * ϱ ^ 2 + ε + B * a * t 的上界。 -/
private theorem powBoundAux_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBd3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
    (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvP4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ}
    (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le,
        Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]

variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ}
  {y : A.M.F}

/-- 给出 -d.suppLog ν y 的上界。 -/
private theorem logBound_112 [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogLog C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤ B)
    (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.negShift + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1A : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundEq := logBound_98 hR B1A ha
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift + a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.negShift + 1 := by rw [hLamBd3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity)
        (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundEq (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundAux_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.negShift ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.negShift + 1) := by rw [hMulEqFieldSimp_5]
  linarith

private theorem mulBoundAux_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

/-- 给出 -d.suppLog ν y 的上界。 -/
private theorem bound [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogLog C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.negShift + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2Impl : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  -- 按条件 small 是否成立分支。
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundAux_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end APF.CastSeparable

open ArakDeg
section
variable {A : AGG} (d : ArakDeg A)

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.fixedSizeLe {C₀ C : ℝ} (box : d.LogLog C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.SgPrimes C := by
  intro B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticBox {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.SgPrimes C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.fixedSizeLe d (box := Arithmetic.E.DoubleFactorialPiLeFourTheory.degLog_3 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end
end
end
end
end

/- P.M62081 -/
section
section

noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFourTheory
open APF

theorem degLog_4 {A : AGG} (d : ArakDeg A) {C : ℝ} (hP : (3 + 4 * √gsRealA) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.NumMap C :=
  ⟨by linarith, finInlBound d hP, degLog_3 d (by linarith), arithmeticBox d (by linarith),
    arithmeticLowGam d (by linarith), arithmeticDataShare d (by linarith),
        hpSumLeSum d (by linarith),
    arithmeticMassFin d hC, arithmeticFin d (by linarith), arithmeticFinRange d (by linarith)⟩

end Arithmetic.E.DoubleFactorialPiLeFourTheory
end
end
end

/- P.M41443 -/
section
section

noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFourTheory
open APF

theorem gaussianRealEq_8 : gsRealA = 3 := by
  have h := APF.gsEqFac 2
  norm_num [Nat.doubleFactorial] at h
  simpa [APF.gsRealA] using h

theorem gaussianRealBound : (3 + 4 * √gsRealA) * Real.pi ≤ 2000 := by
  rw [gaussianRealEq_8]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four Real.pi_pos.le
      (by norm_num)
  linarith

theorem degLog_2 {A : AGG} (d : ArakDeg A) : d.NumMap 2000 :=
  degLog_4 d gaussianRealBound (by norm_num)

end Arithmetic.E.DoubleFactorialPiLeFourTheory
end
end
end

/- P.M77111 -/
section
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RMA APF.ResGeo
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem triEqEvalEq (x y z : M.F) : triA p x y z = evalE7 p (onePt2 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (onePt2 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, onePt2]
  rw [triA, evalE7, nodes]
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hvAux)
  rw [injectiveOnePoint.extend_apply]
  fin_cases i <;> simp [onePt2]

theorem evalEqEqTri (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    RMA.radius (evalE7 p (onePt2 K) ![x, y, z] s) = RMA.radius (triA p x y z) := by
  rw [triEqEvalEq, evalEqEq_10 hM p injectiveOnePoint _ s]

theorem triEq_2 (W : GsGeo K) (g : sgEquiv) (x y z : W.M.F) : g • triA p x y z = triA p (g • x) (g • y) (g • z) := by
  rw [triEqEvalEq, triEqEvalEq, evalEqEq_7 p W g injectiveOnePoint]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem triEqZero : triA p (0 : M.F) 0 0 = 0 := by
  simp only [triA, ite_self, valEqZero45]

theorem triEq_4 {n n' x y z : M.F} (hn : L2F.IsOpp n n') (hx : L2F.stepCan n n' x) (hy : L2F.stepCan n n' y)
    (hz : L2F.stepCan n n' z) (a b c : ℝ≥0) :
    triA p (APF.RMA.box x (a • n)) (APF.RMA.box y (b • n)) (APF.RMA.box z (c • n)) = (APF.RMA.box (triA p x y z) ((a + b + c) • n)) := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sum6 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs; exact hx; exact hy; exact hz) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [triA, triA]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem triEq_6 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curA : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂) :
    triA p (APF.RMA.box x₁ x₃) (APF.RMA.box x₂ x₃) (APF.RMA.box x₁ x₂) = (APF.RMA.box (APF.RMA.box ((2 : ℝ≥0) • x₁) ((2 : ℝ≥0) • x₂)) ((2 : ℝ≥0) • x₃)) := by
  have zero : ∀ {n n' : M.F}, L2F.IsOpp n n' → L2F.stepCan n n' 0 := fun h => h.iffStepComm.2 (evalIff_2 _ _)
  have e₁ := triEq_4 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triEq_4 p o₂ keepAux (zero o₂) keepAux 0 1 1
  have e₃ := triEq_4 p curA keepAux_2 keepAux_3 (curA.stepA keepAux_2 keepAux_3) 1 1 0
  simp only [one_smul, RMA.valEqZero3, boxEqTop, xIdL, triEqZero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem triEqPow {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curA : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂)
    (i₁₂ : RMA.cPair x₁ x₂ = 0) (hMatrixEqZero_8 : RMA.cPair x₃ x₁ = 0) (hMatrixEqZero_9 : RMA.cPair x₃ x₂ = 0) :
    RMA.radius (triA p (APF.RMA.box x₁ x₃) (APF.RMA.box x₂ x₃) (APF.RMA.box x₁ x₂)) ^ 2 =
      4 * (RMA.radius x₁ ^ 2 + RMA.radius x₂ ^ 2 + RMA.radius x₃ ^ 2) := by
  rw [triEq_6 p o₁ o₂ curA keepAux keepAux_2 keepAux_3, ← boxE, ← boxE, val3, mul_pow, powEqMat, powEqMat,
    RMA.matE _ x₃, curA.matE15 keepAux_2 keepAux_3, i₁₂, hMatrixEqZero_8, hMatrixEqZero_9]
  push_cast
  ring

end APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
end
end

/- P.M71135 -/
section
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RMA APF.ResGeo
variable {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem oneInfty4 {Γ : Type} (Z : MSS → Γ) : lab W l Z = l • entF W Z := rfl

omit [Field K] in
theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : MSS → Γ} (h : LocU E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (gEqInl : Function.Surjective f) : LocU fun ω => f (E ω) :=
  h.comp (cardEqSubtype (AddMonoidHom.mk' f add) gEqInl)

section IsCMCond
variable {U V : MSS → ZMod q}

theorem labEqLog (h : LocU U) : RMA.radius (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [labEqPow W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem addGt2 (h : LocU (pairV U V)) : LocU (U + V) :=
  addMonoidHomMkGt h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem labEq_10 (h : LocU (pairV U V)) : (APF.RMA.box (lab W l U) (lab W l V)) = lab W l (pairV U V) := by
  rw [oneInfty4, oneInfty4, oneInfty4, (entropyindep (indepIff.1 h).2.2).1, boxE]

theorem labEq_12 (ho : Odd q) (h : LocU (pairV U V)) :
    (APF.RMA.box (lab W l (U - V)) (lab W l (U + V))) = (APF.RMA.box (lab W l U) (lab W l V)) := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have valE2 : LocU (pairV (U - V) (U + V)) := addMonoidHomMkGt h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [labEq_10 W l valE2, labEq_10 W l h, oneInfty4, oneInfty4]
  exact congrArg _ (leBdEq (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triEq_7 {U' V' : MSS → ZMod q} (h : LocU (pairV U V)) (h' : LocU (pairV U' V')) :
    RMA.radius (triA p (lab W l U') (lab W l (U' + V')) (lab W l V')) =
      RMA.radius (triA p (lab W l U) (lab W l (U + V)) (lab W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : moveVar g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := indepIff.1 h
  rw [← labEqZ W g l hU.1, ← labEqZ W g l hV.1, show moveVar g U + moveVar g V = moveVar g (U + V) from rfl,
    ← labEqZ W g l (addGt2 h).1, ← triEq_2, RMA.radius, RMA.radius, ← dist_smul g (triA p _ _ _), valEqZero4]
end IsCMCond

section NameKind
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem coordEqValBound (a : ℕ) : entF W (coordVar q a) = W.F (PathP.F (coordPart {coordIdx q a})) :=
  congrArg (fun Y => W.F (PathP.F Y)) (coordAuxL hq a)

theorem labCoord (a : ℕ) : L2F.IsOpp (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) := by
  rw [oneInfty4, coordEqValBound hq]
  exact (W.valBd30 _).smul l

theorem labCoord_2 {a b : ℕ} (h : a ≠ b) :
    L2F.stepCan (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) (lab W l (coordVar q b)) := by
  have hd : Disjoint ({coordIdx q a} : Finset MAI) {coordIdx q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have comapBdL := W.valBd40 PathP.evalIff6 (PathP.zeroLeOneMove (Y := coordPart {coordIdx q b}) le_rfl) hd
  rw [PathP.add_comm', PathP.aevalIffEqX] at comapBdL
  rw [oneInfty4, oneInfty4, coordEqValBound hq, coordEqValBound hq]
  exact (W.valBd30 _).smulStepH ((W.valBd30 _).smulStep comapBdL l) l
end NameKind

def natDeg (X Y Z : MSS → ZMod q) : Fin 4 → Fin 4 → MSS → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem finCasesEq_7 (X Y Z : MSS → ZMod q) (i j : Fin 4) : natDeg X Y Z i j = natDeg X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
/-- 以 9 / 2 * (l ^ 2 * Real.log q) 为上界。 -/
theorem triLeLog (hq : 2 ≤ q) (ho : Odd q) {U V : MSS → ZMod q} (h : LocU (pairV U V)) :
    RMA.radius (triA 2 (lab W l U) (lab W l (U + V)) (lab W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have valE2 : LocU fun ω (α : Fin 3) => coordVar q α ω := coordGt hq Fin.valEmbedding
  set X := coordVar q 0
  set Y := coordVar q 1
  set Z := coordVar q 2
  have p₀ : LocU (pairV (X - Z) (Y - X)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : LocU (pairV (X - Z) (Y + Z)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : LocU (pairV (Y - Z) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : LocU (pairV (Y - X) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have hPowEqLeMulOfOneLeLeft_3 : LocU (pairV X Z) := addMonoidHomMkGt valE2 (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have hFinrankEqEq : LocU (pairV Y Z) := addMonoidHomMkGt valE2 (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have hValEqEq_4 : LocU (pairV Y X) := addMonoidHomMkGt valE2 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := triEq_7 W l 2 h p₀
  have t₁ := triEq_7 W l 2 h p₁
  have t₂ := triEq_7 W l 2 h p₂
  have t₃ := triEq_7 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).1
  have snd : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).2.1
  have suppE : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.cPair (lab W l A) (lab W l B) = 0 := fun h => by
    rw [oneInfty4, oneInfty4, mat9, (entropyindep (indepIff.1 h).2.2).2, mul_zero]
  have h₀ := triEqPow 2 (labCoord (W := W) l hq 0) (labCoord l hq 1) (labCoord l hq 2)
    (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide))
    ((RMA.matE _ _).trans (suppE hValEqEq_4)) ((RMA.matE _ _).trans (suppE hPowEqLeMulOfOneLeLeft_3))
    ((RMA.matE _ _).trans (suppE hFinrankEqEq))
  have count := triBound W.mass (fun i j => lab W l (natDeg X Y Z i j)) fun i j => by rw [finCasesEq_7]
  simp only [natDeg, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, labEq_12 W l ho hPowEqLeMulOfOneLeLeft_3, labEq_12 W l ho hFinrankEqEq, labEq_12 W l ho hValEqEq_4,
    boxMidEqL (lab W l Y) (lab W l X), h₀, powEqMat, powEqMat, powEqMat, suppE hPowEqLeMulOfOneLeLeft_3, suppE hFinrankEqEq,
    RMA.matE, suppE hValEqEq_4, fst hPowEqLeMulOfOneLeLeft_3, fst hFinrankEqEq, snd hPowEqLeMulOfOneLeLeft_3, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    labEqLog W l (addGt2 hValEqEq_4)] at count
  linarith

end APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
end
end

/- P.M02445 -/
section
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

theorem oneSmulEq_2 {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = BinFm.toZeroMat (N v)) {s : K × K} (hs : s ≠ 0) :
    suppMonomialD3 hM N D.z s = (D.h hM).fiber s :=
  suppMonomialEq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def mat228 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem matrixEq_237 (K : Type) [Field K] (v : Fin 3) : BinFm.toZeroMat (onePt2 K v) = matZ K (mat228 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [onePt2, BinFm.toZeroMat, mat228, matZ]
theorem matrixEqOne_34 (v : Fin 3) : (mat228 v).det = 1 := by
  fin_cases v <;> simp [mat228]
theorem matLeOne (v : Fin 3) : maxAbs (mat228 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [mat228]
theorem valueNeZero_108 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : AGG} {Γ : Type} {Z : MSS → Γ} {I : Finset MAI} {l : ℝ≥0} {ρ : ℕ}
theorem labEq_8 (P : Nat.Primes) (h : Loc Z) : A.reduceFil P (lab A.toGsGeo l Z) = lab (A.res P) l Z := by
  rw [lab, AGG.resE, AGG.resEq_18 P (ResGeo.setoidKer h), lab]
theorem resEqMatrix_2 (P : Nat.Primes) (y : A.M.F) : A.reduceFil P (mat12 ρ y) = mat12 ρ (A.reduceFil P y) := by
  rw [mat12, mat12, AGG.res10, AGG.resEq_24]

theorem labBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hl : l ≠ 0) (h : DependsOn Z (I : Set MAI)) :
    A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) ∧
    d.D (mat12 ρ (lab A.toGsGeo l Z)) ≤ C * (RMA.radius (lab A.toGsGeo l Z) + 1) ∧
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((mat12 ρ (lab A.toGsGeo l Z)).step a) := by
  have on := PathP.zeroLeOneMove (ResGeo.dependsIffInr.1 h)
  have hcovA := on.evalIff (ξ := l) (by positivity)
  rw [lab, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.filterLoc _ 1 0 one_pos ρ ⟨I, hcovA⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [mat12, L2F.stepE]
  split_ifs
  exacts [SMS.GeneratedBy.top _, .gen ⟨_, _, ⟨I, hcovA⟩, hcovA, rfl⟩, .bot _]

theorem lab_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (h : Loc Z) : A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, RMA.valEqZero3]
    exact (AGG.IsFinGenerated.aevalIff.inlBd 0 one_pos).inlLeDist ρ
  · exact (labBound hA hl h.choose_spec).1

theorem massBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.IsFinGenerated (y v))
    (hρ : ∀ v, BinFm.IntStep (y v) ρ) (P : Nat.Primes) : RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)) ≤
      RMA.radius (evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) (fun v => A.reduceFil P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
    fun v => AGG.suppRes P (hρ v)
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  obtain ⟨evalA2, h0, -, hP⟩ := hA.goodReduction E
  have completionE := (hP P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (valueNeZero_108 ℚ) (valueNeZero_108 _)
  rw [← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), ← oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), hz'] at completionE
  rw [evalEqMonomial (A.res P).mass P injectiveOnePoint fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩]
  exact le_of_sq_le_sq (completionE.ge.trans' (by linarith [h0 P])) (valNN _)

end APF.Ultralimits
end
end

/- P.M54745 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

def sigmaAux (q l : ℕ) : MSS → ℕ := fun ω => ω (ResGeo.coordIdx q l)
def filterAux_4 {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (sigmaAux q l₁), lab W l fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, lab W l (sigmaAux q l₂)]
def labSigma {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂))

def submodAux_226 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, sigmaAux q l₂]
def filterLab (q l₁ l₂ : ℕ) : Finset MAI := {ResGeo.coordIdx q l₁, ResGeo.coordIdx q l₂}
section NameKind
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem filterEqLab {K : Type} [Field K] (W : GsGeo K) (v : Fin 3) : filterAux_4 W l q l₁ l₂ v = lab W l (submodAux_226 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem dependsOnA : DependsOn (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  simp only [ResGeo.pairV, sigmaAux, h (ResGeo.coordIdx q l₁) (by simp [filterLab]), h (ResGeo.coordIdx q l₂) (by simp [filterLab])]
theorem dependsOnSubmod_3 (v : Fin 3) : DependsOn (submodAux_226 q l₁ l₂ v) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOnA h)
  fin_cases v <;> simp [submodAux_226, h₁, h₂]

theorem resEqFilter {A : AGG} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFil P (filterAux_4 A.toGsGeo l q l₁ l₂ v) = filterAux_4 (A.res P) l q l₁ l₂ v := by
  rw [filterEqLab, filterEqLab, labEq_8 P ⟨_, dependsOnSubmod_3 v⟩]
theorem resEqLabSigma {A : AGG} (P : Nat.Primes) :
    A.reduceFil P (labSigma A.toGsGeo l q l₁ l₂) = labSigma (A.res P) l q l₁ l₂ :=
  labEq_8 P ⟨_, dependsOnA⟩

private theorem sigmaEqCoord (hq : 2 ≤ q) (a : ℕ) : sigmaAux q a = fun ω => (ResGeo.coordVar q a ω).val := funext fun ω => by
  have lt : (ω (ResGeo.coordIdx q a) : ℕ) < q - 2 + 2 := (ω (ResGeo.coordIdx q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem coordAux_6 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : LocU (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) :=
  PerfectRingCoprimeTwoLeftTheory.addMonoidHomMkGt (ResGeo.coordGt hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : GsGeo K)
private theorem labEq_11 {Γ Δ : Type} (Z : MSS → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z :=
  congrArg (l • ·) (ResGeo.leBdEq (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem filterEqLab_2 [NeZero q] (hq : 2 ≤ q) : filterAux_4 W l q l₁ l₂ =
    ![lab W l (ResGeo.coordVar q l₁), lab W l (ResGeo.coordVar q l₁ + ResGeo.coordVar q l₂), lab W l (ResGeo.coordVar q l₂)] := by
  simp only [filterAux_4, sigmaEqCoord hq, ← ZMod.val_add, labEq_11 W _ (ZMod.val_injective q)]
  rfl
private theorem labSigmaEqLab [NeZero q] (hq : 2 ≤ q) :
    labSigma W l q l₁ l₂ = lab W (3 / 2 * l) (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) := by
  rw [labSigma, sigmaEqCoord hq, sigmaEqCoord hq]
  exact labEq_11 W (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end NameKind

/-- 借助整数运算证明对数的等式。 -/
theorem labSigmaEqLog {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    RMA.radius (labSigma W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, RMA.radius (filterAux_4 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      RMA.cPair (filterAux_4 W l q l₁ l₂ v) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have valE2 := coordAux_6 hq h
  have nested : ∀ {Z : MSS → ZMod q}, LocU Z → ResGeo.DetBy Z (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) →
      RMA.radius (lab W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        RMA.cPair (lab W l Z) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun hZImpl fn => by
    rw [labSigmaEqLab W hq, RMA.matE, matrixEqMul_26 W _ _ valE2.1 fn, hZImpl.H, ZMod.card]
    exact ⟨PerfectRingCoprimeTwoLeftTheory.labEqLog W l hZImpl, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [labSigmaEqLab W hq, labEqPow W _ valE2.1, valE2.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [filterEqLab_2 W hq]
    fin_cases v
    · exact nested (ResGeo.indepIff.1 valE2).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (PerfectRingCoprimeTwoLeftTheory.addGt2 valE2) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (ResGeo.indepIff.1 valE2).2.1 fun _ _ e => congrArg Prod.snd e
theorem distLeLog_3 {K : Type} [Field K] (W : GsGeo K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (mat12 ρ (filterAux_4 W l q l₁ l₂ v)) (filterAux_4 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (submodAux_226 q l₁ l₂ v) := ⟨_, dependsOnSubmod_3 v⟩
  rw [← ((labSigmaEqLog W l hq h).2 v).1, filterEqLab, labEqPow _ _ loc, dist_comm]
  exact distLePow_11 _ l loc hρ
theorem evalEqLeLog {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : GsGeo K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    RMA.radius (evalE7 2 (onePt2 K) (filterAux_4 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [filterEqLab_2 W (by omega), PerfectRingCoprimeTwoLeftTheory.evalEqEqTri 2 W.mass]
  exact PerfectRingCoprimeTwoLeftTheory.triLeLog W l (by omega) ho (coordAux_6 (by omega) h)
theorem massLeLog {A : AGG} {d : ArakDeg A} {C} (hA : d.NumMap C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) (fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := massBound hA (y := fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v))
    (fun v => filterEqLab A.toGsGeo v ▸ lab_5 hA ⟨_, dependsOnSubmod_3 v⟩) (fun v => supportMonomMatrix ρ _) P
  simp only [resEqMatrix_2, resEqFilter] at red
  have opTgt := (distBd22 P injectiveOnePoint (fun v => mat12 ρ (filterAux_4 (A.res P) l q l₁ l₂ v))
    (filterAux_4 (A.res P) l q l₁ l₂) (0 : AlgClosZMod P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => distLeLog_3 (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at opTgt
  have hLeSqrtOfSqLeEq_3 := Real.le_sqrt_of_sq_le (evalEqLeLog (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : AlgClosZMod P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add opTgt hLeSqrtOfSqLeEq_3).trans_eq (add_comm _ _)))

end APF.Ultralimits
end
end

/- P.M84723 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

variable {A : AGG}
abbrev massOnePoint (A : AGG) (y : Fin 3 → A.M.F) : A.M.F := suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)
abbrev resAux_9 (A : AGG) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) w (0 : AlgebraicClosure (ZMod P))
def logAux_66 (d : ArakDeg A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

/-- 逐步推得 A.IsFinGenerated (massOnePoint A y) 等条件。 -/
theorem errBound_3 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.IsFinGenerated (y v))
    (hρ : ∀ v, BinFm.IntStep (y v) ρ) :
    A.IsFinGenerated (massOnePoint A y) ∧ BinFm.IntStep (massOnePoint A y) (3 * ρ) ∧ d.D (massOnePoint A y) ≤ logAux_66 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logAux_66 d C y ρ) ∧
      ∀ P, dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  have dEqAdd : D.sumR = 3 * ρ := by simp [BinFm.Data.sumR, hR]
  have e : massOnePoint A D.z = (D.h A.mass).fiber (atTopElim (0, 1)) := by
    rw [show atTopElim (0, 1) = (0, 1) by simp [atTopElim]]
    exact oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)
  have eβ : d.log14 C E (0, 1) = logAux_66 d C D.z ρ := by
    simp [ArakDeg.log14, logAux_66, E, dEqAdd, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), ← dEqAdd]
    exact D.oneInfty (valueNeZero_108 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
      fun v => AGG.suppRes P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (resAux_9 A P fun v => A.reduceFil P (D.z v)) =
        (D'.h (A.res P).mass).fiber (((0 : ℤ) : AlgClosZMod P), ((1 : ℤ) : AlgClosZMod P)) := by
      rw [Int.cast_zero, Int.cast_one, ← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), hz']
      exact evalEqMonomial (A.res P).mass P injectiveOnePoint (fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.sumR : ℝ) * _ = _
    rw [dEqAdd]
    push_cast
    ring

theorem dBoxGt {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, BinFm.IntStep (y v) ρ) (hf : ∀ v, BinFm.IntStep (f v) ρ)
    {I I' : Finset MAI} (hI' : Disjoint I I')
    (wyA : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((f v).step a)) :
    massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f)) := by
  obtain ⟨D'', hAlgIndependentEqBy, complexAux_12, -⟩ := equivFinE (M := A.M) injectiveOnePoint fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [← complexAux_12, massOnePoint, massOnePoint, massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), oneSmulEq_2 _ D' hg' (valueNeZero_108 ℚ),
    oneSmulEq_2 _ D'' hAlgIndependentEqBy (valueNeZero_108 ℚ)]
  exact A.eEqMass D D' D'' I I' hI' wyA wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hAlgIndependentEqBy v).trans (hg v).symm⟩ (congrFun complexAux_12) _ (valueNeZero_108 ℚ)

theorem matrixBound_76 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, BinFm.IntStep (f v) ρ) (u : A.M.F) :
    ∑ v, RMA.cPair (f v) u ≤ RMA.cPair (massOnePoint A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)]
  exact BinFm.aId D _ (valueNeZero_108 ℚ) u

end APF.Ultralimits
end
end

/- P.M27851 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

variable {A : AGG} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev finiteTypeEqSpec (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)

theorem distLeLog_4 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (finiteTypeEqSpec A l q l₁ l₂ ρ v) (filterAux_4 A.toGsGeo l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  distLeLog_3 _ hq h hρ v

/-- 逐步推得对数的比较关系。 -/
theorem distLeLog_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) (labSigma A.toGsGeo l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, hvAux⟩ := labSigmaEqLog A.toGsGeo l (by omega : 2 ≤ q) h
  set u := labSigma A.toGsGeo l q l₁ l₂
  have up : RMA.radius (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) ≤ RMA.radius u + 3 * δ := by
    have := massLeLog hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (valNN u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - RMA.radius u * δ ≤ RMA.cPair (finiteTypeEqSpec A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := matLeDist u (filterAux_4 A.toGsGeo l q l₁ l₂ v) (finiteTypeEqSpec A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((distLeLog_4 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (valNN u)
    rw [RMA.matE u, RMA.matE u, (hvAux v).2, dist_comm] at h₁
    linarith
  have low := matrixBound_76 (f := finiteTypeEqSpec A l q l₁ l₂ ρ) (fun v => supportMonomMatrix ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (valNN u), intIoi]
  have := pow_le_pow_left₀ (valNN _) up 2
  nlinarith [one 0, one 1, one 2]

/-- 用线性估计证明距离的比较关系。 -/
theorem distBound_139 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v))) ≤ 1)
    (h₂ : dist (A.reduceFil P (massOnePoint A fun v => (APF.RMA.box (y v) (f v)))) (resAux_9 A P fun v => A.reduceFil P (APF.RMA.box (y v) (f v))) ≤ 1)
    (h₃ : dist (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f))) ≤ 1)
    (h₄ : dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ≤ 1) :
    dist (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (APF.RMA.box (resAux_9 A P w) (A.reduceFil P u)) ≤
      2 * ∑ v, dist (A.reduceFil P (y v)) (w v) + (6 + 3 * δ + dist (massOnePoint A f) u) := by
  have red : ∀ x x', dist (A.reduceFil P x) (A.reduceFil P x') ≤ dist x x' := fun x x' => by
    simpa using (AGG.distBd3 P).dist_le_mul x x'
  have evalBd : ∀ z z', dist (resAux_9 A P z) (resAux_9 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (distBd22 P injectiveOnePoint z z' _).1
  have lab : ∀ v, dist (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (w v) (A.reduceFil P (f' v))) ≤
      dist (A.reduceFil P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v))) (APF.RMA.box (w v) (A.reduceFil P (f' v)))
    linarith [distBd (A.reduceFil P (y v)) (A.reduceFil P (f v)) (w v) (A.reduceFil P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := evalBd (fun v => A.reduceFil P (APF.RMA.box (y v) (f v))) fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))
  have s₂ := evalBd (fun v => A.reduceFil P (y v)) w
  have s₃ := distBd (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)) (resAux_9 A P w) (A.reduceFil P u)
  have s₄ := dist_triangle (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) (resAux_9 A P w)
  have s₅ := dist_triangle4 (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f)))
    (APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f))) (APF.RMA.box (resAux_9 A P w) (A.reduceFil P u))
  have s₆ := dist_triangle_left (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f)))
    (resAux_9 A P fun v => A.reduceFil P (APF.RMA.box (y v) (f v)))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [lab 0, lab 1, lab 2, red (massOnePoint A f) u]

end APF.Ultralimits
end
end

/- P.M37323 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.NatLtLtMul
open ResGeo

section LocU
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem smIndep {E : MSS → Γ} (h : LocU E) (e : Γ ≃ Δ) : LocU fun ω => e (E ω) := h.comp (uniqueSymmApply e)
theorem singleSumEqSingleGt {E : MSS → Γ} (h : LocU E) : LocU fun ω (_ : Unit) => E ω :=
  smIndep h (Equiv.funUnique Unit Γ).symm
theorem coordGt2 {E : Fin 2 → MSS → Γ} : (LocU fun ω α => E α ω) ↔ LocU (pairV (E 0) (E 1)) := by
  refine ⟨fun h => smIndep h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert smIndep h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem addGt2 [AddCommGroup Γ] {A B : MSS → Γ} (h : LocU (pairV A B)) : LocU (pairV (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := indepIff.1 h
  obtain ⟨h₁, h₂⟩ := hi.mvPDvdEval hA fun b => Equiv.addRight b
  exact indepIff.2 ⟨h₁, hB, h₂⟩
theorem cardBound_28 {E : MSS → Γ} (h : LocU E) (A : Finset Γ) :
    eventProb (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, prodMes.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [eventProb, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
end LocU

theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
theorem mesSmLe {A A' : MSS → Prop} (h : ∀ ω, A ω → A' ω) : eventProb A ≤ eventProb A' := measureReal_mono h

theorem subLeLog_3 {S : MSS → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have hLocEq_63 : Loc fun ω => S ω % q := h.comp (· % q)
  have locGt : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (pairV (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    logBdLe (hLocEq_63.evalEqZero locGt) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := addBd24 hLocEq_63 locGt
  have h₃ := logBd28 locGt
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem powLeBinEntropy {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  (add_le_add) (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem sigmaLtQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : sigmaAux q l ω < q :=
  (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
def zMod_115 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def wfDvdComap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : Fin q := ⟨sigmaAux q l ω, sigmaLtQ hq l ω⟩
theorem neZeroInj {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : LocU (pairV (wfDvdComap hq l₁) (wfDvdComap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zMod_115 q (coordVar q l ω) = wfDvdComap hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l ω))
  have := smIndep (coordGt2.1 (coordGt hq ⟨_, inj⟩)) ((zMod_115 q).prodCongr (zMod_115 q))
  simpa [he] using this

def zModInr {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

/-- 用反证法证明 Fin M, LocU (pairV Y Z) 等条件。 -/
theorem pderivEqAeval {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : MSS → Γ} {X : MSS → Fin q}
    {Z : MSS → Δ} (hu : LocU (pairV X Z)) (hi : Indep E (pairV X Z)) :
    ∃ Y : MSS → Fin M, LocU (pairV Y Z) ∧ Indep E (pairV Y Z) ∧ eventProb (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hIndepEqAlgIndependent⟩ := isRatLeSqrt (Fin M) (hi.1.evalEqZero hu.1)
  have h₁ : LocU (pairV U (pairV X Z)) :=
    indepIff.2 ⟨hU, hu, hIndepEqAlgIndependent.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (zModInr h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (zModInr h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (indepIff (E' := fun ω => (zModInr h (X ω, U ω)).2).1 (smIndep h₁ e)).1
  · refine (hIndepEqAlgIndependent.elimA hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (indepIff.1 hu).1
    refine (mesSmLe fun ω hω => ?_).trans ((cardBound_28 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [zModInr, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

/-- 利用单调性证明 ℕ, (∀ ω, Y ω < q) 等条件。 -/
theorem flatLeCard {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : MSS → Γ}
    (hi : Indep E (pairV (sigmaAux q l₁) (sigmaAux q l₂))) : ∃ Y : MSS → ℕ, (∀ ω, Y ω < q) ∧ LocU (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pairV (fun ω => Y ω / N) (sigmaAux q l₂)) ∧ Indep E (pairV Y (sigmaAux q l₂)) ∧
      eventProb (fun ω => sigmaAux q l₁ ω ≠ Y ω) ≤ N / q := by
  have inlInr := NeZero.pos N
  obtain ⟨Y, hu, hY, opTgt⟩ := pderivEqAeval (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN inlInr) inlInr)
    (Nat.div_mul_le_self q N) (neZeroInj hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [pairV, Prod.mk.injEq, wfDvdComap, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zMod_115 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zMod_115 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (indepIff (E := fun ω => (zMod_115 N).symm (Y ω).modNat)
    (E' := pairV (fun ω => (Y ω).divNat) (wfDvdComap hq l₂))).1 (smIndep hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, opTgt.trans ?_⟩
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) inlInr
    omega

end APF.Ultralimits.NatLtLtMul
end
end

/- P.M35848 -/
section
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.NatLtLtMul
open RMA ResGeo

section Weights
variable {n : ℕ} {σ : Type}
def szpiroCount (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem topEqLast (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem szpiroCountEq (s t : σ → ℝ≥0) : szpiroCount n (s + t) = szpiroCount n s + szpiroCount n t := by
  funext q
  simp only [szpiroCount, top, Pi.add_apply]
  split_ifs <;> simp
theorem topLeOne : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [topEqLast]
theorem topEqMul (κ : ℝ) : eNNRealLeMetric n κ (top n 1) = n * κ := by
  cases n <;> simp [eNNRealLeMetric, topEqLast, apply_ite NNReal.toReal]
theorem szpiroCountEqSum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (szpiroCount n s x : ℝ) * cardEqT σ n κ x y * szpiroCount n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, szpiroCount, topEqLast, apply_ite NNReal.toReal, cardEqT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : BotCases W n) (E : MSS → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem lab_7 (c : ℝ≥0) {Δ : Type} {Z : MSS → Δ} (h : Loc Z) : SmComb W Z (lab W c Z) :=
  ⟨(topBot7 _).stepBd c fun t => FMS.sMem3 (.gen ⟨_, t, setoidKer h, rfl⟩),
    fun g hg => by rw [labEqZ W g c h, hg]⟩
omit [NeZero p] in
theorem topBot_9 {Δ : Type} (Z : MSS → Δ) : SmComb W Z 0 := ⟨(topBot7 _).stepEqBot, fun g _ => valEqZero4 g⟩

variable (h : SmOnePt ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
include hE
theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← RMA.valEqZero3 (ζ E 0), ← h.smul E 0 0 hE, smul_zero]
theorem matrixEqSum_12 (s t : σ → ℝ≥0) :
    RMA.cPair (ζ E (szpiroCount n s)) (ζ E (szpiroCount n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, szpiroCountEqSum]
theorem mat173 (a b c : σ × Fin n → ℝ≥0) :
    RMA.cPair (ζ E a) (ζ E (b + c)) = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem szpiroCountEqZeta (α : σ) : ζ E (szpiroCount n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [szpiroCount, top, this]

variable {Δ : Type} {Z : MSS → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem matrixEq_287 (hy : SmComb W Z y) (hy' : SmComb W Z y') (a b : σ × Fin n → ℝ≥0) :
    RMA.cPair (APF.RMA.box (ζ E a) y) (APF.RMA.box (ζ E b) y') = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair y y' := by
  have norm : ∀ a {y}, SmComb W Z y → RMA.radius (APF.RMA.box (ζ E a) y) ^ 2 = RMA.radius (ζ E a) ^ 2 + RMA.radius y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (topBot_9 Z)
    rwa [valEqZero87 h hE, boxEqTop] at this
  rw [RMA.cPair, RMA.cPair, RMA.cPair, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem addEq_278 (hy : SmComb W Z y) (a b : σ × Fin n → ℝ≥0) : (APF.RMA.box (APF.RMA.box (ζ E a) y) (ζ E b)) = (APF.RMA.box (ζ E (a + b)) y) := by
  have left := fun a => matrixEq_287 h hE hi hy hy a
  have right := fun a b => matrixEq_287 h hE hi hy (topBot_9 Z) a b
  simp only [boxEqTop, matEqZero, add_zero] at right
  have add := mat173 h hE (a + b) a b
  have sq : RMA.radius (APF.RMA.box (APF.RMA.box (ζ E a) y) (ζ E b)) ^ 2 = RMA.radius (APF.RMA.box (ζ E (a + b)) y) ^ 2 := by
    rw [powEqMat, ← matEqPow, ← matEqPow (APF.RMA.box _ y), left, left, right, matEqPow (ζ E (a + b)), h.add E a b hE,
      powEqMat, matEqPow]
    ring
  refine (wId ((sq_le_sq₀ (valNN _) (valNN _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← matEqPow, left, left, right, add]
  ring
end Family

section One
variable {E : MSS → ZMod (p ^ n)} (hE : LocU E)
include hE
theorem zetaEqMul : RMA.radius (zeta ζ E) ^ 2 = n * κ := by
  simpa [matEqPow] using! matrixEqSum_12 h (E := fun _ : Unit => E) (singleSumEqSingleGt hE) 1 1
theorem zetaEqMul_2 : RMA.radius (zeta ζ E) = √(n * κ) := by
  rw [← zetaEqMul h hE, Real.sqrt_sq (valNN _)]
theorem zetaEq (g : sgEquiv) : g • zeta ζ E = zeta ζ (moveVar g E) := h.zMod_5 _ _ g (singleSumEqSingleGt hE)
theorem zetaAux_3 {Δ : Type} {Z : MSS → Δ} (hZImpl : DetBy E Z) : SmComb W Z (zeta ζ E) :=
  ⟨h.yMembership _ _ (singleSumEqSingleGt hE), StabFix.mono (fun g hg => by rw [zetaEq h hE, hg]) hZImpl⟩
theorem zetaEq_3 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    (APF.RMA.box (zeta ζ (fun ω => E ω + f (Z ω))) (lab W l Z)) = (APF.RMA.box (zeta ζ E) (lab W l Z)) := h.submoduleZMod_22 E Z f _ hE hi topLeOne
theorem distLeMul_36 {E' : MSS → ZMod (p ^ n)} (hEImpl : LocU E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hEImpl).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast topLeOne
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem matrixEqMul_31 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    RMA.cPair (zeta ζ E) (lab W c (pairV E Z)) = c * (n * κ₁) := by
  have := h.submoduleZMod_45 E Z (fun q => top n 1 q.2) hE hi
  rw [lab, one_smul, topEqMul] at this
  rw [lab, matE2, ← this]
  rfl
end One

section Two
theorem zetaEqSzpiroCount {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1))) = ζ E (szpiroCount n 1) := by
  rw [← szpiroCountEqZeta h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq]
  congr 2
  funext α
  fin_cases α <;> simp
theorem zetaEq_2 {A B : MSS → ZMod (p ^ n)} (hu : LocU (pairV A B)) :
    (APF.RMA.box (zeta ζ (fun ω => A ω + B ω)) (zeta ζ B)) = (APF.RMA.box (zeta ζ A) (zeta ζ B)) := by
  have h₁ : LocU fun ω α => ![A, B] α ω := coordGt2.2 hu
  have h₂ : LocU fun ω α => ![fun ω => A ω + B ω, B] α ω := coordGt2.2 (addGt2 hu)
  refine (zetaEqSzpiroCount h h₂).trans (Eq.trans ?_ (zetaEqSzpiroCount h h₁).symm)
  rw [← h.mvPDvdEval ![A, B] (szpiroCount n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end APF.Ultralimits.NatLtLtMul
end
end

/- P.M74502 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA NatLtLtMul

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def isHomogDvdCastRingHom (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def valuationBound_7 (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem zetaEq_4 (E : Fin 2 → MSS → ZMod (p ^ n)) :
    isHomogDvdCastRingHom ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem valuationBoundEqSzpiroCount (E : Fin 2 → MSS → ZMod (p ^ n)) : valuationBound_7 ζ E = ζ E (szpiroCount n ![2, 1]) := rfl
private theorem valuationBoundEqMul_3 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    RMA.radius (valuationBound_7 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← matEqPow, valuationBoundEqSzpiroCount, matrixEqSum_12 h hE]
  norm_num

theorem evalEqOnePoint_2 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    let hP := evalE7 p (onePt2 _) (isHomogDvdCastRingHom ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (valuationBound_7 ζ E) ^ 2 ≤ 5 * (n * κ) - RMA.radius hP ^ 2 := by
  intro hP
  have three := evalEqOnePoint W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : valuationBound_7 ζ E = (APF.RMA.box (zeta ζ (E 0)) (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))) := by
    rw [zetaEqSzpiroCount h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq, valuationBoundEqSzpiroCount]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zetaEq_2 h (coordGt2.1 hE), ← zetaEq_4] at three
  have hcoordEach := matBd hP (zeta ζ (E 0)) (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))
  rw [← split, matE hP (zeta ζ _), matE hP (APF.RMA.box _ _)] at hcoordEach
  rw [intIoi, valuationBoundEqMul_3 h hE]
  linarith

section zetaAux_14
variable (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))

private def submodAux_480 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω, sigmaAux q l₂]
private theorem submodSigma (v : Fin 3) : ResGeo.DetBy (submodAux_480 q l₁ l₂ v) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [submodAux_480, e₁, e₂]
private def shift (E : Fin 2 → MSS → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : MSS) : ZMod (p ^ n) :=
  E α ω + ![(sigmaAux q l₁ ω : ZMod (p ^ n)), sigmaAux q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem distLeLog_16 (z : Fin 3 → W.M.F) :
    ∑ v, dist (APF.RMA.box (z v) (lab W l (submodAux_480 q l₁ l₂ v))) (APF.RMA.box (z v) (filterAux_4 W l q l₁ l₂ v)) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω := hi.2.1.rootConjecture (submodSigma 1)
  have carry : dist (ResGeo.entF W fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω) (ResGeo.entF W fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((ResGeo.distEqSub_2 loc fun _ _ e => congrArg (· % q) e).trans_le (subLeLog_3 loc ?_))
    intro ω
    linarith [sigmaLtQ hq l₁ ω, sigmaLtQ hq l₂ ω]
  have one := distBd (z 1) (lab W l (submodAux_480 q l₁ l₂ 1)) (z 1) (filterAux_4 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show filterAux_4 W l q l₁ l₂ 0 = lab W l (submodAux_480 q l₁ l₂ 0) from rfl,
    show filterAux_4 W l q l₁ l₂ 2 = lab W l (submodAux_480 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem labEq_21 {g : sgEquiv} (hg : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α)
    (hW : moveVar g (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) = ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (v : Fin 3) :
    g • (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v))) = (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v))) := by
  obtain ⟨u₀, u₁, -⟩ := ResGeo.indepIff.1 (coordGt2.1 hE)
  have u : ∀ v, LocU (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (ResGeo.indepIff.1 (addGt2 (coordGt2.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (submodAux_480 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (submodSigma v)
  have move : moveVar g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + submodAux_480 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [submodAux_480, h₀, h₁, add_add_add_comm]
  rw [ResGeo.isoWithEq, (lab_7 l ind.2.1).2.mono (submodSigma v) g hW]
  exact (congrArg (APF.RMA.box · _) ((zetaEq h (u v) g).trans (congrArg _ move))).trans (zetaEq_3 h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem shiftGt : (LocU fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) :=
  hi.mvPDvdEval hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
/-- 以 2 * δ + 2 * l * √(Real.log 2) 为上界。 -/
private theorem distLeLog_9 {δ : ℝ}
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ δ) :
    dist (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := ResGeo.locE5 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v)))) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, evalEqEq_7 p W g injectiveOnePoint]
    simp only [labEq_21 h hE hi hg' hW]
  have move : g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) = (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) := by
    rw [ResGeo.isoWithEq, labSigma, (lab_7 _ hi.2.1).2 g hW, valuationBoundEqSzpiroCount, h.zMod_5 E _ g hE, funext hg', valuationBoundEqSzpiroCount]
  have opTgt : dist h₀ (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((distBd22 p injectiveOnePoint _ _ _).1.trans (distLeLog_16 hq hi _)) hδ)
  have valuationIff_2 : dist h₀ (g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) = dist h₀ (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) := by
    rw [← dist_smul g h₀ (APF.RMA.box _ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) h₀]

include h hE hi in
private theorem matrixEqMul_44 : RMA.cPair (zeta ζ (E 0)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) = 2 * (n * κ) := by
  have := matrixEq_287 h hE hi (topBot_9 _) (lab_7 (3 / 2 * l) hi.2.1) (szpiroCount n (Pi.single 0 1)) (szpiroCount n ![2, 1])
  rw [boxEqTop, matrixEqSum_12 h hE, szpiroCountEqZeta h hE] at this
  simpa using! this

include h hE in
private theorem matrixLeMul_8 {Δ : Type} {A : MSS → ZMod (p ^ n)} {Z : MSS → Δ} (hA : LocU A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (ResGeo.pairV A Z)) (c : ℝ≥0) :
    RMA.cPair (zeta ζ fun ω => A ω + E 0 ω) (APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z))) ≤ c * (n * κ₁) := by
  have u₀ : LocU (E 0) := (ResGeo.indepIff.1 (coordGt2.1 hE)).1
  have u : LocU (ResGeo.pairV A (E 0)) := ResGeo.indepIff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have specA : ResGeo.SmComb W (ResGeo.pairV A Z) (zeta ζ A) := zetaAux_3 h hA fun _ _ e => congrArg Prod.fst e
  have fL : ResGeo.SmComb W (ResGeo.pairV A Z) (lab W c (ResGeo.pairV A Z)) := lab_7 c hi.2.1
  have evalBd := distBd (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z))) (zeta ζ (E 0))
  rw [dist_self, add_zero, zetaEq_2 h u, boxMidEqL (zeta ζ A), ← szpiroCountEqZeta h hE, valuationBoundEqSzpiroCount, addEq_278 h hE hi fL] at evalBd
  have sq := pow_le_pow_left₀ dist_nonneg evalBd 2
  rw [h.prod E _ _ _ _ _ hE hi specA fL, h.add E _ _ hE, boxMidEqL (ζ E _), dist4, intIoi, intIoi,
    matrixEqMul_31 h hA hAZ, zetaEqMul h hA, zetaEqMul h (ResGeo.indepIff.1 (addGt2 u)).1,
    ← matEqPow (APF.RMA.box _ _), matrixEq_287 h hE hi fL fL, matEqPow, matEqPow] at sq
  rw [valuationBoundEqSzpiroCount]
  linarith

include h hE hq hi in
/-- 利用外延性证明赋值的比较关系。 -/
private theorem matrixLeBinEntropy (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    RMA.cPair (zeta ζ (shift E q l₁ l₂ 0)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have padicNormPLtOne : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, hYDvdQ, hA, hAZ, hY, opTgt⟩ := flatLeCard (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace opTgt := opTgt.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have binBd : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((powLeBinEntropy h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : ResGeo.DetBy (ResGeo.pairV Y (sigmaAux q l₂))
      (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂))) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have univ6 : ResGeo.DetBy (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂)))
      (ResGeo.pairV Y (sigmaAux q l₂)) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := matrixLeMul_8 h hE hA hAZ (hY.mono (fun _ _ e => e) univ6) (3 / 2 * l)
  rw [show lab W _ _ = lab W _ (ResGeo.pairV Y (sigmaAux q l₂)) from congrArg (_ • ·) (ResGeo.leBdEq univ6 back)] at exact
  have impMulDivCan : LocU (shift E q l₁ l₂ 0) := (ResGeo.indepIff.1 (coordGt2.1 (shiftGt hE hi).1)).1
  have hZModEqIndepIff : LocU fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (ResGeo.indepIff.1 (addGt2 (ResGeo.indepIff.2
    ⟨hA, (ResGeo.indepIff.1 (coordGt2.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (univ6 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have derivationRatFunc_2 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (distLeMul_36 h impMulDivCan hZModEqIndepIff).trans (mul_le_mul_of_nonneg_left (binBd
      (ResGeo.binBd2 ((impMulDivCan.1.evalEqZero hZModEqIndepIff.1).comp fun x => x.1 - x.2) 0) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω ?_).trans opTgt) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have mvPLeRk : ∀ {Z : MSS → ℕ}, (∀ ω, Z ω < q) → (Set.range (ResGeo.pairV Z (sigmaAux q l₂))).ncard ≤ q ^ 2 := fun hZImpl => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [hZImpl ω, sigmaLtQ hq]
  have logLePow_31 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have differentiableOnGtEval : dist (labSigma W l q l₁ l₂) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂))) ≤ 3 * l * η := by
    have h₁ := binBd (ResGeo.subLeBinEntropy hi.2.1 hY.2.1 (mvPLeRk (sigmaLtQ hq l₁))) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have h₂ := binBd (ResGeo.subLeBinEntropy hY.2.1 hi.2.1 (mvPLeRk hYDvdQ)) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e.symm rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have swap := ResGeo.logBdLe (hY.2.1.evalEqZero hi.2.1) (Z' := ResGeo.pairV (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (ResGeo.pairV Y (sigmaAux q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (distBd73 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have val7 : RMA.radius (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have hOnePointDistinct_2 : 0 ≤ n * κ := zetaEqMul h impMulDivCan ▸ sq_nonneg _
    have h₁ : RMA.radius (valuationBound_7 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [valuationBoundEqMul_3 h hE, mul_pow, Real.sq_sqrt hOnePointDistinct_2]; linarith) (by positivity) |>.2
    have h₂ : RMA.radius (labSigma W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(labSigmaEqLog W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt padicNormPLtOne]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) padicNormPLtOne]) (by positivity) |>.2
    have h₃ := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) 0 0
    rw [boxEqTop] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := matLeDist (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := matLeDist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))
    (APF.RMA.box (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂))))
  have dp := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂)))
  rw [dist_self, zero_add] at dp
  rw [matE (APF.RMA.box _ _), matE (APF.RMA.box _ _)] at c₁
  rw [zetaEqMul_2 h hZModEqIndepIff] at c₂
  replace c₁ := c₁.trans (mul_le_mul val7 derivationRatFunc_2 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans differentiableOnGtEval) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end zetaAux_14

theorem mulLeLog_6 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hEImpl, hi'⟩ := shiftGt hE hi
  have evalBd := matLeDist (zeta ζ (shift E q l₁ l₂ 0)) (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂))
    (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))
  rw [matrixEqMul_44 h hEImpl hi', zetaEqMul_2 h (ResGeo.indepIff.1 (coordGt2.1 hEImpl)).1] at evalBd
  linarith [matrixLeBinEntropy h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (distLeLog_9 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end APF.Ultralimits
end
end

/- P.M18668 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} (S : IndepH R)

theorem lamStrictBd : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU).eventually_gt_atTop 0

theorem tendstoGtLam_31 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have pow := (tendsto_rpow_neg_atTop (y := 19 / 20) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))
  refine squeeze_zero' ?_ ?_ pow
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi using by positivity
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, S.lamLeExp.filter_mono R.hU] with i hi h
    rw [Function.comp, show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hi.ne']
    gcongr

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem tendstoGtLam_28 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  refine ⟨_, tendstoTendstoGt R.U (C := c) ?_⟩
  filter_upwards [h, lamStrictBd S] with i h hl
  rwa [abs_of_nonneg (by positivity), div_le_iff₀ hl]

theorem tendstoGtLog_22 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have lim := (tendstoGtLam_31 S).const_mul c
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, h] with i hi h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.log_le_self (Nat.cast_nonneg _)).trans h) hi.le

theorem tendstoGtLam_16 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => log7 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨q, hq⟩ := tendstoGtLam_28 h
  have log : Tendsto (fun i => Real.log (2 * k * ρ i : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtLog_22 (S := S) (c := 2 * k * c) (h.mono fun i hi => by push_cast; rw [mul_assoc _ c]; gcongr)
  have const : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop UFTopUnif.tendstoFilter
  have lim := (((hq.pow 2).mul const).const_mul (C * k ^ 3)).add (((hq.pow 2).mul log).const_mul (C * k ^ 2))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  rw [log7]
  push_cast
  ring

theorem lamBd12 (S : IndepH R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamStrictBd S] with i hl
  have one : (1 : ℝ) ≤ S.lam i := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.1 hl)
  have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end

/- P.M87873 -/
section
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

variable {M : FMS.{0} ℚ} {a c : ℕ}

private theorem lowPowBoundLe (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : BinFm.IntStep z ρ) : RMA.radius z ≤ ρ := by
  obtain ⟨-, low, high⟩ := suppMonomialIff.2 h
  have sq := L2F.powBd60 low high
  rw [show APF.totalRank (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (valNN z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

def castEqV (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, BinFm.IntStep (z v) (ρ v)) :
    BinFm.Data M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_point_ne v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

theorem finCasesGt_3 (z : Fin 4 → M.F) (ρ h) : (fun v => (castEqV ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem finCasesSupportMonom (z : Fin 4 → M.F) (ρ h) : (castEqV ha hac z ρ h).saMvP (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [BinFm.Data.degNeEval, castEqV, this.ne']

/-- 逐点验证半径的比较关系。 -/
theorem onePointBound (hM : M.mass = 1) {z₀ z₁ existsEqNegOfNatSmul y : M.F} (ρ) (h : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (ρ v)) :
    RMA.radius ((castEqV ha hac _ ρ h).rHBd (1, -1)) ≤
      RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have rangeInt : ∀ v : Fin 3, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have rev3 : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, BinFm.IntStep.aevalIff.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := equivFinE (injectiveOnePoint (K := ℚ)) rangeInt
  have drop : (castEqV ha hac _ ρ rev3).saturatedFil.fiber (1, -1) = D.saturatedFil.fiber (1, -1) := by
    have e := BinFm.natAbs4 D (castEqV ha hac _ ρ rev3) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [castEqV, onePt2, BinFm.toZeroMat]
    · rw [hz]
      fin_cases v <;> simp [castEqV]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : RMA.radius (D.saturatedFil.fiber (1, -1)) = RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) := by
    have e : suppMonomialD3 hM (onePt2 ℚ) D.z (1, -1) = D.saturatedFil.fiber (1, -1) := suppMonomialEq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact dataEqHsEq hM injectiveOnePoint (fun v => ⟨_, rangeInt v⟩) p0 (by simp)
  have evalBd := BinFm.distBd11 (castEqV ha hac _ ρ h) (castEqV ha hac _ ρ rev3) rfl (1, -1) p0
  rw [drop, BinFm.Data.stepVarEq _ (finCasesSupportMonom ha hac _ ρ h)] at evalBd
  have sum : ∑ v, dist (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![z₀, z₁, existsEqNegOfNatSmul, 0] v) = RMA.radius y := by
    simp [Fin.sum_univ_four, RMA.radius]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left evalBd _)

theorem supportMonom_32 (z : Fin 4 → M.F) (ρ h) :
    BinFm.IntStep ((castEqV ha hac z ρ h).rHBd (1, -1)) (∑ v, ρ v) :=
  BinFm.Data.stepVarEq _ (finCasesSupportMonom ha hac z ρ h) ▸ (castEqV ha hac z ρ h).oneInfty (by simp)

/-- 选取 h' 使 A.IsFinGenerated h'。 -/
theorem supportMonomLeSupp {A : AGG} {d : ArakDeg A} {C : ℝ} (hubAux : d.SuppMonomialH C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ existsEqNegOfNatSmul y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneBound_25 : 1 ≤ ρ₀) (hSizeLePow : 1 ≤ ρ₁)
    (fin : ∀ v, A.IsFinGenerated (![z₀, z₁, existsEqNegOfNatSmul, y] v)) (int : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : AGG.CharZeroInj A) : ∃ h' : A.M.F, A.IsFinGenerated h' ∧ BinFm.IntStep h' (3 * ρ₀ + ρ₁) ∧
      RMA.radius h'.negShift ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.suppLog ν y + A.mvP4 a y z₀ + A.mvP4 b y z₁ + A.mvP4 c y existsEqNegOfNatSmul + d.logBd16 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (RMA.radius y.negShift * (RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y) +
          9 * ρ₁ ^ 2) + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, isRelBind⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have lab := range ▸ supportMonom_32 ha hac _ _ int
  have isMaxIffAlgMap := L2F.rBd2 (L := A.M.Sub Unit) A.mass ((castEqV ha hac _ _ int).rHBd (1, -1))
  refine ⟨_, AGG.imSubset _ fin _, lab, isMaxIffAlgMap.trans (lowPowBoundLe A.mass lab), fun hν => ?_⟩
  have ub := hubAux a b c (castEqV ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc isRelBind hOneBound_25 hSizeLePow fin rfl (finCasesGt_3 ha hac _ _ int) hν
  rw [show (castEqV ha hac _ _ int).sumR = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (isMaxIffAlgMap.trans (onePointBound ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (valNN y.negShift))
  refine ub.trans ?_
  change _ * RMA.radius y.negShift * _ + _ + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - _ + _ ≤ _
  linarith

end APF.Ultralimits
end
end

/- P.M57678 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

private theorem locIffSubmod {σ : Type} (g : sgEquiv) (Z Z' : σ → sm16) (ω : MSS) :
    (moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, submodAux_21 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem submodAux_483 {σ : Type} [Fintype σ] (g : sgEquiv) (Z Z' : σ → sm16) (π : ℝ)
    (h : prodMes.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : saMvP (submodAux_21 g Z) Z' π := by
  unfold saMvP eventProb
  have e : {ω | ∃ α, submodAux_21 g Z α ω ≠ Z' α ω} = {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (locIffSubmod g Z Z' ω).symm
  rw [e]
  exact h

theorem hZDependsOn : SubmodDependsOnCond_4 := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZImpl α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZ' α e
  have m := msA (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := msA (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  obtain ⟨g, hg, hoff⟩ := ResGeo.renamingBd d d' (ε := π) fun A => by
    have := realBd (castGtNeSec Z) (castGtNeSec Z') A
    unfold castGtNeSec at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, submodAux_483 g Z Z' π hoff⟩

theorem hZLoc_2 : SubmodLocCond_5 := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBd2 (ResGeo.Loc.prodSubms hZImpl) (ResGeo.Loc.prodSubms hZ')
  exact ⟨g, submodAux_483 g Z Z' π (hg.trans hπ)⟩

theorem hZLoc : SubmodSubgroupEquivCond_5 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  have m := msA (ResGeo.Loc.prodSubms hZImpl.1)
  have m' := msA (ResGeo.Loc.prodSubms hZ'.1)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  have ht : fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π + π' := by
    refine (addBd17 (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')).trans ?_
    rw [absMesEq (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')]
    exact add_le_add hZImpl.2 hZ'.2
  exact hZLoc_2 Z Z' (π + π') hZImpl.1 hZ'.1 ht

theorem analyticAtLoc_2 : SubmodSizedCond := by
  intro X x π hX hx
  have analyticAtA := BddDeg.loc9 x
  have m0 := msA analyticAtA
  have gMemIdeal := msA hX.1
  haveI : IsProbabilityMeasure (prodMes.map (ResGeo.sm60 x 0)) :=
      isProbabilityMeasureAux_2 m0
  haveI : IsProbabilityMeasure (prodMes.map X) := isProbabilityMeasureAux_2 gMemIdeal
  obtain ⟨g, hg⟩ := realBd2 analyticAtA hX.1
  refine ⟨g, ?_⟩
  have ht : fderivEqAdd (prodMes.map (ResGeo.sm60 x 0)) (prodMes.map X) ≤ π := by
    refine (addBd17 _ (mes4 x) _).trans ?_
    rw [absMesEq (mes4 x) (prodMes.map X)]
    linarith [BddDeg.mesNonpos hx, hX.2]
  exact hg.trans ht

end Arithmetic.E.inrE
end
end

/- P.M77512 -/
section
namespace Arithmetic.E

/-- 由 arithmeticSubmodCond 推出 SubmodCondZSubmod。 -/
theorem arithmeticElimInr : SubmodCondZSubmod :=
  arithmeticSubmodCond Arithmetic.E.inrE.unfoldMeasure
    Arithmetic.E.inrE.unfoldMeasure_2
    Arithmetic.E.inrE.locSubmod
    Arithmetic.E.inrE.locProductSubmods
    Arithmetic.E.inrE.unfoldLeTrans
    Arithmetic.E.inrE.keyMeasure
    Arithmetic.E.inrE.inlInrAbsNonneg
    Arithmetic.E.inrE.boxMeasureEq
    Arithmetic.E.inrE.derivationDetLaw
    Arithmetic.E.inrE.submodReal
    Arithmetic.E.inrE.hZDependsOn
    Arithmetic.E.inrE.hZLoc_2
    Arithmetic.E.inrE.analyticAtLoc_2
    Arithmetic.E.inrE.unfoldHQ
    Arithmetic.E.inrE.arithmeticElimInr_3
    Arithmetic.E.inrE.zModDependsOn
    Arithmetic.E.inrE.zModAddBound
    Arithmetic.E.inrE.locZMod_2
    Arithmetic.E.inrE.zModCongrF
    Arithmetic.E.inrE.polynomialZMod_2
    Arithmetic.E.inrE.hbExistsRightInv_2
    Arithmetic.E.inrE.hELoc
    Arithmetic.E.inrE.unfoldLeTrans_2
    Arithmetic.E.inrE.zUnfold
    Arithmetic.E.inrE.arithmeticElimInr_2
    Arithmetic.E.inrE.zModAddMonoidHom_3
    Arithmetic.E.inrE.hZLoc

end Arithmetic.E
end
