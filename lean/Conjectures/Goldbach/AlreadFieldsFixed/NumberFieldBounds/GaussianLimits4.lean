import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits3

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

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 利用局部秩和赋值的估计，控制群作用下次数的变化。 记录多项式取值的局部分解所需的数据与条件。 -/

/- P.M10802 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits
open RMA RLat

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' hGt_10 : S.A.M.Sub Unit}

private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem factorizationNonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem valueNonneg_193 : 0 ≤ S.logRel m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem logBound_177 (hφ : 0 ≤ φ) : S.logRel m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [logEq_13]
  exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'

theorem addBound_390 (hφ : 0 ≤ φ) : S.logRel m φ U hGt_10 ≤ S.logRel m φ U U' + S.logRel m φ U' hGt_10 := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10

theorem logBound_314 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ (U ⊔ U') hGt_10 ≤
    S.logRel m φ U hGt_10 + S.logRel m φ U' hGt_10 + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd76 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10

theorem logBound_276 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ hGt_10 (U ⊓ U') ≤
    S.logRel m φ hGt_10 U + S.logRel m φ hGt_10 U' + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd75 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10

theorem logBound_330 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    Real.log m * φ * rel U U' - S.logRel m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', logEq_13]
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.relLeAdd ℓ S.d (factorizationNonneg hφ ℓ) h h'

private theorem logNonneg_37 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem logLePrimes_2 (h : S.A.StepGen U) (h' : S.A.StepGen U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.locJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  (AddNeTopLeAdd.summGtLog3 S.d h h').sum_le_tsum s fun ℓ _ => logNonneg_37 ℓ

private theorem logLePrimes_4 (h : S.A.StepGen U) (h' : S.A.StepGen U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.logRel (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  classical
  have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
  refine (Finset.sum_le_sum fun f _ => logBound_330 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjointSpan]
  exact logLePrimes_2 h h' _

end Index

private theorem lamMulJPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lamBound_22.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)

private theorem lamNonneg_7 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)

private theorem aBound_8 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.lamMulJPos] with i hi pos using div_le_div_of_nonneg_right hi pos.le

private theorem tendstoGtLog3 (hu : (valSr.fin u).SrLam R) (g : ℝ) (T T' : S.sa3) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T'))) := by
  refine ((hu.tendstoGtLog.mul_const g).mul (S.hyperfilterNeMul.tendstoGtRel T T')).congr' ?_
  filter_upwards [S.lamBound_22] with i ⟨h₁, h₂⟩
  simp only [valSr.u]
  field_simp

theorem tendstoGtLam_21 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) : Tendsto
    (fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.lengthA u g T T')) := by
  refine tendstoTendstoGt R.U (C := (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') + 1) ?_
  filter_upwards [(tendstoGtLog3 hu g T T').eventually_le_const (lt_add_one _), S.lamMulJPos] with i hi pos
  rw [abs_of_nonneg (div_nonneg valueNonneg_193 pos.le)]
  exact (div_le_div_of_nonneg_right (logBound_177 (lamNonneg_7 hg i)) pos.le).trans hi

theorem finBd (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) :
    S.lengthA u g T T' ≤ (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') :=
  aBound_8 (tendstoGtLam_21 hu hg T T') (tendstoGtLog3 hu g T T') (.of_forall fun i => logBound_177 (lamNonneg_7 hg i))

theorem tBound_2 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' T'' : S.sa3) :
    S.lengthA u g T T'' ≤ S.lengthA u g T T' + S.lengthA u g T' T'' :=
  aBound_8 (tendstoGtLam_21 hu hg T T'')
    (((tendstoGtLam_21 hu hg T T').add (tendstoGtLam_21 hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => addBound_390 (lamNonneg_7 hg i))

theorem keyBdEq (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) {V V' : S.sa3} (e : S.idlInc T = S.idlInc V) (e' : S.idlInc T' = S.idlInc V') :
    S.lengthA u g T T' = S.lengthA u g V V' := by
  have key : ∀ {T T' V V' : S.sa3}, S.idlInc T = S.idlInc V → S.idlInc T' = S.idlInc V' → S.lengthA u g T T' ≤ S.lengthA u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := finBd hu hg T V
      have h₂ := finBd hu hg V' T'
      rw [relEqZero e.le, mul_zero] at h₁
      rw [relEqZero e'.ge, mul_zero] at h₂
      linarith [tBound_2 hu hg T V T', tBound_2 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)

theorem mat24.addBound_115 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g (T ⊔ T') V ≤ S.lengthA u g T V + S.lengthA u g T' V + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg (T ⊔ T') V)
    ((((tendstoGtLam_21 hu hg T V).add (tendstoGtLam_21 hu hg T' V)).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_314 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))

theorem mat24.addBound_124 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g V (T ⊓ T') ≤ S.lengthA u g V T + S.lengthA u g V T' + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg V (T ⊓ T'))
    ((((tendstoGtLam_21 hu hg V T).add (tendstoGtLam_21 hu hg V T')).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_276 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))

theorem mat24.finBound_3 (h : S.mat24 T) (h' : S.mat24 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    ∑ f, ((valSr.fin (u f)).depth R * g f * rel (S.idlInc T) (S.idlInc T') - S.lengthA (u f) (g f) T T') ≤ S.withZeroMultiplicative T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendstoGtLog3 (hu f).1 (g f) T T').sub (tendstoGtLam_21 (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact aBound_8 lim (h.tendstoGtPrimes h') (coprime.mono fun i hi =>
    logLePrimes_4 (h.word i) (h'.word i) (fun f => lamNonneg_7 (hu f).2 i) hi)

end IndepH
end APF.Ultralimits
end
end

/- P.M60367 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits
open RMA RLat

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {w w' Θ : S.X}

theorem mat24.valueNonpos_14 (h : S.mat24 T) (hz : S.valLePow3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  have h₁ : S.indepCond (S.isAlgIsRing T) z ≤ S.D (S.isAlgIsRing T) := hz _
  have h₂ := h.inlCondTransEqLe
  rw [matrixPowerSeries]
  linarith

theorem valPrimes.valuationPrimesEqZero (hz : S.valLePow3.Top (P₀ R) z) (h : S.valPrimes z T) (h' : S.valPrimes z T') :
    S.valPrimes z (T ⊔ T') ∧ S.valPrimes z (T ⊓ T') ∧ S.withZeroMultiplicative T T' = 0 := by
  have h₁ := h.1.addBound_204 h'.1 z
  have h₂ := (h.1.smEqTop h'.1).valueNonpos_14 hz
  have h₃ := (h.1.degLeN h'.1).valueNonpos_14 hz
  have h₄ := h.1.valueNonneg_75 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.smEqTop h'.1, by linarith⟩, ⟨h.1.degLeN h'.1, by linarith⟩, by linarith⟩

theorem valuationPrimesIff (e : S.valLePow3.ν (P₀ R) w = S.valLePow3.ν (P₀ R) w') : S.valPrimes w T ↔ S.valPrimes w' T := by
  unfold valPrimes matrixPowerSeries indepCond
  rw [e]

/-- 给出 S.withZeroMultiplicative T T' 的上界。 -/
theorem relBound_45 (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.matA w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box w' Θ) : S.X) = (APF.Ultralimits.MetricCone.box w Θ)) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') :
    S.withZeroMultiplicative T T' ≤ (c₁ - c₀) * rel (S.idlInc T) (S.idlInc T') := by
  have up : ∀ {V : S.sa3}, S.mat24 V → S.matrixPowerSeries (APF.Ultralimits.MetricCone.box w Θ) V ≤ RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) := fun {V} hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) (APF.Ultralimits.MetricCone.box w Θ) ≤ S.D (S.isAlgIsRing V) + MetricCone.matA (S.isAlgIsRing V) Θ :=
      hw.logLeRk3 valuationSubringEqOne.1 valuationSubringEqOne.2 hD hi (S.isAlgIsRing V)
    have h₂ := hV.inlCondTransEqLe
    rw [matrixPowerSeries, ← hV.matrixEq_370]
    linarith
  have low : ∀ {v : S.X} {V : S.sa3}, S.valLePow3.SmMat3 (P₀ R) v Θ → S.valPrimes v V →
      RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) ≤ S.matrixPowerSeries (APF.Ultralimits.MetricCone.box v Θ) V := fun {v V} hr hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) v + MetricCone.matA (S.isAlgIsRing V) Θ ≤ S.indepCond (S.isAlgIsRing V) (APF.Ultralimits.MetricCone.box v Θ) := hr _
    have h₂ := hV.2
    rw [matrixPowerSeries] at h₂ ⊢
    rw [← hV.1.matrixEq_370]
    linarith
  have h₁ := h.1.addBound_204 h'.1 (APF.Ultralimits.MetricCone.box w Θ)
  have h₂ := up (h.1.smEqTop h'.1)
  have h₃ := up (h.1.degLeN h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := L2F.matLeMul2 le_sup_right hi'
  have h₇ := L2F.mulLeMat2 (inf_le_left (b := S.idlInc T')) lo
  rw [e] at h₄
  rw [idealInc] at h₂
  rw [idealInc2] at h₃
  rw [← relEqSub2] at h₆
  rw [← rel] at h₇
  linarith

theorem finLeSum (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.matA w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box w' Θ) : S.X) = (APF.Ultralimits.MetricCone.box w Θ)) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    (∑ f, (valSr.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.idlInc T) (S.idlInc T') ≤ ∑ f, S.lengthA (u f) (g f) T T' := by
  have h₁ := relBound_45 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.finBound_3 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end IndepH
end APF.Ultralimits
end
end

/- P.M44660 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits
open RMA RLat

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {V V' : S.arithmeticActionSubring} {w : S.TorH}

private theorem red9 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.rank_red P U

private theorem redBound_4 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, S.A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq] using bound

theorem redBound_8 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    rkDist (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' ∧
    rkDist (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have bound := redBound_4 P h h'
  rw [supInfCommEq, subE3 ((S.A.red P).mono.le_map_sup U U'), subE3 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (S.A.red P U) (S.A.red P U')
  simp only [red9] at bound below ⊢
  linarith

private theorem mat24.primesLePow (h : S.mat24 T) (h' : S.mat24 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendstoGtPrimes h').eventually_le_const (lt_add_one _), TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R,
    R.hU S.lamLeExp, (R.hJA.mono_left R.hU).eventually_ge_atTop (S.withZeroMultiplicative T T' + 1)] with i hi one hJA range facBd s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.locJoinDefect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.withZeroMultiplicative T T' + 1) * (S.lam i * R.J i) := (logLePrimes_2 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)

private theorem mat24.tendstoGtFilterPrimes_2 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.locJoinDefect p.2 (T p.1) (T' p.1)) R.filterPrimes (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.locJoinDefect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hJA.mono_left R.hU).comp R.tendstoFilterPrimes)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.powBoundAux_58 _ (.of_forall nonneg) (h.primesLePow h')) (tendsto_const_nhds.div_atTop top)

private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']

private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']

theorem SubalgebraMatrixTendstoLamData.smEqTop (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.smEqTop h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (addBd39 _ _ _ _))

theorem SubalgebraMatrixTendstoLamData.degLeN (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.degLeN h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (addBd31 _ _ _ _))

private theorem tendstoGtRed (T : S.sa3) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  ((S.hyperfilterNeMul.tendstoGtTop8 T).comp R.tendstoFilterPrimes).congr fun p => (red9 p.2 _).symm

private theorem SubalgebraMatrixTendstoLamData.tendstoGtTop8 (h : S.SubalgebraMatrixTendstoLamData T V) : Tendsto (fun p => val (V p)) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  (tendstoGtRed T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBd _ _) h.opTgt)

theorem SubalgebraMatrixTendstoLamData.tendstoGtRel (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterPrimes (𝓝 (rel (S.idlInc T) (S.idlInc T'))) := by
  simp only [relEqSub2, ← idealInc]
  exact (h.smEqTop h').tendstoGtTop8.sub h'.tendstoGtTop8

private theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  R.tendstoFilterPrimes.eventually ((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0)

private theorem tendstoGtLam6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem SuccH.tendstoGtRel4 {w' : S.TorH} (e : S.SuccH w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterPrimes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterPrimes (𝓝 0) := by
  have completionE := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div completionE (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => relNonneg _ _) ?_ lim
  filter_upwards [completionE.eventually_const_lt (sub_pos.2 lt), lamStrictBd (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have traceBound_2 := L2F.relLeDist (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at traceBound_2
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section PerfectOnePt
variable (h : S.KillingSm x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β))
include h hb

private theorem KillingSm.tendstoGtRel_13 (lt : β < γ) (hT : S.idlInc T ≤ (S.supId x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.hyperfilterNeMul.clsIffTendsto.1 (hT.trans (InlH.supEqLeIdealInclusion hy (tendstoGtLam6 c) high))).comp R.tendstoFilterPrimes
  have second := SuccH.tendstoGtRel4 e ((tendstoGtLam6 c).comp R.tendstoFilterPrimes) hb low
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl)

private theorem KillingSm.tendstoGtRel_16 (lt : γ < β) (hT : (S.supId x).step γ ≤ S.idlInc T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := SuccH.tendstoGtRel4 (SuccH.symm e) hb ((tendstoGtLam6 γ).comp R.tendstoFilterPrimes) lt
  have second := (S.hyperfilterNeMul.clsIffTendsto.1 ((InlH.idealInclusionLeCls hy (tendstoGtLam6 γ) le_rfl).trans hT)).comp R.tendstoFilterPrimes
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add le_rfl (relBd5 (S.A.red p.2).mono (red9 p.2) _ _))

private theorem KillingSm.supEqLeG (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : val ((S.supId x).step γ) ≤ G := by
  have lim := hG.add (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)
  rw [add_zero] at lim
  rw [← S.idealInclusionEqT ((S.supId x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendstoGtRed _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))

private theorem KillingSm.gLeSupEq (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : G ≤ val ((S.supId x).step γ) := by
  have lim := (tendstoGtRed (S.matAckMem ((S.supId x).step γ))).add (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)
  rw [add_zero, S.idealInclusionEqT] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))

end PerfectOnePt

private theorem relStrictBound {ε : ℝ} (h : rel (S.idlInc T) (S.idlInc T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.filterPrimes (𝓝 0)) :
    ∀ᶠ p in R.filterPrimes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.hyperfilterNeMul.tendstoGtRel T T').comp R.tendstoFilterPrimes).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl).trans_lt hp

/-- 用线性估计证明极限的等式。 -/
theorem KillingSm.stepGt_5 (h : S.KillingSm x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) (hT : S.mat24 T)
    (e : S.idlInc T = (S.supId x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) :
    S.SubalgebraMatrixTendstoLamData T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.supId x).step c) ((S.supId x).step a) =
      val ((S.supId x).step c) - val ((S.supId x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.supId x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [rel2]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.idlInc T) (S.idlInc (S.matAckMem ((S.supId x).step γ))) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)] with p hp
    exact (relBd2 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.idlInc (S.matAckMem ((S.supId x).step γ))) (S.idlInc T) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)] with p hp
    exact (relBd2 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

/-- 由双向不等式得到Continuous的等式。 -/
theorem KillingSm.continuousGtSupEq (h : S.KillingSm x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterPrimes, (w p).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.supId x).step c) := by
  have ne : idealEqLog x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gsReal (idealEqLog x)) := continuous_iff_continuousAt.2 fun c =>
    (CongrUnder.contAtGt2 ne c).comp (f := fun c => (idealEqLog x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.filterPrimes (𝓝 c) :=
    fun c => (tendstoGtLam6 c).comp R.tendstoFilterPrimes
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterPrimes (𝓝 (gsReal (idealEqLog x) c)) := fun c => by
    refine ((CongrUnder.contAtGt2 ne c).tendsto.comp (h.tendstoGtLam.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, lamStrictBd (S := S)] with p law pos
    exact (stepEq_35 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.gLeSupEq (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.supEqLeG (level c) hc (lim c)

end IndepH
end APF.Ultralimits
end
end

/- P.M35449 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)

theorem relLeDist_4 {y y' : L2F 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.realize (y.step a)) (v.T.subA (g * q) (v.realize (y'.step (a - g))))).toReal ≤
      dist (v.realizeFiltration (q • y)) (v.realizeFiltration (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := InfSupAssocOfLeSupMemTheory.relLeDist_4 v (L2F.rangeStep3 hy q) (L2F.rangeStep3 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [L2F.stepBd hq, L2F.stepBd hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end APF.GeoPlace

namespace APF.Ultralimits
open RMA RLat

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}

private theorem logBound_173 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (OfDistEqIsIsometricSMulTheory.submodPos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (OfDistEqIsIsometricSMulTheory.submodPos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ).ne']
  rw [OfDistEqIsIsometricSMulTheory.submodEqOne hm, one_mul, Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.sm112 m ℓ * d ℓ,
    Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.sm112 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [OfDistEqIsIsometricSMulTheory.sm112, div_mul_eq_mul_div]
  · rw [OfDistEqIsIsometricSMulTheory.sm112]
    ring

private theorem logRelLeLog (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logRel m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
      dist ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ⟨ℓ, hℓ⟩).ne'
  rw [GeoPlace.isUnitIffEval, GeoPlace.isUnitIffEval, L2F.eqNeSimpEq, L2F.eqNeSimpEq, S.A.realize_eq_pl, S.A.realize_eq_pl]
  exact (S.A.pl ℓ).relLeDist_4 (L2F.rangeAbs hw _) (L2F.rangeAbs hw' _) hq a hφ

private theorem InlH.stepNonpos {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.InlH y x.1) (h' : S.InlH y' x'.1) (b : ℝ) :
    S.lengthA u g (fun i => (y i).negShift.step (b * S.lam i)) (fun i => (y' i).negShift.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨valLePow, pt⟩ := (S.finAux_3 hu).inlCond_2 x y h
  obtain ⟨sumGtNorm, pt'⟩ := (S.finAux_3 hu).inlCond_2 x' y' h'
  have small := (S.finAux_3 hu).distEqPow _ _ valLePow sumGtNorm
  rw [← pt, ← pt', show (S.surjIffVal (.fin u)).ν x = (S.surjIffVal (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.filterGtLog.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendstoGtLam_21 hu hg _ _) lim ?_
  filter_upwards [hu.1, TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R] with i hm hl hJA
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (logRelLeLog (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (logBound_173 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [logFactor, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem InlH.tendstoGtLam6 (h : S.InlH y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mom1) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((TransIsLtOne.lamBound_3 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

/-- 逐步推得 S.lengthA u g T T' ≤ 0。 -/
theorem valueNonpos_5 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.idlInc T ≤ (S.supId x).step β)
    (h' : (S.supId x').step (β - g) ≤ S.idlInc T') : S.lengthA u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.lengthA u g T T' ≤
      (valSr.fin u).depth R * g * (val ((S.supId x').step b) - val ((S.supId x').step (β - g))) := fun b hb => by
    have rep := S.inlCondRep x
    have coeffEqAeval := S.inlCondRep x'
    have mid := rep.stepNonpos hu hg e coeffEqAeval (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.sa3 := fun i => (S.rep x i).negShift.step ((b + g) * S.lam i)
    set U' : S.sa3 := fun i => (S.rep x' i).negShift.step (b * S.lam i)
    have low : S.idlInc T ≤ S.idlInc U := h.trans (rep.supEqLeIdealInclusion (rep.tendstoGtLam6 (b + g)) (by linarith))
    have high : S.idlInc U' ≤ (S.supId x').step b := coeffEqAeval.idealInclusionLeCls (coeffEqAeval.tendstoGtLam6 b) le_rfl
    have first := finBd hu hg T U
    rw [relEqZero low, mul_zero] at first
    have tail : rel (S.idlInc U') (S.idlInc T') ≤ val ((S.supId x').step b) - val ((S.supId x').step (β - g)) := by
      refine ((relBd3 high _).trans (relBd _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.supId x').anti hb.le)]
    have last := (finBd hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.filterGtLog.2 hg))
    linarith [tBound_2 hu hg T U T', tBound_2 hu hg U U' T']
  have lim := ((L2F.tendstoGtStep (S.supId x') (β - g)).sub_const (val ((S.supId x').step (β - g)))).const_mul
    ((valSr.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end IndepH
end APF.Ultralimits
end
end

/- P.M73236 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

namespace UFTopUnif
variable (R : UFTopUnif)
def sumEv (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def matZMod (i : ℕ) : ℕ := ⌈R.sumEv i ^ 3⌉₊
theorem cBound_7 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.sumEv i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendstoFilter).eventually_ge_atTop c
theorem powEq_142 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.sumEv i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.sumEv i ^ 2 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 0] with i h
  constructor
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem oneLeMatrixZMod : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.matZMod i ∧ R.sumEv i ^ 3 ≤ R.matZMod i ∧ (R.matZMod i : ℝ) ≤ 2 * R.sumEv i ^ 3 := by
  filter_upwards [R.cBound_7 1] with i h
  have h₁ : 1 ≤ R.sumEv i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end UFTopUnif

theorem powBoundAux_25 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

/-- 利用单调性证明 logAux_66 d C y ρ ≤ t ^ 60。 -/
theorem powBoundAux_603 {A : AGG} {d : ArakDeg A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logAux_66 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := powBoundAux_25 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have logAbs : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have wEq_5 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc logAux_66 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := powBoundAux_25 hCt t1 (by norm_num)

namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem logLeLam_2 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.sumEv i :=
  (S.powBd15.and S.lamLeExp).filter_mono R.hU
theorem tendstoGtLam_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU

def SubmodCond_8 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (k * R.matZMod i) ∧ S.d.D (y i) ≤ R.sumEv i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem submodCond_7 (h : S.IntLog y) : S.SubmodCond_8 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.cBound_7 c, R.cBound_7 (max c' 0), R.cBound_7 1, R.powEq_142, R.oneLeMatrixZMod, S.logLeLam_2] with
    i hc hc' algMap3 hcAux_4 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((powBoundAux_25 algMap3 t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.sumEv i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.sumEv i ^ 2 * R.sumEv i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.sumEv i ^ 22 := by ring
      _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)

theorem SubmodCond_8.box (h : S.SubmodCond_8 1 y) (h' : S.SubmodCond_8 1 z) : S.SubmodCond_8 2 fun i => (APF.RMA.box (y i) (z i)) := by
  filter_upwards [h, h', R.cBound_7 (2 + 8 * S.c₀), R.cBound_7 1, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ algMap3 t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.matZMod i) ▸ r.box r', ?_⟩
  have box := S.d.logBd30 (AGG.CharZeroInj.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (suppMonomialIff.2 r) (suppMonomialIff.2 r')
  simp only [ArakDeg.trivE, div_one] at box
  have c0 := S.hA.nonneg
  have logAbs : Real.log (2 * R.matZMod i) ≤ 4 * R.sumEv i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (APF.RMA.box (y i) (z i)) ≤ R.sumEv i ^ 23 + R.sumEv i ^ 23 + S.c₀ * (2 * R.sumEv i ^ 3) * (4 * R.sumEv i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left logAbs (by positivity)).trans ?_
        gcongr
    _ = 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 6 := by ring
    _ ≤ 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.sumEv i ^ 23 := by ring
    _ ≤ _ := powBoundAux_25 algMap3 t1 (by norm_num)

theorem distLeOne_3 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
      S.d.D (y i) ≤ R.sumEv i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (z i) ∧ BinFm.IntStep (z i) (3 * R.matZMod i) ∧ S.d.D (z i) ≤ R.sumEv i ^ 60) :
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 (APF.RMA.box (y p.1) (z p.1))) (APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (z p.1))) ≤ 1 := by
  refine (scalarColumnImageLeDist (ρ := fun i => 3 * R.matZMod i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.cBound_7 6, R.powEq_142, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ powBd10 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.sumEv i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, hD.trans_eq e'.symm, hD'.trans_eq e'.symm⟩
  have := powBoundAux_25 powBd10 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem SubmodCond_8.tendstoGtCompletion_2 (h : S.SubmodCond_8 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
    S.d.D (y i) ≤ R.sumEv i ^ 60 := by
  filter_upwards [h, R.cBound_7 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

/-- 利用单调性证明距离的比较关系。 -/
theorem filterLeOne {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SubmodCond_8 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (massOnePoint S.A (y · i)) ∧ BinFm.IntStep (massOnePoint S.A (y · i)) (3 * (k * R.matZMod i)) ∧
      S.d.D (massOnePoint S.A (y · i)) ≤ R.sumEv i ^ 60) ∧
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 (massOnePoint S.A (y · p.1))) (resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.matZMod i : ℕ) : ℝ) ≤ 4 * R.sumEv i ^ 3 := by
    filter_upwards [R.oneLeMatrixZMod] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.matZMod i ≤ 2 * R.matZMod i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), logAux_66 S.d S.c₀ (y · i) (k * R.matZMod i) ≤ R.sumEv i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.cBound_7 13, R.cBound_7 (5 * S.c₀)] with i h r t₁ t₂
    exact powBoundAux_603 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => errBound_3 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, hErrBd⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.powBoundAux_58 err (hErrBd.mono fun i h => h.1) (by
    filter_upwards [hErrBd, β, R.cBound_7 1, R.powEq_142] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendstoFilterPrimes.eventually (hErrBd.and (range.and ((R.cBound_7 48).and R.powEq_142)))] with
    p hp ⟨h, r, t, e, _⟩
  have evalEqAbove : 0 < R.sumEv p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.matZMod p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.sumEv p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.sumEv p.1 ^ 3 / R.sumEv p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (powBoundAux_25 t (by linarith) (by norm_num))

variable (S) in
theorem filterPrimesEq (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendstoGtLam_11.comp R.tendstoFilterPrimes)))
theorem isBigOOfBound {w w' : S.TorH} (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ 1) : S.SuccH w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.filterPrimesEq 1)

theorem triE (y : Fin 3 → S.A.M.F) : S.triA (y 0) (y 1) (y 2) = massOnePoint S.A y := by
  rw [triA]
  congr
  funext v
  fin_cases v <;> rfl
end IndepH

end APF.Ultralimits
end
end

/- P.M46114 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

theorem addBound_174 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem pairwiseGtDisjoint (q : ℕ) (I : Finset MAI) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (filterLab q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace UFTopUnif
variable {R : UFTopUnif}
theorem logBound_14 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendstoFilter.eventually_ge_atTop 4] with i h SubmodIdealCondCond
  have LamAlgebraicNumbersCondition : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [powBoundAux_25 SubmodIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 10 < 11), one_le_pow₀ (n := 10) LamAlgebraicNumbersCondition]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [powBoundAux_25 SubmodIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) LamAlgebraicNumbersCondition]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg LamAlgebraicNumbersCondition)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem FilterPrimesPrimes.pairwiseGtDisjoint {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) :
    ∃ I : ℕ → Finset MAI, ∀ᶠ p in R.filterPrimes, DependsOn (fun ω α => E p α ω) (I p.1 : Set MAI) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.subA i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.aMembershipEventuallyMem] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
theorem LocMeasureCond_2.sizeLeMax (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.MesUnif (Z 0 + Z 1) (z 0) := by
  have below : R.BelowA (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hZImpl.addGtLog 1).finEqRk
    filter_upwards [hz, tendstoFilter.eventually_ge_atTop 1] with i hz LamAlgebraicNumbersCondition
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg LamAlgebraicNumbersCondition])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (prodMes.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top prodMes _)
  exact (updateGt_3 hZImpl 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.addGtLog 0

def fmA (Z : Fin 2 → smVarieties) : Fin 3 → smVarieties := ![Z 0, Z 0 + Z 1, Z 1]
theorem LocMeasureCond_2.existsForms (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.MesUnif (fmA Z v) y := by
  fin_cases v
  exacts [⟨_, hZImpl.addGtLog 0⟩, ⟨_, hZImpl.sizeLeMax hz⟩, ⟨_, hZImpl.addGtLog 1⟩]
theorem FilterPrimesPrimes.fmA {E} (h : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    R.FilterPrimesPrimes (fun _ : Unit => fmA Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.mvPDvdEval (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (cGt 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, UFTopUnif.fmA]
  · exact h.comp (e 1)
end UFTopUnif

namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
def adjoinEqA (Z : Fin 2 → smVarieties) (v : Fin 3) : S.X := S.K (fun _ : Unit => UFTopUnif.fmA Z v) fun p => top R.n 1 p.2
theorem resGt_2 (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1)) fun p => isHomogDvdCastRingHom (S.ζ p) (E p) v :=
  (resGt (S.inlCondRep _)).opTgt (S.overEqUnfoldGt (fun _ => hZImpl.existsForms hz v) (hE.fmA v) _)
end IndepH

end APF.Ultralimits
end
end

/- P.M84940 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

theorem dLePow_4 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) (q l₁ l₂ : ℕ → ℕ)
def distLeAdd (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev lamMatrixZMod (v : Fin 3) (i : ℕ) : S.A.M.F := finiteTypeEqSpec S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.matZMod i) v
variable {S q l₁ l₂} {c : ℝ}

theorem distLeAdd.expE (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.sumEv i ^ 3 := by
  filter_upwards [h.2, S.logLeLam_2] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem distLeAdd.delta (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.matZMod i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.matZMod i ≤ 2 + 2 * c := by
  filter_upwards [h.expE, R.oneLeMatrixZMod] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem distLeAdd.submodCondFilter (h : S.distLeAdd q l₁ l₂ c) (v : Fin 3) : S.SubmodCond_8 1 (S.lamMatrixZMod q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (filterLab (q i) (l₁ i) (l₂ i))) Unit ((S.lamMatrixZMod q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.expE, S.tendstoGtLam_11.eventually_gt_atTop 0, R.cBound_7 c, R.cBound_7 (2 * S.c₀), R.cBound_7 1] with
    i ⟨q3A, _, hl, _⟩ hc analyticAtA algMap3 hcAux_4 t1
  obtain ⟨f, hD, w⟩ := labBound (ρ := R.matZMod i) (l := S.lam i) S.hA (by exact_mod_cast analyticAtA.ne')
    (dependsOnSubmod_3 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← filterEqLab] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact supportMonomMatrix _ _, hD.trans ?_⟩, w⟩
  have finrankEqProd : RMA.radius (filterAux_4 S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.sumEv i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (valNN _) (by positivity) two_ne_zero).1 ?_
    rw [((labSigmaEqLog _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (powBoundAux_25 algMap3 t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.sumEv i ^ 2 + R.sumEv i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.sumEv i ^ 2 := by ring
    _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)

theorem distLeAdd.distEqFilter (h : S.distLeAdd q l₁ l₂ c) : (fun i => dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))
    (labSigma S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendstoGtLam_11.const_div_atTop c
    have h₂ := S.tendstoGtLam_11.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendstoGtLam_11.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨q3A, odd, hl, hq⟩ ⟨r, hδ⟩ analyticAtA small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  have bound := distLeLog_5 S.hA q3A odd hl r hδ
  rw [NNReal.coe_natCast] at bound
  have δpos : 0 ≤ 2 + 2 * c := by linarith only [h.1]
  have key := dLePow_4 analyticAtA δpos hq bound
  exact key.trans (mul_le_mul_of_nonneg_right small analyticAtA.le)

/-- 逐步推得S.SuccH的等式。 -/
theorem distLeAdd.eval8 (h : S.distLeAdd q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IntLog (y v)) {I : ℕ → Finset MAI}
    (hI : ∀ i, Disjoint (I i) (filterLab (q i) (l₁ i) (l₂ i)))
    (wyA : ∀ i v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.TorH}
    (hw : ∀ v, S.SuccH (fun p => S.A.reduceFil p.2 (y v p.1)) (w v)) :
    S.SuccH (fun p => resAux_9 S.A p.2 fun v => (APF.RMA.box (w v p) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
      fun p => (APF.RMA.box (resAux_9 S.A p.2 (w · p)) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))) := by
  have my := fun v => submodCond_7 (hy v)
  have memSupportIffCoeffSum := fun v => (h.submodCondFilter v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), massOnePoint S.A (fun v => (APF.RMA.box (y v i) (S.lamMatrixZMod q l₁ l₂ v i))) =
      (APF.RMA.box (massOnePoint S.A (y · i)) (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 memSupportIffCoeffSum, eventually_all.2 fun v => (h.submodCondFilter v).2] with i my memSupportIffCoeffSum wf
    exact dBoxGt (fun v => (my v).2.1) (fun v => (memSupportIffCoeffSum v).2.1) (hI i) (wyA i) wf
  have h₁ := eventually_all.2 fun v => distLeOne_3 (my v).tendstoGtCompletion_2 (memSupportIffCoeffSum v).tendstoGtCompletion_2
  have h₂ := (filterLeOne le_rfl fun v => (my v).box (memSupportIffCoeffSum v)).2
  obtain ⟨ty, h₄⟩ := filterLeOne one_le_two my
  have aevalMemSubmod_2 := (filterLeOne one_le_two memSupportIffCoeffSum).1
  simp only [one_mul] at ty aevalMemSubmod_2
  have h₃ := distLeOne_3 ty aevalMemSubmod_2
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.reduceFil p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · p.1)) (labSigma S.A.toGsGeo (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.filterPrimesEq _).add (h.distEqFilter.comp_tendsto R.tendstoFilterPrimes))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendstoFilterPrimes.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨q3A, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← resEqLabSigma]
  simp only [← resEqFilter]
  exact (distBound_139 p.2 add (fun v => (distLeLog_4 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end IndepH

end APF.Ultralimits
end
end

/- P.M32500 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

theorem binEntropyLeLog {J : ℝ} (hJA : 1 < J) : Real.binEntropy (1 / J) ≤ (Real.log J + 1) / J := by
  have h₀ : 0 < 1 - 1 / J := by rw [sub_pos, div_lt_one (by linarith)]; exact hJA
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h₀)) h₀.le
  rw [mul_sub, mul_inv_cancel₀ h₀.ne', Real.log_inv] at h₁
  have h₂ : Real.log (1 / J) = -Real.log J := by rw [one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h₂, add_div]
  linarith [show Real.log J / J = 1 / J * Real.log J by ring]

theorem powLeLog_7 {n k k₁ l e N u L g : ℝ} (hl : 0 < l) (hu : √u ≤ g) (hL : √u * √L ≤ g)
    (h : 2 * (n * k) - 3 / 2 * l * (n * k₁) ≤ √(n * k) * (2 * (e + √(5 * (n * k) - N ^ 2)) + 2 * l * √(Real.log 2)) +
      30 * l * √u * (√(n * k) + l * √L)) :
    (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n ≤ √(n * (k / l ^ 2)) *
      (2 * √(Real.log 2) + 2 * (e / l + √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2))) +
      30 * (g * √(n * (k / l ^ 2)) + g) := by
  have root : ∀ x, √x = √(x / l ^ 2) * l := fun x => by
    rw [Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le, div_mul_cancel₀ _ hl.ne']
  rw [root (n * k), root (5 * (n * k) - N ^ 2), mul_div_assoc n,
    show (5 * (n * k) - N ^ 2) / l ^ 2 = 5 * (n * (k / l ^ 2)) - (N / l) ^ 2 by ring] at h
  set a := √(n * (k / l ^ 2))
  set b := √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2)
  have err : √u * a + √u * √L ≤ g * a + g := add_le_add (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)) hL
  refine le_of_mul_le_mul_right ?_ (pow_pos hl 2)
  calc (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n * l ^ 2 = 2 * (n * k) - 3 / 2 * l * (n * k₁) := by field_simp
    _ ≤ _ := h
    _ = (a * (2 * √(Real.log 2) + 2 * (e / l + b)) + 30 * (√u * a + √u * √L)) * l ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem UFTopUnif.tendstoGtFilter_3 (R : UFTopUnif) :
    Tendsto (fun i => √(1 / R.sumEv i)) (R.U : Filter ℕ) (𝓝 0) := by
  simpa using ((tendsto_atTop.2 R.cBound_7).const_div_atTop 1).sqrt
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
include S in
/-- 利用单调性证明对数的比较关系。 -/
theorem binEntropyBound_3 {q : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ c * Real.log (R.J i)) : ∀ᶠ i in (R.U : Filter ℕ),
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) ≤ √(1 / R.sumEv i) ∧
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) * √(Real.log (q i)) ≤ √(1 / R.sumEv i) := by
  filter_upwards [hq, S.logLeLam_2, R.cBound_7 (2 + 3 * c), R.powEq_142, UFTopUnif.tendstoFilter.eventually_gt_atTop 1] with
    i hq ⟨l₁, l₂⟩ algMap3 ⟨e, _⟩ LamAlgebraicNumbersCondition
  set t := R.sumEv i
  have t1 : 1 ≤ t := by linarith
  have comapSubtype : Real.log (R.J i) ≤ t := l₁.trans l₂
  have lq : Real.log (q i) ≤ c * t := hq.trans (by gcongr)
  have u : Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i) ≤ t ^ 2 / t ^ 20 :=
    calc _ ≤ (Real.log (R.J i) + 1) / R.J i + 3 * (1 / R.J i) * Real.log (q i) := by
          gcongr; exact binEntropyLeLog LamAlgebraicNumbersCondition
      _ = (Real.log (R.J i) + 1 + 3 * Real.log (q i)) / t ^ 20 := by rw [← e]; ring
      _ ≤ _ := by gcongr; nlinarith
  have rkEqSm : ∀ a < 20, t ^ a / t ^ 20 ≤ 1 / t := fun a ha => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ t1 ha
  refine ⟨Real.sqrt_le_sqrt (u.trans (rkEqSm 2 (by norm_num))), ?_⟩
  rw [← Real.sqrt_mul' _ (Real.log_natCast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ t ^ 2 / t ^ 20 * t ^ 2 :=
        mul_le_mul u (lq.trans (by nlinarith)) (Real.log_natCast_nonneg _) (by positivity)
    _ = t ^ 4 / t ^ 20 := by ring
    _ ≤ _ := rkEqSm 4 (by norm_num)

theorem SuccH.tendstoGtLam {S : IndepH R} {w w' : S.TorH} (h : S.SuccH w w') {s : ℝ}
    (hs : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 s)) :
    Tendsto (fun p => RMA.radius (w' p) / S.lam p.1) R.filterPrimes (𝓝 s) := by
  have sub : (fun p => RMA.radius (w' p) - RMA.radius (w p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      simpa [RMA.radius, dist_comm (w p)] using abs_dist_sub_le (w' p) (w p) 0)) h
  simpa [sub_div] using sub.tendsto_div_nhds_zero.add hs
end IndepH

end APF.Ultralimits
end
end

/- P.M27901 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}

theorem powBoundAux_252 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, UFTopUnif.tendstoFilter.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem sqrtBd4 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have facBd := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))).eventually_ge_atTop C
  filter_upwards [hC, facBd, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, TransIsLtOne.oneBound_6 R] with i hi hJA
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem logEqFilter {y} (h : S.IntLog y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lamLePow_3 S, TransIsLtOne.oneBound_6 R] with i hi hJA
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendstoGtLam_19 (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (TransIsLtOne.tendstoGtLam_2 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendstoGtLam_9 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlH y x.1) {n}
    (hn : S.IntegralEqFilterCond P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.surjIffVal (.fin P)).limTop x (S.mvPEqEval P n))) := by
  refine ((S.finAux_3 hP).hTendstoGt x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, IndepH.primeFactorsMemSingletonEq, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem tendstoGtLam_22 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlH y x.1)
    (hy' : S.InlH y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).isUnitIffEval (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν z))) := by
  obtain ⟨valLePow, e⟩ := (S.finAux_3 hP).inlCond_2 z y' hy'
  rw [e]
  refine (tendstoGtLam_9 hP hℓ hy valLePow).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

/-- 用线性估计证明R.FilterH的等式。 -/
theorem filterCondGtFin_3 (x z : S.X) : R.FilterH fun P => S.valLePow3.HZCond (.fin P) x z := by
  have hy := S.inlCondRep x
  have hy' := S.inlCondRep z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', isIntIff, hLamBd4⟩ := hy'.1.range
  have both : ∀ i, BinFm.IntStep (S.rep x i) (ρ i + ρ' i + 1) ∧ BinFm.IntStep (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (isIntIff i).mono (by omega)⟩
  have small := IndepH.scalarColumnImageLeDist (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [sqrtBd4 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), powBoundAux_252 (logEqFilter hy.1),
      powBoundAux_252 (logEqFilter hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finAux_3 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendstoGtLam_9 hP eq hy hn).add (tendstoGtLam_9 hP eq hy' hn)).sub (tendstoGtLam_19 S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_9 (x := (APF.Ultralimits.MetricCone.box x z)) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, TransIsLtOne.oneBound_6 R] with i hi hJA
  have col := S.d.scalarBd3 one_pos (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (both i).1)
    (suppMonomialIff.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hJA) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem filterCondGtFin_2 {σ : Type} [Fintype σ] {Z : σ → smVarieties} (hZImpl : LimitGeometry.FamA R Z) :
    R.FilterH fun P => S.valLePow3.RampProfiles (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have rangeUnion := UFTopUnif.FilterH.tailGt count fun a _ => UFTopUnif.FilterH.tailGt count fun b _ =>
    filterCondGtFin_3 (S.K Z a) (S.K Z b)
  exact (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ =>
    S.valLePow3.rangeAux_36 hP hZImpl (S.valLePow3.continuousContinuousId hP hZImpl dense h)

end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end

/- P.M94539 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory

/-- 用线性估计证明 ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) 等条件。 -/
theorem suppMonomialBd {A : AGG} {d : ArakDeg A} {C : ℝ} (hG : d.PrimesLog3 C) {k : ℕ} (hk : 2 ≤ k) (E : AGG.SuppDeg A k)
    (off : E.saMvP (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.saMvP (atTopElim (ℓ, 1)) → A.IsFinGenerated z' → BinFm.IntStep z' ρ →
      RMA.radius (E.rHBd (atTopElim (0, 1))).negShift ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))) * RMA.radius (E.rHBd (atTopElim (0, 1))).negShift - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.rHBd (atTopElim (ℓ, 1))) ((A.pl ℓ).isUnitIffEval z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ sumFinAux fin int => ?_⟩
  simp only [atTopElim, Int.cast_zero, Int.cast_one] at sumFinAux ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) sumFinAux fin int
  have addBd2 := BinFm.addBd2 A.mass E.toData hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z' ((k : ℝ≥0)⁻¹ • E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at addBd2
  linarith [mul_le_mul_of_nonneg_right short (RMA.valNN (E.rHBd (0, 1)).negShift)]

variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)

theorem dAux3 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).saMvP (atTopElim (s, 1)) := by
  refine ⟨fun e => by simpa [atTopElim] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).degNeEval v (atTopElim (s, 1)) = (s - N v : ℤ) := by
    simp [BinFm.Data.degNeEval, (F.E i).cast, F.exIsFac, matZ, atTopElim, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

/-- 以 R.J i ^ 4 为上界。 -/
theorem logLePow_57 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).sumR ^ 2 * Real.log (2 * (F.E i).H * (F.E i).sumR) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto UFTopUnif.tendstoFilter).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((logEqFilter F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.actAbsEq _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := TransIsLtOne.addEqFilter (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((TransIsLtOne.lamEqFilter S).const_mul_left _) 0
    refine .of_bound' ((sqrtBd4 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [BinFm.Data.sumR, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).sumR : ℝ) = (2 * F.H * (F.E i).sumR : ℕ) := by norm_cast
    rw [F.diteEqLeftConstEq, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine powBoundAux_252 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

/-- 逐步推得距离的比较关系。 -/
theorem filterLeFin (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.InlH y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).rHBd (atTopElim (0, 1))) : R.FilterH fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (P i, 1))) →
      idealEqLog x₀ ^ 2 / k - dist (S.inlLeDist a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * idealEqLog x₀ ≤
        (S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν (S.inlLeDist a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    suppMonomialBd S.hA.stepBd2 hk (F.E i) (by simpa [atTopElim] using dAux3 F (fun v => (hN v).ne') i)
  have small := R.powBoundAux_58 τ₀ (.of_forall nonneg) ((logLePow_57 F).mono fun i hi s => (sum i s).trans hi)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, opTgt, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (idealEqLog x₀)) := hy₀.tendstoGtLam.2.1
  have completionE := (IndepH.InlH.tendstoGtDist_5 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (TransIsLtOne.tendstoGtLam_2 S))
  have left := (((norm.pow 2).div_const k).sub (completionE.mul norm)).sub (tendstoGtLam_19 S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_22 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, sqrtBd4 hρ, TransIsLtOne.oneBound_6 R] with i ⟨eq, hτ⟩ e e₀ h₁ hJA
  have main := law i (ℓ i) (F.mvPolyAux_7 i) (ρ i) (dAux3 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hJA two_ne_zero
  have triA := mul_le_mul_of_nonneg_right ((dist_triangle (F.mvPolyAux_7 i) (y' i) _).trans (add_le_add le_rfl (opTgt i)))
    (RMA.valNN (y₀ i).negShift)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := RMA.radius (y₀ i).negShift ^ 2 / k -
    (dist (F.mvPolyAux_7 i) (y' i) + 2) * RMA.radius (y₀ i).negShift - 2) (by linarith) (by positivity))
  ring

end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end

/- P.M01460 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def HeightGap (R : UFTopUnif) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem HeightGap.logBd {w w' : ℕ → ℝ} (h : HeightGap R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hu hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem HeightGap.logBound_298 {w w' : ℕ → ℝ} (h : HeightGap R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have hJA := UFTopUnif.tendstoFilter (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := hJA.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.logBd one, hJA] with i hi hJA
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem HeightGap.addGtLog (h : HeightGap R (z α) (z γ)) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : R.MesUnif (Z α + coeffEqSupp P • Z γ) (z α) := by
  refine hZImpl.monoOfForall hNeA (h.logBd ?_)
  filter_upwards [hP, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.prLePow hi hJA).2.2.2

def oneA (S : IndepH R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.inlLeDist a z₀) + √(2 * m / k)

theorem tendstoGtLam7 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => oneA S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendstoGtAtTop_11 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [oneA, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

/-- 利用外延性证明乘方的比较关系。 -/
theorem finGt_3 (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : HeightGap R (z α) (z γ))
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.FilterH fun P =>
    idealEqLog (S.K Z w) ^ 2 - 6 * oneA S (S.K Z w) (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)) k a *
      idealEqLog (S.K Z w) ≤
    S.valLePow3.limTop (.fin P) (S.K (Function.update Z α (Z α + coeffEqSupp P • Z γ)) w) (S.valLePow3.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA completionE.logBound_298 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, distLeMul2⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw 0 1 (UFTopUnif.cGt 0)
    (UFTopUnif.cGt 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using hZImpl.addGtLog α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at distLeMul2
  refine ((filterLeFin F hk neg hy₀ (e₀.mono fun _ => And.left)).depGt UFTopUnif.filterCondGtFilter).mono
    fun P ⟨stepBd2, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  obtain ⟨x, y, hy, e, -, -, opTgt⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw (coeffEqSupp P) 1 hP.2.1 (UFTopUnif.cGt 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at opTgt
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.valLePow3.powBoundAux_276 hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w) ?_ distLeMul2 opTgt
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.shortLipschitzWithLe a _) ?_
  · rw [MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.valLePow3.natAbsEqMul _ _ _ _ hP, MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (stepBd2 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem finGt (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : HeightGap R (z α) (z γ)) :
    R.FilterH fun P => S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | SubMem (fun j => w (α, j)) fun j => w (γ, j)}
  have rangeUnion := UFTopUnif.FilterH.tailGt count fun w hw => UFTopUnif.FilterH.all fun j : ℕ =>
    finGt_3 (S := S) hn hZImpl hNeA completionE (sub hw) (Nat.le_add_left 2 j) j
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  refine S.valLePow3.updateCond_3 hP evalEqZero_3 hNeA ⟨_, size⟩ dense fun w hw => ?_
  refine S.valLePow3.distLeAntisymmEq hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendstoGtLam7 (S.K Z w) _).const_mul 6).mul_const (idealEqLog (S.K Z w))).const_sub (idealEqLog (S.K Z w) ^ 2)

end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end

/- P.M59450 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)

private theorem existsEmptyElim {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.FilterLogCond (z α)) :
    ∃ Z, R.LocMeasureCond_2 Z z :=
  (UFTopUnif.elimGt_3 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem filterCond_8 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.LocMeasureCond_2 Z z → R.FilterH (Q m Z z)) : R.FilterH fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z P := by
  refine .all fun m => .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => ?_
  obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
  exact (h m Z z hZImpl).mono fun P hP => ⟨Z, hZImpl, hP⟩

private theorem existsEquivFinCompDef {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → smVarieties), R.LocMeasureCond_2 Z₀ (z ∘ e.symm) ∧ R.LocMeasureCond_2 (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, dependsOnAux_13, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => hZImpl.2.1 _
  exact ⟨_, e, Z₀, dependsOnAux_13, by simpa [Function.comp_def] using dependsOnAux_13.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem filterCondGtFin_4 : R.FilterH fun P => S.valLePow3.RangeValSubringCond (.fin P) 𝔖 := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z _ P => S.valLePow3.RampProfiles (.fin P) (Set.range (S.K Z)))
    fun _ _ _ hZImpl => DivAtTopTendstoConstNhdsTheory.filterCondGtFin_2 (.famAux_2 hZImpl)
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ σ _ Z z hZImpl hz => ?_
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, clean⟩ := existsEquivFinCompDef h hZImpl hz
  exact S.valLePow3.rangeAux_48 hP dependsOn15 hZImpl (S.valLePow3.rangeAux_37 (.famAux_2 dependsOnAux_13) e clean)

private theorem filterLeExp : R.FilterH fun P => ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.valLePow3.RampProfiles (.fin P) (Set.range (S.valLePow3.K ![Z 0 + Z 1, Z 0])) := by
  have rangeUnion : R.FilterH fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.FilterLogCond (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.LocMeasureCond_2 Z z ∧ S.valLePow3.RampProfiles (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => .instMaxAux fun completionE => ?_
    obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
    exact (DivAtTopTendstoConstNhdsTheory.filterCondGtFin_2 (LimitGeometry.famAux_22 hZImpl completionE)).mono fun P hP => ⟨Z, hZImpl, hP⟩
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ Z z hZImpl hz completionE => ?_
  obtain ⟨Z₀, dependsOnAux_13, clean⟩ := h z hz hZImpl.2.1 completionE
  exact S.valLePow3.rangeAux_46 hP dependsOnAux_13 hZImpl completionE clean

private theorem filterCondFin (hn : 0 < R.n) : R.FilterH fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    DivAtTopTendstoConstNhdsTheory.HeightGap R w w' → S.valLePow3.MatIsSymmCases (.fin P) 𝔖 w w' := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → DivAtTopTendstoConstNhdsTheory.HeightGap R (z α) (z γ) →
      S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ)
    fun _ _ _ hZImpl => .all fun _ => .all fun _ => .instMaxAux fun hNeA => .instMaxAux fun completionE => DivAtTopTendstoConstNhdsTheory.finGt hn hZImpl hNeA completionE
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ w hw w' hw' completionE σ _ _ Z z α γ a hNeA hZImpl hα hγ sumSm2 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact sumSm2 δ h₁ h₂
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, step⟩ := existsEquivFinCompDef h hZImpl hz
  have size := Exists.intro _ (completionE.addGtLog dependsOn15 hNeA subA)
  exact S.valLePow3.updateCond_2 (UFTopUnif.finAux_4 subA) dependsOn15 hZImpl hNeA size (S.valLePow3.updateCond (.famAux_2 dependsOnAux_13) e hNeA
    size (step _ _ (e.injective.ne hNeA) (by simpa using completionE))) a ha

omit count in
theorem algebE (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.valLePow3.ValH 𝔖 P := fun _ count =>
  ((S.filterCondGtFin_4 count).depGt ((S.filterLeExp count).depGt (S.filterCondFin count hn))).jLeRk
end IndepH

end APF.Ultralimits
end
end

/- P.M90239 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} {S : IndepH R}

def rangeBd (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem injectiveGtZMod_2 (k : ℕ) : Function.Injective (rangeBd k) := fun v w h => by
  simp only [rangeBd] at h
  exact Fin.ext (by omega)

def den : valSr → unifOnA
  | .fin _ => 1
  | .inf u => coeffEqSupp u
theorem evalE11 (𝔭 : valSr) (X Y : smVarieties) : 𝔭.natDeg X Y = den 𝔭 • X + 𝔭.finInf • Y := by
  cases 𝔭 <;> simp [valSr.natDeg, den, valSr.finInf]
theorem finInfDen {𝔭 : valSr} (h : 𝔭.SrLam R) : R.FilterExp2 𝔭.finInf ∧ R.FilterExp2 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, UFTopUnif.cGt 1⟩, ⟨UFTopUnif.cGt 1, h.2.1⟩]
theorem denNeIsCoprime {𝔭 : valSr} (h : 𝔭.SrLam R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.finInf i) (den 𝔭 i) ∧ ∀ v, 𝔭.finInf i ≠ rangeBd k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem tendstoGtLog {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.filterGtLog

/-- 以 g 为上界。 -/
theorem powLeG_3 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.InlH y x.1) (hz : S.InlH z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * RMA.radius (y i).negShift ^ 2 -
      k * (L i * RMA.radius (z i).negShift * RMA.radius (y i).negShift) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * idealEqLog x ^ 2 - k * (l * idealEqLog c * idealEqLog x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (IndepH.InlH.tendstoGtLam hy).2.1
  have nz := (IndepH.InlH.tendstoGtLam hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (IndepH.IntLog.tendstoBound_3 hy.1).1).sub ((IndepH.IntLog.tendstoBound_3 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ProjectiveVarietiesRealCondData Z α γ w (k + 1) (rangeBd k) a)

abbrev mulMemMap (S : IndepH R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem mvPolyAux_448 (i : ℕ) : RangeHeightNormTrivData S.d (F.E i) (mulMemMap S a i) (S.d.D (F.mvPolyAux_7 i)) (RMA.radius (F.mvPolyAux_7 i).negShift) where
  exIsFac v := by rw [F.exIsFac, rangeBd, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.actAbsEq _ (F.rep.1.fin i)
  norm v := by
    have isMaxIffAlgMap : (F.g v i • F.mvPolyAux_7 i).negShift = F.g v i • (F.mvPolyAux_7 i).negShift := by
      rw [GsGeo.arLeftMat, L2F.negShift, GsGeo.sgMatEq]; rfl
    rw [F.z, isMaxIffAlgMap, RMA.radius, RMA.radius, ← dist_smul (F.g v i) (F.mvPolyAux_7 i).negShift 0, GsGeo.arLeftMat _ _ 0,
      GsGeo.exFilter]

theorem mvPolyEq_187 (i : ℕ) : (F.E i).z 0 = F.mvPolyAux_7 i := by
  rw [F.z, F.oneBound_33 0 rfl, Pi.one_apply, one_smul]

theorem tendstoGtLam7 : Tendsto (fun i => log7 S.c₀ (k + 1) (mulMemMap S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.diteEqLeftConstEq]
  exact tendstoGtLam_16 _ _ _ (lamBd12 S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem valuationSubringBound_6 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (u i, 1))) :
    (valSr.fin u).depth R * idealEqLog x ^ 2 - k * ((valSr.fin u).depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.fin u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.fin u)).ν (S.inlLeDist a (S.K Z w))) := by
  have zero : (valSr.fin 1).depth R = 0 := by
    simpa [valSr.depth, valSr.u, UFTopUnif.logLeRk2] using UFTopUnif.limsupReal (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have mvP4 := S.valuationSubringEq_4 u 1 u 1 x (S.inlLeDist a (S.K Z w)) (by simp) hu zero (UFTopUnif.cGt 1) (by simp)
  rw [Nat.cast_one, one_smul] at mvP4
  rw [← mvP4]
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1 (S.tendstoGtMvPoly_2 hu.2.1 hy F.rep) (tendstoGtLam7 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).fin S.hA.clsA3 hi

/-- 清除分母后证明乘方的比较关系。 -/
theorem valuationSubringBound_4 {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (1, u i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    (valSr.inf u).depth R * idealEqLog x ^ 2 - k * ((valSr.inf u).depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (S.inlLeDist a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ((k + 1) * mulMemMap S a i) ∧ BinFm.IntStep (F.mvPolyAux_7 i) (mulMemMap S a i) ∧
      (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (mulMemMap S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, lamBd12 S (2 * a)] with i e hi hr
    have facBd : (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, facBd, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) facBd, ?_⟩
    · simpa [BinFm.Data.sumR, F.range, mulMemMap] using e.2
    · simpa only [mvPolyEq_187, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendstoGtLog hu).1.mul
    ((S.infAux_3 hu).logBd16 x (S.inlLeDist a (S.K Z w)) y F.mvPolyAux_7 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1
    (G := fun i => S.d.logBd16 (y i) (F.mvPolyAux_7 i) ((k + 1) * mulMemMap S a i) (mulMemMap S a i) (u i)) (lim.congr' ?_)
    (tendstoGtLam7 F) k ?_
  · filter_upwards [log] with i hi
    simp only [valSr.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).degLeN S.hA.clsA3 hi

theorem depthBound_3 {𝔭 : valSr} (h : 𝔭.SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (𝔭.finInf i, den 𝔭 i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.K Z w) * idealEqLog x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a (S.K Z w))) := by
  have main : 𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ 𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a (S.K Z w))) := by
    cases 𝔭
    exacts [valuationSubringBound_6 F h hy (e.mono fun _ => And.left), valuationSubringBound_4 F h hy e]
  have depth := (tendstoGtLog h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.shortLipschitzWithLe a _, S.csInfLeInlCondLe hy, F.ht]

end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end

/- P.M70859 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} {S : IndepH R}

theorem sumBound_40 {n X m tendstoGtCoeff k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendstoGtCoeff * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * tendstoGtCoeff * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem subLeDist_28 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms) (x z z' : S.X) :
    v.limTop x (v.ν z) - v.limTop x (v.ν z') ≤ idealEqLog x * dist z z' := by
  have zero : ∀ p, v.limTop 0 p = 0 := fun p => by simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 x p
  have := h.subLeDist_3 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.hDistBound z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

/-- 清除分母后证明 let z₀。 -/
theorem polyE2 (hn : 0 < R.n) {𝔭 : valSr} (hNeA : α ≠ γ) (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWeightedHomogComponent : 𝔭.SrLam R)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ tendstoGtCoeff + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (idealEqLog z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendstoGtCoeff * idealEqLog z₀) ≤
        𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) := by
  intro z₀ tendstoGtCoeff m
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA hz w (injectiveGtZMod_2 k) a
  rw [evalE11] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, opTgt⟩ := S.distInlCond hn F hZImpl hNeA k.succ_pos (injectiveGtZMod_2 k) hw 𝔭.finInf (den 𝔭)
    (finInfDen hWeightedHomogComponent).1 (finInfDen hWeightedHomogComponent).2 (denNeIsCoprime hWeightedHomogComponent k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendstoGtLog hWeightedHomogComponent).2
  have bGt := S.bGt hWeightedHomogComponent
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast opTgt, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (depthBound_3 F hWeightedHomogComponent hy e) pos.le
  have distBd4 := mul_le_mul_of_nonneg_left (sumBound_40 k.cast_nonneg lower) depth
  have move : (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a z₀)) / (k + 1) ≤
      (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) / (k + 1) + tendstoGtCoeff * idealEqLog z₀ := by
    have evalBd := subLeDist_28 bGt x (S.inlLeDist a z₀) z₀
    rw [dist_comm] at evalBd
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ tendstoGtCoeff)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have moveEqStep := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog z₀ * idealEqLog x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((idealEqLog x ^ 2 - k * (idealEqLog z₀ * idealEqLog x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.natAbsEqMul2, bGt.natAbsEqMul]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end

/- P.M16449 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 构造满足距离条件的 x。 -/
theorem distGt (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R →
    SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (S.K Z w) ^ 2 - (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valLePow3.limTop 𝔭 x (S.valLePow3.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hNeA hZImpl hz hWeightedHomogComponent hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
    linarith [Real.log_nonneg hJA]
  set m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.inlLeDist a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendstoGtAtTop_11 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * idealEqLog (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, opTgt, elimBd4⟩ := IsCoprimeOneLeftIsCoprimeOneRightTheory.polyE2 (S := S) hn hNeA hZImpl hz' hWeightedHomogComponent hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) elimBd4⟩

private theorem existsFinCasesExacts {x y z : S.A.M.F} (hx : ∃ ρ, BinFm.IntStep x ρ) (hy : ∃ ρ, BinFm.IntStep y ρ)
    (hz : ∃ ρ, BinFm.IntStep z ρ) (v : Fin 3) : ∃ ρ, BinFm.IntStep (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem InlH.lab {x : S.filterAux_6} {y} (h : S.InlH y x) (i : ℕ) : ∃ ρ, BinFm.IntStep (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem triLeDist {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.InlH x' x) (hy : S.InlH y' y)
    (hz : S.InlH z' z) (hu : S.InlH u' u) (hvAux : S.InlH v' v) (hw : S.InlH w' w) (i : ℕ) :
    RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i - RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i ≤
      RMA.radius (x' i) / S.lam i + RMA.radius (y' i) / S.lam i + RMA.radius (z' i) / S.lam i := by
  have evalBd := distBound_75 S.A.mass injectiveOnePoint (S.existsFinCasesExacts (InlH.lab S hx i) (InlH.lab S hy i) (InlH.lab S hz i))
    (S.existsFinCasesExacts (InlH.lab S hu i) (InlH.lab S hvAux i) (InlH.lab S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at evalBd
  have triA := dist_triangle (S.triA (x' i) (y' i) (z' i)) (S.triA (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 triA).trans evalBd.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right evalBd.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendstoGtTri_2 {x y z : S.filterAux_6} {x' y' z'} (hx : S.InlH x' x) (hy : S.InlH y' y) (hz : S.InlH z' z) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((InlH.tendstoGtLam hx).1.add (InlH.tendstoGtLam hy).1).add (InlH.tendstoGtLam hz).1
  refine tendstoTendstoGt R.U (C := RMA.radius x + RMA.radius y + RMA.radius z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (RMA.valNN _) (Nat.cast_nonneg _))]
  exact (triLeDist hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem triLeDist_3 {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.InlH x' x) (hy : S.InlH y' y)
    (hz : S.InlH z' z) (hu : S.InlH u' u) (hvAux : S.InlH v' v) (hw : S.InlH w' w) :
    (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) -
      (ultralimit R.U fun i => RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendstoGtTri_2 hx hy hz).sub (tendstoGtTri_2 hu hvAux hw))
    (((InlH.tendstoGtDist hx hu).add (InlH.tendstoGtDist hy hvAux)).add (InlH.tendstoGtDist hz hw))
    fun i => (triLeDist hx hy hz hu hvAux hw i).1

theorem tendstoGtTri {x y z : S.X} {x' y' z'} (hx : S.InlH x' x.1) (hy : S.InlH y' y.1) (hz : S.InlH z' z.1) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.SSImpl x y z)) := by
  have le := triLeDist_3 hx hy hz (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z)
  have ge := triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [SSImpl, le_antisymm ge le]
  exact tendstoGtTri_2 hx hy hz
theorem subLeDist_26 (x y z x' y' z' : S.X) : S.SSImpl x y z - S.SSImpl x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep x') (S.inlCondRep y') (S.inlCondRep z')
end IndepH

end APF.Ultralimits
end
end

/- P.M68131 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem resGtEvalEq {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IntLog (y v)) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.triA (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (fun v => S.A.reduceFil p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine isBigOOfBound ((filterLeOne one_le_two fun v => submodCond_7 (h v)).2.mono fun p hp => ?_)
  rwa [← triE] at hp
/-- 利用单调性证明与模整数环有关的存在性结论。 -/
theorem filterNeFilterPrimes {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.FilterPrimesPrimes Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.filterPrimes, Indep (fun ω α => E p α ω) (ResGeo.pairV (sigmaAux (q p.1) (l₁ p.1)) (sigmaAux (q p.1) (l₂ p.1)))) ∧
      S.SuccH (fun p => evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
          (fun v => (APF.RMA.box (isHomogDvdCastRingHom (S.ζ p) (E p) v) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => (APF.RMA.box (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (isHomogDvdCastRingHom (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2))) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)))) := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  obtain ⟨I, hI⟩ := hE.pairwiseGtDisjoint
  have adm : ∀ v, S.IntLog (S.rep (S.adjoinEqA Z v)) := fun v => (S.inlCondRep _).1
  choose I' hI' using fun v i => ((adm v).fin i).exElimInrSr
  choose q odd hq using fun i => addBound_174 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => pairwiseGtDisjoint (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have minpolyIdentity : S.distLeAdd q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2), S.logLeLam_2] with i h lq ⟨hJA, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    minpolyIdentity.eval8 adm hd (fun i v => hI' v i _ ?_) (S.resGt_2 hZImpl hz hE)⟩
  · exact ResGeo.indepA hp dependsOnA ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem tendstoGtEvalEq {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
        (isHomogDvdCastRingHom (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterPrimes
      (𝓝 (S.SSImpl (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)))) := by
  have rep := fun v => S.inlCondRep (S.adjoinEqA Z v)
  have lim := (S.tendstoGtTri (rep 0) (rep 1) (rep 2)).comp R.tendstoFilterPrimes
  have evalBd : S.SuccH (fun p => resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1))
      fun p => resAux_9 S.A p.2 (isHomogDvdCastRingHom (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (distBd22 p.2 injectiveOnePoint _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.resGt_2 hZImpl hz hE v)
  refine ((S.resGtEvalEq fun v => (rep v).1).trans evalBd).tendstoGtLam ?_
  simp only [AGG.res3]
  exact lim

/-- 给出 (2 * S.κ - 3 / 2 * S.κ₁) * R.n 的上界。 -/
theorem filterLeLog (hn : 0 < R.n) : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.SSImpl (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hZImpl _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, opTgt⟩ := S.filterNeFilterPrimes hZImpl hz
  have e := IsLittleO.tendsto_div_nhds_zero opTgt
  have N := S.tendstoGtEvalEq hZImpl hz hE
  have k := S.hTendstoGtLam.comp R.tendstoFilterPrimes
  have k₁ := S.hTendstoGtLam_2.comp R.tendstoFilterPrimes
  have g := R.tendstoGtFilter_3.comp R.tendstoFilterPrimes
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have binBd := S.binEntropyBound_3 (by positivity) (UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2))
  filter_upwards [S.lam3, hE.1, hi, tendsto_comap.eventually R.aMembershipEventuallyMem, R.tendstoFilterPrimes.eventually
    (hq.and (binBd.and ((UFTopUnif.tendstoFilter.eventually_ge_atTop 2).and (S.tendstoGtLam_11.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, NumFieldIsCMCond, analyticAtA⟩
  have J0A : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.prLePow hw (by linarith)).2.2.2
  have colEqMemValSubring : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have q2A : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' J0A]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (evalEqOnePoint_2 hζ hu)
  refine powLeLog_7 analyticAtA f₁ f₂ (mulLeLog_6 hζ hu q2A hl hi hε (one_div_le_one_div_of_le two_pos NumFieldIsCMCond) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((distBd _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end IndepH

end APF.Ultralimits
end
end

/- P.M92612 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
theorem UFTopUnif.powBoundAux_359 (R : UFTopUnif) (K : ℝ) {s t ε : ℝ} (h : s < t) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * R.J i ^ t := by
  have lim : Tendsto (fun i => K * R.J i ^ (-(t - s))) (R.U : Filter ℕ) (𝓝 (K * 0)) :=
    ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp UFTopUnif.tendstoFilter).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hε, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have e : R.J i ^ s = R.J i ^ (-(t - s)) * R.J i ^ t := by rw [← Real.rpow_add hJA]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hJA.le t)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)

theorem tendstoGtLam_27 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)

theorem oneLeLam_3 : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ (S.lam i : ℝ) ∧ 1 ≤ R.J i ∧ (S.lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ) :=
  (S.tendstoGtLam_27.eventually_ge_atTop 1).and
    ((UFTopUnif.tendstoFilter.eventually_ge_atTop 1).and (S.lamLeExp.filter_mono R.hU))

theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [S.oneLeLam_3] with i ⟨hl, hJA, _⟩
  positivity

theorem powLeLam_11 (K : ℝ) {s ε : ℝ} (h : s < 1) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [R.powBoundAux_359 K h hε, S.oneLeLam_3] with i hi ⟨hl, hJA, _⟩
  rw [Real.rpow_one] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)) hε.le)

/-- 以 ε * ((S.lam i : ℝ) ^ 2 * R.J i) 为上界。 -/
theorem logBound_146 {C B a ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R.J i ^ (1 / 2 : ℝ) →
      C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (8 * (2 + B * a) ^ (1 / 8 : ℝ))) (s := 3 / 4) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ ρ h0 hρ
  have J0A : 0 < R.J i := by positivity
  have facBd : ρ * (S.lam i * R.J i) ≤ R.J i ^ (2 : ℝ) := calc
    _ ≤ R.J i ^ (1 / 2 : ℝ) * (R.J i ^ (1 / 2 : ℝ) * R.J i ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      gcongr
      exact hLamEqDivEqMulInv.trans (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num))
    _ = _ := by rw [← Real.rpow_add J0A, ← Real.rpow_add J0A]; norm_num
  have arg : 2 + ρ * B * (a * (S.lam i * R.J i)) ≤ (2 + B * a) * R.J i ^ (2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left facBd (mul_nonneg hB ha)
    have := Real.one_le_rpow hJA zero_le_two
    linarith
  have log : Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤
      8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ) := by
    refine (Real.log_le_log (by positivity) arg).trans ((Real.log_le_rpow_div (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul J0A.le]
    norm_num
    ring
  refine le_trans ?_ hi
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ C * R.J i ^ (1 / 2 : ℝ) * (8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by gcongr) log (Real.log_nonneg (by
          have : 0 ≤ ρ * B * (a * (S.lam i * R.J i)) := by positivity
          linarith)) (by positivity)
    _ = _ := by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add J0A]
      ring

theorem rLeLam_2 {C e ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, 0 ≤ r → r ≤ e * S.lam i →
      C * r ^ 3 * Real.log (2 * r) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (2 * e ^ 4)) (s := 1 / 5) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ r h0 hr
  have pow : (S.lam i : ℝ) ^ 4 ≤ R.J i ^ (1 / 5 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hLamEqDivEqMulInv 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_trans ?_ hi
  calc _ ≤ C * r ^ 3 * (2 * r) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = C * (2 * r ^ 4) := by ring
    _ ≤ C * (2 * (e * S.lam i) ^ 4) := by gcongr
    _ = C * (2 * e ^ 4) * (S.lam i : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr

theorem tendstoGtMax_2 (a : ℝ≥0) :
    Tendsto (fun i => ((max 1 ⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 a) := by
  have up : Tendsto (fun i => (a : ℝ) + (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 (a + 0)) :=
    S.tendstoGtLam_27.inv_tendsto_atTop.const_add _
  rw [add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_ <;>
    filter_upwards [S.oneLeLam_3] with i ⟨hl, _, _⟩
  · rw [le_div_iff₀ (by positivity), Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  · have h0 : (0 : ℝ) ≤ a * S.lam i := by positivity
    rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity), Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one h0).le

theorem lamBound_33 {f : ℕ → ℝ} {c c' : ℝ} (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 c))
    (hc : c < c') : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ c' * S.lam i := by
  filter_upwards [h.eventually_le_const hc, S.oneLeLam_3] with i hi ⟨hl, _, _⟩
  rwa [div_le_iff₀ (by positivity)] at hi

end IndepH
end APF.Ultralimits
end
end

/- P.M66040 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard IsDedekindDomain
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def rangeCoeff {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def heightOneSpectrumIntVal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

abbrev IhCases (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace IhCases
variable {r : ℕ}
abbrev polynomialMvPoly_4 : IhCases r := .inl 0
abbrev valuationEqSubring : IhCases r := .inl 1
abbrev beta : IhCases r := .inl 2
abbrev sEval : IhCases r := .inl 3
abbrev inlInr_9 : IhCases r := .inl 7
abbrev inlInr_12 : IhCases r := .inl 8
end IhCases

def totalDegreeNatDegree (s l m : ℕ) : ℕ := 2 * sm26 m * (l + s)
def submodAux_77 (s l m : ℕ) : ℕ := sm26 m * (l - (2 * s + 1))
def submodAux_99 (r s l m : ℕ) : ℕ := sm26 m * ((r - 1) * l - (s + 1) * r)
def submodMaxBeta_4 (s l m : ℕ) : ℕ := (m + 1) * totalDegreeNatDegree s l m
def submodMaxBeta_2 (q m : ℕ) : ℕ := 4 * q * (m + 1)
def submodMaxBeta (q s l m : ℕ) : ℕ := submodMaxBeta_2 q m * submodAux_77 s l m
def submodMaxBeta_5 (q s l m κ : ℕ) : ℕ := submodMaxBeta q s l m + κ + 1
def submodMaxBeta_3 (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submodAux_77 s l m
  | j + 1 => (8 * d) ^ (j + 1) * submodMaxBeta_5 q s l m κ
def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPoly_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sEval) / q))
def stageDegreeBound (d q r s l m κ : ℕ) (τ : IhCases r → ℝ) : ℕ → ℝ
  | 0 => d * ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta)
  | j + 1 => (d * (submodMaxBeta q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (submodMaxBeta_3 d q s l m κ (i + 1) : ℝ)) *
      maxBeta q r τ
def cardAux (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 d q s l m κ (d + 1))

section SpacePtsCondCond
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def finrankEqDep (θ : WittVector p K) (e : ℕ) : Pt p (Fin 2) (psIdl K (depA 3 (m + 1))) :=
  ![aevalId p (depA 3 (m + 1)) K 0,
    WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ * aevalId p (depA 3 (m + 1)) K 0 +
      aevalId p (depA 3 (m + 1)) K 1 ^ e * aevalId p (depA 3 (m + 1)) K 2]

def submodAux_85 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (psIdl K (depA 2 (m + 1))) :=
  ⨅ I : ProjH (depA 2 (m + 1)), (sm101 p K m (g - (e + m + 1) * idlEqP p 1 I)).comap
    ((ev K _ (finrankEqDep p K m θ e)).toLinearMap ∘ₗ D p K I)

def submodAux_78 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (psIdl K (depA 2 (m + 1))) :=
  smDep p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        submodAux_85 p K m (θ v) e (T * ((e - 1) * l - s * e))

def submodAux_143 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (psIdl K (depA 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ submodAux_78 p K m θ r l T s, ∃ A ∈ smDep p _ K 1 δ, x = P * A}

end SpacePtsCondCond

def PrimeInfiniteCond_2 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ submodAux_143 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def IhCasesCond (q s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) : Prop := ∀ l, PrimeInfiniteCond_2 q s l (memSupportIffCoeffSum l) (kf l)

end Arithmetic.BinaryForms
end
end
end

/- P.M69152 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard

def polynomialAux_7 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def PrimeMvPolyCond_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (ResGeo.PFC p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (rangeCoeff G 0 1) →
    ∀ (wittVectorSubfield_16 : WittVector p (ResGeo.PFC p)) (u w : Polynomial (WittVector p (ResGeo.PFC p))),
        IsUnit wittVectorSubfield_16 →
      u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 →
      ∃ θ : Fin q → WittVector p (ResGeo.PFC p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (rangeCoeff G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end Arithmetic.BinaryForms
end
end
end

/- P.M92926 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.F
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def mvPDvdEval {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end Arithmetic.BinaryForms
end
end

/- P.M28530 -/
section
namespace Arithmetic.E.MonicCond

def mBImpl (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def boundedDegreeMvPoly_6 : ℕ := 6
def mvPolyBound : ℕ := 22
def isAdicIdeal2 : ℕ := boundedDegreeMvPoly_6 + 1 + 2 * mvPolyBound
def submodAux_50 : ℕ := isAdicIdeal2 + 3
def inlAux_6 (l : ℕ) : ℕ := mBImpl boundedDegreeMvPoly_6 l

end Arithmetic.E.MonicCond
end
