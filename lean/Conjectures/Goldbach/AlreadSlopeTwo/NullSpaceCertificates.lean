import Conjectures.Goldbach.AlreadSlopeTwo.OrbitSplitting
import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits
import Conjectures.Goldbach.AlreadSlopeTwo.GeneralPosition
import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits2
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds2

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 用维特坐标记录方程的消失条件，考察弗罗贝尼乌斯作用下的零空间。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 拆分轨道中的点，追踪映射前后的距离与维数。 -/

section -- P.M08401
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
/-- 给出 d.primesLog y z 的上界。 -/ theorem ArakDeg.logBound_292 {A : AGG} (d : ArakDeg A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).intE (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y ρ) (hz : BinFm.IntStep z ρ) :
    d.primesLog y z ≤ d.D y + d.D z - d.D (APF.RMA.box y z) - ∑ a, (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (APF.RMA.box y z) (n a ℓ)) := by
  classical
  have my := suppMonomialIff.2 hy
  have idealMvPolynomial := suppMonomialIff.2 hz
  have part := (d.summGtLog2 one_pos xEqZero sr8 my idealMvPolynomial).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.scalarBd3 one_pos xEqZero sr8 my idealMvPolynomial ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)
namespace Ultralimits
/-- 用valSr定义 idealNeZero。 -/ def valSr.idealNeZero : valSr → ℕ → Finset Nat.Primes
  | .fin u, i => IndepH.valEqZero7 (u i)
  | .inf _, _ => ∅
/-- 用valSr定义 finInf_6。 -/ def valSr.finInf_6 : valSr → ℝ
  | .fin _ => 1
  | .inf _ => 0
/-- 证明素因子集的等式。 -/ theorem valSr.LinearIndependentCond_2.filterDisjoint {R : UFTopUnif} : ∀ {𝔭 𝔮 : valSr}, 𝔭.LinearIndependentCond_2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.idealNeZero i) (𝔮.idealNeZero i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (IndepH.primeFactorsIff_2.1 h₁) (IndepH.primeFactorsIff_2.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 选取 n 使 (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0)。 -/ theorem tendstoGtLog_23 : ∀ {𝔭 : valSr}, 𝔭.SrLam R → ∀ p : (S.surjIffVal 𝔭).B, ∃ n : S.MvPolyAevalCond,
    (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.InlH y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.idealNeZero i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finInf_6 * (𝔭.depth R * (S.surjIffVal 𝔭).limTop x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finAux_3 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [valSr.finInf_6, one_mul]
    exact S.tendstoGtLam_14 h ((S.finAux_3 h).hTendstoGt x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => L2Pt.o, fun _ ℓ => (S.A.pl ℓ).intEqZero, fun x y _ => by simp [valSr.idealNeZero, valSr.finInf_6]⟩
variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}
/-- 逐步推得 e 非负。 -/ theorem eNonneg_3 (hy : S.InlH y x.1) (hy' : S.InlH y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop R.tendstoFilter
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.lamBound_22] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (int i))
    (suppMonomialIff.2 (isIntIff i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
/-- 以 e 为上界。 -/ theorem depthLeE {𝔭 : valSr} (h : 𝔭.SrLam R) {u} (hu : 𝔭 = .inf u) (p : (S.surjIffVal 𝔭).B)
    (hy : S.InlH y x.1) (hy' : S.InlH y' z.1)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.surjIffVal 𝔭).limTop x p + (S.surjIffVal 𝔭).limTop z p - (S.surjIffVal 𝔭).limTop (APF.Ultralimits.MetricCone.box x z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' heAux => ?_
  have ev := (S.tendstoGtLam_17 h hd he).eventually_lt_const heAux
  subst hu
  have col := (S.infAux_3 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.logPos_7, S.lamBound_22] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, isIntIff i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩
/-- 给出 ∑ a, f a 的上界。 -/ theorem sumLeFinInf {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) : ∑ a, f a ≤ e + ∑ a, (𝔭 a).finInf_6 * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, valSr.finInf_6, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').LinearIndependentCond_2 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real
variable {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (h : ∀ a, (𝔭 a).SrLam R)
  (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) (p : ∀ a, (S.surjIffVal (𝔭 a)).B)
include h hd
/-- 逐步推得和式的比较关系。 -/ theorem depthLeAdd_2 {a₀ : ℝ≥0} (hx : x ∈ S.isBddGtFm a₀) (hz : z ∈ S.isBddGtFm a₀) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop (APF.Ultralimits.MetricCone.box x z) (p a)) ≤
      S.D x + S.D z - S.D (APF.Ultralimits.MetricCone.box x z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := inlCondEqSupportMonom_2 hx hc
  obtain ⟨y', hy', ht', isIntIff⟩ := inlCondEqSupportMonom_2 hz hc
  have hw : S.InlH (fun i => (APF.RMA.box (y i) (y' i))) (APF.Ultralimits.MetricCone.box x z).1 := (hy.box hy').1
  choose n intE lim using fun a => S.tendstoGtLog_23 (h a) (p a)
  have disjointSpan : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).idealNeZero i) ((𝔭 a').idealNeZero i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).filterDisjoint
  have hE := disjointSpan.mono fun i hi =>
    S.d.logBound_292 hi (fun a => n a i) (fun a => intE a i) (hy.1.fin i) (hy'.1.fin i) (int i) (isIntIff i)
  have he := ((((IntLog.tendstoBound_3 hy.1).1.add (IntLog.tendstoBound_3 hy'.1).1).sub (IntLog.tendstoBound_3 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sumLeFinInf hd _ (eNonneg_3 hy hy' (Nat.le_add_left _ _) int isIntIff hE he)
    fun a u ha => depthLeE (h a) ha (p a) hy hy' int isIntIff hE he
  linarith [S.csInfLeInlCondLe hw]
/-- 用线性估计证明和式的比较关系。 -/ theorem depthLeAdd (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop (APF.Ultralimits.MetricCone.box x z) (p a)) ≤
      S.D x + S.D z - S.D (APF.Ultralimits.MetricCone.box x z) := by
  have box : Tendsto (fun A => (APF.Ultralimits.MetricCone.box (S.inlLeDist A x) (S.inlLeDist A z))) atTop (𝓝 (APF.Ultralimits.MetricCone.box x z)) :=
    (MetricCone.contGt.tendsto (x, z)).comp (f := fun A => (S.inlLeDist A x, S.inlLeDist A z))
      ((S.tendstoGtAtTop_11 x).prodMk_nhds (S.tendstoGtAtTop_11 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 x) (tendsto_const_nhds (x := p a))).add
      ((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.bGt (h a)).tendstoGtLam_9 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lowerSemicontinuousAux _ r hr)] with A hA
  linarith [depthLeAdd_2 h hd p (mulMembership_8 A x) (mulMembership_8 A z), S.repLeastLe A x, S.repLeastLe A z]
end IndepH
end Ultralimits
end APF
end
end

section -- P.M35792
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 用线性估计证明和式的比较关系。 -/ theorem depthBound_5 {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, (S.surjIffVal (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).SrLam R) (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop z (p a)) ≤
      -S.D (APF.Ultralimits.MetricCone.box x z) + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop (APF.Ultralimits.MetricCone.box x z) (p a) := by
  have := depthLeAdd h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
/-- 以 e 为上界。 -/ theorem distLeE (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν y) ≤ e) :
    dist ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.filterLeDist_3 h (fun i => squarefreeMembership (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))
/-- 改写后证明对数的等式。 -/ private theorem tendstoGtLog_30 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) := (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring
/-- 逐步推得 (S.lam i : ℝ) ^ 2 * R.J i 非负。 -/ private theorem lamNonneg_5 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.lamBound_22.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)
/-- 改写后证明与极限有关的存在性结论。 -/ private theorem tendstoBound_26 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) (hy' : S.InlH y' x'.1) (hw' : S.InlH w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (dist x x' * idealEqLog z + idealEqLog x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) - S.A.mvP4 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendstoGtLog_30 hvAux.filterGtLog.1 (hy.tendstoGtDist_5 hy') hw.tendstoGtLam_23).add
    (S.tendstoGtLog_30 hvAux.filterGtLog.1 hy'.tendstoGtLam_23 (hw.tendstoGtDist_5 hw')), ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_2 _ _ _ _ _) hi
/-- 改写后证明与极限有关的存在性结论。 -/ private theorem tendstoBound_29 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) : ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (idealEqLog x * idealEqLog z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendstoGtLog_30 hvAux.filterGtLog.1 hy.tendstoGtLam_23 hw.tendstoGtLam_23, ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_4 _ _ _) hi
/-- 逐步推得极限的等式。 -/ private theorem tendstoGtMvPoly_4 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) : Tendsto (fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux hy hw
  refine tendstoTendstoGt R.U (C := (valSr.fin v).depth R * (idealEqLog x * idealEqLog z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le
/-- 由双向不等式得到极限的等式。 -/ theorem tendstoGtMvPoly_2 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.tendstoGtMvPoly v x z)) := by
  have lim := S.tendstoGtMvPoly_4 hvAux h h'
  have hTendstoGtSub := S.tendstoGtMvPoly_4 hvAux (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨f, hf, le⟩ := S.tendstoBound_26 hvAux h h' (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨g, hg, le'⟩ := S.tendstoBound_26 hvAux (S.inlCondRep x) (S.inlCondRep z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub hTendstoGtSub) hf le
  have low := le_of_tendsto_of_tendsto (hTendstoGtSub.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))
/-- 求出 S.tendstoGtMvPoly u y z 的等价表达式。 -/ private theorem valuationSubringEq_32 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (y z : S.X) :
    S.tendstoGtMvPoly u y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finAux_3 hu).inlCond_2 z _ (S.inlCondRep z)
  rw [e]
  refine subEqZeroAbsNonposIffGt ((S.tendstoGtLam_14 hu ((S.finAux_3 hu).hTendstoGt y _ _ (S.inlCondRep y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi
  rw [AGG.mvPEqSum2 (Int.natCast_ne_zero.2 h0) _ _ (valEqZero7 (u i)) fun ℓ hℓ =>
    primeFactorsIff_2.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [AGG.logInt, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
/-- 求出 S.tendstoGtMvPoly v y z 的等价表达式。 -/
theorem valuationSubringEq_4 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (valSr.fin u).SrLam R)
    (hd : (valSr.fin v').depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.tendstoGtMvPoly v y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, opTgt, -⟩ := (S.inlCondRep z).smul (r : ℝ≥0)
  have lim := S.tendstoGtMvPoly_2 hu.2.1 (z := (r : ℝ≥0) • z) (S.inlCondRep y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (opTgt i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendstoGtLam_18)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ hvAux.filterGtLog.1
  have err := (S.tendstoGtLog_30 depth (S.inlCondRep y).tendstoGtLam_23 (S.inlCondRep z).tendstoGtLam_23).add
    (S.tendstoGtLog_30 hu.tendstoGtLog (S.inlCondRep y).tendstoGtLam_23 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.valuationSubringEq_32 hu]
  refine subEqZeroAbsNonposIffGt (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.lamNonneg_5, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (AGG.mvPolyLog_2 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
/-- 改写后证明 S.tendstoGtMvPoly v y z = 0。 -/
theorem valueEqZero_252 (v) (y z : S.X) (hd : (valSr.fin v).depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux (S.inlCondRep y) (S.inlCondRep z)
  rw [hd, zero_mul] at lim
  exact subEqZeroAbsNonposIffGt (squeeze_zero_norm' le lim)
/-- 证明极限的比较关系。 -/ theorem subLeValSubring (v) (y z y' z' : S.X) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z - S.tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_26 hvAux (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep y') (S.inlCondRep z')
  exact le_of_tendsto_of_tendsto ((S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y) (S.inlCondRep z)).sub
    (S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y') (S.inlCondRep z'))) lim le
/-- 用多项式估计证明 2 ≤ u₀ R i 等条件。 -/ private theorem logBound_481 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i), (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]
/-- 逐步推得 (valSr.inf (u₀ R)).SrLam R 等条件。 -/ theorem valuationSubringEqOne : (valSr.inf (u₀ R)).SrLam R ∧ (valSr.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendstoFilter.eventually_ge_atTop 1
  have depth : (valSr.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendstoFilter (a := 1)).const_add 1
    refine UFTopUnif.limsupReal (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (logBound_481 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := logBound_481 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (logBound_481 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast]
  exact (logBound_481 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))
variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.FilterExp2 (coeffEqSupp c))
include hac hc
omit hc in
/-- 证明 (1 : ℚ) ≤ c i / a i。 -/ private theorem oneLeDivLe (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
/-- 逐步推得对数的比较关系。 -/ private theorem tendstoLeLog : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.logLeRk2 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendstoFilter.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i := (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) := by
    refine UFTopUnif.tendstoFilter_2 (C := R.logLeRk2 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.filterGtLog.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩
/-- 逐步推得极限的等式。 -/ private theorem tendstoGtLam_13 {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlH y x.1) (h' : S.InlH y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧ (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendstoLeLog hac hc).1.div hu.tendstoGtLog hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendstoGtLam_14 hu (((S.infAux_3 hu).logBd16 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (oneLeDivLe hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.lamBound_22] with i ⟨_, hJA⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    rfl
/-- 改写后证明极限的等式。 -/ theorem tendstoGtLam_15 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlH y x.1) (h' : S.InlH y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧ (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.infLog a c x z)) := by
  have lim := S.tendstoGtLam_13 hac hc (ξ := (R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal) valuationSubringEqOne.1
    (by rw [valuationSubringEqOne.2, mul_one, Real.coe_toNNReal _ (tendstoLeLog hac hc).2]) h h' hρ
  rwa [valuationSubringEqOne.2, one_mul] at lim
/-- 求出 S.infLog a c y z 的等价表达式。 -/ theorem valuationSubringEq_3 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R) :
    S.infLog a c y z = (valSr.inf u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.bGt valuationSubringEqOne.1).tendstoGtAtTop_24 _ y z)
    ((((S.bGt hu).tendstoGtAtTop_24 ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := inlCondEqSupportMonom_2 (mulMembership_8 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, isIntIff⟩ := inlCondEqSupportMonom_2 (mulMembership_8 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (isIntIff i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendstoGtLam_13 hac hc hu hξ hw hw' hρ) (S.tendstoGtLam_15 hac hc hw hw' hρ)
end IndepH
end APF.Ultralimits
end
end

section -- P.M05683
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} (S : IndepH R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties}
  (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)
/-- 给出 updateZMod_2 的逐点定义。 -/ abbrev updateZMod_2 (u : ℤ) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
/-- 给出 updateZMod 的逐点定义。 -/ abbrev updateZMod (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w
variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : unifOnA}
/-- 化简后得到模整数环的等式。 -/ theorem updateGt_5 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (u : ℤ) :
    R.FilterPrimesPrimes (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.mvPDvdEval hNeA (β := 1) (χ := fun _ => u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)
/-- 证明半径的比较关系。 -/ theorem distBound_135 (hN : Function.Injective N) (u u' : Fin k → S.TorH) (s₁ s₂ : unifOnA) : ∀ᶠ p in R.filterPrimes,
    dist (powLeDist N u s₁ s₂ p) (powLeDist N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧ RMA.radius (powLeDist N u s₁ s₂ p) ≤ ∑ v, RMA.radius (u v p) :=
  (injectiveGtZMod_2 R hN).mono fun p hp =>
    distBd22 p.2 (injGtMod.comp hp) (fun v => u v p) (fun v => u' v p) (oneCl (val5 s₁ s₂ p))
/-- 改写后证明半径的比较关系。 -/ theorem univBd2 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.filterPrimes,
    RMA.radius (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) ≤ k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [distBound_135 S hN (fun v => updateZMod_2 S E α γ w (N v)) 0 s₁ s₂, S.lam3,
    eventually_all.2 fun v => (updateGt_5 hE hNeA (N v)).1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1] with p evalBd zeta node point
  refine evalBd.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 zeta (node v) point w, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
/-- 改写后证明半径的比较关系。 -/ theorem updateZModBound (hn : 0 < R.n) (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes, k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) ^ 2 -
        (eNNRealLeMetric R.n (S.mvPolynomialIff p.1) (fun j => w (α, j)) - eNNRealLeMetric R.n (S.mvPolynomialIff p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      RMA.cPair (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [S.rangeAux_3 α γ w k ε hNeA hw hε, S.lam3, hE.1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1,
    injectiveGtZMod_2 R hN, zNeZero3 h₂ unit, R.filterPrimes_2 s₂ h₂ unit] with p c2 zeta valE2 point inj ne oneDivisibility
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 oneDivisibility).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (val5 s₁ s₂ p) valE2
    (by simpa only [zMod37 hn] using inj) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ ne])
  simp only [zMod37 hn] at bound
  rwa [sqEqNonnegEq2 zeta point valE2 w]
end APF.Ultralimits.PrimesMass
end
end

section -- P.M14570
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section FilterPrimesPrimes
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
omit [NeZero q] [NeZero q'] in
/-- 逐点验证与模整数环有关的存在性结论。 -/ theorem zModEqE {s : Sc} (B : Box q q') {E₀ : MSS → ZMod m} (h₀ : FilterPrimesPrimes s E₀ (lieLeNorm B.Y)) :
    ∃ E : MSS → ZMod m, FilterPrimesPrimes s E (lieLeNorm B.Y) ∧ Indep B.X (pairV B.Y E) ∧ ∀ v, moveVar (B.g v) E = E := by
  classical
  have locA4 : Loc B.Y := ⟨_, dependsCoord _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProb]⟩
  obtain ⟨E, U, hd, hE, -, opTgt, evenFm⟩ := disjointBd (V := sm2 m (lieLeNorm B.Y))
    (locA4.rootConjecture fun _ _ e => by simp only [sm2, lieLeNorm, e]) h₀.1 unit B.I
  have hAdjoinEq : DetBy E (pairV B.Y (smSz U)) := fun _ _ e => evenFm _ _ <| by
    simp only [pairV, sm2, lieLeNorm, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, opTgt.trans h₀.2⟩, ?_, fun v => locEqZ hAdjoinEq (funext fun ω => Prod.ext
    (congrFun (B.mvPolynomialInl_2 v) ω) (congrFun (Renaming.zId2 (B.suppAlg v) hd (dependsSz U)) ω))⟩
  refine (indepA (Z' := pairV B.Y (smSz U)) (I' := insert (coordIdx q' B.natural2) U) (dependsCoord _ _)
    (fun ω ω' h => Prod.ext (dependsCoord _ _ fun n hn => h n ?_) (dependsSz U fun n hn => h n ?_)) ?_).mono
    smInjSm (zAux smInj hAdjoinEq)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩
/-- 逐步推得 eventProb A ≤ eventProb B + eventProb C。 -/ theorem addBd5 {A B C : MSS → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : eventProb A ≤ eventProb B + eventProb C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)
omit [NeZero m] in
/-- 用反证法证明模整数环的比较关系。 -/ theorem zModLeSubmod_5 {X : MSS → ZMod q} {Y : MSS → ZMod q'} {E : MSS → ZMod m} (hX : LocU X) (hi : Indep X Y) (v : ℕ) :
    eventProb (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω).val : ZMod m)) ≤
      eventProb (fun ω => E ω ≠ sm2 m (lieLeNorm Y) ω) + v * q' / q := by
  have wrap := smLePow (V := fun ω => v * lieLeNorm Y ω) (m := v * q') hX
    (hi.mono smInjSm fun _ _ e => by simp only [lieLeNorm, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [lieLeNorm, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (addBd5 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [lieLeNorm, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, sm2, lieLeNorm, Int.cast_natCast, cast])
end FilterPrimesPrimes
/-- 利用单调性证明与模整数环有关的存在性结论。 -/ theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logLeRk2 n C₀ (k + 1)) (s.logLeRk2 n C₀ k), ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm B.Y) ∧
      Indep B.X (pairV B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmodZMod C₀ + 1,
      eventProb (fun ω => rkBd p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ rkBd p.1 n (mvPPoly2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), MatPosBits.hat, addLePow_8 n h₀, cBd 2] with s mulEqCard hat wrap hJA p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))
  obtain ⟨E₀, dist12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBddDeg2, inlA2⟩ := zModEqE B dist12
  refine ⟨E, hE, hBddDeg2, inlA2, fun v hvAux => (zModLeSubmod_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
/-- 利用单调性证明 dist (T.q j L) (T.q j L') ≤ 1。 -/ theorem distBound_63 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [nLeLam 2, logBound_50 n C₀, lamBound_16, cLeLam 8, cBd 2] with s binBd log ⟨_, hi⟩ hl hJA p W _
    T j hj L L' hL hL' h
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have opTgt := distLeBinEnt (T.hLt2 j hj).eqv (valIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulReal
  have dimA := binBd _ _ (by positivity) le_rfl (log p)
  have small : s.tiA 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at opTgt
  refine opTgt.trans (le_trans ?_ (dimA.trans small))
  gcongr
  nlinarith
/-- 以 s.tiA 17 为上界。 -/ theorem distBound_64 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, LocU (pairV E₁ E₂) →
    dist (poly2 T j E₁ E₂ c) ((poly2 T j E₁ E₂ c).truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 17, lamBound_16, lamBd2, evalEqDep (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (poly2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valNN _) (by linarith)
    linarith [spanLeCard (T.q j (isHomMap E₁ E₂ c)) (hiN s.srMem s.lam • T.G j E₂), val3 (hiN s.srMem s.lam) (T.G j E₂), T.hLamBd j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lam12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
/-- 给出 hiN s.srMem s.lam * dist x (x.truncate a) 的上界。 -/
theorem lamBound_24 : ∀ᶠ s : Sc in subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.srMem s.lam * dist x (x.truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 19, lamBd4 2 1 17, lamBound_16, lamBd2] with s clip tiA ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have opTgt := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi opTgt dist_nonneg (by linarith)).trans (by simpa using tiA)
/-- 利用单调性证明 ℝ, (∀ σ, 0 ≤ err σ) 等条件。 -/
theorem differentialEqEval {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {n : ℕ} {lam η : ℝ} (S : DenseD sm29 n lam η)
    (L : SubHom S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → MixRen) {w : S.W.M.F} (hw : StepH w R) {subringAux_19 : sm29.M.F} (hz : StepStep subringAux_19 ϑ (r * ϑ))
    {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) ≤
        √(err σ) + dist subringAux_19 (S.evalEqZero2 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := submonoidEndAckMembership sm29.M sm29.mass
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have cellA : ∀ i, StepStep (g i • subringAux_19) ϑ (r * ϑ) := fun i => (stepH3 (g i)).2 hz
  have range : ∀ i, StepH (g i • w) R := fun i => (stepH3 (δ := 0) (g i)).1 hw
  have range' : ∀ i, StepH (S.evalEqZero2 (g i • w)) (r * ϑ) := fun i => StepH.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ fun i => (cellA i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := distLeErr sm29.mass L' hValuePos_4 hν hπ cellA h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have evalBd : dist ξ₁ ξ₂ ≤ dist subringAux_19 (S.evalEqZero2 w) := (h₁.evalBd h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.appTopEq, dist_smul]
  have compare : dist (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₂) ≤ 9 * √r * ϑ :=
    appStepCond S.W.mass sm29.mass S.φ S.logAbs L L' hValuePos_4 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₁)
    (L'.evalEq_14 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.distBound_40 0 ξ₁ ξ₂]
end APF.ResGeo.InjNat
end
end

section -- P.M01214
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.AbsCast.srA]
open RMA
section FilterPrimesPrimes
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end FilterPrimesPrimes
/-- 利用单调性证明与模整数环有关的存在性结论。 -/ theorem Arithmetic.AbsCast.zModLeFinrankBound_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logLeRk2 n C₀ (k + 1)) (s.logLeRk2 n C₀ k), ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm B.Y) ∧
      Indep B.X (pairV B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmodZMod C₀ + 1,
      eventProb (fun ω => rkBd p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ rkBd p.1 n (mvPPoly2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [Arithmetic.AbsCast.arSubIff n (C₀ := C₀) (by omega), Arithmetic.AbsCast.arSubIff6, Arithmetic.AbsCast.addLePow_8 n h₀,
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s mulEqCard hat wrap hJA p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))
  obtain ⟨E₀, dist12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBddDeg2, inlA2⟩ := zModEqE B dist12
  refine ⟨E, hE, hBddDeg2, inlA2, fun v hvAux => (zModLeSubmod_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
/-- 利用单调性证明 dist (T.q j L) (T.q j L') ≤ 1。 -/ theorem Arithmetic.AbsCast.distBound_63 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [Arithmetic.AbsCast.nLeLam 2 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.logBound_50 n C₀,
    Arithmetic.AbsCast.lamBound_16, Arithmetic.AbsCast.cLeLam 8 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s binBd log ⟨_, hi⟩ hl hJA p W _
    T j hj L L' hL hL' h
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have opTgt := distLeBinEnt (T.hLt2 j hj).eqv (valIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulReal
  have dimA := binBd _ _ (by positivity) le_rfl (log p)
  have small : s.tiA 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at opTgt
  refine opTgt.trans (le_trans ?_ (dimA.trans small))
  gcongr
  nlinarith
/-- 以 s.tiA 17 为上界。 -/ theorem Arithmetic.AbsCast.distBound_64 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, LocU (pairV E₁ E₂) →
    dist (poly2 T j E₁ E₂ c) ((poly2 T j E₁ E₂ c).truncate a) ≤ s.tiA 17 := by
  filter_upwards [Arithmetic.AbsCast.distBd23 17 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.lamBound_16, Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalEqDep (1600 * (n + 1)) (Arithmetic.AbsCast.addLeSubring_10 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (poly2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valNN _) (by linarith)
    linarith [spanLeCard (T.q j (isHomMap E₁ E₂ c)) (hiN s.srMem s.lam • T.G j E₂), val3 (hiN s.srMem s.lam) (T.G j E₂), T.hLamBd j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lam12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
/-- 给出 hiN s.srMem s.lam * dist x (x.truncate a) 的上界。 -/
theorem Arithmetic.AbsCast.lamBound_24 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.srMem s.lam * dist x (x.truncate a) ≤ s.tiA 17 := by
  filter_upwards [Arithmetic.AbsCast.distBd23 19 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd4 2 1 17 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.lamBd2] with s clip tiA ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have opTgt := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi opTgt dist_nonneg (by linarith)).trans (by simpa using tiA)
end
end
end

section -- P.M71392
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.Reg.srA]
open RMA
/-- 逐步推得 winMass (Arithmetic.Reg.srMem s) ≤ 1 / 100 等条件。 -/
theorem Arithmetic.Reg.lamBound_16 : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, winMass (Arithmetic.Reg.srMem s) ≤ 1 / 100 ∧ (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [Arithmetic.Reg.evalEqDep 10 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cLeLam 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (Arithmetic.Reg.srMem s) := sq_nonneg _
  have h₁ : (Arithmetic.Reg.srMem s) ≤ 1 / 100 :=
    calc (Arithmetic.Reg.srMem s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(expBd2 h₀ (by linarith)).trans h₁, ?_⟩
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  nlinarith
/-- 清除分母后证明模整数环的等式。 -/ theorem Arithmetic.Reg.subIffAlgClosure {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ p : sm12 C₀ s.J,
    UnivFilterH (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.boxSubmodZMod C₀)) s.J⁻¹ := by
  filter_upwards [Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with s hJA p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.boxSubmodZMod C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) + (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast univLeAdd_3 _ _ _ c) card
/-- 给出 100 * Real.log (s.logLeRk2 n C₀ k') 的上界。 -/ theorem Arithmetic.Reg.logBound_57 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ k' ≤ k,
    100 * Real.log (s.logLeRk2 n C₀ k') ≤ (Arithmetic.Reg.sumEv s) ^ 3 := by
  filter_upwards [Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.evalEqDep (100 * (k * ((n + 4) * C₀ + 21) + 2)) (Arithmetic.Reg.addLeSubring_11 n C₀ hm),
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 hJA k' hk
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have oneLeLog_6 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.logLeRk2 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (Arithmetic.Reg.sumEv s) :=
    calc Real.log (s.logLeRk2 n C₀ k') ≤ Real.log (3 * (s.algMap n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.logLeRk2]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.logSubIff n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.logSubIff]
      _ ≤ 2 * (Arithmetic.Reg.sumEv s) + k * (((n + 4) * C₀ + 21) * (Arithmetic.Reg.sumEv s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (Arithmetic.Reg.sumEv s) := by linarith
    _ ≤ (Arithmetic.Reg.sumEv s) * (Arithmetic.Reg.sumEv s) := by gcongr
    _ ≤ (Arithmetic.Reg.sumEv s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
/-- 利用单调性证明 Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J。 -/ theorem Arithmetic.Reg.logBound_50 (n C₀ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ p : sm12 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [Arithmetic.Reg.logLeAr, Arithmetic.Reg.evalE9 (n * (C₀ + 1)) 1 (Arithmetic.Reg.addLeSr2 n C₀) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd2] with s hLog9 hl ⟨ht, _, hJA⟩ p
  have hEqAux_41 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (Arithmetic.Reg.sumEv s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (Arithmetic.Reg.sumEv s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left hLog9 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (Arithmetic.Reg.sumEv s)) := by gcongr
    _ ≤ s.J := by linarith
/-- 以 s.J⁻¹ ^ 4 为上界。 -/ theorem Arithmetic.Reg.addLePow_8 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ k,
    ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega), Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s ⟨_, _, hb⟩ hJA k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJA
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.boxSubmodZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have facBd : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.algMap n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.logLeRk2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.algMap n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.algMap n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
/-- 逐步推得 (s.polyMvP 16 : ℝ) = s.tiA 16 等条件。 -/
theorem Arithmetic.Reg.powLeMul_2 : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, (s.polyMvP 16 : ℝ) = s.tiA 16 ∧ s.tiA 16 * s.lam ^ 4 ≤ 1 ∧ s.tiA 16 ≤ 1 ∧ s.tiA 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.tiA 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.tiA 16 ≤ 1 / 2 := by
  filter_upwards [Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 80 60 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd4 324 4 11 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.lamBd4 2 0 16 (Arithmetic.Reg.xLeSr (by norm_num))] with s hl hJA h₁ h₂
  have pos : 0 < s.lam := by linarith
  have hLtOfLtOfLeEq_17 : 0 < s.J := lt_of_lt_of_le (by positivity) hJA
  have hUnfold5 : ∀ c, 0 < s.tiA c := fun c => by unfold Sc.tiA; positivity
  have ti₁ : ∀ c, s.tiA c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.tiA 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (hUnfold5 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.tiA, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    rw [← div_eq_mul_inv, div_le_one hLtOfLtOfLeEq_17]
    calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.cast_nonneg steps _) (by norm_num)
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ _ := hJA
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (hUnfold5 16).le]
/-- 以 (Arithmetic.Reg.erA s) a * s.lam 为上界。 -/ theorem Arithmetic.Reg.lamBound_23 (a : ℕ)
    (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.Reg.srA.al) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, 3 + 20 * √(2 * (Arithmetic.Reg.sumEv s) ^ 2 * s.lam + 1) ≤ (Arithmetic.Reg.erA s) a * s.lam := by
  filter_upwards [Arithmetic.Reg.evalE9 (43 ^ 2) (2 * (a + 1)) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd2] with s h ⟨ht, hl, _⟩
  clear hAddLeArith_2
  have root : 43 * (Arithmetic.Reg.sumEv s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (Arithmetic.Reg.sumEv s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((Arithmetic.Reg.sumEv s) * √s.lam) ^ 2 = (Arithmetic.Reg.sumEv s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (Arithmetic.Reg.sumEv s) ^ 2 * s.lam + 1) ≤ 2 * ((Arithmetic.Reg.sumEv s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Arithmetic.Reg.erA, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (Arithmetic.Reg.sumEv s) ^ a * (43 * ((Arithmetic.Reg.sumEv s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (Arithmetic.Reg.sumEv s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end
end
end

section -- P.M54125
noncomputable section
namespace Arithmetic.modularCard
/-- 以 T * (40 * (s + 1) * w - (2 * s + 1)) * N 为上界。 -/
theorem orthonormalEqNorm {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hMulMemAdjoin : s ≤ s * w := le_mul_of_one_le_right hs hw
  have hLNonneg : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hLNonneg)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have h6Aux : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have hdT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) hdT
  have h8Aux := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith
/-- 以 G * N 为上界。 -/ theorem addLeMul_29 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hsMem : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hAlgebraMapEqBy_4 : 0 ≤ d * κ := by positivity
  have hMap_15 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have h6Aux := mul_le_mul_of_nonneg_left h5 hAlgebraMapEqBy_4
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h8Aux := mul_le_mul_of_nonneg_left h7 h0
  have h9Aux := mul_le_mul_of_nonneg_left hMap_15 h0
  have h10Aux := mul_nonneg h0 hS0
  nlinarith
/-- 以 sgEquiv d κ (j + 1) 为上界。 -/
theorem rangeLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, sgEquiv d κ (i + 1) ≤ sgEquiv d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : sgEquiv d κ (j + 1 + 1) = 8 * d * sgEquiv d κ (j + 1) := by unfold sgEquiv; ring
    have := Nat.le_mul_of_pos_left (sgEquiv d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith
/-- 借助整数运算证明 sgEquiv d κ i ≤ sgEquiv d κ j。 -/ theorem subgroupEquivBound {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : sgEquiv d κ i ≤ sgEquiv d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)
/-- 借助整数运算证明 8 * d * (κ + 1) ≤ sgEquiv d κ (j + 1)。 -/ theorem addLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ sgEquiv d κ (j + 1) := by
  have := subgroupEquivBound hd κ (show 1 ≤ j + 1 by omega)
  rwa [sgEquiv, pow_one] at this
/-- 用多项式估计证明 6 * r ^ 4 ≤ powEqMul d r s l m κ 等条件。 -/ theorem powLeAdd_13 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ powEqMul d r s l m κ ∧ 50 * d ≤ powEqMul d r s l m κ ∧ ∀ j < d + 1, germFilter d s l m κ j ≤ powEqMul d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := by unfold sm26; positivity
  have h2 : 100 * d * r ^ 4 ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (subgroupEquivBound hd κ hj.le)
/-- 求出 gam d r s l m κ (fun x => ω x / J) j 的等价表达式。 -/ theorem gamEq_36 (d r s l m κ : ℕ) (ω : LtA r → ℝ) {J : ℝ} (hJA : 0 < J) (j : ℕ) :
    gam d r s l m κ (fun x => ω x / J) j = gam d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [gam]; ring
  | succ j => simp only [gam, max_div_div_right hJA.le]; ring
/-- 逐步推得 gam d r s l m κ ω j 非负。 -/ theorem gamNonneg_2 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : LtA r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ gam d r s l m κ ω j := by
  have h1 := h LtA.aevalEqCoeff
  have h2 := h LtA.b0A
  have h3 := h LtA.coeffGt
  have h4 := h LtA.equivPerm_2
  have h5 := h LtA.c
  have h6Aux := h LtA.m
  have h7 : 0 ≤ max (ω LtA.a) (max (ω LtA.b) (ω LtA.c)) := (h LtA.a).trans (le_max_left _ _)
  have h8Aux : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [gam]; positivity
  | succ j => simp only [gam]; positivity
/-- 用多项式估计证明 8 * d ≤ lamEqMatrix d t。 -/ theorem mulBoundAux_88 (d t : ℕ) : 8 * d ≤ lamEqMatrix d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold lamEqMatrix
  nlinarith [Nat.zero_le (t * 2 ^ d)]
/-- 借助整数运算证明 2 * s + 1 ≤ lamE s d t。 -/ theorem addLeLamEq (s d t : ℕ) : 2 * s + 1 ≤ lamE s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold lamE
  rw [mul_assoc]
  omega
end Arithmetic.modularCard
end
end

section -- P.M59609
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 改写后证明左端表达式等于 (ζ x).coeff 0 ^ p ^ m。 -/ theorem coeffEq_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
/-- 改写后证明 (a i).coeff 0 非零。 -/ theorem wittConstantCoeff_ne_zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)
variable {F : Type} [Field F] [NumberField F]
/-- 清除分母后证明矩阵的比较关系。 -/ theorem RelAevalAllRelData.completionE {s m κ d t : ℕ} {h o : ℝ} {z : LtA (lamEqMatrix d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : RelAevalAllRelData d (lamEqMatrix d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : lamEqMatrix d t * o ≤ h) (j : ℕ) :
    gam d (lamEqMatrix d t) s (lamE s d t) m κ (fun x => varLocalHeight (z x)) j + h ≤
      germFilter d s (lamE s d t) m κ j * intHt (Algebra.norm ℤ (z (mvPIffVal (lamEqMatrix d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have erA : (lamEqMatrix d t : ℝ) = 22 * w := by rw [hw, lamEqMatrix]; push_cast; ring
    have el : (lamE s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, lamE]; push_cast; ring
    have hPowEqDivDiv : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have submoduleGt_4 : h = 22 * w * y := by rw [hy]; field_simp
    have hPrimrecSuccEqZero_6 : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← erA]
      exact hr
    have hy0 : 0 ≤ y := ho.trans hPrimrecSuccEqZero_6
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.facBd LtA.aevalEqCoeff (by simp)
    have h2 := fd.facBd LtA.b0A (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [erA, ← hy] at h3 h4
    have e6 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [erA, hPowEqDivDiv, e6] at h5
    have hT : (1 : ℝ) ≤ sm26 m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold sm26; positivity))
    have := orthonormalEqNorm (S := varLocalHeight (z LtA.aevalEqCoeff) + varLocalHeight (z LtA.b0A)) (a := varLocalHeight (z LtA.coeffGt) + varLocalHeight (z LtA.equivPerm_2))
      (N := intHt (Algebra.norm ℤ (z LtA.maxLeRange))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [gam, germFilter, mvPIffVal]
    rw [Nat.cast_mul, Nat.cast_sub (addLeLamEq s d t), erA, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.facBd LtA.a (by simp)
    have h2 := fd.facBd LtA.b (by simp)
    have h3 := fd.facBd LtA.c (by simp)
    have h4 : (8 * d : ℝ) ≤ lamEqMatrix d t := by exact_mod_cast mulBoundAux_88 d t
    have := addLeMul_29 (κ := κ) (G := sgEquiv d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (sgEquiv d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast addLeSubgroupEquiv hd κ j) (by exact_mod_cast rangeLeSubgroupEquiv hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.notBallCountable
    simp only [gam, germFilter, mvPIffVal]
    rw [Finset.sum_range_succ]
    exact this
/-- 用反证法证明条件 MaxCandidateOrderCond。 -/ theorem liE : MaxCandidateOrderCond := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ finiteDimensionalAux_43 x h0 h1
  -- 假设相反的条件 hcon，以下推出矛盾。
  by_contra hcon
  have hL := oneBound_5 F
  have hN := abcStatementNonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := unfoldLe d t
  have hr' : (2 : ℝ) ≤ lamEqMatrix d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x +
      (lamEqMatrix d t * (cF d (lamEqMatrix d t) * logDiscr F) + J₀ * logDiscr F + Q * logDiscr F + logDiscr F) < AbcStatement.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [matrixAux_63, logDiscr]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (lamEqMatrix d t) * logDiscr F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have hONonneg_2 : 0 ≤ o := by rw [ho]; positivity
  have hMulEqLeMulOfOneLeRight_2 : (J₀ : ℝ) ≤ J₀ * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hLogLeJ : (Q : ℝ) ≤ Q * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hJ0Aux : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ lamEqMatrix d t * o := mul_le_mul_of_nonneg_right hr' hONonneg_2
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x := by positivity
  have hδ : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 2)) * AbcStatement.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (lamEqMatrix d t) finiteDimensionalAux_43 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hh1Impl : 1 ≤ h := by linarith
  have hDenLeH : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, hJA⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have hJpImpl : 0 < J := by linarith
  obtain ⟨k1A, k2A, k3⟩ := powLeAdd_13 s (lamE s d t) m κ hd hr
  have mat41 : (50 * d : ℝ) ≤ powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ := by exact_mod_cast k2A
  have mvPowerSeriesConstantCoeff_5 : ∀ y, 0 ≤ varLocalHeight (z y) / J := fun y => div_nonneg (valueNonneg_7 _) hJpImpl.le
  have normLeHouse : ∀ y, intHt (Algebra.norm ℤ (z y)) ≤ d * varLocalHeight (z y) := fun y => finiteDimensionalAux_43 ▸ normLeFinrank (z y)
  have notBallCountable : intHt (Algebra.norm ℤ (z LtA.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show varLocalHeight (z LtA.c) ≤ 2 * h by linarith [fd.facBd LtA.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [normLeHouse LtA.c]
  have nm : intHt (Algebra.norm ℤ (z LtA.m)) ≤ d * h := (normLeHouse LtA.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hkill⟩ := hO F finiteDimensionalAux_43 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (lamEqMatrix d t) i)) (mvPIffVal _) (germFilter d s (lamE s d t) m κ)
    (fun y => varLocalHeight (z y) / J) (gam d (lamEqMatrix d t) s (lamE s d t) m κ fun y => varLocalHeight (z y) / J)
    (Algebra.norm ℤ (z LtA.c) * Algebra.norm ℤ (z LtA.m)) (by linarith) (by change Q * logDiscr F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ hJpImpl.ne').ge, by
      rw [div_le_iff₀ hJpImpl]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((relAux_5 hr i).1.trans k1A), fun a => by
      have := mul_le_mul_of_nonneg_left (logHeightEqLog_2 (F := F) ((relAux_5 hr i).2 a)) hAevalGtElim
      rw [coeff_map, eq_intCast]
      change Q * varLocalHeight _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨k3 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [mvPIffVal]; linarith
      | succ j => simp only [mvPIffVal]; linarith, gamNonneg_2 hd _ _ _ _ _ mvPowerSeriesConstantCoeff_5 j, by
      have h2 := fd.completionE (s := s) (m := m) (κ := κ) hd hONonneg_2 (by linarith) j
      have h3 : 1 / (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) hJpImpl]
        nlinarith
      rw [gamEq_36 _ _ _ _ _ _ _ hJpImpl, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hJpImpl.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((arithmeticBound _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (lamE s d t) m κ d (lamEqMatrix d t) _ hc hd hr (addLeLamEq s d t) le_rfl p hkp _ mvPowerSeriesConstantCoeff_5
  have evalEqMatrix_5 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (LtA (lamEqMatrix d t)) ℤ), eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => aevalId p (fun _ : LtA (lamEqMatrix d t) × Fin d => m + 1) (ResGeo.PFC p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => aevalId p (fun _ : LtA (lamEqMatrix d t) × Fin d => m + 1) (ResGeo.PFC p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [evalEqMatrix_5] at hkill
  have hz := hkill _ hmem
  have submodAux_54 := wittConstantCoeff_ne_zero (hσ (z LtA.c)) fun hdvd => hPDvdM (hdvd.mul_right _)
  have mulNotMemNonunits := wittConstantCoeff_ne_zero (hσ (z LtA.m)) fun hdvd => hPDvdM (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, coeffEq_8] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (submodAux_54 i)))
    (pow_ne_zero _ (pow_ne_zero _ (mulNotMemNonunits i)))) hz
end Arithmetic.modularCard
end
end

section -- P.M63488
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 要求 r ^ 2 < powEqMul d r s l m κ 等条件。 -/ def SubmodUnivCond_2 : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < powEqMul d r s l m κ ∧ κ < powEqMul d r s l m κ ∧ submodUniv_3 r s l m ≤ powEqMul d r s l m κ
/-- 要求左端元素属于 submodAux_76 p (APF.ResGeo.PFC p) r m k。 -/ def PrimeCharPCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  grpOver p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (map (Int.castRingHom _) (rel r j)) ∈ submodAux_76 p (APF.ResGeo.PFC p) r m k
/-- 规定线性映射所需满足的全称条件。 -/ def PrimeSubmodCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (submodAux_76 p (APF.ResGeo.PFC p) r m k).map (boxAux_3 p (APF.ResGeo.PFC p) d r m i).toLinearMap ≤ submodAux_128 p (APF.ResGeo.PFC p) d r m k ∧
    (∀ f : MvPolynomial (LtA r) (APF.ResGeo.PFC p), boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ f) =
      grpOver p (arithmeticAux_59 d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : LtA r → ℝ) (x : ℝ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), Q ∈ smDep p (arithmeticAux_2 r m) _ τ x →
      boxAux_3 p _ d r m i Q ∈ smDep p (arithmeticAux_59 d r m) _ (fun y => τ y.1) x
/-- 用存在条件刻画与乘方有关的性质。 -/ def PrimeSubfieldCond_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → P ∈ sm14 p (APF.ResGeo.PFC p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m), ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P =
      (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff}) ((sm26 m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.b0A}) ((sm26 m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.coeffGt}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.equivPerm_2}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0
/-- 规定子模所需满足的全称条件。 -/ def PrimeSubfieldCond_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1)))
  (Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → submodUniv_3 r s l m ≤ k →
  P ∈ sm14 p (APF.ResGeo.PFC p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P =
      (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt →
  Pt ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ (sm26 m * (l - (2 * s + 1)))} ⊔
    submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m)
/-- 规定多元多项式所需满足的全称条件。 -/ def PrResolution : Prop := SubmodUnivCond_2 → PrimeCharPCond_15 → PrimeSubmodCond_2 → PrimeSubfieldCond_19 → PrimeSubfieldCond_24 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k → ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  grpOver p _ (APF.ResGeo.PFC p) h ∈ sm123 p (APF.ResGeo.PFC p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ → ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) →
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ 0) ∈
    (submodAux_180 p (APF.ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k) * smDep p (arithmeticAux_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ)
/-- 要求存在满足总次数条件的 Q₁、Q₂、Q₃、Q₄。 -/ def MvPolyIsHomogCond_16 : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ → ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (LtA r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧ X (LtA.c, i) ^ δ * X (LtA.m, i) ^ G =
      mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ + mvPolyAux_297 K d r 4 i * Q₃ + mvPolyAux_297 K d r 5 i * Q₄
/-- 规定子模所需满足的全称条件。 -/ def PrimeMvPolyCond_41 : Prop := PrimeCharPCond_15 → PrimeSubmodCond_2 → MvPolyIsHomogCond_16 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k → ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ (j + 1)) ∈
    (Submodule.span (APF.ResGeo.PFC p) {(∏ i, grpOver p (arithmeticAux_59 d r m) _ (X (LtA.c, i))) ^ sgEquiv d κ (j + 1)} ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k ⊔
      Submodule.span (APF.ResGeo.PFC p) {grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j)}) *
    smDep p (arithmeticAux_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ)
/-- 规定多元多项式所需满足的全称条件。 -/ def PrimeMvPolyCond_48 : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ → ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j) ∈ smDep p (arithmeticAux_59 d r m) _ 1 (powEqMul d r s l m κ : ℝ) ∧
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j) ∈ smDep p (arithmeticAux_59 d r m) _ (fun x => τ x.1) (gam d r s l m κ τ j)
/-- 规定子模所需满足的全称条件。 -/ def PrimeSubfieldCond_28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k kkA : ℕ) (τ : LtA r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → psIdl (APF.ResGeo.PFC p) (arithmeticAux_59 d r m)), 1 ≤ d → 2 * kkA ≤ k →
  F 0 ∈ (submodAux_180 p (APF.ResGeo.PFC p) d r m k τ γ g 1 ⊔ submodAux_128 p (APF.ResGeo.PFC p) d r m k) * smDep p (arithmeticAux_59 d r m) _ 1 (kkA : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (APF.ResGeo.PFC p) {(∏ i, grpOver p (arithmeticAux_59 d r m) _ (X (LtA.c, i))) ^ g (j + 1)} ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k ⊔ Submodule.span (APF.ResGeo.PFC p) {F j}) * smDep p (arithmeticAux_59 d r m) _ 1 (kkA : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ smDep p (arithmeticAux_59 d r m) _ 1 (k : ℝ) ∧ F j ∈ smDep p (arithmeticAux_59 d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ submodAux_180 p (APF.ResGeo.PFC p) d r m k τ γ g (d + 1)
/-- 规定 mvPolyAux_43 K d r h κ δ d 的等价表达式。 -/ def MvPolyMvPolyCond : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  mvPolyAux_43 K d r h κ δ d = ∏ i, X (LtA.c, i) ^ univErase_4 d κ δ i * X (LtA.m, i) ^ arithmeticAux_115 d κ i
end Arithmetic.A
end
end

section -- P.M40448
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
namespace MemComplMemFinsetProdTheory
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 求出 idlEqP p ω a 的等价表达式。 -/ theorem supportEq_5 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
/-- 逐步推得 Q ∈ smDep p dep K ω y。 -/ theorem qMemDep {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) : Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 化简后得到 (1 : psIdl K dep) ∈ smDep p dep K ω 0。 -/ theorem depMembership_2 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
/-- 给出 smDep p dep K ω x * smDep p dep K ω y 的上界。 -/ theorem depBound_8 (x y : ℝ) : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulDep ha hb
/-- 证明 x ∈ M' * N'。 -/ theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' := Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx
/-- 证明 smDep p dep K ω x ≤ smDep p dep K ω y。 -/ theorem depBound {x y : ℝ} (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y := fun _ hQ => qMemDep hQ h
/-- 改写后证明 P * Q ∈ M * smDep p dep K ω (x + y)。 -/ theorem mulMemDep_10 (M : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ M * smDep p dep K ω x) (hQ : Q ∈ smDep p dep K ω y) : P * Q ∈ M * smDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * smDep p dep K ω x * smDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1
/-- 改写后证明 P * Q ∈ M * smDep p dep K ω (y + x)。 -/ theorem mulMemDep_7 (M : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ smDep p dep K ω x) (hQ : Q ∈ M * smDep p dep K ω y) : P * Q ∈ M * smDep p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mulMemDep_10 M hQ hP
/-- 改写后证明 P * Q ∈ (A * B) * smDep p dep K ω (x + y)。 -/ theorem mulMemDep_8 (A B : Submodule K (psIdl K dep)) {x y : ℝ} {P Q : psIdl K dep}
    (hP : P ∈ A * smDep p dep K ω x) (hQ : Q ∈ B * smDep p dep K ω y) : P * Q ∈ (A * B) * smDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * smDep p dep K ω x * (B * smDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1
/-- 证明 P ∈ M * smDep p dep K ω y。 -/ theorem pMemDep (M : Submodule K (psIdl K dep)) {x y : ℝ} {P : psIdl K dep} (hP : P ∈ M * smDep p dep K ω x) (h : x ≤ y) :
    P ∈ M * smDep p dep K ω y := xMemMul le_rfl (depBound h) hP
/-- 化简后得到 P ∈ M * smDep p dep K ω 0。 -/ theorem pMemSubmodDep_5 (M : Submodule K (psIdl K dep)) {P : psIdl K dep} (hP : P ∈ M) : P ∈ M * smDep p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (depMembership_2 (p := p) (ω := ω))
/-- 用归纳法证明左端元素属于 smDep p dep K ω (∑ i ∈ S, c i)。 -/ theorem prodMemDep {α : Type} (S : Finset α) (f : α → psIdl K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ smDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ smDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulDep (h j (Finset.mem_insert_self _ _)) (ih fun i mvPolyAux_63 => h i (Finset.mem_insert_of_mem mvPolyAux_63))
end gen
section aevalEq_36
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 用归纳法证明基数的比较关系。 -/ theorem depMembership_23 {α : Type} [DecidableEq α] (M : Submodule K (psIdl K dep)) (A : α → Submodule K (psIdl K dep))
    (y : α → psIdl K dep) {a b c e β : ℝ} (hAddBd15 : e + a ≤ β) (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β)
    (hA : ∀ i, A i ≤ smDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * smDep p dep K ω a ⊔ M * smDep p dep K ω b) (hc : ∀ i, y i ∈ smDep p dep K ω c)
    (S : Finset α) : (∏ i ∈ S, A i ≤ smDep p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * smDep p dep K ω (S.card * a) ⊔ M * smDep p dep K ω (S.card * β) := by
  -- 对 S 作归纳，分别处理初始情形与归纳步骤。
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact depMembership_2
    · have h1 : (1 : psIdl K dep) ∈ (1 : Submodule K (psIdl K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨hIhy, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => qMemDep (mulDep (hA j hx) (hIhy hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2Aux, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1A, hy1, y2, hy2, hyyAux⟩ := Submodule.mem_sup.1 (hy j)
    have hDepEq_7 : x1 ∈ smDep p dep K ω (S.card * e + S.card * a) := Submodule.mul_le.2 (fun u hu v hvAux => mulDep (hIhy hu) hvAux) hx1
    have e1 : y j * (x1 + x2Aux) = y1A * x1 + y2 * x1 + y j * x2Aux := by rw [← hyyAux]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact pMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact pMemDep _ (mulMemDep_10 M hy2 hDepEq_7) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBd15 hn])
    · exact pMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)
/-- 求出 aeval U (monomial s c) 的等价表达式。 -/ theorem aevalEqPow_4 (U : Fin 2 → psIdl K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]
/-- 借助整数运算证明 s 0 + s 1 ≤ δ。 -/ theorem addBound_46 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega
/-- 用多项式估计证明 aeval U h ∈ smDep p dep K ω (δ * e)。 -/ theorem aevalMemDep {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → psIdl K dep) (hU : ∀ i, U i ∈ smDep p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) : aeval U h ∈ smDep p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4]
  refine Submodule.smul_mem _ _ (qMemDep (mulDep (powDep (hU 0) _) (powDep (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]
/-- 用多项式估计证明左端元素属于 M * smDep p dep K ω (n * e)。 -/ theorem powMemDep_3 (M : Submodule K (psIdl K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : psIdl K dep}
    (hu : u ∈ smDep p dep K ω e) (hu' : u' ∈ smDep p dep K ω e) (hd : u - u' ∈ M * smDep p dep K ω 0) (n : ℕ) : u ^ n - u' ^ n ∈ M * smDep p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ smDep p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i mvPolyAux_63 => qMemDep (mulDep (powDep hu i) (powDep hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 mvPolyAux_63
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using mulMemDep_10 M hd hs
/-- 用多项式估计证明左端元素属于 M * smDep p dep K ω (δ * e)。 -/ theorem aevalMemDep_2 (M : Submodule K (psIdl K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → psIdl K dep)
    (hU : ∀ i, U i ∈ smDep p dep K ω e) (hU' : ∀ i, U' i ∈ smDep p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * smDep p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * smDep p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4, aevalEqPow_4, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 = (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  refine add_mem (pMemDep M (mulMemDep_10 M (powMemDep_3 M he (hU 0) (hU' 0) (hd 0) _) (powDep (hU 1) _)) ?_)
    (pMemDep M (mulMemDep_7 M (powDep (hU' 0) _) (powMemDep_3 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
end aevalEq_36
section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 证明 grpOver p dep K f ∈ smDep p dep K 1 δ。 -/ theorem grpOverMemSubmodDep_7 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : grpOver p dep K f ∈ smDep p dep K 1 δ := SigDep.qDep (grpDep h0 hf)
/-- 改写后证明 φ (aeval x h) = aeval (fun i => φ (x i)) h。 -/ theorem polynomialEq_10 {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
/-- 由定义直接得到 x.coeff 0 = WittVector.constantCoeff x。 -/
theorem coeffEqWittVector_5 {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl
/-- 改写后证明左端表达式等于 (ζ x).coeff 0 ^ p ^ m。 -/ theorem grpOverEqCoeff_2 {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : Pt p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
/-- 求出 grpOver p (arithmeticAux_2 r m) K (X l) 的等价表达式。 -/
theorem grpOverEqAevalEq {r m : ℕ} (l : LtA r) : grpOver p (arithmeticAux_2 r m) K (X l) = (aevalId p (arithmeticAux_2 r m) K l).coeff 0 ^ p ^ m := by
  rw [grpOver, aeval_X]
  show (aevalId p (arithmeticAux_2 r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]
variable (K) in
/-- 以 ![X LtA.a, X LtA.c - X LtA.a] 定义此量。 -/ def mvPolyAux_760 (r : ℕ) : Fin 2 → MvPolynomial (LtA r) K := ![X LtA.a, X LtA.c - X LtA.a]
variable (K) in
/-- 用乘方定义 mvPolyAux_902。 -/
def mvPolyAux_902 (r : ℕ) : Fin 2 → MvPolynomial (LtA r) K := ![X LtA.coeffGt ^ r * X LtA.aevalEqCoeff, X LtA.equivPerm_2 ^ r * X LtA.b0A]
/-- 改写后证明代入值的等式。 -/ theorem grpOverEq_37 {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) (grpOver p (depA 2 (m + 1)) K h) = grpOver p (arithmeticAux_2 r m) K (aeval (mvPolyAux_902 K r) h) := by
  have key : (ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m)).comp (grpOver p (depA 2 (m + 1)) K) =
      (grpOver p (arithmeticAux_2 r m) K).comp (aeval (mvPolyAux_902 K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, grpOverEqCoeff_2]
    fin_cases i
    · simp only [aevalEqCoeffGt, mvPolyAux_902, Fin.zero_eta, Matrix.cons_val_zero]
      rw [coeffEqWittVector_5, map_mul, map_pow, ← coeffEqWittVector_5, ← coeffEqWittVector_5, map_mul, map_pow, grpOverEqAevalEq, grpOverEqAevalEq]
      ring
    · simp only [aevalEqCoeffGt, mvPolyAux_902, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeffEqWittVector_5, map_mul, map_pow, ← coeffEqWittVector_5, ← coeffEqWittVector_5, map_mul, map_pow, grpOverEqAevalEq, grpOverEqAevalEq]
      ring
  exact DFunLike.congr_fun key h
/-- 化简后得到左端表达式等于 mvPolyAux_760 K r 0 - mvPolyAux_902 K r 0。 -/
theorem castRingHomEqMvPoly_6 (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (LtA r) K) = mvPolyAux_760 K r 0 - mvPolyAux_902 K r 0 := by
  simp [rel, mvPolyAux_760, mvPolyAux_902]
/-- 化简后得到左端表达式等于 mvPolyAux_760 K r 1 - mvPolyAux_902 K r 1。 -/
theorem castRingHomEqMvPoly_5 (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (LtA r) K) = mvPolyAux_760 K r 1 - mvPolyAux_902 K r 1 := by
  simp [rel, mvPolyAux_760, mvPolyAux_902]
  ring
/-- 求出 mvPolyAux_63 K d r h i 的等价表达式。 -/ theorem mvPolyEqRename_3 {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    mvPolyAux_63 K d r h i = rename (fun y => (y, i)) (aeval (mvPolyAux_760 K r) h) := by
  rw [polynomialEq_10, mvPolyAux_63]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [mvPolyAux_760]
/-- 证明 (mvPolyAux_760 K r j).IsHomogeneous 1。 -/ theorem mvPolyIsHomog_63 {r : ℕ} (j : Fin 2) : (mvPolyAux_760 K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
/-- 证明关于和的断言。 -/ theorem mvPolyIsHomog_82 {r : ℕ} (j : Fin 2) : (mvPolyAux_902 K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
/-- 化简后得到左端元素属于 smDep p (arithmeticAux_2 r m) K 1 1。 -/
theorem grpOverMemSubmodDep_33 {r m : ℕ} (j : Fin 2) : grpOver p (arithmeticAux_2 r m) K (mvPolyAux_760 K r j) ∈ smDep p (arithmeticAux_2 r m) K 1 1 := by
  simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_2 r m) (fun _ => Nat.le_add_left 1 m) (mvPolyIsHomog_63 (K := K) (r := r) j)
/-- 化简后得到和的归属条件。 -/
theorem grpOverMemSubmodDep_37 {r m : ℕ} (j : Fin 2) : grpOver p (arithmeticAux_2 r m) K (mvPolyAux_902 K r j) ∈ smDep p (arithmeticAux_2 r m) K 1 ((r : ℝ) + 1) := by
  simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_2 r m) (fun _ => Nat.le_add_left 1 m) (mvPolyIsHomog_82 (K := K) (r := r) j)
end copy
section cardFac
variable {p : ℕ} [Fact p.Prime]
/-- 用线性估计证明代入值的归属条件。 -/ theorem grpOverMemSubmod_13 (hR : PrimeCharPCond_15) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h) - grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_902 _ r) h) ∈
      submodAux_76 p (APF.ResGeo.PFC p) r m k * smDep p (arithmeticAux_2 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [polynomialEq_10, polynomialEq_10]
  refine aevalMemDep_2 _ (by positivity) _ _ (fun i => qMemDep (grpOverMemSubmodDep_33 i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => grpOverMemSubmodDep_37 i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show mvPolyAux_760 (APF.ResGeo.PFC p) r ((fun i => i) ⟨0, by omega⟩) - mvPolyAux_902 _ r ((fun i => i) ⟨0, by omega⟩) =
      mvPolyAux_760 _ r 0 - mvPolyAux_902 _ r 0 from rfl, ← castRingHomEqMvPoly_6]
    exact pMemSubmodDep_5 _ (hR p r m k 2 hk)
  · rw [show mvPolyAux_760 (APF.ResGeo.PFC p) r ((fun i => i) ⟨1, by omega⟩) - mvPolyAux_902 _ r ((fun i => i) ⟨1, by omega⟩) =
      mvPolyAux_760 _ r 1 - mvPolyAux_902 _ r 1 from rfl, ← castRingHomEqMvPoly_5, map_add]
    exact pMemSubmodDep_5 _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))
end cardFac
section qMemSubmodDep_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 分情况证明和的归属条件。 -/ theorem qMemSubmodDep_18 {Q : psIdl K (arithmeticAux_2 r m)} (ω : LtA r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff}) A) (h2 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.b0A}) A)
    (h3 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.coeffGt}) B) (h4 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.equivPerm_2}) B)
    (h5 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0) :
    Q ∈ smDep p (arithmeticAux_2 r m) K ω (ω LtA.aevalEqCoeff * A + ω LtA.b0A * A + ω LtA.coeffGt * B + ω LtA.equivPerm_2 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2 {LtA.coeffGt} x +
      ω LtA.equivPerm_2 * valLtOne2 {LtA.equivPerm_2} x + (∑ y, ω y) * valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω LtA.aevalEqCoeff) (SigDep.valNonneg21 {LtA.aevalEqCoeff} x)
    have n2A := mul_nonneg (hω LtA.b0A) (SigDep.valNonneg21 {LtA.b0A} x)
    have toNNRealSubm := mul_nonneg (hω LtA.coeffGt) (SigDep.valNonneg21 {LtA.coeffGt} x)
    have powBdA3 := mul_nonneg (hω LtA.equivPerm_2) (SigDep.valNonneg21 {LtA.equivPerm_2} x)
    have addLePow := mul_nonneg hS (SigDep.valNonneg21 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x)
    by_cases hx : x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2} : Finset (LtA r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : valLtOne2 {LtA.aevalEqCoeff} (LtA.aevalEqCoeff : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at n1 ⊢; linarith
      · have : valLtOne2 {LtA.b0A} (LtA.b0A : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at n2A ⊢; linarith
      · have : valLtOne2 {LtA.coeffGt} (LtA.coeffGt : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at toNNRealSubm ⊢; linarith
      · have : valLtOne2 {LtA.equivPerm_2} (LtA.equivPerm_2 : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at powBdA3 ⊢; linarith
    · have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x = 1 := by
        show (if x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at addLePow ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine depIffSupp.2 fun a ha => ?_
  have e : idlEqP p (fun x => ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2 {LtA.coeffGt} x +
      ω LtA.equivPerm_2 * valLtOne2 {LtA.equivPerm_2} x + (∑ y, ω y) * valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x) a =
      ω LtA.aevalEqCoeff * idlEqP p (valLtOne2 {LtA.aevalEqCoeff}) a + ω LtA.b0A * idlEqP p (valLtOne2 {LtA.b0A}) a + ω LtA.coeffGt * idlEqP p (valLtOne2 {LtA.coeffGt}) a +
      ω LtA.equivPerm_2 * idlEqP p (valLtOne2 {LtA.equivPerm_2}) a + (∑ y, ω y) * idlEqP p (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) a := by
    simp only [supportEq_5, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1A := mul_le_mul_of_nonneg_left (depIffSupp.1 h1 a ha) (hω LtA.aevalEqCoeff)
  have k2A := mul_le_mul_of_nonneg_left (depIffSupp.1 h2 a ha) (hω LtA.b0A)
  have k3 := mul_le_mul_of_nonneg_left (depIffSupp.1 h3 a ha) (hω LtA.coeffGt)
  have k4 := mul_le_mul_of_nonneg_left (depIffSupp.1 h4 a ha) (hω LtA.equivPerm_2)
  have k5 := mul_le_mul_of_nonneg_left (depIffSupp.1 h5 a ha) hS
  have := suppLeSumLe (p := p) hle a
  rw [e] at this
  linarith
end qMemSubmodDep_18
/-- 以 submodUniv_3 r s l m 为上界。 -/ theorem submodLeSubmodUniv {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (sm26 m * (l + s)) + 2 * (sm26 m * (l + 2 * s * r)) ≤ submodUniv_3 r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : sm26 m * (l + 2 * s * r) ≤ sm26 m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (sm26 m * (l + s)) + 2 * (sm26 m * (l + 2 * s * r))
      ≤ 2 * (sm26 m * (l + s)) + 2 * (sm26 m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (sm26 m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (sm26 m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = submodUniv_3 r s l m := by unfold submodUniv_3; ring
/-- 用和定义 submodCoeffGt。 -/ def submodCoeffGt (r s l m : ℕ) (τ : LtA r → ℝ) : ℝ :=
  τ LtA.aevalEqCoeff * ((sm26 m * (l + s) : ℕ) : ℝ) + τ LtA.b0A * ((sm26 m * (l + s) : ℕ) : ℝ) +
    τ LtA.coeffGt * ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) + τ LtA.equivPerm_2 * ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ)
/-- 用子模定义 submodSpanAux_7。 -/ def submodSpanAux_7 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : LtA r → ℝ) : Set (psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)) :=
  {Q | Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ (sm26 m * (l - (2 * s + 1)))} ⊔
      submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m) ∧
    Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m) ∧ Q ∈ smDep p (arithmeticAux_2 r m) _ τ (submodCoeffGt r s l m τ)}
section depAux_173
variable {p : ℕ} [Fact p.Prime]
/-- 化简后得到关于和的断言。 -/ theorem univAux_27 (r m : ℕ) (j : Fin 2) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m j) := by
  have hu : ∀ y : LtA r, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (aevalId p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) y) := fun y =>
    (depMem3 (n := m + 1) Finset.univ y m).ofeqA (by simp)
  fin_cases j
  · exact (((hu LtA.coeffGt).pow r).mul (hu LtA.aevalEqCoeff)).ofeqA (by push_cast; ring)
  · exact (((hu LtA.equivPerm_2).pow r).mul (hu LtA.b0A)).ofeqA (by push_cast; ring)
/-- 用线性估计证明子模的归属条件。 -/
theorem subfieldMemSubmod_6 (depAux_134 : PrimeSubfieldCond_19) (depAux_136 : PrimeSubfieldCond_24) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : submodUniv_3 r s l m ≤ k) (τ : LtA r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1))}
    (hx : x ∈ sm123 p (APF.ResGeo.PFC p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) : ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m) x ∈
      Submodule.span (APF.ResGeo.PFC p) (submodSpanAux_7 p r s l m k τ) * smDep p (arithmeticAux_2 r m) _ 1 (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ) := by
  have hspImpl : sm123 p (APF.ResGeo.PFC p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤ (Submodule.span (APF.ResGeo.PFC p) (submodSpanAux_7 p r s l m k τ) *
        smDep p (arithmeticAux_2 r m) _ 1 (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨Pt, hE, b1A, b2A, b3A, b4A, ptLePow⟩ := depAux_134 p r s l m P hr hl hp hP
    have hK := depAux_136 p r s l m k P Pt hr hl hp hk hP hE
    have coeff52 := qMemSubmodDep_18 (p := p) 1 (fun _ => zero_le_one) b1A b2A b3A b4A ptLePow
    have hKBound := submodLeSubmodUniv s l m hr
    have hEvalGtElim : Pt ∈ submodSpanAux_7 p r s l m k τ := by
      refine ⟨hK, qMemDep coeff52 ?_, qMemSubmodDep_18 τ hτ b1A b2A b3A b4A ptLePow⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (sm26 m * (l + s)) + 2 * (sm26 m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (submodUniv_3 r s l m : ℝ) := by
        exact_mod_cast hKBound
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : LtA r, grpOver_2 p _ r m y ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 1 := fun y => by
      show grpOver p (arithmeticAux_2 r m) _ (X y) ∈ _
      simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_2 r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (APF.ResGeo.PFC p) y)
    have hab : grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2 ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (1 + 1) :=
      mulDep (hX LtA.coeffGt) (hX LtA.equivPerm_2)
    have hCoeffBound_2 := SigDep.depMemDep (p := p) (dep := arithmeticAux_2 r m) (K := APF.ResGeo.PFC p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := aevalEqCoeffGt p _ r m) (univAux_27 r m) hA
    rw [show (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt *
        ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m) A =
        Pt * ((grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m *
          ev (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span hEvalGtElim) (qMemDep (mulDep (powDep hab _) hCoeffBound_2) ?_)
    push_cast; linarith
  exact hspImpl hx
end depAux_173
section exMatDiagonal
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明左端元素属于 M.map f.toLinearMap * N.map f.toLinearMap。 -/
theorem toLinearMapMembership_2 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) : f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx
/-- 改写后证明左端元素属于 Arithmetic.null p K n k rr τ γ U (j + 1)。 -/
theorem xMemArith {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (psIdl K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ} {x : psIdl K fun _ : ι => n}
    (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) * smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 证明线性映射的比较关系。 -/ theorem submodDepBound_26 (depAux_139 : PrimeSubmodCond_2) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 x).map (boxAux_3 p _ d r m i).toLinearMap ≤ smDep p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (depAux_139 p d r m k i).2.2 1 x Q hQ
/-- 改写后证明子模的归属条件。 -/ theorem boxMemSubmod_2 (depAux_139 : PrimeSubmodCond_2) (d r m k : ℕ) (i : Fin d) (S : Set (psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)))
    (a b : ℝ) {x : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)}
    (hx : x ∈ Submodule.span _ S * smDep p (arithmeticAux_2 r m) _ 1 a ⊔ submodAux_76 p (APF.ResGeo.PFC p) r m k * smDep p (arithmeticAux_2 r m) _ 1 b) :
    boxAux_3 p _ d r m i x ∈ Submodule.span _ ((boxAux_3 p _ d r m i).toLinearMap '' S) * smDep p (arithmeticAux_59 d r m) _ 1 a ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k * smDep p (arithmeticAux_59 d r m) _ 1 b := by
  obtain ⟨u, hu, v, hvAux, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := toLinearMapMembership_2 (boxAux_3 p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact xMemMul le_rfl (submodDepBound_26 depAux_139 d r m k i a) this
  · exact xMemMul (depAux_139 p d r m k i).1 (submodDepBound_26 depAux_139 d r m k i b) (toLinearMapMembership_2 _ hvAux)
/-- 改写后证明子模的归属条件。 -/
theorem boxMemSubmod (depAux_139 : PrimeSubmodCond_2) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)}
    (hQ : Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ G} ⊔ submodAux_76 p (APF.ResGeo.PFC p) r m k) *
      smDep p (arithmeticAux_2 r m) _ 1 x) :
    boxAux_3 p _ d r m i Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver p (arithmeticAux_59 d r m) _ (X (LtA.maxLeRange, i)) ^ G} ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k) * smDep p (arithmeticAux_59 d r m) _ 1 x := by
  refine xMemMul ?_ (submodDepBound_26 depAux_139 d r m k i x) (toLinearMapMembership_2 (boxAux_3 p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (depAux_139 p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, grpOver_2, (depAux_139 p d r m k i).2.1, rename_X]
/-- 化简后得到grpOver的归属条件。 -/ theorem depMembership_4 (d r m : ℕ) (y : LtA r × Fin d) :
    grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X y) ∈ smDep p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) 1 1 := by
  simpa using grpOverMemSubmodDep_7 (p := p) (dep := arithmeticAux_59 d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (APF.ResGeo.PFC p) y)
/-- 逐步推得连乘积的归属条件。 -/ theorem prodMemSubfield {d r s l m κ k : ℕ} (τ : LtA r → ℝ)
    (hk : d * (submodUniv_3 r s l m + sm26 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → psIdl (APF.ResGeo.PFC p) (arithmeticAux_59 d r m))
    (hg : ∀ i, g i ∈ smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) ∧
      g i ∈ smDep p (arithmeticAux_59 d r m) _ (fun x => τ x.1) (submodCoeffGt r s l m τ) ∧
      g i ∈ (Submodule.span _ {grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1)))} ⊔
        submodAux_128 p _ d r m k) * smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m)) :
    ∏ i, g i ∈ submodAux_180 p (APF.ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (submodUniv_3 r s l m : ℝ) := Nat.cast_nonneg _
  have hValueEqZero_15 : (d : ℝ) * ((submodUniv_3 r s l m : ℝ) + ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (APF.ResGeo.PFC p)
      {grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1)))} ≤
      smDep p (arithmeticAux_59 d r m) _ 1 ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (qMemDep (powDep (depMembership_4 d r m (LtA.maxLeRange, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (APF.ResGeo.PFC p)
      {grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1)))} *
        smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) ⊔ submodAux_128 p _ d r m k * smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (depMembership_23 (submodAux_128 p _ d r m k) _ g (β := ((sm26 m * (l - (2 * s + 1)) : ℕ) : ℝ) + submodUniv_3 r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (LtA.maxLeRange, i)) ^ (sm26 m * (l - (2 * s + 1))) =
      (∏ i, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (mvPIffVal r 0, i))) ^ germFilter d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine xMemArith (rr := aevalAevalEq_8 p _ d r m) (τ := fun x => τ x.1) (γ := gam d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (mvPIffVal r j, i))) ^ germFilter d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hd0Aux hG]
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gam, submodCoeffGt]
    push_cast; ring
  · obtain ⟨u, hu, v, hvAux, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (xMemMul ?_ (depBound (by nlinarith [mul_nonneg hd0Aux hG])) hu)
      (xMemMul (le_sup_right.trans le_sup_left) (depBound (by linarith)) hvAux)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left
end exMatDiagonal
/-- 以 powEqMul d r s l m κ / 2 为上界。 -/ theorem submodUnivBound {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (submodUniv_3 r s l m + 2 * submodUniv_2 r s l m + (r + 1) * δ) ≤ powEqMul d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : submodUniv_3 r s l m = 36 * (r ^ 4 * (sm26 m * (l + s))) := by unfold submodUniv_3; ring
  have hg : submodUniv_2 r s l m ≤ r ^ 4 * (sm26 m * l) := by
    unfold submodUniv_2
    calc sm26 m * ((r - 1) * l - s * r) ≤ sm26 m * (r * l) := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (sm26 m * l) := by ring
      _ ≤ r ^ 4 * (sm26 m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (sm26 m * l) ≤ r ^ 4 * (sm26 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (sm26 m * (l + s)) ≤ r ^ 4 * (sm26 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have liftAux_38 : κ + 1 ≤ sgEquiv d κ (d + 1) := by
    unfold sgEquiv
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * sgEquiv d κ (d + 1) := (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) liftAux_38)
  have e2 : powEqMul d r s l m κ / 2 = d * (50 * (r ^ 4 * (sm26 m * (l + s + 1))) + 50 * r ^ 4 * sgEquiv d κ (d + 1)) := by
    unfold powEqMul
    rw [show 100 * d * r ^ 4 * (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (sm26 m * (l + s + 1))) + 50 * r ^ 4 * sgEquiv d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)
/-- 以 powEqMul d r s l m κ 为上界。 -/ theorem submodUnivBound_2 {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (submodUniv_3 r s l m + sm26 m * (l - (2 * s + 1))) ≤ powEqMul d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : submodUniv_3 r s l m = 36 * (r ^ 4 * (sm26 m * (l + s))) := by unfold submodUniv_3; ring
  have h0 : sm26 m * (l - (2 * s + 1)) ≤ r ^ 4 * (sm26 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (sm26 m * (l + s)) ≤ r ^ 4 * (sm26 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : powEqMul d r s l m κ = d * (100 * (r ^ 4 * (sm26 m * (l + s + 1))) + 100 * (r ^ 4 * sgEquiv d κ (d + 1))) := by
    unfold powEqMul; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)
end MemComplMemFinsetProdTheory
open MemComplMemFinsetProdTheory in
/-- 逐步推得条件 PrResolution。 -/ theorem finrankBoundLeRfl : PrResolution := by
  intro dep135 hR depAux_139 depAux_134 depAux_136 s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ hcert τ hτ
  obtain ⟨hr2Aux, -, hDep_14⟩ := dep135 s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have hKBound : submodUniv_3 r s l m ≤ k := by omega
  have hk1Aux : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have honeA : grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h) ∈
      Submodule.span _ (submodSpanAux_7 p r s l m k τ) * smDep p (arithmeticAux_2 r m) _ 1 (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ) ⊔
        submodAux_76 p _ r m k * smDep p (arithmeticAux_2 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := subfieldMemSubmod_6 depAux_134 depAux_136 hr hl hrp hKBound τ hτ δ hcert
    rw [grpOverEq_37] at hE
    rw [← sub_add_cancel (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)) (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_902 _ r) h))]
    exact add_mem (Submodule.mem_sup_right (grpOverMemSubmod_13 hR r m k hk1Aux h δ htd)) (Submodule.mem_sup_left hE)
  have hMinpolyEq_2 : grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h) ∈ smDep p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) 1 (δ * 1) := by
    rw [polynomialEq_10]; exact aevalMemDep zero_le_one _ (fun j => grpOverMemSubmodDep_33 j) h δ htd
  have hyi : ∀ i, grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_63 _ d r h i) =
      boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)) := fun i => by
    rw [mvPolyEqRename_3]; exact ((depAux_139 p d r m k i).2.1 _).symm
  have logHeightAux_9 : grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ 0) =
      ∏ i, boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [mvPolyAux_43]
  rw [logHeightAux_9]
  have hg0 : (0 : ℝ) ≤ submodUniv_2 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ submodUniv_3 r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hAevalEqNeZero := mul_nonneg hr0 hValueNonneg
  have coeffAux_62 : ∀ i, Submodule.span (APF.ResGeo.PFC p) ((boxAux_3 p _ d r m i).toLinearMap '' submodSpanAux_7 p r s l m k τ) ≤
      smDep p (arithmeticAux_59 d r m) _ 1 (submodUniv_3 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (depAux_139 p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (depMembership_23 (submodAux_128 p _ d r m k) (fun i => Submodule.span _ ((boxAux_3 p _ d r m i).toLinearMap '' submodSpanAux_7 p r s l m k τ))
    (fun i => boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ (aeval (mvPolyAux_760 _ r) h)))
    (β := (submodUniv_3 r s l m : ℝ) + (2 * submodUniv_2 r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) coeffAux_62
    (fun i => boxMemSubmod_2 depAux_139 d r m k i _ _ _ honeA) (fun i => (depAux_139 p d r m k i).2.2 1 _ _ hMinpolyEq_2) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (submodUnivBound s l m κ δ hd hr hδ)
  push_cast at hb
  have frobFp : ∏ i, Submodule.span (APF.ResGeo.PFC p) ((boxAux_3 p _ d r m i).toLinearMap '' submodSpanAux_7 p r s l m k τ) ≤
      submodAux_180 p (APF.ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine prodMemSubfield τ ((submodUnivBound_2 s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, hEuclideanDomainEq_2⟩ := hg (Finset.mem_univ i)
    rw [← hEuclideanDomainEq_2]
    exact ⟨(depAux_139 p d r m k i).2.2 1 _ Q hQ.2.1, (depAux_139 p d r m k i).2.2 τ _ Q hQ.2.2, boxMemSubmod depAux_139 d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, hvAux, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (xMemMul (frobFp.trans le_sup_left) (depBound ?_) hu) (xMemMul le_sup_right (depBound ?_) hvAux)
  · nlinarith [mul_nonneg hd0Aux hK0]
  · nlinarith
end Arithmetic.A
end
end

section -- P.M21405
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM.WCP.SigDep (elimInrDep2 evalEqRename wittEqEval renameSmDep finsupp5)
section general
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K] {S : Type} [CommRing S] [Algebra K S]
/-- 求出 ev K natural37 (fun k => z (φ k)) 的等价表达式。 -/ theorem depEq_25 (φ : κ → ι) (h : ∀ k, natural37 k = dep (φ k)) (z : Pt p ι S) :
    ev K natural37 (fun k => z (φ k)) = (ev K dep z).comp (rename (elimInrDep2 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, depEqCoeff, depEqCoeff]
  rfl
/-- 改写后证明左端元素属于 smDep3 p dep K ω γ。 -/ theorem renameMemDep_2 (φ : κ → ι) (h : ∀ k, natural37 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K natural37}
    (hQ : Q ∈ smDep3 p natural37 K (fun k => ω (φ k)) γ) : rename (elimInrDep2 φ h) Q ∈ smDep3 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ idlEqP p ω _
  rw [finsupp5]
  exact hQ (mem_support_iff.2 hb)
end general
section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)
/-- 证明boxAux_3的等式。 -/ theorem renameEq_35 :
    boxAux_3 p K d r m i = rename (elimInrDep2 (fun y : LtA r => (y, i)) (natural37 := arithmeticAux_2 r m) (dep := arithmeticAux_59 d r m) fun _ => rfl) :=
  evalEqRename (p := p) _
/-- 改写后证明左端表达式等于 aevalId p (arithmeticAux_59 d r m) K (y, i)。 -/ theorem wittVectorEqAevalEq_10 (y : LtA r) :
    WittVector.map (boxAux_3 p K d r m i).toRingHom (aevalId p (arithmeticAux_2 r m) K y) = aevalId p (arithmeticAux_59 d r m) K (y, i) := by
  rw [renameEq_35]
  exact wittEqEval _ y
/-- 逐点验证Pt.map的等式。 -/ theorem aevalDefEvalGt :
    Pt.map (boxAux_3 p K d r m i : psIdl K (arithmeticAux_2 r m) →+* psIdl K (arithmeticAux_59 d r m)) (aevalAevalEq p K r m) = fun j => aevalAevalEq_8 p K d r m (j, i) := by
  funext j
  simp only [Pt.map, aevalAevalEq, aevalAevalEq_8]
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact wittVectorEqAevalEq_10 p K d r m i y
/-- 以 submodAux_128 p K d r m k 为上界。 -/
theorem toLinearMapBound_2 (k : ℕ) : (submodAux_76 p K r m k).map (boxAux_3 p K d r m i).toLinearMap ≤ submodAux_128 p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (elimInrDep2 (fun j : Fin 7 => (j, i))
    (natural37 := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨renameMemDep_2 (ω := 1) _ _ hA'.1, renameSmDep (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [sfE, aevalDefEvalGt, depEq_25 (natural37 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (aevalAevalEq_8 p K d r m), AlgHom.comp_apply]
/-- 改写后证明boxAux_3的等式。 -/ theorem grpOverEq_40 (f : MvPolynomial (LtA r) K) :
    boxAux_3 p K d r m i (grpOver p (arithmeticAux_2 r m) K f) = grpOver p (arithmeticAux_59 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (boxAux_3 p K d r m i).comp (grpOver p (arithmeticAux_2 r m) K) = (grpOver p (arithmeticAux_59 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, ← wittVectorEqAevalEq_10 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f
/-- 改写后证明boxAux_3的归属条件。 -/ theorem renameEqMem (τ : LtA r → ℝ) (x : ℝ) (Q : psIdl K (arithmeticAux_2 r m)) (hQ : Q ∈ smDep p (arithmeticAux_2 r m) K τ x) :
    boxAux_3 p K d r m i Q ∈ smDep p (arithmeticAux_59 d r m) K (fun y => τ y.1) x := by
  rw [renameEq_35]
  exact renameSmDep (ω := fun y : LtA r × Fin d => τ y.1) _ hQ
end copy
/-- 由 p 推出 PrimeSubmodCond_2。 -/ theorem arithmeticAux_125 : PrimeSubmodCond_2 := fun p _ d r m k i =>
  ⟨toLinearMapBound_2 p _ d r m i k, grpOverEq_40 p _ d r m i, fun τ x Q hQ => renameEqMem p _ d r m i τ x Q hQ⟩
end Arithmetic.A
end
end
