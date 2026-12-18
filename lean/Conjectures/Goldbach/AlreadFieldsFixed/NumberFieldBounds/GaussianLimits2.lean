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

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 -/

/- P.M08528 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
namespace IndepH

theorem primeFactorsIff_2 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem primeFactorsMemSingletonEq (ℓ : Nat.Primes) : valEqZero7 ℓ = {ℓ} := by
  ext hMap_8
  rw [primeFactorsIff_2, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem logEq_132 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem squarefreeMembership {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : UFTopUnif} (S : IndepH R)

abbrev factorizationAux (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.MvPolyAevalCond :=
  fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendstoFactor {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {x z : S.X} {y y'} (hy : S.InlH y x.1)
    (hy' : S.InlH y' z.1) : Tendsto (S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finAux_3 h).inlCond_2 x y hy
  obtain ⟨b', e'⟩ := (S.finAux_3 h).inlCond_2 z y' hy'
  rw [e, e']
  exact (S.finAux_3 h).distEqPow _ _ b b'

theorem factorizationEqLog {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y') i =
      (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [logFactor]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [factorizationAux, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem factorizationBound_3 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {primesAux_25 : Nat.Primes} (hP : P i = primesAux_25) (matrixInr : ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ≤ dist ((S.A.pl primesAux_25).isUnitIffEval (y i)) ((S.A.pl primesAux_25).isUnitIffEval (y' i))) :
    S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y') i ≤ S.logFactor P (S.factorizationAux P y) (S.factorizationAux P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log primesAux_25 := Real.log_pos (by exact_mod_cast primesAux_25.2.one_lt)
  rw [S.factorizationEqLog h, S.factorizationEqLog (hP ▸ primesAux_25.2.squarefree), hP, primeFactorsMemSingletonEq, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← logEq_132 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (matrixInr ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem finGt_2 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i)) : (valSr.fin fun i => (ℓ i : ℕ)).SrLam R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (primeFactorsIff_2.1 mem)

/-- 分情况证明与素因子集有关的存在性结论。 -/
theorem filterLeDist_3 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ≤
        dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν z) := by
  have pick : ∀ i, ∃ primesAux_25 : Nat.Primes, 2 ≤ u i → primesAux_25 ∈ valEqZero7 (u i) ∧ ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)) ≤
        dist ((S.A.pl primesAux_25).isUnitIffEval (S.rep x i)) ((S.A.pl primesAux_25).isUnitIffEval (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨primesAux_25, h₀⟩ := (valEqZero7 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, primeFactorsIff_2.2 hp⟩
      exact ⟨primesAux_25, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => primeFactorsIff_2.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendstoFactor h (S.inlCondRep x) (S.inlCondRep z))
    (S.tendstoFactor (finGt_2 h mem) (S.inlCondRep x) (S.inlCondRep z)) ?_)
  exact h.1.mono fun i hi => S.factorizationBound_3 (sq i) hi rfl (hℓ i hi).2

end IndepH
end APF.Ultralimits
end
end

/- P.M08401 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF
open RMA

/-- 给出 d.primesLog y z 的上界。 -/
theorem ArakDeg.logBound_292 {A : AGG} (d : ArakDeg A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).intE (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y ρ) (hz : BinFm.IntStep z ρ) :
    d.primesLog y z ≤ d.D y + d.D z - d.D (APF.RMA.box y z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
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

def valSr.idealNeZero : valSr → ℕ → Finset Nat.Primes
  | .fin u, i => IndepH.valEqZero7 (u i)
  | .inf _, _ => ∅
def valSr.finInf_6 : valSr → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem valSr.LinearIndependentCond_2.filterDisjoint {R : UFTopUnif} : ∀ {𝔭 𝔮 : valSr}, 𝔭.LinearIndependentCond_2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.idealNeZero i) (𝔮.idealNeZero i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (IndepH.primeFactorsIff_2.1 h₁) (IndepH.primeFactorsIff_2.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)

theorem tendstoGtLog_23 : ∀ {𝔭 : valSr}, 𝔭.SrLam R → ∀ p : (S.surjIffVal 𝔭).B, ∃ n : S.MvPolyAevalCond,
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

theorem eNonneg_3 (hy : S.InlH y x.1) (hy' : S.InlH y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendstoFilter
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

theorem depthLeE {𝔭 : valSr} (h : 𝔭.SrLam R) {u} (hu : 𝔭 = .inf u) (p : (S.surjIffVal 𝔭).B)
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

/-- 给出 ∑ a, f a 的上界。 -/
theorem sumLeFinInf {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finInf_6 * f a := by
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

theorem depthLeAdd_2 {a₀ : ℝ≥0} (hx : x ∈ S.isBddGtFm a₀) (hz : z ∈ S.isBddGtFm a₀) :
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

/-- 用线性估计证明和式的比较关系。 -/
theorem depthLeAdd (x z : S.X) :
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

/- P.M35792 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem depthBound_5 {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, (S.surjIffVal (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).SrLam R) (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop z (p a)) ≤
      -S.D (APF.Ultralimits.MetricCone.box x z) + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop (APF.Ultralimits.MetricCone.box x z) (p a) := by
  have := depthLeAdd h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem distLeE (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν y) ≤ e) :
    dist ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.filterLeDist_3 h (fun i => squarefreeMembership (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendstoGtLog_30 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem lamNonneg_5 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.lamBound_22.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem tendstoBound_26 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) (hy' : S.InlH y' x'.1) (hw' : S.InlH w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (dist x x' * idealEqLog z + idealEqLog x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.mvP4 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendstoGtLog_30 hvAux.filterGtLog.1 (hy.tendstoGtDist_5 hy') hw.tendstoGtLam_23).add
    (S.tendstoGtLog_30 hvAux.filterGtLog.1 hy'.tendstoGtLam_23 (hw.tendstoGtDist_5 hw')), ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_2 _ _ _ _ _) hi

private theorem tendstoBound_29 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (idealEqLog x * idealEqLog z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendstoGtLog_30 hvAux.filterGtLog.1 hy.tendstoGtLam_23 hw.tendstoGtLam_23, ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_4 _ _ _) hi

private theorem tendstoGtMvPoly_4 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux hy hw
  refine tendstoTendstoGt R.U (C := (valSr.fin v).depth R * (idealEqLog x * idealEqLog z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendstoGtMvPoly_2 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) :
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

private theorem valuationSubringEq_32 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (y z : S.X) :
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
theorem valueEqZero_252 (v) (y z : S.X) (hd : (valSr.fin v).depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux (S.inlCondRep y) (S.inlCondRep z)
  rw [hd, zero_mul] at lim
  exact subEqZeroAbsNonposIffGt (squeeze_zero_norm' le lim)
theorem subLeValSubring (v) (y z y' z' : S.X) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z - S.tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_26 hvAux (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep y') (S.inlCondRep z')
  exact le_of_tendsto_of_tendsto ((S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y) (S.inlCondRep z)).sub
    (S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y') (S.inlCondRep z'))) lim le

private theorem logBound_481 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem valuationSubringEqOne : (valSr.inf (u₀ R)).SrLam R ∧ (valSr.inf (u₀ R)).depth R = 1 := by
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
private theorem oneLeDivLe (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem tendstoLeLog : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.logLeRk2 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendstoFilter.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) := by
    refine UFTopUnif.tendstoFilter_2 (C := R.logLeRk2 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.filterGtLog.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendstoGtLam_13 {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlH y x.1) (h' : S.InlH y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendstoLeLog hac hc).1.div hu.tendstoGtLog hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendstoGtLam_14 hu (((S.infAux_3 hu).logBd16 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (oneLeDivLe hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.lamBound_22] with i ⟨_, hJA⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendstoGtLam_15 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlH y x.1) (h' : S.InlH y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.infLog a c x z)) := by
  have lim := S.tendstoGtLam_13 hac hc (ξ := (R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal) valuationSubringEqOne.1
    (by rw [valuationSubringEqOne.2, mul_one, Real.coe_toNNReal _ (tendstoLeLog hac hc).2]) h h' hρ
  rwa [valuationSubringEqOne.2, one_mul] at lim
theorem valuationSubringEq_3 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (valSr.inf u).SrLam R)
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

/- P.M56830 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
abbrev TorH := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def SuccH (w w' : S.TorH) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.TorH}

private theorem tendstoGtLam_33 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.filterPrimes atTop := (TransIsLtOne.tendstoGtLam_2 S).comp R.tendstoFilterPrimes
private theorem filterPrimesEq_3 (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendstoGtLam_33))
private theorem tendstoGtDist_6 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.SuccH w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendstoGtLam_25 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterPrimes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterPrimes (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem SuccH.symm (h : S.SuccH w w') : S.SuccH w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem SuccH.trans (h : S.SuccH w w') (h' : S.SuccH w' w'') : S.SuccH w w'' :=
  tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem isLittleOZeroMono (h : ∀ᶠ p in R.filterPrimes, w p = w' p) : S.SuccH w w' :=
  tendstoGtDist_6 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem resGt {y} (h : S.InlH y x.1) : S.KillingSm x fun p => S.A.reduceFil p.2 (y p.1) :=
  ⟨y, h, isLittleOZeroMono (.of_forall fun _ => rfl)⟩
private theorem KillingSm.resGt_4 {y} (h : S.KillingSm x w) (hy : S.InlH y x.1) : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := TransIsLtOne.fEqFilter S (dist_self x.1 ▸ InlH.tendstoGtDist hy hy')
  refine SuccH.trans (tendstoGtDist_6 (close.comp_tendsto R.tendstoFilterPrimes) (.of_forall fun p => ?_)) e
  simpa using (AGG.distBd3 p.2).dist_le_mul (y p.1) (y' p.1)
theorem KillingSm.opTgt (h : S.KillingSm x w) (h' : S.KillingSm x w') : S.SuccH w w' :=
  (h.resGt_4 (S.inlCondRep x)).symm.trans (h'.resGt_4 (S.inlCondRep x))
theorem KillingSm.congr (h : S.KillingSm x w) (e : S.SuccH w w') : S.KillingSm x w' :=
  h.imp fun _ hy => ⟨hy.1, SuccH.trans hy.2 e⟩

private theorem rangeLeDet {y y' : S.A.M.F} {ρ : ℕ} (xEqZero : S.A.IsFinGenerated y) (closeA : S.A.IsFinGenerated y') (hy : BinFm.IntStep y ρ)
    (hy' : BinFm.IntStep y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.scalarIm P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have cellA := suppMonomialIff.2 hy
  have hHyEq_7 := suppMonomialIff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one xEqZero closeA cellA hHyEq_7
  have part := (S.d.summGtLog2 one_pos xEqZero closeA cellA hHyEq_7).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [ArakDeg.primesLog, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.valNonneg4 (xEqZero.box closeA)]
/-- 清除分母后证明距离的比较关系。 -/
theorem scalarColumnImageLeDist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterPrimes, S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFil p.2 (APF.RMA.box (y p.1) (y' p.1))) (APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1))) ≤ 1 := by
  have top := R.hJA.mono_left R.hU
  have small := R.powBoundAux_58 (fun i P => S.A.scalarIm P (y i) (y' i))
    (.of_forall fun i P => AGG.scalarNonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨xEqZero, closeA, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := rangeLeDet xEqZero closeA hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendstoFilterPrimes.eventually h, R.tendstoFilterPrimes.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ facBd
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact AGG.scalarNonneg _ _ _
    _ = 1 := by field_simp

private theorem filterAux_37 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hJA.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi facBd one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right facBd pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem IntLog.exceptionalLeHt {y} (h : S.IntLog y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, filterAux_37 (TransIsLtOne.lamEqFilter S), filterAux_37 ((TransIsLtOne.lamEqFilter S).const_mul_left C),
    TransIsLtOne.oneBound_6 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem IntLog.filterLePow {y y'} (h : S.IntLog y) (h' : S.IntLog y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [filterAux_37 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), h.exceptionalLeHt, h'.exceptionalLeHt] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem KillingSm.box (h : S.KillingSm x w) (h' : S.KillingSm z w') : S.KillingSm (APF.Ultralimits.MetricCone.box x z) fun p => (APF.RMA.box (w p) (w' p)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow hy.1 hy'.1
  refine ⟨_, (InlH.box hy hy').1, tendstoGtDist_6 ((filterPrimesEq_3 1).add (e.add e')) ?_⟩
  exact (scalarColumnImageLeDist hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (distBd _ _ _ _))
theorem KillingSm.smul (h : S.KillingSm x w) (t : ℝ≥0) : S.KillingSm (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := InlH.smul hy t
  refine ⟨y', hy', tendstoGtDist_6 ((filterPrimesEq_3 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (AGG.distBd3 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, AGG.resE] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (RMA.distE t _ _).le)
theorem KillingSm.valStrictBd (h : S.KillingSm x w) (g : ProjVarsAux) : S.KillingSm (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (InlH.valStrictBd hy g).1, e.congr_left fun p => ?_⟩
  rw [GsGeo.arLeftMat, AGG.res5]
  exact (((S.A.res p.2).isoAux2 (g p.1)).dist_eq _ _).symm
theorem polynomialEqEqZero : S.KillingSm 0 fun _ => 0 :=
  (resGt (x := 0) repEqZero_2).congr (isLittleOZeroMono (.of_forall fun p =>
    iffEqZeroDist.1 ((AGG.res3 p.2 0).trans valEqZero8)))

private theorem InlH.tendstoGtMatrix_30 {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) : Tendsto (fun p =>
    RMA.cPair (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matA x z)) := by
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow h.1 h'.1
  have low := (InlH.tendstoGtLim h h').comp R.tendstoFilterPrimes
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendstoGtLam_33 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (AGG.matBd4 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [scalarColumnImageLeDist hρ, R.tendstoFilterPrimes.eventually hρ, R.tendstoFilterPrimes.eventually (TransIsLtOne.oneBound_6 R)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ one
  have gp := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).2
  have small : ρ p.1 * S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (AGG.scalarNonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem InlH.tendstoGtRes_3 {y} (h : S.InlH y x.1) :
    Tendsto (fun p => RMA.radius (S.A.reduceFil p.2 (y p.1)) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  ((InlH.tendstoGtLam h).1.comp R.tendstoFilterPrimes).congr fun p => by rw [AGG.res3]; rfl
private theorem InlH.tendstoGtDist_14 {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) : Tendsto (fun p =>
    dist (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  have sq := (((h.tendstoGtRes_3.pow 2).add (h'.tendstoGtRes_3.pow 2)).sub
    ((h.tendstoGtMatrix_30 h').const_mul 2)).sqrt
  rw [MetricCone.powEqRk, MetricCone.powEqRk, ← MetricCone.distEqSm, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), intIoi]
  congr 1
  ring

theorem KillingSm.tendstoGtDist (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendstoGtLam_25 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (InlH.tendstoGtDist_14 hy hy')
theorem KillingSm.tendstoGtLam (h : S.KillingSm x w) : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  h.tendstoGtDist polynomialEqEqZero
theorem KillingSm.tendstoGtLim (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => RMA.cPair (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matA x z)) := by
  rw [MetricCone.lowE]
  refine ((((h.tendstoGtLam.pow 2).add (h'.tendstoGtLam.pow 2)).sub ((h.tendstoGtDist h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [RMA.cPair]
  ring
theorem KillingSm.isomorphicA (h : S.KillingSm x w) (h' : S.KillingSm z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendstoGtDist h') (by simp))
end IndepH

end APF.Ultralimits
end
end

/- P.M94976 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.IsBigAsymptotics
open RMA
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem mat149 {w₁ w₂ v₁ v₂ : S.TorH} (h : S.SuccH w₁ w₂) (h' : S.SuccH v₁ v₂) :
    S.SuccH (fun p => (APF.RMA.box (w₁ p) (v₁ p))) fun p => (APF.RMA.box (w₂ p) (v₂ p)) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((RMA.distBd _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem rootFilterPrimesGt {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(ResGeo.H fun ω => E p () ω - E' p () ω)) =o[R.filterPrimes] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendstoGtFilterPrimes h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.filterPrimes).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.lam3, h.1, h'.1] with p hζ hE hEImpl
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (singleSumEqSingleGt hE) (singleSumEqSingleGt hEImpl)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendstoGtMatrix_12 (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a b) :
    Tendsto (fun p => RMA.cPair (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, ofApplyEqRange σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _).congr' ?_
  filter_upwards [S.lam3, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.mvPolynomialIff p.1), mul_div_assoc, Function.comp_apply]

theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  (R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)).mono fun _ h => one_pos.trans_le h

theorem filterPrimesLeLam (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterPrimes, RMA.radius (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendstoGtMatrix_12 hE a a).eventually_le_const (lt_add_one _), lamStrictBd (S := S)] with p hp pos
  rw [RMA.matEqPow, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

/-- 选取 x 使 S.InlH y x.1。 -/
theorem filterE2 {y : ℕ → S.A.M.F} (adm : S.IntLog y) (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {a}
    (opTgt : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.InlH y x.1 := by
  obtain ⟨c, hc⟩ := filterPrimesLeLam (S := S) hE a
  obtain ⟨x, rep⟩ := adm.idealBd2 ⟨1 + c, by
    filter_upwards [primeLtOne (hc.and (opTgt.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← AGG.res3 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [primeLtOne ((S.lam3.and hE).and
    ((hc.and (opTgt.def (show 0 < ε / 3 by positivity))).and (lamStrictBd (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := distLePow_20 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := distBound_109 (S.A.reduceFil P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [L2F.dist58 (AGG.resEq_20 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end APF.Ultralimits.IsBigAsymptotics
end
end

/- P.M42804 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA IsBigAsymptotics
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem bothLamGt [DecidableEq σ] {Z : σ → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.lam3.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2.1).trans (valEqZero87 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (mat149 ha hb)).trans
      (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((isLittleOZeroMono (both.mono fun p hp => single23 hp.1 hp.2.1 q t)).trans
      (rootFilterPrimesGt (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (isLittleOZeroMono (both.mono fun p hp => (single23 hp.1 hp.2.2 q t).symm))

private theorem polynomialEqEqRes [DecidableEq σ] {Z : σ → smVarieties} {E} (hE : R.FilterPrimesPrimes Z E) {x : S.X} {a}
    (h : S.KillingSm x fun p => S.ζ p (E p) a) (g : ProjVarsAux) :
    S.KillingSm (g • x) fun p => S.ζ p (fun α => moveVar (g p.1) (E p α)) a :=
  (h.valStrictBd g).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp => hp.1.zMod_5 _ a (g p.1) hp.2))

theorem singleGt_2 {Z : smVarieties} {z} (h : R.MesUnif Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.logLeRk2 z ∧
    ∀ E, R.FilterPrimesPrimes (fun _ : Unit => Z) E → S.KillingSm x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, opTgt⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := filterE2 adm hat.1 opTgt
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hL.1 h.1 (UFTopUnif.LocMeasureCond_2.monoNonneg hL h)
  refine ⟨g • x, (S.antisymmInvSmulSmulEq g x).trans_le ((S.csInfLeInlCondLe rep).trans height), fun E hE => ?_⟩
  exact (S.polynomialEqEqRes hat ⟨y, rep, opTgt⟩ g).congr (S.bothLamGt ((hat.smul hL.1 g).fEqIsBigO hg) hE _)

/-- 构造满足和式条件的 x。 -/
private theorem overEq [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {E} (hE : R.FilterPrimesPrimes Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.logLeRk2 (z q.1)) ∧ S.KillingSm x fun p => S.ζ p (E p) a := by
  have both := S.lam3.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, polynomialEqEqZero.congr (isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2).symm))⟩
    simpa using (S.natAbsEqMul2 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, submatAux⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨(APF.Ultralimits.MetricCone.box x y), (S.addBound_47 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (submatAux.box ry).congr (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, submatAux⟩ := S.singleGt_2 (h q.1) q.2
    refine ⟨t • x, ?_, ((submatAux _ (hE.comp (only q.1))).smul t).congr (isLittleOZeroMono (both.mono fun p hp => ?_))⟩
    · rw [S.natAbsEqMul2, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← single23 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem locAux_43 {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem overEqUnfoldGt [DecidableEq σ] {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) {E} (hE : R.FilterPrimesPrimes Z E) (a) :
    S.KillingSm (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.overEq (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hEImpl, red⟩ := good.2.choose_spec
    exact red.congr (S.bothLamGt (subsingletonElimAux_3 _ _ hEImpl) hE a)
  · exact absurd ⟨locAux_43 h, x, E, subsingletonElimAux_3 _ _ hE, hx⟩ good

private theorem aEqZero_7 {Z : σ → smVarieties} (hi : ¬ R.MeasureUniformOnCond_2 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UFTopUnif.FilterPrimesPrimes.primesIffFEq _ _ _ (_) _ _ hE l)

theorem combEq_2 [DecidableEq σ] (Z : σ → smVarieties) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) :
    ∃ c : CombAddEqMatrixCombData S.X (σ × Fin R.n) (cardEqT σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have both := S.lam3.and hE.1
  have red := S.overEqUnfoldGt h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2))).isomorphicA
      ((red a).box (red b))
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.smul _ t a hp.2))).isomorphicA ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendstoGtLim (red b)) (tendstoGtMatrix_12 hE.1 a b)
theorem locLamGt (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.MesUnif (Z α) z)
    (hi : R.MeasureUniformOnCond_2 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  exact ((S.overEqUnfoldGt h hE a).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).isomorphicA (S.overEqUnfoldGt (fun β => h (e β)) (hE.comp e) _)
theorem impSmulGt (Z : σ → smVarieties) (g : ProjVarsAux) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (g • Z α) z := fun α => (h α).imp fun z hz => UFTopUnif.LocMeasureCond_2.smul hz g
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.polynomialEqEqRes hE (S.overEqUnfoldGt h hE a) g).isomorphicA (S.overEqUnfoldGt h' (hE.smul (locAux_43 h) g) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 (locAux_43 h') (locAux_43 h) (UFTopUnif.zeroGtCongrGt (locAux_43 h) g))]
    have zero : S.filterAux_13 g 0 = 0 := by simpa only [RMA.zero_smul'] using S.filterEq_7 g 0 0
    exact Subtype.ext zero
theorem impLocEq (Z Z' : σ → smVarieties) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.RealCond_2 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (Z' α) z := fun α => (h α).imp fun z hz =>
    UFTopUnif.LocMeasureCond_2.monoValueNonneg_2 hz (fun _ => l α) (UFTopUnif.monoValueNonneg_3 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.overEqUnfoldGt h hE a).isomorphicA (S.overEqUnfoldGt h' (hE.fEqIsBigO e) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 l (locAux_43 h) (UFTopUnif.monoValueNonneg_3 (locAux_43 h) l e).symm)]
theorem updateEq_2 [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) (a) (hNeA : α ≠ γ)
    (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) (hβ : R.FilterExp2 β) (bothAux_3 : R.FilterExp2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z)
    (hl : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have h' : ∀ δ, ∃ z, R.MesUnif (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.overEqUnfoldGt h' (hE.mvPDvdEval hNeA hβ h0) a).congr (isLittleOZeroMono ?_)).isomorphicA (S.overEqUnfoldGt h hE a)
  filter_upwards [S.lam3, hE.1, IdxDiscrete.filterPrimesIsUnit hβ h0] with p hζ hu unit using hζ.mvPDvdEval _ a α γ _ _ hNeA unit hu hl
theorem mulBoundAux_50 (Z : smVarieties) (z) (a : Fin R.n → ℝ≥0) (h : R.MesUnif Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n S.κ a * R.logLeRk2 z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow h.1 (UFTopUnif.LocMeasureCond_2.cardCompTendsto h)
  obtain ⟨x, hx, red⟩ := S.overEq (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.overEqUnfoldGt (fun _ => ⟨z, h⟩) hE _).isomorphicA red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, eNNRealLeMetric, Finset.sum_mul, mul_assoc]
end IndepH

end APF.Ultralimits
end
end

/- P.M45997 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 用极限定义 valLePow3。 -/
abbrev valLePow3 : LimitGeometry R where
  X := S.X
  isoWithEq g x y := Subtype.ext (S.filterEq_18 g x.1 y.1)
  projectiveVarieties_8 g t x := Subtype.ext (S.filterEq_7 g t x.1)
  mat11 g x y := S.matrixEq_389 g x.1 y.1
  D := S.D
  valNonneg4 := S.valNonneg4
  natAbsEqMul2 := S.natAbsEqMul2
  antisymmInvSmulSmulEq := S.antisymmInvSmulSmulEq
  lowerSemicontinuousAux := S.lowerSemicontinuousAux
  bdd := S.isBddGtFm
  clip := S.inlLeDist
  hClipMemBdd a x := S.filterMemLam a x.1 x.2
  repLeastLe := S.repLeastLe
  shortLipschitzWithLe := S.shortLipschitzWithLe
  tendstoGtAtTop_11 := S.tendstoGtAtTop_11
  bdd_smul _ t _ h := lam5.smul h t
  κ := S.κ
  hValuePos_7 := S.hValuePos_7
  K := S.K
  combEq_2 := S.combEq_2
  locLamGt := S.locLamGt
  impSmulGt := S.impSmulGt
  impLocEq := S.impLocEq
  updateEq_2 := S.updateEq_2
  mulBoundAux_50 := S.mulBoundAux_50
  B 𝔭 := (S.surjIffVal 𝔭).B
  ν 𝔭 := (S.surjIffVal 𝔭).ν
  limTop 𝔭 := (S.surjIffVal 𝔭).limTop
  subgroupEquiv_5 _ g x h := (S.bGt h).subgroupEquiv_5 g x
  hDistBound _ x y h := (S.bGt h).hDistBound x y
  hDistEq_3 _ x h := (S.bGt h).hDistEq_3 x
  distZero _ x h := (S.bGt h).distZero x
  valueEqZero_54 _ x h := (S.bGt h).valueEqZero_54 x
  natAbsEqMul _ t x p h := (S.bGt h).natAbsEqMul t x p
  subgroupEquiv_6 _ g x p h := (S.bGt h).subgroupEquiv_6 g x p
  subLeDist_3 _ x y p q h := (S.bGt h).subLeDist_3 x y p q
  matrixBound_9 _ x z h := (S.bGt h).matrixBound_9 x z
  hDistBound_4 _ x p h := (S.bGt h).hDistBound_4 x p
  col := S.depthBound_5
  distLeE := S.distLeE
end IndepH

end APF.Ultralimits
end
end

/- P.M31496 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits
open RMA

namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)

abbrev sa3 : Type := ℕ → S.A.M.Sub Unit

theorem subGt : ∃ (N : Type) (_ : CRL N), Nonempty (CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) N) :=
  CRL.subGt R.U _ 1 fun _ => S.A.mass.le

def SubGtCarrier : Type := S.subGt.choose

instance : CRL S.SubGtCarrier := S.subGt.choose_spec.choose

def hyperfilterNeMul : CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) S.SubGtCarrier := S.subGt.choose_spec.choose_spec.some

abbrev idlInc : LatticeHom S.sa3 S.SubGtCarrier := S.hyperfilterNeMul.cls

theorem idealInc (T T' : S.sa3) : S.idlInc (T ⊔ T') = S.idlInc T ⊔ S.idlInc T' := S.idlInc.map_sup' _ _

theorem idealInc2 (T T' : S.sa3) : S.idlInc (T ⊓ T') = S.idlInc T ⊓ S.idlInc T' := S.idlInc.map_inf' _ _

def matAckMem (T : S.SubGtCarrier) : S.sa3 := (S.hyperfilterNeMul.surj T).choose

theorem idealInclusionEqT (T : S.SubGtCarrier) : S.idlInc (S.matAckMem T) = T := (S.hyperfilterNeMul.surj T).choose_spec

def hySumMem (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def supId (x : S.X) : L2F S.SubGtCarrier := S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem (S.rep x))

structure mat24 (T : S.sa3) : Prop where
  word : ∀ i, S.A.StepGen (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def lamAbs (T : S.sa3) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • L2F.ofLatEl (T i)).shift (-(⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ))

open Classical in
def isAlgIsRing (T : S.sa3) : S.X := if h : ∃ x : S.X, S.InlH (S.lamAbs T) x.1 then h.choose else 0

def rHEqSupp (T : S.sa3) : ℝ := ultralimit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : UFTopUnif) : valSr := .inf (u₀ R)

def indepCond (x z : S.X) : ℝ := S.valLePow3.limTop (P₀ R) x (S.valLePow3.ν (P₀ R) z)

def matrixPowerSeries (z : S.X) (T : S.sa3) : ℝ := S.rHEqSupp T + S.indepCond (S.isAlgIsRing T) z

def valPrimes (z : S.X) (T : S.sa3) : Prop := S.mat24 T ∧ S.matrixPowerSeries z T = 0

def withZeroMultiplicative (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)

def logRel (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.realize ℓ U) ((S.A.pl ℓ).T.subA (φ * m.factorization ℓ) (S.A.realize ℓ U'))).toReal

def lengthA (u : ℕ → ℕ) (g : ℝ) (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev arithmeticActionSubring : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure SubalgebraMatrixTendstoLamData (T : S.sa3) (V : S.arithmeticActionSubring) : Prop where
  tm : S.mat24 T
  opTgt : Tendsto (fun p : ℕ × Nat.Primes => RLat.rkDist (S.A.red p.2 (T p.1)) (V p)) R.filterPrimes (𝓝 0)

end IndepH

def StepCond_4 {L : Type*} [CRL L] (y y' : L2F L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end APF.Ultralimits
end
end

/- P.M82282 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.L2F
open RMA
variable {L : Type*} [CRL L] {T K : L} {x : L2F L} {c : ℝ}

private theorem stepBoundAux_41 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ofLatEl T).step a ⊓ (ofLatEl K).step b ≤ (ofLatEl (T ⊔ K)).step a ⊓ (ofLatEl (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((ofLatEl T).anti h)).trans ?_)
  · simp only [stepEqBot2]
    split_ifs <;> simp
  · simp only [stepEqBot2]
    split_ifs <;> simp

theorem iInfMonoEq (T K : L) : (APF.RMA.box (ofLatEl T) (ofLatEl K)) = (APF.RMA.box (ofLatEl (T ⊔ K)) (ofLatEl (T ⊓ K))) := by
  refine xEqY7 (fun c => ?_) ?_
  · rw [stepEqIcc, stepEqIcc]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (stepBoundAux_41 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact stepBoundAux_41 K T h
  · simp only [addE, matIdEq, RLat.val_sup_add_val_inf, le_refl]

end APF.L2F

namespace APF.Ultralimits
open RMA RLat

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}

theorem oneEq_61 : APF.totalRank S.SubGtCarrier = 1 :=
  tendsto_nhds_unique S.hyperfilterNeMul.tendstoGtLam4 (by simpa only [TransIsLtOne.matE7] using tendsto_const_nhds)

private theorem distEq_160 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.hySumMem y i) (S.hySumMem y' i) = dist (y i) (y' i) / S.lam i := by
  rw [hySumMem, hySumMem, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem matrixEq_551 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    RMA.cPair (S.hySumMem y i) (S.hySumMem y' i) = RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [hySumMem, hySumMem, mat4, matE2, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem lamEq_87 (y : ℕ → S.A.M.F) (i : ℕ) : (S.hySumMem y i).mom1 = (y i).mom1 / S.lam i := by
  rw [hySumMem, L2F.mul2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem stepEq_64 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.hySumMem y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [hySumMem, L2F.stepBd ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem lowIntFilterUpwards {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    L2F.FilterDist R.U (S.hySumMem y) := by
  refine .lowInt (a + 1) ?_
  filter_upwards [h, S.lamBound_3] with i hi h₁
  refine ((hi.exComputableCase.smul _).mono ?_).lamE2
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem InlH.lamGt (h : S.InlH y x.1) : L2F.FilterDist R.U (S.hySumMem y) := by
  refine .rootFilter fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, lab⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.hySumMem y', lowIntFilterUpwards lab, ?_⟩
  simp only [distEq_160]
  exact (h.tendstoGtDist rep).eventually_le_const close

theorem InlH.supEqEq_11 (h : S.InlH y x.1) : L2F.FilterDist R.U (S.hySumMem y) ∧ S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem y) = S.supId x := by
  refine ⟨h.lamGt, dist_eq_zero.1 ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtDist h.lamGt (InlH.lamGt (S.inlCondRep x))
  simp only [distEq_160] at lim
  exact (tendsto_nhds_unique lim (h.tendstoGtDist (S.inlCondRep x))).trans (dist_self _)

theorem supEq_8 : MetricSpaceMatrixSlData S.supId := by
  refine ⟨fun x z => ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtLim (InlH.lamGt (S.inlCondRep x)) (InlH.lamGt (S.inlCondRep z))
  simp only [matrixEq_551] at lim
  exact tendsto_nhds_unique lim (InlH.tendstoGtLim (S.inlCondRep x) (S.inlCondRep z))

theorem supEqEqZero (x : S.X) : (S.supId x).mom1 = 0 := by
  have lim := S.hyperfilterNeMul.tendstoGtLim2 (InlH.lamGt (S.inlCondRep x))
  simp only [lamEq_87] at lim
  exact tendsto_nhds_unique lim (S.inlCondRep x).1.mean.tendsto_div_nhds_zero

theorem injSup : Function.Injective S.supId := fun x z h =>
  dist_eq_zero.1 (by rw [← supEq_8.distEq_32, h, dist_self])

private theorem monotoneInc (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.idlInc T ≤ S.idlInc T' :=
  S.hyperfilterNeMul.clsIffTendsto.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (relEqZero hi).symm))

theorem InlH.idealInclusionLeCls (h : S.InlH y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.idlInc (fun i => (y i).step (b i)) ≤ (S.supId x).step β := by
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine le_iInf₂ fun c hc => monotoneInc ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem InlH.supEqLeIdealInclusion (h : S.InlH y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.supId x).step β ≤ S.idlInc fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine (iInf₂_le c hc').trans (monotoneInc ?_)
  filter_upwards [hb.eventually_le_const hc, S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem cLeLam_2 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendstoGtLam_3.atTop_mul_atTop₀ UFTopUnif.tendstoFilter).eventually_ge_atTop c

private theorem mat24.filterLeDeg (h : S.mat24 T) (h' : S.mat24 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', cLeLam_2 (S := S) 4] with i hi hi' four
  have main := S.d.degBd (h.word i) (h'.word i)
  have polyMvP2 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem mat24.smEqTop (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊔ T') :=
  ⟨fun i => AGG.smsSup (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (AGG.smsInf (h.word i) (h'.word i))))⟩

theorem mat24.degLeN (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊓ T') :=
  ⟨fun i => AGG.smsInf (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (AGG.smsSup (h.word i) (h'.word i))))⟩

private theorem mat24.filterLeLam (h : S.mat24 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem mat24.tendstoGtDeg (h : S.mat24 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.rHEqSupp T)) := by
  obtain ⟨C, hC⟩ := h.filterLeLam
  refine tendstoTendstoGt R.U (C := C) ?_
  filter_upwards [hC, cLeLam_2 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem ceilNonposOne (U : S.A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by simp), L2F.stepEqBot3 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2F.stepEqBot2, low, high]

private theorem lamMemIcc (T : S.sa3) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FMS.rank (T i) := CRL.padicNonneg (T i)
  have h₁ : FMS.rank (T i) ≤ 1 := (CRL.leTopNonnegLe (T i)).trans_eq (TransIsLtOne.matE7 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem supportMonomLam (T : S.sa3) (i : ℕ) : BinFm.IntStep (S.lamAbs T i) (S.lam i) := by
  have lab := (ceilNonposOne (T i)).smul (S.lam i)
  have shift := lamMemIcc T i
  refine ⟨?_, ?_, lab.exComputableCase.high _ ?_⟩
  · simpa only [lamAbs, Int.cast_neg] using (lab.natAbsA (-⌊(S.lam i : ℝ) * FMS.rank (T i)⌋)).1
  · rw [lamAbs, L2F.natAbsEqStep, L2F.arLeftMat, L2F.zEqCone]
    split_ifs
    · exact L2F.constEqTop2 (by linarith [shift.2])
    · exact L2F.stepEqTop _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem fractEq_2 (T : S.sa3) (i : ℕ) : (S.lamAbs T i).mom1 = Int.fract (S.lam i * FMS.rank (T i)) := by
  rw [lamAbs, L2F.natAbsEqAdd, L2F.mul2, L2F.matIdEq, TransIsLtOne.matE7, Int.fract, FMS.subCardEq,
    NNReal.coe_natCast]
  ring

private theorem lamEq_47 (T : S.sa3) (i : ℕ) : S.d.D (S.lamAbs T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamAbs, S.d.natAbsEqMul2, S.d.degE, NNReal.coe_natCast, mul_neg]

private theorem mat24.wordSmul (h : S.mat24 T) : S.IntLog (S.lamAbs T) := by
  refine ⟨fun i => ((AGG.IsFinGenerated.adjTop (h.word i)).smul _).natAbsA _, ⟨S.lam, supportMonomLam T, TransIsLtOne.lamEqFilter S⟩,
    TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [fractEq_2, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.filterLeLam
    refine .of_bound C ?_
    filter_upwards [hC, TransIsLtOne.lamPos S] with i hi pos
    rw [lamEq_47, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem mat24.inlCond_3 (h : S.mat24 T) : S.InlH (S.lamAbs T) (S.isAlgIsRing T).1 := by
  obtain ⟨w, hw⟩ := h.wordSmul.idealBd2 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (supportMonomLam T i).exComputableCase.filterLeB (Nat.cast_nonneg _) (TransIsLtOne.matE7 S.A).le⟩
  have bdd : w ∈ S.lam5 1 := ⟨_, hw, .of_forall fun i => by simpa using supportMonomLam T i⟩
  have ex : ∃ x : S.X, S.InlH (S.lamAbs T) x.1 := ⟨⟨w, lam5.powDvdIdeal bdd⟩, hw⟩
  rw [isAlgIsRing, dite_eq_left ex]
  exact ex.choose_spec

theorem mat24.negCongrEq (h : S.mat24 T) : S.ht (S.lamAbs T) = -S.rHEqSupp T := by
  refine subEqZeroAbsNonposIffGt (h.tendstoGtDeg.neg.congr' ?_)
  filter_upwards [S.lamBound_3] with i h₁
  rw [lamEq_47, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem mat24.inlCondTransEqLe (h : S.mat24 T) : S.D (S.isAlgIsRing T) ≤ -S.rHEqSupp T := (S.csInfLeInlCondLe h.inlCond_3).trans_eq h.negCongrEq

private theorem natAbsEq_27 (T : S.sa3) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.hySumMem (S.lamAbs T) i =
    (L2F.ofLatEl (T i)).shift (-(((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine L2F.ext (funext fun a => ?_)
  rw [stepEq_64 _ hi, lamAbs, L2F.natAbsEqStep, L2F.natAbsEqStep, L2F.stepBd ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendstoGtLam_29 (T : S.sa3) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.idlInc T))) := by
  have small := TransIsLtOne.tendstoGtLam_5 S (f := fun i => Int.fract (S.lam i * FMS.rank (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.hyperfilterNeMul.tendstoGtTop8 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.lamBound_3] with i h₁
  rw [Int.fract, FMS.subCardEq]
  field_simp
  ring

theorem mat24.supEqEqIdealInclusion (h : S.mat24 T) : S.supId (S.isAlgIsRing T) = (L2F.ofLatEl (S.idlInc T)).negShift := by
  rw [← h.inlCond_3.supEqEq_11.2, S.hyperfilterNeMul.limsupMonoEq (S.lamBound_3.mono fun _ => natAbsEq_27 T),
    (S.hyperfilterNeMul.natAbsEq_18 (S.hyperfilterNeMul.cls3 T).1 (tendstoGtLam_29 T).neg).2, (S.hyperfilterNeMul.cls3 T).2, L2F.negShift,
    L2F.matIdEq]

theorem mat24.matrixEq_370 (h : S.mat24 T) (x : S.X) : MetricCone.matA (S.isAlgIsRing T) x = RMA.cPair (L2F.ofLatEl (S.idlInc T)) (S.supId x) := by
  rw [← supEq_8.matA, h.supEqEqIdealInclusion, L2F.negShift, L2F.mat33, supEqEqZero, mul_zero, add_zero]

theorem mat24.distLeIdealInclusion (h : S.mat24 T) (h' : S.mat24 T') : dist (S.isAlgIsRing T) (S.isAlgIsRing T') ^ 2 ≤ rkDist (S.idlInc T) (S.idlInc T') := by
  rw [← supEq_8.distEq_32, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, ← L2F.dist19]
  exact pow_le_pow_left₀ dist_nonneg (L2F.distBd2 oneEq_61 _ _) 2

private theorem addEqNegAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

theorem mat24.supEqBoxEq (h : S.mat24 T) (h' : S.mat24 T') :
    ((APF.Ultralimits.MetricCone.box (S.isAlgIsRing T) (S.isAlgIsRing T')) : S.X) = (APF.Ultralimits.MetricCone.box (S.isAlgIsRing (T ⊔ T')) (S.isAlgIsRing (T ⊓ T'))) := by
  refine injSup ?_
  rw [supEq_8.box, supEq_8.box, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, (h.smEqTop h').supEqEqIdealInclusion, (h.degLeN h').supEqEqIdealInclusion, addEqNegAddRevEq, addEqNegAddRevEq,
    S.idealInc, S.idealInc2, L2F.iInfMonoEq]

end IndepH
end APF.Ultralimits
end
end

/- P.M51086 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.PrimesMass
open TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {k : ℕ}

structure OneMod (E : ℕ → AGG.SuppDeg S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  exIsFac : ∀ i v, (E i).exIsFac v = exMvIdeal (N v)
  adm : ∀ v, S.IntLog fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).sumR : ℝ) ≤ c * S.lam i
  diteEqLeftConstEq : ∀ i, (E i).H = H

theorem lamBd12 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamBound_3 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem lamEqFilter_3 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hJA (by norm_num)).trans (le_abs_self _))

theorem lamEqFilter_2 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hJA (by norm_num)
  have expE := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UFTopUnif.tendstoFilter (R := R))
  exact ((lamEqFilter_3 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (expE.congr_left fun i => by simp only [Function.comp]; ring)

/-- 求出 (fun i => ht (s₁ i, s₂ i)) 的等价表达式。 -/
theorem filterEq_36 {s₁ s₂ : unifOnA} (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, oneBound_6 R] with i h₁ h₂ hJA
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → AGG.SuppDeg S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : unifOnA}

namespace OneMod

theorem filterEq_22 (h : OneMod S E N H c) :
    (fun i => ((E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem logEqFilter (h : OneMod S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).sumR ^ 2 * Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.filterEq_22.trans (lamEqFilter_3 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).sumR) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).sumR)
    rw [h.diteEqLeftConstEq, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.filterEq_22.pow 2).const_mul_left C).mul log)

theorem exMvPEval (h : OneMod S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).saMvP (atTopElim (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (mul160 _ (h.exIsFac i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

/-- 选取 x 使 S.InlH y x.1。 -/
theorem filterE2 (h : OneMod S E N H c) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (E i).sumR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).saMvP (atTopElim (s₁ i, s₂ i)) := hs.mono fun i hi => h.exMvPEval hi.1 hi.2.2
  have fin := fun i => AGG.imSubset (E i).toData (E i).fin (atTopElim (s₁ i, s₂ i))
  have mean : (fun i => ((E i).rHBd (atTopElim (s₁ i, s₂ i))).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).stepVarEq hi, (E i).sum3 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).rHBd (atTopElim (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.logEqFilter S.c₀).add ((h.filterEq_22.pow 2).mul (filterEq_36 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.valNonneg4 (fin i))]
    exact ((S.hA.clsA (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, lab, statement_eq_proof_type⟩ := IndepH.supportMonomEq _ (fun i => (E i).sumR)
    (off.mono fun i hi => ⟨fin i, (E i).stepVarEq hi ▸ (E i).oneInfty hi.1⟩)
    (h.filterEq_22.trans (lamEqFilter S)) mean height
  obtain ⟨x, rep⟩ := adm.idealBd2
    ⟨c, h.range.mono fun i hi => ((lab i).exComputableCase.filterLeB (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.lam5 c :=
    ⟨y, rep, h.range.mono fun i hi => (lab i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, IndepH.lam5.powDvdIdeal bdd⟩, y, rep, statement_eq_proof_type.mono fun i hi => ⟨hi, lab i⟩⟩
end OneMod

abbrev val5 (s₁ s₂ : unifOnA) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev powLeDist (N : Fin k → ℤ) (u : Fin k → S.TorH) (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => oneCl (N v : ZMod p.2)) (fun v => u v p) (oneCl (val5 s₁ s₂ p))

theorem zNeZero3 {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.filterPrimes_2 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem injectiveGtZMod_2 (R : UFTopUnif) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterPrimes, Function.Injective fun v => (N v : ZMod p.2) := by
  have mat15 : ∀ v w, ∀ᶠ p in R.filterPrimes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (zNeZero3 (UFTopUnif.cGt _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (mat15 v)] with p hp v w e
  by_contra hNeA
  exact hp v w hNeA (by rw [Int.cast_sub, sub_eq_zero]; exact e)

/-- 逐步推得S.KillingSm的等式。 -/
theorem OneMod.polyE (h : OneMod S E N H c) (hN : Function.Injective N) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.InlH y x.1)
    (statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i))) :
    S.KillingSm x (powLeDist N (fun v p => S.A.reduceFil p.2 ((E p.1).z v)) s₁ s₂) := by
  choose evalA2 nonneg sum completionE using fun i => S.hA.goodReduction (E i)
  have total := ((h.filterEq_22.const_mul_left 2).mul (h.logEqFilter S.c₀)).trans_isLittleO (lamEqFilter_2 S)
  have small := R.powBoundAux_58 evalA2 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.filterPrimes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (zNeZero3 (h₁.add ((UFTopUnif.cGt (N v)).mul h₂).exAlgClos)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).sumR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.filterEq_22.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoGtLam_2 S) |>.congr_left fun i => pow_one _)
  refine (IndepH.resGt rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendstoFilterPrimes)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, injectiveGtZMod_2 R hN, zNeZero3 h₂ (hs.mono fun _ hi => hi.1),
    R.tendstoFilterPrimes.eventually statement_eq_proof_type, R.tendstoFilterPrimes.eventually (oneBound_6 R)] with p small off inj unit statement_eq_proof_type hJA
  have opTgt := distRes (E p.1) (h.exIsFac p.1) p.2 (fun E' red => (completionE p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : evalA2 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hJA))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_eq_proof_type]
  exact opTgt.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end APF.Ultralimits.PrimesMass
end
end

/- P.M87443 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} {S : IndepH R} {k : ℕ} {x z : S.X} {u h w : S.TorH} {δ μ : ℕ × Nat.Primes → ℝ} {tendstoGtCoeff m : ℝ}

/-- 清除分母后证明极限的比较关系。 -/
private theorem powLeMatrix_23 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w)
    (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterPrimes, k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * idealEqLog z ^ 2 - (m + ε) - k * tendstoGtCoeff * idealEqLog z ≤ matA x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * (m + ε) / k) := by
  have powNeZero : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 ∧
      k * RMA.radius (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * RMA.radius (w p) ≤ RMA.cPair (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [opTgt, norm, c2, R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)] with p opTgt norm c2 one
    exact ⟨by linarith, powLeMat10 hk norm rfl (by rwa [← sub_sub]) opTgt⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendstoGtLam.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendstoGtLam)) (hx.tendstoGtLim hz) (powNeZero.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendstoGtDist hz) bound (powNeZero.mono fun p ⟨pos, _, completionE⟩ => ?_)
    refine (div_le_div_of_nonneg_right completionE pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem comapSmId7 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w) (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterPrimes,
      k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * idealEqLog z ^ 2 - m - k * tendstoGtCoeff * idealEqLog z ≤ matA x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * m / k) := by
  have all := fun ε hε => powLeMatrix_23 hk hx hz opTgt hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tendstoGtCoeff + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendstoGtLam4 (S : IndepH R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => eNNRealLeMetric R.n (S.mvPolynomialIff p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (eNNRealLeMetric R.n S.κ a)) := by
  simp only [eNNRealLeMetric, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _

end APF.Ultralimits.PrimesMass
end
end

/- P.M05683 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} (S : IndepH R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties}
  (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev updateZMod_2 (u : ℤ) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev updateZMod (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : unifOnA}

theorem updateGt_5 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (u : ℤ) :
    R.FilterPrimesPrimes (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.mvPDvdEval hNeA (β := 1) (χ := fun _ => u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)

theorem distBound_135 (hN : Function.Injective N) (u u' : Fin k → S.TorH) (s₁ s₂ : unifOnA) : ∀ᶠ p in R.filterPrimes,
    dist (powLeDist N u s₁ s₂ p) (powLeDist N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      RMA.radius (powLeDist N u s₁ s₂ p) ≤ ∑ v, RMA.radius (u v p) :=
  (injectiveGtZMod_2 R hN).mono fun p hp =>
    distBd22 p.2 (injGtMod.comp hp) (fun v => u v p) (fun v => u' v p) (oneCl (val5 s₁ s₂ p))

theorem univBd2 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.filterPrimes,
    RMA.radius (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) ≤ k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [distBound_135 S hN (fun v => updateZMod_2 S E α γ w (N v)) 0 s₁ s₂, S.lam3,
    eventually_all.2 fun v => (updateGt_5 hE hNeA (N v)).1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1] with p evalBd zeta node point
  refine evalBd.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem updateZModBound (hn : 0 < R.n) (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
    k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) ^ 2 -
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

/- P.M59858 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA PrimesMass
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
structure ProjectiveVarietiesRealCondData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjVarsAux
  oneBound_33 : ∀ v, N v = 0 → g v = 1
  hRealCondGt : ∀ v δ, R.RealCond_2 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : unifOnA) • Z γ) δ)
  mvPolyAux_7 : ℕ → S.A.M.F
  rep : S.InlH mvPolyAux_7 (S.inlLeDist a (S.K Z w)).1
  ht : S.ht mvPolyAux_7 ≤ S.D (S.K Z w)
  E : ℕ → AGG.SuppDeg S.A k
  exIsFac : ∀ i v, (E i).exIsFac v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • mvPolyAux_7 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  diteEqLeftConstEq : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

/-- 选取 g 使 (u = 0 → g = 1)。 -/
private theorem logBd8 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjVarsAux, (u = 0 → g = 1) ∧
      ∀ δ, R.RealCond_2 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have statement_eq_proof_type : Z α + (fun _ => u : unifOnA) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [statement_eq_proof_type, Function.update_eq_self, one_smul]
    exact .reflA _
  · have small : R.BelowA (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (hZImpl.addGtLog γ).finEqRk.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
      refine measureReal_mono ?_
      intro ω hω
      change |(u : ℝ)| * Real.exp (z α i) / R.J i < |((u * Z γ i ω : ℤ) : ℝ)| at hω
      change Real.exp (z γ i) < |(Z γ i ω : ℝ)|
      refine lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨hElimGt, law⟩ := UFTopUnif.updateGt_3 hZImpl α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ hNeA.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hZImpl.1 hElimGt.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

/-- 化简后得到关于Nonempty的断言。 -/
theorem logBoundRep (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.ProjectiveVarietiesRealCondData Z α γ w k N a) := by
  choose g oneBound_33 hRealCondGt using fun v => logBd8 hZImpl hNeA hz (N v)
  obtain ⟨y, rep, least⟩ := S.inlCondEq (S.K Z w)
  obtain ⟨mvPolyAux_7, coeffEqAeval, height, -, lab⟩ := rep.inlLeDist a
  let D : ℕ → BinFm.Data S.A.M k := fun i =>
    { g := fun v => matZ ℚ (exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v v' h => by simpa [matZ] using hN.ne h.symm
      z := fun v => g v i • mvPolyAux_7 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => TransIsLtOne.mapTopBot (lab i) (g v i) }
  let E : ℕ → AGG.SuppDeg S.A k := fun i =>
    { D i with
      exIsFac := fun v => exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (coeffEqAeval.1.fin i).valStrictBd (g v i)
      H := Finset.univ.sup fun v => maxAbs (exMvIdeal (N v))
      bound := fun v => Finset.le_sup (f := fun v => maxAbs (exMvIdeal (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, oneBound_33, hRealCondGt, mvPolyAux_7, coeffEqAeval, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace ProjectiveVarietiesRealCondData
variable {S} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)

private theorem inlCondGt_2 (v : Fin k) : S.InlH (fun i => (F.E i).z v) (F.g v • S.inlLeDist a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.valStrictBd (F.g v)).1

private theorem oneInf : OneMod S F.E N F.H (k * (2 * a + 1)) where
  exIsFac := F.exIsFac
  adm v := (F.inlCondGt_2 v).1
  range := (lamBd12 S (2 * a)).mono fun i hi => by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  diteEqLeftConstEq := F.diteEqLeftConstEq

private theorem updateZMod_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) (v : Fin k) :
    S.KillingSm (F.g v • S.K Z w) (updateZMod_2 S E α γ w (N v)) := by
  rw [S.impSmulGt Z _ w fun δ => ⟨_, hZImpl.addGtLog δ⟩]
  exact S.overEqUnfoldGt (fun δ => ⟨_, (hZImpl.smul (F.g v)).addGtLog δ⟩)
    ((updateGt_5 hE hNeA (N v)).fEqIsBigO fun δ => (F.hRealCondGt v δ).symm) w

private theorem tendstoGtDist_12 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p)) / S.lam p.1) R.filterPrimes
      (𝓝 (k * dist (S.K Z w) (S.inlLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p => dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p) / S.lam p.1)
      R.filterPrimes (𝓝 (dist (S.K Z w) (S.inlLeDist a (S.K Z w)))) := fun v =>
    ((S.valLePow3.distEq_85 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (resGt (F.inlCondGt_2 v)).tendstoGtDist (F.updateZMod_3 hZImpl hNeA hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v

private theorem tendstoGtRes_2 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterPrimes (𝓝 (k * idealEqLog (S.inlLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.filterPrimes (𝓝 (idealEqLog (S.inlLeDist a (S.K Z w)))) := fun v => by
    rw [idealEqLog, ← S.valLePow3.distEq_85 (F.g v), S.valLePow3.valEqZero4]
    exact (resGt (F.inlCondGt_2 v)).tendstoGtLam
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
end ProjectiveVarietiesRealCondData

/-- 逐步推得 let z₀。 -/
theorem distInlCond (hn : 0 < R.n) (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
    (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : unifOnA) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ lowOnePt, R.MesUnif (s₂ • Z α + s₁ • Z γ) lowOnePt) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) ∧
      k * idealEqLog z₀ ^ 2 - m - k * tendstoGtCoeff * idealEqLog z₀ ≤ idealEqLog x * idealEqLog z₀ ∧ idealEqLog x ≤ k * idealEqLog z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ tendstoGtCoeff + √(2 * m / k) := by
  intro z₀ tendstoGtCoeff m
  have unit := hs.mono fun _ hi => hi.1
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 evalEqZero_3.2
  obtain ⟨x, y, rep, fibre⟩ := F.oneInf.filterE2 h₁ h₂ hs
  have hx := F.oneInf.polyE hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.KillingSm _ (updateZMod S E α γ w s₁ s₂) := S.overEqUnfoldGt (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL).1 (hE.mvPDvdEval hNeA h₂ unit) w
  have norm : idealEqLog (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = idealEqLog z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk]
    exact (S.valLePow3.matrixEqMin (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL) w w).trans (S.valLePow3.matrixEqMin evalEqZero_3 w w).symm
  have evalBd := distBound_135 S hN (fun v p => S.A.reduceFil p.2 ((F.E p.1).z v)) (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, opTgt⟩ := comapSmId7 hk hx hz (evalBd.mono fun _ hp => hp.1) (F.tendstoGtDist_12 hZImpl hNeA hE)
    (by simpa only [← sub_div] using (tendstoGtLam4 S fun j => w (α, j)).sub (tendstoGtLam4 S fun j => w (γ, j)))
    (univBd2 S w hE hNeA hN h₂ unit) (updateZModBound S w hn hE hNeA hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, opTgt⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (MetricCone.matLeMul _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendstoGtLam F.tendstoGtRes_2 (evalBd.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.shortLipschitzWithLe a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end IndepH

end APF.Ultralimits
end
end

/- P.M69696 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits.InfLeSupIsLat
open RMA

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

/-- 改写后证明和式的比较关系。 -/
private theorem iocBound_15 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => hZImpl.anti h) fun h => hZImpl.anti h
  have main := NumRk10.iocBd hY hZImpl (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem iocEq_20 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (iocBound_15 hY hZImpl h0 hc χ h₀)
  have neg := iocBound_15 hY hZImpl h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem iocEq_21 (h : BinFm.IntStep y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

/-- 逐步推得和式的归属条件。 -/
theorem iocEq_11 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((APF.RMA.box y y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := suppMonomialIff.2 (h.mono (Nat.le_add_right ρ ρ'))
  have hMsE := suppMonomialIff.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.stepEqTop3 one_pos floor.le
  obtain ⟨hZImpl, top'⟩ := hMsE.stepEqTop3 one_pos floor.le
  have merge := iocEq_20 hY hZImpl (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.stepEqIcc one_pos hMsE i
  simp only [floor] at conv
  simp only [NumRk10.conv, ← conv] at merge
  have wide := iocEq_21 h φ ρ'
  have hIocEqEq_4 := iocEq_21 h' φ ρ
  have hIocEqEq_3 := iocEq_21 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at hIocEqEq_4
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hIocEqEq_3
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, hIocEqEq_4, hIocEqEq_3] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

end OneMod

section BdH
variable {L : Type*} [CRL L] {y y' w w' : L2F L}

def Step5 (w y : L2F L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem Step5.stepCond_7 (h : Step5 w y) (h' : Step5 w' y') (hc : StepCond_4 y y') : StepCond_4 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem Step5.natAbsA (h : Step5 w y) (c : ℝ) : Step5 (w.shift c) y := fun a => h (a - c)

theorem stepCond_21 (y : L2F L) (a : ℝ≥0) : Step5 (y.truncate a) y := fun b => by
  rw [L2F.stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem stepCond_11 (y : L2F L) (t : ℝ≥0) : Step5 (t • y) y := fun b => by
  rw [L2F.arLeftMat, L2F.zEqCone, L2F.constEqBot]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem stepCond_14 {U U' : L} (h : U' ≤ U) : StepCond_4 (L2F.ofLatEl U) (L2F.ofLatEl U') := fun a b => by
  rw [L2F.stepEqBot2, L2F.stepEqBot2]
  split_ifs <;> simp [h]
end BdH

section HyperbolicPoints
variable {A : AGG} (d : ArakDeg A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem iocEq_5 (xEqZero : A.IsFinGenerated y) (h : BinFm.IntStep y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.trivE, d.trivEqDeg] using d.ioc2 (AGG.CharZeroInj.triv A) xEqZero h

theorem addBound_47 (xEqZero : A.IsFinGenerated y) (closeA : A.IsFinGenerated y') (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') :
    d.D (APF.RMA.box y y') = d.D y + d.D y' := by
  rw [iocEq_5 d (xEqZero.box closeA) (h.box h'), iocEq_5 d xEqZero h, iocEq_5 d closeA h', iocEq_11 h h' hc, neg_add]

theorem logBoundEq_4 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.logBd16 (APF.RMA.box y y') z (ρ + ρ') r t = d.logBd16 y z ρ r t + d.logBd16 y' z ρ' r t :=
  iocEq_11 h h' hc fun U =>
    d.suppGtLog (AGG.sub37 z r) (mat110 t r) U - FMS.rank U * (z.mom1 * Real.log |(t : ℝ)|)

theorem scalarColumnImageEq_10 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.scalarIm ℓ (L2F.ofLatEl U) (L2F.ofLatEl U') = A.locJoinDefect ℓ U U' := by
  have m := suppMonomialIff.2 (ceilNonposOne U)
  have m' := suppMonomialIff.2 (ceilNonposOne U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have hIccEq_5 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [AGG.scalarEqIoc ℓ one_pos m m']
  simp only [m.stepEqIcc one_pos m', div_one, Nat.floor_natCast, levels, hIccEq_5]
  norm_num [L2F.stepEqBot2, AGG.subEqBot, AGG.locJoinDefect]
  rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, sup_comm U', sup_comm (A.realize ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem primesLogEqDeg {U U' : A.M.Sub Unit} (h : A.StepGen U) (h' : A.StepGen U') (t : ℝ≥0) (c c' : ℝ) :
    d.primesLog ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U') := by
  have box : (APF.RMA.box ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c')) =
      (t • (APF.RMA.box (L2F.ofLatEl (U ⊔ U')) (L2F.ofLatEl (U ⊓ U')))).shift (c' + c) := by
    rw [L2F.natAbsE2, boxMidEqL, L2F.natAbsE2, boxMidEqL, L2F.natAbsE, ← boxE, L2F.iInfMonoEq]
  have chain := addBound_47 d (AGG.IsFinGenerated.adjTop (h.sup h')) (AGG.IsFinGenerated.adjTop (h.inf h')) (ceilNonposOne _) (ceilNonposOne _)
    (stepCond_14 inf_le_sup)
  simp only [ArakDeg.primesLog, box, d.natAbsEqMul2, chain, d.degE, AGG.scalarColumnImageEq_6, AGG.scalarColumnImageEq_5, scalarColumnImageEq_10,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

/-- 选取 w 使 A.IsFinGenerated w。 -/
theorem distBd29 (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y ρ) (a : ℝ≥0) : ∃ w, A.IsFinGenerated w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate a).negShift ≤ 2 ∧ BinFm.IntStep w (2 * ⌈(a : ℝ)⌉₊) ∧ Step5 w y := by
  have hm := TransIsLtOne.matE7 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.truncate n).mom1
  have mean : |m| ≤ n := TransIsLtOne.subZeroLattice hm (L2F.lowEqLeft y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlLeDist n).natAbsA _, (TransIsLtOne.natAbs5 d _ _).trans_le (d.negLeNegMonoLe xEqZero n),
    ?_, ((TransIsLtOne.lowCeilLe hy n).natAbsA _).mono (by omega), (stepCond_21 y n).natAbsA _⟩
  have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift ≤ 1 := by
    have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).negShift.shift (⌈-m⌉ + m) := by
      rw [L2F.negShift, L2F.natAbsE]
      congr 1
      ring
    rw [e, L2F.dist14 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.truncate n).negShift (y.truncate a).negShift ≤ 1 := by
    refine (L2F.distBd2 hm _ _).trans ((TransIsLtOne.distLeSub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift (y.truncate a).negShift]
end HyperbolicPoints

end APF.Ultralimits.InfLeSupIsLat
end
end

/- P.M22195 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits
open RMA RLat

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}

theorem iocEq_10 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ')
    (hc : StepCond_4 y y') (φ : S.A.M.Sub Unit → ℝ) :
    BinFm.IntStep (APF.RMA.box y y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((APF.RMA.box y y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', InfLeSupIsLat.iocEq_11 h h' hc φ⟩

theorem InlH.addEq_210 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) : S.ht (fun i => (APF.RMA.box (y i) (y' i))) = S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨ρ', lab', -⟩ := h'.1.range
  refine subEqZeroAbsNonposIffGt (((IntLog.tendstoBound_3 h.1).1.add (IntLog.tendstoBound_3 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.addBound_47 S.d (h.1.fin i) (h'.1.fin i) (lab i) (lab' i) hi, add_div]

private theorem InlH.distBd29 (h : S.InlH y x.1) (a : ℕ) : ∃ w, S.InlH w (S.inlLeDist a x).1 ∧
    (∀ i, BinFm.IntStep (w i) (2 * a * S.lam i)) ∧ ∀ i, InfLeSupIsLat.Step5 (w i) (y i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨v, hvAux, le, close, -⟩ := InlH.inlLeDist h a
  choose w fin hD opTgt int steps using fun i => InfLeSupIsLat.distBd29 S.d (h.1.fin i) (lab i) (a * S.lam i)
  have isIntIff : ∀ i, BinFm.IntStep (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (OfBoundTransIsLittleOTheory.cBound_12 hvAux fin isIntIff ?_ (TransIsLtOne.tendstoGtLam_5 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, isIntIff, steps⟩
  · simpa only [Nat.cast_mul] using (TransIsLtOne.lamEqFilter S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).truncate (a * S.lam i)).negShift, close i, opTgt i]
  · filter_upwards [(IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), TransIsLtOne.lamPos S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem tendstoGtLam_30 {w : ℕ → S.A.M.F} (h : S.InlH y x.1) (hw : S.InlH w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, BinFm.IntStep (y i) (ρ i)) (isIntIff : ∀ i, BinFm.IntStep (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.indepCond x z)) := by
  have ok : (P₀ R).SrLam R := valuationSubringEqOne.1
  have lim := (S.infAux_3 ok).logBd16 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, isIntIff i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.logPos_7] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem addEq_452 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.indepCond (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x')) (S.inlLeDist a z) =
      S.indepCond (S.inlLeDist a x) (S.inlLeDist a z) + S.indepCond (S.inlLeDist a x') (S.inlLeDist a z) := by
  obtain ⟨v, hvAux, int, steps⟩ := h.distBd29 a
  obtain ⟨v', hv', isIntIff, steps'⟩ := h'.distBd29 a
  obtain ⟨w, hw, hDistBound_29, -⟩ := (S.inlCondRep z).distBd29 a
  have mulReal : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have fueterPolyaConjectureStatement := tendstoGtLam_30 (x := (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x'))) (hvAux.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (isIntIff i)) hDistBound_29 (fun i => le_of_eq (by ring)) mulReal
  refine tendsto_nhds_unique fueterPolyaConjectureStatement (((tendstoGtLam_30 hvAux hw int hDistBound_29 mulReal mulReal).add
    (tendstoGtLam_30 hv' hw isIntIff hDistBound_29 mulReal mulReal)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.logBoundEq_4 S.d (int i) (isIntIff i) ((steps i).stepCond_7 (steps' i) hi), add_div]

theorem InlH.addEq_196 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) : S.indepCond (APF.Ultralimits.MetricCone.box x x') z = S.indepCond x z + S.indepCond x' z := by
  have bGt := S.bGt (valuationSubringEqOne (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.inlLeDist a x) atTop (𝓝 x) := fun x =>
    (S.tendstoGtAtTop_11 x).comp tendsto_natCast_atTop_atTop
  have point := (bGt.continuousAux_27.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x'))) atTop (𝓝 (APF.Ultralimits.MetricCone.box x x')) :=
    (MetricCone.contGt.tendsto (x, x')).comp (f := fun a : ℕ => (S.inlLeDist a x, S.inlLeDist a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (bGt.tendstoGtLam_9 box point)
    (((bGt.tendstoGtLam_9 (clip x) point).add (bGt.tendstoGtLam_9 (clip x') point)).congr fun a =>
      (addEq_452 h h' hc z a).symm)

private theorem primesNonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem oneLeLam_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.lamBound_22.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem mat24.tendstoGtPrimes (h : S.mat24 T) (h' : S.mat24 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.withZeroMultiplicative T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendstoTendstoGt R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', oneLeLam_4 (S := S)] with i hi hi' one
  have sup := S.d.degBd (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (primesNonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem mat24.valueNonneg_75 (h : S.mat24 T) (h' : S.mat24 T') : 0 ≤ S.withZeroMultiplicative T T' :=
  ge_of_tendsto (h.tendstoGtPrimes h') ((oneLeLam_4 (S := S)).mono fun _ one =>
    div_nonneg (primesNonneg _ _) (by linarith))

private theorem mat24.tendstoGtLam_26 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun i => S.d.primesLog (S.lamAbs T i) (S.lamAbs T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.rHEqSupp (T ⊔ T') + S.rHEqSupp (T ⊓ T') - S.rHEqSupp T - S.rHEqSupp T' - S.withZeroMultiplicative T T')) := by
  refine ((((((h.smEqTop h').tendstoGtDeg.add (h.degLeN h').tendstoGtDeg).sub h.tendstoGtDeg).sub h'.tendstoGtDeg).sub
    (h.tendstoGtPrimes h'))).congr' ?_
  filter_upwards [S.lamBound_3] with i one
  rw [lamAbs, lamAbs, InfLeSupIsLat.primesLogEqDeg S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem natAbsAux_12 (le : T' ≤ T) (i : ℕ) : StepCond_4 (S.lamAbs T i) (S.lamAbs T' i) :=
  ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _).stepCond_7 ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _) (InfLeSupIsLat.stepCond_14 (le i))

theorem mat24.addBound_204 (h : S.mat24 T) (h' : S.mat24 T') (z : S.X) :
    S.matrixPowerSeries z T + S.matrixPowerSeries z T' + S.withZeroMultiplicative T T' ≤ S.matrixPowerSeries z (T ⊔ T') + S.matrixPowerSeries z (T ⊓ T') := by
  have col := depthLeE (c := 1) valuationSubringEqOne.1 rfl (S.valLePow3.ν (P₀ R) z) h.inlCond_3 h'.inlCond_3
    (fun i => (one_mul (S.lam i)).symm ▸ supportMonomLam T i) (fun i => (one_mul (S.lam i)).symm ▸ supportMonomLam T' i)
    (.of_forall fun _ => le_rfl) (h.tendstoGtLam_26 h')
  rw [valuationSubringEqOne.2, one_mul, h.supEqBoxEq h'] at col
  have chain := (h.smEqTop h').inlCond_3.addEq_196 (h.degLeN h').inlCond_3 (.of_forall (natAbsAux_12 inf_le_sup)) z
  change S.indepCond _ z + S.indepCond _ z - S.indepCond _ z ≤ _ at col
  simp only [matrixPowerSeries]
  linarith

/-- 逐步推得条件 S.valLePow3.UFRep。 -/
theorem evalIff (S : IndepH R) : S.valLePow3.UFRep := by
  intro u u' ξ finIdx x z hu hu' e
  have size : R.logLeRk2 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact valuationSubringEqOne.2
  have mvP4 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (valSr.inf u).SrLam R → (𝔡 : ℝ) = (valSr.inf u).depth R →
      (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)) =
        S.infLog (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu hFractionalIdealDistinct_2 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (hFractionalIdealDistinct_2 ▸ hu.2.2 u rfl)).ne'
    rw [S.valuationSubringEq_3 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) valuationSubringEqOne.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← hFractionalIdealDistinct_2, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (valSr.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 hFractionalIdealDistinct_2
  lift (valSr.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with liftValSubring_2 liftValSubring
  rw [hFractionalIdealDistinct_2, liftValSubring]
  refine (mvP4 ξ 𝔡 hu hFractionalIdealDistinct_2).trans (Eq.trans ?_ (mvP4 finIdx liftValSubring_2 hu' liftValSubring).symm)
  rw [show ξ * 𝔡 = finIdx * liftValSubring_2 by exact_mod_cast e]

end IndepH
end APF.Ultralimits
end
end
