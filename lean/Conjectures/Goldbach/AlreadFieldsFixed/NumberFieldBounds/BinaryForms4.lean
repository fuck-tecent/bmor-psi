import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry4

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

/-! 利用二元齐次型的消失阶，比较分式的高度与赋值满足限制的素理想之和。 选取整数环的基，将有理数上的高斯几何和素数处的作用转移到数域。 把整数环上点的消失条件写成格表达式，估计相对维数和系数大小。 -/

/- P.M08232 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP MvPolynomial

def valuationBoundDep (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : Pt p ι (psIdl K fun _ : Fin d => n) :=
  Pt.valBd3 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (aevalId p (fun _ : Fin d => n) K) (Ξ l)

def PrimeCharPCond_89 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : psIdl K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (valuationBoundDep p n K dep Ξ) R) =
      ev K dep (Pt.valBd3 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def PrimeCharPCond_111 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : psIdl K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ smDep p dep K 1 N →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep p (fun _ : Fin d => n) K 1 (e₀ * N)

/-- 要求左端元素属于 smDep4 (fun _ : Fin d => n) K y 1 θ。 -/
def PrimeCharPCond_90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : psIdl K dep),
    (∀ l, dep l ≤ n) → R ∈ smDep4 dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep4 (fun _ : Fin d => n) K y 1 θ

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP MvPolynomial

namespace EndImageCond

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem wittVectorEqEval_4 {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (aevalId p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem wittVectorEq_112 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end EndImageCond

open EndImageCond in
/-- 利用外延性证明条件 PrimeCharPCond_89。 -/
theorem depSubfieldEq : PrimeCharPCond_89 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [wittVectorEqEval_4]
    exact wittVectorEq_112 (fun i => wittVecE2 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, Pt.valBd3,
      WittVector.iterate_frobenius_coeff, Pt.map,
    WittVector.map_coeff, valuationBoundDep, Pt.valBd3, WittVector.iterate_frobenius_coeff, map_pow, hj]

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP MvPolynomial

namespace ArakDeg
open APF.PPM.WCP.ArFm

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WVD.MulSubgroups S} {m : ℕ}
  {σ : Type}

/-- 用归纳法证明关于维特向量的断言。 -/
theorem mvPolyEval_10 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WVD.AnalyticAtH Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  have hc : WVD.AnalyticAtH Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem finsuppEq_72 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : ProjH dep) :
    Finsupp.weight (fun v => (dep3 p n T v : ℤ)) a = (Finsupp.weight (dep3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end ArakDeg

open ArakDeg ArFm in
/-- 改写后证明条件 PrimeCharPCond_111。 -/
theorem depOut_2 : PrimeCharPCond_111 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn powerSeriesCoeff_13 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (dep4 p (fun _ : Fin d => n) K n Finset.univ).F := WVD.monotoneMvP _
  have h : ev K dep (valuationBoundDep p n K dep Ξ) R ∈
      (dep4 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine depMem7 _ hm (fun c => WVD.mvPMem _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeffPow (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) l
        (mvPolyEval_10 hm (fun c => WVD.mvPMem _ c) zero_le_one (fun i => ?_) (powerSeriesCoeff_13 l)) (le_refl j)
      simpa using depMem3 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sumEqFinsupp hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (depIffSupp.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [finsuppEq_72, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP APF.PPM.WCP.ArFm MvPolynomial WVD

namespace Index

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : MulSubgroups S} {m : ℕ}
  {σ : Type}

theorem mvPolyEval_10 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtH Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).ofeqA (add_zero 0)

/-- 用归纳法证明关于维特向量的断言。 -/
theorem mvPolySubmod (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (hu : ∀ i, AnalyticAtH Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtH Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add
        (((mvPolyEval_10 hf hc P).mul (hu i)).ofeqA (zero_add γ))
end surjectiveEqCoeff

theorem valuationBoundEq_42 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : Pt p ι S) : Pt.valBd3 k (Pt.map f z) =
        Pt.map f (Pt.valBd3 k z) := by
  funext l
  ext j
  simp only [coeff22, Pt.map, WittVector.map_coeff, map_pow]

theorem evalEqWittVector {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (Pt.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end Index

open Index in
/-- 逐点验证条件 PrimeCharPCond_90。 -/
theorem depOut : PrimeCharPCond_90 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := dep10 (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotoneMvP _ hxy hQ
  have hK : ∀ c : K, algebraMap K (psIdl K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change algIndepEqZero _ K y (algebraMap K _ c) ∈ (mvP14 K _).F 0
    rw [AlgHom.commutes]
    exact mvPMem _ c
  have hC : ∀ c : K, (C c : psIdl K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : Pt p ι (psIdl K fun _ : Fin d => n) := Pt.valBd3 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) =
      Pt.map (algebraMap K (psIdl K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [evalEqWittVector]
    rfl
  have e : valuationBoundDep p n K dep Ξ =
      Pt.map (algebraMap K _) (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, subE75, e1, valuationBoundEq_42, add_sub_cancel]
    rfl
  have h : ev K dep η (algIndepEqZero dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine depMem7 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeffPow (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine mvPolySubmod hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [Pt.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := depMem9 (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sumEqFinsupp hn]
      exact mul_lt_mul_of_pos_right (depIffSupp5.1 hR a ha) (by positivity)
  rw [dep13, ← e] at h
  refine depIffSupp5.2 fun a ha => ?_
  have h1 := mvPIffSupp.1 h a ha
  have h2 : Finsupp.weight (fun v => -(dep3 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (dep3 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      finsuppEqPow3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory

end

section

open MvPolynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP ConstTuple

/-- 分情况证明 PrimeDepCond_8 B。 -/
theorem depSubfield_3 (h₁ : DepMapCoeffTheory.PrimeCharPCond_89) (h₂ : DepMapCoeffTheory.PrimeCharPCond_111) (h₃ : DepMapCoeffTheory.PrimeCharPCond_90)
    {B : ℕ → ℕ → ℕ → ℕ}
    (normLePow : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : psIdl (ResGeo.PFC p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ smDep4 _ _ (wittVec2 p _ ω) 1 θ) → Q = 0) :
    PrimeDepCond_8 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I _ => ?_
  have hdegAux : D p (ResGeo.PFC p) I Q ∈ smDep p dep (ResGeo.PFC p) 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (ResGeo.PFC p) I Q ∈ smDep4 dep (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - dep l) fun l => eval (wittVec2 p (ResGeo.PFC p) ω) (Ξ l)) 1 θ :=
    fun ω h => depIffSupp5.2 fun a ha => by
      have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
      have h2 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
          suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
      linarith
  have h0 := normLePow d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn powerSeriesCoeff_13 hdegAux)
    fun ω h => h₃ p _ ι dep d n Ξ (wittVec2 p (ResGeo.PFC p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

namespace Arithmetic.WittVan

/-- 把一维消失判据沿维特向量的坐标逐次推广到任意有限维。
这里保留消去前的结论，以便直接对原多项式应用消失判据。 -/
theorem vanishingInDimension (d : ℕ) : PrIsCl3 d := by
  obtain ⟨support, coeff, evalBound⟩ := polynomialSupportBounds
  obtain ⟨ideal, dom, arith, mult⟩ := polynomialIdealBounds
  have hp := hshiftHcoeff (mvPPoly6 mvPMvP asSumMem leftNeZeroRightNeZeroMul2
      (hnormHcomapEq cardinalLeMvP finIffFg)) coeff
  have hz := evalBound hp (dvdTwo support leftNeZeroRightNeZeroMul2 idealSubsetSpan
      dom hp ideal (arith dom) mult)
  exact wittSupp amEquiv (leRflCastNonneg hz ideal monicEliminationBounds.1) d

end Arithmetic.WittVan

namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

open APF.PPM.WCP in
theorem minGt_2 : PrimeDepCond_8 fun d n M =>
    min (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) := by
  refine depSubfield_3 DepMapCoeffTheory.depSubfieldEq DepMapCoeffTheory.depOut_2 DepMapCoeffTheory.depOut fun d n M p _ => ?_
  rcases le_total (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => WittVan.vanishingInDimension d n M p hp _ θ Q hθ
      (depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstTuple.qEqZero_4 d n M p hp _

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end

/- P.M36672 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

namespace NumFieldInfinitePlaceCond_10

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem idealNeBot {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem idealStrictBound_2 {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := idealNeBot (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem idealNeZero_5 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (idealNeBot hb)

theorem fractionalIdealEqIdeal (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

/-- 逐步推得绝对范数的等式。 -/
theorem infinitePlaceEqIdeal (hP : Arithmetic.BinaryForms.NumFieldFinrankCond_40) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (idealStrictBound_2 hb)]

theorem mulEq_747 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (idealNeZero_5 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end NumFieldInfinitePlaceCond_10

open NumFieldInfinitePlaceCond_10 in
/-- 逐步推得条件 NumFieldInfinitePlaceCond_10。 -/
theorem infinitePlaceMax (hB : NumFieldFractionalIdealCond) (hP : Arithmetic.BinaryForms.NumFieldFinrankCond_40) (hC : NumFieldLogCond_3) :
    NumFieldInfinitePlaceCond_10 := by
  intro F _ _ a b hb
  have hμ : 0 < finrankExp F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (idealNeZero_5 hb)) (fun w => Real.exp_pos _)
    (by rw [fractionalIdealEqIdeal, infinitePlaceEqIdeal hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := mulEq_747 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have hHbounds : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have evalEqNatDegree : ∀ w : InfinitePlace F, Real.exp
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← evalEqNatDegree w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have hdivAux : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, hHbounds, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ hHbounds
    rw [hdivAux] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        logAux_25 F + AbcStatement.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = logAux_25 F + AbcStatement.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, logAux_25]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (logAux_25 F + AbcStatement.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

section primeAlgNumbers
variable {F : Type} [Field F] [NumberField F]

private theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem logBound_258 {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ varLocalHeight x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((houseBound w _).trans (le_max_right _ _))

private theorem lBound_17 {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : varLocalHeight x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem normInfinitePlace (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem infinitePlaceEqLog {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [normInfinitePlace, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end primeAlgNumbers

/-- 清除分母后证明条件 NumFieldLogCond_6。 -/
theorem hrLog (hB : NumFieldFractionalIdealCond) (hC : NumFieldLogCond_3) (hL : NumFieldNormFinrankCond) :
    NumFieldLogCond_6 := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, coeffFinsupp_4, -, -, -⟩ := hC F
  obtain ⟨hA0Aux, hAle, -, -, hLogEqBy_106⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < finrankExp F := by linarith
  have hℓ : logAux_25 F = Real.log 3 + Real.log (finrankExp F) := by
    unfold logAux_25
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have hLogEq_23 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  have hLogEq_5 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hValueNonneg_25 : 0 ≤ logAux_25 F := by linarith
  set A := logNorm y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have hrgImpl : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
      infinitePlaceEqLog hy, hLogEqBy_106, hm, sub_self, zero_div]
  have hprodA : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [hprodA, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, finrankExp F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * finrankExp F * Real.exp (g w) at hb
  have finsuppStrictBd : InfinitePlace F := Classical.arbitrary _
  have hValEq_13 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using hValEq_13 finsuppStrictBd
  have hLogBound_62 : ∀ w : InfinitePlace F, Real.log (finrankExp F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ logAux_25 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), logAux_25, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (hValEq_13 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * finrankExp F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult), ← hprodA,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * finrankExp F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have hMulEq_44 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [hMulEq_44] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws finsuppStrictBd
  have hValueNonneg_2 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have logAux_155 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * logAux_25 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : logAux_25 F = Real.log (3 * finrankExp F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, lBound_17 hs0 (by linarith) logAux_155, ?_, ?_⟩
  ·
    have filter54 : β ≠ 0 := by exact_mod_cast hβ'
    have hL0Aux : 0 ≤ logAux_25 F + (varLocalHeight y - A) / r := add_nonneg hValueNonneg_25 (div_nonneg (by linarith) hr'.le)
    have h := lBound_17 filter54 hL0Aux fun w => by
      have h1 : g w ≤ (varLocalHeight y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [logBound_258 hy w]) hr'.le
      linarith [(hLogBound_62 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have hPowNeMulNeZero : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ hValueNonneg_2)
    refine lBound_17 hPowNeMulNeZero (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hInfinitePlaceEq_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos hInfinitePlaceEq_3 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul hInfinitePlaceEq_3.ne' (hValEq_13 w).ne']
    have hValEqNeZero : Real.log (w (ζ : F)) ≤ 2 * logAux_25 F - Real.log (finrankExp F) - g w := by
      linarith [logAux_155 w, (hLogBound_62 w).1]
    have h3 := mul_le_mul_of_nonneg_left hValEqNeZero hr'.le
    rw [mul_sub, mul_sub, hrgImpl w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le hLogEq_23]

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm

private lemma powBoundAux_446 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hq2Aux : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hr4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

/-- 以 100 * ((q : ℝ) + r) ^ 5 * (H + Λ) 为上界。 -/
private lemma logLePow_68 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diffExp : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (powBoundAux_446 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6Aux : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

/-- 逐步推得条件 NumFieldMvPolyCond_60。 -/
theorem castNonnegHr (hC : NumFieldLogCond_3) (hL : NumFieldNormFinrankCond) : NumFieldMvPolyCond_60 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hOLeH R
  obtain ⟨hD, hμ, hByEq_30, hΛ, hLamEq_4⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logAux_25 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL0Aux : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hlength : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogEqBy_124 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hd1Aux : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hLogEqBy_23 : 1 + Real.log (finrank ℚ F) ≤ logFinrank_3 F := by
      unfold logFinrank_3
      linarith
    exact (hLamEq_4 q).trans (mul_le_mul_of_nonneg_right hLogEqBy_23 (by linarith))
  have hE := logLePow_68 hr hH hΛ hByEq_30 hLogEqBy_124
  have ho : logFinrank_7 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + logFinrank_3 F) := rfl
  rw [← ho] at hE
  have hLogEqMulNonneg_20 : 0 ≤ (q : ℝ) * logAux_25 F := mul_nonneg hq hℓ
  have hMeasurePrimeEqMulNonneg : 0 ≤ (r : ℝ) * logAux_25 F := mul_nonneg (by linarith) hℓ
  have hLogEqMulNonneg_18 : 0 ≤ (r : ℝ) ^ 4 * logAux_25 F := mul_nonneg (by positivity) hℓ
  have hqL : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hL0Aux
  have hONonneg_2 : 0 ≤ logFinrank_7 q r F H := by linarith
  have listHeightLog : 0 ≤ h := hONonneg_2.trans hOLeH
  have coeffAux_59 : 0 ≤ (q : ℝ) * h := mul_nonneg hq listHeightLog
  have hQMem3 : 0 ≤ (q : ℝ) * logFinrank_7 q r F H := mul_nonneg hq hONonneg_2
  have hLe_64 : 0 ≤ (K : ℝ) * h := mul_nonneg hK listHeightLog
  have depAux_136 : 0 ≤ (K : ℝ) * logFinrank_7 q r F H := mul_nonneg hK hONonneg_2
  obtain ⟨hA0Aux, hMatEqRhs, -⟩ := hL F (evalInl j G z) (evalInl j G z) R.iffBasicOpen R.iffBasicOpen
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6Aux, h8Aux, h9Aux, hu⟩ := R.sizes
  have hφ := R.hInlBound
  have hIsRootEqMemRoots : varLocalHeight (z (.inl 2)) ≤ r * varLocalHeight (z (.inl 2)) :=
    le_mul_of_one_le_left (valueNonneg_7 _) (by linarith)
  have isPrimeMemOrMem : varLocalHeight (z (.inl 0)) ≤ h + logFinrank_7 q r F H := by linarith
  have infinitePlaceAux_44 : (K : ℝ) * varLocalHeight (z (.inl 0)) ≤ K * (h + logFinrank_7 q r F H) :=
      mul_le_mul_of_nonneg_left isPrimeMemOrMem hK
  have hAbvEq : h - logFinrank_7 q r F H ≤ logNorm (z (.inl 0)) := by linarith
  have hKn : (K : ℝ) * (h - logFinrank_7 q r F H) ≤ K * logNorm (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left hAbvEq hK
  have hLogEqMulLeMulOfNonnegLeft_4 : (r : ℝ) * varLocalHeight s₀ ≤ r * (2 * logAux_25 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have b0A : varLocalHeight (z (.inl 0)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b1A : varLocalHeight (z (.inl 1)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b2A : varLocalHeight (z (.inl 2)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b3A : varLocalHeight (z (.inl 3)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phi2 : varLocalHeight (z (.inl 7)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b4A : varLocalHeight (z (.inl 4)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have ptLePow : varLocalHeight (z (.inl 5)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phiA : varLocalHeight (z (.inl 6)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have aclA : varLocalHeight (z (.inl 8)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have reindexFromBlocks : varLocalHeight (z (.inl 9)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨hA0Aux, by linarith⟩, ⟨isPrimeMemOrMem, by linarith, hAbvEq⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.mvP4], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [b0A, b1A, b2A, b3A, b4A, ptLePow, phiA, phi2, aclA, reindexFromBlocks]
  · linarith [hu i]

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open Arithmetic.AllDegreesForm

theorem hcoefHleadHcoeffHnorm (hBEImpl : NumFieldFractionalIdealCond) (hSR : NumFieldInfinitePlaceCond) : NumFieldMvPolyCond_14 :=
  arithmeticAllDegreesForm_38 (finrankFinrankPos_13 finrankBoundValueNonneg)
    (hcoefHlead finrankBoundValueNonneg finrankFinrankPos_5
      (hcoeffHnorm_2 (infinitePlaceMax hBEImpl (Arithmetic.BinaryForms.hySumAddDistrib Arithmetic.F.finrankCastPos_2) finrankBoundValueNonneg)
          finrankBoundValueNonneg
        Arithmetic.BinaryForms.finrankSmall Arithmetic.BinaryForms.arithmeticAux_47 Arithmetic.BinaryForms.castNonnegCoeffNorm
        Arithmetic.BinaryForms.maxHouse_2 Arithmetic.BinaryForms.idealSpan_10
            Arithmetic.BinaryForms.unfoldFinsumCongr
        (Arithmetic.BinaryForms.unfoldMaxEq Arithmetic.BinaryForms.arithmeticAux_47))
      (hrLog hBEImpl finrankBoundValueNonneg finrankFinrankPos_5)
          (arithmeticAux_133 hBEImpl Arithmetic.F.group_prime_powers_with_radical_bound finrankBoundValueNonneg finrankFinrankPos_5)
      (logBoundLeMaxLeft hSR finrankBoundValueNonneg) (hnormFractionalIdeal hBEImpl hSR finrankBoundValueNonneg))
    (castNonnegHr finrankBoundValueNonneg finrankFinrankPos_5)

end Arithmetic.AllDegreesForm.FpDual.Data

end
end

/- P.M47644 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.BinaryForms

def MvPolyMvPolyCond_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R)
      (s₀ n₀ M : R) (i : Fin 5),
    map f (mvPolyAux_33 r K G s₀ n₀ M i) = mvPolyAux_33 r K (map f G) (f s₀) (f n₀) (f M) i

def NumFieldMvPolyCond_84 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
      (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, varLocalHeight (G.coeff c) ≤ o) → r * varLocalHeight s₀ ≤ o → varLocalHeight n₀ ≤ o → varLocalHeight M ≤ o →
    ∀ i, (mvPolyAux_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, varLocalHeight ((mvPolyAux_33 r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def NumFieldExpCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ logNorm x ≤ varLocalHeight x

def PrimeIsUnitCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (a : ι) (E : ℕ), 0 < n →
      IsUnit (z a) →
    ev (ResGeo.PFC p) (fun _ : ι => n) z (grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X a ^ E)) ≠ 0

def NumFieldMvPolyCond_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q →
      G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (mvPolyAux_46 j G) ≠ 0 → 0 ≤ B →
    (∀ i, varLocalHeight ((mvPolyAux_46 j G).coeff i) ≤ B) →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialAux_7 (mvPolyAux_46 j G) + w * Polynomial.derivative (polynomialAux_7 (mvPolyAux_46 j G)) =
          Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B + 1)

def NumFieldPrimeCond_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
        G.IsHomogeneous q →
    u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 →
        IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ wittVectorSubfield_16) → ∃ θ : Fin q → WittVectorSubfieldCarrier p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = mvPolyAux_67 (σ (eval ![0, 1] G)) θ

def arithmeticAllDegreesForm_5 (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  arithmeticAbelianHeights_8 s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n

def maxCandidateOrder_2 (B : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + maxCandidateOrder q n) ^ 5 * (3 * submodMaxBeta q s (cardMaxCandidateOrder s q n) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) + 9 + B
      (arithmeticAllDegreesForm_5 s memSupportIffCoeffSum kf q n)) +
    B (arithmeticAllDegreesForm_5 s memSupportIffCoeffSum kf q n)

end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M70271 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial

theorem finCasesMvPoly : MvPolyMvPolyCond_3 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvPolyAux_33, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end Arithmetic.AllDegreesForm.FpDual

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open NumberField Arithmetic.modularCard

variable {F : Type} [Field F] [NumberField F]

private theorem maxPos_7 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem maxBound_14 {u v : ℝ} (hvAux : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hvAux (zero_le_one.trans (le_max_left _ _)))

private theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  rw [← Real.log_mul (maxPos_7 _).ne' (maxPos_7 _).ne']
  refine Real.log_le_log (maxPos_7 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (maxBound_14 (house_nonneg _))

private theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem finrankFinrankPosLe (x : 𝓞 F) : logNorm x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm intHt varLocalHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem arithmeticAllDegreesForm_7 : NumFieldExpCond_2 := fun _ _ _ x y => ⟨mulLeAdd_3 x y, finrankFinrankPosLe x⟩

end Arithmetic.AllDegreesForm.FpDual

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial

namespace PrimeIsUnitCond_2

theorem coeffEq_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeffNeZero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end PrimeIsUnitCond_2

theorem mapPowCoeffEq : PrimeIsUnitCond_2 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, PrimeIsUnitCond_2.coeffEq_8]
  exact pow_ne_zero _ (pow_ne_zero _ (PrimeIsUnitCond_2.coeffNeZero ha))

end Arithmetic.AllDegreesForm.FpDual

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.BinaryForms

theorem hcoefMvPoly : NumFieldMvPolyCond_81 := by
  intro F _ _ q j G B hq hG hsq h01Aux hB hcoefA
  have hsizeAux_3 : mvPolyAux_46 j G = Arithmetic.BinaryForms.mvPDvdEval (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hmapAux, -⟩ := arithmeticAux_47 (𝓞 F) (j : 𝓞 F) G
  have hSqrtEqSqrtNonneg : Squarefree (map (algebraMap (𝓞 F) F) (mvPolyAux_46 j G)) := by
    rw [hsizeAux_3, hmapAux, map_natCast]
    exact hbackMulEq arithmeticAux_47 F _ _ hsq
  exact hBHcoef polynomialEqSupport polynomialCoeff_2 hcoefAlgebraMap F q (mvPolyAux_46 j G) B hq
      (hhom q hG) hSqrtEqSqrtNonneg h01Aux hB hcoefA

end Arithmetic.AllDegreesForm.FpDual

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial Arithmetic.BinaryForms

namespace NumFieldPrimeCond_17

theorem evalEq_241 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end NumFieldPrimeCond_17

open NumFieldPrimeCond_17 in
theorem rangeCoeffEval : NumFieldPrimeCond_17 := by
  intro F _ _ p _ σ q G wittVectorSubfield_16 u w hq hG hrel hg hΔ
  have htRank : rangeCoeff (map σ G) 0 1 = σ (eval ![0, 1] G) := evalEq_241 σ G
  have hmapAux : u.map σ * polynomialAux_7 (map σ G) + w.map σ * Polynomial.derivative
      (polynomialAux_7 (map σ G)) =
      Polynomial.C (σ wittVectorSubfield_16) := by
    rw [MvPolyIsHomogCond_21.polynomialEq_24, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := hfdefWittVector p q (map σ G) hq (hG.map σ) (htRank ▸ hg) (σ wittVectorSubfield_16) (u.map σ)
      (w.map σ) hΔ hmapAux
  exact ⟨θ, hinj, by rw [hfac, htRank]; rfl⟩

end Arithmetic.AllDegreesForm.FpDual

end
end

/- P.M16624 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond

def factorialAux_48 (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  maxCandidateOrder_2 B (arithmeticMonicCond q) (sizeDepthFactorial q) (arithmeticMonicCond_5 q) q n

end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M96667 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF MvPolynomial NumberField Arithmetic.modularCard
open Arithmetic.BinaryForms.NumFieldMvPolyCond_56 (mulLeAdd_3 houseCanonicalEmbeddingEq endAux_5 valueEqZero_33 powLeMul)
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace NumFieldMvPolyCond_84

section Degree
variable {R : Type} [CommRing R]

abbrev xPowEqMonom (r : ℕ) : Fin 2 → ArithAllDegreesFormCarrier r := ![.inl 0, .inl 1]

theorem inrMvPoly (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (ArithAllDegreesFormCarrier r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvPolyBound_6 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

/-- 以 q + r ^ 4 + K + 1 为上界。 -/
theorem mvPolyLePow_7 {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (mvPolyAux_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (xPowEqMonom r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := BinaryForms.PrimeCharPCond_16.logBound_66 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hr4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolyAux_33, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (xPowEqMonom r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_one]
    have hC : (C n₀ * rename (xPowEqMonom r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((inrMvPoly r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolyBound_6 _ _).trans (by omega)
    · exact (mvPolyBound_6 _ _).trans (by omega)
  · simp only [mvPolyAux_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (inrMvPoly r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolyBound_6 _ _).trans (by omega)
    · exact (mvPolyBound_6 _ _).trans (by omega)

end Degree

section MvPolynomialAlgebraicIndependent
variable {R : Type} [CommRing R] {r : ℕ}

theorem injectiveAux_80 : Function.Injective (xPowEqMonom r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem renameEq_23 (G : MvPolynomial (Fin 2) R) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    (rename (xPowEqMonom r) G).coeff c = 0 ∨ ∃ u, (rename (xPowEqMonom r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (xPowEqMonom r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ injectiveAux_80 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem renameEqZero (G : MvPolynomial (Fin 2) R) (c : ArithAllDegreesFormCarrier r →₀ ℕ)
    (x : ArithAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonom r)) (hc : c x ≠ 0) :
        (rename (xPowEqMonom r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem inlNotMemRange {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : ArithAllDegreesFormCarrier r) ∉ Set.range (xPowEqMonom r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem mvPolyEqMonom_8 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem mvPolyEqMonom_10 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end MvPolynomialAlgebraicIndependent

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem renameLeAdd_2 (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, varLocalHeight (G.coeff c) ≤ o) (α : 𝓞 F) (m : ArithAllDegreesFormCarrier r →₀ ℕ) (x : ArithAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonom r)) (hm : m x ≠ 0) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((C α * rename (xPowEqMonom r) G - monomial m 1).coeff c) ≤ varLocalHeight α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [renameEqZero G m x hx hm, mul_zero, zero_sub, houseCanonicalEmbeddingEq, endAux_5]
    linarith [valueNonneg_7 α]
  · rw [sub_zero]
    refine (mulLeAdd_3 _ _).trans (add_le_add le_rfl ?_)
    rcases renameEq_23 G c with h | ⟨u, h⟩
    · rw [h, valueEqZero_33]
      exact ho
    · rw [h]
      exact hG u

theorem monomialNonpos (m₁ m₂ c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [endAux_5, valueEqZero_33, houseCanonicalEmbeddingEq]

theorem monomialBound {m₁ m₂ : ArithAllDegreesFormCarrier r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤
             varLocalHeight k := by
  have hk := valueNonneg_7 k
  have haddAux (p p' : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, haddAux, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [endAux_5, valueEqZero_33, houseCanonicalEmbeddingEq]

theorem mvPolyBound_23 {x y z w : ArithAllDegreesFormCarrier r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((X x * X y + X z * X w - C k : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ varLocalHeight k := by
  simp only [mvPolyEqMonom_8, monomial_mul_monomial, one_mul]
  refine monomialBound (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end NumFieldMvPolyCond_84

open NumFieldMvPolyCond_84 in
/-- 逐步推得条件 NumFieldMvPolyCond_84。 -/
theorem systemAux_3 : NumFieldMvPolyCond_84 := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨mvPolyLePow_7 hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : varLocalHeight s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [valueNonneg_7 s₀]
  have hsr : varLocalHeight (s₀ ^ r) ≤ o := (powLeMul s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolyAux_33, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : ArithAllDegreesFormCarrier r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 3)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mvPolyEqMonom_10, ← pow_one (X (Sum.inl 6 : ArithAllDegreesFormCarrier r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 6)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolyBound_23 (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvPolyEqMonom_10, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        mvPolyEqMonom_8]
    exact (monomialNonpos _ _ c).trans (by linarith)
  · simp only [mvPolyAux_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolyBound_23 (by simp) (by simp) M c).trans ?_
    linarith

end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M30167 -/
section
namespace Arithmetic.AllDegreesForm
open APF

theorem existsMatrixSub_3 (A : AGG) (P : Nat.Primes) :
    ∃ r : NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (AlgClosZMod P)) (S : A.M.Sub ι),
      FMS.rank (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          FMS.rank (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := existsMatrixSub_2 (K' := AlgClosZMod P)
      (resResMonotone (ZMod P) (resRed_3 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def arithmeticAllDegreesForm_60 (A : AGG) (P : Nat.Primes) :
    NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P) :=
  (existsMatrixSub_3 A P).choose

end Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm APF
noncomputable def APF.AGG.resRed_7 (A : AGG) : AGG :=
  { A with
    res := fun P => (arithmeticAllDegreesForm_60 A P).res
    red := fun P => (arithmeticAllDegreesForm_60 A P).red
    rank_red := fun P => (arithmeticAllDegreesForm_60 A P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityMemResidueField
    red_act := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (arithmeticAllDegreesForm_60 A P).poly3
    map_red_le_and_rel_le := fun P => (arithmeticAllDegreesForm_60 A P).polyIdBd }

namespace Arithmetic.AllDegreesForm
theorem resRed_6 (A : AGG) : IsFrobeniusRankInvariant A.resRed_7 :=
  fun P _ _ _ _ t S => (existsMatrixSub_3 A P).choose_spec t S

end Arithmetic.AllDegreesForm
def APF.ArakDeg.resRed_7 {A : AGG} (d : ArakDeg A) : ArakDeg A.resRed_7 :=
  { d with }

namespace Arithmetic.AllDegreesForm
theorem resRed_2 : DegCond :=
  fun ⟨A⟩ => ⟨A.resRed_7, resRed_6 A⟩

end Arithmetic.AllDegreesForm

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS

section Closed
variable (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem ClA.comapSubmodMembership_2 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap (selA ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.comapSmE (selEqOne e) (by simpa using selEqOne e.symm)]
  exact T.map_mem_C _ X hX

def sublatticeSub_10 (ι : Type) [Fintype ι] : Sublattice ((T.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def subAux_165 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : (T.toSMS.exSubalgAlgIndep n).Sub ι :=
  flat.symm (T.scale t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIffFlat_2 {A : (T.toSMS.exSubalgAlgIndep n).Sub ι} : A ∈ sublatticeSub_10 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flatEq_12 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : flat (subAux_165 T n t A) =
    T.scale t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flatEq_16 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (subAux_165 T n t ((subAux_106 n T.o).pow ι)) = T.scale t (T.o.pow (ι × n)) := by
  rw [flatEq_12, flatEq_8]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubBound_2 (ι : Type) [Fintype ι] : sublatticeSub_5 T.toLatSys n ι ≤ sublatticeSub_10 T n ι :=
  fun _ hA => T.L_le_C _ hA

omit [DecidableEq n] [Nonempty n] in
theorem botMemSublatticeSub (ι : Type) [Fintype ι] : ⊥ ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_4 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A.map t ∈ sublatticeSub_10 T n κ := by
  rw [sublatticeSubIffFlat_2, flatmap]
  exact T.map_mem_C _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem comapSubmodMemSublatticeSub_2 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_10 T n κ) : A ⊓ B.comap t ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_inf, flat2]
  exact T.inf_comap_mem_C _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem directSumSubmodsMemSublattice (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_10 T n κ) : A.directSum B ∈ sublatticeSub_10 T n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat_2, flatEq_4]
  exact ClA.comapSubmodMembership_2 T _ (T.directSum_mem_C _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_10 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, flatEq_12]
  exact T.scaleC t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem flatInjectiveEq (t : ℝ) (A : sublatticeSub_5 T.toLatSys n ι) :
    subAux_165 T n t A.1 = (sublatticeSub_7 T.toLatSys n (-t) ι A).1 := flat.injective <| by
  rw [flatEq_12, flatEqShift]
  exact T.scale_eq_shift_neg t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem aBound_12 (t : ℝ) (ht : 0 ≤ t) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ≤ A := by
  rw [← flat.le_iff_le, flatEq_12]
  exact T.scale_le t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem subEq_150 (t φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) =
      subAux_165 T n t (A ⊔ subAux_165 T n (φ - t) ((subAux_106 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flatEq_12, flatEq_16, flatEq_12, OrderIso.map_sup,
      flatEq_16]
  exact T.scale_sup_scale t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem orderIsoMapSupMem (φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) ∈ sublatticeSub_5 T.toLatSys n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatEq_16]
  exact T.sup_scale_mem_L φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem orderIsoMapSupEq_2 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub ι)
    (hB : B ∈ sublatticeSub_10 T n ι) : relFlat T.toCMS n A B = ⨆ φ : ℕ, relFlat T.toCMS n
      (A ⊔ B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι))
          (B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι)) := by
  simp only [relFlat, OrderIso.map_sup, flatEq_16]
  rw [← ENNReal.iSup_div, T.rel_eq_iSup_rel_sup_scale _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem existsSublatticeSub (A : ℕ → (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : ∀ k, A k ∈ sublatticeSub_5 T.toLatSys n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι)) :
    ∃ B ∈ sublatticeSub_10 T n ι, ∀ k : ℕ, B ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flatEq_16]
  refine ⟨flat.symm B, by rw [sublatticeSubIffFlat_2, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flatEq_16]
  exact hk k

omit [DecidableEq n] in
theorem tendstoGtAtTop_78 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 T.toLatSys n ι) :
    Tendsto (fun φ : ℝ => relFlat T.toCMS n A (subAux_165 T n (-φ) ((subAux_106 n T.o).pow ι)) +
      relFlat T.toCMS n (subAux_165 T n φ ((subAux_106 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [relFlat, flatEq_16, ← ENNReal.add_div]
  exact (tendstoIff (n := n)).2 (T.tails _ hA)

def ClA.exSubalgAlgIndep : CSys where
  toLatSys := LatSys.exSubalgAlgIndep T.toLatSys n
  C := sublatticeSub_10 T n
  L_le_C := sublatticeSubBound_2 T n
  bot_mem' := botMemSublatticeSub T n
  map_mem_C := fun {_ _} [_] [_] t A hA => sublatticeSubMembership_4 T n t A hA
  inf_comap_mem_C := fun {_ _} [_] [_] t A hA B hB => comapSubmodMemSublatticeSub_2 T n t A hA B hB
  directSum_mem_C := fun {_ _} [_] [_] A hA B hB => directSumSubmodsMemSublattice T n A hA B hB
  scale := subAux_165 T n
  scaleC := fun t {_} [_] A hA => sublatticeSubMembership_10 T n t A hA
  scale_eq_shift_neg := fun t {_} [_] A => flatInjectiveEq T n t A
  scale_le := fun t ht {_} [_] A hA => aBound_12 T n t ht A hA
  scale_sup_scale := fun t φ {_} [_] A hA => subEq_150 T n t φ A hA
  sup_scale_mem_L := fun φ {_} [_] A hA => orderIsoMapSupMem T n φ A hA
  rel_eq_iSup_rel_sup_scale := fun {_} [_] A hA B hB => orderIsoMapSupEq_2 T n A hA B hB
  limit := fun {_} [_] A hA h => existsSublatticeSub T n A hA h
  tails := fun {_} [_] A hA => tendstoGtAtTop_78 T n A hA

def ClA.closedAux_21 : ClosedSubMatrixActData T (ClA.exSubalgAlgIndep T n) n where
  e _ _ := flat
  map t S := by rw [matrixEq_281]; exact flatmap t S
  comap t S := by rw [matrixEq_281]; exact flat2 t S
  rel S S' := cardEqA_2 _
  o ι _ := flatEq_8 ι
  mem _ := Iff.rfl
  rkEqSm t _ _ S := flatEq_12 T n t S
end Closed

theorem closedClosed : ClosedCond_3 := fun T n _ _ _ => ⟨ClA.exSubalgAlgIndep T n, ⟨ClA.closedAux_21 T n⟩⟩

end Arithmetic.AllDegreesForm

end

end

section

open APF
open scoped ENNReal

namespace Arithmetic.AllDegreesForm

private theorem selectionOnProduct {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrixAux_109, selA, Prod.ext_iff, hj, hi, eq_comm]

private theorem comapSubmodEqDirectSum_2 {M : SMS ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap (matrixAux_109 n (selA ℤ Sum.inl)) ⊓ Y.comap (matrixAux_109 n (selA ℤ Sum.inr)) =
      (X.directSum Y).map (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [selectionOnProduct, selectionOnProduct]
  refine SMS.Sub.ext fun y => ?_
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.selIff,
      SMS.Sub.dirIffInl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MAI))

private def subAux_169 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem appEq_51 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (subAux_169 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem directSumSubmodsEqEquiv {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum B) = ((h.e ι S).directSum (h.e κ B)).map
        (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [SMS.Sub.dirEqComap, OrderIso.map_inf, h.comap, h.comap, comapSubmodEqDirectSum_2]

end Power

/-- 改写后证明条件 ClosedSubgroupEquivCond。 -/
theorem cardCardNeZero : ClosedSubgroupEquivCond := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := subAux_169 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_,
    directSum := ?_, scale := ?_ }, fun g ι _ S => appEq_51 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [appEq_51]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [appEq_51, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (subAux_169 h a g S) (subAux_169 h a g S')
    rw [appEq_51, appEq_51, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [appEq_51, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [appEq_51, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [appEq_51, directSumSubmodsEqEquiv]
    rw [a.map g _ _ (T.directSum_mem_C _ (hC hS) _ (hC hB)), a.directSum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51, h.rkEqSm]
    exact a.scale g t _ (hC hS)

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

section
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem valueEqZero_787 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hpmAux : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := mulEqAdd_20 E S p hx hy0
  rw [← hy, eNNRealEq_6 E S p hm, padicValInt.eq_zero_of_not_dvd hpmAux] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem powEqMul_36 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localReal p (matrixAux_293 ω ι (x ^ k)) (E.st.e ι S) =
        k * A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := eNNRealEq_6 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, mulEqAdd_20 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

/-- 利用外延性证明条件 ArithAllDegreesFormCond_48。 -/
theorem charPrime : ArithAllDegreesFormCond_48 := by
  intro char unifEqRoot A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) = _
  have hw : A.StepGen (E.st.e ι S) := (unifEqRoot A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hd0Aux : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEqLogPos_8 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hMem_24, hβ⟩ := powEq_101 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have filter54 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := valueEqZero_787 E S ℓ filter54 hm hMem_24 hβ
  have hPowNePowNeZero_5 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hMMembership : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localReal p (matrixAux_293 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine valueEqZero_787 E S p hα0 hPowNePowNeZero_5 ?_ hMMembership
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormEqBy_20 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hMMembership
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have hNormEqBy_23 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormEqBy_20
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hNormEqBy_23
  have hElimEqWithZero : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, Nat.multiplicity_prime_pow]
  have hNormEqPow_2 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hLogEq_40 : logNorm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [logNorm, intHt, hNormEqPow_2, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := finrankEq_17 E S char hw hα0
  rw [AGG.globalDefect, tsum_eq_single ℓ (fun p
      hp => by rw [AGG.toRealE, tα p hp, ENNReal.toReal_zero, mul_zero]),
    AGG.toRealE, hLogEq_40] at hτ
  have hα' : (A.localReal ℓ (matrixAux_293 ω ι α) (E.st.e ι S)).toReal = j * FMS.rank S := by
    field_simp at hτ
    nlinarith [hτ]
  have hpowA := powEqMul_36 E S ℓ ha h
  rw [hab, mulEqAdd_20 E S ℓ hα0 filter54, tβ, add_zero] at hpowA
  have hRealEqTrue : (h : ℝ) * (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal = j * FMS.rank S := by
    rw [← hα', hpowA, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hMulMemO : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact hMem_24 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormNeNormNeZeroIff : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hvAux : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 filter54), hElimEqWithZero,
      padicValInt.eq_zero_of_not_dvd hMulMemO, add_zero, padicValInt, Int.natAbs_pow,
      Nat.multiplicity_pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FMS.rank S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hvAux
    apply mul_left_cancel₀ hh'.ne'
    rw [hRealEqTrue, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (topDistinct E S hw ℓ a)]

end Arithmetic.AllDegreesForm
end

/- P.M22051 -/
section
section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData

theorem primesMatrix (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toSMS.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.relBd5 (funcGtCardEq ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

/-- 求出 B.op ℓ t ((B.pl ℓ).T.scale s X) 的等价表达式。 -/
theorem primesMatrix_2 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.scale s X) = (B.pl ℓ).T.scale s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.rkEqSm, P.rkEqSm, h.e_op, ← EvalNeZero.mapEqUnits (t := funcGtCardEq ω t) (hX := (P.mem X).1 hX)]

end BasisFinrankSubMixedEmbeddingData

end Arithmetic.AllDegreesForm

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F}
namespace NumFieldPrimesPlaceDegData

private theorem opSupSupEqRightLe (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSMS.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem matrixEqBot_4 (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrixAux_101 ℓ (0 : Matrix κ ι ℤ) S
  rw [SMS.Sub.matEqBot] at h
  simpa [matZ] using h

private theorem sumLeSup (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSMS.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixEqBot_4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrixEqTranspose {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = matZ (𝓞 F) (mat76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matZ (𝓞 F) (mat76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, mat76, matZ, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

/-- 逐步推得 B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ。 -/
theorem matrixMatrixEqSumSingleLe (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrixEqTranspose, B.op_mul, B.op_mul, B.matrixAux_101, B.matrixAux_101]
  have mulLeAdd : (n.pt.1.pow ι).map (mat76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => i) n.pt.1
  have hscAux := (opSupSupEqRightLe B ℓ _ mulLeAdd).trans (hn (t k i))
  refine (SMS.Sub.monoE _ hscAux).trans ?_
  simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end NumFieldPrimesPlaceDegData

end Arithmetic.AllDegreesForm

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData

/-- 利用外延性证明 B.IsStable ℓ ((B.pl ℓ).isUnitIffEval y)。 -/
theorem primesMatrixCond (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.IsFinGenerated y) :
    B.IsStable ℓ ((B.pl ℓ).isUnitIffEval y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hRangeStepEq := v.isLUB_realizeFilt y.negShift (L2F.rangeAbs hy.1 _)
  change B.op ℓ t (v.realizeFiltration y.negShift).pt.1 ≤ (v.realizeFiltration y.negShift).pt.1
  set N := (v.realizeFiltration y.negShift).pt.1
  have hS : ∀ S, B.op ℓ t (v.realize S) ≤ v.realize S := fun S => by
    rw [← B.realize_eq_pl ℓ S]
    refine (B.matrixSub_2 ℓ t S).trans (B.grpOver ℓ |>.monotone ?_)
    have ht : mvPolyFractionRing t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, mvPolyFractionRing]
    rw [ht]
    exact (SMS.Sub.matLeS _ _ S).trans_eq (SMS.Sub.matEqS S)
  have hC : ∀ S, B.op ℓ t (v.realize S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_mem_C _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale (-β) (v.realize (y.negShift.step β))) ≤ N := fun β => by
    rw [h.primesMatrix_2 ℓ t (-β) (v.pure _).1]
    exact ((v.T.monotoneA (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hRangeStepEq.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hRangeStepEq
  have h2 := (SMS.Sub.galConnectionSub2 (funcGtCardEq ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end BasisFinrankSubMixedEmbeddingData

end Arithmetic.AllDegreesForm

end

end
end

/- P.M00756 -/
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData

private theorem matrixEqX (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : (B.pl ℓ).T.toSMS.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rw [SMS.Sub.matEqS] at h
  simpa [matZ] using h

private theorem xEq_19 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (X : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, httAux, matrixEqX]

private theorem opSupSupEqRightLeLocal00756 (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toSMS.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def subAux_157 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) : (B.pl ℓ).T.toSMS.Sub ι ≃o (B.pl ℓ).T.toSMS.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := xEq_19 ℓ httAux
  right_inv := xEq_19 ℓ (mul_eq_one_comm.1 httAux)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, opSupSupEqRightLeLocal00756 ℓ t⟩
    simpa only [Equiv.coe_fn_mk, xEq_19 ℓ httAux] using opSupSupEqRightLeLocal00756 ℓ t' h

private theorem toLinMap (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (S : B.M.Sub ι) : B.grpOver ℓ (S.map (mvPolyFractionRing t)) = B.op ℓ t (B.grpOver ℓ S) := by
  refine le_antisymm ?_ (B.matrixSub_2 ℓ t S)
  have hS : (S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t') = S := by
    rw [SMS.Sub.hIdL, mvPolyFractionRing, mvPolyFractionRing, ← Matrix.map_mul, httAux,
        Matrix.map_one _ (map_zero _) (map_one _),
      SMS.Sub.matEqS]
  calc B.grpOver ℓ (S.map (mvPolyFractionRing t))
      = B.op ℓ t (B.op ℓ t' (B.grpOver ℓ (S.map (mvPolyFractionRing t)))) :=
        (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (B.grpOver ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) := opSupSupEqRightLeLocal00756 ℓ t (B.matrixSub_2 ℓ t' _)
    _ = B.op ℓ t (B.grpOver ℓ S) := by rw [hS]

private theorem primesMatrix_6 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (httAux : t' * t = 1) (X Y : (B.pl ℓ).T.toSMS.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.primesMatrix ℓ t X Y) ?_
  have := h.primesMatrix ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [xEq_19 ℓ httAux, xEq_19 ℓ httAux] at this

private theorem powMemSubmod_6 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) =
        n.pt.1.pow ι := by
  refine le_antisymm (B.matrixMatrixEqSumSingleLe ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) :=
        (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := opSupSupEqRightLeLocal00756 ℓ t (B.matrixMatrixEqSumSingleLe ℓ t' n hn)

theorem primesMatrix_3 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (httAux : t' * t = 1) (hn : B.IsStable ℓ n) :
    B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n := by
  have hX := (B.isPurerank ℓ S).1.1
  unfold NumFieldPrimesPlaceDegData.grpPrimes CSys.limTop2
  rw [toLinMap ℓ httAux]
  congr 1
  funext φ
  unfold CSys.comapNe
  rw [← h.primesMatrix_2 ℓ t (-φ) hX]
  conv_lhs => rw [← powMemSubmod_6 ℓ httAux n hn]
  have hinf := (subAux_157 ℓ httAux).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.scale (-φ) (B.grpOver ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, primesMatrix_6 h ℓ httAux, primesMatrix_6 h ℓ httAux]

end BasisFinrankSubMixedEmbeddingData

end Arithmetic.AllDegreesForm
end
end

/- P.M06613 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

private theorem keySumConstEq_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (U : A.M.Sub Unit) :
    FMS.rank (E.ext Unit U) = FMS.rank U := by
  have key := E.st.logAbs (E.ext Unit U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

/-- 利用外延性证明条件 NumFieldBasisCond。 -/
theorem powerAct : NumFieldBasisCond := by
  intro power act A 𝔽 _ _ ω E unifEqRoot scalar powerAct_4 heightAux_8 powerAct_3
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.localAct ℓ)
  have hEqAux_11 : ∀ U, FMS.rank (E.ext Unit U) = FMS.rank U := keySumConstEq_2 E
  refine ⟨{ toGsGeo := E.B
            pl := fun ℓ => GeoPlace.placeAux_4 (T' ℓ) E.B.mass (E.subAux_84 ℓ (h ℓ) Unit)
              (fun S => (E.keyCardEq ℓ (h ℓ) S).1)
                  (fun S => (E.keyCardEq ℓ (h ℓ) S).2.trans (FMS.subCardEq S).symm)
            B_pl_eq_univ := fun _ => rfl
            normLeN := fun ℓ => (h ℓ).sgProd (A.sgProd ℓ)
            grpOver := fun ℓ ι _ => E.subAux_84 ℓ (h ℓ) ι
            realize_eq_pl := fun _ _ => rfl
            isPurerank := fun ℓ _ _ S => E.keyCardEq ℓ (h ℓ) S
            realize_directSum := fun ℓ _ _ _ _ S S' => E.directSumSubmodsEq_10 ℓ (h ℓ) S S'
            grpOverE := fun ℓ _ _ _ _ t S S' => E.comapSubmodEq_26 ℓ (h ℓ) t S S'
            localAct := a
            localAct_realize := fun ℓ g ι _ S => E.appEqAct ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).subAux_88 ω t X
            matrixAux_101 := fun ℓ _ _ _ _ t X => (h ℓ).matrixFinrankEq ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).mulEq_248 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).mapSupSubmodSystemEq ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).addBound_109 ω t t' X
            matrixSub_2 := fun ℓ _ _ _ _ t S => E.grpOverLeIffLeLe ℓ (h ℓ) t S
            hADistinct := fun ℓ b S hb => E.relEqENNReal_15 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.polyE π S, fun _ _ hS =>
              SMS.Sub.monoE _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            finrankBoundPolynomialIdentity := fun π ι _ S => powerAct_4 π ι S
            polynomialIdentityEqFinrankBound := fun π g ι _ S => (heightAux_8 π).1 g ι S
            poly3 := fun π ι κ _ _ S S' => (heightAux_8 π).2.1 ι κ S S'
            pairMatrix := fun π ι κ _ _ t S => (heightAux_8 π).2.2.1 ι κ t S
            polyIdBd := fun P s ι κ _ _ t S =>
              (powerAct_3 P s ι κ t S).trans_eq (E.finrankEq_15 P (h P) t S).symm
            ext := E.ext Unit
            hEqAux_11 := hEqAux_11
            ext_top := CRL.aEqTop (((hEqAux_11 ⊤).trans A.mass).trans E.B.mass.symm).ge
            hMap_44 := fun U hU => unifEqRoot.2.1 Unit U hU
            hRedEq := fun π U => (heightAux_8 π).2.2.2 U },
    ⟨{ toNumFieldBasisFinrankActData_2 := ⟨E.b, E.b_eq, E.st, E.act, unifEqRoot.1, E.zEqW Unit,
          fun ℓ _ _ _ _ t S => E.finrankEq_15 ℓ (h ℓ) t S⟩
       pow := h
       hGrpOverEq_5 := fun ℓ _ _ S => E.grpOverEq_10 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end Arithmetic.AllDegreesForm
end
end
