import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.SuccessiveDistances
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LatticeRules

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

/-! 利用二元齐次型的消失阶，比较分式的高度与赋值满足限制的素理想之和。 把整数环上点的消失条件写成格表达式，估计相对维数和系数大小。 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 -/

/- P.M10167 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

abbrev arithmeticAux_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

def residualPow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def aevalAevalEq (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5) (psIdl K (arithmeticAux_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalId p (arithmeticAux_2 r m) K) (ρ j)

end

section SubgroupCoreConditionCondition
variable (K : Type) [Field K] (d r : ℕ)

def mvPolyAux_63 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (IhCases r × Fin d) K :=
  aeval ![X (IhCases.polynomialMvPoly_4, i), X (IhCases.valuationEqSubring, i)] (h i)

def mvPolyAux_157 (c : K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPoly_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i) - C c

end SubgroupCoreConditionCondition

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

def depAux_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : inrE dep → ℕ := fun v => p ^ v.1.2

def supportFilter (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : psIdl K (depA 2 (m + 1))) (x e : Pt p (Fin 2) S) : S :=
  ∑ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
    ev K (depA 2 (m + 1)) x (D p K I P) * ev K (depA 2 (m + 1)) e (monomial I 1)

def PrimeWittVectorCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (N : ℕ), P ∈ submodAux_78 p K m θ R l T s →
    weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) N P ∈ submodAux_78 p K m θ R l T s

def PrimeDepCond_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : Pt p ι S) (c : S) (N : ℕ) (P : psIdl K dep), P.IsWeightedHomogeneous (depAux_2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def PrimeCharPCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (psIdl K dep)), ∃ w : WittVector p (psIdl K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ smDep p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : inrE dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def PrimeDepCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (psIdl K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ smDep p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ smDep p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : psIdl K dep) (lam : ℝ), 0 ≤ lam → c ∈ smDep p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* psIdl K dep) c).coeff j ∈ smDep p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (aevalId p dep K l).coeff j ∈ smDep p dep K ω (ω l * p ^ j / p ^ m)

def PrimeDepCond_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : Pt p (Fin n) (psIdl K dep)) (Λ D' : ℝ) (Q : psIdl K (depA n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ smDep p _ K 1 D' →
    ev K (depA n (m + 1)) x Q ∈ smDep p dep K ω (Λ * D')

def PrimeDepCond_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : psIdl K (depA 2 (m + 1))) (x e : Pt p (Fin 2) (psIdl K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ smDep p _ K 1 D' → supportFilter p K m P x e ∈ smDep p dep K ω (Λ * D')

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

/-- 要求存在满足总次数条件的 Q₁、Q₂、Q₃。 -/
def MvPolyIsHomogCond_16 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (IhCases.polynomialMvPoly_4, i) ^ δ i =
        mvPolyAux_63 K d r h i * Q₁ + X (IhCases.polynomialMvPoly_4, i) ^ G * Q₂ + mvPolyAux_157 K d r c i * Q₃

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

def cardAux_10 (q r s l m κ : ℕ) : ℕ := cardAux 1 q r s l m κ / 16

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace PrimeDepCond_9

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem qMemDep {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ smDep p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ smDep p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep (powDep (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem powEq_266 {n m : ℕ} (v : inrE (depA n (m + 1))) : natBd p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natBd]
  simp only [depA]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem supportEq_11 {n m : ℕ} (a : ProjH (depA n (m + 1))) :
    idlEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, powEq_266]

end PrimeDepCond_9

open PrimeDepCond_9 in
/-- 逐步推得条件 PrimeDepCond_9。 -/
theorem depAsSum : PrimeDepCond_9 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (qMemDep ?_ (prodMemDep_3 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * idlEqP p 1 a := by
        rw [supportEq_11, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (depIffSupp.1 hQ a ha) hΛ

end Arithmetic.BinaryForms.AlgA

end

end

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace PrimeDepCond_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem qMemDep2 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hγ

theorem finsuppEqPow_8 (m : ℕ) (v : inrE (depA 2 (m + 1))) (k : ℕ) :
    idlEqP p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, natBd]
  congr 1
  simp only [depA, pow_succ]
  field_simp

theorem depMemFinsupp (m : ℕ) (x : Pt p (Fin 2) (psIdl K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m))
    (a : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) x (monomial a 1) ∈ smDep p dep K ω (Λ * idlEqP p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, idlEqP, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have hvAux : ev K (depA 2 (m + 1)) x (X v) ∈ smDep p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mulDep (powDep hvAux k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [mLeAdd, finsuppEqPow_8]
    refine qMemDep2 (le_of_eq ?_) h
    ring

theorem evalMemCard (m : ℕ) (x : Pt p (Fin 2) (psIdl K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m))
    (Q : psIdl K (depA 2 (m + 1)))
    (hQ : Q ∈ smDep p _ K 1 δ) : ev K (depA 2 (m + 1)) x Q ∈ smDep p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (qMemDep2 (mul_le_mul_of_nonneg_left (depIffSupp.1 hQ a ha) hΛ) (depMemFinsupp m x Λ hx a))

end PrimeDepCond_3

open PrimeDepCond_3 in
/-- 改写后证明条件 PrimeDepCond_3。 -/
theorem depSubmod : PrimeDepCond_3 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mulDep
    (evalMemCard m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (depMem I hP))
    (evalMemCard m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end Arithmetic.BinaryForms.AlgA

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace PrimeDepCond_22

variable (p : ℕ) [Fact p.Prime]

theorem wittVectorEq_82 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hinAux : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hinAux]
  ring

theorem wittVectorEq_100 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using wittVectorEq_82 p

theorem wittVectorEqCoeff_29 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (wittVectorEq_100 p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem aevalEq_134 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end PrimeDepCond_22

open PrimeDepCond_22 in
/-- 逐点验证条件 PrimeDepCond_22。 -/
theorem depAevalEq_2 : PrimeDepCond_22 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aevalEq_134 (depAux_2 p dep)
      (fun v : inrE dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, depAux_2] at h ⊢
  have hf : (fun v : inrE dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => wittVectorEqCoeff_29 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

namespace CardPrimeCond_6

theorem grpOverMemSubmodDep_3 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    grpOver p dep K f ∈ smDep p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupp.2 fun b hb => ?_
  rw [depIffSupp2.1 (grpDep (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end CardPrimeCond_6

end Arithmetic.BinaryForms.AlgA

end

end
end

/- P.M04477 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace PrimeDepCond

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem depMembership_5 (c : K) : (C c : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : inrE dep => ω v.1.1 * natBd p v)).le
  · exact absurd rfl ha

theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ smDep p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ smDep p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_5 (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep (powDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem aevalMemDep {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → psIdl K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ smDep p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ smDep p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (depBound (hP a ha) (prodMemDep_3 _ _ _ _ fun v hvAux => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, hvAux⟩

theorem finsupp2 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem wittVectorMemDep_3 (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (psIdl K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ smDep p dep K ω γ := by
  refine aevalMemDep φ _ _ γ (fun v hvAux => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ hvAux)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem supportEqFinsupp_5 (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p δ ε) a : ℝ) := by
  rw [finsupp2]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10]
  push_cast
  ring

theorem isWeightedHomogArith_2 (n : ℕ) :
    IsWeightedHomogeneous (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomog_4 p
      (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomogEqPow p 1 1 0 n
    have h1 := Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomogEqPow p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
/-- 以 max lam mu * p ^ j / p ^ m 为上界。 -/
theorem supportLeMax (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := supportEqFinsupp_5 (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

/-- 分情况证明系数的归属条件。 -/
theorem coeffMemDep_5 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ smDep p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine wittVectorMemDep_3 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := supportEqFinsupp_5 (p := p) 1 0 a
  have e1 := supportEqFinsupp_5 (p := p) 0 1 a
  rw [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomogWittVector p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomogWittVector p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem coeffMemDep_8 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact wittVectorMemDep_3 m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    supportLeMax m j a (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.isWeightedHomogWittVector_2 p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem coeffMemDep_9 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact wittVectorMemDep_3 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    supportLeMax m j a (isWeightedHomogArith_2 j (mem_support_iff.1 ha)) lam mu

theorem wittVectorMemDep (m : ℕ) (c : psIdl K dep) (lam : ℝ) (hc : c ∈ smDep p dep K ω (lam / p ^ m))
    (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem wittVectorMemDep_2 (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* psIdl K dep) c).coeff j ∈ smDep p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact depMembership_5 _

theorem depMembership_6 (v : inrE dep) : (X v : psIdl K dep) ∈ smDep p dep K ω (ω v.1.1 * natBd p v) := by
  classical
  refine depIffSupp.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [idlEqP, Finsupp.weight_apply]

theorem aevalEqMemDep (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (aevalId p dep K l).coeff j ∈ smDep p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (aevalId p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : psIdl K dep) := by
    simp only [aevalId, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine depBound (le_of_eq ?_) (depMembership_6 _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end PrimeDepCond

open PrimeDepCond in
/-- 由 p 推出 PrimeDepCond。 -/
theorem depLam : PrimeDepCond := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨coeffMemDep_5 m j hj x y lam mu hx hy, coeffMemDep_8 m j hj x y lam mu hx hy,
        coeffMemDep_9 m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => wittVectorMemDep m c lam hc j,
    fun c j => wittVectorMemDep_2 c j,
    fun l hl j hj => aevalEqMemDep m l hl j hj⟩

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

namespace PrimeMvPolyCond_4

section dep18
variable {σ K : Type} [CommRing K]

def mvPolyAux_473 (w : σ → ℕ) : WVD.MulSubgroups (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
    , add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end dep18

theorem powMembership_4 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem prodMembership_5 {S τ : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]

theorem depMembership_2 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (h : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem prodMemSubmodDep_6 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → psIdl K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ smDep p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ smDep p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mulDep (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem supp6 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) (a : ProjH dep) :
    idlEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natBd, hDepPos_3, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem depMemSubmodDep_13 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : Pt p ι (psIdl K natural37))
    (hx : ∀ v : inrE dep, (x v.1.1).coeff v.1.2 ∈ smDep p natural37 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : ProjH dep) : ev K dep x (monomial a 1) ∈ smDep p natural37 K ω' (Λ * idlEqP p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, supp6 hDepPos_3, Finset.mul_sum]
  refine prodMemSubmodDep_6 _ _ _ fun v _ => ?_
  convert powDep (hx v) (a v) using 2
  ring

theorem depMemDep {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : Pt p ι (psIdl K natural37))
    (hx : ∀ v : inrE dep, (x v.1.1).coeff v.1.2 ∈ smDep p natural37 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 γ) : ev K dep x Q ∈ smDep p natural37 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (depBound (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (depMemSubmodDep_13 hDepPos_3 x hx a))

end degrees

section existsMvPolyAeval_3
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev ElimInrCarrier : Type := inrE (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def supportSup_2 : ElimInrCarrier m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def elimAux_53 : ElimInrCarrier m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def wittVectorMvPoly (j₀ : Fin 5) : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def wittVectorMvPoly_2 : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def mvPolyAux_244 (c' : WittVector p K) (j₀ : Fin 5) : Pt p (Fin 2) (MvPolynomial (ElimInrCarrier m) K) :=
  ![0, WittVector.map C c' * wittVectorMvPoly p K m j₀ * wittVectorMvPoly_2 p K m]

def special (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (w : WittVector p (psIdl K (arithmeticAux_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] psIdl K (arithmeticAux_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalEq p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem mvPolyMembership_52 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvPolyAux_473 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem mvPolyMembership_39 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvPolyAux_473 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

/-- 改写后证明关于WVD.AnalyticAtH的断言。 -/
theorem mvPolyAux_255 {w : ElimInrCarrier m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (hValuedStrictBound : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        WVD.AnalyticAtH (mvPolyAux_473 w) 1 m (mvPolyAux_244 p K m c' j₀ l) := by
  have hc : WVD.AnalyticAtH (mvPolyAux_473 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact mvPolyMembership_52 w _
  have hr : WVD.AnalyticAtH (mvPolyAux_473 (K := K) w) a m (wittVectorMvPoly p K m j₀) := fun j hj => by
    simp only [wittVectorMvPoly, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact mvPolyMembership_39 w _
  have hw : WVD.AnalyticAtH (mvPolyAux_473 (K := K) w) b m (wittVectorMvPoly_2 p K m) := fun j hj => by
    simp only [wittVectorMvPoly_2, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hValuedStrictBound j]
    exact mvPolyMembership_39 w _
  fin_cases l
  · exact WVD.AnalyticAtH.aevalIff
  · exact ((hc.mul hr).mul hw).ofeqA (by rw [zero_add, hab])

end existsMvPolyAeval_3

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithmeticAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem mvPolyMonom_4 {w' : ElimInrCarrier m → ℕ}
    (hMvPEqK : ∀ l, WVD.AnalyticAtH (mvPolyAux_473 (K := K) w') 1 m (mvPolyAux_244 p K m c' j₀ l))
    (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1) ∈
      (mvPolyAux_473 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prodMembership_5 _ _ _ _ fun v _ => powMembership_4 _ (hMvPEqK v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem weightEqPowP79 {w' : ElimInrCarrier m → ℕ} (hMvPEqK : ∀ l,
    WVD.AnalyticAtH (mvPolyAux_473 (K := K) w') 1 m (mvPolyAux_244 p K m c' j₀ l))
    (I : ProjH (depA 2 (m + 1))) {d : ElimInrCarrier m →₀ ℕ}
    (hd : d ∈ (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = idlEqP p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (mvPolyMonom_4 hMvPEqK I d hd)
  push_cast at h
  rw [h, supp6 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end special

section algMapIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithmeticAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def finsuppEquivFunOnFinite_3 (d : ElimInrCarrier m →₀ ℕ) : ProjH (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem finsuppEq_29 (d : ElimInrCarrier m →₀ ℕ) :
    idlEqP p 1 (finsuppEquivFunOnFinite_3 d) = (Finsupp.weight (supportSup_2 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [supp6 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hvAux => by rw [Finsupp.notMem_support_iff.1 hvAux, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_3, supportSup_2, Finset.sum_div, mul_div_assoc]

end algMapIff

end PrimeMvPolyCond_4

end Arithmetic.BinaryForms.AlgA

end

end
end

/- P.M14092 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms
open APF.PPM.WCP.SuppWt (isHomEqPow)

namespace MvPolyIsHomogCond_16

variable {K : Type} [Field K] {d r : ℕ}

theorem totalDegreeLeN {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem totalDegreeLeB {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem mvPolyEqZero_9 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def totalDegreeMul (r : ℕ) (i : Fin d) : Fin 2 → IhCases r × Fin d :=
  ![(IhCases.valuationEqSubring, i), (IhCases.polynomialMvPoly_4, i)]

def mvP342 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h

theorem mvPolyNeZero_34 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvP342 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem mvPolyIsHomog_34 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvP342 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem renameEq_16 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (totalDegreeMul r i) (mvP342 (h i)) = mvPolyAux_63 K d r h i := by
  have e : (rename (totalDegreeMul r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (IhCases.polynomialMvPoly_4, i), X (IhCases.valuationEqSubring, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [totalDegreeMul]
  exact DFunLike.congr_fun e (h i)

def mvPolyAux_60 (r : ℕ) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPoly_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i)

def mvPolyAux_510 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IhCases r × Fin d) K)

def mvPolyAux_542 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  ∑ j ∈ Finset.range G, mvPolyAux_60 r i ^ j * C c ^ (G - 1 - j)

theorem mvPolyAux_486 (i : Fin d) :
    (mvPolyAux_60 (K := K) r i).totalDegree ≤ 2 := by
  unfold mvPolyAux_60
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem mvPolyAux_582 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvPolyAux_510 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvPolyAux_510
  have h1 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) :
    MvPolynomial (IhCases r × Fin d) K) (G.choose k : MvPolynomial (IhCases r × Fin d) K)
  have h2 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k : MvPolynomial (IhCases r × Fin d) K)
    (X (IhCases.inlInr_12, i) ^ (G - k))
  rw [mvPolyEqZero_9] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvPolyLeMul_3 (i : Fin d) (c : K) (G : ℕ) :
    (mvPolyAux_542 r i c G).totalDegree ≤ 2 * G := by
  refine totalDegreeLeB _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (mvPolyAux_60 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (mvPolyAux_60 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (mvPolyAux_486 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (IhCases r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

/-- 构造满足总次数条件的 Q₁、Q₂。 -/
theorem totalDegreeEqMvPoly (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (IhCases r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvPolyAux_63 K d r h i * Q₁ + X (IhCases.polynomialMvPoly_4, i) ^ G * Q₂ =
        X (IhCases.polynomialMvPoly_4, i) ^ δ * mvPolyAux_60 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = mvP342 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomEqPow (mvPolyNeZero_34 h0) (mvPolyIsHomog_34 hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvPolyAux_510 r i G k * rename (totalDegreeMul r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvPolyAux_510 r i G k * rename (totalDegreeMul r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyAux_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₁ k)))).trans
          (by omega))
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyAux_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolyAux_60, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algMap6 := congrArg (rename (totalDegreeMul r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pairIdentity : totalDegreeMul r i 0 = (IhCases.valuationEqSubring, i) := rfl
    have f1 : totalDegreeMul r i 1 = (IhCases.polynomialMvPoly_4, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, renameEq_16, pairIdentity, f1] at algMap6
    unfold mvPolyAux_510
    simp only [mul_pow]
    linear_combination (-(X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IhCases r × Fin d) K))) * algMap6

end MvPolyIsHomogCond_16

open MvPolyIsHomogCond_16 in
/-- 借助整数运算证明条件 MvPolyIsHomogCond_16。 -/
theorem mvPolyTotalDegreeNeg : MvPolyIsHomogCond_16 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := totalDegreeEqMvPoly (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (IhCases.polynomialMvPoly_4, i) ^ δ i * mvPolyAux_542 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (IhCases.polynomialMvPoly_4, i) ^ δ i : MvPolynomial (IhCases r × Fin d) K)
      (mvPolyAux_542 r i c G)
    have := mvPolyLeMul_3 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvPolyAux_542 r i c G * (mvPolyAux_60 r i - C c) = mvPolyAux_60 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvPolyAux_157 K d r c i = mvPolyAux_60 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (IhCases r × Fin d) K) * hsum + X
        (IhCases.polynomialMvPoly_4, i) ^ δ i * hg

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

namespace PrimeWittVectorCond_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m
        (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w

private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) 0 m
        (WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _

private theorem mulGt_18 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (finrankEqDep p K m θ e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((wittVectorGt_3 σ θ).mul h0).ofeqA (zero_add σ)
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

/-- 求出 Finsupp.weight (depAux_41 p m) b 的等价表达式。 -/
private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (finrankEqDep p K m θ e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v)
          (WVD.monotoneMvP _)
        (fun c => ?_) (z := finrankEqDep p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact mulGt_18 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem finsuppEqSum_15 (a : ProjH (depA 2 (m + 1))) :
    Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = ∑ i, domDeg p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [domDeg]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [domDeg, depAux_2, Finsupp.weight_single]
    · intro i _ hi
      simp [domDeg, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem finsuppEq_73 {θ : WittVector p K} {e : ℕ} {I : ProjH (depA 2 (m + 1))}
    {P : psIdl K (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a : ℤ) =
      Finsupp.weight (depAux_41 p m) b + Finsupp.weight (depAux_2 p (depA 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb', finsuppEqSum_15, finsuppEqSum_15, htwAux]
  simp [Finset.sum_add_distrib]

/-- 借助整数运算证明 P ∈ submodAux_85 p K m θ e g。 -/
private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : psIdl K (depA 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ submodAux_85 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a ≠ N) :
    P ∈ submodAux_85 p K m θ e g := by
  simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankEqDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_73 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_73 hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end PrimeWittVectorCond_2

open PrimeWittVectorCond_2 in
/-- 改写后证明条件 PrimeWittVectorCond_2。 -/
theorem supportNonemptyWeightedHomog : PrimeWittVectorCond_2 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupp.2 fun a ha => depIffSupp.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2

end Arithmetic.BinaryForms.AlgA

end

end
end

/- P.M68218 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace PrimeWittVectorCond_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pMemSubmodDep_3 {m N₀ D : ℕ} {P : psIdl K (depA 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ smDep p _ K 1 D := by
  refine depIffSupp.2 fun a ha => ?_
  have hw : Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [depAux_2, smul_eq_mul]
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [PrimeDepCond_9.supportEq_11]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hpmAux]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

/-- 用归纳法证明 s * t ∈ I * smDep p dep K ω (A + B)。 -/
theorem mulMemDep_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (psIdl K dep)} {A B : ℝ}
    {s t : psIdl K dep} (hs : s ∈ smDep p dep K ω B) (ht : t ∈ I * smDep p dep K ω A) :
    s * t ∈ I * smDep p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mulDep hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end PrimeWittVectorCond_3

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace PrimeCharPCond_14

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def depAux_80 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (smDep p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := powDep (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (smDep p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mulDep (p := p) ha hb
    show a * b ∈ smDep p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def depAux_14 (u : inrE dep) : WVD.MulSubgroups (psIdl K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
    , add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end PrimeCharPCond_14

/-- 改写后证明条件 PrimeCharPCond_14。 -/
theorem depArith : PrimeCharPCond_14 := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic.submoduleMatrix.ConstSaturation.wittVector_15 (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic.submoduleMatrix.ConstSaturation.wittVectorEq_33]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WVD.AnalyticAtH (PrimeCharPCond_14.depAux_80 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ smDep p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic.submoduleMatrix.ConstSaturation.wittVector_55 (m + 1) hI j hj
    change _ ∈ smDep p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic.submoduleMatrix.ConstSaturation.wittVector_55 (Φ := PrimeCharPCond_14.depAux_14 K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

namespace PrimeCondCond_6

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem qMemDep2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem algebraMapMemSubmodDep (ω : ι → ℝ) (c : K) : algebraMap K (psIdl K dep) c ∈ smDep p dep K ω 0 := by
  have h := powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem submodDepBound_2 (N : Submodule K (psIdl K dep)) {c c' : ℝ} (h : c ≤ c') {x : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) : x ∈ N * smDep p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hvAux => Submodule.mul_mem_mul hu (qMemDep2 h hvAux)) hx

omit [Fact p.Prime] in
theorem xMemSubmodDep (N N' : Submodule K (psIdl K dep)) {c : ℝ} {x : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) :
    x ∈ (N' ⊔ N) * smDep p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hvAux => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hvAux) hx

theorem mulMemDep_2 (N : Submodule K (psIdl K dep)) {c c' : ℝ} {x y : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) (hy : y ∈ smDep p dep K 1 c') :
        x * y ∈ N * smDep p dep K 1 (c + c') := by
  have h : N * smDep p dep K 1 c * smDep p dep K 1 c' ≤ N * smDep p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hvAux =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mulDep hf hg) hvAux)
  exact h (Submodule.mul_mem_mul hx hy)

theorem sumMemRange_2 {x y : psIdl K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ smDep p dep K 1 c)
    (hy : y ∈ smDep p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ smDep p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine qMemDep2 ?_ (mulDep (powDep hx i) (powDep hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end General

/-- 以 cardAux_10 q r s l m κ 为上界。 -/
theorem powBoundAux_317 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submodAux_99 r s l m + submodMaxBeta_2 q m * submodAux_77 s l m +
        submodAux_77 s l m * (submodMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : submodAux_99 r s l m ≤ sm26 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : submodAux_77 s l m ≤ sm26 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (sm26 m * l) ≤ submodMaxBeta_4 s l m := by
    unfold submodMaxBeta_4 totalDegreeNatDegree
    nlinarith [Nat.zero_le (sm26 m * s)]
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hPowEqOneLePow_37 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * submodAux_99 r s l m ≤ r ^ 4 * submodMaxBeta_4 s l m := by
    calc 2 * submodAux_99 r s l m ≤ r * (2 * (sm26 m * l)) := by nlinarith
      _ ≤ r ^ 4 * submodMaxBeta_4 s l m := Nat.mul_le_mul hr4 hC
  have h2 : submodAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * submodMaxBeta_4 s l m := by
    calc submodAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ sm26 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (sm26 m * l)) := by ring
      _ ≤ r ^ 4 * submodMaxBeta_4 s l m := Nat.mul_le_mul_left _ hC
  have h3 : submodAux_77 s l m ≤ r ^ 4 * submodMaxBeta_4 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hPowEqOneLePow_37)
  set Y := submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1) with hY
  have hY' : submodMaxBeta_3 1 q s l m κ (1 + 1) = 64 * (submodMaxBeta q s l m + κ + 1) := by
    simp [submodMaxBeta_3, submodMaxBeta_5]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hHahnSeriesEq : r ^ 4 * submodMaxBeta_4 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * submodMaxBeta_4 s l m ≤ q * r ^ 4 * submodMaxBeta_4 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hOneEq_12 : submodMaxBeta q s l m + κ ≤ q * r ^ 4 * Y :=
      (show submodMaxBeta q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : submodMaxBeta_2 q m * submodAux_77 s l m = submodMaxBeta q s l m := rfl
  have e : submodAux_77 s l m * (submodMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      submodMaxBeta q s l m + submodAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) + submodAux_77 s l m := by
    rw [← hA]; ring
  rw [hA, e, show cardAux 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold cardAux; ring]
  omega

end PrimeCondCond_6

end Arithmetic.BinaryForms.AlgA

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

namespace ArithCondCond_3

section general
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem qMemDep {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem depBound {x y : ℝ} (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => qMemDep hQ h

end general

section exMatDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem depMembership_4 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    grpOver p (fun _ : ι => m + 1) K (X y) ∈ smDep p (fun _ : ι => m + 1) K 1 1 := by
  simpa using SigDep.qDep (grpDep (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end exMatDiagonal

section existsMatrixBlockDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem xMemArith {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (psIdl K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ} {x : psIdl K fun _ : ι => n}
    (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end existsMatrixBlockDiagonal

/-- 逐步推得商的比较关系。 -/
theorem finrankBound_10 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * cardAux 1 q r s l m κ ≤ cardAux d q r s l m κ ∧
    2 * cardAux_10 q r s l m κ + submodAux_99 r s l m + κ + submodMaxBeta q s l m ≤ cardAux 1 q r s l m κ / 2 ∧
    submodAux_77 s l m + 2 * cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := by
  have hB : submodMaxBeta_3 1 q s l m κ (1 + 1) ≤ submodMaxBeta_3 d q s l m κ (d + 1) := by
    simp only [submodMaxBeta_3]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ submodMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [submodMaxBeta_3, submodMaxBeta_5]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : submodAux_77 s l m ≤ submodMaxBeta q s l m := by
    unfold submodMaxBeta submodMaxBeta_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbeta : submodAux_99 r s l m ≤ r * submodMaxBeta_4 s l m := by
    have h1 : submodAux_99 r s l m ≤ r * (sm26 m * l) := by
      unfold submodAux_99
      calc sm26 m * ((r - 1) * l - (s + 1) * r) ≤ sm26 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (sm26 m * l) := by ring
    have h2 : sm26 m * l ≤ submodMaxBeta_4 s l m := by
      unfold submodMaxBeta_4 totalDegreeNatDegree
      have e : 2 * sm26 m * (l + s) = sm26 m * l + (sm26 m * l + 2 * sm26 m * s) := by ring
      calc sm26 m * l ≤ 2 * sm26 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * sm26 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1) with hX₁
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hBNotMemRoots : submodAux_99 r s l m ≤ r ^ 4 * X₁ := hbeta.trans (Nat.mul_le_mul hr4 (by omega))
  have polynomialAux_119 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have realAux_31 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : cardAux 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [cardAux, hX₁]; ring
  have hSd : cardAux d q r s l m κ = 100 * d * q * r ^ 4 *
      (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold cardAux_10; rw [hS1]; omega
  · unfold cardAux_10; rw [hS1]; omega

end ArithCondCond_3

end Arithmetic.BinaryForms.AlgA

end

end
end

/- P.M11191 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

namespace RenameXSupportMonomSubsetTheory
open APF.PPM.WCP.SuppWt
  (qMemDep2 qDep4 depDep7 qDep2 univEqOne valNonneg21)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem subEqAddNeg_2 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {g : ℤ} {a b : WittVector p S}
    (ha : WVD.AnalyticAtH Φ g m a) (hb : WVD.AnalyticAtH Φ g m b) : WVD.AnalyticAtH Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.exAlgClos

omit [Fact p.Prime] in
theorem monomialMemSum {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

omit [Fact p.Prime] in
theorem sumEqMul_10 (g : ℤ) (I : ProjH (fun _ : σ => m + 1)) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem monomialMemDep_2 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (fun _ : σ => m + 1))
    (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_10]
  exact qDep4 hn (monomialMemSum (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)

theorem depMembership_18 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (fun _ : σ => m + 1)}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (monomialMemDep_2 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)

theorem monomialMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K}
    {z : Pt p σ (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (fun _ : σ => m + 1)}
    (hI : γ < idlEqP p 1 I) : ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := monomialMemSum (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_10, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end gen

section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def ptSm (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def inlAux : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem pointSubmod_3 (i : Fin s) : ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i + totalDegreeLeAeval (κ := κ) (φ := φ)
    (n := m + 1) p i =
    inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, ptSm, inlAux, totalDegreeLeAeval]
  abel

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem inlGt_2 (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      supId (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1)
      (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      supId (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, supId, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dite_eq_left (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem pointSubmodGt (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      subfieldSubgroup (κ := κ) (φ := φ) p i C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      subfieldSubgroup (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, subfieldSubgroup, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dite_eq_left (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem univGt (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s) (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (depMem3 T t m).ofeqA (by rw [ht, Nat.sub_self, pow_zero])

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem depAux_88 (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s)
    (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (univGt T t ht).mono (WVD.monotoneMvP _) (by split_ifs <;> norm_num)

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem depAux_42 (T : Finset (sgA ι κ φ s)) (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  subEqAddNeg_2 (depAux_88 T _ rfl) (depAux_88 T _ rfl)

theorem depUniv (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (univGt Finset.univ _ rfl).ofeqA (by simp)

theorem depPointSubmod {i i' : Fin s} (hi : i' < i) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i')) 0 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∉ subgroupAux_10 κ i' := by
    simp [subgroupAux_10, not_le.2 hi]
  exact (univGt (subgroupAux_10 κ i') _ rfl).ofeqA (by simp [h])

theorem inlMembership_3 (i : Fin s) (l : ι) : (.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]

theorem inrMembership_4 (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]

end pts

end RenameXSupportMonomSubsetTheory

end Arithmetic.ConstTuple
end
end

/- P.M37811 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial

namespace PrimeDepCond_4

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valLtOne2 T l ≤ valLtOne2 T' l := by
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem submodDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    smDep4 dep K y ω θ ≤ smDep4 dep K y ω' θ :=
  fun _ hQ => depIffSupp5.2 fun a ha => lt_of_lt_of_le (depIffSupp5.1 hQ a ha) (suppLeSumLe h a)

theorem submodDepEq [Fintype ι] {dep : ι → ℕ} {y y' : Pt p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    smDep4 dep K y (valLtOne2 T) θ = smDep4 dep K y' (valLtOne2 T) θ := by
  refine depE11 fun l hl => DepVec.wittIffCoeff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [valLtOne2, h'])

end PrimeDepCond_4

open PrimeDepCond_4 in
/-- 改写后证明条件 PrimeDepCond_4。 -/
theorem depAux_46 : PrimeDepCond_4 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submodDepEq h]
  exact submodDepBound_6 (unfoldExactsLe hT)

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple

namespace PrimeMvPolyCond_14
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
/-- 用归纳法证明维特向量的等式。 -/
theorem mvPolyEval_10 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (psIdl (ResGeo.PFC p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH
        (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) γ m (u i))
    {P : MvPolynomial σ (WittVectorSubfieldCarrier p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  have hc : WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WVD.mvPMem _ _
  refine (hc.mul (hprodA a.support)).mono (SigDep.monotoneDep (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

/-- 借助整数运算证明维特向量的归属条件。 -/
theorem subfieldMemSubmodDep_16 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1) ∈
      smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 (k * idlEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p)
      (m + 1) Finset.univ) 1 m
      (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l) := fun l => by
    have h := depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := ResGeo.PFC p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (evalWittVector p (m + 1) ρ c) := fun c => by
    have h := mvPolyEval_10 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResGeo.PFC p)) ∈ smDep p (fun _ : κ => m + 1) (ResGeo.PFC p) 1
      (idlEqP p 1 B) := by
    refine depIffSupp.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDep.depMemDep (fun _ => le_rfl) hz hA

end PrimeMvPolyCond_14

/-- 改写后证明条件 PrimeMvPolyCond_14。 -/
theorem mvPolySubfield_4 : PrimeMvPolyCond_14 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (ResGeo.PFC p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact supEq_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supEq_7 (PrimeMvPolyCond_14.subfieldMemSubmodDep_16 ρ hρ hn B)

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
open APF.PPM (sm6 UFRep)

namespace CardPrimeCond_7

theorem qMemSubmodDep_7 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → WittVectorSubfieldCarrier p} {q : smDep5 p dep (ResGeo.PFC p) N} (x₀ : sm6 (IhCases ι V))
    (l : List (sm6 (IhCases ι V)))
    (h0 : q ∈ submodDep_8 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submodDep_8 p dep N y w) :
        q ∈ submodDep_8 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submodDep_8 p dep N y a ⊓ submodDep_8 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem addBound_177 : ∀ t : sgA ι κ Unit s, subgroupAux_11 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupAux_11
  split <;> omega

/-- 改写后证明总次数的等式。 -/
theorem depInl [Fintype ι] [Fintype κ] (i : Fin s) (y : Pt p (sgA ι κ Unit s) (ResGeo.PFC p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i) y) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := depMem9 (dep := subgroupAux_11 ι κ Unit (m + 1) s) (K := ResGeo.PFC p) (n := m + 1)
      (subgroupAux_10 κ i)
    y (.inl l : sgA ι κ Unit s) (show m < subgroupAux_11 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMem9 (dep := subgroupAux_11 ι κ Unit (m + 1) s) (K := ResGeo.PFC p) (n := m + 1)
      (subgroupAux_10 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ Unit s)
    (show m < subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [RenameXSupportMonomSubsetTheory.inlMembership_3, RenameXSupportMonomSubsetTheory.inrMembership_4, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (aevalId p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (.inl l) -
          Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) y (.inl l)) -
        (aevalId p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, l))))) -
          Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield, Pt.map, hy]
    abel
  rw [key]
  exact RenameXSupportMonomSubsetTheory.subEqAddNeg_2 hm hc

/-- 化简后得到valuesAux的等式。 -/
theorem valuesAux_2 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : ι) :
    valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [valuesAux, Pt.valBd3, elimTraceEnd_2, subgroupAux_11]

end CardPrimeCond_7

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open MvPolynomial NumberField modularCard

namespace NumFieldMvPolyCond_24

variable {F : Type} [Field F] [NumberField F]

theorem houseLeExp_2 {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * varLocalHeight c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : varLocalHeight c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (varLocalHeight c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem houseEqN_2 (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

/-- 逐步推得 ρ.support.card ≤ (k + 1) ^ k。 -/
theorem supportLeTotalDegree {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end NumFieldMvPolyCond_24

open NumFieldMvPolyCond_24 in
/-- 利用单调性证明条件 NumFieldMvPolyCond_24。 -/
theorem leTransMulNonneg_2 : NumFieldMvPolyCond_24 := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨hdegAux, hc⟩ := hS
  have hJA : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (modularCard.valueNonneg_7 _)) (hc 0)
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := supportLeTotalDegree ρ hι hsum
  have hvAux : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [houseEqN_2]
          exact mul_le_mul (houseLeExp_2 hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJA (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have diffExp : varLocalHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold varLocalHeight
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hvAux)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2A : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hNe7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2A
  have toNNRealSubm : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hNe7 toNNRealSubm, Real.log_mul n1 n2A, Real.log_pow, Real.log_pow, Real.log_exp] at diffExp
  have powBdA3 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have addLePow : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul powBdA3 addLePow]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0Aux (sub_nonneg.2 lc), la, lb, lc]

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple

namespace NumFieldPrimeCond_12

theorem prodEqSum_4 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem isUnitAux_11 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : WittVectorSubfieldCarrier p) := by
  have : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : WittVectorSubfieldCarrier p).coeff 0 = (q : ResGeo.PFC p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (ResGeo.PFC p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem wittVectorFrobenius_4 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : WittVectorSubfieldCarrier p) :
    (q : WittVectorSubfieldCarrier p) ^ a * (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[m] ((q : WittVectorSubfieldCarrier p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

/-- 改写后证明 eval z (MvPolynomial.map σ P) = 0。 -/
theorem evalIff_16 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ) (hq : IsUnit (q : WittVectorSubfieldCarrier p)) (hq0Aux : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → WittVectorSubfieldCarrier p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with den12
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hXEq_2
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hXEq_2, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), prodEqSum_4 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ hq0Aux)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : WittVectorSubfieldCarrier p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, hXEq_2, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : WittVectorSubfieldCarrier p) ^ D), prodEqSum_4 (q : WittVectorSubfieldCarrier p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem evalEq_240 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end NumFieldPrimeCond_12

open NumFieldPrimeCond_12 in
/-- 分情况证明条件 NumFieldPrimeCond_12。 -/
theorem castNeZeroNeZero : NumFieldPrimeCond_12 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have hq0Aux : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => evalIff_16 σ q (isUnitAux_11 hq hpq) hq0Aux y e z (ρ c)
      (hρ c) hz⟩
  rw [valuesAux, Pt.valBd3, wittVectorFrobenius_4]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
    · exact hz _
    · simp only [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
      split_ifs
      · exact hz m
      · simp
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · simp only [elimTraceEnd_3, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [elimTraceEnd_2, elimTraceEnd, apply_ite σ, -eval_map, evalEq_240]

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end
end

/- P.M76373 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion modularCard
open APF.PPM (sm6 UFRep)

variable [CardAbs]

def CardPrimeCond_8 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i ⊓ natAddZeta κ n)
        (supId (κ := κ) (φ := Unit) (s := s) p n
          (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) * A)

def CardPrimeCond_3 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (singleLe κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl i))) ^ E * A)

/-- 用存在条件刻画与有限类型的基数有关的性质。 -/
def CardPrimeCond_7 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n))
        (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (ElimCardValSubringCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValSubringCond → A ∈ smDep p _ _ 1 DA → ElimCardValSubringCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              smDep p _ _ 1 ElimCardValSubringCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i)
            (supId (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def CardPrimeCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ),
    MaxSubgroupCond x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodSubfield_8 p n k (evalWittVector p n ρ) τ γ (fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s),
          R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (sgElim κ n x i)
          ((∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def ArithAllDegreesFormCond_40 : Prop := PrimeDepCond_4 → CardPrimeCond_2 → PrimeMvPolyCond_14 → CardPrimeCond_8 → CardPrimeCond_3 → CardPrimeCond_7 → CardPrimeCond

def CardPrimeCond_4 : Prop := PrimeDepCond_7 → PrimeDepCond_4 → PrimeDepCond_8 CardAbs.normLePow →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (x : CardZModCond ι Unit s k) (N : ℝ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N
        (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (CardAbs.sz k : ℝ)) →
    ∀ i : Fin s, evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submodSubgroup_2 κ n i)
        (sgElim κ n x i) ≤ arTuple k s i / CardAbs.sz k

def CardPrimeCond_5 : Prop := PrimeDepCond_7 → PrimeDepCond_12 → PrimeDepCond_4 → PrimeDepCond_8 CardAbs.normLePow → CardPrimeCond →
    CardPrimeCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ)
    (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N
        (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (CardAbs.sz k : ℝ)) →
    MaxSubgroupCond x (fun j _ => g j) τ γ → SubmodSubfieldSubfieldCond p n s k z ρ pl g τ γ

def RulesCondSubgroupElimCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CardZModCond ι Unit s k),
  RulesCond (subgroupElim_2 ι κ Unit n s k x)

/-- 规定对数所需满足的全称条件。 -/
def NumFieldCardCond_5 : Prop := NumFieldMvPolyCond_24 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        toAffPt2 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCond ι Unit s k),
    (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) *
        (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCond k ((Q + 1) * CardAbs.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        MaxSubgroupCond x (fun j _ => g j) τ γ →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)

end Arithmetic.ConstTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 UFRep)

open Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.CardPrimeCond_8 in
/-- 分情况证明条件 CardPrimeCond_8。 -/
theorem transLeSubgroup [CardAbs] : CardPrimeCond_8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (sgA ι κ Unit s)) l, 0 ≤ valLtOne2 T l := fun T l => by
    unfold valLtOne2; split_ifs <;> norm_num
  rw [← subfieldEqSupEq (s := s) p ρ B, mulEqSupp2 _ _ A
      (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1) with hG
  set σ := ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) with hσ
  set y := valuesAux (s := s) (k := k) n z ρ pl with hy
  have hdegAux : ∀ a ∈ G.support, idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p 1 B :=
      fun a ha => by
    have e1 : idlEqP p (1 : κ → ℝ) B = idlEqP p (valLtOne2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valLtOne2]
    rw [e1, finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppEq_12 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          finsuppEq_37 p B a ha]
  have hOT : ∀ S : Finset (ProjH (depAux_58 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ smDep5 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha)] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inl ()))
          (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Aux := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_2 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ smDep7 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) :=
      depIffSupp5.2 fun b hb => ha2Aux.trans_le (depIffSupp3.1 h1 b hb)
    have h3 := mulDep6 h2 (depIffSupp3.2 fun b _ => degNonneg (hω _) b : A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecA : ∀ g : ι → Fin (trEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit : idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a =
        idlEqP p (valLtOne2 (univFilter_23 κ)) a + idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      rw [← addEq_111]; congr 1; funext toAffPt
      rcases toAffPt with ⟨b, c⟩; cases b <;> simp [valLtOne2, univFilter_23, univFilter_24]
    have hE : 2 * intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      have := hdegAux a ha1Aux; push Not at ha2Aux; linarith
    have h1 := subgroupSubfield_2 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
        (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb => hE.trans_le (depIffSupp3.1 h1 b hb))
    have h3 := mulDep5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold DepSubmodDepCond
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submodDep_8 p (subgroupAux_11 ι κ Unit n s) N y (singleLe κ n i) ⊔ submodDep_8 p (subgroupAux_11 ι κ Unit n s) N y (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleLe
  refine qMemSubmodDep_7 p _ N y _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA _

open APF.PPM.WCP.SuppWt (qMemDep2 valNonneg21) in
/-- 借助整数运算证明条件 CardPrimeCond_7。 -/
theorem supEqSubfield [CardAbs] : CardPrimeCond_7 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A ElimCardValSubringCond DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModEq_7 : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support,
        subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
          ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← RenameXSupportMonomSubsetTheory.inlGt_2 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomSubsetTheory.pointSubmod_3 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomSubsetTheory.pointSubmodGt]
  have hdegAux : ∀ J : ProjH (fun _ : ι => m + 1),
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        smDep p _ _ 1 ElimCardValSubringCond := by
    intro J
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (RenameXSupportMonomSubsetTheory.depUniv (p := p) i) (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt, APF.PPM.WCP.SuppWt.univEqOne] at hB
    rw [APF.PPM.WCP.SuppWt.univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulDep hB hH)
  have hoff : ∀ J : ProjH (fun _ : ι => m + 1), idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N) := by
    intro J hJA i' hi'
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) le_rfl
      (RenameXSupportMonomSubsetTheory.depPointSubmod (p := p) hi') (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) (subgroupAux_10 κ i') i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt] at hB
    exact qMemDep2 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJA)
          (mulDep hB hH)
  refine ⟨(isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
      (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
    fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  ·
    have hsplit : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [hZModEq_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        smDep5 p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha =>
          (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN
    have hptAux : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1),
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p)
            (valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hJA => ?_
      have hJ' : 2 * intermediateFieldAux_2 k s * N < idlEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJA).2
      have hI := RenameXSupportMonomSubsetTheory.monomialMemDep (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
        (IntegerPrimeVanishingCriterion.CardPrimeCond_7.depInl (p := p) i _ (IntegerPrimeVanishingCriterion.CardPrimeCond_7.valuesAux_2 (m + 1) z ρ pl i g)) hJ'
      have := mulDep5 (valNonneg21 _) hI
          (subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleLe
    refine IntegerPrimeVanishingCriterion.CardPrimeCond_7.qMemSubmodDep_7 _ _ (hptAux _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux _

end Arithmetic.ConstTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  ConstTuple.PlaceA ConstTuple.ContainsSpecialLinearNumField
open APF.PPM (sm6 UFRep)

section unifEqRoot
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittVectorSubfieldCarrier p}

variable (p dep N y) in
private def submodSubfield_18 (w : APF.PPM.sm6 (IhCases L V)) :
    Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (submodDep_8 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype

private theorem submodSubfieldIffDep_2 {w : APF.PPM.sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} :
    Q ∈ submodSubfield_18 p dep N y w ↔ DepSubmodDepCond p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem submodSubfieldEq_3 (w w' : APF.PPM.sm6 (IhCases L V)) :
    submodSubfield_18 p dep N y (w ⊓ w') = submodSubfield_18 p dep N y w ⊔ submodSubfield_18 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem qMemSubmodSubfield {w : APF.PPM.sm6 (IhCases L V)}
    {l : List (APF.PPM.sm6 (IhCases L V))}
    {Q : psIdl (ResGeo.PFC p) dep} (h : Q ∈ submodSubfield_18 p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ submodSubfield_18 p dep N y x) :
    Q ∈ submodSubfield_18 p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submodSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submodSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submodSubfieldIffDep_2.2 ⟨h1, h2, h3⟩

private theorem qMemSubmodSubfield_3 {v : V} {T : Finset L} {θ : ℝ} {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ smDep5 p dep (ResGeo.PFC p) N)
    (hQ : Q ∈ smDep4 dep (ResGeo.PFC p) (y v) (valLtOne2 T) (θ * N)) :
    Q ∈ submodSubfield_18 p dep N y (.atom (.t v T θ)) :=
  submodSubfieldIffDep_2.2 ⟨h, hQ⟩
end unifEqRoot

private theorem depEqCoeff_3 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : Pt p L (ResGeo.PFC p)) (l : L)
    (h : 0 < dep l) : algIndepEqZero dep (ResGeo.PFC p) y (X (bottomA l h)) =
        C ((y l).coeff 0) + X (bottomA l h) := by
  rw [algIndepEqZero, ev, aeval_X]
  show ((Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) dep) y + aevalId p dep (ResGeo.PFC p) :
      Pt p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, aevalEqEqBottom l h]
  rfl

private theorem coeffEq_96 {p : ℕ} [Fact p.Prime] {w : WittVectorSubfieldCarrier p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

/-- 分情况证明条件 CardPrimeCond_3。 -/
theorem oneLeCastInl [CardAbs] : CardPrimeCond_3 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < subgroupAux_11 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have toFunFinsupp : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) (grpOver p _ _ (X (pl i))) =
      X (bottomA _ hm0) ^ p ^ m := by
    rw [grpOver, aeval_X, map_pow, aevalEqEqBottom (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [toFunFinsupp]
  have logDetGt := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) hm0 rfl j
  have hDepMembershipEq := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipEq
  have hBottomEqBy : (X (bottomA _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (hDepMembershipEq 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have hBottomEqBy_2 : (X (bottomA _ hm0) ^ p ^ m : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) ∈ smDep p _ _
      1 k := by
    have := SigDep.qDep (logDetGt 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1), algIndepEqZero (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p)
      (valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (bottomA _ hm0) ^ p ^ m - X (bottomA _ h0)) ∈ smDep3 p _ _ (valLtOne2 (subgroupAux_10 κ i)) 1 := fun g => by
    have sr57 : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have submodZMod_12 : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) = ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) :=
        map_natCast _ _
    rw [map_sub, map_pow, depEqCoeff_3, depEqCoeff_3, sr57, submodZMod_12, add_pow_char_pow, ← map_pow,
        coeffEq_96 hw,
      (add_sub_add_left_eq_sub)]
    have h1 := SigDep.qDep5 (logDetGt (valLtOne2 (subgroupAux_10 κ i)) 1)
    have h2 := SigDep.qDep5 (hDepMembershipEq (valLtOne2 (subgroupAux_10 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, valLtOne2, ite_eq_left (by simp [subgroupAux_10])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have y0A : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (bottomA _ hm0) ^ p ^ m : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) =
      U at hBottomEqBy_2 iU ⊢
  -- 用 π 代表上式，随后只需处理这个新变量。
  generalize (X (bottomA _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) = π at hDepMembershipEq hBottomEqBy iU ⊢
  refine submodSubfieldIffDep_2.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodSubfieldEq_3, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ smDep5 p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (mulDep (powDep hBottomEqBy j)
        (powDep (Submodule.sub_mem _ hBottomEqBy_2 hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldAux_2 k s) * N < j
  · refine Submodule.mem_sup_right (qMemSubmodSubfield_3 hOT ?_)
    rw [y0A, depE9, mul_assoc]
    refine SigDep.mulSmDep (SigDep.valNonneg21 _)
      (SigDep.qDep2 (SigDep.qDep5 (hDepMembershipEq _ j)) ?_) _
    rwa [valLtOne2, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submodSubfield_18 p _ N
        (valuesAux (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s))) := fun g =>
      qMemSubmodSubfield_3 hOT (powMemSubmodDep (SigDep.valNonneg21 _) (iU g) (by
        rw [Nat.cast_sub hjE]
        linarith) _ _)
    refine Submodule.mem_sup_left (qMemSubmodSubfield (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow _

end Arithmetic.ConstTuple.RuleSystem.Over

end

end
end

/- P.M09089 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)

def PrimeNeZeroCond_87 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
    (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
      PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
      |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
        1 / k * G.relDep s ζ E σ

def DepCond_14 : Prop := G.DepNeZeroDep → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → DepCondDepCond dep C 1 → ε ≤ 1 → 100 * ((sgEval dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : PPM.WittGeo.BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.SrLam (PPM.WittGeo.fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_87 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def MaxMinMaxCond : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ maxAux_15 b ∧ maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧
    maxAux_15 b * k * minMax_2 b k ≤ 1 / k

def ComparisonConstantMaxCond : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ maxSqrt b n (minMax_2 b k) ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (minMax_2 b k / maxSqrt b n (minMax_2 b k)) ∧
  maxSqrt b n (minMax_2 b k) ≤ comparisonConstant b n k ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (maxMaxSqrt b n (minMax_2 b k) / 2) ∧
  max (maxMaxSqrt_2 b n (minMax_2 b k)) (maxMaxSqrt_3 b n (minMax_2 b k)) ≤ comparisonConstant b n k
def ArithConstantFamilyCond_12 : Prop := MaxMinMaxCond → ComparisonConstantMaxCond

def ComparisonConstantComputable : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstant b n k ≤ comparisonConstant b' n' k'
def ComputableComparisonConstant : Prop := Computable comparisonConstantDiagonal

end Arithmetic.E.ConstantFamily
end
end
