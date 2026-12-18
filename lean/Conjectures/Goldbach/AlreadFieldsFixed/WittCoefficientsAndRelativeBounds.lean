import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.WittPolynomials
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeConstants

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 按维特坐标考察系数族与截断条件。另写出相对次数的高度估计，并把基域取为有理数域。 -/

/- P.M74841 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 汇集F、mono等数据。 -/
structure TotalTop (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
/-- 由MvPolynomial构造mvPolyWittVector_2。 -/
abbrev mvPolyWittVector_2 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
/-- 按条件分段定义该量。 -/
def mvPolynomialWittVector_3 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
/-- 用幂运算定义analyticAtMatrix。 -/
def analyticAtMatrix {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
/-- 由eval₂构造evalIffAeval_2。 -/
def evalIffAeval_2 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
/-- 由eval₂构造wittVec22。 -/
def wittVec22 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WVD.coeffEqSupp p K A) x P
/-- 按条件分段定义inlE。 -/
def inlE {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
/-- 汇集i₀、P等数据。 -/
structure MvPolyWittVectorDegJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ) (y : R)
    (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
/-- 逐点定义M。 -/
def MvPolyWittVectorDegJacData.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) : R :=
        -(E.u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
/-- 汇集ξ、finIdx等数据。 -/
structure RootParFinrankBoundJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ)
    (B : Type) where
  ξ : B → Fin s → R
  finIdx : B → Fin s → R
  inv : ∀ β i, ξ β i * finIdx β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ finIdx β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → MvPolyWittVectorDegJacData p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  genEqOne : jac root = 1
  genEq_5 : ∀ β h, jac β = jac (par β) * (E β h).M
/-- 汇集f、x等数据。 -/
structure RootParFinrankBoundJacData.Pt {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ}
    {B : Type} (𝒯 : RootParFinrankBoundJacData p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  subMemL : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  statement_eq_proof_type : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β))
      (𝒯.E β h).P).coeff j = 0
/-- 按条件分段定义aevalInlEq。 -/
def aevalInlEq (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    mvPolyWittVector_2 R s m →ₐ[R] mvPolyWittVector_2 R s m :=
  aeval fun v => ((inlE p (A := mvPolyWittVector_2 R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (v.1, j)) :
        WittVector p (mvPolyWittVector_2 R s m))).coeff (v.2 + 1)
end Arithmetic.submoduleMatrix.elim2
end
end
end

/- P.M80580 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
/-- 汇集gen、fr等数据。 -/
structure GenFrRootJacData (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ)
    (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
      (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  genEqOne : jac root = 1
  genEq_5 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  hOneEq_2 : ω 0 = 1
  hIsUnitLeG : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b,
        aeval (fun i => gen (fr root i)) (μ b) * ω b
namespace GenFrRootJacData
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
end GenFrRootJacData
/-- 由Option构造jacAux。 -/
abbrev jacAux (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s
variable (p : ℕ) [Fact p.Prime]
/-- 逐点定义smoothTransitionLog。 -/
def smoothTransitionLog {s m : ℕ} : jacAux s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1
/-- 逐点定义elimCoeff。 -/
def elimCoeff {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A)
    (t : Fin s → A) :
    jacAux s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t
variable (K : Type) [Field K] [CharP K p]
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 要求存在性。 -/
def SubalgebraEndMvPolyCond {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ)
    (q : mvPolyWittVector_2 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ subalgebraEnd_3 : MvPolynomial (jacAux s m) R, (∀ a, subalgebraEnd_3.coeff a ∈ V) ∧ PolyH (smoothTransitionLog p) κ subalgebraEnd_3 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A)
        (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v =>
          (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (elimCoeff p u u' t) subalgebraEnd_3
/-- 要求该结论。 -/
def SubmodCoeffCond_3 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → SubalgebraEndMvPolyCond p K V (2 * W) q 0 0 0
/-- 要求min。 -/
def SubmodCoeffCond_2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    PolyH (mvPolynomialWittVector_3 p i₀) N (aevalInlEq p R m e i₀ q) → SubalgebraEndMvPolyCond p K V (4 * W) q e 0 (min N W)
/-- 要求该结论。 -/
def SubmodCoeffCond_4 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → ∀ e : Fin s → ℤ, SubalgebraEndMvPolyCond p K V (2 * W) q e 1 W
/-- 要求系数恒等式。 -/
def CharPWittVectorCond_2 : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ)
    (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 →
      (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j
/-- 要求幂恒等式。 -/
def MvPolyPolyCond_9 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A)
    (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), PolyH d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support,
      C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)
/-- 要求SubmodCoeffCond_3。 -/
def ArithSubmodMatrixCond_14 : Prop := MvPolyPolyCond_9 → SubmodCoeffCond_3 p K
/-- 要求SubmodCoeffCond_2。 -/
def ArithSubmodMatrixCond_9 : Prop := CharPWittVectorCond_2 p → MvPolyPolyCond_9 → SubmodCoeffCond_2 p K
/-- 要求SubmodCoeffCond_4。 -/
def ArithSubmodMatrixCond_7 : Prop := CharPWittVectorCond_2 p → MvPolyPolyCond_9 → SubmodCoeffCond_4 p K
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end
section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
/-- 用外延性验证x.coeff的等价刻画。 -/
theorem coeffIffWittVector {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ)
    (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔ WittVector.truncate (m + 1) x =
        WittVector.truncate (m + 1) y := by
  constructor
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 由线性关系推出幂恒等式。 -/
theorem toNatEq_6 (e : ℤ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    e.toNat % p ^ m = ((e % (p : ℤ) ^ m).toNat + (-e).toNat) % p ^ m := by
  have hn : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h1 : ((e % (p : ℤ) ^ m).toNat : ℤ) = e % (p : ℤ) ^ m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  have h2 := Int.toNat_sub_toNat_neg e
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h1, Nat.cast_pow,
      Int.emod_add_emod]
  congr 1
  linarith
/-- 改写后证明乘积恒等式。 -/
theorem mulEqPow_20 {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (hvAux : v ^ P = v ^ (r + N)) (hc : c * a = 1)
    (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N * (y * h + y * c ^ P * u' * hvAux - y * c ^ P * u' *
      v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2
/-- 改写后证明该结论。 -/
theorem primeAux_4 : ∀ (p : ℕ) [Fact p.Prime], CharPWittVectorCond_2 p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have hv0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key hv0Aux ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [coeffIffWittVector] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine mulEqPow_20 (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, WVD.ToIZero.wittVec9 hv0Aux e.toNat,
        WVD.ToIZero.wittVec9 hv0Aux (_ + _),
      toNatEq_6 e hp m]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp m), ← map_pow, WVD.wittEqOne hv0Aux]
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqSupport {ι : Type} (d : ι → ℕ) (b : ι →₀ ℕ) :
    Finsupp.weight d b = ∑ v ∈ b.support, d v * b v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm]
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial in
/-- 整理多项式得MvPolyPolyCond_9。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.MvPolyPolyCond_9 := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    rw [Finset.prod_congr rfl (fun v _ => (pow_mul (z i₀) (d v) (b v)).symm),
        Finset.prod_pow_eq_pow_sum,
      ← Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.finsuppEqSupport, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← hG v, mul_pow]
  rw [hG', hz]
  ring
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
variable (p : ℕ)
/-- 用幂运算定义mvPolyAux_641。 -/
def mvPolyAux_641 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (jacAux s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)
/-- 用幂运算定义finsuppSingle_33。 -/
def finsuppSingle_33 {s m : ℕ} (v : Fin s × Fin m) : jacAux s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))
/-- 化简后证明mvPolyAux_641恒等式。 -/
theorem mvPolyEqMonom_11 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (mvPolyAux_641 p v : MvPolynomial (jacAux s m) R) = monomial (finsuppSingle_33 p v) 1 := by
  simp only [mvPolyAux_641, finsuppSingle_33, X, monomial_pow, one_pow, Finsupp.smul_single_one,
      monomial_mul_monomial,
    mul_one]
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppEqPow_10 {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (smoothTransitionLog p) (finsuppSingle_33 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [finsuppSingle_33, map_add, Finsupp.weight_apply, smoothTransitionLog, Fin.val_succ]
  ring
/-- 改写后证明bind₁恒等式。 -/
theorem bindEqSupport {R : Type} [CommRing R] {s m : ℕ} (q : mvPolyWittVector_2 R s m) :
    bind₁ (mvPolyAux_641 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • finsuppSingle_33 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, mvPolyEqMonom_11, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]
/-- 改写后证明属于给定集合。 -/
theorem bindMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : mvPolyWittVector_2 R s m) (hq : ∀ b, q.coeff b ∈ V) (a : jacAux s m →₀ ℕ) :
    (bind₁ (mvPolyAux_641 p) q).coeff a ∈ V := by
  rw [bindEqSupport, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem
/-- 由整数约束推出PolyH。 -/
theorem bindMvPoly_3 {R : Type} [CommRing R] {s m W : ℕ} (q : mvPolyWittVector_2 R s m)
    (hW : PolyH (analyticAtMatrix p) W q) :
    PolyH (smoothTransitionLog p) (2 * W) (bind₁ (mvPolyAux_641 p) q) := by
  intro a ha
  rw [bindEqSupport] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, finsuppEqPow_10, smul_eq_mul, smul_eq_mul, analyticAtMatrix]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
/-- 逐点验证该结论。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_5 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_14 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.mvPolyAux_641 p) q,
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.bindMemV p V q hq,
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.bindMvPoly_3 p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.mvPolyAux_641, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
end
end
end

/- P.M25012 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 要求属于Φ.F。 -/
def CoeffCond_6 {S : Type} [CommRing S] (Φ : MulSubgroups S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)
/-- 要求MulSubgroups等条件同时成立。 -/
def CharPMonotoneCond : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : MulSubgroups S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : MulSubgroups (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ CoeffCond_6 p Φ α γ m a) ∧
  (∀ γ a, AnalyticAtH Φ γ m a → CoeffCond_6 p Φ α γ m a ∧ (a.coeff 0 = 0 → CoeffCond_6 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, CoeffCond_6 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)
/-- 要求属于Ψ.F。 -/
def MvPolyMonotoneCond : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
    (c : Λ →+* W)
  (Ψ : MulSubgroups W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i,
        eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))
/-- 要求系数恒等式。 -/
def CharPWittVectorCond : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ]
    [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff
      (j + 1) +
    (eval₂ c (fun i => depSR.algIndepEqZero j (a i)) P).coeff (j + 1)
/-- 要求CharPWittVectorCond。 -/
def ArithSubmodMatrixCond_17 : Prop := MvPolyMonotoneCond → CharPWittVectorCond p
/-- 要求PolyH等条件同时成立。 -/
def SubmodCoeffCond : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s) (Q : mvPolyWittVector_2 R s m),
  (∀ N, PolyH (analyticAtMatrix p) N Q → PolyH (analyticAtMatrix p) N (aevalInlEq p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (aevalInlEq p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
      eval₂ f v' (aevalInlEq p R m e i₀ Q) =
    eval₂ f (fun v => ((inlE p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else inlE p 1 fun j => v' (v.1, j)) :
          WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q
open Classical in
/-- 按条件分段定义eNNReal_3。 -/
def eNNReal_3 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0
/-- 要求所需的x存在。 -/
def ENNRealENNRealCond_4 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤
/-- 要求幂的上界。 -/
def ENNRealENNRealCond_3 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求幂的上界。 -/
def ENNRealENNRealCond_2 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求所需的x存在。 -/
def ENNRealENNRealCond : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求所需的u存在。 -/
def SubmodFinrankCond_5 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R),
      (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0
end Arithmetic.submoduleMatrix.elim2
end
end
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]
/-- 改写后证明幂恒等式。 -/
theorem finsuppEqProd {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← WVD.prodEq_9, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [finsuppEqInl, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]
/-- 改写后证明乘积恒等式。 -/
theorem prodEqRange {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeLePow_3 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤
    2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]
/-- 借助单调性证明Finsupp.weight。 -/
theorem eNNReal_9 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * eNNReal_3 p (m := m) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b := by
  unfold eNNReal_3
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b =
        Finsupp.weight (analyticAtMatrix p) b + Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      simp only [finsuppEqInl, mul_add, Finset.sum_add_distrib]
    have isUnitAux_123 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have hPowNeENNReal : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have isUnitAux_124 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have hPowNeENNReal_2 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hlowAux : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel isUnitAux_123 hPowNeENNReal, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
          rw [ENNReal.mul_inv_cancel isUnitAux_124 hPowNeENNReal_2, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (analyticAtMatrix p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * x ^ Finsupp.weight (analyticAtMatrix p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (analyticAtMatrix p) b * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by ring
  · simp
/-- 用归纳法证明Finsupp.weight。 -/
theorem finsuppBound_10 (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b := by
  rw [finsuppEqProd, finsuppEqProd]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ analyticAtMatrix p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : mvPolynomialWittVector_3 p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : analyticAtMatrix p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := WVD.powBoundAux_117 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) +
          p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptAux : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with hBall2
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [prodEqRange i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prodEqRange i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at hprodA
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (rangeLePow_3 (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1),
        (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ analyticAtMatrix p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact hprodA)
    _ = _ := by ring
end Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
open Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2 in
/-- 改写后证明ENNRealENNRealCond_2。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_5 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
  intro s l x hp _ hx1 hx i y
  have h1 := eNNReal_9 p (l := l) (y := y) hx1.le hx i
  have h2 := finsuppBound_10 p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : Arithmetic.submoduleMatrix.elim2.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.analyticAtMatrix p) b := by
    simp [Arithmetic.submoduleMatrix.elim2.eNNReal_3]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2
end
end
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
/-- 取countA为∑' a, A.indicator 1 a。 -/
def countA {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a
/-- 逐步推得A.ncard的上界。 -/
theorem ncardLeCount {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ countA A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, countA]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp
/-- 改写后证明A.ncard恒等式。 -/
theorem ncardEqCount {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = countA A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, countA,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp
/-- 分情形证明和式的上界。 -/
theorem sumBound_23 {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a,
    (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp
/-- 分情形证明和式恒等式。 -/
theorem sumEqPow_2 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn
/-- 由整数约束推出和式恒等式。 -/
theorem sumEq_225 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
/-- 整理多项式得和式恒等式。 -/
theorem sumEqPow_4 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [sumEq_225 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), sumEqPow_2,
    ENNReal.one_sub_inv_two, inv_inv]
  ring
/-- 由整数约束推出和式的上界。 -/
theorem natAbsBound_3 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have hdivAux : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ,
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [hdivAux]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := sumEqPow_4 0
        simpa using this
/-- 验证乘积恒等式。 -/
theorem sumEq_33 (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i,
        g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sumEq_33 g s, pow_succ]
    try ring
/-- 借助单调性证明乘积的上界。 -/
theorem mulBoundAux_68 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr
/-- 借助单调性证明乘积的上界。 -/
theorem mulBoundAux_56 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr
/-- 改写后证明幂为一。 -/
theorem powEqOne_13 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
/-- 改写后证明幂恒等式。 -/
theorem powEq_177 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t),
      powEqOne_13,
    one_mul]
/-- 借助单调性证明幂的上界。 -/
theorem powBoundAux_124 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [powEq_177 a k j, powEq_177 b j k, add_comm k j]
  gcongr
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_104 {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [powEq_177 a k j, powEq_177 b j k, add_comm k j] at h
  have h2 := mulBoundAux_68 h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, powEqOne_13, mul_one, mul_one] at h2
  exact_mod_cast h2
/-- 借助单调性证明幂的上界。 -/
theorem aLePow_4 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, powEqOne_13, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _
/-- 借助单调性证明幂的上界。 -/
theorem powBoundAux_244 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _
/-- 用反证法证明所需的w存在。 -/
theorem existsPushNegENNReal {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (hAevalGtElim : Q ≠ 0) (elimAux_170 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞))
    (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w =>
        mulBoundAux_56 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := mulBoundAux_68 h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hAevalGtElim elimAux_170, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)
end Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 由hl推出ENNRealENNRealCond。 -/
theorem arithmeticSubmodMatrix_33 (hN : ENNRealENNRealCond_4 p) (hU : ENNRealENNRealCond_3 p) (hL : ENNRealENNRealCond_2 p) :
    ENNRealENNRealCond p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hNeA, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hNeA, htop, fun i y =>
      ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩
end Arithmetic.submoduleMatrix.elim2
end
end
end

/- P.M62936 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
variable (p : ℕ) [Fact p.Prime]
open Classical in
/-- 按条件分段定义finsuppWeight_11。 -/
def finsuppWeight_11 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0
/-- 由定义得eNNReal_3恒等式。 -/
theorem eNNRealEqFinsuppWeight {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    eNNReal_3 p x A = ∑' b, finsuppWeight_11 p x A b := rfl
/-- 化简后证明analyticAtMatrix非零。 -/
theorem valueNeZero_236 {s m : ℕ} (v : Fin s × Fin m) : analyticAtMatrix p v ≠ 0 := by
  simp [analyticAtMatrix, (Fact.out : p.Prime).ne_zero]
/-- 化简后证明Fin。 -/
theorem finsuppBd2 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (valueNeZero_236 p v) b).trans hb
/-- 分情形证明和式恒等式。 -/
theorem countEqENNReal {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * countA {b | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ A b} =
        eNNReal_3 p x A * (1 - x)⁻¹ := by
  simp only [countA, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, eNNRealEqFinsuppWeight, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [finsuppWeight_11, if_pos hA, ← sumEqPow_2]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (analyticAtMatrix p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [finsuppWeight_11, Set.indicator_apply, hA]
end Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 由hl推出WVD.ToSum.Z。 -/
theorem ltOfLtOfLe_5 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WVD.ToSum.Z m w) :
    WVD.ToSum.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)
/-- 由carrier构造该量。 -/
def addSubgroupWittVector_2 (n : ℕ) : AddSubgroup (WittVector p S) :=
  { carrier := {w | WVD.ToSum.Z n w}
  , add_mem' hx hy := (WVD.depSR.coeff17 hx hy).1
    zero_mem' l _ := by simp
    neg_mem' {w} hw := by
      have e := WittVector.eq_iterate_verschiebung hw
      intro l hl
      show (-w).coeff l = 0
      rw [e, ← iterate_map_neg]
      exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl }
variable (p S) in
/-- 由toNat构造wittVector_85。 -/
def wittVector_85 [CharP S p] : WVD.MulSubgroups (WittVector p S) where
  F x := addSubgroupWittVector_2 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := ltOfLtOfLe_5 (by omega) (WVD.ToSum.Z.mul ha hb)
/-- 由整数约束推出Monotone。 -/
theorem monotoneWittVector_6 [CharP S p] : Monotone (wittVector_85 p S).F :=
  fun _ _ hxy _ hw => ltOfLtOfLe_5 (by omega) hw
/-- 分情形证明系数恒等式。 -/
theorem coeffEq_214 {n : ℕ} (x y : WittVector p S) (hy : WVD.ToSum.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WVD.ToSum.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [selA, if_neg (not_not.2 hl)]
  have hs := WVD.depSR.coeff17 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [selA, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, selA, selA, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]
/-- 用归纳法证明WVD.ToSum.Z等条件同时成立。 -/
theorem coeffEq_215 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WVD.ToSum.Z n (f i)) :
    WVD.ToSum.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WVD.depSR.coeff17 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩
/-- 改写后证明系数恒等式。 -/
theorem coeffEq_139 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WVD.ToSum.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]
/-- 逐点验证系数恒等式。 -/
theorem evalEq_179 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WVD.depSR.wittVecE26 j (a i)
  exact WVD.wittIffCoeff.1 h 0 (Nat.zero_le j)
/-- 用外延性验证WVD.ToSum.Z等条件同时成立。 -/
theorem subsemiringDepEqCoeff_2 (a : WittVector p S) (j : ℕ) :
    WVD.ToSum.Z (j + 1) (a - WVD.depSR.algIndepEqZero j a) ∧ (a - WVD.depSR.algIndepEqZero j a).coeff (j + 1) =
        a.coeff (j + 1) := by
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have htrAux : WVD.depSR.algIndepEqZero j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [selA]
    simp [WVD.depSR.algIndepEqZero]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WVD.depSR.algIndepEqZero j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [htrAux]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [selA, if_neg (by omega)]
  · rw [selA, if_pos (by omega)]
end Arithmetic.submoduleMatrix.elim2
open MvPolynomial Arithmetic.submoduleMatrix.elim2 in
/-- 逐点验证该结论。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_4 : ∀ (p : ℕ) [Fact p.Prime],
    Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_17 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_17 Arithmetic.submoduleMatrix.elim2.CharPWittVectorCond
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WVD.depSR.algIndepEqZero j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZImpl : ∀ i, WVD.ToSum.Z (j + 1) (h i) := fun i => (subsemiringDepEqCoeff_2 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittVector_85 p S) 0
      (j + 1) P.totalDegree t h P monotoneWittVector_6
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      ltOfLtOfLe_5 (by simp) (hZImpl i)⟩) le_rfl).2
  have hAevalEq_67 : t + h = a := by funext i; simp [hh]
  rw [hAevalEq_67] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hGt_15 : WVD.ToSum.Z (j + 2) R := ltOfLtOfLe_5 (by simp; omega) hT'
  have htermA : ∀ i ∈ (Finset.univ : Finset σ), WVD.ToSum.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => ltOfLtOfLe_5 (by simp) (WVD.ToSum.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZImpl i))
  have hsum := coeffEq_215 Finset.univ _ (j + 1) htermA
  have hY := WVD.depSR.coeff17 hsum.1 (ltOfLtOfLe_5 (by omega) hGt_15)
  have ePImpl : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [ePImpl, coeffEq_214 _ _ hY.1, hY.2, hsum.2, hGt_15 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffEq_139 _ _ (hZImpl i), ht, evalEq_179, (subsemiringDepEqCoeff_2 (a i) j).2]
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD
variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
/-- 以求和定义mvPolyAux_421。 -/
def mvPolyAux_421 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel
/-- 由定义得mvPolyAux_421恒等式。 -/
theorem mvPolyEqEval_14 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    mvPolyAux_421 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl
/-- 要求属于Ψ.F。 -/
def EvalPderivCond_3 (c : Λ →+* W) (Ψ : MulSubgroups W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    mvPolyAux_421 c a h P ∈ Ψ.F (κ * d - 2 * δ)
variable {c : Λ →+* W} {Ψ : MulSubgroups W} {κ δ : ℕ} {a h : σ → W}
/-- 改写后证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : EvalPderivCond_3 c Ψ κ δ a h d P)
    (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) : EvalPderivCond_3 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2
/-- 化简后证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.aevalIff (d : ℕ) : EvalPderivCond_3 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp
/-- 由线性关系推出EvalPderivCond_3。 -/
theorem EvalPderivCond_3.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : EvalPderivCond_3 c Ψ κ δ a h d P) : EvalPderivCond_3 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩
/-- 化简后证明EvalPderivCond_3。 -/
theorem arithmeticSubmodMatrix_39 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    EvalPderivCond_3 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [mvPolyEqEval_14]
/-- 分情形证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.genMvPoly (hΨ : Monotone Ψ.F) (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) (i : σ) :
    EvalPderivCond_3 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (integerAux_19 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (integerAux_19 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have hrem : mvPolyAux_421 c a h (X i * Q) =
        (a i + h i) * mvPolyAux_421 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [mvPolyEqEval_14, mvPolyEqEval_14, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [hrem]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)
/-- 用归纳法证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.succPowSucc_4 (hΨ : Monotone Ψ.F)
    (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    EvalPderivCond_3 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.genMvPoly hΨ integerAux_19 i
/-- 用归纳法证明EvalPderivCond_3。 -/
theorem sumGtMonom (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    EvalPderivCond_3 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact arithmeticSubmodMatrix_39 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.succPowSucc_4 hΨ integerAux_19 x b
/-- 改写后证明MvPolyMonotoneCond。 -/
theorem asSumSumInduction : MvPolyMonotoneCond := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc integerAux_19 hg
  have hP : EvalPderivCond_3 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (EvalPderivCond_3 c Ψ κ δ a h g) (fun _ _ => EvalPderivCond_3.add)
      (EvalPderivCond_3.aevalIff g) fun m hm => ?_
    exact (sumGtMonom hΨ hc integerAux_19 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [mvPolyEqEval_14] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
end Arithmetic.submoduleMatrix.elim2
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal
/-- 逐点验证eNNReal_3恒等式。 -/
theorem eNNReal_6 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ analyticAtMatrix p v)⁻¹ := by
  rw [← WVD.prodEq_9]
  unfold eNNReal_3
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]
/-- 改写后证明eNNReal_3不等。 -/
theorem eNNReal_14 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [eNNReal_6]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : analyticAtMatrix p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'
/-- 用幂运算定义该量。 -/
def arithmeticSubmodMatrix_67 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)
/-- 改写后证明幂恒等式。 -/
theorem powEq_246 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmodMatrix_67 N ^ N = 2⁻¹ := by
  unfold arithmeticSubmodMatrix_67
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]
/-- 由rpow_pos推出该量为正。 -/
theorem valuePos_106 (N : ℕ) : 0 < arithmeticSubmodMatrix_67 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)
/-- 用反证法证明小于一。 -/
theorem oneStrictBound_27 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmodMatrix_67 N < 1 := by
  by_contra h
  have h1 : 1 ≤ arithmeticSubmodMatrix_67 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [powEq_246 hN] at h1
  exact absurd h1 (by norm_num)
end Arithmetic.submoduleMatrix.elim2
/-- 由hN推出ENNRealENNRealCond_4。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_2 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_4 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic.submoduleMatrix.elim2.oneStrictBound_27 hN
  exact ⟨_, Arithmetic.submoduleMatrix.elim2.valuePos_106 _, hx, Arithmetic.submoduleMatrix.elim2.powEq_246 hN,
    Arithmetic.submoduleMatrix.elim2.eNNReal_14 p hx⟩
end
end
end

/- P.M94384 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open WVD
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MulSubgroups S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}
omit [Fact p.Prime] in
/-- 借助单调性证明AnalyticAtH。 -/
theorem CoeffCond_6.mulLeMulOfNonnegRightGcongr (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtH Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))
omit [Fact p.Prime] in
/-- 由线性关系推出CoeffCond_6。 -/
theorem CoeffCond_6.mono (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (h : γ ≤ δ) :
    CoeffCond_6 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)
/-- 改写后证明CoeffCond_6。 -/
theorem CoeffCond_6.aevalIff : CoeffCond_6 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _
/-- 由hj推出CoeffCond_6。 -/
theorem CoeffCond_6.add (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (hb : CoeffCond_6 p Φ α γ m b) :
    CoeffCond_6 p Φ α γ m (a + b) :=
  fun j hj => (AnalyticAtH.add (ha.mulLeMulOfNonnegRightGcongr hΦ hj) (hb.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl
/-- 由hj推出CoeffCond_6。 -/
theorem CoeffCond_6.exAlgClos (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) : CoeffCond_6 p Φ α γ m (-a) :=
  fun j hj => (AnalyticAtH.exAlgClos (ha.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl
/-- 用归纳法证明CoeffCond_6。 -/
theorem CoeffCond_6.mprA (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, CoeffCond_6 p Φ α γ m (c i)) : CoeffCond_6 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoeffCond_6.aevalIff
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
omit [Fact p.Prime] in
/-- 由hj推出CoeffCond_6。 -/
theorem CoeffCond_6.coeffCond_11 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) : CoeffCond_6 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)
omit [Fact p.Prime] in
/-- 由多项式不等式推出CoeffCond_6。 -/
theorem CoeffCond_6.coeffCond_14 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) (h0 : a.coeff 0 = 0) :
    CoeffCond_6 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
/-- 改写后证明CoeffCond_6。 -/
theorem CoeffCond_6.wittVec6 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    CoeffCond_6 p Φ α γ m (ToSum.wittVec6 p i x) := by
  intro j _
  rw [ToSum.wittVecE18]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _
/-- 改写后证明CoeffCond_6。 -/
theorem CoeffCond_6.congr (ha : CoeffCond_6 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : CoeffCond_6 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj
/-- 整理多项式得CoeffCond_6。 -/
theorem CoeffCond_6.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a)
    (hb : CoeffCond_6 p Φ α δ m b) :
    CoeffCond_6 p Φ α (γ + δ) m (a * b) := by
  refine CoeffCond_6.congr (a := (∑ i ∈ Finset.range (m + 1), ToSum.wittVec6 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), ToSum.wittVec6 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine CoeffCond_6.mprA hΦ fun i hi => CoeffCond_6.mprA hΦ fun l hl => ?_
    rw [ToSum.wittVecE34]
    apply CoeffCond_6.wittVec6
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← ToSum.wittVec28, ← ToSum.wittVec28]
/-- 由carrier构造addSubgroupWittVector。 -/
def addSubgroupWittVector (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) :=
  { carrier := {a | CoeffCond_6 p Φ α γ m a}
  , add_mem' ha hb := CoeffCond_6.add hΦ ha hb
    zero_mem' := CoeffCond_6.aevalIff
    neg_mem' ha := CoeffCond_6.exAlgClos hΦ ha }
/-- 由hΦ构造wittVector_92。 -/
def wittVector_92 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : MulSubgroups (WittVector p S) where
  F γ := addSubgroupWittVector hΦ α γ m
  one := by
    show CoeffCond_6 p Φ α 0 m 1
    exact CoeffCond_6.coeffCond_11 hΦ AnalyticAtH.ackMem
  mul {x y u v} hu hvAux := by
    show CoeffCond_6 p Φ α (x + y) m (u * v)
    exact CoeffCond_6.mul hΦ hu hvAux
/-- 分情形证明系数恒等式。 -/
theorem coeffEqWittVector_3 (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2A := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [selA]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2A)) := by
    have singleIdentity : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have evalIdentity : WittVector.select P b + b2A = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -singleIdentity - evalIdentity
  have hab := depSR.coeff17 (hi a) (hi b)
  have hcab := depSR.coeff17 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selA]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [selA]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [selA]; simp [P]
    have h3 : b2A.coeff j = b.coeff j := by rw [selA]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [selA]
      simp [P, hl]
omit [Fact p.Prime] in
/-- 由多项式不等式推出AnalyticAtH。 -/
theorem CoeffCond_6.wittVectorStrictBound (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtH Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have selA : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [selA]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _
/-- 改写后证明属于Φ.F。 -/
theorem CoeffCond_6.coeffMemPow_3 (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a)
    (hb : CoeffCond_6 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [coeffEqWittVector_3]
  exact (AnalyticAtH.add (ha.wittVectorStrictBound hΦ hj) (hb.wittVectorStrictBound hΦ hj)) j le_rfl
/-- 用归纳法证明属于coeff。 -/
theorem CoeffCond_6.coeffMembership_4 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, CoeffCond_6 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, CoeffCond_6 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (CoeffCond_6.coeffMemPow_3 hΦ (h i (Finset.mem_insert_self _ _)) (CoeffCond_6.mprA hΦ hmem) hj)
      (ih hmem)
end Arithmetic.submoduleMatrix.elim2
/-- 由定义得CharPMonotoneCond。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.CharPMonotoneCond p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨wittVector_92 hΦ α m, fun γ δ h a ha => CoeffCond_6.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨CoeffCond_6.coeffCond_11 hΦ ha, fun h0 => CoeffCond_6.coeffCond_14 hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => CoeffCond_6.coeffMembership_4 hΦ t c hc hjm⟩
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
namespace ArithSubmodMatrixCond_3
open MvPolynomial WVD
section wittVector_124
/-- 按条件分段定义stepTerminationBy。 -/
def stepTerminationBy {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then stepTerminationBy step k else 0) j
termination_by j
/-- 改写后证明stepTerminationBy恒等式。 -/
theorem stepEq_26 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstepA : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    stepTerminationBy step j = step (stepTerminationBy step) j := by
  rw [stepTerminationBy]
  exact hstepA _ _ _ fun k hk => by simp [hk]
end wittVector_124
section Degree
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
/-- 改写后证明pderiv的上界。 -/
theorem pderivEqZero {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _
end Degree
section Basic
/-- 由定义得系数恒等式。 -/
theorem subsemiringDepEqCoeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (depSR.algIndepEqZero j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl
end Basic
section Witt
variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]
variable {s : ℕ}
variable [Fact p.Prime] {H g : ℕ} {Φ : TotalTop K R s H} {y : R} {ξ : Fin s → R}
end Witt
end ArithSubmodMatrixCond_3
end Arithmetic.submoduleMatrix.elim2
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
section Weight
variable {p : ℕ}
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]
/-- 改写后证明Finsupp.weight的上界。 -/
theorem finsuppBound_3 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [finsuppEqInl, finsuppEqInl]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)
/-- 由split_ifs推出analyticAtMatrix的上界。 -/
theorem unfoldLeMulOfPosLeftLe {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : mvPolynomialWittVector_3 p i v ≤ analyticAtMatrix p v := by
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _
variable [Fact p.Prime]
/-- 逐步推得Finsupp.weight的上界。 -/
theorem finsuppBound_8 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (analyticAtMatrix p) b := by
  have hvAux : 0 < analyticAtMatrix p v := by
    unfold analyticAtMatrix
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [finsuppEqInl]
  calc b v ≤ b v * analyticAtMatrix p v := Nat.le_mul_of_pos_right _ hvAux
    _ ≤ ∑ u, b u * analyticAtMatrix p u :=
      Finset.single_le_sum (f := fun u => b u * analyticAtMatrix p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)
/-- 用外延性验证Fin。 -/
theorem finsuppBd2 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((finsuppBound_8 b v).trans hb)⟩, ?_⟩
  ext v
  simp
end Weight
section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)
end Shell
section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)
end Degree
section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : TotalTop K R s H)
end Edge
section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : TotalTop K R s H} {B : Type} [DecidableEq B] (𝒯 : RootParFinrankBoundJacData p K Φ g B)
  (η : B → Fin m → mvPolyWittVector_2 R s m) (N : ℕ)
end Frames
section EqnsCarrier
variable {s m : ℕ}
variable (K : Type) [Field K]
end EqnsCarrier
section Arithmetic
end Arithmetic
end Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
end
end
section
namespace Arithmetic.submoduleMatrix.elim2
/-- 用归纳法证明维数的上界。 -/
theorem finrankBound_34 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro hclAux
    have hcl' : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (hclAux n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih hcl'
    have hinAux : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (hclAux a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact hinAux u u.2
    have hkerAux : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← hkerAux, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega
/-- 用外延性验证SubmodFinrankCond_5。 -/
theorem finrankBoundUniv : ∀ (K : Type) [Field K], SubmodFinrankCond_5 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := finrankBound_34 st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, hNeA⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => hNeA (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M19514 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppEqMul_3 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (analyticAtMatrix p) (Finsupp.equivFunOnFinite.symm a) = p * WVD.ProjH.wt (WVD.wittVector_10 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • analyticAtMatrix p v) (fun _ => zero_smul ℕ _),
      WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, analyticAtMatrix, WVD.wittVector_10, pow_succ]
  ring
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppEqMul_4 (p : ℕ) {s m : ℕ} (i : Fin s)
    (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a) =
        p * WVD.ProjH.wt (WVD.wittVector_8 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • mvPolynomialWittVector_3 p i v)
      (fun _ => zero_smul ℕ _), WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mvPolynomialWittVector_3, WVD.wittVector_8]
  split_ifs <;> ring
/-- 分情形证明和式恒等式。 -/
theorem finsuppEq_50 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞)
    (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    eNNReal_3 p (m := m + 1) x A =
      WVD.eNNRealLeMetric (n := s) (m := m) (x ^ p) (WVD.wittVector_10 p)
          (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold eNNReal_3 WVD.eNNRealLeMetric
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsuppEqMul_3, pow_mul]
  · simp only [h, ↓reduceIte]
/-- 借助单调性证明幂的上界。 -/
theorem finsuppWeight_14 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * eNNReal_3 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      2 * 2 ^ h * eNNReal_3 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [finsuppEq_50, finsuppEq_50, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p)
        (fun a => K < Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p)
          (fun a => 2 * u * p ^ m < a.wt (WVD.wittVector_8 p i)) := by
        gcongr
        refine WVD.Count.sumLeSumOfSubsetOfNonnegLogNonnegLe _ _ fun a ha => ?_
        rw [finsuppEqMul_4] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WVD.mat88 hp hz' hh i
/-- 由整数约束推出幂的上界。 -/
theorem finsuppWeight_16 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * eNNReal_3 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with ratFunc_83
  have hz2 : z ^ 2 = x := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := finsuppWeight_14 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := eNNReal_3 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (mvPolynomialWittVector_3 p i) b)
  set Z := eNNReal_3 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hNeA : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hNeA hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring
end Arithmetic.submoduleMatrix.elim2
/-- 由整数约束推出ENNRealENNRealCond_3。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_3 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_3 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic.submoduleMatrix.elim2.finsuppWeight_16 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
open MvPolynomial WVD
section Weight
variable {σ R : Type} [CommRing R] (w : σ → ℕ)
/-- 由carrier构造该量。 -/
def addSubgroupMvPolynomial (x : ℤ) : AddSubgroup (MvPolynomial σ R) :=
  { carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  , add_mem' := by
      classical
      intro P Q hP hQ b hb
      rcases Finset.mem_union.mp (support_add hb) with h | h
      exacts [hP b h, hQ b h]
    zero_mem' := by
      intro b hb
      simp at hb
    neg_mem' := by
      intro P hP b hb
      exact hP b (by rwa [support_neg] at hb) }
/-- 由定义得属于P.support。 -/
theorem supportIff_4 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl
/-- 改写后证明属于给定集合。 -/
theorem supportIffCApplyMem (a : R) : C a ∈ addSubgroupMvPolynomial (σ := σ) w 0 := (supportIff_4 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp
/-- 改写后证明属于给定集合。 -/
theorem mvPolyMembership_12 (v : σ) : (X v : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (w v) :=
  (supportIff_4 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 组合各分量定义mvPolyAux_97。 -/
def mvPolyAux_97 : MulSubgroups (MvPolynomial σ R) where
  F := addSubgroupMvPolynomial w
  one := C_1 (R := R) ▸ supportIffCApplyMem w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)
/-- 由hxy推出Monotone。 -/
theorem monotoneMvPoly_3 : Monotone (mvPolyAux_97 (R := R) w).F := fun _ _ hxy _ hP =>
  (supportIff_4 w).2 fun b hb => ((supportIff_4 w).1 hP b hb).trans hxy
/-- 化简后证明属于PolyH。 -/
theorem iffSupportIffCastLe {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w (N : ℤ) ↔ PolyH w N P := by
  simp only [supportIff_4, PolyH, Nat.cast_le]
/-- 用归纳法证明属于Φ.F。 -/
theorem powMemMul_2 {S : Type} [CommRing S] (Φ : MulSubgroups S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring
/-- 用归纳法证明属于w'。 -/
theorem prodMemFinsupp {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ addSubgroupMvPolynomial w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ addSubgroupMvPolynomial w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (mvPolyAux_97 w').one
    | insert v t hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.cast_add]
      have h1 := powMemMul_2 (mvPolyAux_97 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (mvPolyAux_97 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support
/-- 改写后证明属于w'。 -/
theorem aevalMembership_5 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ addSubgroupMvPolynomial w x) :
    aeval φ Q ∈ addSubgroupMvPolynomial w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (mvPolyAux_97 w').mul (supportIffCApplyMem w' (Q.coeff b)) (prodMemFinsupp w w' φ hφ b)
  rw [zero_add] at h
  exact monotoneMvPoly_3 w' ((supportIff_4 w).1 hQ b hb) h
end Weight
variable (p : ℕ) [Fact p.Prime]
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEq_13 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A)
    (y : Fin m → A) :
    WittVector.map g (inlE p x₀ y) = inlE p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [inlE]
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs <;> simp
/-- 按条件分段定义wittVector_70。 -/
def wittVector_70 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else inlE p 1 fun j => y (i, j))
/-- 化简后证明WittVector.map恒等式。 -/
theorem wittVectorEq_53 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittVector_70 p y n i₀ i) = wittVector_70 p (fun v => g (y v)) n i₀ i := by
  unfold wittVector_70
  split_ifs <;> simp [wittVectorEq_13]
/-- 用幂运算定义wittVectorToNat。 -/
def wittVectorToNat (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    mvPolyWittVector_2 R s m :=
  (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)
/-- 由定义得aevalInlEq恒等式。 -/
theorem aevalEq_161 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    aevalInlEq p R m e i₀ = aeval (wittVectorToNat p R m e i₀) :=
  rfl
/-- 整理多项式得Coeff3。 -/
theorem mvPolyAux_358 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
            (inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPoly_3 _ (le_of_eq ?_)
          (mvPolyMembership_12 (R := R) (analyticAtMatrix p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [analyticAtMatrix]
      push_cast
      ring
    · exact zero_mem _
/-- 由整数约束推出属于analyticAtMatrix。 -/
theorem coeffMembership_8 {R : Type} [CommRing R] {s m : ℕ} [CharP (mvPolyWittVector_2 R s m) p] (n : ℕ)
    (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      addSubgroupMvPolynomial (analyticAtMatrix p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPoly_3 (R := R) (analyticAtMatrix p (s := s) (m := m))
  have h1 : Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact AnalyticAtH.toR hm AnalyticAtH.ackMem
    · exact mvPolyAux_358 p v.1
  have h : Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) n i₀ v.1) := by
    unfold wittVector_70
    simpa only [add_zero] using Coeff3.mul hm (Coeff3.pow hm (mvPolyAux_358 p i₀) n) h1
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring
variable (K : Type) [Field K] [CharP K p]
/-- 改写后证明PolyH。 -/
theorem subsingletonOrNontrivialAbsurd_3 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : mvPolyWittVector_2 R s m) (N : ℕ) (hQ : PolyH (analyticAtMatrix p) N Q) : PolyH (analyticAtMatrix p) N (aevalInlEq p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (mvPolyWittVector_2 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (mvPolyWittVector_2 R s m)).injective p
    rw [← iffSupportIffCastLe] at hQ ⊢
    rw [aevalEq_161]
    exact aevalMembership_5 _ _ _ (fun v => coeffMembership_8 p _ i₀ v) hQ
/-- 改写后证明属于给定集合。 -/
theorem coeffMemV {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s)
    (Q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (aevalInlEq p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      wittVectorToNat p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
          fun v =>
    RingHom.mem_range.2 ⟨wittVectorToNat p K m e i₀ v, by
      unfold wittVectorToNat
      rw [← WittVector.map_coeff, wittVectorEq_53]
      simp [map_X]⟩
  rw [aevalEq_161, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hprodA : (c.prod fun v k => wittVectorToNat p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, wittVectorToNat p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hprodA
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)
/-- 逐点验证eval₂恒等式。 -/
theorem evalEq_264 {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : mvPolyWittVector_2 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (aevalInlEq p R m e i₀ Q) =
      eval₂ f (fun v => (wittVector_70 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (mvPolyWittVector_2 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (aevalInlEq p R m e i₀ Q) = _
  rw [aevalEq_161, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, wittVectorToNat]
  rw [← WittVector.map_coeff, wittVectorEq_53]
  simp
end Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
open Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory in
/-- 由i₀推出SubmodCoeffCond。 -/
theorem Arithmetic.submoduleMatrix.elim2.coordBlowupSubst : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.SubmodCoeffCond p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => subsingletonOrNontrivialAbsurd_3 p K e i₀ Q N hN, fun V hV b => coeffMemV p K e i₀ Q V hV b,
    fun A _ f v' => evalEq_264 p e i₀ Q f v'⟩
end
end
end

/- P.M96972 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
section Universal
variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}
/-- 逐点定义wittVectorMvPoly_13。 -/
def wittVectorMvPoly_13 (i : Fin s) : WittVector p (MvPolynomial (jacAux s m) L) :=
  inlE p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))
/-- 逐点定义wittVectorMvPoly_12。 -/
def wittVectorMvPoly_12 : WittVector p (MvPolynomial (jacAux s m) L) :=
  inlE p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))
/-- 按条件分段定义mvPolyWittVector_6。 -/
def mvPolyWittVector_6 (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (jacAux s m) L :=
  if v.1 = i₀ then (wittVectorMvPoly_12 p L * wittVectorMvPoly_13 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (wittVectorMvPoly_13 p L v.1 * (wittVectorMvPoly_13 p L i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1)
end Universal
section Weights
variable {σ R : Type} [CommRing R]
/-- 由MvPolynomial构造mvPolyAux_502。 -/
def mvPolyAux_502 (w : σ → ℕ) : MulSubgroups (MvPolynomial σ R) where
  F r := addSubgroupMvPolynomial w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (2 * 0)
    rw [mul_zero]
    exact (mvPolyAux_97 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ addSubgroupMvPolynomial w (2 * (x + y))
    rw [mul_add]
    exact (mvPolyAux_97 (R := R) w).mul ha hb
/-- 由定义得属于mvPolyAux_502。 -/
theorem pMemMvPoly_2 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvPolyAux_502 (R := R) w).F r ↔ P ∈ addSubgroupMvPolynomial w (2 * r) := Iff.rfl
/-- 由整数约束推出Monotone。 -/
theorem monotoneMvPoly_7 (w : σ → ℕ) : Monotone (mvPolyAux_502 (R := R) w).F := fun _ _ h =>
  monotoneMvPoly_3 (R := R) w (by omega)
variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}
/-- 由多项式不等式推出Coeff3。 -/
theorem mvPolyAux_656 (i : Fin s) :
    Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPoly_13 p L i) := by
  intro j hj
  rw [pMemMvPoly_2]
  rcases j with _ | j
  · simp only [wittVectorMvPoly_13, inlE, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one,
        mul_zero]
    exact (mvPolyAux_97 (R := L) _).one
  · simp only [wittVectorMvPoly_13, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPoly_3 _ ?_ ((mvPolyAux_97 _).mul
      (powMemMul_2 (mvPolyAux_97 _) (mvPolyMembership_12 _ (Sum.inr i)) _) (mvPolyMembership_12 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [smoothTransitionLog, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]
/-- 由整数约束推出AnalyticAtH。 -/
theorem mvPolyAux_629 : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 m (wittVectorMvPoly_12 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [wittVectorMvPoly_12, inlE, WittVector.coeff_mk]
    refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 _ _)
    simp [smoothTransitionLog]
  · simp only [wittVectorMvPoly_12, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 _ _)
    simp [smoothTransitionLog]
/-- 由多项式不等式推出属于smoothTransitionLog。 -/
theorem etaleLamMembership [CharP (MvPolynomial (jacAux s m) L) p] (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ)
    (v : Fin s × Fin m) :
    mvPolyWittVector_6 p L i₀ e' etaleLam v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) := by
  have hm2Aux := monotoneMvPoly_7 (R := L) (smoothTransitionLog p (s := s) (m := m))
  have hε : Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPoly_13 p L i₀ ^ e') :=
    Coeff3.pow hm2Aux (mvPolyAux_656 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hvAux : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold mvPolyWittVector_6
  split_ifs with h
  · have hIccEqNNReal : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m)))
        ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (wittVectorMvPoly_13 p L i₀ ^ e') := by
      intro j hj
      have h1 := Coeff3.toI hm2Aux (fun j' hj' => hε j' (hj'.trans hk) :
        Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [pMemMvPoly_2] at h1
      refine monotoneMvPoly_3 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1)
        (wittVectorMvPoly_12 p L) :=
      fun j hj => mvPolyAux_629 p L j (hj.trans hk)
    refine monotoneMvPoly_3 _ ?_ (AnalyticAtH.mul hu hIccEqNNReal ((v.2 : ℕ) + 1) le_rfl)
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvAux hq]
  · have h1 := Coeff3.mul hm2Aux (mvPolyAux_656 p L v.1) (Coeff3.pow hm2Aux hε (p ^ m - etaleLam v.1))
        ((v.2 : ℕ) + 1) hk
    rw [pMemMvPoly_2] at h1
    refine monotoneMvPoly_3 _ ?_ h1
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvAux hq]
end Weights
section Lemmas
variable (p : ℕ) [Fact p.Prime]
/-- 整理多项式得所需的e'存在。 -/
theorem toNatEqPow (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpmAux.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]
/-- 化简后证明Finsupp.weight的上界。 -/
theorem finsuppBound_14 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _
/-- 整理多项式得乘积恒等式。 -/
theorem finsuppEq_65 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * analyticAtMatrix p v) b = 3 * Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 由supportIff_4推出属于给定集合。 -/
theorem supportIffSupportMapSubsetMem {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ addSubgroupMvPolynomial w x) : map g P ∈ addSubgroupMvPolynomial w x :=
  (supportIff_4 w).2 fun b hb => (supportIff_4 w).1 h b (support_map_subset g P hb)
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEq_178 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this
/-- 用外延性验证和式恒等式。 -/
theorem wittVectorEq_99 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (inlE p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [inlE, h0]
  · simp only [inlE, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]
end Lemmas
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2 in
/-- 分情形证明该结论。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_6 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_9 p K := by
  intro p _ K _ _
  unfold Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_9 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubalgebraEndMvPolyCond
  intro wittVector_115 hconstAux R _ _ s m W V q hqV hqW e i₀ N he hNatBd
  obtain ⟨hc1, hc2Aux, hc3⟩ := Arithmetic.submoduleMatrix.elim2.coordBlowupSubst p K s m R e i₀ q
  have hPolyCondEq : PolyH (analyticAtMatrix p) W (aevalInlEq p R m e i₀ q) := hc1 W hqW
  have hMinEq_7 : PolyH (mvPolynomialWittVector_3 p i₀) (min N W) (aevalInlEq p R m e i₀ q) := fun b hb =>
    le_min (hNatBd b hb) ((finsuppBound_14 p i₀ b).trans (hPolyCondEq b hb))
  obtain ⟨etaleLam, het⟩ : ∃ etaleLam : Fin s → ℕ, ∀ i, etaleLam i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', heAux⟩ := toNatEqPow p m (e i₀) he
  rw [← het] at heAux
  haveI : CharP (MvPolynomial (jacAux s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (jacAux s m) R,
      ∀ v, G v = map (algebraMap K R) (mvPolyWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (aevalInlEq p R m e i₀ q).support, C ((aevalInlEq p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have htermA : C ((aevalInlEq p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((aevalInlEq p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
            ∏ v ∈ b.support, mvPolyWittVector_6 p K i₀ e' etaleLam v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [htermA, coeff_C_mul, coeff_map, mul_comm ((aevalInlEq p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (hc2Aux V hqV b)
  · rw [← iffSupportIffCastLe]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have monicAux_33 : ∀ v, G v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) :=
        fun v => by
      rw [hG]
      exact supportIffSupportMapSubsetMem (algebraMap K R) _ (etaleLamMembership p K i₀ e' etaleLam v)
    have hprodA := prodMemFinsupp (fun v => 3 * analyticAtMatrix p v) (smoothTransitionLog p (s := s) (m := m)) G monicAux_33 b
    have hX := powMemMul_2 (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
      (mvPolyMembership_12 (R := R) (smoothTransitionLog p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b)
    have h := (mvPolyAux_97 (R := R) _).mul ((mvPolyAux_97 (R := R) _).mul
      (supportIffCApplyMem (smoothTransitionLog p (s := s) (m := m)) ((aevalInlEq p R m e i₀ q).coeff b)) hX) hprodA
    refine monotoneMvPoly_3 _ ?_ h
    have h2 := hPolyCondEq b hb
    have h3 : min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : smoothTransitionLog p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [smoothTransitionLog]
    rw [finsuppEq_65 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have ht1Aux : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, etaleLam i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hpmAux
      have h2 := Int.emod_nonneg (e i) hpmAux.ne'
      have h3 : ((etaleLam i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (jacAux s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (elimCoeff p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have hn0Aux : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, wittEqCoeff, pow_zero, pow_one, ht1Aux]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [ToIZero.coeff24, hn0Aux, one_pow]
    have hU0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [wittEqCoeff, pow_zero, pow_one, mul_comm, ha]
    have hz0Aux : elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [elimCoeff]
    have hTuImpl : WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPoly_12 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [wittVectorMvPoly_12, wittVectorEq_13]
      refine wittVectorEq_99 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [elimCoeff]
      · rw [hφ]; simp [elimCoeff]
    have hTn : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPoly_13 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [wittVectorMvPoly_13, wittVectorEq_13]
      refine wittVectorEq_99 p _ _ (n i) ?_ fun j => ?_
      · rw [hn0Aux, map_one]
      · rw [hn, wittEqCoeff, hφ]; simp [elimCoeff]
    have hEtaleLamEq : ∀ v : Fin s × Fin m, φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold mvPolyWittVector_6
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeffEq_178 p ?_ hk
        simp only [map_mul, map_pow, hTuImpl, hTn]
      · rw [← WittVector.map_coeff]
        refine coeffEq_178 p ?_ hk
        simp only [map_mul, map_pow, hTn]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (mvPolyWittVector_6 p K i₀ e' etaleLam v)
        else φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
    have hEq36 : ∀ v, eval₂ f.toRingHom (elimCoeff p u u' t) (G v) = φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) :=
        fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have polynomialEval_19 : ∀ v, elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ mvPolynomialWittVector_3 p i₀ v * y v =
        eval₂ f.toRingHom (elimCoeff p u u' t) (G v) := fun v => by
      rw [hEq36, hz0Aux, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, mvPolynomialWittVector_3, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, mvPolynomialWittVector_3, if_neg h, pow_zero, one_mul]
    have hH := hconstAux R A (Fin s × Fin m) (jacAux s m) f.toRingHom (mvPolynomialWittVector_3 p i₀) (min N W)
      (aevalInlEq p R m e i₀ q) y G (elimCoeff p u u' t) (Sum.inl (none, 0)) hMinEq_7 polynomialEval_19
    rw [hz0Aux] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c)
        (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine wittVectorEq_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hU0Aux, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, hEtaleLamEq, if_pos rfl, mul_assoc, wittEqCoeff]
    have hFilterEq : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - etaleLam i')) := fun i' hi' => by
      refine wittVectorEq_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hn0Aux, ToIZero.coeff24, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', hEtaleLamEq, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i *
          (if i = i₀ then 1 else inlE p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * etaleLam i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul,
                  map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [ToIZero.wittVec9 (hn0Aux i₀) (e' * etaleLam i₀), heAux,
                  ← ToIZero.wittVec9 (hn0Aux i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = etaleLam i + (p ^ m - etaleLam i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1)
              ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i * inlE p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ etaleLam i *
                (n i * (n i₀ ^ e') ^ (p ^ m - etaleLam i))) := by
              simp only [map_mul, map_pow, hV0, hFilterEq i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i *
                (n i₀ ^ e') ^ (etaleLam i + (p ^ m - etaleLam i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1))
                  ((WittVector.teichmuller p a * u) ^ etaleLam i * n i),
                wittEqOne hε0, mul_one]
    have hN := wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [wittEqCoeff, WittVector.mul_coeff_zero, wittEqCoeff, ToIZero.coeff24,
          hU0Aux] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * ht1Aux i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [wittEqCoeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ etaleLam i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeffEq_178 p hT hk).symm
end
end
end

/- P.M60969 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}
/-- 逐点定义lift。 -/
def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
end Arithmetic.AdditivePointCond_2
end
end
end

/- P.M79781 -/
/- 把消失阶和次数界编码成格运算规则。 -/
section
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 汇集K、M等数据。 -/
structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0
/-- 取projectionType79781为T。 -/
private abbrev projectionType79781 {T : Sort*} (_ : T) := T
/-- 给出projectionType79781的实例。 -/
instance : projectionType79781 @Pair.field := @Pair.field
/-- 给出projectionType79781的实例。 -/
instance : projectionType79781 @Pair.charZero := @Pair.charZero
namespace Pair
variable (P : Pair)
/-- 逐点定义chartA。 -/
def chartA (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)
/-- 逐点定义matrixDet。 -/
noncomputable def matrixDet (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j => P.evalEqPoly j (u i) / u i).det
end Pair
end AbcStatement
end
end

/- P.M19936 -/
/- 把消失阶和次数界编码成格运算规则。 -/
section
section
namespace Arithmetic.V.BddDegA
open AbcStatement NumberField Height MvPolynomial Module
/-- 要求对数高度的上界。 -/
def NumFieldPolyCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2
/-- 要求对数高度的上界。 -/
def NumFieldLogHeightCond_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)
end Arithmetic.V.BddDegA
end
end

/- P.M29007 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
namespace Arithmetic.RelativeForm
open NumberField Module AbcStatement
/-- 相对次数为 r 时，根基和目标域的对数根判别式共用斜率。基域误差用常数 C 和指数 E 控制。 -/
def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)
/-- 用两座显式幂塔分别指定相对界中的常数和指数。 -/
def RelativeAtTowerCond : Prop := ∀ r n : ℕ, RelativeAt r n (tower 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (tower 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
end Arithmetic.RelativeForm
end

/- P.M66801 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
section
namespace AbcStatement
/-- 记录使用三层幂塔的全次数形式，以便与固定次数的界相比较。 -/
def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)
end AbcStatement
end
end

/- P.M01979 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
namespace Arithmetic.FixedDegree
open AbcStatement NumberField
/-- 固定相对次数 r。令 E 为二的幂，令误差系数为二的 E 次幂。 -/
def AbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
/-- 取绝对次数为 d，斜率增量为 1/(n+1)，常数为二层幂塔。 -/
def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)
/-- 取基域为有理数。代入次数等式后，用有理数域的判别式为一化简基域误差。 -/
theorem fixedDegreeOfRelative (h : AbcRelativeFixedDegree) : SharpInequalityFixedDegree := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat] using this
end Arithmetic.FixedDegree
end

/- P.M94137 -/
/- 估计本原元与范数形式所需的参数。 -/
section
noncomputable section
namespace Arithmetic.D
open NumberField Polynomial
/-- 取subringAux_4为MvPolynomial (Fin 2) F。 -/
abbrev subringAux_4 (F : Type) [Field F] := MvPolynomial (Fin 2) F
section Defs
variable {F : Type} [Field F]
end Defs
section HyperbolicPoints
variable {F : Type} [Field F] [NumberField F]
/-- 以求和定义hP。 -/
def hP {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end HyperbolicPoints
end Arithmetic.D
end
noncomputable section
namespace Arithmetic.D
open Polynomial
section Weight
variable {K : Type} [Field K]
/-- 要求u.coeff。 -/
def CoeffIsWeightedHomogCond_2 (a : ℕ) (n : ℤ) (u : (subringAux_4 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)
namespace CoeffIsWeightedHomogCond_2
variable {a : ℕ}
/-- 验证属于给定集合。 -/
private theorem rHIffBind (m : ℤ) (p : subringAux_4 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p
/-- 化简后证明subringAux_4。 -/
theorem aevalIff (n : ℤ) : CoeffIsWeightedHomogCond_2 a n (0 : (subringAux_4 K)[X]) := by
  intro i d hd
  simp at hd
/-- 整理多项式得该结论。 -/
theorem mul {n m : ℤ} {u v : (subringAux_4 K)[X]} (hu : CoeffIsWeightedHomogCond_2 a n u) (hvAux : CoeffIsWeightedHomogCond_2 a m v) :
    CoeffIsWeightedHomogCond_2 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← rHIffBind]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [rHIffBind, he]
  exact (hu x.1).mul (hvAux x.2)
end CoeffIsWeightedHomogCond_2
end Weight
end Arithmetic.D
end
end
