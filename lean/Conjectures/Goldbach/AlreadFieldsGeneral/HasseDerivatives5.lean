import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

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

/- P.M31973 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore.EvalAddOfSqEqZeroIdeals
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCore
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
section zifyAux
variable {p : ℕ} [Fact p.Prime]
/-- 逐点定义wittVector_33。 -/
def wittVector_33 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (m : ℕ) : WVD.MulSubgroups (WittVector p S) where
  F γ := { carrier := {a | WVD.AnalyticAtH Φ γ m a}
           zero_mem' := WVD.AnalyticAtH.aevalIff, add_mem' := fun ha hb => WVD.AnalyticAtH.add ha hb
           neg_mem' := fun ha => WVD.AnalyticAtH.exAlgClos ha }
  one := WVD.AnalyticAtH.ackMem
  mul := fun ha hb => WVD.AnalyticAtH.mul ha hb
/-- 由ha推出Monotone。 -/
theorem monotoneWittVector_2 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittVector_33 (p := p) Φ m).F := fun _ _ h _ ha => WVD.AnalyticAtH.mono hΦ ha h
end zifyAux
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 {σ A : Type} [CommRing A] (𝔉 : WVD.MulSubgroups A) (w : σ → ℕ) (k : ℤ) :
    WVD.MulSubgroups (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp, add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring
/-- 由线性关系推出Monotone。 -/
theorem monotoneMvPoly_2 {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A} (monotoneAux_94 : Monotone 𝔉.F) (w : σ → ℕ)
    (k : ℤ) :
    Monotone (mvPolyAux_29 𝔉 w k).F := fun _ _ h _ hP a => monotoneAux_94 (by linarith) (hP a)
/-- 逐点定义supportSup_3。 -/
def supportSup_3 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k
section Eval
variable {γ ι B : Type} [CommRing B]
/-- 改写后证明属于Q.totalDegree。 -/
theorem derivationMemTotalDegree (𝔉 : WVD.MulSubgroups B) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [evalAt, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hvAux : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WVD.MulSubgroups.inlMemInr 𝔉 fun i _ => by simpa using WVD.MulSubgroups.pow 𝔉 (hvAux i) (a i)
  have h2 := 𝔉.mul (WVD.MulSubgroups.natAbsMvP 𝔉 (Q.coeff a)) h1
  refine monotoneAux_94 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this
/-- 改写后证明属于supportSup_3。 -/
theorem evalDerivationMemSupportSup (𝔉 : WVD.MulSubgroups B) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalOver c x Θ a ∈ 𝔉.F (supportSup_3 a) := by
  rw [evalOver, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (derivationMemTotalDegree 𝔉 monotoneAux_94 hc hx (a.coeff k)) (by simpa using WVD.MulSubgroups.pow 𝔉 hΘ k)
  refine monotoneAux_94 ?_ h
  have : (a.coeff k).totalDegree + k ≤ supportSup_3 a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this
variable {B' : Type} [CommRing B']
/-- 逐点验证evalAt恒等式。 -/
theorem wittVectorEqDerivation (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (evalAt c x Q) = evalAt (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by
    cases i <;> rfl
  rw [this]; rfl
/-- 用外延性验证evalOver恒等式。 -/
theorem elimEq (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalOver c x Θ a) = evalOver (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalOver, Polynomial.hom_eval₂, evalOver]
  congr 1
  exact RingHom.ext fun Q => wittVectorEqDerivation g c x Q
/-- 逐点验证属于给定集合。 -/
theorem evalDerivationMemI (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ carrierA : B}
    (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - carrierA ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
        evalOver c x Θ a - evalOver c x' carrierA a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, elimEq, elimEq, h1, Ideal.Quotient.eq.2 hΘ]
end Eval
section Weights
variable {p : ℕ} [Fact p.Prime]
/-- 取depAux_2为p ^ v.1.2。 -/
def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℕ := p ^ v.1.2
/-- 用归纳法证明和式恒等式。 -/
theorem sumEqFinsupp {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : ProjH fun _ : κ => n) :
    ∑ k, domDeg p J k = Finsupp.weight (depAux_2 p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb => simp only [domDeg, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [domDeg, depAux_2, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 逐点验证幂恒等式。 -/
theorem powEqFinsupp {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : ProjH fun _ : ι => n) :
    idlEqP p 1 J * (p : ℝ) ^ n = (Finsupp.weight (depAux_2 p) J : ℝ) * p := by
  have h := finsuppEqPow (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [valLtOne2]
  have h2 : dep3 p n (Finset.univ : Finset ι) = (depAux_2 p : inrE (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [dep3, depAux_2]
  rw [h1, h2] at h
  linarith
end Weights
section Ideals
/-- 由含右侧变量的单项式及左侧总次数至少为二的单项式生成的理想。 -/
def idealMvPoly_36 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) := {
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp, add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))
}
variable {ν κ A : Type} [CommRing A] [Fintype ν]
/-- 改写后证明属于idealMvPoly_36。 -/
theorem inrMembership_5 (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ idealMvPoly_36 ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha
/-- 逐步推得属于idealMvPoly_36。 -/
theorem inlMembership_5 (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ idealMvPoly_36 ν
    κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha
/-- 逐点验证属于给定集合。 -/
theorem derivationMemI {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : evalAt c x Q - evalAt c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, wittVectorEqDerivation, wittVectorEqDerivation, h1]
/-- 整理多项式得属于idealMvPoly_36。 -/
theorem evalDerivationMembership {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalOver c x (Θ + X (.inl u)) a - evalOver c x Θ a - evalOver c x Θ
        (Polynomial.derivative a) * X (.inl u) ∈
      idealMvPoly_36 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (idealMvPoly_36 ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact inlMembership_5 u
  rw [map_sub, map_sub, map_mul, elimEq, elimEq, elimEq, map_add]
  simp only [evalOver, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring
/-- 过滤的零级包含全环时，每一级都对任意环元的乘法封闭。 -/
def idealAux_14 {R : Type} [CommRing R] (𝔉 : WVD.MulSubgroups R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R := {
  carrier := 𝔉.F x
  zero_mem' := zero_mem _, add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha
}
end Ideals
section erwAux_2
variable {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A}
/-- 由定义得属于mvPolyAux_29。 -/
theorem mvPolyIffCoeff (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (mvPolyAux_29 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_4 (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (mvPolyAux_29 𝔉 w k).F x := by
  rw [mvPolyIffCoeff]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 (monotoneAux_94 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (mvPolyAux_29 𝔉 w k).F 0 := by
  rw [mvPolyIffCoeff]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact monotoneAux_94 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _
end erwAux_2
section EvalMvPolyCond
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 由max构造maxSupportSup。 -/
def maxSupportSup : ℕ :=
  max (1 + max (supportSup_3 𝓜.W) (supportSup_3 (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)
/-- 逐点定义univSup_7。 -/
def univSup_7 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) + 2 + 2 * maxSupportSup 𝓜
variable {S : Type} [CommRing S]
/-- 逐点定义mvPolyAux_144。 -/
def mvPolyAux_144 (c : γ → S) (T : Fin s → S) (Θ matrixAux_91 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C matrixAux_91 * (evalOver (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalOver (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - evalOver (C ∘ c) (C ∘ T) (C Θ)
        (Polynomial.derivative 𝓜.W) * X (.inl ()))
/-- 逐点定义mvPolyAux_152。 -/
def mvPolyAux_152 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (evalAt (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - evalAt (C ∘ c) (C ∘ T) 𝓜.dl) *
      (C vb + X (.inl ()))
/-- 逐点定义matZMod。 -/
def matZMod (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (evalOver c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalOver c T Θ
      (𝓜.el f) * vb)
/-- 整理多项式得属于idealMvPoly_36。 -/
theorem mvPolyMembership_10 (c : γ → S) (T : Fin s → S) (Θ matrixAux_91 : S) :
    mvPolyAux_144 𝓜 c T Θ matrixAux_91 ∈ idealMvPoly_36 Unit (Fin s) S := by
  have h1 := evalDerivationMemI (idealMvPoly_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (carrierA := C Θ + X (.inl ()))
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := evalDerivationMembership (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C matrixAux_91) (add_mem h1 h2)
  rw [mvPolyAux_144]
  convert this using 2
  ring
/-- 化简后证明属于idealMvPoly_36。 -/
theorem mvPolyMembership_8 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvPolyAux_152 𝓜 c T vb ∈ idealMvPoly_36 Unit (Fin s) S := by
  have h := derivationMemI (idealMvPoly_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
      (x' := C ∘ T)
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)
section EtaleCoordinatesGenusCond
variable (𝔉 : WVD.MulSubgroups S) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include monotoneAux_94 hc hT
/-- 由整数约束推出属于mvPolyAux_29。 -/
theorem mvPolyMembership_11 {Θ matrixAux_91 : S} (hΘ : Θ ∈ 𝔉.F 1) (hMatrixMembership : matrixAux_91 ∈ 𝔉.F 1) :
    mvPolyAux_144 𝓜 c T Θ matrixAux_91 ∈ (mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPoly_2 monotoneAux_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolyMembership_3 monotoneAux_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => mvPolyMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
      (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (mvPolyMembership_3 monotoneAux_94 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (supportSup_3 𝓜.W : ℤ)
      (supportSup_3 (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (supportSup_3 𝓜.W : ℤ) (supportSup_3 (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC hMatrixMembership)) h4
  rw [mvPolyAux_144]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega
/-- 由整数约束推出属于mvPolyAux_29。 -/
theorem mvPolyMembership_9 {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    mvPolyAux_152 𝓜 c T vb ∈ (mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPoly_2 monotoneAux_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolyMembership_3 monotoneAux_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => mvPolyMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := derivationMemTotalDegree 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := derivationMemTotalDegree 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [mvPolyAux_152]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega
/-- 由h1推出属于supportSup_3。 -/
theorem matrixZModMemSupportSup {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1)
    (hvb : vb ∈ 𝔉.F 1)
    (hvAux : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (existsCongr : η' ∈ 𝔉.F 0) (f : Φ) :
    matZMod 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (supportSup_3 (𝓜.el f) + 1)) := by
  have h1 := evalDerivationMemSupportSup 𝔉 monotoneAux_94 hc (fun i => add_mem (hT i) (monotoneAux_94 zero_le_one (hε i)))
    (add_mem hΘ (monotoneAux_94 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (monotoneAux_94 zero_le_one existsCongr))
  have h3 := 𝔉.mul (evalDerivationMemSupportSup 𝔉 monotoneAux_94 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hvAux _) (sub_mem h2 h3)
end EtaleCoordinatesGenusCond
/-- 整理多项式得属于给定集合。 -/
theorem matrixZModMemI (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (existsCongr : η' ∈ I) (f : Φ) : matZMod 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := evalDerivationMemI I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (carrierA := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : matZMod 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((evalOver c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      evalOver c T Θ (𝓜.el f)) * (vb + η') + evalOver c T Θ (𝓜.el f) * η') := by rw [matZMod]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ existsCongr))
variable {S' : Type} [CommRing S']
/-- 化简后证明matZMod恒等式。 -/
theorem matrixZModEq_7 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S)
    (f : Φ) : g (matZMod 𝓜 c T Θ vb v ε η η' f) =
      matZMod 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [matZMod, map_mul, map_sub, map_add, elimEq, Function.comp_def]
/-- 化简后证明eval₂Hom恒等式。 -/
theorem evalEqMatrix_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ matrixAux_91 : S) :
    eval₂Hom g y (mvPolyAux_144 𝓜 c T Θ matrixAux_91) =
        -g matrixAux_91 * (evalOver (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - evalOver (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      evalOver (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvPolyAux_144, map_mul, map_neg, map_sub, map_add, elimEq, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']
/-- 化简后证明eval₂Hom恒等式。 -/
theorem evalEqDerivation_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (mvPolyAux_152 𝓜 c T vb) =
        -g vb * (evalAt (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      evalAt (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [mvPolyAux_152, map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']
end EvalMvPolyCond
section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 改写后证明rowAux的等价刻画。 -/
theorem addIffWittVector {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    rowAux (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WVD.wittIffCoeff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩
/-- 改写后证明所需的carrierA存在。 -/
theorem existsWittVectorIsPoint (lift : PolyMonicCond_2) {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : IsPointAux 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * evalAt c T 𝓜.dl = 1)
    (he : v e * evalOver c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (isNilpotentAux_21 : ∀ i, IsNilpotent ((ε i).coeff 0)) (isNilpotentCoeff_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η =
        WittVector.truncate (m + 1) (-v e * (evalOver c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - evalOver c T Θ 𝓜.W - evalOver c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (existsCongr : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (evalAt c (fun i => T i + ε i) 𝓜.dl - evalAt c T 𝓜.dl) * (v b + η'))) :
    ∃ (carrierA : WittVector p A) (v' : Φ → WittVector p A), IsPointAux 𝓜 c (T + ε) carrierA v' ∧
      ∀ f, rowAux (m + 1) (v' f) (v f * (1 + matZMod 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A :=
      fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (isNilpotentAux_21 i)
  have hFrameEq_4 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 isNilpotentCoeff_2
  have hValueNeZero_26 : IsUnit (WittVector.constantCoeff (evalAt c x 𝓜.dl)) := by
    have h := derivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← wittVectorEqDerivation, ← wittVectorEqDerivation] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : rowAux (m + 1) ((Polynomial.C (evalAt c x 𝓜.dl) * Polynomial.X - 1).eval
      (v b + η')) 0 := by
    rw [addIffWittVector]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at existsCongr
    linear_combination (tr (evalAt c T 𝓜.dl)) * existsCongr +
      (1 - (tr (evalAt c x 𝓜.dl) - tr (evalAt c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hValEqOne : IsUnit (((Polynomial.derivative
      (Polynomial.C (evalAt c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero,
          Polynomial.eval_C]
    exact hValueNeZero_26
  obtain ⟨d, hd, hFinrankEq_4⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD hValEqOne
  have hd1Core : evalAt c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : rowAux (m + 1) ((𝓜.W.map (evalAt c x)).eval (Θ + η)) 0 := by
    rw [addIffWittVector, Polynomial.eval_map, map_zero]
    change tr (evalOver c x (Θ + η) 𝓜.W) = 0
    have hPolyGtAlgebraMap := congrArg tr hP.2.1
    have heAux := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hPolyGtAlgebraMap heAux
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalOver c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalOver c x (Θ + η) 𝓜.W)) * heAux +
      (tr (v e) * tr (evalOver c T Θ (Polynomial.derivative 𝓜.W))) * hPolyGtAlgebraMap +
      (tr (evalOver c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * heAux
  have hIsUnitEqBy : IsUnit (((Polynomial.derivative (𝓜.W.map (evalAt c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (evalOver c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := evalDerivationMemI (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 hFrameEq_4 (Polynomial.derivative 𝓜.W)
    rw [← elimEq, ← elimEq] at h
    have hu : IsUnit (evalOver c T Θ (Polynomial.derivative 𝓜.W)) :=
        IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨carrierA, hCarrierBound, hCarrierLift⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW hIsUnitEqBy
  rw [Polynomial.eval_map] at hCarrierBound
  refine ⟨carrierA, fun f => d * evalOver c x carrierA (𝓜.el f), ⟨IsUnit.of_mul_eq_one d hd1Core, hCarrierBound, fun f => ?_⟩,
      fun f => ?_⟩
  · change evalAt c x 𝓜.dl * (d * evalOver c x carrierA (𝓜.el f)) = evalOver c x carrierA (𝓜.el f)
    rw [← mul_assoc, hd1Core, one_mul]
  · rw [addIffWittVector] at hFinrankEq_4 hCarrierLift ⊢
    have hOneEq_13 : tr (evalOver c x carrierA (𝓜.el f)) = tr (evalOver c x (Θ + η) (𝓜.el f)) := by
      rw [elimEq, elimEq, hCarrierLift]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hFinrankEq_4, hOneEq_13]
    simp only [matZMod, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalOver c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalOver c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'
end Point
section Weight
variable {p : ℕ} [Fact p.Prime]
/-- 逐点定义depAux_28。 -/
def depAux_28 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WVD.MulSubgroups (psIdl S fun _ : κ => n) :=
  WVD.mvP14 S fun v => -(depAux_2 p v : ℤ)
/-- 化简后证明属于depAux_28。 -/
theorem pMemDep_2 {S κ : Type} [CommRing S] {n : ℕ} (P : psIdl S fun _ : κ => n) :
    P ∈ (depAux_28 p S κ n).F 0 := by
  have := (WVD.mvPolyIff_3 (R := S) (w := depAux_2 p) (s := 0) (P := P)).2 fun a _ =>
      Nat.zero_le _
  simpa [depAux_28] using this
/-- 清分母后证明属于depAux_28。 -/
theorem pMemDep_3 {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : psIdl S fun _ : κ => m + 1} (h : P ∈ smDep3 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (depAux_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WVD.SuppFinsupp (depAux_2 p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ idlEqP p 1 a :=
        ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := powEqFinsupp (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (depAux_2 p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WVD.mvPolyIff_3 (R := S) (w := depAux_2 p) (s := p ^ j)).2 hw
  simpa [depAux_28] using this
/-- 改写后证明属于depAux_28。 -/
theorem aevalEqMemDep_2 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (aevalId p (fun _ : κ => m + 1) S i).coeff j ∈ (depAux_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalId, hj]
  rw [h]
  have := WVD.mvPMem2 (R := S) (fun v : inrE (fun _ : κ => m + 1) => -(depAux_2 p v : ℤ))
      ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [depAux_2, depAux_28] using this
/-- 改写后证明系数恒等式。 -/
theorem wittVectorEq_10 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map
        (eval₂Hom g fun x : inrE (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (aevalId p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WVD.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalId, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _
/-- 整理多项式得IsNilpotent。 -/
theorem isNilpotentCoeff {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ]
    [DecidableEq κ]
    {m t : ℕ} (ε : Pt p κ A) (hε : ∀ J : ProjH fun _ : κ => m + 1, (t : ℝ) ≤ idlEqP p 1 J →
        ev K _ ε (monomial J 1) = 0)
    (x : inrE (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hdegAux : (t : ℝ) ≤ idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := powEqFinsupp (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (depAux_2 p) (Finsupp.single x (t * p ^ (m + 1))) =
        t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [depAux_2, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have hdeq : idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [hdeq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ hdegAux
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0
end Weight
end Arithmetic.V.TaylorExpansionCore.EvalAddOfSqEqZeroIdeals
end
end
end

/- P.M47614 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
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
    rw [derivativeAux, AddMonoidAlgebra.coeff_smul_apply, coeff_derivative]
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
    (hmdCore : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmdCore
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]
end ArithVariantsCond_11
/-- 用反证法证明ArithVariantsCond_11。 -/
theorem hunitPowerSeries : ArithVariantsCond_11 := by
  intro hCB hUInclusion hIdealEq hNCImpl scaleAux_5 L _ _ _ w d n hnd hna hdfCore hB g hg hdegAux hS x hx hx0
  have hmdCore := ArithVariantsCond_11.monicEqN hg hdegAux
  have hDerivativeEq_12 : PowerSeriesCoeffCond_2 w n (derivativeAux n g) :=
    fun s hs => hS s (ArithVariantsCond_11.sMemAdd_2 hs)
  have hunit : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := hdegAux ▸ hg.coeff_natDegree
  have hPowerSeriesDistinct_3 : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (ArithVariantsCond_11.coeffEqZero_6 hg hdegAux hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, valuationAlgebraMap_5, hc, hcvCore⟩ := scaleAux_5 L w n g x hg hdegAux hunit hx
  have hjaCore : w (powerSeriesCoeff a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, powerSeriesCoeff]
    · exact hB _ hmdCore.1 hmdCore.2 hDerivativeEq_12 a (ha.resolve_left ha0) ha0
  have ha1Core : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * powerSeriesCoeff a := by
    refine ArithVariantsCond_11.ps9 fun h0 => ?_
    by_contra ha0
    exact hUInclusion L _ a hmdCore.1 (ArithVariantsCond_11.coeffEqZero_6 hmdCore.1 hmdCore.2 fun s hs => (hDerivativeEq_12 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy valuationAlgebraMap_5
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact hjaCore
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
    · have hcmCore := ArithVariantsCond_11.monicEqN_2 n k g
      exact hB _ hcmCore.1 hcmCore.2 (fun s hs => hS s (ArithVariantsCond_11.sMemAdd hk' hs)) _
        (hcvCore ha0 k hk') hTotalLePow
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
  obtain ⟨hG1Core, differentiableAtAux_33, hFinrankEqBy_11, hfarAux, hCoeffMemSubring⟩ := hNCImpl L w (g.map PowerSeries.constantCoeff) _ _ htRank hNeA
    fun b hb => by rw [hsub]; exact valuationAlgebraMap_5 b hb
  rw [hsub] at hG1Core differentiableAtAux_33 hfarAux hCoeffMemSubring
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
    rw [differentiableAtAux_33]
    exact mul_ne_zero hy0 hFinrankEqBy_11
  have hfac : w ((n + 1).factorial : L) = 1 := ArithVariantsCond_11.factorialEqOne_3 w hna hnd hdfCore
  have hzDCore : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k hRenameEq hG1Core hfarAux).2 hna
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
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (hzDCore k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * powerSeriesCoeff y :=
      ArithVariantsCond_11.ps9 fun h => absurd h hy0
  have hLogLeLx : powerSeriesCoeff (a + y) =
      (PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 y * powerSeriesCoeff y) / PowerSeries.coeff 0
          (a + y) := by
    rw [powerSeriesCoeff, map_add, ha1Core, hy1]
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
  · exact (mul_le_mul hwa hjaCore (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy hjy (w.nonneg _) hxpos.le).trans (mul_one _).le
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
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
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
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
/-- 清分母后证明该结论。 -/
theorem posMulNeZero : AbsoluteValuePrimeCond_2 := by
  intro L _ w q N c e y hq hLogBound_45 hna hy cardAux_126 hsum hvalAux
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
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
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
  have hymCore : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [hymCore, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have hPowerSeriesDistinct : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := orderEqMul (hPowerSeriesDistinct k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) hymCore k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk hNeA
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm hNeA)
      apply PowerSeries.coeff_of_lt_order
      rw [orderEqMul (hPowerSeriesDistinct k hk) hymCore k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [oneLeExpExp, map_zero] at key
  exact key rfl
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M00915 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 分情形证明Matrix.blockDiagonal恒等式。 -/
private lemma matrixEqCharpoly {R n o : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun k =>
      (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hk]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]
  rfl
open IntermediateField in
/-- 改写后证明所需的r存在。 -/
private lemma linearMapEqMinpoly_2 (x : 𝔽) :
    ∃ r : ℕ, (LinearMap.mul ℚ 𝔽 x).charpoly = minpoly ℚ x ^ r := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.Free.chooseBasis ℚ⟮x⟯ 𝔽
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℚ⟮x⟯ 𝔽), ?_⟩
  have hgen : algebraMap ℚ⟮x⟯ 𝔽 pb.gen = x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have hminAux : minpoly ℚ pb.gen = minpoly ℚ x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  rw [← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower c)]
  have hmat : LinearMap.toMatrix (pb.basis.smulTower c) (pb.basis.smulTower c)
      (LinearMap.mul ℚ 𝔽 x) = Algebra.leftMulMatrix (pb.basis.smulTower c) x := rfl
  have hSumEqZero : Algebra.leftMulMatrix (pb.basis.smulTower c) x =
      Matrix.blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [← Algebra.smulTower_leftMulMatrix_algebraMap (S := ℚ⟮x⟯) (T := 𝔽), hgen]
  rw [hmat, hSumEqZero, matrixEqCharpoly, Finset.prod_const, Finset.card_univ,
    charpoly_leftMulMatrix, hminAux]
/-- 用外延性验证LinearMap.mul恒等式。 -/
private lemma linearMapEq_28 (θ : 𝓞 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom ℚ) =
      (LinearMap.mul ℚ 𝔽 (θ : 𝔽)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (RingOfIntegers.basis 𝔽),
    ← LinearMap.charpoly_toMatrix _ (integralBasis 𝔽), ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', integralBasis_apply]
  rw [show (θ : 𝔽) * algebraMap (𝓞 𝔽) 𝔽 (RingOfIntegers.basis 𝔽 j) =
      algebraMap (𝓞 𝔽) 𝔽 (θ * RingOfIntegers.basis 𝔽 j) by simp, integralBasis_repr_apply]
  simp
/-- 由整数约束推出minpoly恒等式。 -/
theorem minpolyEqFinrank_2 (P : Nat.Primes) (θ : 𝓞 𝔽) (y : AlgClosZMod P)
    (hy : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval
        y ≠ 0) :
    (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽 := by
  obtain ⟨r, hr⟩ := linearMapEqMinpoly_2 (θ : 𝔽)
  set m := minpoly ℤ (θ : 𝔽)
  have hMLeIntermediateField : minpoly ℚ (θ : 𝔽) = m.map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ)]
    rfl
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = m ^ r := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [linearMapEq_28, hr, hMLeIntermediateField, Polynomial.map_pow]
  rw [hχ, Polynomial.map_pow] at hy hy'
  set smAux8 := m.map (Int.castRingHom (AlgClosZMod P))
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · simp at hy
      · rfl
    · exfalso
      apply hy'
      have subringEq_57 : smAux8.eval y = 0 := by
        rw [IsRoot, eval_pow] at hy
        exact pow_eq_zero_iff (by omega) |>.mp hy
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      simp [derivative_pow, subringEq_57]
  subst hr1
  rw [← LinearMap.charpoly_natDegree (LinearMap.mul ℚ 𝔽 (θ : 𝔽)), hr, pow_one]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 化简后证明CharZero。 -/
private lemma charZeroAux_4 (P : Nat.Primes) : CharZero (WittField P) := by
  refine ⟨fun m n h => ?_⟩
  have hf : Function.Injective (WittVector.map (algebraMap (ZMod P) _) : WittVector P (ZMod P) →
      WittField P) :=
    WittVector.map_injective _ (algebraMap (ZMod P) _).injective
  apply Nat.cast_injective (R := ℤ_[(P : ℕ)])
  apply (WittVector.equiv (P : ℕ)).symm.injective
  apply hf
  simpa only [map_natCast] using h
/-- 改写后证明LinearMap.mul恒等式。 -/
private lemma linearMapEqMinpoly (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (algebraMap ℤ ℚ) = minpoly ℚ (θ : 𝔽) := by
  set χ := (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly with linearMapCharpoly
  have hχ : χ.Monic := LinearMap.charpoly_monic _
  have oneLeExpExp : aeval θ χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (LinearMap.mul ℤ (𝓞 𝔽) θ)
    have h' : Algebra.lmul ℤ (𝓞 𝔽) (aeval θ χ) = 0 := by
      rw [← aeval_algHom_apply]
      exact h
    simpa using congrArg (fun g => g 1) h'
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hχ.map _) ?_ ?_
  · apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, oneLeExpExp, map_zero]
  · rw [hχ.natDegree_map, LinearMap.charpoly_natDegree, RingOfIntegers.rank, hθ]
/-- 改写后证明所需的τ存在。 -/
theorem existsCharZeroFractionRing (P : Nat.Primes) (θ : 𝓞 𝔽)
    (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽)
    (β : WittField P) (hβ : aeval β (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = 0) : ∃ τ : 𝓞 𝔽 →+* WittField P,
        τ θ = β := by
  have := charZeroAux_4 P
  let L := FractionRing (WittField P)
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  have htop : Algebra.adjoin ℚ {(θ : 𝔽)} = ⊤ := by
    have h1 : IntermediateField.adjoin ℚ {(θ : 𝔽)} = ⊤ :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : 𝔽)).2 hθ
    rw [← IntermediateField.adjoin_toSubalgebra, h1, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop' hint htop
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint htop
  have hMulMemLattice_3 : aeval (algebraMap (WittField P) L β) (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← linearMapEqMinpoly θ hθ, aeval_def, eval₂_map,
      Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L), ← aeval_def,
      aeval_algebraMap_apply, hβ, map_zero]
  let φ : 𝔽 →ₐ[ℚ] L := pb.lift _ hMulMemLattice_3
  have hAevalEq_50 : φ θ = algebraMap (WittField P) L β := by
    rw [← hgen]
    exact pb.lift_gen _ hMulMemLattice_3
  have hmem : ∀ x : 𝓞 𝔽, ∃ w : WittField P, algebraMap (WittField P) L w = φ x := by
    intro x
    obtain ⟨p, hp, hpx⟩ := RingOfIntegers.isIntegral_coe x
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨p.map (Int.castRingHom (WittField P)), hp.map _, ?_⟩
    have h := Polynomial.hom_eval₂ p (algebraMap ℤ 𝔽) (φ : 𝔽 →+* L) (x : 𝔽)
    rw [hpx, map_zero] at h
    rw [eval₂_map, Subsingleton.elim ((algebraMap (WittField P) L).comp (Int.castRingHom (WittField P)))
      ((φ : 𝔽 →+* L).comp (algebraMap ℤ 𝔽))]
    exact h.symm
  choose g hg using hmem
  have inj := IsFractionRing.injective (WittField P) L
  refine ⟨{ toFun := g,
             map_one' := inj (by rw [hg]; simp),
             map_mul' := fun x y => inj (by rw [map_mul, hg, hg, hg]; simp),
             map_zero' := inj (by rw [hg]; simp),
             map_add' := fun x y => inj (by rw [map_add, hg, hg, hg]; simp) }, inj ?_⟩
  change algebraMap (WittField P) L (g θ) = _
  rw [hg, hAevalEq_50]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 用外延性验证两项恒等式。 -/
theorem mapNatCastCharPEq (P : Nat.Primes) (φ ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hθ : θ ∈ J) (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) (h : φ θ = ψ θ) : φ = ψ := by
  have hP : φ ((P : ℕ) : 𝓞 𝔽) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hspanA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hP
  rw [hJA, hprime.mul_le] at hspanA
  have hle : RingHom.ker ψ ≤ RingHom.ker φ := by
    rcases hspanA with h1 | h2
    · exact h1
    · exact absurd (h ▸ (RingHom.mem_ker).1 (h2 hθ)).symm (Ne.symm hValueNeZero_46)
  have hcomm : ∀ q : ℤ[X], φ (aeval θ q) = ψ (aeval θ q) := by
    intro q
    rw [show φ (aeval θ q) = φ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply, show ψ (aeval θ q) = ψ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply]
    exact congrArg (fun t => aeval t q) h
  ext x
  obtain ⟨q, hq⟩ := hgen x
  have hmem : x - aeval θ q ∈ RingHom.ker φ :=
      hle ((RingHom.mem_ker).2 (by rw [map_sub, hq, sub_self]))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [hmem, hcomm, hq]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明该结论。 -/
theorem linearMapCharpolyMonic : NumberFieldPrimesCond_3 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, hJA, hRingHomBound, hθ, hValueNeZero_46, hgen⟩ := idealEqRingHom_2 P ψ hP
  obtain ⟨hr, hd⟩ := linearMapNeZero P ψ J θ hJA hRingHomBound hθ hValueNeZero_46 hgen
  obtain ⟨β, hβ, filter54⟩ := aevalEqCoeff_5 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := existsCharZeroFractionRing P θ (minpolyEqFinrank_2 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, mapNatCastCharPEq P _ ψ J θ hJA hθ hValueNeZero_46 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, filter54]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 逐步推得基数的上界。 -/
theorem cardLeFinrank_6 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittField P)) : s.card ≤
    finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* WittField P) ≃ (𝓞 𝔽 →ₐ[ℤ] WittField P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* WittField P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* WittField P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] WittField P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (WittField P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 用外延性验证s.card。 -/
theorem cardDvdIdeal (P : Nat.Primes) (𝔭 : Ideal (𝓞 𝔽)) (s : Finset (𝓞 𝔽 →+* AlgClosZMod P))
    (hs : ∀ ψ ∈ s, RingHom.ker ψ = 𝔭) : (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨mat953, hEvalEqZero_2⟩
  · simp
  have hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hle : ∀ ψ ∈ s, 𝔭 ≤ RingHom.ker ψ := fun ψ hψ => (hs ψ hψ).ge
  set g₀ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := Ideal.Quotient.lift 𝔭 mat953 (fun a ha => hle mat953 hEvalEqZero_2 ha)
  have hInjectiveEqBy_13 : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hs mat953 hEvalEqZero_2]
    exact hx
  have hchar : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := ⟨fun x => by
    rw [← map_eq_zero_iff g₀ hInjectiveEqBy_13, map_natCast, CharP.cast_eq_zero_iff (AlgClosZMod P) (P : ℕ)]⟩
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  have hNeA : 𝔭 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hMvPolyEq_4
    exact P.2.ne_zero hMvPolyEq_4
  have hnorm : Ideal.absNorm 𝔭 = Nat.card (𝓞 𝔽 ⧸ 𝔭) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rw [← hnorm]; exact (Ideal.absNorm_eq_zero_iff).not.mpr hNeA)
  let : Algebra (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := (ZMod.castHom dvd_rfl (𝓞 𝔽 ⧸ 𝔭)).toAlgebra
  have : Module.Finite (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := Module.Finite.of_finite
  let F : s → (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P := fun ψ =>
    { Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha) with
      commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod
        ((Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha)).comp
          (algebraMap (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭))) (algebraMap (ZMod (P : ℕ)) (AlgClosZMod P))) r }
  have hF : Function.Injective F := by
    intro ψ φ h
    apply Subtype.ext
    ext a
    have := congrArg (fun f : (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P => f (Ideal.Quotient.mk 𝔭 a)) h
    exact this
  have hcard : s.card ≤ Module.finrank (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_le_card_of_injective F hF).trans (card_algHom_le_finrank _ _ _)
  rw [hnorm, Module.natCard_eq_pow_finrank (K := ZMod (P : ℕ)), Nat.card_zmod]
  exact Nat.pow_dvd_pow _ hcard
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 用反证法证明Pair.rkBd为零。 -/
private lemma pairEqZero (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.rkBd ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.rkBd] using h'))
/-- 改写后证明基数的上界。 -/
theorem cardLePadicValInt (prime : NumberFieldPrimesCond_2) (P : Nat.Primes) (a : 𝓞 𝔽)
    (s : Finset (𝓞 𝔽 →+* WittField P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* WittField P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun τ => Pair.rkBd ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.rkBd] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 hWeightedHomogeneousComponent
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hWeightedHomogeneousComponent
    have hRingHomEq_7 : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2
        (pairEqZero P τ a (hs τ hτ))
    refine ⟨hRingHomEq_7, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hRingHomEq_7
    exact ha hRingHomEq_7
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card :=
    Finset.card_eq_sum_card_image _ s
  have hdivAux : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣
      Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := cardDvdIdeal P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have hprodA : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} :=
    Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ hdivAux).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm hprodA
  have hNeA : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1
      (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left hNeA
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明primesOverFinset。 -/
private lemma isDedekindDomainDvdDiscr (P : Nat.Primes) :
    ((P : ℕ) : ℤ) ^ (∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)) ∣ discr 𝔽 := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hmem : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsPrime ∧ q.LiesOver p :=
    fun q hq => (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  have hNeA : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ≠ ⊥ := fun q hq => by
    obtain ⟨_, _⟩ := hmem q hq
    exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 q
  have hmax : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsMaximal := fun q hq =>
    (hmem q hq).1.isMaximal (hNeA q hq)
  have hdvd : ∏ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ^ (q.ramificationIdx ℤ - 1) ∣
      differentIdeal ℤ (𝓞 𝔽) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have := hmax a ha
      have := hmax b hb
      exact (Ideal.isCoprime_of_isMaximal hab).pow
    · intro q hq
      obtain ⟨_, _⟩ := hmem q hq
      refine pow_sub_one_dvd_differentIdeal ℤ q _ hp0 ?_
      rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx p q hp0]
      exact Ideal.le_pow_ramificationIdx'
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [NumberField.absNorm_differentIdeal 𝔽 (𝓞 𝔽), map_prod] at hnorm
  rw [Finset.prod_congr rfl (g := fun q => (P : ℕ) ^ (q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)))
    (fun q hq => by
      obtain ⟨_, hlo⟩ := hmem q hq
      have : q.LiesOver (Ideal.span {(((P : ℕ) : ℕ) : ℤ)}) := hlo
      rw [map_pow, ← Ideal.pow_inertiaDeg (P : ℕ) q, ← pow_mul]),
    Finset.prod_pow_eq_pow_sum] at hnorm
  exact_mod_cast Int.natCast_dvd.mpr hnorm
/-- 由多项式不等式推出属于primesOverFinset。 -/
theorem isDedekindDomainLePadicValInt (P : Nat.Primes) :
    ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ) ≤
          2 * padicValInt P (discr 𝔽) := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hpS : p.map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hvalAux : ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1) ≤ padicValInt P (discr 𝔽) := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact ((padicValInt_dvd_iff _ _).mp (isDedekindDomainDvdDiscr P)).resolve_left
      (NumberField.discr_ne_zero 𝔽)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
    (Nat.mul_le_mul_left 2 hvalAux))
  have : q.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq).2
  have he : q.ramificationIdx ℤ ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p q hpS]
    exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)).ne'
  generalize q.ramificationIdx ℤ = e at *
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.zero_le (k * q.inertiaDeg ℤ)]
end Arithmetic.AllDegreesForm
end
end

/- 剩余几何中的距离与对数界沿用公共证明。本节转向数域的无穷位与分式理想。 -/
/- P.M74569 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
/-- 由WithLp构造withLpEuclidean。 -/
abbrev withLpEuclidean := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)
/-- 由WithLp.toLp构造mvPDvdEval。 -/
def mvPDvdEval (x : mixedSpace F) (ε : ℝ) : F × F →+ withLpEuclidean F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel
/-- 以求和定义infinitePlaceIsReal_3。 -/
def infinitePlaceIsReal_3 (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w :
      {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明范数恒等式。 -/
private theorem euclideanEqInfinitePlace (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
set_option maxHeartbeats 650000 in
/-- 分情形证明normAtPlace的上界。 -/
private theorem normAtPlaceLeEuclidean (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [euclideanEqInfinitePlace]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw⟩)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw'⟩)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
/-- 改写后证明范数的上界。 -/
private theorem euclideanBound (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) :
    ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, euclideanEqInfinitePlace, euclideanEqInfinitePlace, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
/-- 改写后证明范数的上界。 -/
private theorem normLeWithLp (u v : euclidean.mixedSpace F) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ ∧ ‖v‖ ≤
        ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v) : withLpEuclidean F)
  change _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 at h
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ?_ <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)
/-- 逐步推得乘积的上界。 -/
theorem maxLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (a b : F) (w : InfinitePlace F) :
    max (ε * w a) (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε) ≤
        ‖mvPDvdEval F x ε (a, b)‖ := by
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine max_le ?_ ?_
  · calc ε * w a = normAtPlace w (ε • mixedEmbedding F a) := by
          rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos hε]
      _ ≤ ‖(euclidean.toMixed F).symm (ε • mixedEmbedding F a)‖ := normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).1
  · calc normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε
          = normAtPlace w (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a)) := by
          rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
      _ ≤ ‖(euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))‖ :=
          normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).2
/-- 改写后证明范数的上界。 -/
private theorem withLpBound {u v u' v' : euclidean.mixedSpace F} {h : ℝ} (hh : 0 ≤ h)
    (hu : ‖u'‖ ≤ h * ‖u‖) (hvAux : ‖v'‖ ≤ h * ‖v‖) :
    ‖(WithLp.toLp 2 (u', v') : withLpEuclidean F)‖ ≤ h * ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u', v')),
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v))]
  change ‖u'‖ ^ 2 + ‖v'‖ ^ 2 ≤ h ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) hvAux 2)
/-- 改写后证明范数的上界。 -/
theorem normLeHouse_4 (x : mixedSpace F) (ε : ℝ) (c a b : F) :
    ‖mvPDvdEval F x ε (c * a, c * b)‖ ≤ house c * ‖mvPDvdEval F x ε (a, b)‖ := by
  have hc : ∀ w, normAtPlace w (mixedEmbedding F c) ≤ house c := fun w => by
    rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house c _
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul]
  refine withLpBound (house_nonneg c) ?_ ?_
  · rw [← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc
  · rw [mul_left_comm x, ← mul_add, ← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明Algebra.trace恒等式。 -/
private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 整理多项式得mixedEmbedding恒等式。 -/
theorem mixedEmbeddingEqTrace (a b : F) :
    infinitePlaceIsReal_3 F (mixedEmbedding F a) (mixedEmbedding F b) =
        ((Algebra.trace ℚ F (a * b) : ℚ) : ℝ) := by
  rw [traceEqInfinitePlace, InfinitePlace.sum_eq_sum_add_sum, infinitePlaceIsReal_3]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [InfinitePlace.mult_isReal, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal,
      ← InfinitePlace.embedding_of_isReal_apply w.2 (a * b), map_mul, Complex.ofReal_re]
    push_cast
    ring
  · rw [InfinitePlace.mult_isComplex, mixedEmbedding_apply_isComplex,
        mixedEmbedding_apply_isComplex, map_mul]
    push_cast
    ring
/-- 逐点定义mixedSpaceAux_3。 -/
private def mixedSpaceAux_3 (u : mixedSpace F) : mixedSpace F →ₗ[ℝ] ℝ where
  toFun := infinitePlaceIsReal_3 F u
  map_add' v v' := by
    simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
      Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply,
      Finset.mul_sum, mul_add, Complex.real_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · ring
    · rw [mul_left_comm, Complex.re_ofReal_mul]
      ring
/-- 整理多项式得差恒等式。 -/
private theorem subEq_166 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u - u') v = infinitePlaceIsReal_3 F u v - infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Complex.sub_re, mul_sub,
    Finset.sum_sub_distrib]
  ring
/-- 逐点验证两项为零。 -/
private theorem zEqZero_5 (z : mixedSpace F) (h : ∀ v, infinitePlaceIsReal_3 F z v = 0) : z = 0 := by
  have hz := h (fun w => z.1 w, fun w => (starRingEnd ℂ) (z.2 w))
  simp only [infinitePlaceIsReal_3, Complex.mul_conj, Complex.ofReal_re] at hz
  have h1 : ∀ w ∈ Finset.univ, 0 ≤ z.1 w * z.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ Finset.univ, 0 ≤ 2 * Complex.normSq (z.2 w) := fun w _ =>
    mul_nonneg zero_le_two (Complex.normSq_nonneg _)
  obtain ⟨hr, hc⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2)).mp hz
  rw [Finset.sum_eq_zero_iff_of_nonneg h1] at hr
  rw [Finset.sum_eq_zero_iff_of_nonneg h2] at hc
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.mp (hr w (Finset.mem_univ w))
  · have := hc w (Finset.mem_univ w)
    rw [mul_eq_zero, Complex.normSq_eq_zero] at this
    exact this.resolve_left two_ne_zero
/-- 用外延性验证所需的α存在。 -/
theorem mixedEmbeddingEqU (u : mixedSpace F)
    (h : ∀ b : 𝓞 F, ∃ m : ℤ, infinitePlaceIsReal_3 F u (mixedEmbedding F (b : F)) = m) :
    ∃ α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F), mixedEmbedding F α = u := by
  set ω := integralBasis F
  choose m hm using fun i => h (RingOfIntegers.basis F i)
  have hnd := traceForm_nondegenerate ℚ F
  set α : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd ω i
  have hα : ∀ j, Algebra.trace ℚ F (α * ω j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  have hzeroA : mixedSpaceAux_3 (mixedEmbedding F α - u) = 0 := (latticeBasis F).ext fun i => by
    rw [LinearMap.zero_apply, mixedSpaceAux_3, LinearMap.coe_mk, AddHom.coe_mk, subEq_166,
      latticeBasis_apply, mixedEmbeddingEqTrace, hα, integralBasis_apply, hm i]
    push_cast
    exact sub_self _
  have hIsUnitEqMatrix_2 : mixedEmbedding F α = u := sub_eq_zero.mp <| zEqZero_5 _ fun v => by
    simpa [mixedSpaceAux_3] using LinearMap.congr_fun hzeroA v
  refine ⟨α, ?_, hIsUnitEqMatrix_2⟩
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨n, hn⟩ := h b
  rw [← hIsUnitEqMatrix_2, mixedEmbeddingEqTrace] at hn
  exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M77580 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义mixedSpaceAux_2。 -/
private def mixedSpaceAux_2 (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)
/-- 整理多项式得inner恒等式。 -/
private theorem innerEqMixedSpace (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        infinitePlaceIsReal_3 F (mixedSpaceAux_2 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infinitePlaceIsReal_3, mixedSpaceAux_2, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring
/-- 整理多项式得和式恒等式。 -/
private theorem addEq_440 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u + u') v = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring
/-- 整理多项式得和式恒等式。 -/
private theorem addEq_528 (u v v' : mixedSpace F) :
    infinitePlaceIsReal_3 F u (v + v') = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u v' := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring
/-- 整理多项式得乘积恒等式。 -/
private theorem mulEq_829 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F (c • u) v = c * infinitePlaceIsReal_3 F u v := by
  simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring
/-- 化简后证明乘积恒等式。 -/
private theorem mulEq_427 (u x v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (x * v) = infinitePlaceIsReal_3 F (x * u) v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf
omit [NumberField F] in
/-- 逐点验证Function.Injective。 -/
private theorem injectiveMixedSpace : Function.Injective (mixedSpaceAux_2 (F := F)) := by
  intro z z' h
  simp only [mixedSpaceAux_2, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this
/-- 化简后证明两项恒等式。 -/
private theorem mulCommEq (u v : mixedSpace F) : infinitePlaceIsReal_3 F u v = infinitePlaceIsReal_3 F v u := by
  simp only [infinitePlaceIsReal_3, mul_comm]
/-- 化简后证明两项为零。 -/
private theorem valueEqZero_698 (u : mixedSpace F) : infinitePlaceIsReal_3 F u 0 = 0 := by
  simp [infinitePlaceIsReal_3]
/-- 改写后证明范数恒等式。 -/
private theorem normEqInfinitePlace_4 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
/-- 由多项式不等式推出范数的上界。 -/
private theorem euclideanLeNorm (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixedSpaceAux_2 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [normEqInfinitePlace_4, normEqInfinitePlace_4 z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixedSpaceAux_2, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
/-- 改写后证明乘积恒等式。 -/
private theorem mulEq_660 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (c • v) = c * infinitePlaceIsReal_3 F u v := by
  rw [mulCommEq, mulEq_829, mulCommEq]
/-- 用反证法证明所需的a存在。 -/
theorem fractionalIdealLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : withLpEuclidean F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖mvPDvdEval F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := mixedSpaceAux_2 (e y₁)
  set q := mixedSpaceAux_2 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (mvPDvdEval F x ε (a, b)) =
      infinitePlaceIsReal_3 F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + infinitePlaceIsReal_3 F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : mvPDvdEval F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, innerEqMixedSpace, innerEqMixedSpace]
    change infinitePlaceIsReal_3 F p _ + infinitePlaceIsReal_3 F q _ = _
    simp only [addEq_440, addEq_528, mulEq_829, mulEq_660]
    rw [mulEq_427 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, mvPDvdEval F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := mixedEmbeddingEqU (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  obtain ⟨β, hβ, integerAux_18⟩ := mixedEmbeddingEqU (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [integerAux_18, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have hsizeAux_3 : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have hq0Aux : q = mixedSpaceAux_2 (e 0) := by simp [hq, hα0, mixedSpaceAux_2]; rfl
    have hp0 : p = mixedSpaceAux_2 (e 0) := by simp [hp, hα0, h2, mixedSpaceAux_2]; rfl
    have hy1 : y₁ = 0 := e.injective (injectiveMixedSpace hp0)
    have hy2 : y₂ = 0 := e.injective (injectiveMixedSpace hq0Aux)
    apply hy
    have hyyAux : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [hyyAux, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hsizeAux_3, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := euclideanLeNorm y₁
    have h2 := euclideanLeNorm y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]
end Arithmetic.AllDegreesForm
end
end

/- P.M15145 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由WithLp.toLp构造mixedSpaceAux_4。 -/
private def mixedSpaceAux_4 (x : mixedSpace F) (ε : ℝ) :
    mixedSpace F × mixedSpace F →ₗ[ℝ] withLpEuclidean F where
  toFun q := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • q.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (q.2 + x * q.1)))
  map_add' q r := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, map_add]
      abel
  map_smul' c q := by
    rw [← WithLp.toLp_smul]
    congr 1
    ext1
    · simp [smul_comm c ε]
    · simp [smul_add, smul_comm c ε⁻¹]
/-- 用外延性验证Function.Injective。 -/
private theorem injectiveMixedSpace_2 (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (mixedSpaceAux_4 x ε) := by
  intro q r h
  have h' := congrArg WithLp.ofLp h
  simp only [mixedSpaceAux_4, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq] at h'
  obtain ⟨h1, h2⟩ := h'
  have h1Core : q.1 = r.1 := smul_right_injective _ hε h1
  have h2' : q.2 + x * q.1 = r.2 + x * r.1 := smul_right_injective _ (inv_ne_zero hε) h2
  rw [h1Core] at h2'
  exact Prod.ext h1Core (add_right_cancel h2')
/-- 改写后证明属于Submodule.span。 -/
private theorem submIff_53 {N M : Type*} [AddCommGroup N] [AddCommGroup M] {ι : Type*}
    (v : Basis ι ℤ N) (Ψ : N →+ M) (z : M) :
    z ∈ Submodule.span ℤ (Set.range fun i => Ψ (v i)) ↔ ∃ p, Ψ p = z := by
  have h : (Set.range fun i => Ψ (v i)) = Ψ.toIntLinearMap '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
  rfl
/-- 由AddMonoidHom.prodMap构造addMonoidHomProdMap。 -/
private def addMonoidHomProdMap : 𝓞 F × 𝓞 F →+ F × F :=
  AddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom (algebraMap (𝓞 F) F).toAddMonoidHom
/-- 改写后证明LinearIndependent。 -/
theorem linearIndependentEqBot (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) {ι : Type}
    (v : Basis ι ℤ (𝓞 F × 𝓞 F)) :
    LinearIndependent ℝ fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F)) := by
  have : Finite ι := Module.Finite.finite_basis v
  have : Fintype ι := Fintype.ofFinite ι
  let Φ : 𝓞 F × 𝓞 F →+ mixedSpace F × mixedSpace F :=
    AddMonoidHom.prodMap (mixedEmbedding F).toAddMonoidHom
        (mixedEmbedding F).toAddMonoidHom |>.comp addMonoidHomProdMap
  have hw : LinearIndependent ℝ fun i => Φ (v i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · have hZImpl : ∀ p, Φ p ∈ Submodule.span ℝ (Set.range fun i => Φ (v i)) := fun p =>
        Submodule.span_le_restrictScalars ℤ ℝ _ ((submIff_53 v Φ _).mpr ⟨p, rfl⟩)
      let B := (latticeBasis F).prod (latticeBasis F)
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases j with j | j
      · have hj : B (Sum.inl j) = Φ (RingOfIntegers.basis F j, 0) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
      · have hj : B (Sum.inr j) = Φ (0, RingOfIntegers.basis F j) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
    · rw [← Module.finrank_eq_card_basis v, Module.finrank_prod, Module.finrank_prod,
        RingOfIntegers.rank, mixedEmbedding.finrank]
  exact hw.map' (mixedSpaceAux_4 x ε) (LinearMap.ker_eq_bot.mpr (injectiveMixedSpace_2 x hε))
/-- 由submIff_53推出属于Submodule.span。 -/
theorem submIff_33 (x : mixedSpace F) (ε : ℝ) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F))
    (z : withLpEuclidean F) :
    z ∈ Submodule.span ℤ (Set.range fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))) ↔
      ∃ p : 𝓞 F × 𝓞 F, mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) = z :=
  submIff_53 v ((mvPDvdEval F x ε).comp addMonoidHomProdMap) z
end Arithmetic.AllDegreesForm
end
end

/- P.M59846 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出判别式至少为一。 -/
theorem oneLeDiscr {x : mixedSpace F} {ε : ℝ} {I : FractionalIdeal (𝓞 F)⁰ F} (hε : 0 < ε)
    (h : InfinitePlaceDiscrCond x ε I) {a b : F} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ 6 / (√|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)) ^ (finrank ℚ F : ℝ)⁻¹ * ‖mvPDvdEval F x
        ε (a, b)‖ := by
  have hI : I ≠ 0 := by
    rintro rfl
    rcases hab with h0 | h0
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 ha)
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 hb)
  have hN : (0 : ℝ) < (FractionalIdeal.absNorm I : ℚ) := by
    have h1 : (FractionalIdeal.absNorm I : ℚ) ≠ 0 :=
        fun h0 => hI (FractionalIdeal.absNorm_eq_zero_iff.1 h0)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h1)
  have hD : (0 : ℝ) < √|(discr F : ℝ)| :=
      Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero F))
  set s := √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) with hs_defCore
  have hs : 0 < s := mul_pos hD hN
  obtain ⟨w, hw⟩ := h a ha b hb hab
  set M := max (ε * w a) (mixedEmbedding.normAtPlace w
      (mixedEmbedding F b + x * mixedEmbedding F a) / ε)
  have hM : M ≤ ‖mvPDvdEval F x ε (a, b)‖ := maxLeNorm x hε a b w
  have hM0Aux : 0 ≤ M := le_max_of_le_left (mul_nonneg hε.le (apply_nonneg _ _))
  have hd : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have oneLeExpExp : s ^ (finrank ℚ F : ℝ)⁻¹ ≤ 6 * M := by
    calc s ^ (finrank ℚ F : ℝ)⁻¹ ≤ ((6 * M) ^ finrank ℚ F) ^ (finrank ℚ F : ℝ)⁻¹ :=
          Real.rpow_le_rpow hs.le hw (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = 6 * M := Real.pow_rpow_inv_natCast (by positivity) hd
  have hpos : 0 < s ^ (finrank ℚ F : ℝ)⁻¹ := Real.rpow_pos_of_pos hs _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  linarith
end Arithmetic.AllDegreesForm
end
end

/- P.M19802 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
namespace CardPrimeCond_4
section lists
/-- 用归纳法证明乘积恒等式。 -/
theorem sumEq_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]
/-- 用归纳法证明L.filter恒等式。 -/
theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]
/-- 改写后证明Finset.univ恒等式。 -/
theorem univEq_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _
end lists
section specIdentity
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittField p}
/-- 由h1推出evalSubmSubfield非负。 -/
theorem depNonneg_3 (h1 : PrimeDepCond_7) (x x' : sm6 (IhCases ι V)) : 0 ≤ evalSubmSubfield p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1
/-- 由h1推出evalSubmSubfield为零。 -/
theorem depEqZero_11 (h1 : PrimeDepCond_7) {x x' : sm6 (IhCases ι V)}
    (h : submDep_8 p dep N y x' ≤ submDep_8 p dep N y x) :
    evalSubmSubfield p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h
/-- 由h1推出evalSubmSubfield的上界。 -/
theorem depBound_19 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmSubfield p dep N y x x'' ≤ evalSubmSubfield p dep N y x x' + evalSubmSubfield p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1
/-- 由h1推出交的上界。 -/
theorem depBound_18 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmSubfield p dep N y x x' + evalSubmSubfield p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1
/-- 改写后证明submDep_8的上界。 -/
theorem submDepBound_9 (hloc : PrimeDepCond_4) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    submDep_8 p dep N y (.atom (.t v T θ)) ≤ submDep_8 p dep N y (.atom (.t w T' θ)) := by
  show (smDep4 dep _ (y v) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
    (smDep4 dep _ (y w) (valLtOne2 T') (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)
omit [Fintype ι] in
/-- 用归纳法证明submDep_8的上界。 -/
theorem submDepBound_11 {x₀ b : sm6 (IhCases ι V)} {l : List (sm6 (IhCases ι V))} (hb : b ∈ l) :
    submDep_8 p dep N y (sm6.sm45 x₀ l) ≤ submDep_8 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submDep_8 p dep N y a ⊓ submDep_8 p dep N y (sm6.sm45 x₀ t) ≤ submDep_8 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)
end specIdentity
/-- 改写后证明乘积的上界。 -/
theorem sumLeRel {ι V : Type} {len : sm6 (IhCases ι V) → sm6 (IhCases ι V) → ℝ} {r : SmRules ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sumEq_80 r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR
section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 由整数约束推出subgroupAux_11的上界。 -/
theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u <;> simp [subgroupAux_11]; omega
/-- 化简后证明属于subgroupAux_10。 -/
theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : sgA ι κ φ s) ∈ (subgroupAux_10 κ i : Finset (sgA ι κ φ s)) := by
  simp [subgroupAux_10]
/-- 化简后证明subgroupAux_10的包含关系。 -/
theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupAux_10 κ j : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10] at hl ⊢
  exact hl.trans h
/-- 化简后证明subgroupAux_29的包含关系。 -/
theorem subgroupInclusion_2 (i : Fin s) : (subgroupAux_29 κ : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10, subgroupAux_29] at hl ⊢
end spec
section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype κ] in
/-- 化简后证明valuesAux恒等式。 -/
theorem valuesValuationBound {z : ι → WittField p} {ρ : κ → MvPolynomial ι (WittField p)} {pl : ℕ → ι}
    {v w : elim6 ι s (trEnd ι n s k)} {l : sgA ι κ Unit s}
    (h : elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl w l) :
    valuesAux (s := s) (k := k) n z ρ pl v l = valuesAux (s := s) (k := k) n z ρ pl w l := by
  simp only [valuesAux, Pt.valBd3, h]
/-- 化简后证明elimTraceEnd_2恒等式。 -/
theorem inrInl_29 (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_10 κ j : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [subgroupAux_10] at hl; simp [elimTraceEnd_2, hl, hl.trans h])
/-- 化简后证明elimTraceEnd_2恒等式。 -/
theorem inlInr_67 (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_29 κ : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inl ()) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [subgroupAux_29] at hl <;> rfl
/-- 定义subgroupMvPoly_2的取值规则。 -/
def subgroupMvPoly_2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (i : Fin s) :
    sgA ι κ Unit s → MvPolynomial (Fin d) (WittField p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0
omit [Fintype κ] in
/-- 化简后证明求值恒等式。 -/
theorem evalEq_162 {d : ℕ} (e : ι ≃ Fin d) (z : ι → WittField p)
    (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : sgA ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : WittField p)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]
omit [Fintype κ] in
/-- 化简后证明求值恒等式。 -/
theorem evalEq_160 {d : ℕ} (e : ι ≃ Fin d) {z : ι → WittField p}
    {ρ : κ → MvPolynomial ι (WittField p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : sgA ι κ Unit s) :
    eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]
end values
section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 由submDepBound_9推出submDep_8的上界。 -/
theorem submDepValues_2 (hloc : PrimeDepCond_4) (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (natAddZeta (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submDepBound_9 hloc (subgroupInclusion_2 i) (fun l hl => valuesValuationBound (inlInr_67 z ρ pl i l hl))
/-- 由submDepBound_9推出submDep_8的上界。 -/
theorem submDepValues_3 (hloc : PrimeDepCond_4) (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submDepBound_9 hloc (subgroupInclusion h) (fun l hl => valuesValuationBound (inrInl_29 z ρ pl h l hl))
/-- 逐点验证submDep_8的上界。 -/
theorem submDepValues (hspanA : PrimeDepCond_8 CardAbs.normLePow) (hL : toAffPt2 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → WittField p} {ρ : κ → MvPolynomial ι (WittField p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : CardAbs.sz k < p) {N : ℝ}
    (hN : (CardAbs.sz k : ℝ) ≤ N)
    (i : Fin s) :
    submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (singleLe (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast
                                           (show 0 < CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecA : CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s) < p := lt_trans hL.normLePow hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldAux_7 k s : ℕ) : ℝ) * (intermediateFieldAux_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldAux_2 k s ≤ intermediateFieldAux_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have hdegAux : ∀ l, (subgroupMvPoly_2 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · simp only [subgroupMvPoly_2]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPoly_2]
  intro q hq
  change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
    (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i))) (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N)
  have hQ : (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep p (subgroupAux_11 ι κ Unit n s)
      (ResGeo.PFC p) 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)) →
      (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - subgroupAux_11 ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : WittField p)) (subgroupMvPoly_2 e ρ pl i l))
        (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (resultantIffRoots ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (trEnd ι n s k + 1) := traceEnd_2 g₀
    have hg : ∀ a, ((ω a : ℤ) : WittField p) = ((g (e.symm a) : ℕ) : WittField p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have htRank : (fun l => eval (fun a => ((ω a : ℤ) : WittField p)) (subgroupMvPoly_2 e ρ pl i l)) =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact evalEq_162 e z ρ pl i g l
    rw [htRank]
    unfold singleLe at hq
    have hmem := submDepBound_11 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N)
      (y := valuesAux (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
      (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (valLtOne2 (subgroupAux_10 κ i))
          (2 * intermediateFieldAux_2 k s * N) at hmem
    rwa [show 2 * intermediateFieldAux_2 k s * N = intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N by ring] at hmem
  have key := hspanA (Fintype.card ι) n (intermediateFieldAux_7 k s) p hspecA (sgA ι κ Unit s) (subgroupAux_11 ι κ Unit n s)
    (subgroupMvPoly_2 e ρ pl i) k (subgroupAux_10 κ i) N (intermediateFieldAux_2 k s * N) (intermediateFieldAux_2 k s * N) q (addBound_32 hn) hdegAux
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z (e.symm a))
  have hEvalEq_14 : (fun l => eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l)) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (evalEq_160 e pl i fun c => (hρ c).2)
  rw [hEvalEq_14] at key
  exact key
end main
section valEqZero23
/-- 用幂运算定义mvPolyAux_82。 -/
def mvPolyAux_82 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCCore k)
/-- 由比值定义lenAux_5。 -/
def lenAux_5 (k s : ℕ) : ℝ := 1 / ((CardAbs.sz k : ℝ) * (mvPolyBound k s 1 * eCCore k))
/-- 由hk0Aux推出eCCore为正。 -/
theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCCore k := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCCore
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))
/-- 由多项式不等式推出幂至多为一。 -/
theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCCore k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold eCCore
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith
/-- 化简后证明mvPolyBound为正。 -/
theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold mvPolyGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Aux))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Aux 2)) _
/-- 由整数约束推出mvPolyBound的上界。 -/
theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
  unfold mvPolyBound
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolyGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)
end valEqZero23
end CardPrimeCond_4
open CardPrimeCond_4 in
/-- 用归纳法证明CardPrimeCond_4。 -/
theorem hspanValuePos : CardPrimeCond_4 := by
  intro h1 hloc hspanA ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN hPowBound_4 hdpCore hMatBd hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolyBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast
                                                (show 0 < CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
  have hA : 0 ≤ mvPolyAux_82 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ lenAux_5 k s := (one_div_pos.2 (mul_pos hR0Aux (mul_pos hc1 he))).le
  set Y := valuesAux (s := s) (k := k) n z ρ pl
  have hInrEq_19 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact hdpCore i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n ⟨j, h⟩) (sgElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (sgElim κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact depNonneg_3 h1 _ _
    · exact le_rfl
  have hSYCore : ∀ i : Fin s, evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => depEqZero_11 h1 (submDepValues_2 hloc z ρ pl N i)
  have ext4 : ∀ i j : Fin s, j ≤ i → evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (submSubgroup_2 κ n j) = 0 :=
    fun i j h => depEqZero_11 h1 (submDepValues_3 hloc z ρ pl N h)
  have hSLeSubmCompletion : ∀ i : Fin s, evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (singleLe κ n i) = 0 :=
    fun i => depEqZero_11 h1 (submDepValues hspanA hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYCore i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (depBound_18 h1 _ _ _).trans ?_
      have h2' := depBound_19 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1
          (submSubgroup_2 κ n i)
        (submSubgroup_2 κ n ⟨j, hjs⟩) (sgElim κ n x ⟨j, hjs⟩)
      rw [ext4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepA : ∀ i : Fin s, r i ≤ mvPolyAux_82 k * ∑ j ∈ Finset.range i, r j + lenAux_5 k s := by
    intro i
    rw [hrj i]
    have hD : evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSYCore i, add_zero]
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSLeSubmCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    have hClosedBallMembership := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submSubgroup_2 κ n i)
        (sgElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hInrEq_19]
      exact univEq_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) + 1 /
              (CardAbs.sz k : ℝ) := by
      have h := sumLeRel (len := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y)
          (o := (.inl () : elim6 ι s (trEnd ι n s k)))
        (dp := dp) (e := 1 / (CardAbs.sz k : ℝ))
        (D := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨pairEq, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairEq, -, rfl⟩ := List.mem_map.1 hf
          exact depEqZero_11 h1 (submDepBound_9 hloc
              (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairEq))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have hXAux_2 := hMatBd.2.2 i
    have hc : mvPolyBound k s 1 ≤ mvPolyBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolyBound k s (i + 1) := valuePos_24 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (sgElim κ n x i)
    set D := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    set sr5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolyBound k s (i + 1)
    have h3 : c * eCCore k * X ≤ c * (k : ℝ) ^ 2 / 3 * sr5 + 1 / (CardAbs.sz k : ℝ) := by
      have h4 : c * eCCore k * X ≤ (S0 - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [hMatBd.2.1 i]) hClosedBallMembership
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * sr5 :=
          mul_le_mul hXAux_2 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * eCCore k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCCore k * (mvPolyAux_82 k * sr5 + lenAux_5 k s) =
        c * (k : ℝ) ^ 2 / 3 * sr5 + c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      have heAux : eCCore k ≠ 0 := he.ne'
      have hOneLeC_3 : mvPolyBound k s 1 ≠ 0 := hc1.ne'
      have hR' : (CardAbs.sz k : ℝ) ≠ 0 := hR0Aux.ne'
      unfold mvPolyAux_82 lenAux_5
      field_simp
    have e2 : 1 / (CardAbs.sz k : ℝ) ≤ c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      rw [div_le_div_iff₀ hR0Aux (mul_pos hR0Aux hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExp4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s ≤
      (mvPolyAux_82 k + 2) ^ j * lenAux_5 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ mvPolyAux_82 k * ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s := hstepA ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepA i
  have h6Aux := hExp4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
  have bAux_3 : arithConstantTuple k s i / (CardAbs.sz k : ℝ) = (mvPolyAux_82 k + 2) ^ ((i : ℕ) + 1) * lenAux_5 k s := by
    unfold arithConstantTuple mvPolyAux_82 lenAux_5
    rw [mul_one_div, div_div]
    ring
  rw [bAux_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]
end Arithmetic.ConstTuple.AtomDep.Over
end
end
