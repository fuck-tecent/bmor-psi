import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ScaleBounds
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GeneralPosition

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

/-! 在格表达式中组合消失条件，控制良素数处的秩与误差。 从素数集合的最小元和对数界出发，控制约化产生的误差。 用维特坐标记录方程的消失条件，考察弗罗贝尼乌斯作用下的零空间。 -/

/- P.M14841 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n}

theorem submodDepBound_4 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    smDep p (fun _ : ι => n) K ω a ≤ smDep p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact depIffSupp.2 fun x hx => (depIffSupp.1 hQ x hx).trans h

theorem mulLeAdd_48 {ω : ι → ℝ} {a b : ℝ} :
    smDep p (fun _ : ι => n) K ω a * smDep p (fun _ : ι => n) K ω b ≤
            smDep p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR

theorem mulBoundAux_241 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem xMemArith_3 {j : ℕ} {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

/-- 用归纳法证明左端元素属于 Arithmetic.null p K n k rr τ γ U (d + 1)。 -/
theorem arithmeticMembership {d kkA : ℕ} (F : ℕ → psIdl K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkA ≤ k)
    (h0 : F 0 ∈ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
        (kkA : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔
      Submodule.span K {F j}) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hdegAux : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ smDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ smDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkImpl : (kkA : ℝ) ≤ k := by exact_mod_cast (by omega : kkA ≤ k)
  have h2 : (kkA : ℝ) + kkA ≤ k := by exact_mod_cast (by omega : kkA + kkA ≤ k)
  have hD : smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤ smDep p (fun _ : ι => n) K 1 (k : ℝ) :=
      submodDepBound_4 hkkImpl
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Aux, hd2Impl⟩ := hdegAux (j + 1) (by omega) hjd
      refine xMemArith_3 hd1Aux hd2Impl fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : sm15 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
                  (kkA : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
                  (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ) := mulBoundAux_241 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) *
                (smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := mulBoundAux_241 (sup_le hC hB) (mulLeAdd_48.trans (submodDepBound_4 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U
                  (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundAux_241 hs1 hD
      have hallAux : (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Submodule.span K {F j}) *
          smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundAux_241 hA hD) (mulBoundAux_241 hB hD)) hF
      exact hallAux (hs j (by omega) f)
  exact key d hd le_rfl
end

end Arithmetic.A
end
end

/- P.M40448 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard

namespace MemComplMemFinsetProdTheory

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem supportEq_5 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section qMemSubmodDep_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

/-- 分情况证明和的归属条件。 -/
theorem qMemSubmodDep_18 {Q : psIdl K (arithmeticAux_2 r m)} (ω : LtA r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff}) A)
    (h2 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.b0A}) A)
    (h3 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.coeffGt}) B)
    (h4 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 {LtA.equivPerm_2}) B)
    (h5 : Q ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0) :
    Q ∈ smDep p (arithmeticAux_2 r m) K ω (ω LtA.aevalEqCoeff * A + ω LtA.b0A * A + ω LtA.coeffGt * B + ω LtA.equivPerm_2 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2
      {LtA.coeffGt} x +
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
        exact ite_eq_left (Finset.mem_compl.2 hx)
      rw [this] at addLePow ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine depIffSupp.2 fun a ha => ?_
  have e : idlEqP p (fun x => ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2
      {LtA.coeffGt} x +
      ω LtA.equivPerm_2 * valLtOne2 {LtA.equivPerm_2} x + (∑ y, ω y) * valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x) a =
      ω LtA.aevalEqCoeff * idlEqP p (valLtOne2 {LtA.aevalEqCoeff}) a + ω LtA.b0A * idlEqP p (valLtOne2 {LtA.b0A}) a + ω LtA.coeffGt * idlEqP p
          (valLtOne2 {LtA.coeffGt}) a +
      ω LtA.equivPerm_2 * idlEqP p (valLtOne2 {LtA.equivPerm_2}) a + (∑ y, ω y) * idlEqP p
          (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) a := by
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

end MemComplMemFinsetProdTheory

end Arithmetic.A
end
end

/- P.M80970 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard

def mvPolyAux_269 (r : ℕ) : MvPolynomial (LtA r) ℤ :=
  rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2))
def mvPolyAux_246 (r : ℕ) : MvPolynomial (LtA r) ℤ :=
  rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2))

end Arithmetic.A
end
end

/- P.M34589 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial

def wittVector_15 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M48956 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem rangeEqPow_4 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem wittVectorEq_45 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := rangeEqPow_4 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h

theorem wittVectorEqZero_8 {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WVD.ToSum.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowA : ∀ m : ℕ, WVD.ToSum.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WVD.ToSum.Z.mul ih h1
  exact hpowA n j hj

theorem wittVectorEq_33 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittVector_15 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepVec.wittIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact wittVectorEqZero_8 n D hj
  rw [wittVectorEq_45, map_sub, hz, map_zero, sub_zero]

theorem wittVector_55 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)

end Inverse

end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M56307 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple

section hsAux_3
open WVD MvPolynomial
open scoped Polynomial

/-- 选取 H 使 H ≠ 0。 -/
theorem constantCoeffEqZero_8 (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSm2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolyH w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolyH w (arTuple4 l M) H ∧
        ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  -- 对 l 作归纳，分别处理初始情形与归纳步骤。
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [arTuple4] using PolyH.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polyH12, hQl, hQ⟩ := evalEqZero13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastAux_6, commuteAux_56, hs'', latticeCondM, castAux_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polyH12 hs' hM'
    obtain ⟨H', hHAux, hMulVecMulVecEq, hHHHs⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR lastAux_6 commuteAux_56 hs'' latticeCondM
    refine ⟨H * H', mul_ne_zero hH hHAux, ?_, fun τ ht hc h => ?_⟩
    · show PolyH w (2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact hAevalEqAlgebraMap_4.mul hMulVecMulVecEq
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (castAux_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end hsAux_3

section hsAux_4
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

/-- 用反证法证明 Q = 0。 -/
theorem qEqZero_4 (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) →
          Q = 0 := by
  intro p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω
  have hMulEq_149 : arTuple4 (n * d) M < p := hAdjoinMembership
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := constantCoeffEqZero_8 (n * d) M (WVD.dep37 (p := p) (n := d) (k := K))
      (rename ArFm.polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective ArFm.polyMvP3 ArFm.injInr3 (by simpa using h)))
    (ArFm.renameMemSupp Q) (ArFm.renameA hQ) (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hMulEq_149 hAevalEqAlgebraMap_4
  refine hH ?_
  rw [ArFm.gEqZero3 hMulEq_149 hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [ArFm.rename4]
    exact ArFm.rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2

end hsAux_4

end Arithmetic.ConstTuple
end
end

/- P.M16581 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.PPM.FramesWeightsTheory
open Ultralimits Ultralimits.UFTopUnif

section Frames
variable {n : ℕ}

theorem zEq_14 (Z : mat2 n → smVarieties) : rkE (0 : Pt unifOnA) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [rkE]

def isTranscendenceBasisElim_2 (s : Finset (InrD n)) (y : Pt unifOnA) (Z : mat2 n → smVarieties) : mat2 n → smVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y β.submatId • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem emptyEqZ (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2]

theorem univEqFinrankEq_2 (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 Finset.univ y Z = rkE y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2, rkE]

theorem insertEq_6 {s : Finset (InrD n)} {β : InrD n} (hβ : β ∉ s) (y : Pt unifOnA) (Z : mat2 n → smVarieties) :
    isTranscendenceBasisElim_2 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) (isTranscendenceBasisElim_2 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ, hβ]
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ]
  · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]

theorem finrankEqDep_3 {P : (mat2 n → smVarieties) → Prop} {y : Pt unifOnA} {Z : mat2 n → smVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) V)) : P (rkE y Z) := by
  rw [← univEqFinrankEq_2]
  induction (Finset.univ : Finset (InrD n)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertEq_6 hβ y Z ▸ step _ β ih

def matrixAux_388 {A : Type} [CommRing A] (y : Pt A) : (mat2 n → A) →+ (mat2 n → A) where
  toFun := rkE y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [rkE]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [rkE, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjectiveDep {A : Type} [CommRing A] (y : Pt A) : Function.Surjective (matrixAux_388 (n := n) y) := fun v =>
  ⟨rkE (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixAux_388, rkE]⟩

end Frames

section Weights
variable {n : ℕ}

theorem iffCastSuccLtLast {β : InrD n} : β.submatId = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [InrD.submatId]
  · simpa [InrD.submatId] using (Fin.castSucc_lt_last l).ne

theorem nBd2 (hn : 0 < n) (β : InrD n) : β.matDep < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def valIdL (hn : 0 < n) (β : InrD n) : Fin n := ⟨β.matDep, nBd2 hn β⟩

def comapEqVal (s t : InrD n → ℝ≥0) (α : mat2 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem depAux_40 (hn : 0 < n) (s t : InrD n → ℝ≥0) : wt s t = elimAux_19 (fun α => valIdL hn α.1) (comapEqVal s t) := by
  funext q
  simp [wt, elimAux_19, elim7, valIdL, comapEqVal, Fin.ext_iff]

theorem depEqElim (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, false), j) = elim7 (valIdL hn β) (s β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]

theorem depEqElim_2 (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, true), j) = elim7 (valIdL hn β) (t β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]

theorem depAux_22 (s s' t t' : InrD n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem depAux_36 (ξ : ℝ≥0) (s t : InrD n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem depAux_38 (hn : 0 < n) {s t : InrD n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hn, elim7] using congrFun h ((β, false), valIdL hn β)
  · simpa [depEqElim_2 hn, elim7] using congrFun h ((β, true), valIdL hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem elimEq_20 (hn : 0 < n) {s : InrD n → ℝ≥0} (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then elim7 (valIdL hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [depEqElim hn, hs, iffCastSuccLtLast, hβ, elim7]
  · simp [wt]

end Weights

theorem aEqZero_7 {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : LimitGeometry.FamA R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.matrixEqMin h a a
  rw [e, MetricCone.matrixEqZero_37, eq_comm] at sum
  have κ := W.hValuePos_7
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : UFTopUnif}

theorem tendstoGtLog_26 : Tendsto (fun i => R.logA17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter

theorem tendstoGtFilter_4 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hJA
  rw [mul_div_cancel_right₀ _ hJA.ne']

theorem logEqZero : R.FilterLogCond R.logA17 ∧ R.logLeRk2 R.logA17 = 0 :=
  tEq_2 (Eventually.of_forall fun _ => le_rfl) two_pos tendstoGtLog_26

theorem mulEqT {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLogCond (fun i => t * R.J i) ∧ R.logLeRk2 (fun i => t * R.J i) = t := by
  refine tEq_2 ?_ h2 (tendstoGtFilter_4 t)
  filter_upwards [tendstoGtLog_26.eventually_le_const h0, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rwa [div_le_iff₀ hJA] at hi

theorem tendstoGtLog_4 {u : unifOnA} (h : R.FilterExp2 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (FilterExp2.filterGtLog ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendstoGtLog_5 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendstoFilter

theorem expBound_21 {u : unifOnA} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logA17 i) ≤ Real.exp (t * R.J i) := by
  have lim := (OfDiscreteIco.tendstoGtLog_8.add h).add tendstoGtLog_26
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [← add_div, ← add_div, div_le_iff₀ hJA] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJA, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem filterUpwardsExpBound {X : smVarieties} (h : R.MesUnif X R.logA17) (c : ℤ) : R.MatDer ((c : unifOnA) • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMonoTheory.belowAux_2 h.finEqRk _ ?_
  filter_upwards [expBound_21 (u := c) (tendstoGtLog_5 c) hε, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJA

theorem prodGt_11 {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : γ ≠ α)
    (u : unifOnA) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((prodMes.map (Z α i)).prod (prodMes.map ((u • Z γ) i))) :=
  ProbabilityTheoryMeasurableIdTheory.expGt_4 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.measureGtMono α (fun _ : Unit => γ) fun _ => hNeA).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end APF.PPM.FramesWeightsTheory
end

/- P.M07202 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.PPM
open Ultralimits FramesWeightsTheory

def zMembership_2 (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : mat2 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.submatId * R.J i
  | (_, true) => R.logA17

variable {R : UFTopUnif} {τ : Fin 7 → ℝ≥0} {Z : mat2 R.n → smVarieties} {y : Pt unifOnA}

private theorem depEq_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : mat2 R.n) :
    R.FilterLogCond (zMembership_2 R τ α) ∧ R.logLeRk2 (zMembership_2 R τ α) = comapEqVal (fun β => τ β.submatId) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ β.submatId).1 (hτ β.submatId).2, logEqZero]

theorem existsMatrixDep (R : UFTopUnif) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.LocMeasureCond_2 Z (zMembership_2 R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UFTopUnif.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depEq_51 hτ α).1
  exact ⟨Z, hZImpl⟩

theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntLog R τ fun l => (y l : unifOnA) := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  exact (UFTopUnif.limsupReal (tendstoGtLog_5 (y l))).trans_lt (hτ l)

theorem depthAux_9 (hτ : ∀ l, 0 < τ l) : IntLog R τ 0 := transLtGt hτ 0

private theorem depAux_69 (hy : IntLog R τ y) {V : mat2 R.n → smVarieties} (h : R.LocMeasureCond_2 V (zMembership_2 R τ)) (β : InrD R.n) :
    R.LocMeasureCond_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) V) (zMembership_2 R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateAux h (by simp) (expBound_21 (tendstoGtLog_4 (hy β.submatId).1) (hy β.submatId).2)

theorem finrankEqDep_2 (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y) : R.LocMeasureCond_2 (rkE y Z) (zMembership_2 R τ) :=
  finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ)) h fun _ β hV => depAux_69 hy hV β

theorem finrankEqGt_2 {E} (h : R.FilterPrimesPrimes Z E) : R.FilterPrimesPrimes (rkE y Z) fun p => rkE (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IdxDiscrete.fEqValueNonnegGt h (Z' := rkE y Z) (fun p => matrixAux_388 (rkBd p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjectiveDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matrixAux_388, rkE, rkBd]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)

def existsFiniteDimensionalFinrank (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : W.X := W.K (rkE y Z) (wt s t)

def submatrixEq_2 (τ : Fin 7 → ℝ≥0) (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) : W.X := existsFiniteDimensionalFinrank W Z y (fun β => τ β.submatId) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y)
include hn hτ h

section
include hy

theorem depEq_26 (s s' t t' : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t')) := by
  rw [existsFiniteDimensionalFinrank, depAux_22, W.toLimitGeometry.addEq_24 (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank]

theorem depEq_24 (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (ξ • s) (ξ • t) = ξ • existsFiniteDimensionalFinrank W Z y s t := by
  rw [existsFiniteDimensionalFinrank, depAux_36, W.toLimitGeometry.combEqFamEq (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank]

theorem depIff_2 {s t : InrD R.n → ℝ≥0} : existsFiniteDimensionalFinrank W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depAux_38 hn]
  refine ⟨aEqZero_7 W.toLimitGeometry (.famAux_2 (finrankEqDep_2 h hy)), fun e => ?_⟩
  rw [existsFiniteDimensionalFinrank, e, W.toLimitGeometry.valueEqZero_197 (.famAux_2 (finrankEqDep_2 h hy))]

theorem depEq_20 {s t : InrD R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : existsFiniteDimensionalFinrank W Z y s t = existsFiniteDimensionalFinrank W Z 0 s t := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  rcases hst β with le | zero
  · have size := (depAux_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, Function.update_self] at size
    have := W.updateEq_2 V (β, false) (β, true) 1 (y β.submatId) (wt s t) (by simp) (LimitGeometry.FamA.famAux_2 hV).1 hV.cardCompTendsto
      (UFTopUnif.cGt 1) (hy β.submatId).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hn, depEqElim_2 hn] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem depEq_21 (s t : InrD R.n → ℝ≥0) : W.D (existsFiniteDimensionalFinrank W Z y s t) = matA (existsFiniteDimensionalFinrank W Z y s t) (submatrixEq_2 W τ Z y) := by
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, depAux_40 hn (fun β => τ β.submatId) 0]
  refine W.matrixEq_245 hn (finrankEqDep_2 h hy) _ (fun α => (depEq_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depAux_40 hn]
  exact ite_eq_right hj.ne'

theorem depEqZero_5 (s t : InrD R.n → ℝ≥0) : matA (existsFiniteDimensionalFinrank W Z y s 0) (existsFiniteDimensionalFinrank W Z y 0 t) = 0 := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, W.toLimitGeometry.matrixEqMin (.famAux_2 (finrankEqDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem topDep {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) : W.toLimitGeometry.Top 𝔭 (submatrixEq_2 W τ Z y) := by
  let e : InrD R.n ↪ mat2 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 (finrankEqDep_2 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.submatId) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depAux_40 hn]
  exact W.topAux_21 hn hWeightedHomogComponent hd ((finrankEqDep_2 h hy).comp e) (valIdL hn) (t := fun β => τ β.submatId)
    fun β => ⟨(hτ β.submatId).1, (depEq_51 hτ (β, false)).2.symm⟩

omit hτ in
theorem depAux_44 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (s s' t t' : InrD R.n → ℝ≥0) :
    W.toLimitGeometry.SmMat3 𝔭 (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t') :=
  W.toLimitGeometry.matrixPos_3 hWeightedHomogComponent (.famAux_2 (finrankEqDep_2 h hy))
    (W.univAux_4 hn hWeightedHomogComponent hd _ _ (finrankEqDep_2 h hy) fun _ => trivial) _ _

theorem finEq_2 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (e : y 6 = coeffEqSupp u) {s : InrD R.n → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    W.ν (.fin u) (existsFiniteDimensionalFinrank W Z y s 0) = W.ν (.fin u) (existsFiniteDimensionalFinrank W Z 0 s 0) := by
  have small : R.MatDer (Z (none, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (none, true)) 1
  have indep := prodGt_11 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finEq_3 hu hd (o := valIdL hn none) rfl (h.addGtLog (none, false))
    (h2.trans_eq (depEq_51 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14, elimEq_20 hn hs, W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 (finrankEqDep_2 h hy)),
    W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 h)]
  rw [← e] at this
  exact this

end

theorem infEq_5 (hs : W.toLimitGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hd : (valSr.inf u).depth R = 1)
    (y : Pt ℤ) : W.ν (.inf u) (submatrixEq_2 W τ Z fun l => (y l : unifOnA)) = W.ν (.inf u) (submatrixEq_2 W τ Z 0) := by
  have hy := transLtGt (R := R) (fun l => (hτ l).1) y
  rw [submatrixEq_2, submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  set w := wt (fun β : InrD R.n => τ β.submatId) 0 with hw
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  have one := W.infEq_2 hn hs hu hd (valIdL hn β) (hV.addGtLog (β, false)) (hτ β.submatId).1
    (depEq_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.submatId * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y β.submatId)) (filterUpwardsExpBound (hV.addGtLog (β, true)) _)
  have all := W.toLimitGeometry.distLePow_8 hu (W.univAux_4 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depAux_69 hy hV β) w (depEqElim hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  simpa using all

end APF.PPM
end
end

/- P.M61670 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM.FramesWeightsTheory (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero
  mulEqT
  prodGt_11 filterUpwardsExpBound)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def matrixDep_10 (R : UFTopUnif) (τ : ι → ℝ≥0) : mat2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (InrD.submatId β) * R.J i
  | (_, true) => R.logA17

variable {dep} {R : UFTopUnif} {τ : ι → ℝ≥0} {Z : mat2 dep → smVarieties} {y : ι → unifOnA}

variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ))
  (hy : NatAbsMin R τ y)
include hn hd hτ h

end Arithmetic.G
end
end

/- P.M95714 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits RMA

theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Ultralimits.eNNRealLeMetric n κ a = Ultralimits.eNNRealLeMetric n 1 a * κ := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zetaEqMul {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SmOnePt ζ κ κ₁ l) {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    radius (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ n 1 x y * a y) * κ := by
  rw [← matEqPow, h.gram E a a hE]
  simp only [Finset.sum_mul, IsBigAsymptotics.ofApplyEqRange σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- 逐步推得和的等式。 -/
theorem addGt_67 {ζ ζ' : BotCases W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNeA : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (opTgt : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ E a) ≤ r)
    (h : Ar5 ζ κ α γ a k e) :
    Ar5 ζ' κ' α γ a k (e + (Ultralimits.eNNRealLeMetric n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, LocU fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombToNNRealThry.updateGt hE hNeA isUnit_one (N v)
  have test := CombToNNRealThry.updateGt hE hNeA hβ χ
  have inj : Function.Injective fun v => oneCl (zMod32 (N v)) := CombToNNRealThry.injGtMod.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (opTgt E hE)
  have hr : 0 ≤ r := (valNN _).trans (size E hE)
  have logGt_2 : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ' E a) ≤ radius (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [opTgt E hE, show dist (ζ E a) 0 = radius (ζ E a) from rfl])
  obtain ⟨evalBd, bound⟩ := distBd22 p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  have hEvalBdE := evalBd.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (opTgt _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEvalBdE bound'
  set h := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set h' := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : cPair h w - cPair h w' ≤ k * r * δ := (matLeDist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ opTgt _ test) dist_nonneg (by positivity))
  have second : cPair w' h - cPair w' h' ≤ (r + δ) * (k * δ) := (matLeDist w' h h').trans
    (mul_le_mul ((logGt_2 _ test).trans (by linarith [size _ test])) hEvalBdE dist_nonneg (by positivity))
  have square : radius (ζ' E a) ^ 2 ≤ radius (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (valNN _) (logGt_2 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [matE w' h, matE w' h'] at second
  rw [matEqRange n κ, matEqRange n κ] at main
  rw [matEqRange n κ', matEqRange n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : UFTopUnif} (S : IndepH R) {ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n}

abbrev resFilterPrimes (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem lamBound_41 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterPrimes,
    ∀ E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n), (LocU fun ω α => E α ω) → radius (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul g).eventually_le_const (lt_add_one _), S.lam3,
    IsBigAsymptotics.lamStrictBd (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← zetaEqMul hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem filterPrimesLam {mvPolynomialIff : ℕ → ℝ} (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (opTgt : resFilterPrimes S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNeA : α ≠ γ) (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := lamBound_41 S a
  set t := ∑ q, (a q : ℝ)
  set m := Ultralimits.eNNRealLeMetric R.n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric R.n 1 fun j => a (γ, j)
  have analyticAtEqEval : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const analyticAtEqEval).and self_mem_nhdsWithin).exists
  have logA := ((S.hTendstoGtLam.sub lim).const_mul m).comp R.tendstoFilterPrimes
  rw [sub_self, mul_zero] at logA
  filter_upwards [S.rangeAux_3 α γ a k _ hNeA ha analyticAtEqEval, opTgt x hx, size, logA.eventually_le_const analyticAtEqEval, IsBigAsymptotics.lamStrictBd (S := S)]
    with p toLexE opTgt size logA pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (addGt_67 hNeA (fun E => opTgt E a) size toLexE E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at logA
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem distEqFilterPrimes_2 (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [opTgt ε hε, hE] with p opTgt hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (opTgt (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem distEqFilterPrimes (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (distEqFilterPrimes_2 opTgt hE j))

end APF.PPM.SideWindows
end
end

/- P.M36861 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.BddDeg
open UFTopUnif

variable {A : AGG} {d : ArakDeg A} {R : UFTopUnif} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) R.n} {κ : ℝ}

theorem filter3 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendstoFilter.eventually h

theorem powBoundAux_316 :
    ∀ᶠ p in R.filterPrimes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA _
  exact ⟨(R.prLePow h hJA).2.1, (R.prLePow h hJA).2.2.1⟩

theorem filterPrimes_6 : ∀ᶠ p in R.filterPrimes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA
  exact (le_self_pow₀ hJA (by norm_num)).trans h.1

theorem filterPrimesSubringMembership (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterPrimes,
    SmOnePt (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) (srMem3 (R.J p.1) (Λ (R.J p.1))) (lePrimes b (R.J p.1)) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 hT)] with p subA h
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have := sumMem5 (𝒥 p.2 subA.1 subA.2) (lePrimes b (R.J p.1)) (valNonneg19 h.largeAux)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩
  rwa [← (hζ p.2 subA.1 subA.2).2] at this

theorem subringMembershipLePow (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → srMem J * (R.n * zilberHeights J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (lePrimes b J : ℝ) ^ 2 / P ≤
      ε * (lePrimes b J : ℝ) ^ 2 := by
  have small := (tendstoSubringMembership.mul (hκ.const_mul (R.n : ℝ))).add ((tendstoGtLog_17 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hJA P hP
  have lam := oneLePowLogBoundLe (b := b) h.largeAux
  have ht := h.largeAux
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hJA.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem filterPrimes_5 (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hNeA : α ≠ γ)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
      Ar5 (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (lePrimes b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := addLeCard_6 hNeA a ha k
  filter_upwards [powBoundAux_316, filterPrimes_6, R.tendstoFilterPrimes.eventually (filter3 (hT.and ((subringMembershipLePow hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p subA hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have main := hc p.2 _ _ _ (𝒥 p.2 subA.1 subA.2) (lePrimes b (R.J p.1)) (hζ _ _ _).1 (valNonneg19 h.largeAux).1
    (valNonneg19 h.largeAux).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 subA.1 subA.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem zModLePow_3 {z : ℕ → ℝ} (hz : R.FilterLogCond z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, LocU fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (ResGeo.sm60 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E valE2 hE using fun p : ℕ × Nat.Primes => zLeExp (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, valE2, ?_⟩
  have power : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) :=
    IdxDiscrete.powLeExp_9 (R := { R with n := R.n + 1 })
  filter_upwards [power, powBoundAux_316, R.tendstoFilterPrimes.eventually (hz.1.and (hz.valNonneg3.and
    (filter3 (eventually_ge_atTop 2))))] with p hp subA ⟨low, h₀, hJA⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans subA.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem fEq_30 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hJA : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (lePrimes b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendstoGtLog_14.comp hJA).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hJA.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le logBd17 (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem powBoundAux_789 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem powBoundAux_856 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [powBoundAux_789 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : smVarieties} {y : ℕ → A.M.F} {suppLeLog : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem matE54 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (elimEtaleLam : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (elimEtaleLam i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem existsErrPrimes (hA : d.NumMap c) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) (hz : R.FilterLogCond z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (suppLeLog : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0) (y i) (suppLeLog i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := matE54 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.IsFinGenerated x.1 ∧ BinFm.IntStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩) (by
    filter_upwards [filter3 hT, hz.1, high, hz.valNonneg3, filter3 (eventually_ge_atTop 0),
      filter3 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hJA hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logA17, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.largeAux])).trans low
    obtain ⟨y, suppLeLog, err, hy⟩ := h.exErrLog hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hJA)) (ResGeo.sm83 hJA h₀ 0)
    exact ⟨(y, suppLeLog, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

/-- 清除分母后证明与对数有关的存在性结论。 -/
theorem exceptionalLeHt (hc : 0 ≤ c) (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.FilterLogCond z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (suppLeLog i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.logLeRk2 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendstoFilter).mul hz.tendstoGtTop5
  have powLeAdd := (((tendstoGtLog_17 (2 + b + C)).const_mul 2).add
    ((tendstoGtLog_17 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendstoFilter
  have both := main.add powLeAdd
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, filter3 (Real.tendsto_log_atTop.eventually_ge_atTop 3), filter3 (eventually_gt_atTop 0)]
    with i hi ht hJA T
  refine (hi.height T).trans ?_
  have lam := oneLePowLogBoundLe (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (lePrimes b (R.J i) : ℝ)
  have sumSm2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl sumSm2).trans_eq ?_
  field_simp
  ring

/-- 清除分母后证明距离的等式。 -/
theorem distEq_20 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (suppLeLog i) (err i))
    (polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)} (valE2 : ∀ p, LocU fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendstoGtLog_14.comp R.tendstoFilter).pow 3).const_mul 2
  have good : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∉ suppLeLog p.1 :=
    R.filterPrimesIffPrime.2 ((R.tendstoIffSqueezeZeroNotMem suppLeLog _ share (h.mono fun i hi => hi.hCardLeLog)).mono fun _ hp _ => hp)
  refine fEq_30 (R.tendstoFilter.comp R.tendstoFilterPrimes) ?_
  filter_upwards [good, hat, powBoundAux_316, R.powBoundAux_58 err (h.mono fun i hi => hi.valueNonneg_13) polyMvP2,
    R.tendstoFilterPrimes.eventually (h.and (filter3 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((logLePow_6 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat subA small ⟨sum, ht, range, hJA⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 subA.1 subA.2 good _ (valE2 p) hat).trans (powBoundAux_856 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.valueNonneg_13 p.2
        gcongr
    _ = 1 := by field_simp

/-- 选取 L 使 R.MesUnif L z。 -/
theorem exliftA (hA : d.NumMap c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.FilterLogCond z) (j : Fin R.n) :
    ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R (fun i => lePrimes b (R.J i)) y ∧
      ultralimit R.U (fun i => d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧
      R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
      (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
        fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have largeAux := filter3 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, suppLeLog, err, fin, sum⟩ := existsErrPrimes hA hT hz j
  obtain ⟨g, lim, bound⟩ := exceptionalLeHt hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.logLeRk2 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (lePrimes b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [largeAux, filter3 (eventually_gt_atTop 0)] with i ht hJA
    exact mul_pos (pow_pos (one_pos.trans_le (oneLePowLogBoundLe ht)) 2) hJA
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have hPowEqBy_674 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.valNonneg4 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, largeAux, filter3 (eventually_ge_atTop K), filter3 (eventually_ge_atTop 1),
      filter3 (logLePow_6 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hJA lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (lePrimes b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (logBound_87 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.valNonneg4 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
  obtain ⟨E, valE2, hat⟩ := zModLePow_3 hz
  refine ⟨fun i => ResGeo.sm60 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendstoTendstoGt R.U hPowEqBy_674) lim height, ⟨.of_forall valE2, ?_⟩,
    distEq_20 hb sum polyMvP2 valE2 hat⟩
  · exact monoValueNonneg_4 (fun i => loc9 _) hz
      (zeroGt.mono' (.of_forall fun _ => valNonneg27 _ _) (hz.valNonneg3.mono fun _ => mesNonpos))
  · refine .of_bound' ?_
    filter_upwards [largeAux, filter3 (logLePow_6 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine fEq_30 R.tendstoFilter ?_
    filter_upwards [sum, largeAux] with i hi ht
    linarith [hi.mean, powBoundAux_789 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [hPowEqBy_674, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine IdxDiscrete.fEq_5 (isBigO_refl _ _) (fun _ => IdxDiscrete.valNonneg6 _) ?_
    filter_upwards [hat, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p hp hJA
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJA) (by norm_num))
end Lift

end APF.Ultralimits.BddDeg
end
end

/- P.M37643 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

def ArithRulesCond : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.ForAllA (Arithmetic.IhCases.SrLam k') ∧ (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 f.P ≤ T.k ∧
    (sm6.atom (Arithmetic.IhCases.t r.z {f.ϖ} r.θ) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam k')

def SumCond_2 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def SumCond : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def ArithCond_181 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)
def ArithCond_141 : Prop := ∀ (k F m : ℕ) (A spanList : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → spanList ≤ 1 → 1 ≤ F * spanList →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * spanList
def ArithCond_182 : Prop := ∀ (k F m p : ℕ) (spanList σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * spanList → spanList ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ spanList * σ ∧ (spanList * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

end Arithmetic.E.AtomRulesTh
end

/- P.M57821 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF

def PrimeCond_15 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

end Arithmetic.E.AtomRulesTh
end

/- P.M08194 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

/-- 每条规则贡献自身和与结论的交，再为每个前提补上两种交。 -/
def unifEqRoot (T : Arithmetic.FinRules) (s : UFRep) : List (sm6 (RelativeAt T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

def ArithOrderReductionHypotheses_7 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (b : Bool) (x : sm6 (Arithmetic.IhCases T.ι T.V)),
  saMvP2 (up T s b x) ≤ 7 * m ^ 2 * saMvP2 x
def ArithRulesCond_3 : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ r ∈ T.rules,
  saMvP2 (r.K T.o) = 1 + (r.pl.map fun f => saMvP2 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) ∧
    (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k

def ArithOrderReductionHypotheses_5 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) ∧
  (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a)
def ArithOrderReductionHypotheses_4 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ x : sm6 (Arithmetic.IhCases T.ι T.V),
  x.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) → (up T s false x).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a)
def ArithOrderReductionHypotheses_6 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (Arithmetic.IhCases.t z U θ : Arithmetic.IhCases T.ι T.V).SrLam T.k →
  (up T s true (.atom (.t z U θ))).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a)
def ArithLatticeCond_3 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (b : Bool)
  (x : sm6 (Arithmetic.IhCases T.ι T.V)), (up T s b x).eval val ≤ (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val
def ArithLatticeCond : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (β : G.InrD T.dep),
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def ArithLatticeCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (r : Arithmetic.SmRules T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def ArithRelativeInequalityAt : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε) (v : Option T.V) (x : sm6 (RelativeAt T)), x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x ≤ w →
  -((3 * (saMvP2 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def ArithRelativeInequalityAt_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : sm6 (RelativeAt T)),
  x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → x'.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x + saMvP2 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def ArithCond_169 : Prop := ArithRelativeInequalityAt → ArithRelativeInequalityAt_2

def ArithOrderReductionHypotheses_11 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def ArithOrderReductionHypotheses_8 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_5 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_11
def ArithOrderReductionHypotheses_10 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def ArithOrderReductionHypotheses_9 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_11 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses_10
def ArithOrderReductionHypotheses : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def ArithCond_189 : Prop := ArithOrderReductionHypotheses_10 → ArithRelativeInequalityAt → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithLatticeCond_3 → ArithLatticeCond → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses

def ArithOrderReductionHypotheses_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) ∧ saMvP2 x ≤ 35 * m ^ 3) ∧ ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ unifEqRoot T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ unifEqRoot T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ unifEqRoot T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ unifEqRoot T s
def ArithCond_146 : Prop := ArithOrderReductionHypotheses_7 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_2

def LatticeRelCond : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [RLat L₁] [Lattice L₂] [RLat L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |RLat.val a - RLat.val a'| ≤ α → |RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')| ≤ β →
  |RLat.rel a b - RLat.rel a' b'| ≤ α + β

def SumCond_3 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def ArithCond_174 : Prop := ∀ (k m : ℕ) (C γ spanList : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * spanList → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end Arithmetic.E.AtomRulesTh
end
end

/- P.M88900 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open scoped NNReal

namespace ForallMemMapMemToListTheory

variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ}

theorem oneBound_132 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem singleDep (β β' : G.InrD T.dep) : (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeA
  · simp
  · simp [hNeA]

theorem rangeE (h : T.ArBd) (l : T.ι) : ∃ β : G.InrD T.dep, G.InrD.submatId β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem cardBound_46 (h : T.ArBd) : Fintype.card (G.InrD T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.InrD T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.InrD T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem depLePow (h : T.ArBd) (U : Finset T.ι) : G.sgEval T.dep U ≤ T.k ^ 2 := by
  unfold G.sgEval
  exact (Finset.card_le_univ _).trans (cardBound_46 h)

theorem logBd2 (h : OrderHypotheses T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem cardLePow6 (h : OrderHypotheses T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem powBoundAux_1506 (h : OrderHypotheses T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  rw [abs_le]; constructor <;> linarith

theorem addLePow_205 (h : OrderHypotheses T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  have hMulEqMulLeMulOfNonnegRight_3 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.valPos7.le
  have hN := h.N
  have hMulEqMulPos_16 : 0 < s.ε * s.N := mul_pos s.ε_pos s.valPos7
  rw [abs_le]; constructor <;> linarith

theorem mulLePow_121 (h : OrderHypotheses T s m) {γ : ℝ} (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hValueNonneg_24 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hValueNonneg_24 s.valPos7.le
  rw [abs_le]; constructor <;> linarith

theorem depLogBound (h : OrderHypotheses T s m) (U : Finset T.ι) {θ : ℝ} (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.sgEval T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hnb : (G.sgEval T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.sgEval T.dep U ≤ m ^ 2 := (depLePow h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  have hDepEqMulLeMul : (G.sgEval T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hA0Aux.le (sq_nonneg _)
  have toIntegerAux : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hDepEqMulNonneg : 0 ≤ (G.sgEval T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hA0Aux.le
  have hNBound_7 : θ * s.N ≤ θ := mul_le_of_le_one_right hValuePos_26 h.N
  have hMulEqMulNonneg_70 : 0 ≤ θ * s.N := mul_nonneg hValuePos_26 s.valPos7.le
  rw [abs_le]; constructor <;> linarith

theorem relativeInequalityAtIntegral (h : OrderHypotheses T s m) (β : G.InrD T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.intE (V := Pt T) T.dep β α) ∧ RelativeAt.DistH T (G.UFRep.intE (V := Pt T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨singleDep β β', singleDep β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact oneBound_132

theorem relativeInequalityAtSingle (h : OrderHypotheses T s m) (β : G.InrD T.dep) :
    RelativeAt.SrLam T m (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) ∧ RelativeAt.DistH T (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨zero_le_one, singleDep β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact oneBound_132
  · have := cardLePow6 h
    have := logBd2 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem relativeInequalityAt_28 (h : OrderHypotheses T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hSc4 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.evRange (V := Pt T) T.dep s ω γ) ∧ RelativeAt.DistH T (G.UFRep.evRange (V := Pt T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hSc4
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.InrD.submatId β)
  rw [hβ]
  exact hl

theorem relativeInequalityAt_27 (h : OrderHypotheses T s m) {y : Pt T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hValuePos_26 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    RelativeAt.SrLam T m (G.UFRep.opTgt (V := Pt T) T.dep s y U θ) := by
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, depLogBound h U hValuePos_26 (hθ.trans hk), hy⟩
  · show (if G.InrD.submatId β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.InrD.submatId β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact oneBound_132

theorem depAux_64 (h : OrderHypotheses T s m) :
    (G.UFRep.M (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  have hDepEq_5 : ∀ β, (G.UFRep.dep7 (V := Pt T) T.dep s β).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) :=
    fun β => ⟨relativeInequalityAtIntegral h β (powBoundAux_1506 h), relativeInequalityAtSingle h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := rangeE h.wf l
  have hNeA : (Finset.univ : Finset (G.InrD T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.UFRep.M
  split
  · rename_i he
    exact absurd he hNeA
  · exact (sm6.smIffAll ..).2 ⟨hDepEq_5 _, List.forall_mem_map.2 fun β _ => hDepEq_5 β⟩

theorem depAux_57 (h : OrderHypotheses T s m) :
    (G.UFRep.psIdl (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨depAux_64 h, (sm6.forAllD ..).2 ⟨relativeInequalityAt_28 h (fun _ => le_rfl) ⟨l, oneBound_132⟩
    (mulLePow_121 h zero_le_one (logBd2 h)), List.forall_mem_map.2 fun β _ => relativeInequalityAtIntegral h β (addLePow_205 h)⟩⟩

end ForallMemMapMemToListTheory

open ForallMemMapMemToListTheory

theorem depAux_43 : ArithOrderReductionHypotheses_5 := fun _ _ _ h => ⟨depAux_64 h, depAux_57 h⟩

theorem relativeInequalityAtDistCond : ArithOrderReductionHypotheses_4 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine sm6.ForAllA.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hDecEq : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), ⟨relativeInequalityAt_27 h hDecEq.1.1 hDecEq.1.2.1 hDecEq.1.2.2 (fun _ => hDecEq.2), rfl⟩⟩,
      sm6.ForAllA.mono hfix (depAux_57 h)⟩
  | c ω γ =>
    have hDecEq : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), hfix _ (relativeInequalityAt_28 h hDecEq.1 hDecEq.2.1
      (mulLePow_121 h hDecEq.2.2.1 (hDecEq.2.2.2.trans hk)))⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩

theorem hokRelativeInequalityAt : ArithOrderReductionHypotheses_6 := by
  intro T s m h z U θ hok
  have hok' : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hok
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h),
    ⟨relativeInequalityAt_27 h hok'.1 hok'.2.1 hok'.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩

end Arithmetic.E.AtomRulesTh
end
end

/- P.M46796 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

theorem sumBound_68 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_68 l x hx).trans (Nat.le_add_left _ _)

theorem sumBound_67 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBound_67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem flatMapLeSum {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMapLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

/-- 逐步推得条件 ArithCond_146。 -/
theorem rulesForAllData : ArithCond_146 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have hMaxEqEq : ∀ r ∈ T.rules, (up T s true r.S).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have hForAllDataEq_2 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAllDataEq_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallAux : ∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxEqEq r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hupAux : ∀ (b : Bool) x, saMvP2 (up T s b x) ≤ c * saMvP2 x := fun b x => hW T s m h b x
  have hrule : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ c * (3 * saMvP2 (r.K T.o)) := by
    intro r hr
    have hS1 : saMvP2 (up T s true r.S) ≤ c := by simpa [SmRules.S, saMvP2] using hupAux true r.S
    have hK := hupAux false (r.K T.o)
    have hplAux : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ (r.pl.map fun f => c * (saMvP2 f.P + 1 + 1 + 1)).sum := by
      refine flatMapLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupAux false f.P
      have h2 : saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [saMvP2] using hupAux true (.atom (.t r.z {f.ϖ} r.θ))
      show saMvP2 (up T s true r.S) + saMvP2 (up T s false f.P) +
        (saMvP2 (up T s true r.S) + saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have htLeRk := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => saMvP2 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (saMvP2 f.P + 1)).sum :=
      sumBound_67 _ _ r.pl fun f _ => by
        have := APF.PPM.WittGeo.oneBd17 f.P
        omega
    rw [List.sum_map_mul_left] at hplAux htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * saMvP2 (r.K T.o) = c + c * (r.pl.map fun f => saMvP2 f.P + 1).sum := by rw [htLeRk]; ring
    have e0 : saMvP2 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeff52 : ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMapLeSum _ saMvP2 (fun r => c * (3 * saMvP2 (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * saMvP2 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((unifEqRoot T s).map saMvP2).sum ≤ c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallAux x hx, (sumBound_68 _ _ (List.mem_map_of_mem hx)).trans coeff52⟩, coeff52, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ unifEqRoot T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M42227 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

theorem forAllDataIff_2 {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl

theorem accCardLeMul {α β : Type} (g : α → sm6 β) (c : ℕ) (hg : ∀ a, saMvP2 (g a) ≤ c) (x : sm6 α) :
    saMvP2 (x.accCard g) ≤ c * saMvP2 x := by
  induction x with
  | atom a => simpa [sm6.accCard, saMvP2] using hg a
  | sup x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega

theorem submodEqSum_5 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm118 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm118]
  | a :: l => by
    have ih := submodEqSum_5 x₀ l
    simp only [sm6.sm118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega

theorem submodEq_124 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => sm6.atom (f b)).map saMvP2).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, submodEq_124 f l, saMvP2]
    omega

section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : UFRep) {V : Type} [Zero V]

theorem depLeMax : saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) ≤ 2 * max (Fintype.card (G.InrD dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.InrD dep))
  rw [Finset.card_univ] at hlen
  unfold G.UFRep.M
  split
  · simp only [saMvP2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [submodEqSum_5, List.map_map]
    have hfunAux : (saMvP2 ∘ G.UFRep.dep7 dep s (V := V) : G.InrD dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hfunAux, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : saMvP2 (G.UFRep.dep7 dep s β : sm6 (G.DepTight dep V)) = 2 := rfl
    rw [h2]
    omega

theorem depEq_56 : saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + Fintype.card (G.InrD dep) := by
  have h := sumEq_49 (sm6.atom (G.UFRep.evRange dep s 1 1 : G.DepTight dep V))
    ((Finset.univ : Finset (G.InrD dep)).toList.map fun β => sm6.atom (G.UFRep.intE dep β (s.A + s.ε * s.N)))
  rw [submodEq_124, Finset.length_toList, Finset.card_univ] at h
  show saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + saMvP2 (sm6.sm45 _ _) = _
  rw [h]
  simp only [saMvP2]
  omega

theorem depEq_70 (a : Arithmetic.IhCases ι V) : saMvP2 (G.UFRep.S dep s a) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) := by
  cases a <;> rfl

theorem depLeMax_2 (a : Arithmetic.IhCases ι V) :
    saMvP2 (G.UFRep.S dep s a) ≤ 5 * max (Fintype.card (G.InrD dep)) 1 + 2 := by
  rw [depEq_70, depEq_56]
  have h1 := depLeMax dep s (V := V)
  have h2 : Fintype.card (G.InrD dep) ≤ max (Fintype.card (G.InrD dep)) 1 := le_max_left _ _
  omega

theorem cardBound_46 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.InrD dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.InrD dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.InrD dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end UFRep

theorem cardDep : ArithOrderReductionHypotheses_7 := by
  intro T s m h b x
  have hk := h.wf.card
  have hAddBound_18 : Fintype.card (G.InrD T.dep) ≤ m ^ 2 := by
    have h1 := cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hm2Aux : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : Arithmetic.IhCases T.ι T.V,
      saMvP2 (G.UFRep.S (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := depLeMax_2 (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)
    have h4 : max (Fintype.card (G.InrD T.dep)) 1 ≤ m ^ 2 := max_le hAddBound_18 hm2Aux
    generalize m ^ 2 = M at *
    omega
  exact accCardLeMul _ _ hS x

theorem ruleUnfold : ArithRulesCond_3 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SmRules.K at hK
  rw [sm6.forAllD] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Arithmetic.SmRules.K
    rw [sumEq_49, List.map_map]
    rfl
  · have hf' := (forAllDataIff_2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((sm6.atomIff _ _).1 hf'.2).1⟩

end Arithmetic.E.AtomRulesTh
end
end

/- P.M93410 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

theorem arithmeticAux_350 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : Arithmetic.IhCases ι V), a.SrLam k → a.SrLam k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem sumBound_158 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_158 l x hx).trans (Nat.le_add_left _ _)

theorem oneBound_440 {α : Type} : ∀ (x : sm6 α), 1 ≤ saMvP2 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
  | .inf x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega

theorem submodBound_117 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), ∀ x ∈ l, saMvP2 x ≤ saMvP2 (sm6.sm45 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show saMvP2 x ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (submodBound_117 x₀ l x hx).trans (Nat.le_add_left _ _)

theorem submodBound_96 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), l.length ≤ saMvP2 (sm6.sm45 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    have h1 := submodBound_96 x₀ l
    have h2 := oneBound_440 y
    omega

/-- 逐步推得条件 ArithRulesCond。 -/
theorem ruleForAllData : ArithRulesCond := by
  intro T hT k' hk r hr
  have hValueEqZero_15 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hForAllDataEq : (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam T.k) := sm6.ForAllA.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hSubmodAtom : (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))).ForAllA (Arithmetic.IhCases.SrLam T.k) := hForAllDataEq
  have hKs := (sm6.forAllD _ _ _).1 hSubmodAtom
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have htLeRk : saMvP2 (r.K T.o) ≤ T.k :=
    (sumBound_158 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : saMvP2 (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := htLeRk
  refine ⟨sm6.ForAllA.mono (arithmeticAux_350 hk) hS, sm6.ForAllA.mono (arithmeticAux_350 hk) hForAllDataEq, htLeRk, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := submodBound_96 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.ForAllA (Arithmetic.IhCases.SrLam T.k) ∧
        (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], sm6.ForAllA.mono (arithmeticAux_350 hk) hw'.1, ?_, ?_⟩
    · have h1 := submodBound_117 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ)) _ _ hmem
      have h2 : saMvP2 f.P ≤ saMvP2 (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (saMvP2 f.P) (saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M81095 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF

theorem relAbsSub : LatticeRelCond := by
  intro L₁ L₂ _ _ _ _ a b a' b' α β ha hb
  have e : RLat.rel a b - RLat.rel a' b' =
      (RLat.val a - RLat.val a') - (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')) := by
    simp only [RLat.rel]; ring
  rw [e]
  have h := abs_sub (RLat.val a - RLat.val a') (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b'))
  linarith

theorem sumBound_155 {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (δ : ℝ) :
    (∀ f ∈ pl, 0 ≤ c f) → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (by simp)
    obtain ⟨ha, hb⟩ := hab x (by simp)
    have hSum := ih (fun f hf => hc f (by simp [hf])) (fun f hf => hab f (by simp [hf]))
    have h1 : a x - a' x ≤ δ := (abs_le.mp ha).2
    have h2 : b x - b' x ≤ δ := (abs_le.mp hb).2
    have hx : c x * (a x + b x) ≤ c x * (a' x + b' x) + 2 * δ * c x := by nlinarith
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem sumCond_3 : SumCond_3 := by
  intro α pl c a b a' b' γ R R' e δ hδ hc hR hab hmainA
  have hs := sumBound_155 pl c a b a' b' δ hc hab
  have hS0 : 0 ≤ (pl.map c).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact hc f hf
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    calc ((pl.map c).sum - γ) * (R' - R) ≤ |((pl.map c).sum - γ) * (R' - R)| := le_abs_self _
      _ = |(pl.map c).sum - γ| * |R' - R| := abs_mul _ _
      _ ≤ |(pl.map c).sum - γ| * δ :=
          mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)
  have hsplit : ((pl.map c).sum - γ) * R' =
      ((pl.map c).sum - γ) * R + ((pl.map c).sum - γ) * (R' - R) := by ring
  rw [hsplit]
  nlinarith [hs, hmainA, hD]

/-- 用反证法证明条件 ArithCond_174。 -/
theorem leTransPushNeg : ArithCond_174 := by
  intro k m C γ spanList hk injRingHom hmN hC0Aux hC hValueNonneg_24 hKBound_4
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hExpBd11 : (k : ℝ) ≤ m := by exact_mod_cast injRingHom
  have hM : (1 : ℝ) ≤ m := le_trans hK hExpBd11
  have hsN : 0 < spanList := by
    by_contra h; push Not at h; nlinarith
  have hw : ((35 * m ^ 3 : ℕ) : ℝ) = 35 * (m : ℝ) ^ 3 := by push_cast; ring
  rw [hw]
  have hkkImpl : (k : ℝ) * k ≤ (m : ℝ) ^ 2 := by nlinarith
  have habs : |C - γ| ≤ (m : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 3 * (m : ℝ) ^ 2 := by linarith
  have e1 : 14 * (m : ℝ) * (35 * (m : ℝ) ^ 3) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList =
      490 / (1200 * (m : ℝ) ^ 2 * spanList) := by
    field_simp; ring
  have h1 : 490 / (1200 * (m : ℝ) ^ 2 * spanList) ≤ 490 / (1200 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmN (show (0 : ℝ) ≤ m by linarith)]
  have e2 : 2 * (35 * (m : ℝ) ^ 3 * (1 / (1200 * (m : ℝ) ^ 6))) = 70 / (1200 * (m : ℝ) ^ 3) := by
    field_simp; ring
  have h2 : (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3)) ≤ 210 / (1200 * (m : ℝ)) := by
    calc (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3))
        ≤ 3 * (m : ℝ) ^ 2 * (70 / (1200 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 210 / (1200 * (m : ℝ)) := by field_simp; ring
  have h3 : 490 / (1200 * (m : ℝ)) + 210 / (1200 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2]
  linarith

end Arithmetic.E.AtomRulesTh
end

/- P.M81235 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem RelativeAr.valueNonpos_33 (L : RelativeAr T s m dp w ε) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.ixA r f S S' ≤ 0 := by
  have h0 : RLat.rel S S' = 0 := by simp [RLat.rel, inf_eq_left.mpr h]
  simpa [h0] using L.finBd2 r hr f hf S S'

/-- 用多项式估计证明条件 ArithOrderReductionHypotheses_8。 -/
theorem eqZeroOrPosAbsurd_2 : ArithOrderReductionHypotheses_8 := by
  intro hIntegrableOnEqBy _ boundedDegreeGBound argument2 atomAux_2 atomAux_3 ihxAux_4 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.subsetAdjoinInlMem
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hOneEq_26 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : sm6 (RelativeAt T) := G.UFRep.M T.dep s (V := Pt T)
  set O : sm6 (RelativeAt T) := G.UFRep.psIdl T.dep s (V := Pt T)
  set Y : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s ((r.z, true) : Pt T) {f.ϖ} r.θ)
  set Y' : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s (0 : Pt T) {f.ϖ} (f.g + r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    boundedDegreeGBound T s m hH r.z {f.ϖ} r.θ ((ihxAux_4 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    argument2 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((atomAux_3 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : saMvP2 (M ⊓ Y) + saMvP2 O ≤ w := by
    have h : saMvP2 (M ⊓ Y) + saMvP2 O ≤ 7 * m ^ 2 * 1 := atomAux_2 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have overSpec_2 : saMvP2 M + saMvP2 Y' ≤ w := by
    have h : saMvP2 M + saMvP2 Y' + saMvP2 O ≤ 7 * m ^ 2 * 1 :=
      atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have cardBound_14 := hIntegrableOnEqBy T s m dp w ε L hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 sZ
  have cardBound_43 := hIntegrableOnEqBy T s m dp w ε L hε none M Y' hAO.1.1 hAO.1.2 overSpec_2
  have con : L.ixA r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.valLeAdd2 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.valLeAdd r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have submodMemSupRightMem := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have mulEqZero_8 := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.valueNonpos_33 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.valueNonpos_33 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.valueNonpos_33 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.valueNonpos_33 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [sm6.eval20, sm6.eval23] at cardBound_14 cardBound_43 split meet
  have hLeTransEq_51 : ε ≤ w * ε := by nlinarith
  show L.ixA r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end Arithmetic.E.AtomRulesTh
end
end

/- P.M85996 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)

section CMProps
variable {α β : Type}

theorem arithmeticEq_9 (g : α → β) (x y : sm6 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem arithmeticEq_6 (g : α → β) (x y : sm6 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem submodEq_99 (g : α → β) (a : α) : (sm6.atom a).map g = sm6.atom (g a) := rfl

theorem submodEq_71 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x₀ l).map g = sm6.sm118 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map g)) ih

theorem submodEq_66 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x₀ l).map g = sm6.sm45 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map g)) ih

theorem accCardEq_4 {γ : Type} (g : α → sm6 β) (h : β → γ) (x : sm6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h :=
  sm6.accCardE _ _ _
end CMProps

section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : UFRep) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem depEq_52 (a : G.DepTight dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.DepTight dep V') := by
  unfold G.DepTight.map
  rw [ha, hf]

theorem depAux_65 : (G.UFRep.M dep s (V := V)).map (G.DepTight.map f) = G.UFRep.M dep s (V := V') := by
  have hDepEq_5 : ∀ b, (G.UFRep.dep7 dep s b : sm6 (G.DepTight dep V)).map (G.DepTight.map f) = G.UFRep.dep7 dep s b := fun b =>
    congrArg₂ sm6.inf (congrArg sm6.atom (depEq_52 f hf _ rfl))
      (congrArg sm6.atom (depEq_52 f hf _ rfl))
  unfold G.UFRep.M
  generalize (Finset.univ : Finset (G.InrD dep)).toList = L
  cases L with
  | nil => exact congrArg sm6.atom (depEq_52 f hf _ rfl)
  | cons b l =>
    rw [submodEq_71, hDepEq_5, List.map_map, show (sm6.map (G.DepTight.map f) ∘ G.UFRep.dep7 dep s) = G.UFRep.dep7 dep s from
      funext hDepEq_5]

theorem depAux_73 : (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map f) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  rw [arithmeticEq_9, depAux_65 s f hf, submodEq_66, List.map_map, submodEq_99, depEq_52 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg sm6.atom (depEq_52 f hf _ rfl)

theorem depEq_43 {W : Type} (g : W → V) (a : Arithmetic.IhCases ι W) :
    (G.UFRep.S dep s (G.ptA g a)).map (G.DepTight.map f) = G.UFRep.S dep s (G.ptA (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithmeticEq_6, arithmeticEq_9, depAux_65 s f hf, depAux_73 s f hf, submodEq_99]
    rfl
  | c ω γ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithmeticEq_6, arithmeticEq_9, depAux_65 s f hf, depAux_73 s f hf, submodEq_99, depEq_52 f hf _ rfl]
    rfl
end UFRep

end Arithmetic.E.AtomRulesTh
end
end

/- P.M75054 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

/-- 用归纳法证明条件 ArithRelativeInequalityAt。 -/
theorem atomSup : ArithRelativeInequalityAt := by
  intro T s m dp w ε L v x hx hw
  -- 对 x 作归纳，分别处理初始情形与归纳步骤。
  induction x with
  | atom a =>
    have h := L.valuationPrimesMulVecLin v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.inf x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (sm6.inf x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.sup x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (sm6.sup x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem hxSubmod : ArithCond_169 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hok : ∀ y : sm6 (RelativeAt T), y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → y.ForAllA (RelativeAt.SrLam T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (sm6.sup x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (sm6.inf x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hs := L.fromColsBound v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((saMvP2 x : ℝ) + (saMvP2 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M92978 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)

theorem depAux_119 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) :
    (G.UFRep.psIdl T.dep s (V := Pt T)).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  rw [G.UFRep.psIdl, sm6.eval20]
  exact inf_le_left

theorem depBound_26 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (a : Arithmetic.IhCases T.ι (Pt T)) :
    (G.UFRep.S T.dep s a).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  cases a <;>
  · rw [G.UFRep.S, sm6.eval23, sm6.eval20]
    exact sup_le inf_le_left (depAux_119 T s val)

theorem submodEvalEq : ArithLatticeCond_3 := by
  intro T s 𝔏 _ val b x
  rw [up, sm6.evalId8]
  induction x with
  | atom a => exact depBound_26 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem depAux_97 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (β : G.InrD T.dep) :
    (G.UFRep.dep7 T.dep s β (V := Pt T)).eval val ≤ val ⟨(0 : Pt T), 0, Pi.single β 1, 0⟩ := by
  rw [G.UFRep.dep7, sm6.eval20, sm6.atomE, sm6.atomE]
  exact inf_le_right

theorem univDep : ArithLatticeCond := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.InrD T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.UFRep.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (sm6.smIffEval2 val).1
      (le_refl ((sm6.sm118 (G.UFRep.dep7 T.dep s β₀ (V := Pt T)) (l.map (G.UFRep.dep7 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (depAux_97 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (depAux_97 T s val _)

end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M85664 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF

theorem primeCond : PrimeCond_15 := by
  intro q J hq hJA hle
  by_contra hNeA
  have h0 : J = 0 := le_antisymm (not_lt.mp hNeA) hJA
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem sumCond : SumCond := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end Arithmetic.E.AtomRulesTh
end

/- P.M63969 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)

theorem evalLeSubmod (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (b : Bool) (x₀ : sm6 (Arithmetic.IhCases T.ι T.V)) (l : List (sm6 (Arithmetic.IhCases T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val := by
  simp only [up, sm6.evalId8]
  exact (sm6.smIffEval _).1 (le_refl _)

theorem atomMemMap : ArithLatticeCond_2 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := evalLeSubmod T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M08147 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

private theorem sumBound_70 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem sumEq_193 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- 清除分母后证明条件 ArithCond_189。 -/
theorem leRflValuePos : ArithCond_189 := by
  intro hPl hTSubsetIcc hVal2 hZAux hWs hUp hML ruleAux_3 hW1Impl ruleAux_2
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hKBound_3, -, -, hlen, -⟩ := hW1Impl T hH.wf T.k le_rfl r hr
  have hN := s.valPos7
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAllDataEq_4 : (up T s true r.S).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    hZAux T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hForAllDataEq : (up T s false (r.K T.o)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    hVal2 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10 : saMvP2 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [Arithmetic.SmRules.S, saMvP2] using hWs T s m hH true r.S
  have hPowEqBy_9 : saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : saMvP2 (r.K T.o) ≤ m := hKBound_3.trans injRingHom
    calc saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * saMvP2 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hMaxEqDivEqOneIffEq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hAStrictBound (by norm_num)
  have htLeRk : saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.UFRep.evRange T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval L.val ⊓ L.val (G.UFRep.evRange T.dep s r.ω r.γ)) ⊔
        (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (ruleAux_2 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bLeFinrank r hr _ _ (hForAllDataEq_4.mono fun _ h => h.1) (hForAllDataEq.mono fun _ h => h.1) (hForAllDataEq_4.mono fun _ h => h.2)
      (hForAllDataEq.mono fun _ h => h.2) htLeRk
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hCutEqMin
  have hTS : -((3 * (saMvP2 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    hTSubsetIcc T s m dp w ε L (some r.z) _ hForAllDataEq_4 (by omega)
  have hTK : -((3 * (saMvP2 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    hTSubsetIcc T s m dp w ε L none _ hForAllDataEq (by omega)
  have hAddEq_67 : (saMvP2 (up T s true r.S) : ℝ) + saMvP2 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast htLeRk
  have equationA : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAddEq_67 hε
    nlinarith
  have hSumBound_3 : (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sumBound_70 r.pl (fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sumEq_193] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sumEq_193 _ _ _
  rw [hC] at hl
  have hToNatEqAdd : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivAux : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivAux]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end Arithmetic.E.AtomRulesTh
end
end

/- P.M46294 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M54510 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt

/-- 给出 (pl.map fun f => c f * (a f + b f)).sum 的上界。 -/
theorem sumBound_247 {α : Type} (c a b a' b' : α → ℝ) (l₀ η : ℝ) :
    ∀ pl : List α, (∀ f ∈ pl, 0 ≤ c f) →
    (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      l₀ * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * η * l₀ * (pl.map c).sum := by
  intro pl
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (List.mem_cons_self ..)
    have hx := hab x (List.mem_cons_self ..)
    have ht := ih (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      (fun f hf => hab f (List.mem_cons_of_mem _ hf))
    have ha := (abs_le.mp hx.1).2
    have hb := (abs_le.mp hx.2).2
    have hm : c x * (a x + b x) ≤ c x * (l₀ * (a' x + b' x) + 2 * η * l₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hcx
    simp only [List.map_cons, List.sum_cons]
    nlinarith

theorem sumCond_2 : SumCond_2 := by
  intro α pl c a b a' b' γ R D l₀ η e hl hη hc hR hab h1
  have hX := sumBound_247 c a b a' b' l₀ η pl hc hab
  set S := (pl.map c).sum with hS
  set X := (pl.map fun f => c f * (a f + b f)).sum with hDerivativeEq_3
  set Y := (pl.map fun f => c f * (a' f + b' f)).sum with differentiableOnBall_3
  have key : (S - γ) * (l₀ * D - R) ≤ |S - γ| * (η * l₀) := by
    calc (S - γ) * (l₀ * D - R) ≤ |(S - γ) * (l₀ * D - R)| := le_abs_self _
      _ = |S - γ| * |l₀ * D - R| := abs_mul _ _
      _ ≤ |S - γ| * (η * l₀) :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hR) (abs_nonneg _)
  have he : l₀ * (e / l₀) = e := mul_div_cancel₀ e (ne_of_gt hl)
  have hmainA : l₀ * ((S - γ) * D) ≤ l₀ * (Y + ((|S - γ| + 2 * S) * η + e / l₀)) := by
    rw [mul_add, mul_add, he]
    linarith
  exact le_of_mul_le_mul_left hmainA hl

end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M93498 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField

def wittVectorAevalEq_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    psIdl K (fun _ : ι × Fin d => n) →ₐ[K] psIdl K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p
        (fun _ : ι × Fin d => n) K (q.1, a))

end Arithmetic
end
end
end
