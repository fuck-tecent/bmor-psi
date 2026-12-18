import Conjectures.Goldbach.AlreadFourTerm.Higher.CoordinateProximities
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M54193 -/
/- DerivIdealSheafIteratePowLe · 通过迭代控制总次数和整系数绝对值之和，以几何级数估计累积损失。 -/
section
namespace Arithmetic.V.w618655.MatFld.w067918
open MvPolynomial Arithmetic.V.v801307 Arithmetic.V.v801307.w739217

section w843992

variable {G : ℕ → ℕ}

theorem w833966 (hG : ValH G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem w496146 (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (w833966 hG b).le) h b

theorem w016201 (hG : ValH G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (w833966 hG _))

theorem v119957 (hG : ValH G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (w496146 hG h b)

theorem w003428 (hG : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem addmem (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).1

theorem mulLeMax (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).2.1

theorem derivle (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).2.2

theorem v435866 (hG : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (w003428 hG hx hx).2.2

theorem v073861 (hG : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem w519721 (hG : ValH G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ jump G b :=
  w496146 hG (hi.trans (w016201 hG 99 b)) b

end w843992

section Norms

variable {σ τ : Type*}

def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w069857 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : w661807 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w069857 support_add,
    w069857 (Finset.subset_union_left (s₂ := Q.support)),
    w069857 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem w342055 (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, support_neg]

theorem w784284 (P Q : MvPolynomial σ ℤ) :
    w661807 (P - Q) ≤ w661807 P + w661807 Q := by
  rw [sub_eq_add_neg, ← w342055 Q]
  exact w983077 P (-Q)

theorem w396325 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) :=
  Finset.le_sum_of_subadditive w661807 (by simp [w661807]) w983077 s f

theorem w979642 (a : σ →₀ ℕ) (c : ℤ) : w661807 (monomial a c) ≤ c.natAbs := by
  classical
  rw [w069857 support_monomial_subset]
  simp [coeff_monomial]

theorem w102589 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    w661807 (monomial a c * Q) ≤ c.natAbs * w661807 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (w396325 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact w979642 _ _

theorem w366653 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (w396325 _ _).trans ((Finset.sum_le_sum fun a _ =>
    w102589 _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem w402108 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w661807 (rename f P) ≤ w661807 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w396325 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact w979642 _ _

theorem w736194 (i : σ) (m : ℕ) : w661807 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact w979642 _ _

theorem w233804 (i : σ) : w661807 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using w736194 i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem w595856 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (w931121 : a + E ≤ g)
    (hκ : κ ≤ g) (hmonAux : ∀ i, (mon i).degree = κ) (hden : BddDegA g den)
    (hnum : ∀ l, BddDegA g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    BddDegA (g + 1) (w824710 den num e u a E mon q) := by
  have hpowA : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have hDerivativeEq_3 : ∀ v, (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have hValuePos_32 : ∀ v, w661807 (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) ≤ 1 := w233804
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, BddDegA g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ v409706 α β μ) P).totalDegree ≤ g ∧
      w661807 (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ v409706 α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (w402108 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ v409706 α β μ, (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ).totalDegree = 1 ∧
      w661807 (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) ≤ 1 := fun v => ⟨hDerivativeEq_3 v, hValuePos_32 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [w824710]
    obtain ⟨d2, n2A⟩ := hrd (num l) (hnum l)
    obtain ⟨derivationRatFunc_2, casesZero⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (w784284 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
      omega
    · have h1 := (w366653 (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 casesZero)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨hAlgebraMapEqHd, w353704⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, n2A⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [w824710]
      refine ⟨(totalDegree_sub _ _).trans ?_, (w784284 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (w366653
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [w824710]
      refine ⟨(totalDegree_sub _ _).trans ?_, (w784284 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ v409706 α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ v409706 α β μ) E
        omega
      · have h1 := (w366653
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (w736194 _ a) (w736194 _ E))
        omega
  · simp only [w824710]
    set finsuppAntidiagIffDegree : MvPolynomial (γ ⊕ v409706 α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have w293545 : finsuppAntidiagIffDegree.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (hmonAux i).le
    have nm : w661807 finsuppAntidiagIffDegree ≤ 1 := (w402108 _ _).trans (w979642 _ _)
    set x₁ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := hDerivativeEq_3 _
    have e2 : x₂.totalDegree = 1 := hDerivativeEq_3 _
    have e3A : x₃.totalDegree = 1 := hDerivativeEq_3 _
    have e4 : x₄.totalDegree = 1 := hDerivativeEq_3 _
    have f1 : w661807 x₁ ≤ 1 := hValuePos_32 _
    have f2 : w661807 x₂ ≤ 1 := hValuePos_32 _
    have f3A : w661807 x₃ ≤ 1 := hValuePos_32 _
    have f4 : w661807 x₄ ≤ 1 := hValuePos_32 _
    refine ⟨(totalDegree_sub x₁ (x₂ * finsuppAntidiagIffDegree + x₃ * x₄)).trans ?_,
      (w784284 x₁ (x₂ * finsuppAntidiagIffDegree + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * finsuppAntidiagIffDegree) (x₃ * x₄)
      have := totalDegree_mul x₂ finsuppAntidiagIffDegree
      have := totalDegree_mul x₃ x₄
      omega
    · have := w983077 (x₂ * finsuppAntidiagIffDegree) (x₃ * x₄)
      have h1 := (w366653 x₂ finsuppAntidiagIffDegree).trans (Nat.mul_le_mul f2 nm)
      have h2 := (w366653 x₃ x₄).trans (Nat.mul_le_mul f3A f4)
      omega

end Relations

abbrev w209972 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem w657742 (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem w820749 (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have hWEqPoly : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have hgeom : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, hgeom]
        ring

end Arithmetic.V.w618655.MatFld.w067918
end

/- P.M82851 -/
/- MvPolynomial · 给双齐次化的分母、余因子和分子分别估计大小，证明代入所得关系与原关系等价。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open MvPolynomial Arithmetic.V.v801307
open Arithmetic.submoduleMatrix.w930355 (w526300 w748342 w856059 w289370 w187810 w423254)
open Fintype (card)

namespace w967222

def v812463 (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ LeadInlCarrier ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def w975327 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def w800166 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem w885883 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    w975327 s + w800166 s = s.sum fun _ n => n := by
  unfold w975327 w800166
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem w188148 {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ w975327 s * w ^ w800166 s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold w975327 w800166 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def v089293 {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (v812463 γ ι φ) (monomial s 1) * X (.inl none) ^ (K - w975327 s) *
    X (.inr (.inl none)) ^ (K - w800166 s)

theorem w285687 {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    w021680 c' x (v089293 φ K P) = (c' none * x (.inl none)) ^ K * w021680 c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [v089293, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := w885883 s
  have hs' := (le_totalDegree hs).trans hK
  have hfunAux : (Sum.elim c' x ∘ v812463 γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [v812463, hc, hx]
  have h1 : c' none ^ K = c' none ^ w975327 s * c' none ^ (K - w975327 s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ w800166 s * x (.inl none) ^ (K - w800166 s) := by
    rw [← pow_add]; congr 1; omega
  simp only [w021680, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, hfunAux, eval₂_monomial,
    w188148, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : BddDegA a P) : BddDegA b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w165102 {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA b P)
    (hK : b ≤ K) : BddDegA (2 * K) (v089293 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (w856059 _ _).trans ?_⟩
  · have hd := w885883 s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (v812463 γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - w975327 s)) (X (.inr (.inl none)) ^ (K - w800166 s) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (v812463 γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - w975327 s) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
      (rename (v812463 γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (v812463 γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have hBddDegreeEq : ∀ (v : Option γ ⊕ LeadInlCarrier ι φ) (k : ℕ), w526300 (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, w289370]
            rfl
          refine (w748342 _ _).trans ?_
          rw [hBddDegreeEq, mul_one]
          refine (w748342 _ _).trans ?_
          rw [hBddDegreeEq, mul_one]
          refine (w748342 _ _).trans ?_
          rw [C_apply, w289370, rename_monomial, w289370]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w721313 {σ : Type} (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = w526300 (X i : MvPolynomial σ ℤ) from rfl, X, w289370]; norm_num⟩

theorem w248387 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA a P) (hQ : BddDegA b Q) :
    BddDegA (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w266155 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA a P) (k : ℕ) :
    BddDegA (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w248387 ih hP

theorem w524220 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, BddDegA k (f i)) :
    BddDegA (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact w248387 (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem w418337 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, BddDegA k (f i)) :
    BddDegA (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (w856059 _ _).trans ?_⟩
  calc ∑ i ∈ s, w526300 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem w480969 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA a P) : BddDegA a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (w423254 P).le.trans hP.2⟩

theorem w815197 {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA a P) (hQ : BddDegA a Q) :
    BddDegA (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (w187810 _ _).trans ?_
  rw [w423254, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem w782305 {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : w596923 g q) (hy : BddDegA g y) : BddDegA ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := w418337 (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => w586498 (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (w248387 (hq.2 i) (w266155 hy i))
  rw [Finset.card_range] at h
  exact w586498 (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def w843812 (A K : ℕ) (w475032 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ (K + 1) *
    ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
      (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
      (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1))) *
      ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 2)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) ^ A * w730869 f)

def w859425 (e K : ℕ) (w475032 w284578 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (w260298 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) * w284578 * w475032 * (∏ f, w260298 f) *
    (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
    (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) * ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ K * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ e

def w757038 (A K : ℕ) (w475032 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (w603599 : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : v834387 ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  fun l => Option.elim l
    (((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ (K + 1) *
      ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
        (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
        (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1)))) *
      ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1))) *
          ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 2)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) ^ A * w730869 f -
        (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) *
          ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 3)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)) ^ A * w730869 f))
    fun w031677 => ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ (K + 1) *
      ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ A * (∏ f, w260298 f) *
        (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
        (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1))) *
        ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 2)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) ^ A * w730869 f) *
      ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 w031677.1 w031677.2.1)) * w603599 (w031677.1, w031677.2.2))

open Arithmetic.V.v801307.w966555 Classical in
theorem w494999 (𝒜 : v748001 γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (w475032 w284578 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (w260298 w730869 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (w603599 : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        w021680 c' x w475032 = (c' none * x (.inl none)) ^ K * w021680 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        w021680 c' x w284578 = (c' none * x (.inl none)) ^ K * w021680 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, w021680 c' x (w260298 f) = (c' none * x (.inl none)) ^ K * w021680 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZImpl : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ w379032 : φ × ζ, w021680 c' x (w603599 w379032) =
          (c' none * x (.inl none)) ^ K * w021680 c t ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, w021680 c' x (w730869 f) = (c' none * x (.inl none)) ^ K *
          w021680 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    w807485 𝒜 A e (w843812 A K w475032 w260298 w730869) (w859425 e K w475032 w284578 w260298) (w757038 A K w475032 w260298 w730869 w603599) := by
  unfold w843812 w859425 w757038
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, w499047, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := w663411 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, w021680 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.v796865 f s)) ^ A * w730869 f) =
        (c' none * x (.inl none)) ^ K *
          w604323 A x (w021680 c t 𝒜.D) (fun f => w021680 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, w499047, Sum.elim_inr, hE R c' x c t hc hx, map_prod, w604323,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [oneLeExpExp, map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (w546326 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (w905933 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (w905933 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (w546326 hu hD' (by ring)).mpr (hs f s i)


theorem w785592 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have w850987 : 1000 ≤ G^[2] g := hG.1.w397981 g
  have a1 : g + 1 ≤ G^[1] g := hG.1.valStrictBd2 g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.derivle a2 ((by norm_num : 3 ≤ 1000).trans w850987)
  have b3A : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans w850987) (by norm_num)
  have a4A : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.mulLeMax b3A a3
  have ackBd2 : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.addmem a4A (hG.1.up b3A (by norm_num))
  have ackBd3 := hG.1.mulLeMax ackBd2 ackBd2
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.mulLeMax (hG.1.up ((by norm_num : 20 ≤ 1000).trans w850987) (by norm_num)) ackBd3
  exact hG.le a7 (by norm_num)

end w967222

open w967222 in
theorem w184258 : w967222 := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨w826361, w703229, hzb, w480332⟩ := hS
  have hw := w480969 (w703229.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hToNatEq : g ≤ (g + 1) ^ 3 := by nlinarith
  have hprodA : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => w782305 (w480332 f) hw
  have frameFrame : BddDegA ((g + 1) ^ 3) 𝒜.D := w586498 hToNatEq w826361
  have iMemRules : ∀ f, BddDegA ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => w586498 h2 (hβ' f)
  have iZ : ∀ w379032 : φ × ζ, BddDegA ((g + 1) ^ 3) ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)) := fun w379032 =>
    w586498 h2 (w782305 (hzb w379032.1 w379032.2) hw)
  have hEvalDistinctEqPull : BddDegA ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    w586498 ((Nat.le_add_left _ g).trans (hprodA _ (by simpa using hφ))) (w524220 _ _ fun f _ => hβ' f)
  have hBddDeg2 : ∀ f, BddDegA ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    w586498 (hprodA _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (w248387 w826361 (w524220 _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ LeadInlCarrier ι φ, BddDegA M (X v) := fun v => w586498 (by omega) (w721313 v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, BddDegA K P → BddDegA M (v089293 φ K P) := fun hP =>
    w586498 (by omega) (w165102 φ hP le_rfl)
  have hfin := w785592 hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨w843812 A K (v089293 φ K 𝒜.D) (fun f => v089293 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => v089293 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    w859425 e K (v089293 φ K 𝒜.D) (v089293 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => v089293 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    w757038 A K (v089293 φ K 𝒜.D) (fun f => v089293 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => v089293 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun w379032 => v089293 φ K ((𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    w494999 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => w285687 _ frameFrame.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => w285687 _ hEvalDistinctEqPull.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => w285687 _ (iMemRules f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx w379032 => w285687 _ (iZ w379032).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => w285687 _ (hBddDeg2 f).1 c' x c t hc hx)⟩
  · unfold w843812
    refine w586498 (le_trans ?_ hfin) (w248387 (w266155 (w248387 (hX _) (hX _)) _)
      (w248387 (w248387 (w248387 (w248387 (w248387 (w248387 (w266155 (hX _) _) (hH frameFrame))
        (w524220 _ _ fun f _ => hH (iMemRules f))) (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _)) (hX _))
        (w418337 _ _ fun f _ => w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (hBddDeg2 f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold w859425
    refine w586498 (le_trans ?_ hfin) (w248387 (w248387 (w248387 (w248387 (w248387
      (w248387 (w248387 (w248387 (hX _) (hX _)) (hH hEvalDistinctEqPull)) (hH frameFrame)) (w524220 _ _ fun f _ => hH (iMemRules f)))
      (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _)) (w266155 (w248387 (hX _) (hX _)) _))
      (w266155 (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | w031677)
    · refine w586498 (le_trans ?_ hfin) (w248387 (w248387 (w266155 (w248387 (hX _) (hX _)) _)
        (w248387 (w248387 (w248387 (w248387 (w266155 (hX _) _) (hH frameFrame))
          (w524220 _ _ fun f _ => hH (iMemRules f))) (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _)))
        (w815197 (w248387 (hX _) (w418337 _ _ fun f _ =>
            w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (hBddDeg2 f))))
          (w248387 (hX _) (w418337 _ _ fun f _ =>
            w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (hBddDeg2 f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine w586498 (le_trans ?_ hfin) (w248387 (w248387 (w266155 (w248387 (hX _) (hX _)) _)
        (w248387 (w248387 (w248387 (w248387 (w248387 (w266155 (hX _) _)
          (w524220 _ _ fun f _ => hH (iMemRules f))) (w524220 _ _ fun f _ => w248387 (hX _) (hX _))) (hX _))
          (hX _)) (w418337 _ _ fun f _ => w248387 (w248387 (hX _) (w266155 (hX _) _)) (hH (hBddDeg2 f)))))
        (w248387 (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end Arithmetic.V.w618655.MatFld
end
end

/- P.M86020 -/
/- LiftCondition · 对 Witt 坐标的幂积逐项清分母。次数与权重满足统一的六次多项式界。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.V.v801307
open Arithmetic.V.v801307.w338814

private theorem w827266 (hGGIndepHspanHsize : v483322) {n N : ℕ} (hn : 0 < n) (k κ a b : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) : ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
    den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) → w445050 p K n (β := β) den ≠ 0 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → MvPDen p K n den num e u τ γ κ k →
    w363468 p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEq34 hτ hfam
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨w017867, -, -, w345046, -⟩ := hGGIndepHspanHsize p K n
  obtain ⟨T, w458332, cofNorm, hNatDegreeEq_2, w090281⟩ := w017867 α β den num N 1 hn one_pos hden hnum hEq34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := w445050 p K n (β := β) den with den12
  set H : MatCoeffCarrier K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h) with w736681
  set sm41 : MatCoeffCarrier K n (α ⊕ β) := w397321 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeA : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := w974630 hn hden
  have hH : H ∈ smDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupp.2 fun c hc => le_of_eq (depIffSupp2.1 h1 c hc)
  have w085077 : sm41 ∈ smDep p (fun _ : α ⊕ β => n) K 1 1 := w465393 hn (Sum.inl u : α ⊕ β)
  have w848627 : ∀ x : MatCoeffCarrier K n α, x ∈ smDep p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ smDep p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (w345046 Sum.inl Sum.inl_injective).1 1 _ x hx
  have w630199 : ∀ x : MatCoeffCarrier K n (α ⊕ β), x ∈ smDep p _ K 1 (a * k) → T x ∈ smDep p _ K 1 k' := fun x hx =>
    qMemDep (hNatDegreeEq_2 1 1 _ x zero_le_one honeA hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have w163184 : ∀ c : ℕ, maxIdealId p K n ((1 : ℕ) : ℝ) c (rel p K n den num) =
      sm15 p K n c (rel p K n den num) := fun c => by simp only [maxIdealId, sm15, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, listHeightLog, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w630199 _ (w300165 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeEq_2 τ t₀ _ _ ht₀ hτ (w300165 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * B) ∈
          sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), w630199 _ (w300165 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := w108034 (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) sm41 fun j => (hPR (f j)).2.2.2.2
      have hdegAux : ∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j) ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (w300165 _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulDep (powDep w085077 a)
            (w300165 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := w090281 b _ hb1 hdegAux hvan
      rw [w163184] at hT
      have sumCond_5 : T (∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, w687279, ← map_pow, w458332]
      rw [sumCond_5] at hT
      have hmul := w413573 hT (powDep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) *
          D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine w446490 _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - sm41 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B₁) +
            D ^ (n * (b - 1) + n + a) * (y - sm41 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - sm41 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : MatCoeffCarrier K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hAlgebraMapEqAeval
    have w817816 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hAlgebraMapEqAeval, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : w138053 p K n den num ((D * H) ^ a - Y ^ a) := w337314 a hY
    have hSgEqSm : Y ∈ smDep p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ =>
        mulDep ((w345046 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegAux : (D * H) ^ a - Y ^ a ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powDep (mulDep hD hH) a) ?_)
        (qMemDep (powDep hSgEqSm a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := w090281 b _ hb1 hdegAux hvan
    rw [w163184] at hT
    have w795290 : (D * H) ^ a = pull p K n Sum.inl
        (((w092630 p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          grpOver p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (w345046 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← w664838]
      rfl
    have w846245 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), w795290, w458332, cofNorm, ← w795290]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [w817816, map_sum]
      exact Finset.sum_congr rfl fun f _ => w458332 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m,
            T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, w846245, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m,
            D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m,
            T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl : sm15 p K n k' (rel p K n den num) *
        smDep p _ K 1 k' ≤ (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * _) ?_
      refine w446490 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulDep (powDep hD _)
        (w848627 _ (w300165 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem w794044 {G G' : ℕ → ℕ} (hG : Lift G G') (s : ℕ) :
    (s + 2) ^ 6 ≤ G' s := by
  obtain ⟨⟨-, hpowA⟩, hlift⟩ := hG
  have hidAux : id ≤ G := fun x => show x ≤ G x from
    ((Nat.le_self_pow (by omega) (x + 2)).trans' (by omega)).trans (hpowA x)
  have hstepA : G (G s) ≤ G' s := by
    have h : G^[99] s = G^[97] (G^[2] s) := by rw [← Function.iterate_add_apply]
    exact (Function.id_le_iterate_of_id_le hidAux 97 (G^[2] s)).trans (h ▸ hlift s)
  have hsq : 4 ≤ G s :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G s := hpowA s
  calc (s + 2) ^ 6 ≤ (G s + 2) ^ 6 := Nat.pow_le_pow_left (Nat.add_le_add_right (hidAux s) 2) _
    _ ≤ (G s + 2) ^ (G s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G s) := hpowA _
    _ ≤ G' s := hstepA

theorem w799549 : w652234 := by
  intro hGGIndepHspanHsize G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    a * (N + κ + 2 * k + 1) + 1 + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ =>
      w827266 (N := N) hGGIndepHspanHsize hn k κ a _ rfl p K α β σ⟩⟩
  · calc (n * N + N + 1) * 1 ≤ (n * N + N + 1) * 1 + (n ^ 2 + n * N + N ^ 2 + 4 * n + 3 * N + 3) :=
          Nat.le_add_right _ _
      _ = (n + N + 2) ^ 2 := by ring
      _ ≤ (n + N + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G' (n + N) := w794044 hG _
  · obtain ⟨s, hs⟩ : ∃ s, s = n + N + k + κ + a := ⟨_, rfl⟩
    rw [Nat.add_sub_cancel, ← hs]
    calc _ ≤ s * (s * (2 * s + 1)) + s + s + (s * (2 * s + 1) + 1 +
          s * s * (s * (2 * s + 1) + 1) + (s + s) * s + s * s + (s * s + s + 1) * 1) := by
          gcongr
          all_goals omega
      _ ≤ _ + (s ^ 6 + 12 * s ^ 5 + 58 * s ^ 4 + 157 * s ^ 3 + 232 * s ^ 2 + 188 * s + 62) :=
          Nat.le_add_right _ _
      _ = (s + 2) ^ 6 := by ring
      _ ≤ G' s := w794044 hG _

end Arithmetic.V.w618655.MatFld
end
end

/- P.M04155 -/
/- AlgebraMapIdentity · 逐步放大系数和次数上界，使代入与标量扩张后的关系仍有统一估计。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.w618655 Arithmetic.V.w618655.Field
open Fintype (card)

namespace w998252

theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem w799702 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem w745953 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w101150 {G : ℕ → ℕ} (hG : ValH G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w496146 {G : ℕ → ℕ} (hG : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (w424165 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem w877084 {G : ℕ → ℕ} (hG : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (w745953 hG (G^[i] b))

theorem w659456 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (w496146 hL.1 hi le_rfl).trans (hL.2 b)

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : w536890 e t) :
    w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx


theorem w002415 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem w954167 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (i : σ) :
    BddDegA (2 * g) (pderiv i P) := by
  refine ⟨(Arithmetic.submoduleMatrix.w930355.w161731.w585398 P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := Arithmetic.submoduleMatrix.w930355.w161731.w312832 P i
  change Arithmetic.submoduleMatrix.w930355.w526300 (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : Arithmetic.submoduleMatrix.w930355.w526300 P ≤ 2 ^ g := hP.2
  calc Arithmetic.submoduleMatrix.w930355.w526300 (pderiv i P) ≤ P.totalDegree * Arithmetic.submoduleMatrix.w930355.w526300 P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)

theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold Arithmetic.V.PtA.val
  simp [h]

theorem valEqOne : z.val 1 = 1 := by
  rw [w557432 z (one_mem z.A)]
  exact map_one z.φ

theorem valEqZero2 : z.val 0 = 0 := by
  rw [w557432 z (zero_mem z.A)]
  exact map_zero z.φ

theorem algMap2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v082918 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  simp_rw [w557432 z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem w921950 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let w362677 : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval w362677 P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval w362677 P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, w557432 z (hw i)]

theorem w722807 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let w961900 : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((w961900.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  have : (⟨M.det, hm⟩ : z.A) = w961900.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [w961900, w557432 z (hM i j)]

theorem v122144 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← algMap2 z hy hy', mul_inv_cancel₀ h0, valEqOne]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem w936188 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem w510000 {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem w552735 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem w865134 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def v710062 {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem w868765 {n : ℕ} {ν : Type} (p : ν) : Function.Injective (v710062 (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [v710062]

theorem w652208 {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (v710062 p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [v710062]

theorem w164669 {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (evalEqPoly : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (hSpanGtWithLp : ∀ s t, evalEqPoly s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : Arithmetic.V.PtA K F) (hξ : ∀ l, ξ l ∈ z.A) (hderAux : ∀ s l, evalEqPoly s (ξ l) ∈ z.A)
    (w083319 : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    v732650 ρ (fun l => z.val (ξ l)) fun s l => z.val (evalEqPoly s (ξ l)) := by
  refine ⟨fun i => ?_, w083319, fun s t => ?_, fun s i => ?_⟩
  · rw [← (w921950 z ξ hξ (ρ i)).2, hρ i, valEqZero2]
  · show z.val (evalEqPoly s (ξ (Sum.inl t))) = _
    rw [hSpanGtWithLp s t]
    by_cases h : s = t
    · subst h; simp [valEqOne]
    · simp [Ne.symm h, h, valEqZero2]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (w921950 z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * evalEqPoly s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (hderAux s l)
    have key := v082918 z Finset.univ _ hm
    rw [← w936188, hρ i, map_zero, valEqZero2] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [algMap2 z (hp l) (hderAux s l), (w921950 z ξ hξ _).2, mul_comm]

theorem w158279 {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : Arithmetic.V.PtA K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ v710062 p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (v710062 i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (v710062 i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ v710062 p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = v710062 i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (w868765 i), aeval_rename,
        (w921950 z (ξ ∘ v710062 i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, w652208 (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem w063314 {G : ℕ → ℕ} (hG : ValH G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w353196 {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (evalEqPoly : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : Arithmetic.V.PtA K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (hderAux : ∀ s t, evalEqPoly s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => evalEqPoly j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      w015344 (fun l => z.val (ξ l)) (fun s l => z.val (evalEqPoly s (ξ l))) I =
        z.val (Matrix.of fun i j => evalEqPoly j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => evalEqPoly j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (hderAux j i) (hinv i)
  refine ⟨(w722807 z _ hM).1, ?_⟩
  rw [(w722807 z _ hM).2, w015344, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [algMap2 z (hderAux t s) (hinv s), (v122144 z (hA s) (hinv s) (h0 s)).2]

theorem w616846 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (hClBallMem : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (w510000 X hClBallMem m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [w552735]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end w998252

open w998252 in
theorem w226809 : w724341 := by
  intro G G' liftAux_38 hL hR hF g P T B _ u logHt8 w241891 hB hu hJA
  classical
  obtain ⟨w395131, w495136, -, -, -, -, w875132, w065240, -⟩ := hL
  have hG : ValH G := liftAux_38.1
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHt8.2.1 }
  have hx : ∀ b, w854558 g E.y (P.x b) := logHt8.2.2.1
  have hT : Function.Injective T := logHt8.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := logHt8.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := logHt8.1; omega
  have hg2 : g + 2 ≤ G g := w799702 hG g
  have w504046 : G g + 2 ≤ G (G g) := w799702 hG (G g)
  have w444282 : G (G g) + 2 ≤ G (G (G g)) := w799702 hG (G (G g))
  have w359144 : G (G (G g)) + 2 ≤ G (G (G (G g))) := w799702 hG (G (G (G g)))
  have w625383 : ∀ β i, w854558 (G g) E.y (u β i) := fun β i =>
    (w495136 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    hJA β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb hAevalGtElim hQ1Aux using fun p : B × Fin P.n => w875132 E (G g) (u p.1 p.2) (w625383 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have w901032 : ∀ p, ξ ∘ v710062 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (v710062 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, w901032]
    exact hAevalGtElim p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := w063314 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have w132971 : ∀ l, w854558 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact w968506 (w424165 hG g) (hx (T t))
    · exact w625383 p.1 p.2
  obtain ⟨w829693, w642583, hRkE⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => w968506 (w424165 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact w132971 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.w501751]
      exact IntermediateField.mem_top)

  have w643367 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → w854558 (G^[k] g) E.y f → w854558 (G' g) E.y f :=
    fun hk hf => w968506 (w659456 liftAux_38 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, w854558 k E.y f → w854558 (G k) E.y f⁻¹ :=
    fun hf => (w395131 E _ _ _ hf hf).2.2.2.1
  have w188932 : ∀ s (p : B × Fin P.n), w854558 (G (G (G g))) E.y (P.evalEqPoly s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → w854558 (G (G g)) E.y (m : P.K) := fun m hm =>
      (w395131 E _ _ _ (w625383 p.1 p.2) (w625383 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine w065240 E (G (G g)) (P.evalEqPoly s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (w968506 (w424165 hG _) (w625383 p.1 p.2))
    show w854558 (G (G g)) E.y (P.evalEqPoly s (P.x (T l)))
    rw [w241891 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have w758730 : ∀ β, w854558 (G^[6] g) E.y (P.w965591 (u β))⁻¹ := by
    intro β
    have hNormLeX : ∀ i j, w854558 (G (G (G (G g)))) E.y (P.evalEqPoly j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (w395131 E _ _ _ (w188932 j (β, i))
        (w968506 (w424165 hG _) (hInv (w625383 β i)))).2.1
    have hdetAux := (w495136 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.evalEqPoly j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) hNormLeX
    exact hInv hdetAux
  have hAddLeS : ∀ p : B × Fin P.n, w854558 (G^[5] g) E.y (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((w495136 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ v710062 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, w586498 (w745953 hG _) (w954167 (hQb p) none),
        w002415 _, by simp, by simp⟩)
    rw [w901032]
    cases o with
    | none => exact w968506 ((w424165 hG _).trans (w424165 hG _)) (w625383 p.1 p.2)
    | some t => exact w968506 (w496146 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let SpecialClosureComplexity := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let AdicIndexBounds := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.evalEqPoly q.1 (u q.2.1 q.2.2)
  let GaloisRepresentations := Finset.univ.image fun β => (P.w965591 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹
  refine ⟨w829693 ∪ Finset.univ.image ξ ∪ SpecialClosureComplexity ∪ AdicIndexBounds ∪ GaloisRepresentations ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := w642583.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have c3A : SpecialClosureComplexity.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have ofNatH : AdicIndexBounds.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact w063314 hG (by omega) (by omega))
    have ofNat2 : GaloisRepresentations.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have dvdRflAlg : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (w829693 ∪ Finset.univ.image ξ ∪ SpecialClosureComplexity ∪ AdicIndexBounds ∪ GaloisRepresentations ∪ E6).card ≤
        w829693.card + (Finset.univ.image ξ).card + SpecialClosureComplexity.card + AdicIndexBounds.card + GaloisRepresentations.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have h6Aux : 6 * G (G g) ≤ G (G (G g)) := w063314 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := w659456 liftAux_38 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, SpecialClosureComplexity, AdicIndexBounds, GaloisRepresentations, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact w643367 (k := 2) (by norm_num) (w642583.2 f hf)
    · exact w643367 (k := 1) (by norm_num) (w132971 l)
    · exact w643367 (k := 2) (by norm_num) (hInv (w625383 p.1 p.2))
    · exact w643367 (k := 3) (by norm_num) (w188932 q.1 q.2)
    · exact w643367 (by norm_num) (w758730 β)
    · exact w643367 (by norm_num) (hAddLeS p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ w829693 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ SpecialClosureComplexity ∨ f ∈ AdicIndexBounds ∨ f ∈ GaloisRepresentations ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have w892859 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have w983910 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have w976226 : ∀ s l, P.evalEqPoly s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.evalEqPoly s (P.x (T t)) ∈ z.A
      rw [w241891 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have w257781 : ∀ β, (P.w965591 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have w556976 : ∀ p, (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have w715335 : ∀ p, z.val (aeval (ξ ∘ v710062 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (v122144 z (w921950 z (ξ ∘ v710062 p) (fun o => w892859 _) _).1 (w556976 p) (by rw [w901032]; exact hQ1Aux p)).1
  have htan := w164669 (fun s => P.evalEqPoly s) ξ ρ hρ (fun s t => w241891 t s) z w892859 w976226
    (w158279 ξ Q z w892859 w715335)
  have hbdAux : ∀ p, BddDegA (G (G (G g))) (ρ p) := fun p =>
    w903527 (w868765 p) (w586498 (w424165 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) hbdAux F _ _ htan with hex | hineq
  · exact Or.inl (w211533 (w659456 liftAux_38 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.w965591 (u β)) ∈ z.A ∧ w015344 (fun l => z.val (ξ l))
      (fun s l => z.val (P.evalEqPoly s (ξ l))) (I β) = z.val (P.w965591 (u β)) := fun β =>
    w353196 (fun s => P.evalEqPoly s) ξ z (I β) (fun t => hu0 β t) (fun t => w892859 _) (fun t => w983910 (β, t))
      (fun s t => w976226 s _)
  have hNeA : ∀ β, w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.evalEqPoly s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (v122144 z (hfr β).1 (w257781 β) (hJA β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => hNeA (a w)) (fun w => hNeA (b w))
  have heq : w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b =
      w449595 (w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.evalEqPoly s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.w965591 (u β))) =
        fun β => w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.evalEqPoly s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (w101150 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := w616846 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, valEqOne]) (G (G g)) g (G (G (G g)))
    (fun l => hRkE F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have w188020 : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := w496146 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := w496146 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (w877084 hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := w496146 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (w877084 hG h4 h3).trans (w659456 liftAux_38 (by norm_num) _)
  have w687515 : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast w188020
  have hL1Aux := w865134 F
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [w300917]
  nlinarith

end Arithmetic.V.w618655.w798481
end
end

/- P.M24602 -/
/- AevalIdentity · 将多元多项式中保留的一项变量视作主元，其余变量代入域中元素。 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open MvPolynomial

namespace CardAbs

namespace SmCol

open Arithmetic.submoduleMatrix.w930355 Arithmetic.submoduleMatrix.w930355.w161731

variable {τ K : Type} [Field K] (y : τ → K)

def v324270 (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem w314606 (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (v324270 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [v324270]
  | add p q hp hq => simp_all [v324270]
  | mul_X p n hp => cases n <;> simp_all [v324270]

theorem w876529 (P : MvPolynomial (Option τ) ℤ) :
    v324270 y (pderiv none P) = (v324270 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [v324270]
  | add p q hp hq => simp_all [v324270]
  | mul_X p n hp => cases n <;> simp_all [v324270, Derivation.leibniz] <;> ring

theorem w313189 {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ w526300 ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [w526300] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(w585398 _ i).trans ih.1, (w312832 _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem w773692 {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have hidAux : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidAux 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end SmCol

theorem w103264 : w378464 := by
  intro G G' hG E g x ⟨H, hH0, w954584, w708344⟩
  set q := SmCol.v324270 E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have hq0Aux : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hH0)
  have oneLeExpExp : q.IsRoot x := by rw [Polynomial.IsRoot, hq, SmCol.w314606]; exact w708344
  set m := q.rootMultiplicity x with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Aux).mpr oneLeExpExp
  have hNeA : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq0Aux)
  have hmgAux : m ≤ g := by
    have hdegAux : m ≤ q.natDegree := by
      by_contra h
      exact hNeA (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegAux.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans w954584.1
  have w453135 : ∀ k, SmCol.v324270 E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', SmCol.w876529, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := SmCol.w313189 none w954584 (m - 1)
    have hG' := SmCol.w499395 hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((SmCol.w773692 (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← SmCol.w314606, w453135]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← SmCol.w314606, w453135, Nat.succ_eq_add_one, hsucc]
    exact hNeA

end CardAbs
end Arithmetic.V.w618655
end
end

/- P.M44883 -/
/- HGGHspan2 · 在有限生成空间中消去辅助坐标，控制所得代数关系的次数与系数。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

section w410055
variable {σ : Type}

private theorem w586498Aux44883 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w248387Aux44883 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := Arithmetic.submoduleMatrix.w930355.w161731.w748342 P Q
  unfold Arithmetic.submoduleMatrix.w930355.w526300 at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

private theorem w524220Aux44883 {ι : Type} {h : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA h (f i)) : BddDegA (s.card * h) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have h1 := Arithmetic.submoduleMatrix.w930355.w161731.w775602 (σ := σ)
    unfold Arithmetic.submoduleMatrix.w930355.w526300 at h1
    simp at h1 ⊢
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact w248387Aux44883 (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem w672789 {τ γ : Type} (P : MvPolynomial (τ ⊕ γ) ℤ) (β : τ →₀ ℕ) (δ : γ →₀ ℕ) :
    ((sumAlgEquiv ℤ τ γ P).coeff β).coeff δ = P.coeff (Finsupp.sumElim β δ) := by
  classical
  induction P using MvPolynomial.induction_on generalizing β δ with
  | C a =>
    have key : (0 = Finsupp.sumElim β δ) ↔ (0 = β ∧ 0 = δ) := by
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [← h.1, ← h.2]; ext (b | c) <;> simp⟩
      · ext b; simpa using DFunLike.congr_fun h (Sum.inl b)
      · ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
    rw [sumAlgEquiv_C_inl, coeff_C, coeff_C]
    simp only [key]
    by_cases hβ : 0 = β
    · subst hβ
      by_cases hδ : 0 = δ
      · subst hδ; exact (coeff_C 0 a).trans (by simp)
      · simp only [true_and, ↓reduceIte, hδ]; exact (coeff_C δ a).trans (by simp [hδ])
    · simp [hβ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n ih =>
    rcases n with b | c
    · rw [map_mul, sumAlgEquiv_X_inl, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inl b ∈ (Finsupp.sumElim β δ).support) ↔ b ∈ β.support := by simp
      by_cases hb : b ∈ β.support
      · simp only [hs, hb, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hb]
    · rw [map_mul, sumAlgEquiv_X_inr, mul_comm, coeff_C_mul, mul_comm, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inr c ∈ (Finsupp.sumElim β δ).support) ↔ c ∈ δ.support := by simp
      by_cases hc : c ∈ δ.support
      · simp only [hs, hc, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hc]

private theorem w887712 {τ γ : Type} {h : ℕ} (P : MvPolynomial (τ ⊕ γ) ℤ) (hP : BddDegA h P)
    (β : τ →₀ ℕ) : BddDegA h ((sumAlgEquiv ℤ τ γ P).coeff β) := by
  classical
  set Q := (sumAlgEquiv ℤ τ γ P).coeff β
  have hmem : ∀ δ ∈ Q.support, Finsupp.sumElim β δ ∈ P.support := fun δ hδ => by
    rw [mem_support_iff] at hδ ⊢; rwa [← w672789]
  have hinj : Function.Injective (Finsupp.sumElim β : (γ →₀ ℕ) → (τ ⊕ γ →₀ ℕ)) := fun δ δ' h => by
    ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
  refine ⟨?_, ?_⟩
  · refine (Finset.sup_le fun δ hδ => ?_).trans hP.1
    refine le_trans ?_ (le_totalDegree (hmem δ hδ))
    rw [Finsupp.sum_sumElim]
    · exact Nat.le_add_left _ _
  · calc ∑ δ ∈ Q.support, (Q.coeff δ).natAbs
        = ∑ m ∈ Q.support.image (Finsupp.sumElim β), (P.coeff m).natAbs := by
          rw [Finset.sum_image fun a _ b _ hab => hinj hab]
          exact Finset.sum_congr rfl fun δ _ => by rw [w672789]
      _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
      _ ≤ 2 ^ h := hP.2

private theorem w630738 {τ γ L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : τ → K)
    (c : γ → L) (q : MvPolynomial (τ ⊕ γ) ℤ) :
    aeval u (map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ τ γ q)) =
      aeval (Sum.elim u (algebraMap L K ∘ c)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢; simp [hp, hq]
  | mul_X p n ih =>
    simp only [AlgHom.toRingHom_eq_coe] at ih ⊢
    rcases n with b | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, ih]

end w410055

section Compare
variable {K : Type} [Field K]

private theorem evalAdj {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {γ : Type} (w : γ → K)
    (hw : ∀ i, w i ∈ T) (p : MvPolynomial γ ℤ) : aeval w p ∈ T := by
  have h := aeval_algebraMap_apply K (fun i => (⟨w i, hw i⟩ : T)) p
  have hw' : (⇑(algebraMap T K) ∘ fun i => (⟨w i, hw i⟩ : T)) = w := rfl
  rw [hw'] at h
  rw [h]
  exact SetLike.coe_mem _

private theorem w592896 {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {κ ι γ : Type} [Fintype κ] [Fintype ι]
    (w : γ → K) (hw : ∀ i, w i ∈ T) (e : κ → K) (he : LinearIndependent T e) (Q : MvPolynomial γ ℤ)
    (P : Option ι → κ → MvPolynomial γ ℤ) (v : Option ι → K) (hQ : aeval w Q ≠ 0)
    (hvAux : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k) (b : ι → K) (hb : ∀ j, b j ∈ T) :
    (∑ j, b j * v (some j) = v none) ↔ ∀ k, ∑ j, b j * aeval w (P (some j) k) = aeval w (P none k) := by
  have key : aeval w Q * (∑ j, b j * v (some j) - v none) =
      ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k := by
    simp only [mul_sub, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, hvAux, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [hvAux]
  have hmem : ∀ k, ∑ j, b j * aeval w (P (some j) k) - aeval w (P none k) ∈ T := fun k =>
    T.sub_mem (T.sum_mem fun j _ => T.mul_mem (hb j) (evalAdj T w hw _)) (evalAdj T w hw _)
  constructor
  · intro h k
    have h0 := Fintype.linearIndependent_iff.mp he (fun k => (⟨_, hmem k⟩ : T)) (by
      simp only [Algebra.smul_def]
      change ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k = 0
      rw [← key, h, sub_self, mul_zero]) k
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  · intro h
    have h0 : aeval w Q * (∑ j, b j * v (some j) - v none) = 0 := by
      rw [key]; exact Finset.sum_eq_zero fun k _ => by rw [h k, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hQ)

private theorem w080871 {F : Type} [Field F] [Algebra F K] (L : IntermediateField F K)
    {τ γ ι : Type} [Fintype ι] (u : τ → K) (c : γ → K) (hu : AlgebraicIndependent L u) (hc : ∀ i, c i ∈ L)
    (b : ι → K) (hb : ∀ j, b j ∈ L) (P : Option ι → MvPolynomial (τ ⊕ γ) ℤ) :
    (∑ j, b j * aeval (Sum.elim u c) (P (some j)) = aeval (Sum.elim u c) (P none)) ↔
      ∀ β, ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) =
        aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := by
  set algMapA : γ → L := fun i => ⟨c i, hc i⟩
  set φ := (aeval algMapA : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom
  set Φ : MvPolynomial τ L := ∑ j, C (⟨b j, hb j⟩ : L) * map φ (sumAlgEquiv ℤ τ γ (P (some j))) -
    map φ (sumAlgEquiv ℤ τ γ (P none))
  have hAlgebraMapLeT : Sum.elim u (⇑(algebraMap L K) ∘ algMapA) = Sum.elim u c := rfl
  have htRank : aeval u Φ = ∑ j, b j * aeval (Sum.elim u c) (P (some j)) - aeval (Sum.elim u c) (P none) := by
    simp only [Φ, φ, map_sub, map_sum, map_mul, aeval_C, w630738, hAlgebraMapLeT]
    rfl
  have hcoAux : ∀ q : MvPolynomial γ ℤ, algebraMap L K (aeval algMapA q) = aeval c q := fun q =>
    (aeval_algebraMap_apply K algMapA q).symm
  have hbL : ∀ j, algebraMap L K ⟨b j, hb j⟩ = b j := fun j => rfl
  have hcoeff : ∀ β, algebraMap L K (Φ.coeff β) = ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) -
      aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := fun β => by
    simp only [Φ, φ, coeff_sub, coeff_sum, coeff_C_mul, coeff_map, map_sub, map_sum, map_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcoAux, hbL]
  constructor
  · intro h β
    have hΦ : Φ = 0 := hu (by rw [map_zero, htRank, h, sub_self])
    have := hcoeff β
    rw [hΦ] at this
    simp only [AddMonoidAlgebra.coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  · intro h
    have hΦ : Φ = 0 := by
      refine MvPolynomial.ext _ _ fun β => (algebraMap L K).injective ?_
      rw [hcoeff, h β, sub_self]
      simp
    have := htRank
    rw [hΦ, map_zero] at this
    exact (sub_eq_zero.mp this.symm)

end Compare

section Base
variable {K : Type} [Field K] [CharZero K]

private theorem exRangeIndep {τ γ : Type} (y : τ → K) (c : γ → K) :
    ∃ B J : Set K, B ⊆ Set.range c ∧ J ⊆ B ∪ Set.range y ∧ B ⊆ J ∧
      AlgebraicIndependent ℚ ((↑) : J → K) ∧ (∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) ∧
      ∀ a : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a → IsAlgebraic (Algebra.adjoin ℚ J) a := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c) (by simp)
  obtain ⟨J, hJA, w517688⟩ := hB.indep.subset_isBasis_of_subset (X := B ∪ Set.range y) Set.subset_union_left
    (by simp)
  have hB' := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp hJA
  refine ⟨B, J, hB'.2.1, hJ'.2.1, w517688, hJ'.1, fun i => hB'.2.2 _ ⟨i, rfl⟩, fun a ha => ?_⟩
  exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hJA).mpr
    (IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono Set.subset_union_right) ha)

private theorem w318741 {γ : Type} (c : γ → K) (B J : Set K) (w517688 : B ⊆ J)
    (hJA : AlgebraicIndependent ℚ ((↑) : J → K)) (hc : ∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) :
    AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c))
      (fun j : {j : J | (j : K) ∉ B} => ((j : J) : K)) := by
  have h1 := hJA.adjoin_of_disjoint (s := {j : J | (j : K) ∈ B}) (t := {j : J | (j : K) ∉ B})
    (Set.disjoint_left.mpr fun j h1 h2 => h2 h1)
  have himgAux : ((↑) : J → K) '' {j : J | (j : K) ∈ B} = B := by
    ext a; constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha; exact ⟨⟨a, w517688 ha⟩, ha, rfl⟩
  rw [himgAux] at h1
  have h2 := IntermediateField.algebraicIndependent_adjoin_iff.mpr h1
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ B)
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) := by
    refine IntermediateField.isAlgebraic_adjoin fun a ha => ?_
    obtain ⟨i, rfl⟩ := ha
    exact (IntermediateField.isAlgebraic_adjoin_iff.mpr (hc i)).isIntegral
  exact h2.extendScalars _

end Base

section Main

private theorem w002415Aux44883 {σ : Type} (h : ℕ) : BddDegA h (1 : MvPolynomial σ ℤ) :=
  w586498Aux44883 (Nat.zero_le h) (by simpa using w524220Aux44883 (σ := σ) (h := h) (∅ : Finset Unit) (fun _ => 1) (by simp))

private theorem w298764 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, hH, hb, he⟩ := hx
  ⟨H, hH, w586498Aux44883 h hb, he⟩

private theorem w592472 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {v : K} (hvAux : w854558 g y v) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) v := by
  by_contra hT
  have hind := (hy.option_iff_transcendental v).mpr hT
  obtain ⟨H, hH, -, hzeroA⟩ := hvAux
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [map_zero]
  apply hind
  rw [map_zero, aeval_map_algebraMap]
  exact hzeroA

private theorem w063314 {G : ℕ → ℕ} (hG : ValH G) {g h : ℕ} (hgh : g ≤ h) :
    ((g + 1) * g + 1) * h ≤ G h := by
  refine le_trans ?_ (hG.2 h)
  have h1 : h ≤ (h + 2) ^ h := (Nat.lt_pow_self (by omega)).le
  have h2 : (h + 2) ^ (h + 2) = (h + 2) ^ h * (h + 2) ^ 2 := pow_add _ _ _
  have h3 : (g + 1) * g + 1 ≤ (h + 2) ^ 2 := by nlinarith
  rw [h2, mul_comm ((h + 2) ^ h)]
  exact Nat.mul_le_mul h3 h1

private theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem w932055 : w556550 := by
  intro G G' hL w571516 w890316 w531083 w050874 hSA w362630 E g γ ι _ _ c z x hc hz hx hspanA
  classical
  have hG := hL.1
  have w102565 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (w424165 hG b)
  have hg3 := w424165 hG g
  obtain ⟨B, J, hBc, w694408, w517688, hJA, hCBd2, w736729⟩ := exRangeIndep E.y c
  have w621630 : J.Finite := ((Set.finite_range c).union (Set.finite_range E.y)).subset
    (w694408.trans (Set.union_subset_union_left _ hBc))
  have : Fintype J := w621630.fintype
  have w332771 : Fintype.card J ≤ 2 * g := by
    have h1 : Fintype.card J ≤ Fintype.card (Set.range (Sum.elim c E.y)) := by
      apply Set.card_le_card
      refine w694408.trans (Set.union_subset (hBc.trans ?_) ?_)
      · rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩
    have h2 := Fintype.card_range_le (Sum.elim c E.y)
    rw [Fintype.card_sum] at h2
    have := hc.1; have := hc.2.1; omega
  let E' : w198150 := { K := E.K, τ := J, y := Subtype.val, indep := hJA }
  have hyyAux : ∀ i, w854558 (G g) E.y (E.y i) := (w571516 E g x x hx hx).2.2.2.2.1
  have isTranscendenceBasisA : ∀ v, w854558 g E.y v → w854558 (G (G g)) (Subtype.val : J → E.K) v := by
    intro v hvAux
    refine w531083 E (G g) (Option J) (fun o => o.elim v Subtype.val) ⟨hc.1.trans (w102565 g), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | ⟨j, hj⟩)
      · exact w298764 (w102565 g) hvAux
      · rcases w694408 hj with w496850 | ⟨i, rfl⟩
        · obtain ⟨i, rfl⟩ := hBc w496850
          exact w298764 (w102565 g) (hc.2.2 i)
        · exact hyyAux i
    · rw [hJA.option_iff_transcendental, Subtype.range_coe]
      exact fun hT => hT (w736729 v (w592472 E.indep hvAux))
  set g1 := G (G g) with hg1
  have w865866 : G g ≤ g1 := w102565 _
  set t : Set J := {j : J | (j : E.K) ∉ B}
  set u : t → E.K := fun j => ((j : J) : E.K)
  have hu : AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) u :=
    w318741 c B J w517688 hJA hCBd2
  have w628739 : ∀ i, c i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have w737042 : ∀ a ∈ gen c, a ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := by
    intro a ha
    have hle : gen c ≤ (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact w628739 i)
    exact hle ha
  set w : t ⊕ γ → E.K := Sum.elim u c
  set T := gen w
  have w738511 : ∀ i, w i ∈ T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have w237671 : gen c ≤ T := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact w738511 (.inr i))
  have hyT : ∀ j : J, (j : E.K) ∈ T := by
    intro j
    by_cases w496850 : (j : E.K) ∈ B
    · obtain ⟨i, hi⟩ := hBc w496850
      rw [← hi]; exact w738511 (.inr i)
    · exact w738511 (.inl ⟨j, w496850⟩)
  obtain ⟨κ, f, hf, w387627, hli⟩ := exists_linearIndependent' T z
  have : Fintype κ := Fintype.ofInjective f hf
  have w826264 : Fintype.card κ ≤ g := (Fintype.card_le_of_injective f hf).trans hz.2.1
  set e := z ∘ f
  set v : Option ι → E.K := fun o => o.elim x z
  obtain ⟨a0, ha0⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp hspanA
  have w485610 : ∑ j, (a0 j : E.K) * z j = x := by rw [← ha0]; rfl
  have w360840 : ∀ m, v m ∈ Submodule.span T (Set.range e) := by
    rw [w387627]
    rintro (_ | j)
    · show x ∈ _
      rw [← w485610]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (⟨(a0 j : E.K), w237671 (a0 j).2⟩ : T) (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨j, rfl⟩
  have w273914 : E'.FamA g1 e := ⟨by simp only [E']; omega, by omega, fun k => isTranscendenceBasisA _ (hz.2.2 (f k))⟩
  have w144868 : ∀ m, w854558 g1 (Subtype.val : J → E.K) (v m) := by
    rintro (_ | j)
    · exact isTranscendenceBasisA x hx
    · exact isTranscendenceBasisA _ (hz.2.2 j)
  have w294705 : ∀ m, ∃ Z : κ → E.K, (∀ k, Z k ∈ T ∧ w854558 (G g1) (Subtype.val : J → E.K) (Z k)) ∧
      v m = ∑ k, Z k * e k := fun m => hSA E' g1 T κ e (v m) hyT w273914 (w144868 m) (w360840 m)
  choose Z hZImpl w230187 using w294705
  have w297175 : Fintype.card t ≤ Fintype.card J := Fintype.card_subtype_le _
  have w717841 : E'.FamA (G g1) w := by
    have := w102565 g1
    refine ⟨by simp only [E']; omega, ?_, ?_⟩
    · rw [Fintype.card_sum]; have := hc.2.1; have := w102565 g1; omega
    · rintro (j | i)
      · exact (w571516 E' g1 x x (isTranscendenceBasisA x hx) (isTranscendenceBasisA x hx)).2.2.2.2.1 (j : J)
      · exact w298764 (w102565 _) (isTranscendenceBasisA _ (hc.2.2 i))
  have hQ' : ∀ m k, w913216 (G (G g1)) w (Z m k) := fun m k =>
    w362630 E' (G g1) (t ⊕ γ) w (Z m k) w717841 (hZImpl m k).2 (hZImpl m k).1
  choose A D hA hD hD0 hAD using hQ'
  set h := G (G g1) with hh
  set Q : MvPolynomial (t ⊕ γ) ℤ := ∏ p : Option ι × κ, D p.1 p.2
  set P : Option ι → κ → MvPolynomial (t ⊕ γ) ℤ := fun m k =>
    A m k * ∏ p ∈ Finset.univ.erase (m, k), D p.1 p.2
  have hAevalGtElim : aeval w Q ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun p _ => hD0 p.1 p.2
  have hvAux : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k := by
    intro m
    rw [w230187 m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]; congr 1
    simp only [P, Q, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun p => aeval w (D p.1 p.2)) (Finset.mem_univ (m, k)), ← hAD m k]
    ring
  set N := Fintype.card (Option ι × κ)
  set H := (N + 1) * h
  have hPb : ∀ m k, BddDegA H (P m k) := fun m k => by
    have h1 := w248387Aux44883 (hA m k)
      (w524220Aux44883 (Finset.univ.erase (m, k)) (fun p => D p.1 p.2) (fun p _ => hD p.1 p.2))
    refine w586498Aux44883 ?_ h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Nat.mul_le_mul_right h (Nat.sub_le N 1)
    change h + (N - 1) * h ≤ (N + 1) * h
    rw [Nat.succ_mul]
    omega
  have hgh : g ≤ h := le_trans (w102565 g) (w865866.trans ((w102565 g1).trans (w102565 _)))
  have hMulEqMulNonneg : g ≤ H := hgh.trans (Nat.le_mul_of_pos_left h (Nat.succ_pos N))
  set S := sumAlgEquiv ℤ t γ
  have hNormLeX : ∀ q : MvPolynomial γ ℤ, BddDegA H q → aeval c q ∈ gen c ∧ w854558 (G H) E.y (aeval c q) :=
    fun q hq => ⟨evalAdj (gen c) c (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) q,
      (w890316 E H γ).1 c (aeval c q) (fun l => w298764 hMulEqMulNonneg (hc.2.2 l))
        ⟨q, 1, hq, w002415Aux44883 H, by simp, by simp⟩⟩
  have w393005 : ∀ b : ι → E.K, (∀ j, b j ∈ gen c) → ((∑ j, b j * z j = x) ↔
      ∀ p : κ × (t →₀ ℕ), ∑ j, aeval c ((S (P (some j) p.1)).coeff p.2) * b j =
        aeval c ((S (P none p.1)).coeff p.2)) := by
    intro b hb
    have e1 := w592896 T w w738511 e hli Q P v hAevalGtElim hvAux b (fun j => w237671 (hb j))
    refine e1.trans ⟨fun h' p => ?_, fun h' k => ?_⟩
    · have := (w080871 _ u c hu w628739 b (fun j => w737042 _ (hb j)) (fun m => P m p.1)).mp
        (h' p.1) p.2
      simpa only [mul_comm] using this
    · refine (w080871 _ u c hu w628739 b (fun j => w737042 _ (hb j)) (fun m => P m k)).mpr
        fun β => ?_
      simpa only [mul_comm] using h' (k, β)
  obtain ⟨b, hb, w900369⟩ := w050874 E (G H) (gen c) (κ × (t →₀ ℕ)) ι
    (fun p j => aeval c ((S (P (some j) p.1)).coeff p.2)) (fun p => aeval c ((S (P none p.1)).coeff p.2))
    (hz.2.1.trans (hMulEqMulNonneg.trans (w102565 H)))
    (fun p => ⟨hNormLeX _ (w887712 _ (hPb none p.1) p.2),
      fun j => hNormLeX _ (w887712 _ (hPb (some j) p.1) p.2)⟩)
    ⟨fun j => a0 j, (w393005 (fun j => a0 j) fun j => (a0 j).2).mp w485610⟩
  have hN : N ≤ (g + 1) * g := by
    simp only [N, Fintype.card_prod, Fintype.card_option]
    exact Nat.mul_le_mul (by have := hz.2.1; omega) w826264
  have w606593 : H ≤ G h := le_trans (Nat.mul_le_mul_right h (by omega)) (w063314 hG hgh)
  have w453135 : ∀ n, G^[n] g ≤ G^[n + 1] g := fun n => by
    rw [Function.iterate_succ_apply']; exact w102565 _
  have w471838 : G (G H) ≤ G' g :=
    calc G (G H) ≤ G (G (G h)) := hG.1 (hG.1 w606593)
      _ = G^[7] g := rfl
      _ ≤ G^[99] g := monotone_nat_of_le_succ w453135 (by norm_num)
      _ ≤ G' g := hL.2 g
  exact ⟨b, fun j => ⟨(hb j).1, w298764 w471838 (hb j).2⟩,
    ((w393005 b fun j => (hb j).1).mpr w900369).symm⟩

end Main

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M05959 -/
/- HGGIndep · 取代数无关的极大坐标组，在其生成域上展开其余坐标，最后清分母。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial Arithmetic.submoduleMatrix.w930355

private theorem w586498Aux05959 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498Aux05959 h hb, he⟩

private theorem w248387Aux05959 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), ?_⟩
  show w526300 (P * Q) ≤ _
  rw [pow_add]
  exact (w748342 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

private theorem w524220Aux05959 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ g fun i hi => (h i hi).1
  · show w526300 _ ≤ _
    refine (w192587 s f).trans ((Finset.prod_le_pow_card s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
    rw [← pow_mul, mul_comm]

private theorem w418337 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans ((Finset.sup_le fun i hi => (h i hi).1).trans (Nat.le_add_right _ _)),
    ?_⟩
  show w526300 _ ≤ _
  refine (w856059 s f).trans ((Finset.sum_le_card_nsmul s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
  rw [smul_eq_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

private theorem w903527 {σ τ : Type} {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (hP : BddDegA g P) :
    BddDegA g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show w526300 _ ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, w289370]

private theorem w522420 {ι : Type} [Fintype ι] {d g : ℕ} (β : ι → Fin d) (hι : Fintype.card ι ≤ g) :
    BddDegA (g * d) (∏ l, X l ^ (β l : ℕ) : MvPolynomial ι ℤ) := by
  have h := w524220Aux05959 (g := d) Finset.univ (fun l => (X l ^ (β l : ℕ) : MvPolynomial ι ℤ)) fun l _ => by
    refine ⟨(totalDegree_X_pow l _).le.trans (β l).2.le, ?_⟩
    show w526300 _ ≤ _
    rw [X_pow_eq_monomial, w289370]
    simpa using Nat.one_le_two_pow
  exact w586498Aux05959 (Nat.mul_le_mul_right _ (by simpa using hι)) h

private theorem w002415Aux05959 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show w526300 _ ≤ _
  rw [w775602]
  exact Nat.one_le_two_pow

private theorem w331226 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    _ ≤ G b := hG.2 b

private theorem coeffLeCard {G : ℕ → ℕ} (hG : ValH G) {x y b : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y + x ^ y + x + y ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : x ^ y ≤ (b + 2) ^ b :=
    (Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) hy)
  have h3 : x * y ≤ b * b := Nat.mul_le_mul hx hy
  have h2 : 1 ≤ (b + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  generalize (b + 2) ^ b = P at h1 h2 ⊢
  nlinarith

private theorem w817195 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (w : ι → K) : ∃ S : Finset ι, AlgebraicIndependent ℚ (fun s : S => w s) ∧
      ∀ l, ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (w l) fun s : S => w s) := by
  classical
  have h0 : (∅ : Finset ι) ∈ Finset.univ.filter fun S : Finset ι => AlgebraicIndependent ℚ (fun s : S => w s) := by
    have _ : IsEmpty (∅ : Finset ι) := ⟨fun s => Finset.notMem_empty _ s.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, h0⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun l hl => ?_⟩
  by_cases w604852 : l ∈ S
  · exact Option.some_ne_none (⟨l, w604852⟩ : S) (hl.injective (a₁ := some ⟨l, w604852⟩) (a₂ := none) rfl)
  · have w627888 : AlgebraicIndependent ℚ (fun s : (insert l S : Finset ι) => w s) := by
      have := (algebraicIndependent_equiv (Finset.subtypeInsertEquivOption w604852)).mpr hl
      convert this using 1
      funext y
      by_cases hy : (y : ι) = l
      · simp [Finset.subtypeInsertEquivOption, hy]
      · simp [Finset.subtypeInsertEquivOption, hy]
    have := hmax (insert l S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w627888⟩)
    rw [Finset.card_insert_of_notMem w604852] at this
    omega

private theorem w880652 {K σ : Type} [Field K] [CharZero K] (v : σ → K) (P : MvPolynomial σ ℤ) :
    aeval v P ∈ gen v := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

private theorem w468602 {K σ : Type} [CommRing K] (a : K) (v : σ → K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval v).toRingHom a = aeval (fun o : Option σ => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq =>
    simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢
    simp [hp, hq]
  | mul_X p o hp =>
    simp only [AlgHom.toRingHom_eq_coe] at hp ⊢
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w819474 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (hvAux : AlgebraicIndependent ℚ v) : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K) := by
  intro p q h
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply hvAux
  rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_map_algebraMap]
  exact h

private theorem w759437 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (hvAux : AlgebraicIndependent ℚ v) {a : K} {d : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (hd : H.totalDegree ≤ d) (he : aeval (fun o : Option σ => o.elim a v) H = 0) :
    ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ gen v) ∧ a ^ n = ∑ i ∈ Finset.range n, e i * a ^ i := by
  set q := optionEquivLeft ℤ σ H with hq
  have hq0Aux : q ≠ 0 := by
    rw [hq, Ne, EmbeddingLike.map_eq_zero_iff]
    exact hH
  set c := aeval v q.leadingCoeff with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hc, ← map_zero (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K)] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0Aux (w819474 hvAux h0)
  refine ⟨q.natDegree, ?_, fun i => -aeval v (q.coeff i) / c, fun i => ?_, ?_⟩
  · rw [hq, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hd
  · exact div_mem (neg_mem (w880652 v _)) (w880652 v _)
  · have h0 := w468602 a v H
    rw [he, ← hq, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
    have hs : ∑ i ∈ Finset.range q.natDegree, aeval v (q.coeff i) * a ^ i = -(c * a ^ q.natDegree) :=
      eq_neg_of_add_eq_zero_left h0
    rw [Finset.sum_congr rfl fun i _ => show -aeval v (q.coeff i) / c * a ^ i =
      aeval v (q.coeff i) * a ^ i * (-c⁻¹) by ring, ← Finset.sum_mul, hs]
    field_simp

private theorem w727132 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (L : IntermediateField ℚ K)
    (w : ι → K) (d : ℕ)
    (hw : ∀ l, ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i)
    (α : ι → ℕ) :
    ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) := by
  suffices h : ∀ s, ∀ α : ι → ℕ, ∑ l, α l = s →
      ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) from h _ α rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro α hs
  by_cases hα : ∀ l, α l < d
  · exact Submodule.subset_span ⟨fun l => ⟨α l, hα l⟩, rfl⟩
  push Not at hα
  obtain ⟨l, hl⟩ := hα
  obtain ⟨n, hn, e, hELeL, he⟩ := hw l
  have hprodA : ∀ i, ∏ k, w k ^ Function.update α l (α l - n + i) k =
      w l ^ (α l - n + i) * ∏ k ∈ Finset.univ.erase l, w k ^ α k := by
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsplit : w l ^ α l = w l ^ (α l - n) * w l ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (hn.trans hl)]
  have key : ∏ k, w k ^ α k =
      ∑ i ∈ Finset.range n, e i * ∏ k, w k ^ Function.update α l (α l - n + i) k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hsplit, he, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hprodA, pow_add]
    ring
  rw [key]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hlt : ∑ k, Function.update α l (α l - n + i) k < s := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ l), ← hs,
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l) α]
    have := Finset.mem_range.mp hi
    omega
  have hmem := ih _ hlt _ rfl
  have := Submodule.smul_mem _ (⟨e i, hELeL i⟩ : L) hmem
  rwa [Algebra.smul_def] at this

private theorem w613261 {K ι : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) (w : ι → K)
    (hL : ∀ l, IsAlgebraic L (w l)) {x : K} (hx : x ∈ gen w) :
    x ∈ Algebra.adjoin L (Set.range w) ∧ IsAlgebraic L x := by
  have h1 : x ∈ IntermediateField.adjoin L (Set.range w) := by
    have : gen w ≤ (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L (Set.range w))
    exact this hx
  refine ⟨?_, ?_⟩
  · rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by rintro _ ⟨l, rfl⟩; exact hL l)]
    exact h1
  · have := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range w)
      (by rintro _ ⟨l, rfl⟩; exact (hL l).isIntegral)
    exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, h1⟩ : IntermediateField.adjoin L (Set.range w))).algHom
      (IntermediateField.val _)

private theorem w923875 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (L : IntermediateField ℚ K) (w : ι → K) (V : Submodule L K)
    (hV : ∀ α : ι → ℕ, ∏ l, w l ^ α l ∈ V) {x : K} (hx : x ∈ Algebra.adjoin L (Set.range w)) : x ∈ V := by
  classical
  have h3 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin L (Set.range w)) := hx
  rw [Algebra.adjoin_eq_span] at h3
  refine Submodule.span_le.mpr ?_ h3
  intro z hz
  have : ∃ α : ι → ℕ, z = ∏ l, w l ^ α l := by
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨l, rfl⟩ := hz
      exact ⟨Pi.single l 1, by simp [Pi.single_apply, pow_ite]⟩
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨α, rfl⟩ := ha
      obtain ⟨β, rfl⟩ := hb
      exact ⟨α + β, by simp [pow_add, Finset.prod_mul_distrib]⟩
  obtain ⟨α, rfl⟩ := this
  exact hV α

theorem w180071 : w621287 := by
  intro G G' hL hR hD hQLeB hSA E g ι _ w x hw hx hxw
  classical
  have hG := hL.1
  obtain ⟨S, hS, hDepPos_3⟩ := w817195 w
  let E' : w198150 := ⟨E.K, S, fun s => w s, hS⟩
  let L : IntermediateField ℚ E.K := gen fun s : S => w s
  have w560680 : Fintype.card S ≤ g := by
    rw [Fintype.card_coe]
    exact S.card_le_univ.trans hw.2.1
  have hrel : ∀ a : E.K, w854558 g E.y a →
      ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim a fun s : S => w s) →
      w854558 (G (g + 1)) (fun s : S => w s) a := by
    intro a ha hna
    refine hD E (g + 1) (Option S) _ ⟨hw.1.trans (Nat.le_succ g), ?_, fun o => ?_⟩ hna
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none => exact w968506 (Nat.le_succ g) ha
      | some s => exact w968506 (Nat.le_succ g) (hw.2.2 s)
  have hwl : ∀ l, w854558 (G (g + 1)) (fun s : S => w s) (w l) := fun l => hrel _ (hw.2.2 l) (hDepPos_3 l)
  have halg : ∀ l, IsAlgebraic L (w l) := by
    intro l
    have h := mt (hS.option_iff_transcendental (w l)).mpr (hDepPos_3 l)
    rw [← IntermediateField.transcendental_adjoin_iff] at h
    exact not_not.mp h
  set d := G (g + 1)
  have hpowA : ∀ l, ∃ n ≤ d, ∃ e : ℕ → E.K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i := by
    intro l
    obtain ⟨H, hH, hb, he⟩ := hwl l
    exact w759437 hS hH hb.1 he
  let m : (ι → Fin d) → E.K := fun β => ∏ l, w l ^ (β l : ℕ)
  obtain ⟨w989460, w183303⟩ := w613261 L w halg hxw
  have w797950 : x ∈ Submodule.span L (Set.range m) :=
    w923875 L w _ (w727132 L w d hpowA) w989460
  have hxs : w854558 d (fun s : S => w s) x := hrel x hx fun h =>
    (IntermediateField.transcendental_adjoin_iff.mpr ((hS.option_iff_transcendental x).mp h)) w183303
  have hgd : g + 1 < d := w331226 hG _
  set g2 := d * g + d ^ g + d + g with hg2
  have hm : ∀ β, w854558 (G g2) (fun s : S => w s) (m β) := by
    intro β
    refine (hR E' g2 ι).1 w (m β) (fun l => w968506 (by omega) (hwl l))
      ⟨∏ l, X l ^ (β l : ℕ), 1, w586498Aux05959 ?_ (w522420 β hw.2.1), w002415Aux05959 g2, by simp, by simp [m]⟩
    rw [hg2, mul_comm g d]
    omega
  set contMap := G g2 with hg3
  have h23 : g2 < contMap := w331226 hG _
  have hN : Fintype.card (ι → Fin d) ≤ g2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have := Nat.pow_le_pow_right (show 0 < d by omega) hw.2.1
    omega
  have saturatedFam : E'.FamA contMap m := ⟨by show Fintype.card S ≤ contMap; omega, by omega, hm⟩
  obtain ⟨c, hc, hxc⟩ := hSA E' contMap L (ι → Fin d) m x
    (fun s => IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩) saturatedFam (w968506 (by omega) hxs) w797950
  set sgAux2 := G contMap with w504046
  have ltTransPolyEqLt : contMap < sgAux2 := w331226 hG _
  have hq : ∀ β, w913216 (G sgAux2) (fun s : S => w s) (c β) := fun β =>
    hQLeB E' sgAux2 (c β) (by show Fintype.card S ≤ sgAux2; omega) (hc β).1 (hc β).2
  choose a b hab using hq
  set decayLog := G sgAux2 with w199096
  set N := Fintype.card (ι → Fin d) with hXEq_2
  have hA : BddDegA (decayLog + N * decayLog + g * d + N) (∑ β, (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) := by
    have := w418337 (g := decayLog + N * decayLog + g * d) Finset.univ (fun β : ι → Fin d => (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) fun β _ => by
      refine w586498Aux05959 ?_ (w248387Aux05959 (w248387Aux05959 (w903527 _ (hab β).1)
        (w524220Aux05959 _ _ fun β' _ => w903527 _ (hab β').2.1)) (w522420 β hw.2.1))
      have : (Finset.univ.erase β).card ≤ N := (Finset.card_erase_le).trans (by simp [hXEq_2])
      have := Nat.mul_le_mul_right decayLog this
      omega
    simpa [hXEq_2] using this
  have hB : BddDegA (N * decayLog) (∏ β, rename Subtype.val (b β)) := by
    simpa [hXEq_2] using w524220Aux05959 Finset.univ _ fun β _ => w903527 Subtype.val (hab β).2.1
  have h1 : g + 1 ≤ G g := w331226 hG g
  have w600512 : d ≤ G (G g) := hG.1 h1
  have hgB : g ≤ G (G g) := (Nat.le_succ g).trans (h1.trans (w331226 hG _).le)
  have h2 : g2 ≤ G (G (G g)) := by
    have := coeffLeCard hG w600512 hgB
    rw [hg2]
    omega
  have h3 : contMap ≤ G (G (G (G g))) := hG.1 h2
  have h4 : sgAux2 ≤ G (G (G (G (G g)))) := hG.1 h3
  have h5 : decayLog ≤ G (G (G (G (G (G g))))) := hG.1 h4
  set B := G (G (G (G (G (G g)))))
  have h2B : g2 ≤ B := by
    have := w331226 hG (G (G (G (G (G g)))))
    have := w331226 hG (G (G (G (G g))))
    have := w331226 hG (G (G (G g)))
    omega
  have hT : decayLog + N * decayLog + g * d + N ≤ G' g := by
    have hstepA := coeffLeCard hG (le_refl B) (le_refl B)
    have w808111 : B ≤ B ^ B := Nat.le_self_pow (by have := w331226 hG (G (G (G (G (G g))))); omega) B
    have hUnivGtGood_2 : N * decayLog ≤ B * B := Nat.mul_le_mul (by omega) h5
    have hDepBound : g * d ≤ g2 := by rw [hg2, mul_comm g d]; omega
    have h7 : G B ≤ G^[99] g := by
      have := Function.monotone_iterate_of_id_le (f := G) (fun b => (w331226 hG b).le)
        (show 7 ≤ 99 by norm_num) g
      exact this
    have := hL.2 g
    omega
  refine ⟨_, _, w586498Aux05959 hT hA, w586498Aux05959 ((by omega : N * decayLog ≤ decayLog + N * decayLog + g * d + N).trans hT) hB,
    ?_, ?_⟩
  · simp only [map_prod, aeval_rename]
    exact Finset.prod_ne_zero_iff.mpr fun β _ => (hab β).2.2.1
  · simp only [map_sum, map_mul, map_prod, aeval_rename, map_pow, aeval_X]
    rw [hxc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hb : aeval (w ∘ Subtype.val) (b β) * c β = aeval (w ∘ Subtype.val) (a β) := (hab β).2.2.2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β), ← hb]
    simp only [m]
    ring

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M33854 -/
/- FinsuppSingle · 用指数向量描述单项式代换，逐项验证权重以及系数所在的子空间。 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2

variable (p : ℕ)

def w790197 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (w650207 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def w603641 {s m : ℕ} (v : Fin s × Fin m) : w650207 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem w392052 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (w790197 p v : MvPolynomial (w650207 s m) R) = monomial (w603641 p v) 1 := by
  simp only [w790197, w603641, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
    mul_one]

theorem w581658 {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (w112940 p) (w603641 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [w603641, map_add, Finsupp.weight_apply, w112940, Fin.val_succ]
  ring

theorem w168500 {R : Type} [CommRing R] {s m : ℕ} (q : w632181 R s m) :
    bind₁ (w790197 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • w603641 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, w392052, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem w667347 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : w632181 R s m) (hq : ∀ b, q.coeff b ∈ V) (a : w650207 s m →₀ ℕ) :
    (bind₁ (w790197 p) q).coeff a ∈ V := by
  rw [w168500, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem w068628 {R : Type} [CommRing R] {s m W : ℕ} (q : w632181 R s m) (hW : PolyH (w944057 p) W q) :
    PolyH (w112940 p) (2 * W) (bind₁ (w790197 p) q) := by
  intro a ha
  rw [w168500] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, w581658, smul_eq_mul, smul_eq_mul, w944057]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition

theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w489867 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w516008 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w790197 p) q,
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w667347 p V q hq,
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w068628 p q hW, ?_⟩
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
  simp only [Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w790197, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w617962, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
end
end

/- P.M49865 -/
/- RangeNatDegree · 把单项式权重写为有限和，由此逐项提出共同的齐次因子。 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial

theorem w241581 {ι : Type} (d : ι → ℕ) (b : ι →₀ ℕ) :
    Finsupp.weight d b = ∑ v ∈ b.support, d v * b v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm]

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition

open MvPolynomial in
theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w808530 : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w877294 := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    rw [Finset.prod_congr rfl (fun v _ => (pow_mul (z i₀) (d v) (b v)).symm), Finset.prod_pow_eq_pow_sum,
      ← Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w241581, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← hG v, mul_pow]
  rw [hG', hz]
  ring
end
end

/- P.M89736 -/
section

end

/- P.M12989 -/
section

end

/- P.M52258 -/
section

end

/- P.M60818 -/
section

end
