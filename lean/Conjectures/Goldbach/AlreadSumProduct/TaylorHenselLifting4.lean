import Conjectures.Goldbach.AlreadSumProduct.TaylorHenselLifting2

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 通过泰勒展开逐次提升方程的解。 -/

/- P.M66857 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
    Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section PairComm
variable {σ : Type}
/-- 用有限和定义 supportCoeff_2。 -/ private def supportCoeff_2 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, supportCoeff (q.coeff k)
/-- 给出 supportCoeff_2 q 的等价表达式。 -/ private theorem supportCoeffEqCoeff_3 {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : supportCoeff_2 q = ∑ k ∈ t, supportCoeff (q.coeff k) := by
  unfold supportCoeff_2
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, supportCoeffEqZero]
/-- 估计 supportCoeff (q.coeff k) 的上界。 -/ private theorem supportCoeffBound_15 (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    supportCoeff (q.coeff k) ≤ supportCoeff_2 q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => supportCoeff (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, supportCoeffEqZero]
    exact Nat.zero_le _
/-- 估计 supportCoeff_2 (p + q) 的上界。 -/ private theorem supportCoeffBound_6 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (p + q) ≤ supportCoeff_2 p + supportCoeff_2 q := by
  classical
  rw [supportCoeffEqCoeff_3 (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    supportCoeffEqCoeff_3 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    supportCoeffEqCoeff_3 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact supportCoeffBound_3 _ _
/-- 估计 supportCoeff_2 (∑ i ∈ t, f i) 的上界。 -/ private theorem supportCoeffBound_4 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, supportCoeff_2 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 以 supportCoeff P 作为系数大小的上界。 -/ private theorem supportCoeffLeNatAbs_2 (n : ℕ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (Polynomial.monomial n P) ≤ supportCoeff P := by
  classical
  rw [supportCoeffEqCoeff_3 (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]
/-- 估计 supportCoeff_2 (p * q) 的上界。 -/ private theorem supportCoeffBound_8 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (p * q) ≤ supportCoeff_2 p * supportCoeff_2 q := by
  calc supportCoeff_2 (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, supportCoeff (p.coeff i) * supportCoeff (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (supportCoeffLeNatAbs_2 _ _).trans (supportCoeffBound_2 _ _)
    _ = supportCoeff_2 p * supportCoeff_2 q := by unfold supportCoeff_2; rw [Finset.sum_mul_sum]
/-- 规定 q.natDegree ≤ d 等条件。 -/ private def Sized (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ supportCoeff_2 q ≤ 2 ^ w
/-- 证明所给表示的规模界。 -/ private theorem Sized.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : Sized d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩
/-- 证明所给表示的规模界。 -/ private theorem Sized.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w p)
    (h' : Sized d' t' w' q) : Sized (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (supportCoeffBound_8 p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)
/-- 证明所给表示的规模界。 -/ private theorem sizedPoly {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : supportCoeff P ≤
    2 ^ w) :
    Sized 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (supportCoeffLeNatAbs_2 0 P).trans hw
/-- 归纳得所给表示的规模界。 -/ private theorem Sized.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t w q) (n :
    ℕ) :
    Sized (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using sizedPoly (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [supportCoeffEqOne]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge
/-- 证明所给表示的规模界。 -/ private theorem sizedAux_10 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBddDegreeCond g
    q) :
    Sized g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc supportCoeff_2 q = ∑ k ∈ Finset.range (g + 1), supportCoeff (q.coeff k) :=
        supportCoeffEqCoeff_3 fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]
/-- 证明外层次数与各系数的规模界。 -/ private theorem Sized.powLePowRightTwoPos_2 {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : NatDegreeBddDegreeCond B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((supportCoeffBound_15 q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩
/-- 估计 supportCoeff (rename f P) 的上界。 -/ private theorem supportCoeffBound_9 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    supportCoeff (rename f P) ≤ supportCoeff P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, supportCoeffLeNatAbs]
/-- 证明所给表示的规模界。 -/ private theorem Sized.sizedRename {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : Sized d t w q) : Sized d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [supportCoeffEqCoeff_3 (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact supportCoeffBound_9 _ _
/-- 化简左端为 1。 -/ private theorem supportCoeffEqOne_2 (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, supportCoeffLeNatAbs]
  rfl
end PairComm
section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}
/-- 取值为 Sum.map id Sum.inl。 -/ private def elimInr_28 (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl
/-- 取值为 q.map (rename (elimInr_28 η)).toRingHom。 -/ private def mvPolyAux_162 (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (elimInr_28 η)).toRingHom
/-- 取值为 ∏ j, X (Sum.inr (Sum.inr j)) ^ k j。 -/ private def mvPolyAux_432 (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j
/-- 用幂定义 mvPolyAux_387。 -/ private def mvPolyAux_387 (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (elimInr_28 η) dl ^ (g + 2) * mvPolyAux_432 (fun _ => g * g + g + 1)
/-- 用幂定义 polynomialMvPoly_4。 -/ private def polynomialMvPoly_4 (𝓜 : BinGauss γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  mvPolyAux_162 η (𝓜.el φ₁) ^ a₁ * mvPolyAux_162 η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (elimInr_28 η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      mvPolyAux_432 fun j => (k j + (g * g + g + 1 : ℕ)).toNat)
/-- 用首一多项式定义 mvPolyElim。 -/ private def mvPolyElim (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (b D g : ℕ) :
    UniformlyEncardCond γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := mvPolyAux_387 η 𝓜.dl g
  W := mvPolyAux_162 η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (polynomialMvPoly_4 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => polynomialMvPoly_4 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := polynomialMvPoly_4 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _
section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)
omit [Fintype η] in
/-- 证明两侧 derivationAux_2 的值相同。 -/ private theorem derivationEq_41 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationAux_2 c x (rename (elimInr_28 η) P) = derivationAux_2 c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ elimInr_28 η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [derivationAux_2, coe_eval₂Hom, eval₂_rename, h]
omit [Fintype η] in
/-- 证明两侧 evalDerivation 的值相同。 -/ private theorem evalDerivationEq (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation c x Θ (mvPolyAux_162 η q) = evalDerivation c (fun l => x (.inl l)) Θ q := by
  unfold evalDerivation mvPolyAux_162
  rw [Polynomial.eval₂_map, show (derivationAux_2 c x).comp (rename (elimInr_28 η)).toRingHom =
    derivationAux_2 c (fun l => x (.inl l)) from RingHom.ext fun P => derivationEq_41 c x P]
/-- 给出 derivationAux_2 c x (mvPolyAux_432 k) 的等价表达式。 -/ private theorem derivationEqInr (k : η → ℕ) : derivationAux_2 c x (mvPolyAux_432 k) = ∏ j, x (.inr j) ^ k j := by
  simp only [mvPolyAux_432, map_prod, map_pow, derivationAux_2, eval₂Hom_X', Sum.elim_inr]
/-- 证明两侧 derivationAux_2 的值相同。 -/ private theorem derivationEq_39 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    derivationAux_2 c x (mvPolyAux_387 η dl g) =
      derivationAux_2 c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [mvPolyAux_387, map_mul, map_pow, derivationEq_41, derivationEqInr]
omit [Fintype η] in
/-- 给出 evalDerivation c x Θ (p * q) 的等价表达式。 -/ private theorem mulEq_228 (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    evalDerivation c x Θ (p * q) = evalDerivation c x Θ p * evalDerivation c x Θ q := Polynomial.eval₂_mul _ _
omit [Fintype η] in
/-- 给出 evalDerivation c x Θ (p ^ n) 的等价表达式。 -/ private theorem powEq_116 (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    evalDerivation c x Θ (p ^ n) = evalDerivation c x Θ p ^ n := Polynomial.eval₂_pow _ _ _
omit [Fintype η] in
/-- 给出 evalDerivation c x Θ (Polynomial.C P) 的等价表达式。 -/ private theorem evalDerivationEqDerivation_2 (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    evalDerivation c x Θ (Polynomial.C P) = derivationAux_2 c x P := Polynomial.eval₂_C _ _
variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx
omit [Fintype η] in
/-- 化简左端为 x (.inr j) ^ (k j + M).toNat。 -/ private theorem inrEq_13 {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]
/-- 给出 evalDerivation 的计算公式。 -/ private theorem derivationEq_18 (𝓜 : BinGauss γ s Φ Unit) (g : ℕ)
    (hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f = evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) : S)) := by
  have hprodA : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (inrEq_13 x u hx k hk j).symm
  have hK : derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ a₁ * derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [polynomialMvPoly_4, mulEq_228, mulEq_228, powEq_116, powEq_116, evalDerivationEqDerivation_2, evalDerivationEq,
    evalDerivationEq, map_mul, map_pow, derivationEq_41, derivationEqInr, derivationEq_39, ←
        hvAux, ← hvAux,
    hprodA, hK]
  ring
variable [Fintype ψ] [Fintype ζ]
/-- 给出 evalDerivation 的计算公式。 -/ private theorem evalDerivationEqDerivation_3 (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.CardAbs g)
    (algebraMapAux_157 : b + D ≤ g)
    (hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f = evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    evalDerivation c x Θ ((mvPolyElim 𝓜 𝒞 b D g).β f) =
      derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) * 𝒞.mvPolyAux_81 b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have hpowA : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) hk]
  unfold WittVectorData.mvPolyAux_81 WittVectorData.mvP4 wittVector_13
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hpowA]
  ring
/-- 给出 evalDerivation 的计算公式。 -/ private theorem evalDerivationEqDerivation_4 (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.CardAbs g)
    (hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f = evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    evalDerivation c x Θ ((mvPolyElim 𝓜 𝒞 b D g).z f i) =
      derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) * 𝒞.elimEvalEq 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change evalDerivation c x Θ ((𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.evalE2 v u
      f.1 i
    unfold WittVectorData.evalE2
    cases hz : 𝒞.z f.1 i with
    | none => simp [evalDerivation]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) hk, wittVector_13]
      ring
  · cases o with
    | none =>
      change evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv f.2))
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change evalDerivation c x Θ (polynomialMvPoly_4 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) h0]
      simp
end Values
end Construction
section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}
omit [Fintype γ] [Fintype Φ] in
/-- 以 ∑ j, k j 作为总次数的上界。 -/ private theorem mvPolyAux_405 (k : η → ℕ) :
    (mvPolyAux_432 (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))
omit [Fintype γ] [Fintype Φ] in
/-- 以 1 作为系数大小的上界。 -/ private theorem supportCoeffMvPoly (k : η → ℕ) : supportCoeff (mvPolyAux_432 (γ := γ) (s := s) k) ≤ 1 :=
  (supportCoeffBound_5 _ _).trans ((Finset.prod_le_prod fun j _ =>
    (supportCoeffBound_7 _ _).trans (by rw [supportCoeffEqOne_2, one_pow])).trans (by rw [Finset.prod_const_one]))
/-- 证明所列各项总次数条件。 -/ private theorem renameLeSupportCoeff (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (elimInr_28 η) 𝓜.dl ^ r * mvPolyAux_432 k).totalDegree ≤ r * g + ∑ j, k j ∧
      supportCoeff (rename (elimInr_28 η) 𝓜.dl ^ r * mvPolyAux_432 k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans constructionAux.2.1.1))) (mvPolyAux_405
        k)), ?_⟩
  calc _ ≤ supportCoeff (rename (elimInr_28 η) 𝓜.dl ^ r) * supportCoeff (mvPolyAux_432 (γ := γ) (s := s) k) :=
      supportCoeffBound_2 _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((supportCoeffBound_7 _ _).trans
        (Nat.pow_le_pow_left ((supportCoeffBound_9 _ _).trans constructionAux.2.1.2) r)) (supportCoeffMvPoly k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]
/-- 证明所给表示的规模界。 -/ private theorem sizedToNat (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Sized (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hOneEq_13 : ∀ f, Sized g g (2 * g) (mvPolyAux_162 η (𝓜.el f)) := fun f =>
    (sizedAux_10 (constructionAux.2.2.2.1 f)).sizedRename _
  have hC := renameLeSupportCoeff 𝓜 constructionAux (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((hOneEq_13 φ₁).pow a₁).mul ((hOneEq_13 φ₂).pow a₂)).mul (sizedPoly hC.1 hC.2)
/-- 证明外层次数与各系数的规模界。 -/ private theorem toNatSumLeSum (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    NatDegreeBddDegreeCond (8 * (g + 2) ^ 3) (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (sizedToNat 𝓜 constructionAux φ₁ a₁ φ₂ a₂ k).powLePowRightTwoPos_2 ?_ ?_ ?_ <;> omega
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_31 (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBddDegreeCond g 𝓜)
    (hη : Fintype.card η ≤ g) : BddDegA (8 * (g + 2) ^ 3) (mvPolyAux_387 η 𝓜.dl g) := by
  have h := renameLeSupportCoeff (η := η) 𝓜 constructionAux (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩
end Bounds
/-- 证明外层次数与各系数的规模界。 -/ private theorem boundedDegree_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    NatDegreeBddDegreeCond a q)
    (hab : a ≤ b) : NatDegreeBddDegreeCond b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩
/-- 证明 8 * (g + 2) ^ 3 ≤ G' g。 -/ private theorem sqrtLeExp {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, hcastAux⟩, hiterImpl⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold arithmeticAux; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (hcastAux y)
  have hitAux : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hself _)
  have h8Aux : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have h6Aux : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ h8Aux
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) h6Aux
    _ ≤ arithmeticAux a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := hcastAux g
    _ ≤ G (G^[8] g) := hmono (hitAux 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hiterImpl g
/-- 证明在放宽增长界后成立的估计。 -/ theorem hstepCard : IntermediateFieldSubmodMatrixData ModelPrimeCond := by
  intro a G G' hstepA γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g constructionAux h𝒞 algebraMapAux_157
  have hN := sqrtLeExp hstepA g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨mvPolyElim 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := boundedDegreeMvPoly_31 𝓜 constructionAux hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((sizedAux_10 constructionAux.2.2.1).sizedRename _).powLePowRightTwoPos_2 (by omega) (by omega) hg
  · refine boundedDegree_7 ?_ hN
    rcases i with i | _ | φ
    · change NatDegreeBddDegreeCond _ ((𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => by simp
    · exact toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => by simp
  · refine boundedDegree_7 (toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) = 0
      rw [derivationEq_39, h0, zero_pow (by omega), zero_mul]
    have hW' : evalDerivation c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (evalDerivationEq c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => evalDerivation c (fun l => x (.inl l)) Θ (𝓜.el f) /
      derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change evalDerivation c x Θ (Polynomial.derivative (mvPolyAux_162 η 𝓜.W)) ≠ 0
    rw [mvPolyAux_162, Polynomial.derivative_map, ← mvPolyAux_162, evalDerivationEq]
    exact h1.ne_zero
  · intro p _ n e c hfam
    obtain ⟨m, A, P, h, hh, hdegAux, setAux_2, hsum⟩ := hfam
    choose R hR hRP using fun i => (setAux_2 i).2
    refine ⟨m, A, R, h, hh, hdegAux, fun i => ⟨(setAux_2 i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    have hValEqOne : IsUnit (derivationAux_2 c' x (mvPolyAux_387 η 𝓜.dl g)) := WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have hIsUnitEq := hValEqOne
    rw [derivationEq_39] at hIsUnitEq
    have hdl : IsUnit (derivationAux_2 c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) hIsUnitEq
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) hIsUnitEq
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : Pt p Φ S := fun f => ↑hdl.unit⁻¹ * evalDerivation c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have hvAux : ∀ f, derivationAux_2 c' (fun l => x (.inl l)) 𝓜.dl * v f =
        evalDerivation c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have hptAux : IsPointWittVectorCond 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (evalDerivationEq c' x Θ 𝓜.W).symm.trans hW, hvAux⟩
    refine ⟨fun i => ev (PFC p) _ v (P i), fun i f => ?_, hsum S _ Θ v hptAux⟩
    change ev (PFC p) _ v (P i) = _
    rw [hRP i f S _ Θ v u hptAux]
    have hAevalEqMultiset : β f = 𝒞.mvPolyAux_81 b D v u f :=
      hValEqOne.mul_left_cancel ((hβ f).trans (evalDerivationEqDerivation_3 c' x u hx Θ v 𝓜 𝒞 h𝒞 algebraMapAux_157 hvAux f))
    have hAlgIndependentGt : ∀ i, Z f i = 𝒞.elimEvalEq 𝓜.inv v u f i := fun i => by
      have h1 : derivationAux_2 c' x (mvPolyAux_387 η 𝓜.dl g) * Z f i = evalDerivation c' x Θ ((mvPolyElim 𝓜 𝒞 b D
          g).z f i) :=
        hZImpl f i
      rw [evalDerivationEqDerivation_4 c' x u hx Θ v 𝓜 𝒞 h𝒞 hvAux f i] at h1
      exact hValEqOne.mul_left_cancel h1
    have hSubsetEq : Z f = 𝒞.elimEvalEq 𝓜.inv v u f := funext hAlgIndependentGt
    rw [hAevalEqMultiset, hSubsetEq]
  · intro F _ c t ϑ v u hP x
    have hdl : derivationAux_2 c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have hvAux : ∀ f, derivationAux_2 c (fun l => x (.inl l)) 𝓜.dl * v f =
        evalDerivation c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : derivationAux_2 c x (mvPolyAux_387 η 𝓜.dl g) ≠ 0 := by
      rw [derivationEq_39]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (evalDerivationEq c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [evalDerivationEqDerivation_4 c x u hx ϑ v 𝓜 𝒞 h𝒞 hvAux f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [evalDerivationEqDerivation_3 c x u hx ϑ v 𝓜 𝒞 h𝒞 algebraMapAux_157 hvAux f]
      exact mul_div_cancel_left₀ _ hD0
end Arithmetic.V.SubIffFam
end
end

/- P.M24880 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm
    Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
/-- 证明 (1 : psIdl K dep) ∈ smDep p dep K ω 0。 -/ private theorem depMembership_8 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [show (1 : psIdl K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, idlEqP, map_zero]
/-- 证明 Q ∈ smDep p dep K ω y。 -/ private theorem depBound {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans h
/-- 证明左端属于 smDep p dep K 1 (natBd p v)。 -/ private theorem depMembership_6 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : inrE dep) :
    (X v : psIdl K dep) ∈ smDep p dep K 1 (natBd p v) := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 归纳得 ∏ w ∈ s, f w ^ e w 属于右端集合。 -/ private theorem prodMemDep_3 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → psIdl K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ smDep p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ smDep p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_8 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mulDep (powDep (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))
/-- 证明 bind₁ φ R ∈ smDep p natural37 K 1 γ。 -/ private theorem bindMembership {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ}
    {K : Type} [CommRing K] (φ : inrE dep → psIdl K natural37) (hφ : ∀ w, φ w ∈ smDep p natural37 K 1 (natBd p w))
    {γ : ℝ} {R : psIdl K dep} (hR : R ∈ smDep p dep K 1 γ) : bind₁ φ R ∈ smDep p natural37 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (depIffSupp.1 hR a ha)
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
/-- 证明 ev K dep z (C c) = algebraMap K S c。 -/ private theorem powerSeriesEqAeval {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _
/-- 化简左端为 1。 -/ private theorem powEqOne_12 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring
/-- 证明 ∑ l, α l ≤ d。 -/ private theorem sumLeD {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG
/-- 取值为 ⟨(i, j), h⟩。 -/ private def coordVar {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : inrE fun _ : ι => n := ⟨(i, j), h⟩
section PrimeCharPCond_18
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
/-- 证明给定元素属于指定的滤过层。 -/ private theorem coordMemPow {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (coordVar i 0 hn) : psIdl K fun _ : ι => n) ∈
      smDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : natBd p (coordVar i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [natBd, coordVar]
  rw [← e]
  exact depMembership_6 _
omit [Fact p.Prime] in
/-- 化简左端为 (z i).coeff 0。 -/ private theorem coordEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : Pt p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (coordVar i 0 hn)) = (z i).coeff 0 := by
  rw [depEqCoeff]
  rfl
/-- 用有限和定义 depthAux_2。 -/ private def depthAux_2 {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    psIdl K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (coordVar l 0 hn) ^ α l
omit [Fact p.Prime] in
/-- 给出 ev K _ z (depthAux_2 hn G) 的等价表达式。 -/ private theorem subfieldEqDerivation {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : Pt p κ S) :
    ev K _ z (depthAux_2 hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [depthAux_2, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]
/-- 证明 depthAux_2 hn G ^ p ^ (n - 1) 属于右端集合。 -/ private theorem depthMembership {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    depthAux_2 hn G ^ p ^ (n - 1) ∈ smDep p (fun _ : κ => n) K 1 d := by
  have h1 : depthAux_2 hn G ∈
      smDep p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 Finset.univ
      (fun l => X (coordVar l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sumLeD hG hα) (by positivity)
  refine depBound (powDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]
/-- 用有限和定义 polynomialMvPoly_35。 -/ private def polynomialMvPoly_35 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    psIdl K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (coordVar (.inr (some l)) 0 hn) ^ α l) *
    X (coordVar (.inr none) 0 hn) ^ (d - ∑ l, α l)
omit [Fact p.Prime] in
/-- 将左端的代入值写成右端的有限和。 -/ private theorem supportAlgebraMap {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : Pt p (ζ ⊕ Option Φ) S) :
    ev K _ z (polynomialMvPoly_35 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [polynomialMvPoly_35, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]
/-- 证明给定元素属于指定的滤过层。 -/ private theorem submodSumMem {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    polynomialMvPoly_35 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : polynomialMvPoly_35 (ζ := ζ) hn d G ∈
      smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sumLeD hG hα
    have hP := prodMemDep_3 (p := p) Finset.univ
      (fun l => (X (coordVar (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        psIdl K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow (p := p) hn _
    have hX := powDep (coordMemPow (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have hdimLe_2 := mulDep hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (depBound hdimLe_2 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine depBound (powDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]
end PrimeCharPCond_18
/-- 化简左端为 aeval x G。 -/ private theorem supportEqAeval {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sumLeD hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]
/-- 由 bind₁ 构造 bindElimInr。 -/ private def bindElimInr {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : psIdl K fun _ : ζ => n) :
    psIdl K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : inrE (fun _ : ζ => n) => X (coordVar (.inl w.1.1) w.1.2 w.2)) R
/-- 证明两侧 ev 的值相同。 -/ private theorem inlAeval_2 {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p (ζ ⊕ Option Φ) S) (R : psIdl K fun _ : ζ => n) :
    ev K _ z (bindElimInr (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _
/-- 证明给定元素属于指定的滤过层。 -/ private theorem bindMembershipCoord {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 γ) :
    bindElimInr (Φ := Φ) K R ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bindMembership _ (fun w => ?_) hR
  have e : natBd p (coordVar (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = natBd p w := by
    simp only [natBd, coordVar]
  rw [← e]
  exact depMembership_6 _
section diffAux_2
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
/-- 用有限积定义 emptyAux_2。 -/ private def emptyAux_2 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat
/-- 取值为 y (.inl μ.1) * emptyAux_2 y μ.2。 -/ private def inlEmpty {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * emptyAux_2 y μ.2
/-- 用幂定义 inlEmptyInl。 -/ private def inlEmptyInl {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  inlEmpty y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D
/-- 用积定义 elimInlEmpty。 -/ private def elimInlEmpty {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (inlEmpty y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))
/-- 给出 φ (emptyAux_2 y e) 的等价表达式。 -/ private theorem emptyEq_8 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (emptyAux_2 y e) = emptyAux_2 (fun l => φ (y l)) e := by
  simp only [emptyAux_2, map_prod, map_mul, map_pow]
/-- 给出 φ (inlEmpty y μ) 的等价表达式。 -/ private theorem inlEmptyEq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (inlEmpty y μ) = inlEmpty (fun l => φ (y l)) μ := by
  simp only [inlEmpty, map_mul, emptyEq_8]
/-- 给出 φ (inlEmptyInl 𝒞 b D y f) 的等价表达式。 -/ private theorem mapMulMapPowGt {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (inlEmptyInl 𝒞 b D y f) = inlEmptyInl 𝒞 b D (fun l => φ (y l)) f := by
  simp only [inlEmptyInl, map_mul, map_pow, inlEmptyEq]
/-- 给出 φ (elimInlEmpty 𝒞 inv y f i) 的等价表达式。 -/ private theorem arithmeticGt_9 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (elimInlEmpty 𝒞 inv y f i) = elimInlEmpty 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [elimInlEmpty, h, inlEmptyEq]
  · simp [elimInlEmpty]
  · simp [elimInlEmpty]
/-- 化简左端为 ((∏ j, u j ^ e j : Wˣ) : W)。 -/ private theorem emptyEqProd {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    emptyAux_2 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
/-- 化简左端为 𝒞.mvPolyAux_81 b D v u f。 -/ private theorem elimEqMvPoly {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    inlEmptyInl 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.mvPolyAux_81 b D v u f := by
  simp only [inlEmptyInl, inlEmpty, emptyEqProd, Sum.elim_inl, WittVectorData.mvPolyAux_81, WittVectorData.mvP4,
    wittVector_13]
/-- 化简左端为 𝒞.elimEvalEq inv v u f。 -/ private theorem elimEq_38 {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    elimInlEmpty 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.elimEvalEq inv v u f := by
  have hm : inlEmpty (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      wittVector_13 v u :=
    funext fun μ => by simp only [inlEmpty, emptyEqProd, Sum.elim_inl, wittVector_13]
  funext i
  rcases i with i | o
  · simp only [elimInlEmpty, WittVectorData.elimEvalEq, WittVectorData.evalE2, Sum.elim_inl, hm]
  · simp only [elimInlEmpty, WittVectorData.elimEvalEq, Sum.elim_inr, Sum.elim_inl]
end diffAux_2
/-- 证明条件 AevalCond_2。 -/ private theorem wittVectorGt {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : AevalCond_2 I c) :
    AevalCond_2 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm
/-- 化简左端为 1。 -/ private theorem coeffEqOne_7 {γ Φ : Type} {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c) {S : Type} [CommRing S] [Algebra (PFC p) S]
    {T : Pt p (Fin s) S} {Θ : WittVector p S} {v : Pt p Φ S} (h : IsPointWittVectorCond 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (wittVectorGt (WittVector.map (algebraMap (PFC p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]
/-- 给出 (x ^ b * y ^ D).coeff 0 的等价表达式。 -/ private theorem coeffEq_106 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]
/-- 证明 x.coeff 0 = y.coeff 0。 -/ private theorem coeffEq_84 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this
/-- 证明条件 WittVectorCond_5。 -/ theorem hCompSubring : WittVectorCond_5 := by
  intro hComp hGNotMemIdeal γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc hBallMem3
  classical
  obtain ⟨m, hSubringHComp, hF, hA, srAux7, carrier19, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : AevalCondIsUnitCond 𝓜 I := hV.1
  have hq0Aux : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold InjectiveAlgeCond at hBallMem3
  choose Q hQ using fun i => hBallMem3 (hSubringHComp i) (srAux7 i) (carrier19 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : MatCoeffCarrier (PFC p) n Φ := ∑ j, depthAux_2 hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let subalgebraEnd_3 : ψ × Φ → psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, polynomialMvPoly_35 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      bindElimInr (Φ := Φ) (PFC p) (R j f.1) ^ b
  have hPdeg : P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => depBound (mulDep
      (depthMembership hn (Γ j) (2 * g) (hrep j).2.2.1) (powDep (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have hDegLeMul : ∀ f, subalgebraEnd_3 f ∈
      smDep p (fun _ : ζ ⊕ Option Φ => n) (PFC p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => depBound (mulDep
      (submodSumMem hn (2 * g) (Γ j) (hrep j).2.2.1)
      (powDep (bindMembershipCoord (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have hPolyEq_11 : ∀ {S : Type} [CommRing S] [Algebra (PFC p) S] (v : Pt p Φ S), ev (PFC p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (PFC p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, subfieldEqDerivation]
  have hSubfieldEq_13 : ∀ i, ev (PFC p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (PFC p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [hPolyEq_11, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow hq0Aux, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hSubfieldDistinct : ∀ i, ev (PFC p) _ (vr i) P ≠ 0 := fun i => by
    rw [hSubfieldEq_13]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have htrAux : ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] (v' : Pt p Φ Ω') (i : Fin m)
      (χ : hSubringHComp i →ₐ[PFC p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : hSubringHComp i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have hPNeBot : InjectiveCond_3 𝓜 p n c P := by
    intro Ω' _ _ T' carrierA v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierA v' hW hinj
    have hz : ev (PFC p) (fun _ : Φ => n) (Pt.map (χ : hSubringHComp i →+* Ω') (vr i)) = ev (PFC p) _ v' :=
      evalId5L fun l => htrAux Ω' v' i χ hχ l
    rw [← hz, ← sfE]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : hSubringHComp i →+* Ω'))).2 (hSubfieldDistinct i)
  let U := aevalId p (fun _ : Φ ⊕ η ⊕ η => n) (PFC p)
  let Diff : ψ × Φ → MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (PFC p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (inlEmptyInl 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)
  have dvdTrans_3 : ∀ f {S : Type} [CommRing S] [Algebra (PFC p) S] (x : Pt p (Φ ⊕ η ⊕ η) S),
      ev (PFC p) _ x (Diff f) = ev (PFC p) _ (fun l => x (.inl l)) P -
        (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
    intro f S _ _ x
    set φ := ev (PFC p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => wittVecE2 (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := PFC p) x l
    have h1 : φ (ev (PFC p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (PFC p) _ (fun l => x (.inl l)) P := by
      rw [sfE]
      exact DFunLike.congr_fun (evalId5L fun l => hU (.inl l)) P
    have h2 : φ ((inlEmptyInl 𝒞 b (2 * g) U f).coeff 0) = (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) →+* S)
        (inlEmptyInl 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, mapMulMapPowGt]
      refine coeffEq_84 hn ?_
      rw [mapMulMapPowGt 𝒞 (WittVector.truncate n), mapMulMapPowGt 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)) =
        ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
      rw [sfE]
      refine DFunLike.congr_fun (evalId5L fun i => ?_) (subalgebraEnd_3 f)
      change WittVector.truncate n (WittVector.map _ (elimInlEmpty 𝒞 𝓜.inv U f i)) = _
      rw [arithmeticGt_9, arithmeticGt_9 𝒞 (WittVector.truncate n),
        arithmeticGt_9 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, hPNeBot, fun f => ⟨subalgebraEnd_3 f, hDegLeMul f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] T' carrierA (v' : Pt p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), IsPointWittVectorCond 𝓜 p c T' carrierA v' →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T') → ev (PFC p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' carrierA v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierA v' hW' hinj
    let _ : Algebra (hSubringHComp i) Ω' := (χ : hSubringHComp i →+* Ω').toAlgebra
    have : IsScalarTower (PFC p) (hSubringHComp i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (PFC p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (PFC p) _ (Sum.elim (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine evalId5L fun l => ?_
      rcases l with l | l
      · exact (htrAux Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, dvdTrans_3, sub_eq_zero, elimEqMvPoly, elimEq_38]
    simp only [Sum.elim_inl]
    have hAlgebraMapEq_98 : ∀ l, (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0 =
        algebraMap (hSubringHComp i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) f.2).coeff 0 *
        (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [hAlgebraMapEq_98, hAlgebraMapEq_98, ← map_mul, coeffEqOne_7 hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (hSubringHComp i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [hAlgebraMapEq_98]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [hPolyEq_11, WittVectorData.mvPolyAux_81, coeffEq_106]
    simp only [subalgebraEnd_3, map_sum, map_mul, map_pow, supportAlgebraMap, inlAeval_2, Finset.mul_sum,
      WittVectorData.elimEvalEq, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      supportEqAeval (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (PFC p) _ (Pt.map (algebraMap (hSubringHComp j) Ω') (vr j)) (Q j) =
          algebraMap (hSubringHComp j) Ω' (ev (PFC p) _ (vr j) (Q j)) :=
        (sfE (IsScalarTower.toAlgHom (PFC p) (hSubringHComp j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', mvPolyIteratedPreimage]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow hq0Aux, zero_mul, zero_mul]
  have hz := hGNotMemIdeal γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [dvdTrans_3, sub_eq_zero, elimEqMvPoly, elimEq_38] at hz
  simp only [Sum.elim_inl] at hz
  rw [mvPolyIteratedPreimage]
  exact hz
end Arithmetic.V.SubIffFam
end
end

/- P.M28392 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
omit [Fact p.Prime] in
/-- 给出 idlEqP p ω (a + b) 的等价表达式。 -/ private theorem addEq_99 (ω : ι → ℝ) (a b : ProjH dep) : idlEqP p ω (a + b) = idlEqP p ω a + idlEqP p ω b
    := by
  simp [idlEqP, map_add]
/-- 证明 Q ∈ smDep p dep K ω y。 -/ private theorem qMemDep_3 {ω : ι → ℝ} {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x
    ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans h
/-- 证明 P * Q ∈ smDep p dep K ω (x + y)。 -/ private theorem mulMemDep_12 {ω : ι → ℝ} {x y : ℝ} {P Q : psIdl K dep} (hP : P ∈ smDep p dep K ω x)
    (hQ : Q ∈ smDep p dep K ω y) : P * Q ∈ smDep p dep K ω (x + y) := by
  classical
  rw [depIffSupp] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [addEq_99]
  exact add_le_add (hP b hb) (hQ c hc)
/-- 证明 (1 : psIdl K dep) ∈ smDep p dep K ω 0。 -/ private theorem depMembership_2 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  rw [depIffSupp]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [idlEqP]
/-- 归纳得 P ^ k ∈ smDep p dep K ω (k * x)。 -/ private theorem powMemDep_6 {ω : ι → ℝ} {x : ℝ} {P : psIdl K dep} (hP : P ∈ smDep p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ smDep p dep K ω (k * x) := by
  induction k with
  | zero => simpa using depMembership_2 ω
  | succ k ih =>
    rw [pow_succ]
    have h := mulMemDep_12 ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h
/-- 证明 (X v : psIdl K dep) 属于右端集合。 -/ private theorem depMembership_21 (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep p dep K ω (ω v.1.1 *
    natBd p v) := by
  rw [depIffSupp]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
omit [Fact p.Prime] in
/-- 证明 idlEqP 非负。 -/ private theorem unfoldFinsuppLe_2 (a : ProjH dep) : 0 ≤ idlEqP p (1 : ι → ℝ) a := by
  unfold idlEqP
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, natBd]; positivity) _
end Degrees
section Growth
variable {a : ℕ} {G : ℕ → ℕ}
/-- 证明 (x + 2) ^ 2 ≤ G x。 -/ private theorem powBoundAux_177 (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = arithmeticAux a x := rfl
    _ ≤ G x := hG.2 x
/-- 证明 u + v + u * v ≤ G z。 -/ private theorem addBound_247 (hG : MonotoneCond a G) {u v z : ℕ} (hu : u ≤ z) (hvAux : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := powBoundAux_177 hG z
  nlinarith [Nat.mul_le_mul hu hvAux]
/-- 证明 G^[i] x ≤ G^[j] y。 -/ private theorem powBoundAux_6 (hG : MonotoneCond a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hstepA : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := powBoundAux_177 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hstepA _ _)
/-- 证明 G x ≤ G^[i + 1] y。 -/ private theorem powBoundAux_386 (hG : MonotoneCond a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h
end Growth
section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}
/-- 证明条件 AevalCond_2。 -/ private theorem wittEvaluationAfterBaseChange {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (PFC p)} (hc :
    AevalCond_2 I c)
    (S : Type) [CommRing S] [Algebra (PFC p) S] :
    AevalCond_2 I fun g => WittVector.map (algebraMap (PFC p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (PFC p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _
end Points
section sectionsAux_3
variable {a : ℕ} {G : ℕ → ℕ}
/-- 证明 (a + x + 2) ^ 4 ≤ G x。 -/ private theorem powBoundAux_396 (hG : MonotoneCond a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = arithmeticAux a x := rfl
    _ ≤ G x := hG.2 x
/-- 证明 u ≤ G^[j] x。 -/ private theorem xLePow_4 (hG : MonotoneCond a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (powBoundAux_6 hG hij le_rfl)
/-- 证明 u + v ≤ G^[i + 1] x。 -/ private theorem addLeMax (hG : MonotoneCond a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hvAux : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := addBound_247 hG hu hvAux
  rw [Function.iterate_succ_apply']
  omega
/-- 证明 u * v ≤ G^[i + 1] x。 -/ private theorem mulLeMax_2 (hG : MonotoneCond a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hvAux : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := addBound_247 hG hu hvAux
  rw [Function.iterate_succ_apply']
  omega
/-- 证明 x ≤ G^[i] x。 -/ private theorem xLePow_23 (hG : MonotoneCond a G) (i x : ℕ) : x ≤ G^[i] x :=
  powBoundAux_6 hG (Nat.zero_le i) le_rfl
end sectionsAux_3
section ForAllDataFrameCond_3
variable {γ Φ : Type} {s : ℕ}
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree_53 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 证明外层次数与各系数的规模界。 -/ private theorem boundedDegree_57 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : NatDegreeBddDegreeCond g q) : NatDegreeBddDegreeCond g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree_53 h (hq.2 k)⟩
/-- 证明条件 IsAdmissible g' 𝓜 I。 -/ private theorem isAdmissibleAux_4 [Fintype γ] [Fintype Φ] {𝓜 : BinGauss γ s Φ Unit} {I : Ideal (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : IsAdmissible g 𝓜 I) (h : g ≤ g') : IsAdmissible g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, boundedDegree_53 h hV.2.2.2.1, boundedDegree_57 h hV.2.2.2.2.1,
    fun f => boundedDegree_57 h (hV.2.2.2.2.2.1 f), fun β => boundedDegree_53 h (hV.2.2.2.2.2.2
        β)⟩
/-- 以 F.totalDegree 作为总次数的上界。 -/ private theorem evalLeTotalDegree {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd
end ForAllDataFrameCond_3
section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : WittVectorData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PFC p)}
/-- 取值为 ⟨(l, 0), hn⟩。 -/ private def elimInrDep_8 {ι : Type} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩
/-- 证明给定元素属于指定的滤过层。 -/ private theorem subfieldMembership_3 {ι : Type} (hn : 0 < n) (l : ι) :
    (X (elimInrDep_8 hn l) : MatCoeffCarrier (PFC p) n ι) ∈ smDep p (fun _ : ι => n) (PFC p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := depMembership_21 (p := p) (K := PFC p) (1 : ι → ℝ) (elimInrDep_8 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, natBd, elimInrDep_8, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]
/-- 证明 (x ^ k).coeff 0 = x.coeff 0 ^ k。 -/ private theorem coeffEq_4 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k
/-- 证明条件 WittVectorMvPolyCond。 -/ private theorem arithmeticAux_152 {b D k k' : ℕ} {P : MatCoeffCarrier (PFC p) n Φ} (hP : WittVectorMvPolyCond 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : WittVectorMvPolyCond 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, hvAux⟩ := hP f
  ⟨R, qMemDep_3 hR (by exact_mod_cast hk), hvAux⟩
/-- 证明含幂的等式。 -/ private theorem powEq_157 {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key
/-- 证明条件 WittVectorMvPolyCond。 -/ private theorem oneLePowOut_2 (hn : 0 < n) (hH : AevalCondIsUnitCond 𝓜 I) (hc : AevalCond_2 I c) {b D
    k : ℕ}
    {P : MatCoeffCarrier (PFC p) n Φ} (hP : WittVectorMvPolyCond 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ} (hir : i ≤ r) :
    WittVectorMvPolyCond 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (elimInrDep_8 hn a₁) - X (elimInrDep_8 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, hValueEqZero_16⟩ := hP f
  have hq1Aux : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hPowEqLeMulOfPosRight : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r hq1Aux)
  let Z : Option Φ → MatCoeffCarrier (PFC p) n (ζ ⊕ Option Φ) := fun o => X (elimInrDep_8 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => subfieldMembership_3 (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := mulMemDep_12 hR (mulMemDep_12 (powMemDep_6 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (powMemDep_6 (hw none) (r * p ^ (n - 1) - i)))
    refine qMemDep_3 h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub hPowEqLeMulOfPosRight]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u hptAux
    have hinv := (hH _ _ T Θ v (wittEvaluationAfterBaseChange hc S) hptAux.1 hptAux.2.1 hptAux.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' hPowEqLeMulOfPosRight).symm⟩
    rw [map_mul, map_pow, map_sub, hValueEqZero_16 S T Θ v u hptAux, hN, Nat.add_sub_cancel_left]
    simp only [mvPolyIteratedPreimage, WittVectorData.mvPolyAux_81, WittVectorData.elimEvalEq, WittVector.mul_coeff_zero,
        coeffEq_4, Z,
      map_mul, map_pow, map_sub, depEqCoeff]
    simp only [elimInrDep_8, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact powEq_157 _ _ _ _ _ _ _ _ _ _ _ hN hYW
end Sections
section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}
/-- 用代入值定义 mvPolySubfield_7。 -/ private def mvPolySubfield_7 (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p)) (q : ℕ) : MvPolynomial (Fin
    s) (PFC p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl
/-- 以 𝓜.dl.totalDegree 作为总次数的上界。 -/ private theorem totalDegreeBound_16 (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p)) (q : ℕ) :
    (mvPolySubfield_7 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  evalLeTotalDegree _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]
/-- 给出代入值的等价表达式。 -/ private theorem subfieldEqAeval (hn : 0 < n) {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (PFC p)) :
    ev (PFC p) (fun _ : Fin s => n) T (grpOver p (fun _ : Fin s => n) (PFC p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (PFC p) (fun _ : Fin s => n) T).comp (grpOver p (fun _ : Fin s => n) (PFC p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (aevalId p (fun _ : Fin s => n) (PFC p) l).coeff 0 = X (elimInrDep_8 hn l) := by
      simp [aevalId, hn, elimInrDep_8]
    rw [hu, depEqCoeff]
    rfl
  exact DFunLike.congr_fun this h
/-- 给出代入值的等价表达式。 -/ private theorem subfieldEqDerivation_2 (hn : 0 < n) (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p)) {S
    : Type}
    [CommRing S] [Algebra (PFC p) S] [CharP S p] (T : Pt p (Fin s) S) :
    ev (PFC p) (fun _ : Fin s => n) T (grpOver p (fun _ : Fin s => n) (PFC p) (mvPolySubfield_7 𝓜 c (p ^ (n - 1))))
        =
      (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [subfieldEqAeval hn, mvPolySubfield_7]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [derivationAux_2, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [derivationAux_2, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this
end Discriminant
section MvPowerSeriesCond
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
  {𝒞 : WittVectorData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PFC p)}
omit [Fact p.Prime] in
/-- 证明 idlEqP p 1 q.1 ≤ idlEqP p 1 J 等条件。 -/ private theorem hasAntidiagonalMemAntidiagonalLe {J : ProjH fun _ : Fin s => n}
    {q : (ProjH fun _ : Fin s => n) × (ProjH fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : idlEqP p 1 q.1 ≤ idlEqP p 1 J ∧ idlEqP p 1 q.2 ≤ idlEqP p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, addEq_99]
  exact ⟨le_add_of_nonneg_right (unfoldFinsuppLe_2 _), le_add_of_nonneg_left (unfoldFinsuppLe_2 _)⟩
/-- 证明条件 MvPolyTotalDegreeCond_25。 -/ private theorem mvPolyEquivFin {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y → MatCoeffCarrier (PFC p) n (Fin
    s))
    (P : Y → MatCoeffCarrier (PFC p) n Φ) (h : MvPolynomial (Fin s) (PFC p)) (h0 : h ≠ 0) (hdegAux : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ smDep p _ _ 1 e) (hP : ∀ y, WittVectorMvPolyCond 𝓜 𝒞 p n c b D e (P y))
    (hvalAux : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v
        →
      ev (PFC p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ y, ev (PFC p) _ T (A y) * ev (PFC p) _ v (P
          y)) :
    MvPolyTotalDegreeCond_25 𝓜 𝒞 p n c b D e := by
  let mvP12 := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (mvP12.symm i), fun i => P (mvP12.symm i), h, h0, hdegAux,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v hptAux
  rw [hvalAux S T Θ v hptAux]
  exact (Equiv.sum_comp mvP12.symm fun y => ev (PFC p) _ T (A y) * ev (PFC p) _ v (P y)).symm
end MvPowerSeriesCond
/-- 证明条件 WittVectorCond_6。 -/ theorem hDPowBound : WittVectorCond_6 := by
  intro hOne a G G' stepsA hJC hJEqVolume hST numAux_6 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := stepsA.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', wittVector_119⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := powBoundAux_396 hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have h6Aux : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h8Aux : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have hPowEqHD : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := powBoundAux_177 hG g
    have := xLePow_4 hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := addLeMax hG hg2 hPowEqHD
    have h9Aux := xLePow_4 hG h (by norm_num : 2 + 1 ≤ 9)
    have := stepsA.2 g
    omega
  intro b p _ hp c hc hBallMem3
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have hb0Aux : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := addBound_247 hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have hPowEqIterateSuccApply : G (b * g + 2 * g) ≤ G^[2] (g + b) := powBoundAux_386 hG hg₁
  have hPowEqPowBound_5 : D' ≤ G^[2] (g + b) := hPowEqHD.trans (powBoundAux_6 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := addLeMax hG hPowEqIterateSuccApply hPowEqPowBound_5
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (xLePow_23 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (stepsA.2 _)
  obtain ⟨P, hPdeg, hPdegAux_2, hCoord⟩ := hOne γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc hBallMem3
  have hLeTransEq_15 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, hTotalDegreeLeD, P', hNatDegreeEq_10, inlInr, wittVector_115⟩ :=
    hJEqVolume γ Φ s 𝓜 I n (b * g + 2 * g) (isAdmissibleAux_4 hV hLeTransEq_15) hn (by omega) p c hc P hPdeg hPdegAux_2
  obtain ⟨e₁, he₁, naturalAux_54⟩ := numAux_6 s n (G (b * g + 2 * g)) (by omega) hn
  have hPowEqPowBound_16 : e₁ ≤ G^[3] (g + b) := he₁.trans (powBoundAux_386 hG hPowEqIterateSuccApply)
  have hpe : e₁ < p := (hfin _ (xLePow_4 hG hPowEqPowBound_16 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, listHeightLog, hTotalDegreeEq, hEq34, hJA⟩ := naturalAux_54 p hpe (PFC p) N inlInr hTotalDegreeLeD
  obtain ⟨Δ, hΔ⟩ := wittVector_119 p c hc
  have hAddEqBy_12 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := powBoundAux_177 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, hPBound_6⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (isAdmissibleAux_4 hV hAddEqBy_12) hn (by
      omega)
  choose! B hAevalEqMulLeMulRight_2 hMvPolyEqIsomorphic using hPBound_6 p c hc
  have hEx : E ≤ G^[4] (g + b) := hE.trans (powBoundAux_386 hG hg₂)
  have hTotalDegreeLeG : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let SplitTorusWeights : MatCoeffCarrier (PFC p) n Φ := X (elimInrDep_8 hn a₁) - X (elimInrDep_8 hn a₂)
  by_cases hδ : mvPolySubfield_7 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v hptAux
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    exfalso
    have hu : IsUnit ((derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (hptAux.1.map WittVector.constantCoeff).pow _
    rw [← subfieldEqDerivation_2 hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine mvPolyEquivFin (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * SplitTorusWeights
          ^ (y.2.2 : ℕ))
    (h * mvPolySubfield_7 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero listHeightLog (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add hTotalDegreeEq ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((totalDegreeBound_16 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := mulLeMax_2 hG hEx (hgx 4)
    have h6Aux := addLeMax hG (xLePow_4 hG hPowEqPowBound_16 (by norm_num : 3 ≤ 5)) h5
    exact xLePow_4 hG h6Aux (by norm_num)
  ·
    intro y
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (hJA y.1).1)).1 _ P' hNatDegreeEq_10
    refine qMemDep_3 (mulMemDep_12 (hJA y.1).2 (hAevalEqMulLeMulRight_2 _ hmem y.2.2)) ?_
    have h4 := powBoundAux_386 hG hg₂
    have h5 := addLeMax hG (xLePow_4 hG hPowEqPowBound_16 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (xLePow_4 hG h5 (by norm_num))
  ·
    intro y
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (hJA y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P hCoord
    have h2 := oneLePowOut_2 hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans hTotalDegreeLeG)
    refine arithmeticAux_152 h2 (hfin _ ?_)
    have h3 := addLeMax hG (xLePow_4 hG hg₁ (by norm_num : 1 ≤ 2)) hPowEqPowBound_5
    have h4 := addLeMax hG h3 (hgx 3)
    exact xLePow_4 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v hptAux
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    have hCarrierBd : Θ.coeff 0 = ev (PFC p) _ v SplitTorusWeights := by
      have hd := (hΘ (WittVector p S) _ T Θ v (wittEvaluationAfterBaseChange hc S) hptAux.1 hptAux.2.1 hptAux.2.2).1
      rw [← hd, map_sub, depEqCoeff, depEqCoeff]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, subfieldEqDerivation_2 hn 𝓜 c T, hEq34, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (hJA i).1).2.2 N P P' wittVector_115 S T Θ v hptAux, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) q.2
    have hOneBound_30 := hMvPolyEqIsomorphic _ ((hΔ _ (hq.2.trans (hJA i).1)).1 _ P' hNatDegreeEq_10) S T Θ v hptAux
    calc _ = ev (PFC p) _ T (A i) * ev (PFC p) _ v (Δ q.1.1 P) *
          ((derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (PFC p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [hOneBound_30, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, hCarrierBd]
          ring
end Arithmetic.V.SubIffFam
end
end

/- P.M99238 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion Arithmetic.V.SubIffFam.WittVectorCond
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
/-- 证明给定元素属于指定的滤过层。 -/ private theorem derivationMemSubmodDep {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n) (c₀ : γ → PFC p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationAux_2 (fun g => (C (c₀ g) : psIdl (PFC p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      smDep p _ (PFC p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine evalMemTotalDegree
    (fun e : ℕ => {Q | Q ∈ smDep p (fun _ : Fin s => n) (PFC p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => depIffSupp.2 fun d hd => (depIffSupp.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (smDep p (fun _ : Fin s => n) (PFC p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : psIdl (PFC p) fun _ : Fin s => n) ∈ smDep p _ (PFC p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : PFC p →+* psIdl (PFC p) fun _ : Fin s => n) m]
    exact depMembership_5 _ le_rfl
  · have h := mulDep hQ hQ'
    change Q * Q' ∈ smDep p _ (PFC p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact depMembership_5 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n) ∈ smDep p _ (PFC p) 1 (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := UniformlyEncardCond.depMembership_6 p (PFC p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [natBd] using h
/-- 证明 (b + 1) ^ 5 ≤ G b。 -/ private theorem powBoundAux_120 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
/-- 归纳得 b ≤ G^[k] b。 -/ private theorem bLePow {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
/-- 以 G' g 作为左端的上界。 -/ private theorem addBound_234 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := powBoundAux_120 hS.1
  have hmono := hS.1.1
  have hidAux : ∀ b, b ≤ G b := by
    intro b
    have dep131 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at dep131
    omega
  set X := G (g + (2 * g + 1)) with hX
  have hSmSF2 : g ≤ X := le_trans (by omega) (hidAux (g + (2 * g + 1)))
  have hZModEqLinearCombination : c₂ ≤ X := h₂.trans (hmono (by omega))
  have aevalEqEvalEval : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have memComplSingletonIff_5 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (memComplSingletonIff_5.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := aevalEqEvalEval.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := bLePow hidAux 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g
/-- 证明条件 WittVectorCond。 -/ theorem cardUnit : WittVectorCond := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, hAnalyticAtLeMax, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have hHTy_2 := hB.2.1
  have hBMemW := hB.2.2.1
  have hHTy := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := addBound_234 hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, subringAux_504, b₀, e₀, hAnalyticAtUniv⟩ := hAnalyticAtLeMax
  by_cases hU : Nontrivial (AdjoinRootCarrier 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v hptAux => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := hwEqZero 𝓜 c hptAux
    exact absurd φ.domain_nontrivial hU
  obtain ⟨wittVector_122, elimInr_9, hFrame4, hElimInr⟩ := wittVectorEqAdjoinRoot 𝓜 c hM hc
  set hEvalEq_19 := wittVector_32 𝓜 c with hTU
  set cUA := wittVector_31 𝓜 c with hcU
  set realA3 := AdjoinRoot.root (polynomialLocalization 𝓜 c) with hθ₀
  set D := derivationAux_2 cUA hEvalEq_19 𝓜.dl with den12
  have hD : IsUnit D := hElimInr.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map (WittVector.constantCoeff (p := p) (R := AdjoinRootCarrier 𝓜 c))
  set u : AdjoinRootCarrier 𝓜 c := ↑hD0.unit⁻¹ with hudef
  have hCoeffEqMulValInv : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (AdjoinRootCarrier 𝓜 c) := fun o => o.elim (WittVector.teichmuller p realA3) hEvalEq_19 with hx
  set y : Option (Option (Fin s)) → WittVector p (AdjoinRootCarrier 𝓜 c) := fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, hWittVector_18, hHmono_16, hsub⟩ := UniformlyEncardCond.monotoneWittVector p (PFC p) n _ (AdjoinRootCarrier 𝓜 c) y
  have hTy' : ∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (hEvalEq_19 l) := fun l =>
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y (some (some l))
  have hSubfieldEq_18 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (WittVector.teichmuller p realA3) :=
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y (some none)
  have hSubfieldEq_14 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (WittVector.teichmuller p u) :=
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y none
  have hAevalEqAlgebraMap_6 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p realA3) := by
    rw [Nat.cast_one]; exact hSubfieldEq_18
  have huy : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact hSubfieldEq_14
  have hcyAux : ∀ i, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (cUA i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hEvalGtInl : ∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x 1 (hEvalEq_19 l) := fun l =>
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n x (some l)
  have hcx : ∀ i, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x 1 (cUA i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hSubfieldEq_6 : ∀ m : ℤ, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (m : WittVector p (AdjoinRootCarrier 𝓜 c)) := fun m =>
    gcongrAux (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set addCasesSym := 𝓜.W.map (derivationAux_2 cUA hEvalEq_19) with maximalIdealVal_2
  have hNatDegreeEq : addCasesSym.natDegree ≤ g := Polynomial.natDegree_map_le.trans hBMemW.1
  have hSubfieldEq_16 : ∀ k, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((2 * g + 1 : ℕ) : ℝ) (addCasesSym.coeff k) := fun k => by
    rw [maximalIdealVal_2, Polynomial.coeff_map]
    exact gcongrAux (derivationAux_19 y cUA hEvalEq_19 hcyAux hTy' _ (hBMemW.2 k).1) (by omega)
  have hEvalEqPoly_2 : addCasesSym.eval wittVector_122 = 0 := by rw [maximalIdealVal_2, Polynomial.eval_map]; exact hElimInr.2.1
  have hsatAux : AevalCond_2 I cUA := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c))) hc
  obtain ⟨-, -, hMatrixMembership⟩ := hAnalyticAtUniv (WittVector p (AdjoinRootCarrier 𝓜 c)) cUA hEvalEq_19 wittVector_122 elimInr_9 hsatAux hElimInr.1 hElimInr.2.1 hElimInr.2.2
  have hElimInrEq : (elimInr_9 e₀).coeff 0 * ((Polynomial.derivative addCasesSym).eval wittVector_122).coeff 0 = 1 := by
    rw [maximalIdealVal_2, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (elimInr_9 e₀ * evalDerivation cUA hEvalEq_19 wittVector_122 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [hMatrixMembership, WittVector.one_coeff_zero]
  have hlev : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (evalDerivation cUA hEvalEq_19 wittVector_122 a').coeff 0 = (evalDerivation cUA hEvalEq_19 (WittVector.teichmuller p realA3) a').coeff 0 := by
    intro a'
    have e1 := elimEq WittVector.constantCoeff cUA hEvalEq_19 wittVector_122 a'
    have e2 := elimEq WittVector.constantCoeff cUA hEvalEq_19 (WittVector.teichmuller p realA3) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, hFrame4, WittVector.teichmuller_coeff_zero]
  have hElimInrEq_2 : (elimInr_9 e₀).coeff 0 =
      u * (evalDerivation cUA hEvalEq_19 (WittVector.teichmuller p realA3) (𝓜.el e₀)).coeff 0 := by
    rw [← hlev, ← hElimInr.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, hCoeffEqMulValInv, one_mul]
  have hWittVectorEq_3 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((elimInr_9 e₀).coeff 0)) := by
    rw [hElimInrEq_2, map_mul]
    have hz := wittVectorTeichmuller_2 (castOnePowZero y cUA hEvalEq_19 hcyAux hTy' (𝓜.el e₀) (hHTy e₀) hAevalEqAlgebraMap_6)
    exact gcongrAux (hHmono_16 _ _ _ _ huy hz) (by omega)
  have hSubfieldEq_9 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y c₁ wittVector_122 :=
    hR₁ p (PFC p) _ (AdjoinRootCarrier 𝓜 c) y addCasesSym wittVector_122 ((elimInr_9 e₀).coeff 0) hNatDegreeEq hSubfieldEq_16 hEvalEqPoly_2 hElimInrEq
      (by rw [hFrame4]; exact gcongrAux hAevalEqAlgebraMap_6 (by omega)) hWittVectorEq_3
  set hMvPolySpecialises : WittVector p (AdjoinRootCarrier 𝓜 c) := ↑hD.unit⁻¹ with hHahnSeriesEq_2
  have hDD : D * hMvPolySpecialises = 1 := hD.mul_val_inv
  have hCoeffEq_29 : hMvPolySpecialises.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [hCoeffEqMulValInv, ← WittVector.mul_coeff_zero, hDD, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (AdjoinRootCarrier 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hPolyIntegral : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hCoeffEqMvPoly : ∀ k, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (q.coeff k) := by
    intro k
    have hDy : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g D := derivationAux_19 y cUA hEvalEq_19 hcyAux hTy' _ hHTy_2.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hDy
      · simpa using hSubfieldEq_6 0
    have hB' : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using hSubfieldEq_6 1
      · simpa using hSubfieldEq_6 0
    exact (hWittVector_18 g _ _ hA' (hWittVector_18 g _ _ hB' hB').2).1
  have hEvalEqMvPoly : q.eval hMvPolySpecialises = 0 := by simp [hq, hDD]
  have hPolyEq_21 : u * ((Polynomial.derivative q).eval hMvPolySpecialises).coeff 0 = 1 := by
    simp [hq, mul_comm u, hCoeffEqMulValInv]
  have hSubfieldEq_15 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y c₂ hMvPolySpecialises :=
    hR₂ p (PFC p) _ (AdjoinRootCarrier 𝓜 c) y q hMvPolySpecialises u hPolyIntegral hCoeffEqMvPoly hEvalEqMvPoly hPolyEq_21
      (by rw [hCoeffEq_29]; exact gcongrAux huy hg1) (gcongrAux huy hg1)
  have hvy : ∀ f, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (c₂ + (g + g * c₁) : ℕ) (elimInr_9 f) := by
    intro f
    have e : elimInr_9 f = hMvPolySpecialises * evalDerivation cUA hEvalEq_19 wittVector_122 (𝓜.el f) := by
      rw [← hElimInr.2.2 f, ← mul_assoc, mul_comm hMvPolySpecialises, hDD, one_mul]
    rw [e]
    exact hHmono_16 _ _ _ _ hSubfieldEq_15 (castOnePowZero y cUA hEvalEq_19 hcyAux hTy' (𝓜.el f) (hHTy f) hSubfieldEq_9)
  have hAlgNumbersDivisibility : ev (PFC p) _ elimInr_9 P ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ elimInr_9 _ g hvy ⟨P, hP, rfl⟩
  have hDx : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    wittVectorTeichmuller_2 (derivationAux_19 x cUA hEvalEq_19 hcx hEvalGtInl _ hHTy_2.1)
  have hclAux := UniformlyEncardCond.submodMemMap p (PFC p) n (Option (Fin s)) (AdjoinRootCarrier 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn hCoeffEqMulValInv hDx _ hAlgNumbersDivisibility
  set ω : Fin 𝓜.W.natDegree → psIdl (PFC p) (fun _ : Fin s => n) := fun k =>
    derivationAux_2 (fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have hSubmodDepEqBy_8 : ∀ k, ω k ∈ smDep p _ (PFC p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine depIffSupp.2 fun d hd => (depIffSupp.1 (derivationMemSubmodDep hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hBMemW.2 k).1) hq'
  have hSubfieldGtCoeff : ∀ k : ℕ, ev (PFC p) _ hEvalEq_19 (derivationAux_2 (fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        derivationAux_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, wittVectorEqDerivation]
    have e1 : ((ev (PFC p) (fun _ : Fin s => n) hEvalEq_19 : psIdl (PFC p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c := by
      funext i; simp [coeffAux_3, algebraMapEq_60]
    have e2 : ((ev (PFC p) (fun _ : Fin s => n) hEvalEq_19 : psIdl (PFC p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s := by
      funext l
      simp [ev, hEvalEq_19, wittVector_32, arithmeticAux_56]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : realA3 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (PFC p) _ hEvalEq_19 (ω k) * realA3 ^ (k : ℕ) := by
    have h0 := evalDerivationEqZero 𝓜 c
    rw [evalDerivation, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, hSubfieldGtCoeff]
    rw [← Finset.sum_range (fun k => derivationAux_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s)
      (𝓜.W.coeff k) * realA3 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, hMvP6⟩ := zMemIsReduced ω hSubmodDepEqBy_8 hθ hclAux
  refine ⟨A, fun j => depIffSupp.2 fun d hd => (depIffSupp.1 (hA j) d hd).trans ?_, fun S _ _ T Θ v hptAux => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := charPAux (algebraMap (PFC p) S)
  obtain ⟨φ, hφ, hAevalEq_50⟩ := hwEqZero 𝓜 c hptAux
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g) with hcSImpl
  have hf : ∀ k, φ (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c) k) = algebraMap (PFC p) S k := fun k => by
    rw [← algebraMapEq_60, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ cUA = cS := by
    funext g; ext j; simp [cUA, wittVector_31, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ hEvalEq_19 = T := by
    funext i; ext j; simp [hEvalEq_19, wittVector_32, WittVector.map_coeff, hφ]
  have hS2 := isPoint 𝓜 (WittVector.map φ) hElimInr
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (derivationAux_2 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hptAux.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, hFrame4, hAevalEq_50]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hLeTransEq_17 : AevalCond_2 I cS := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hLeTransEq_17 hptAux.1 hptAux.2.1 hptAux.2.2).1).map
        WittVector.constantCoeff
  have hvAux : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hptAux.1.mul_left_cancel
    rw [hptAux.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (derivationAux_2 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, den12, wittVectorEqDerivation, hP', hC]
  have key := congrArg φ hMvP6
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', hAevalEq_50, ← aevalEq_11 φ hf elimInr_9 P, hvAux] at key
  simp only [← aevalEq_11 φ hf hEvalEq_19, show (fun l => WittVector.map φ (hEvalEq_19 l)) = T from hC] at key
  exact key
end Arithmetic.V.SubIffFam
end
end

end
