import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination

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

/-! 在正特征下利用权与次数逐步消元。 -/

/- P.M49633 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD
namespace MonotoneCondCond_5
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 证明 (pderiv i P).totalDegree ≤ P.totalDegree。 -/ theorem pderivEqZero {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)
variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
/-- 归纳得 x ^ n ∈ Φ.F (a * n)。 -/ theorem powMemSpace (Φ : TotalTop K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx
/-- 证明左端属于 Φ.F Q.totalDegree。 -/ theorem spaceMembership_3 {σ : Type} [Fintype σ] (Φ : TotalTop K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : evalIffAeval_2 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [evalIffAeval_2, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have hprodA : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using powMemSpace Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (hprodA Finset.univ))
/-- 给出 (wittVec22 p K z Q).coeff 0 的等价表达式。 -/ theorem wittVectorEq_38 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (wittVec22 p K z Q).coeff 0 = f (evalIffAeval_2 p K w Q) := by
  change WittVector.constantCoeff (wittVec22 p K z Q) = f.toRingHom (evalIffAeval_2 p K w Q)
  rw [wittVec22, eval₂_comp_left, evalIffAeval_2, eval₂_comp_left]
  congr 1
  · ext c
    simp [coeffEqSupp, WittVector.map_coeff]
  · funext i; simp [hz]
/-- 给出 WittVector.map φ (wittVec22 p K z Q) 的等价表达式。 -/ theorem wittVectorEq_91 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (wittVec22 p K z Q) = wittVec22 p K (fun i => WittVector.map φ (z i)) Q := by
  rw [wittVec22, eval₂_comp_left, wittVec22]
  congr 1
  ext c n
  simp [coeffEqSupp, WittVector.map_coeff, hφ]
section Construction
variable (p) (m : ℕ)
/-- 用维特向量定义 wittVector_47。 -/ def wittVector_47 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v
/-- 根据输入逐点分情况定义 wittVector_72。 -/ def wittVector_72 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0
/-- 区分条件成立与否，分段定义 wittVector_67。 -/ def wittVector_67 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : mvPolyWittVector_2 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0
variable {Φ : TotalTop K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}
/-- 用维特向量定义 wittVector_60。 -/ def wittVector_60 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → mvPolyWittVector_2 R s m) :
    Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m) :=
  fun o => o.elim (wittVector_47 p (C y) (wittVector_72 n v)) fun i => wittVector_47 p (C (ξ i)) (wittVector_72 n (wittVector_67 m R i))
/-- 用多项式取值定义 sumPolyAux_2。 -/ def sumPolyAux_2 (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (o : Option (Fin s)) : R :=
  evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)
/-- 用维特向量定义 sumPolyWittVector。 -/ def sumPolyWittVector (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (n : ℕ) (v : ℕ → mvPolyWittVector_2 R s m) : mvPolyWittVector_2 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (sumPolyAux_2 p E (some i) ^ p ^ (n + 1)) * wittVector_67 m R i n +
    (wittVec22 p K (wittVector_60 p m y ξ n v) E.P).coeff (n + 1))
/-- 按构造子分别给出 wittVector_90 的值。 -/ def wittVector_90 (E : MvPolyWittVectorDegJacData p K Φ g y ξ) : ℕ → ℕ → mvPolyWittVector_2 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then sumPolyWittVector p m E n (wittVector_90 E n) else wittVector_90 E n k
/-- 取值为 wittVector_90 p m E (k + 1) k。 -/ def wittVector_69 (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (k : ℕ) : mvPolyWittVector_2 R s m := wittVector_90 p m E (k + 1) k
variable {p m}
omit [Fact p.Prime] in
/-- 由定义得 (wittVector_47 p x₀ v).coeff 0 = x₀。 -/ theorem wittVectorEq_59 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (wittVector_47 p x₀ v).coeff 0 = x₀ := rfl
omit [Fact p.Prime] in
/-- 给出 (wittVector_47 p x₀ v).coeff (k + 1) 的等价表达式。 -/ theorem wittVectorEq_55 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittVector_47 p x₀ v).coeff (k + 1) = v k := rfl
/-- 给出 wittVector_72 n (wittVector_72 n v) 的等价表达式。 -/ theorem wittVectorEq_137 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : wittVector_72 n (wittVector_72 n v) = wittVector_72 n v := by
  funext k; simp only [wittVector_72]; split_ifs <;> rfl
/-- 化简左端为 sumPolyWittVector p m E n v。 -/ theorem wittVectorEq (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (n : ℕ) (v : ℕ → mvPolyWittVector_2 R s m) :
    sumPolyWittVector p m E n (wittVector_72 n v) = sumPolyWittVector p m E n v := by
  have e : wittVector_60 p m y ξ n (wittVector_72 n v) = wittVector_60 p m y ξ n v := by
    funext o; simp only [wittVector_60, wittVectorEq_137]
  simp only [sumPolyWittVector, e]
/-- 给出 wittVector_90 p m E n 的等价表达式。 -/ theorem succEq (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (n : ℕ) : wittVector_90 p m E n = wittVector_72 n (wittVector_69 p m E) := by
  induction n with
  | zero => funext k; simp [wittVector_90, wittVector_72]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [wittVector_90, wittVector_72, wittVector_69]
    · have e : wittVector_90 p m E (n + 1) k = wittVector_90 p m E n k := by simp [wittVector_90, hk]
      rw [e, ih]; simp only [wittVector_72]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
/-- 给出 wittVector_69 p m E n 的等价表达式。 -/ theorem succEqEq (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (n : ℕ) : wittVector_69 p m E n = sumPolyWittVector p m E n (wittVector_69 p m E) := by
  have e : wittVector_69 p m E n = sumPolyWittVector p m E n (wittVector_90 p m E n) := by simp [wittVector_69, wittVector_90]
  rw [e, succEq, wittVectorEq]
/-- 给出 Y.coeff (k + 1) 的等价表达式。 -/ theorem coeffEqEval_4 [CharP K p] (hTop : CharPWittVectorCond p) (E : MvPolyWittVectorDegJacData p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (wittVector_69 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : mvPolyWittVector_2 R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have hPolyEqEval : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have hOneEq_17 : ∀ c, φ (algebraMap K (mvPolyWittVector_2 R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, hPolyEqEval]; exact f.commutes c
  have hMvPolyEqMkQ : ∀ i n, n < m → φ (wittVector_67 m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [wittVector_67, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have htrAux : ∀ o, depSR.algIndepEqZero k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (wittVector_60 p m y ξ k (wittVector_69 p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [depSR.algIndepEqZero, WittVector.map_coeff, wittVector_60, wittVectorEq_59, hY, hPolyEqEval]
      · simp only [depSR.algIndepEqZero, WittVector.coeff_mk, WittVector.map_coeff, wittVector_60, Option.elim, wittVectorEq_55, wittVector_72]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [depSR.algIndepEqZero, WittVector.map_coeff, wittVector_60, wittVectorEq_59, hx, hPolyEqEval]
      · simp only [depSR.algIndepEqZero, WittVector.coeff_mk, WittVector.map_coeff, wittVector_60, Option.elim, wittVectorEq_55, wittVector_72]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, hMvPolyEqMkQ i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (coeffEqSupp p K A) (fun o => o.elim Y x) E.P k
    change (wittVec22 p K _ E.P).coeff (k + 1) = ∑ o, (wittVec22 p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (wittVec22 p K (fun o => depSR.algIndepEqZero k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext htrAux, ← wittVectorEq_91 φ hOneEq_17, WittVector.map_coeff, Fintype.sum_option] at hT
    have hlev : ∀ o, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (sumPolyAux_2 p E o) :=
      fun o => wittVectorEq_38 f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [hlev, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (sumPolyAux_2 p E none) = 1 := by rw [← map_mul, sumPolyAux_2, E.hu, map_one]
    change Y.coeff (k + 1) = φ (wittVector_69 p m E k)
    rw [succEqEq, sumPolyWittVector, map_mul, map_neg, hPolyEqEval, map_add, map_sum]
    simp only [map_mul, hPolyEqEval, map_pow, hMvPolyEqMkQ _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (sumPolyAux_2 p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq
end Construction
section Ball
variable {S : Type} [CommRing S] {Φ : MulSubgroups S}
omit [Fact p.Prime] in
/-- 证明条件 CoeffCond_6 p Φ α γ' m a。 -/ theorem coeffCond_65 (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : CoeffCond_6 p Φ α γ m a) : CoeffCond_6 p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)
/-- 化简左端为 w。 -/ theorem wittVectorEqW (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittVector_47 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [wittVectorEq_59]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), wittVectorEq_55, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
variable [CharP S p]
/-- 证明条件 CoeffCond_6 p Φ α (γ + δ) m (a * b)。 -/ theorem coeffCond_99 (hW : CharPMonotoneCond p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : CoeffCond_6 p Φ α γ m a) (hb : CoeffCond_6 p Φ α δ m b) : CoeffCond_6 p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))
/-- 证明条件 CoeffCond_6。 -/ theorem coeffCondMembership_6 (hW : CharPMonotoneCond p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, CoeffCond_6 p Φ α γ m (a i)) : CoeffCond_6 p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))
/-- 证明 (∑ i ∈ t, a i).coeff j ∈ Φ.F τ。 -/ theorem coeffMembership_14 (hW : CharPMonotoneCond p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, CoeffCond_6 p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2
/-- 证明条件 CoeffCond_6。 -/ theorem coeffCondEval (hW : CharPMonotoneCond p) (hT : MvPolyMonotoneCond) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, CoeffCond_6 p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, CoeffCond_6 p Φ α κ m (a i)) (hh : ∀ i, CoeffCond_6 p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    CoeffCond_6 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      CoeffCond_6 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, hMatrixBound_2, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P hMatrixBound_2 (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩
end Ball
section EtaleCoordinatesGenusCond
variable {m g : ℕ} {Φ : TotalTop K R s H} {y : R} {ξ : Fin s → R}
/-- 证明给定的归属条件。 -/ theorem wittVectorMemPow_2 [CharP (mvPolyWittVector_2 R s m) p] (hW : CharPMonotoneCond p) (wittVector_119 : MvPolyMonotoneCond)
    (E : MvPolyWittVectorDegJacData p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : MulSubgroups (mvPolyWittVector_2 R s m)} (hΨ : Monotone Ψ.F)
    (naturalAux_62 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (finiteIndexAux_28 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, wittVector_69 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittVec22 p K (wittVector_60 p m y ξ j (wittVector_69 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := wittVector_60 p m y ξ j (wittVector_69 p m E) with ratFunc_83
  set a : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with hAEqAdd_2
  set h : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m) := fun o => wittVector_47 p 0 (fun k => (z o).coeff (k + 1))
    with isLocalAux
  have hz : z = a + h := funext fun o => (wittVectorEqW (z o)).symm
  have hz0Aux : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with matrixAux_982
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, CoeffCond_6 p Ψ α' 0 m (coeffEqSupp p K (mvPolyWittVector_2 R s m) x) := by
    intro α' x k _
    rw [coeffEqSupp, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (naturalAux_62 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, CoeffCond_6 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [hAEqAdd_2, WittVector.teichmuller_coeff_zero, hz0Aux]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using naturalAux_62 1 _ this
    · rw [hAEqAdd_2, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, CoeffCond_6 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [isLocalAux, wittVectorEq_55]
    rcases o with _ | i
    · change wittVector_72 j (wittVector_69 p m E) k ∈ _
      simp only [wittVector_72]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change wittVector_72 j (wittVector_67 m R i) k ∈ _
      simp only [wittVector_72]
      split_ifs with hkj
      · have hX := finiteIndexAux_28 (i, ⟨k, by omega⟩)
        rw [show wittVector_67 m R i k = X (i, ⟨k, by omega⟩) by simp [wittVector_67, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ arithmeticSubmodMatrix_9 g E.i₀ i := by
          unfold arithmeticSubmodMatrix_9; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have algOfSize_108 : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [isLocalAux, wittVectorEq_55]
    rcases o with _ | i
    · change wittVector_72 j (wittVector_69 p m E) j = 0; simp [wittVector_72]
    · change wittVector_72 j (wittVector_67 m R i) j = 0; simp [wittVector_72]
  have boundedDegree_141 : E.P.totalDegree ≤ g := E.deg.le
  have hdegAux : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (pderivEqZero o E.P).trans boundedDegree_141
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      AnalyticAtH Ψ (g : ℤ) m (wittVec22 p K a Q) := by
    intro Q hQ k hk
    have := (coeffCondEval hW wittVector_119 hΨ (α := 0) (coeffEqSupp p K (mvPolyWittVector_2 R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [wittVec22] using this
  have hball := (hW (mvPolyWittVector_2 R s m) Ψ α m hΨ).2.1
  have hWittVectorEq_15 : (wittVec22 p K a E.P).coeff 0 = 0 := by
    rw [wittVectorEq_38 (IsScalarTower.toAlgHom K R (mvPolyWittVector_2 R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [hAEqAdd_2, hz0Aux, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : CoeffCond_6 p Ψ α ((g : ℤ) - α) m (wittVec22 p K a E.P) := (hball _ _ (hI _ boundedDegree_141)).2 hWittVectorEq_15
  set b : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m) := fun o => wittVec22 p K a (pderiv o E.P) with hBEqMat
  set tb : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with wittVector_135
  set vb : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m) := fun o => wittVector_47 p 0 (fun k => (b o).coeff (k + 1))
    with wittVector_136
  have htbAux : ∀ o, CoeffCond_6 p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [wittVector_135] using hI _ (hdegAux o) 0 (Nat.zero_le _)
    · rw [wittVector_135, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, CoeffCond_6 p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [wittVector_136, wittVectorEq_55]; exact hI _ (hdegAux o) (k + 1) hk
  have hR := (coeffCondEval hW wittVector_119 hΨ (α := α) (coeffEqSupp p K (mvPolyWittVector_2 R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P boundedDegree_141).2
  have hsplit : wittVec22 p K z E.P = wittVec22 p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) (a + h) E.P - eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) a E.P -
        ∑ o, eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (wittVectorEqW (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [wittVec22]
    abel
  rw [hsplit]
  have cofNorm : CoeffCond_6 p Ψ α (g : ℤ) m (wittVec22 p K a E.P) := coeffCond_65 hΨ (by linarith) hPa
  have hT2Impl : CoeffCond_6 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    coeffCondMembership_6 hW hΨ _ fun o _ => coeffCond_99 hW hΨ (htbAux o) (hh o)
  have coefficientNormMvPolynomial : CoeffCond_6 p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    coeffCondMembership_6 hW hΨ _ fun o _ => coeffCond_99 hW hΨ (hvb o) (hh o)
  have c1 : (wittVec22 p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeffMembership_14 hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => coeffCond_99 hW hΨ (htbAux o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [wittVector_135, wittEqCoeff, algOfSize_108, mul_zero]; exact zero_mem _
  have c3A : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    coeffMembership_14 hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => coeffCond_99 hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (coeffCond_99 hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have ofNatH := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have hcoordEach_2 := coeffCond_65 hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := coeffMembership_14 hW hΨ (Finset.univ : Finset (Fin 4)) ![wittVec22 p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) (a + h) E.P - eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) a E.P -
        ∑ o, eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact cofNorm
        · exact coeffCond_65 hΨ (by push_cast; linarith) hT2Impl
        · exact coeffCond_65 hΨ (by push_cast; linarith) coefficientNormMvPolynomial
        · exact hcoordEach_2)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact c3A
        · exact ofNatH)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this
/-- 归纳得所列各项维特向量条件。 -/ theorem powMembership_33 [CharP (mvPolyWittVector_2 R s m) p] (hW : CharPMonotoneCond p) (wittVector_119 : MvPolyMonotoneCond)
    (E : MvPolyWittVectorDegJacData p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : MulSubgroups (mvPolyWittVector_2 R s m)} (hΨ : Monotone Ψ.F)
    (naturalAux_62 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (finiteIndexAux_28 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * wittVector_69 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      wittVector_69 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := wittVectorMemPow_2 hW wittVector_119 E hα hΨ naturalAux_62 finiteIndexAux_28 hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have hslAux : ∀ o, sumPolyAux_2 p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := pderivEqZero o E.P; have := E.deg; omega) (spaceMembership_3 Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (hslAux (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have boundedDegree_139 : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [MvPolyWittVectorDegJacData.M']; linear_combination (-E.u') * this
  have hMulEqOne_2 : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [MvPolyWittVectorDegJacData.M, MvPolyWittVectorDegJacData.M']
    linear_combination (E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with rangePoly_2
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (sumPolyAux_2 p E (some i) ^ q) * wittVector_67 m R i j
  set T := (wittVec22 p K (wittVector_60 p m y ξ j (wittVector_69 p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * wittVector_69 p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [succEqEq, sumPolyWittVector, ← boundedDegree_139, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := finiteIndexAux_28 (i, ⟨j, hj⟩)
    rw [show wittVector_67 m R i j = X (i, ⟨j, hj⟩) by simp [wittVector_67, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * sumPolyAux_2 p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [sumPolyAux_2]; linear_combination -this
      rw [h1]
      have hC := naturalAux_62 _ _ (powMemSpace Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [arithmeticSubmodMatrix_9]
    · have hC := naturalAux_62 _ _ (powMemSpace Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (hslAux (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [arithmeticSubmodMatrix_9, ite_eq_right hi, rangePoly_2]; push_cast; ring
  have hTuImpl : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := naturalAux_62 _ _ (powMemSpace Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [rangePoly_2]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * wittVector_69 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS hTuImpl
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : wittVector_69 p m E j = C (E.M ^ q) * (C (E.M' ^ q) * wittVector_69 p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMulEqOne_2, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (naturalAux_62 _ _ (powMemSpace Φ hM q)) h1)
  rw [rangePoly_2]; push_cast; ring
end EtaleCoordinatesGenusCond
end MonotoneCondCond_5
open MonotoneCondCond_5 in
/-- 证明条件 MonotoneCondCond_5 p K。 -/ theorem isLtLtSuccSelf (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : MonotoneCondCond_5 p K := by
  intro hW wittVector_119 hTop wittVector_138 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => wittVector_69 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeffEqEval_4 hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, monotoneAux_93, hΨ, naturalAux_62, finiteIndexAux_28⟩ := wittVector_138 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (mvPolyWittVector_2 R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (mvPolyWittVector_2 R s m) p := charP_of_injective_algebraMap (algebraMap K (mvPolyWittVector_2 R s m)).injective p
  exact (hΨ _ _).1 (powMembership_33 hW wittVector_119 E hα monotoneAux_93 naturalAux_62 finiteIndexAux_28 hg j j.isLt).1
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M87112 -/
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
variable (p : ℕ) [Fact p.Prime]
open Classical in
/-- 区分条件成立与否，分段定义 finsuppWeight_11。 -/ def finsuppWeight_11 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0
/-- 给出 eNNReal_3 p x A 的等价表达式。 -/ theorem eNNRealEqFinsuppWeight {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    eNNReal_3 p x A = ∑' b, finsuppWeight_11 p x A b := rfl
/-- 证明 analyticAtMatrix p v 非零。 -/ theorem valueNeZero_236 {s m : ℕ} (v : Fin s × Fin m) : analyticAtMatrix p v ≠ 0 := by
  simp [analyticAtMatrix, (Fact.out : p.Prime).ne_zero]
/-- 证明集合的有限性。 -/ theorem finsuppBd2 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (valueNeZero_236 p v) b).trans hb
/-- 化简左端为 eNNReal_3 p x A * (1 - x)⁻¹。 -/ theorem countEqENNReal {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * countA {b | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ A b} = eNNReal_3 p x A * (1 - x)⁻¹ := by
  simp only [countA, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, eNNRealEqFinsuppWeight, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [finsuppWeight_11, if_pos hA, ← sumEqPow_2]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (analyticAtMatrix p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [finsuppWeight_11, Set.indicator_apply, hA]
/-- 证明所列情形至少成立一种。 -/ theorem powStrictBound_32 {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  have e : ((l : ℤ) + t) * (p : ℤ) ^ m = l * p ^ m + t * p ^ m := add_mul _ _ _
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'
/-- 估计级数和的上界。 -/ theorem countLeENNReal {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1) (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l t w b} ≤
      (∑ i, (eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => (l + t) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) +
          eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (mvPolynomialWittVector_3 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w *
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l t w b}.indicator 1 b := by
        simp only [countA, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (finsuppWeight_11 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) b +
            finsuppWeight_11 p x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b) +
          2⁻¹ ^ t * finsuppWeight_11 p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases intermediateFieldAdjoin_54 : ∀ i, |(Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l t w b
                · have h3 : Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 (by unfold FinsuppWeightCond; exact ⟨intermediateFieldAdjoin_54, hw.1, by omega⟩)
                  simp [Set.indicator_apply, hw, h3]
                · simp [Set.indicator_apply, hw]
            _ = x ^ (Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ := sumEqPow_2 _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (analyticAtMatrix p) b + t * p ^ 2 ^ l) := powBoundAux_244 hx1 (Nat.le_succ _)
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b := by rw [pow_add, pow_mul', hxTAux, mul_comm]
                  _ ≤ _ := by rw [finsuppWeight_11, if_pos trivial]; exact le_add_self
        · push_neg at intermediateFieldAdjoin_54
          obtain ⟨i, hi⟩ := intermediateFieldAdjoin_54
          have hud := powStrictBound_32 p (not_le.2 hi)
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (analyticAtMatrix p) b ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l t w b
                · simp [Set.indicator_apply, hw, hw.1]
                · simp [Set.indicator_apply, hw]
            _ = x ^ Finsupp.weight (analyticAtMatrix p) b * (1 - x)⁻¹ := sumEqPow_2 _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  finsuppWeight_11 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) b +
                    finsuppWeight_11 p x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases hud with h | h <;> simp [finsuppWeight_11, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
          ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, eNNRealEqFinsuppWeight]
/-- 估计级数和的上界。 -/ theorem finsuppWeight_26 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1)
    (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) (t : ℕ) :
    ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l t w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) := by
  set Z := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (countLeENNReal p hx1 hxTAux t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine mulBoundAux_68 ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) := powBoundAux_244 (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) :=
        (add_le_add) (Finset.sum_le_sum fun i _ => add_le_add (aLePow_4 (htail i t).1)
          ((aLePow_4 (htail i t).2).trans (mulBoundAux_56 hq _)))
          (by rw [mul_comm]; exact mulBoundAux_56 hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega
/-- 证明给定的幂界。 -/ theorem htailENNReal_2 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹)
    (hMem_26 : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) {c' : ℕ} (depCond_6 : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCond p l (4 * c') w b} := by
  set Z' := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCond p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w *
      countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l (4 * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ True} :=
      (countEqENNReal p x (fun _ => True)).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine mulBoundAux_56 ?_ _
    simp only [countA]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    by_cases hS : FinsuppWeightCond p l (4 * c') w b <;> by_cases hW : Finsupp.weight (analyticAtMatrix p) b ≤ w <;> simp [hS, hW]
  have h2 : ∑' w, x ^ w *
      countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (finsuppWeight_26 p hs hx1 hxTAux htail (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      powBoundAux_124 (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    simp only [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) = ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by
          ring
      _ ≤ 2⁻¹ * Z' := mulBoundAux_68 h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) hMem_26) h4
/-- 估计级数和的上界。 -/ theorem sumLePow_28 {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine powBoundAux_124 ?_
          have h3 := powBoundAux_351 (a := 4) (by norm_num) hs y
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) := Nat.mul_le_mul_right _ h3
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · exact absurd (by omega) h2
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, sumEqPow_4]
    _ = _ := by push_cast; ring
/-- 以 8 ^ s * 2⁻¹ ^ (2 * c') 作为级数和的上界。 -/ theorem natAbsLePow_12 (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine powBoundAux_244 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact sumEq_33 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact natAbsBound_3
    _ = _ := mul_comm _ _
/-- 估计级数和的上界。 -/ theorem finsuppWeight_25 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCond p l y w b ∧ ¬ FinsuppWeightCond p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ ¬ FinsuppWeightCond p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y => ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | FinsuppWeightCond p l y w b ∧ ¬ FinsuppWeightCond p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤ ∑' y, α y * countA (D (y - 1) w) := by
    intro w
    refine (sumBound_23 _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine mulBoundAux_56 ((ncardLeCount _).trans (countBound fun b hb => ?_)) _
      simp only [Set.mem_setOf_eq, D, FinsuppWeightCond] at hb ⊢
      exact ⟨hb.1.2.1, hb.2⟩
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * countA (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => mulBoundAux_56 (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * countA (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => tsum_congr fun w => ?_
        ring
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y =>
          mulBoundAux_56 (finsuppWeight_26 p hs hx1 hxTAux htail (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') := mulBoundAux_56 (sumLePow_28 hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring
/-- 估计级数和的上界。 -/ theorem sumGeENNReal {s l : ℕ} (x : ℝ≥0∞) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
            countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
              (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mulBoundAux_56 ?_ _
        refine (sumBound_23 _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact mulBoundAux_56 (ncardLeCount _) _
    _ = _ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← countEqENNReal, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring
/-- 估计级数和的上界。 -/ theorem finsuppWeight_28 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) * (1 - x)⁻¹) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), eNNReal_3 p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) ≤
        4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := aLePow_4 (htail i₀ (4 * c' + ∑ i, (e i).natAbs)).1
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine powBoundAux_124 ?_
    have h := powBoundAux_351 (a := 1) (by norm_num) hs c'
    simp only [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ htailAux_5 : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mulBoundAux_56 (mulBoundAux_68 (hq e i₀) _) _
    _ = (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          (8 ^ s * 2⁻¹ ^ (2 * c')) := mulBoundAux_56 (natAbsLePow_12 s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := mulBoundAux_56 hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring
end Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
open Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory in
/-- 证明条件 NcardCondCond_4。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeArith_6 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.NcardCondCond_4 p := by
  intro p _ hM s g n₀ l c' hs hg hn₀ hl hc'
  intro m c
  obtain ⟨x, _, hx1, hxTAux, hZ0, hZtop, htail⟩ := hM s l hl
  obtain ⟨hK, depCond_6⟩ := logBound_107 hs hg hn₀ hc'
  have hToRealEqENNReal_3 : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero hZ0 (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hENNRealNeTop : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hZtop (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine existsPushNegENNReal (x := x)
    (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') (b := 2⁻¹)
    _ _ (mul_ne_zero hp0 hToRealEqENNReal_3) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hENNRealNeTop)
    ?_ ?_ ?_
  · refine (sumLeAdd_3 (finsuppWeight_25 p hs hx1.le hxTAux htail g c') ((sumGeENNReal p x g c').trans (finsuppWeight_28 p hs htail g c'))).trans
      (le_of_eq ?_)
    generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (powLeNcard _ (fun w => (finsuppBd2 p w).subset fun b hb => by
      simp only [Set.mem_setOf_eq, FinsuppWeightCond] at hb ⊢
      exact hb.2.1) _ _ (htailENNReal_2 p hs hx1.le hxTAux hENNRealNeTop htail depCond_6))
    generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := powBoundAux_104 h1
    omega
end
end

/- P.M78545 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.IntermediateFieldAlgCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2
/-- 证明 a ∈ Ψ.F y。 -/ theorem aMembership_50 {S : Type} [CommRing S] (Ψ : MulSubgroups S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h
/-- 归纳得 a ^ n ∈ Ψ.F (n * w)。 -/ theorem powMemMul_2 {S : Type} [CommRing S] (Ψ : MulSubgroups S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact aMembership_50 Ψ (Ψ.mul ih h) (by push_cast; ring)
/-- 归纳得左端属于 Ψ.F (∑ i ∈ t, w i)。 -/ theorem prodMemSum {S ι : Type} [CommRing S] (Ψ : MulSubgroups S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 归纳得 a ^ n ∈ Φ.F (n * g)。 -/ theorem powMemSpace {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h
/-- 选取 U 使 M' ^ N = U * M' ^ d。 -/ theorem powEq_289 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)
    {M M' : R} {g : ℕ} (hMulEqOne_2 : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (powMemSpace Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (powMemSpace Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, hMulEqOne_2, one_pow, one_mul]
/-- 证明含多元多项式的等式。 -/ theorem finsuppEqProd_3 {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
/-- 给出 (Finsupp.weight w b : ℤ) 的等价表达式。 -/ theorem finsupp2 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]
variable (p : ℕ)
/-- 化简左端为 r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1)。 -/ theorem sumEqPow_11 {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (mvPolynomialWittVector_3 p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [mvPolynomialWittVector_3, mul_ite]
/-- 给出有限和的等价表达式。 -/ theorem supportEqFinsupp_4 {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (analyticAtMatrix p) b : ℤ) - ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) := by
  simp only [finsupp2, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * ((b v : ℤ) * (mvPolynomialWittVector_3 p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (mvPolynomialWittVector_3 p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    sumEqPow_11 p (fun i => (arithmeticSubmodMatrix_9 g i₀ i : ℤ)) v]
  simp only [analyticAtMatrix]
  push_cast
  ring
variable (K : Type) [Field K]
/-- 证明条件 FinsuppWeightCoeffCond。 -/ theorem inlBound_9 (hCF : MonotoneCond_3 p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : TotalTop K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → mvPolyWittVector_2 R s m) (Q : mvPolyWittVector_2 R s m) (hMulEqOne_2 : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, FinsuppWeightCoeffCond p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hsh : ∀ b ∈ Q.support, FinsuppWeightCond p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    FinsuppWeightCoeffCond p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (inlBd2 i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, hMeasurableCondEq, hXv⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have hvar : ∀ v : Fin s × Fin m,
      C (M' ^ mvPolynomialWittVector_3 p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases hvAux : v.1 = i₀
    · have e1 : mvPolynomialWittVector_3 p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [mvPolynomialWittVector_3, hvAux]
      have e2 : arithmeticSubmodMatrix_9 g i₀ v.1 = 4 * g := by simp         [arithmeticSubmodMatrix_9, hvAux]
      have e3A : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [hvAux]
      rw [e1, e2, e3A]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : mvPolynomialWittVector_3 p i₀ v = 0 := by simp [mvPolynomialWittVector_3, hvAux]
      have e3A : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [hvAux]
      rw [e1, e3A, pow_zero, map_one, one_mul]
      exact hXv v
  unfold inlBd2
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨hAevalEq_42, hwt, -⟩ := hsh b hb
  obtain ⟨U, hU, hUeqImpl⟩ := powEq_289 Φ hMulEqOne_2 hM hM' (l * p ^ m) (Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (hAevalEq_42 i₀)).1]) (by zify; linarith [(abs_le.mp (hAevalEq_42 i₀)).2])
  have hw := finsuppEqProd_3 (τ := Fin s × Fin m) (mvPolynomialWittVector_3 p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ mvPolynomialWittVector_3 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, hUeqImpl, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [supportEqFinsupp_4 p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (analyticAtMatrix p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hAevalEq_42 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (hMeasurableCondEq D _ (hD b)) (hMeasurableCondEq _ U hU))
    (prodMemSum Ψ b.support
      (fun v => (C (M' ^ mvPolynomialWittVector_3 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => powMemMul_2 Ψ (hvar v) (b v)))
end Arithmetic.submoduleMatrix.elim2.IntermediateFieldAlgCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 in
/-- 证明条件 MonotoneCondCond_12。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeCharP_13 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.MonotoneCondCond_12 p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q hMulEqOne_2 hM hM' hη hsh hD
  have key := Arithmetic.submoduleMatrix.elim2.IntermediateFieldAlgCond_2.inlBound_9 p K hCF Φ i₀ η Q hMulEqOne_2 hM hM' hη hsh hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, hZImpl⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have hZLePow : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (analyticAtMatrix p) b : ℤ) := by omega
    have hprodA : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (analyticAtMatrix p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [finsuppWeight_6]
    push_cast at hprodA ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨hAevalEq_42, -, hw2Aux⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have hcyAux : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) ≤
        ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ arithmeticSubmodMatrix_9 g i₀ i := by positivity
      have hr : (arithmeticSubmodMatrix_9 g i₀ i : ℤ) ≤ 8 * g := by
        unfold arithmeticSubmodMatrix_9; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (hAevalEq_42 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (analyticAtMatrix p) b + y * (p : ℤ) ^ m := by exact_mod_cast hw2Aux
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (analyticAtMatrix p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcyAux hP) hg
    have e3A : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have e4 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [finsuppWeight_6]
    push_cast at hsum ⊢
    linarith
end
end

/- P.M26718 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
namespace ArithSubmodMatrixCond_3
open MvPolynomial WVD
section wittVector_124
/-- 由 step 构造 stepTerminationBy。 -/ def stepTerminationBy {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then stepTerminationBy step k else 0) j
termination_by j
/-- 给出 stepTerminationBy step j 的等价表达式。 -/ theorem stepEq_26 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstepA : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    stepTerminationBy step j = step (stepTerminationBy step) j := by
  rw [stepTerminationBy]
  exact hstepA _ _ _ fun k hk => by simp [hk]
end wittVector_124
section Degree
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
/-- 归纳得 x ^ n ∈ Φ.F (n * a)。 -/ theorem powMemSpace (Φ : TotalTop K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx
/-- 证明 eval₂ c x Q ∈ Φ.F d。 -/ theorem evalMembership_18 (Φ : TotalTop K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hprodA : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      simpa using Φ.mul (powMemSpace Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (hprodA b.support))
/-- 证明 (pderiv i Q).totalDegree ≤ Q.totalDegree。 -/ theorem pderivEqZero {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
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
/-- 给出 (wittVec22 p K b Q).coeff 0 的等价表达式。 -/ theorem wittVectorEq_38 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (wittVec22 p K b Q).coeff 0 = f (evalIffAeval_2 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (coeffEqSupp p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v
/-- 由定义得关于系数的条件。 -/ theorem subsemiringDepEqCoeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (depSR.algIndepEqZero j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl
end Basic
section Witt
variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]
variable {s : ℕ}
/-- 用维特向量定义 wittVector_60。 -/ def wittVector_60 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → mvPolyWittVector_2 R s m) (o : Option (Fin s)) :
    WittVector p (mvPolyWittVector_2 R s m) :=
  o.elim (inlE p (C y) fun k : Fin m => e k) fun i => inlE p (C (ξ i)) fun k => X (i, k)
/-- 给出 (wittVector_60 p y ξ m e o).coeff 0 的等价表达式。 -/ theorem wittVectorEqElim_2 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → mvPolyWittVector_2 R s m) (o : Option (Fin s)) :
    (wittVector_60 p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl
/-- 化简左端为 e n。 -/ theorem wittVectorEq_148 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → mvPolyWittVector_2 R s m) {n : ℕ}
    (hn : n < m) : (wittVector_60 p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]
/-- 化简左端为 X (i, ⟨n, hn⟩)。 -/ theorem wittVectorEq_164 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → mvPolyWittVector_2 R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (wittVector_60 p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : mvPolyWittVector_2 R s m) else 0) = _
  simp [hn]
/-- 证明两侧 algIndepEqZero 的值相同。 -/ theorem subsemiringDepEq_3 (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → mvPolyWittVector_2 R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    depSR.algIndepEqZero j (wittVector_60 p y ξ m e o) = depSR.algIndepEqZero j (wittVector_60 p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [subsemiringDepEqCoeff, subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl
variable [Fact p.Prime] {H g : ℕ} {Φ : TotalTop K R s H} {y : R} {ξ : Fin s → R}
/-- 用维特向量定义 elimPderiv_3。 -/ def elimPderiv_3 (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (m : ℕ) (e : ℕ → mvPolyWittVector_2 R s m) (j : ℕ) : mvPolyWittVector_2 R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (wittVector_60 p y ξ m e (some i)).coeff (j + 1) +
      (wittVec22 p K (fun o => depSR.algIndepEqZero j (wittVector_60 p y ξ m e o)) E.P).coeff (j + 1))
/-- 取值为 stepTerminationBy (elimPderiv_3 p E m)。 -/ def elimPderiv_4 (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (m : ℕ) : ℕ → mvPolyWittVector_2 R s m :=
  stepTerminationBy (elimPderiv_3 p E m)
/-- 给出 elimPderiv_3 p E m e j 的等价表达式。 -/ theorem elimPderivEq_2 (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (m : ℕ) (e e' : ℕ → mvPolyWittVector_2 R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : elimPderiv_3 p E m e j = elimPderiv_3 p E m e' j := by
  unfold elimPderiv_3
  have ht : (fun o => depSR.algIndepEqZero j (wittVector_60 p y ξ m e o)) = fun o => depSR.algIndepEqZero j (wittVector_60 p y ξ m e' o) :=
    funext (subsemiringDepEq_3 p y ξ h)
  rw [ht]
  rfl
/-- 给出 elimPderiv_4 p E m j 的等价表达式。 -/ theorem elimPderivEq (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (m j : ℕ) :
    elimPderiv_4 p E m j = elimPderiv_3 p E m (elimPderiv_4 p E m) j :=
  stepEq_26 _ (elimPderivEq_2 p E m) j
/-- 证明给定的归属条件。 -/ theorem evalMemPow_2 (hW : CharPMonotoneCond p) (hT : MvPolyMonotoneCond) [CharP R p] (E : MvPolyWittVectorDegJacData p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : MulSubgroups (mvPolyWittVector_2 R s m)) (monotoneAux_93 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → mvPolyWittVector_2 R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittVec22 p K (fun o => depSR.algIndepEqZero j (wittVector_60 p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hWittVector_23, toAffineAux_6⟩, hI₁, redAux_15⟩ := hW (mvPolyWittVector_2 R s m) Ψ α (j + 1) monotoneAux_93
  obtain ⟨⟨matrixMvPoly_41, hMonicEq_2, algebraMapAux_171⟩, hI₀, -⟩ := hW (mvPolyWittVector_2 R s m) Ψ 0 (j + 1) monotoneAux_93
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hWittVector_7 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (toAffineAux_6 γ w).2 (hI₁ γ w h).1
  have hWittVector_6 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ matrixMvPoly_41.F γ := fun γ w h => (algebraMapAux_171 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (toAffineAux_6 _ w).2 ((hI₁ γ w h).2 h0)
  have hAddEq_36 : ∀ (γ : ℤ) w, w ∈ matrixMvPoly_41.F γ → AnalyticAtH Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (algebraMapAux_171 γ w).1 h k hk
  have hWittVectorEqBy_3 : ∀ (γ : ℤ) (t : mvPolyWittVector_2 R s m), t ∈ Ψ.F γ →
      AnalyticAtH Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, AnalyticAtH Ψ 0 (j + 1) (coeffEqSupp p K (mvPolyWittVector_2 R s m) r) := by
    intro r k _
    rw [zero_mul, coeffEqSupp, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, coeffEqSupp p K (mvPolyWittVector_2 R s m) r ∈ Ψ₁.F 0 := fun r => hWittVector_7 0 _ (hcst r)
  have hc₀ : ∀ r, coeffEqSupp p K (mvPolyWittVector_2 R s m) r ∈ matrixMvPoly_41.F 0 := fun r => hWittVector_6 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (depSR.algIndepEqZero j (wittVector_60 p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have hSubsemiringDepEqAdd : ∀ o, depSR.algIndepEqZero j (wittVector_60 p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, subsemiringDepEqCoeff, wittVectorEqElim_2]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have hcomapA : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_7 _ _ (hWittVectorEqBy_3 _ _ (hcomapA o))
  have ha₀ : ∀ o, a o ∈ matrixMvPoly_41.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_6 _ _ (hWittVectorEqBy_3 _ _ (hcomapA o))
  have varsX : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : mvPolyWittVector_2 R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine monotoneAux_93 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (arithmeticSubmodMatrix_9 g E.i₀ i : ℤ) := by
      unfold arithmeticSubmodMatrix_9; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (toAffineAux_6 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0Aux
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [subsemiringDepEqCoeff]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [wittVectorEq_148           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [wittVectorEq_164           p y ξ e i hnm]
          convert varsX i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := coeffEqSupp p K (mvPolyWittVector_2 R s m) with submodAux_696
  have hIsIntegral : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hValueEqZero_21 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have hPowEqAddMem : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have hdegAux : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, hrem⟩ := hT (WittVector p K) (WittVector p (mvPolyWittVector_2 R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P hWittVector_23 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hdegAux
  have hTotalDegreeLeSub : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ matrixMvPoly_41.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (mvPolyWittVector_2 R s m)) (Option (Fin s)) c matrixMvPoly_41 1 0 (g - 1) a 0 Q
      hMonicEq_2 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := wittVectorEq_38 p (IsScalarTower.toAlgHom K R (mvPolyWittVector_2 R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (hAddEq_36 _ _ (hTotalDegreeLeSub E.P hdegAux)) hP0
  obtain ⟨tt, httAux⟩ : ∃ tt : Option (Fin s) → WittVector p (mvPolyWittVector_2 R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hXDistinct : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (pderivEqZero o E.P).trans hdegAux
  have hAddEq_45 : ∀ o, AnalyticAtH Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httAux]; exact hWittVectorEqBy_3 _ _ (by simpa using hAddEq_36 _ _ (hTotalDegreeLeSub _ (hXDistinct o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hAddEq_36 _ _ (sub_mem (hTotalDegreeLeSub _ (hXDistinct o)) (hWittVector_6 _ _ (hAddEq_45 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, httAux]
    exact sub_eq_zero.2 rfl
  obtain ⟨iteratedPreimage, hp1, hp2, hp3, hPowEqZeroLe⟩ : ∃ iteratedPreimage : Bool × Option (Option (Fin s)) → WittVector p (mvPolyWittVector_2 R s m),
      iteratedPreimage (false, none) = eval₂ c a E.P ∧
      iteratedPreimage (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, iteratedPreimage (false, some o) = tt o * h o) ∧
      (∀ o, iteratedPreimage (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, iteratedPreimage x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun subringEqColEq => iteratedPreimage (true, subringEqColEq)),
      Fintype.sum_option (fun subringEqColEq => iteratedPreimage (false, subringEqColEq)), hp1, hp2]
    simp only [hp3, hPowEqZeroLe]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      CoeffCond_6 p Ψ α (-(2 * g : ℤ)) (j + 1) (iteratedPreimage x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) hPa)
    · rw [hp3]
      exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hWittVector_7 _ _ (hAddEq_45 o)) (hh₁ o)))
    · rw [hp2]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) hrem)
    · rw [hPowEqZeroLe]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := redAux_15 (-(2 * g : ℤ)) _ Finset.univ iteratedPreimage hball (j + 1) (by omega) le_rfl
  have subMemL : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine monotoneAux_93 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((toAffineAux_6 γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have hcoefA : ∀ x, (iteratedPreimage x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact subMemL _ _ hPa (by linarith)
    · rw [hp3, httAux, WVD.wittEqCoeff]
      simp [hh, subsemiringDepEqCoeff]
    · rw [hp2]; exact subMemL _ _ hrem (by linarith)
    · rw [hPowEqZeroLe]; exact subMemL _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have hIteratedPreimageMembership : (∑ x, iteratedPreimage x).coeff (j + 1) - ∑ x, (iteratedPreimage x).coeff (j + 1) + ∑ x, (iteratedPreimage x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    (add_mem) (monotoneAux_93 hle hcar) (sum_mem fun x _ => hcoefA x)
  rw [sub_add_cancel] at hIteratedPreimageMembership
  show (eval₂ c (fun o => depSR.algIndepEqZero j (wittVector_60 p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => depSR.algIndepEqZero j (wittVector_60 p y ξ m e o)) = a + h from funext hSubsemiringDepEqAdd, hsum]
  exact hIteratedPreimageMembership
/-- 归纳得给定的归属条件。 -/ theorem elimPderivMemPow (hW : CharPMonotoneCond p) (hT : MvPolyMonotoneCond) [CharP R p] (E : MvPolyWittVectorDegJacData p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : MulSubgroups (mvPolyWittVector_2 R s m)) (monotoneAux_93 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * elimPderiv_4 p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have hptAux : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have hdegAux : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have hNatDegreeLeN : ∀ o, evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => evalMembership_18 Φ _ hc0 _ hptAux ((pderivEqZero o E.P).trans hdegAux)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (hNatDegreeLeN (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have hMulEqOne_2 : E.M * E.M' = 1 := by
    simp only [MvPolyWittVectorDegJacData.M, MvPolyWittVectorDegJacData.M']
    linear_combination
      (E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, elimPderiv_4 p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (powMemSpace Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMulEqOne_2, one_pow, map_one, one_mul] at h3
    refine monotoneAux_93 (le_of_eq ?_) h3
    push_cast; ring
  have hr := evalMemPow_2 p hW hT E hα hg Ψ monotoneAux_93 hC hX (elimPderiv_4 p E m) hj he
  have hkeyAux : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [MvPolyWittVectorDegJacData.M']
    linear_combination (-E.u') * E.hu
  rw [elimPderivEq, elimPderiv_3, ← mul_assoc, mul_neg, ← map_mul, hkeyAux,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [wittVectorEq_164 p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have hr4 : arithmeticSubmodMatrix_9 g E.i₀ i = 4 * g := by simp [arithmeticSubmodMatrix_9, hi]
      rw [hr4] at hx
      refine monotoneAux_93 (le_of_eq ?_) (Ψ.mul (hC _ _ (powMemSpace Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (hNatDegreeLeN (some i))
        rwa [hg'] at this
      have hBaseEq_7 : arithmeticSubmodMatrix_9 g E.i₀ i = 8 * g := by simp [arithmeticSubmodMatrix_9, hi]
      rw [hBaseEq_7] at hx
      refine monotoneAux_93 ?_ (Ψ.mul (hC _ _ (powMemSpace Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (monotoneAux_93 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (powMemSpace Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring
/-- 给出 Y.coeff (j + 1) 的等价表达式。 -/ theorem coeffEqEval_13 [CharP K p] (hL : CharPWittVectorCond p) (E : MvPolyWittVectorDegJacData p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (elimPderiv_4 p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : mvPolyWittVector_2 R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have hEqAux_44 : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have hPolyEqEval : ∀ r, φ (C r) = f r := fun r => by rw [← hEqAux_44, eval₂_C]; rfl
  have hMvPolyEqMkQ : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← hEqAux_44, eval₂_X]
  have hmapAux : ∀ w : WittVector p K, WittVector.map φ (coeffEqSupp p K (mvPolyWittVector_2 R s m) w) = coeffEqSupp p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [coeffEqSupp, coeffEqSupp, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPolyEqEval, AlgHom.commutes]
  have hb0Aux : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hagreeA : ∀ o, depSR.algIndepEqZero j (o.elim Y x) =
      WittVector.map φ (depSR.algIndepEqZero j (wittVector_60 p y ξ m (elimPderiv_4 p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, subsemiringDepEqCoeff, subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · rw [wittVectorEqElim_2, hPolyEqEval, hb0Aux]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [wittVectorEq_148           p y ξ _ hnm, ← hEqAux_44]
          exact ih n (by omega) hnm
        · rw [wittVectorEq_164           p y ξ _ i hnm, hMvPolyEqMkQ]
          rfl
    · rw [map_zero]
  have hlinAux := hL (WittVector p K) A (Option (Fin s)) (coeffEqSupp p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at hlinAux
  rw [show (eval₂ (coeffEqSupp p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at hlinAux
  have htrAux : eval₂ (coeffEqSupp p K A) (fun o => depSR.algIndepEqZero j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 R s m)) (fun o => depSR.algIndepEqZero j (wittVector_60 p y ξ m (elimPderiv_4 p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext hmapAux).symm
    · funext o; exact hagreeA o
  have hlev : ∀ o, (eval₂ (coeffEqSupp p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    wittVectorEq_38 p f _ _ hb0Aux _
  rw [htrAux, WittVector.map_coeff, Fintype.sum_option] at hlinAux
  simp only [hlev, Option.elim_none, Option.elim_some] at hlinAux
  have hq : (f E.u * f (evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [elimPderivEq, elimPderiv_3, hEqAux_44]
  unfold wittVec22
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, hPolyEqEval]
  simp only [wittVectorEq_164 p y ξ _ _ hj, hMvPolyEqMkQ]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * hlinAux + (-Y.coeff (j + 1)) * hq
end Witt
end ArithSubmodMatrixCond_3
open MvPolynomial ArithSubmodMatrixCond_3 in
/-- 证明条件 MonotoneCondCond_5 p K。 -/ theorem primeCharP_17 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], MonotoneCondCond_5 p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => elimPderiv_4 p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    coeffEqEval_13 p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, monotoneAux_93, hΨ, naturalAux_62, finiteIndexAux_28⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (elimPderivMemPow p hW hT E hg hα Ψ monotoneAux_93 naturalAux_62 finiteIndexAux_28 j j.2)
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M58526 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open WVD
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MulSubgroups S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}
omit [Fact p.Prime] in
/-- 证明维特分量所需的滤过条件。 -/ theorem CoeffCond_6.mulLeMulOfNonnegRightGcongr (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtH Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))
omit [Fact p.Prime] in
/-- 证明条件 CoeffCond_6 p Φ α δ m a。 -/ theorem CoeffCond_6.mono (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (h : γ ≤ δ) : CoeffCond_6 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)
/-- 证明条件 CoeffCond_6。 -/ theorem CoeffCond_6.zero : CoeffCond_6 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _
/-- 证明条件 CoeffCond_6 p Φ α γ m (a + b)。 -/ theorem CoeffCond_6.add (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (hb : CoeffCond_6 p Φ α γ m b) :
    CoeffCond_6 p Φ α γ m (a + b) :=
  fun j hj => (AnalyticAtH.add (ha.mulLeMulOfNonnegRightGcongr hΦ hj) (hb.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl
/-- 证明条件 CoeffCond_6 p Φ α γ m (-a)。 -/ theorem CoeffCond_6.exAlgClos (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) : CoeffCond_6 p Φ α γ m (-a) :=
  fun j hj => (AnalyticAtH.exAlgClos (ha.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl
/-- 归纳得条件 CoeffCond_6。 -/ theorem CoeffCond_6.mprA (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, CoeffCond_6 p Φ α γ m (c i)) : CoeffCond_6 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoeffCond_6.zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
omit [Fact p.Prime] in
/-- 证明条件 CoeffCond_6 p Φ α γ m a。 -/ theorem CoeffCond_6.coeffCond_11 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) : CoeffCond_6 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    (ha j hj)
omit [Fact p.Prime] in
/-- 证明条件 CoeffCond_6 p Φ α (γ - α) m a。 -/ theorem CoeffCond_6.coeffCond_14 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) (h0 : a.coeff 0 = 0) :
    CoeffCond_6 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
/-- 证明条件 CoeffCond_6。 -/ theorem CoeffCond_6.wittVec6 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    CoeffCond_6 p Φ α γ m (ToSum.wittVec6 p i x) := by
  intro j _
  rw [ToSum.wittVecE18]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _
/-- 证明条件 CoeffCond_6 p Φ α γ m b。 -/ theorem CoeffCond_6.congr (ha : CoeffCond_6 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : CoeffCond_6 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj
/-- 证明条件 CoeffCond_6 p Φ α (γ + δ) m (a * b)。 -/ theorem CoeffCond_6.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (hb : CoeffCond_6 p Φ α δ m b) :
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
/-- 用系数定义 addSubgroupWittVector。 -/ def addSubgroupWittVector (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) :=
  { carrier := {a | CoeffCond_6 p Φ α γ m a}
  , add_mem' ha hb := CoeffCond_6.add hΦ ha hb
    zero_mem' := CoeffCond_6.zero
    neg_mem' ha := CoeffCond_6.exAlgClos hΦ ha }
/-- 用维特向量定义 wittVector_92。 -/ def wittVector_92 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : MulSubgroups (WittVector p S) where
  F γ := addSubgroupWittVector hΦ α γ m
  one := by
    show CoeffCond_6 p Φ α 0 m 1
    exact CoeffCond_6.coeffCond_11 hΦ AnalyticAtH.ackMem
  mul {x y u v} hu hvAux := by
    show CoeffCond_6 p Φ α (x + y) m (u * v)
    exact CoeffCond_6.mul hΦ hu hvAux
/-- 给出系数的等价表达式。 -/ theorem coeffEqWittVector_3 (j : ℕ) (a b : WittVector p S) :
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
/-- 证明维特分量所需的滤过条件。 -/ theorem CoeffCond_6.wittVectorStrictBound (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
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
/-- 证明给定元素属于指定的滤过层。 -/ theorem CoeffCond_6.coeffMemPow_3 (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (hb : CoeffCond_6 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [coeffEqWittVector_3]
  exact (AnalyticAtH.add (ha.wittVectorStrictBound hΦ hj) (hb.wittVectorStrictBound hΦ hj)) j le_rfl
/-- 归纳得给定元素属于指定的滤过层。 -/ theorem CoeffCond_6.coeffMembership_4 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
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
/-- 证明条件 CharPMonotoneCond。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeArith : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.CharPMonotoneCond p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨wittVector_92 hΦ α m, fun γ δ h a ha => CoeffCond_6.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨CoeffCond_6.coeffCond_11 hΦ ha, fun h0 => CoeffCond_6.coeffCond_14 hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => CoeffCond_6.coeffMembership_4 hΦ t c hc hjm⟩
end
end

/- P.M25500 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 证明 E.M * E.M' = 1。 -/ theorem MvPolyWittVectorDegJacData.mulEqOne_129 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'
/-- 给出 eval₂ φ x (aeval g Q) 的等价表达式。 -/ theorem evalEq_340 {R A σ : Type} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : σ → MvPolynomial σ R) (x : σ → A) (Q : MvPolynomial σ R) :
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q := by
  refine MvPolynomial.induction_on (motive := fun Q =>
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q) Q ?_ ?_ ?_
  · intro a
    simp [aeval_C, algebraMap_eq, eval₂_C]
  · intro P Q hP hQ
    simp only [map_add, eval₂_add, hP, hQ]
  · intro P v hP
    simp only [map_mul, eval₂_mul, aeval_X, eval₂_X, hP]
/-- 给出 eval₂ φ x (inlBd2 i₀ η M' N Q) 的等价表达式。 -/ theorem evalEq_426 {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {s m : ℕ} (i₀ : Fin s)
    (η : Fin m → mvPolyWittVector_2 R s m) (M' : R) (N : ℕ) (Q : mvPolyWittVector_2 R s m) (x : Fin s × Fin m → A) :
    eval₂ φ x (inlBd2 i₀ η M' N Q) =
      φ M' ^ N * eval₂ φ (fun v => if v.1 = i₀ then eval₂ φ x (η v.2) else x v) Q := by
  rw [inlBd2, eval₂_mul, eval₂_C, map_pow, evalEq_340]
  congr 2
  funext v
  split_ifs <;> simp [eval₂_X]
end Arithmetic.submoduleMatrix.elim2
open MvPolynomial Arithmetic.submoduleMatrix.elim2 in
/-- 证明条件 RootWittVectorCond。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeCharP_15 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.RootWittVectorCond p K := by
  intro p _ K _ _ s g H m N B R _ _ _ Φ 𝒯 η hη Q₀ A _ _ z β
  have key : ∀ n β, 𝒯.rk β ≤ n →
      eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
        z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
          (rootInlBound p K 𝒯 η N Q₀ n β) := by
    intro n
    induction n with
    | zero =>
      intro β hβ
      have hr : β = 𝒯.root := by
        by_contra h
        have hlt := (𝒯.step β h).1
        omega
      subst hr
      simp [rootInlBound, 𝒯.genEqOne]
    | succ n ih =>
      intro β hβ
      by_cases hr : β = 𝒯.root
      · subst hr
        simp [rootInlBound, 𝒯.genEqOne]
      · have hlt := (𝒯.step β hr).1
        have hsub : (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then
              eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (η β v.2)
            else (z.x β v.1).coeff ((v.2 : ℕ) + 1)) =
            fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1) := by
          funext v
          split_ifs with hvAux
          · rw [hvAux]
            exact (hη β hr A z.f (z.x (𝒯.par β) (𝒯.pos β)) (z.x β) (z.subMemL _ _) (z.subMemL β) (z.rel β hr) v.2).symm
          · exact (z.statement_eq_proof_type β hr v.1 hvAux ((v.2 : ℕ) + 1) (by omega)).symm
        have hMulEqOne_2 : z.f (𝒯.E β hr).M ^ N * z.f (𝒯.E β hr).M' ^ N = 1 := by
          rw [← mul_pow, ← map_mul, MvPolyWittVectorDegJacData.mulEqOne_129, map_one, one_pow]
        have hfe : rootInlBound p K 𝒯 η N Q₀ (n + 1) β =
            inlBd2 (𝒯.pos β) (η β) (𝒯.E β hr).M' N (rootInlBound p K 𝒯 η N Q₀ n (𝒯.par β)) := by
          simp only [rootInlBound, dif_neg hr]
        rw [hfe, evalEq_426, hsub, ih (𝒯.par β) (by omega), 𝒯.genEq_5 β hr, map_mul, mul_pow]
        linear_combination (-(z.f (𝒯.jac (𝒯.par β)) ^ N * eval₂ z.f.toRingHom
          (fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1)) (rootInlBound p K 𝒯 η N Q₀ n (𝒯.par β)))) * hMulEqOne_2
  exact key _ β le_rfl
end
end

end
