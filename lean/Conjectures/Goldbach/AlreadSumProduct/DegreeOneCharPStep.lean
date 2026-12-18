import Conjectures.Goldbach.AlreadSumProduct.DegreeOneTransfer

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

/-! 在正特征下检验一次转移所需的代换。 -/

/- P.M36589 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.DenCofCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V
variable {p : ℕ} [Fact p.Prime]
/-- 用维特向量定义 wittVector_19。 -/ def wittVector_19 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff
/-- 给出 wittVector_19 p n S y 的等价表达式。 -/ theorem wittVectorEqCoeff_2 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_19 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl
/-- 用多项式取值定义 grpOverInr。 -/ def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)
variable {K : Type} [Field K] {n : ℕ}
/-- 取值为 ⟨(l, 0), hn⟩。 -/ def bottomA {ι : Type} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩
omit [Fact p.Prime] in
/-- 化简左端为 X (bottomA hn l)。 -/ theorem aevalEqEqBottom {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalId p (fun _ : ι => n) K l).coeff 0 = X (bottomA hn l) := by
  simp [aevalId, hn, bottomA]
omit [Fact p.Prime] in
/-- 化简左端为 (x l).coeff 0。 -/ theorem aevalEqEqCoeff_3 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x ((aevalId p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalEqEqBottom hn]
  exact depEqCoeff (K := K) x _
/-- 给出 ev K _ x (grpOverInr p K n l) 的等价表达式。 -/ theorem coeffEq_9 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x (grpOverInr p K n l) = wittVector_19 p n S (x l) := by
  rw [grpOverInr, map_pow, aevalEqEqCoeff_3 hn, wittVectorEqCoeff_2]
/-- 证明 grpOverInr p K n l 属于右端集合。 -/ theorem submodDepMembership {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    grpOverInr p K n l ∈ smDep p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [grpOverInr, aevalEqEqBottom hn, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [natBd, bottomA, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring
/-- 证明 grpOverInr p K n l 属于右端集合。 -/ theorem submodDepMembership_2 {ι : Type} (hn : 0 < n) (l : ι) : grpOverInr p K n l ∈ smDep p (fun _ : ι => n) K 1 1 :=
  submodDepMembership hn 1 l
/-- 证明 A ∈ smDep p _ K ω b。 -/ theorem qMemDep {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω a) (hab : a ≤ b) :
    A ∈ smDep p _ K ω b :=
  depIffSupp.2 fun c hc => (depIffSupp.1 h c hc).trans hab
/-- 证明 A ∈ smDep p _ K ω (t₀ * c)。 -/ theorem pMemSubmodDep {ι : Type} {ω : ι → ℝ} {A : MatCoeffCarrier K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ smDep2 p _ K 1 c) : A ∈ smDep p _ K ω (t₀ * c) := by
  refine SuppWt.qMemDep2 (ω' := fun _ => t₀) hω le_rfl (depIffSupp.2 fun a ha => le_of_eq ?_)
  rw [← depIffSupp2.1 h a ha]
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 归纳得左端属于 smDep p _ K 1 (∑ a ∈ s, d a)。 -/ theorem prodMemDep {ι α : Type} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ smDep p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ smDep p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
/-- 将左端的代入值写成右端的系数。 -/ theorem aevalEqEqCoeff_2 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι) (x : Pt p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((mvPolyWittVector p K (fun a => aevalId p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (mvPolyWittVector p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (mvPolyWittVector p K (fun a => aevalId p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (mvPolyWittVector p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [mvPolyWittVector, WittVector.map_coeff]
    · simp [mvPolyWittVector, aevalEqEqCoeff_3 hn]
  exact DFunLike.congr_fun h F
/-- 给出 mvPolyWittVector 的计算公式。 -/ theorem derivationEq_4 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    mvPolyWittVector p K x (specialize c F) = derivationAux_2 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (mvPolyWittVector p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      derivationAux_2 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [mvPolyWittVector, derivationAux_2]
  exact DFunLike.congr_fun h F
/-- 给出代入值的等价表达式。 -/ theorem grpOverEqAeval {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (h : MvPolynomial ι K) : ev K _ x (grpOver p (fun _ : ι => n) K h) = aeval (fun l => wittVector_19 p n S (x l)) h := by
  have : (ev K _ x).comp (grpOver p (fun _ : ι => n) K) = aeval fun l => wittVector_19 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X]
    show ev K _ x (grpOverInr p K n l) = _
    exact coeffEq_9 hn x l
  exact DFunLike.congr_fun this h
/-- 证明给定元素属于指定的滤过层。 -/ theorem aevalEqMemTotalDegree [CharP K p] {α : Type} (hn : 0 < n) (F : MvPolynomial α (WittVector p K)) :
    (mvPolyWittVector p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      smDep p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (mvPolyWittVector p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittVector_19 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α))))
        (fun a => grpOverInr p K n a) F := by
    rw [← wittVectorEqCoeff_2, mvPolyWittVector, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittVector_19 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α)))) (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [wittVectorEqCoeff_2, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => powDep (submodDepMembership_2 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha
section Homogenize
variable {σ : Type}
/-- 用有限和定义 aevalEq_19。 -/ def aevalEq_19 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)
/-- 证明 a.degree ≤ e。 -/ theorem degreeLeE {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he
/-- 证明条件 (aevalEq_19 e h).IsHomogeneous e。 -/ theorem aevalEqIsHomog {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (aevalEq_19 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degreeLeE he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)
/-- 给出 aeval x (aevalEq_19 e h) 的等价表达式。 -/ theorem aevalEq_38 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (aevalEq_19 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [aevalEq_19, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degreeLeE he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ), Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) * ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]
/-- 证明 aevalEq_19 e h 非零。 -/ theorem aevalEqNeZero_2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    aevalEq_19 e h ≠ 0 := by
  intro H
  have := aevalEq_38 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize
/-- 证明条件 EvalCond p K n den num A。 -/ theorem evalCondDen {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : MatCoeffCarrier K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (mvPolyWittVector p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, mvPolyWittVector p K (x ∘ Sum.inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    EvalCond p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hmapAux : ∀ F, mvPolyWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (mvPolyWittVector p K (x ∘ Sum.inl) F) := by
    intro F
    have : mvPolyWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (mvPolyWittVector p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [mvPolyWittVector, WittVector.map_coeff]
      · simp [mvPolyWittVector, Pt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (Pt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hmapAux, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hmapAux, hmapAux, ← hrel l, map_mul]; rfl)
  rw [← sfE] at key
  exact hj (by rw [key, map_zero])
/-- 证明 u * (v * y) = y。 -/ theorem mulEqY {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) : u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]
/-- 证明 y.coeff 0 非零。 -/ theorem coeffNeZero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) : y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
/-- 证明单射性。 -/ theorem injectiveAux_22 {σ ν φ : Type} : Function.Injective (LeadInlCarrier.isOfFinOrderEqValEq (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [LeadInlCarrier.isOfFinOrderEqValEq]
/-- 按构造子分别给出 inlInr_26 的值。 -/ def inlInr_26 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ
  | none => .inl (LeadInlCarrier.polynomialMvPoly_5 f s)
  | some i => .inr (some (f, s, i))
/-- 证明单射性。 -/ theorem injectiveInlInr {ι ζ φ : Type} (s : Bool) (f : φ) : Function.Injective (inlInr_26 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [inlInr_26]
section SubgroupCoreConditionCondition
variable (p K n) {ι ζ φ : Type} [Fintype φ]
/-- 用有限和定义 cexpAux_3。 -/ def cexpAux_3 (j : Fin 4) (s : Bool) (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  ∑ f, grpOverInr p K n (.inl (.inr (.inl (f, j)))) * pull p K n (inlInr_26 s f) (R' f)
/-- 用积定义 inlInr_32。 -/ def inlInr_32 (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  grpOverInr p K n (.inl (.inr (.inr 1))) * cexpAux_3 p K n 2 true R'
/-- 用积定义 cexpInr。 -/ def cexpInr (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  cexpAux_3 p K n 3 false R' + grpOverInr p K n (.inr none) * cexpAux_3 p K n 2 true R'
/-- 用维特向量定义 aevalEqCof。 -/ def aevalEqCof {γ σ ν : Type} (c' : Option γ → WittVector p K) (cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (A' : MatCoeffCarrier K n (Option σ)) : MatCoeffCarrier K n (LeadInlCarrier (σ ⊕ ν) φ) :=
  (mvPolyWittVector p K (fun a => aevalId p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n LeadInlCarrier.isOfFinOrderEqValEq A'
end SubgroupCoreConditionCondition
end Arithmetic.V.DegreeOneTransfer.DenCofCond
namespace Arithmetic.V.DegreeOneTransfer
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V DenCofCond
open Classical in
/-- 证明条件 SubmodMatrixCoreCond_7。 -/ theorem boundDen : SubmodMatrixCoreCond_7 := by
  intro hGGIndepHspanHsize bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e den cof num hn hW hP
  obtain ⟨naturalAux_78, carrierAux_29, -⟩ := bound (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + naturalAux_78, fun p _ c' c hc m Q A R h h0 he hEq34 supportCoeff_37 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, hpullImpl, hclear⟩ := hGGIndepHspanHsize p (ResGeo.PFC p) n
  choose R' hR' using fun i f => hclear k (R i f) hn ((supportCoeff_37 i).2 f).1
  choose A' hA' using fun i => hclear k (A i) hn (supportCoeff_37 i).1
  have hk : ((n * k + 2 + naturalAux_78 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ naturalAux_78 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, pull p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpAux_3 p (ResGeo.PFC p) n (ι := σ ⊕ ν) j b (R' i) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulDep (submodDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, pull p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmodDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S]
      (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ) S),
      (mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (ResGeo.PFC p) _ x (inlInr_32 p _ n (R' i) -
        grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
      ev (ResGeo.PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den) *
          grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h)) -
        ∑ i, pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
    simp only [derivationEq_4] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c' g) with hcSImpl
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g) with hcc
    have hden : IsUnit (derivationAux_2 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨hExistsLeftInv, hSubringEq_4⟩ := hN.exists_left_inv
    have hInlEq_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringEq_4
    set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l))) with adicAbvAddLeMax_2
    have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlEq_9
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -derivationAux_2 cc t (𝒜.W.coeff 0) with wittVectorDerivation
    have hΘ : evalDerivation cc t Θ 𝒜.W = 0 := by
      rw [evalDerivation, 𝒜.monic.eq_X_add_C hW]
      simp [wittVectorDerivation]
    obtain ⟨hunit, hidAux, hEval6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
    obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
    obtain ⟨hz, hE1⟩ := (hEval6 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz hE1 hidAux hnuImpl
    obtain ⟨hMvPolySpecialises, hHahnSeriesEq_2⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) =
        wittVector_19 p n S (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.β f)) *
          ev (ResGeo.PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((supportCoeff_37 i).2 f).2 S t Θ _ _ (coeffNeZero hD) hΘ
        (fun j => mulEqY hHahnSeriesEq_2 _) (mulEqY hHahnSeriesEq_2 _)
    have complexAux_13 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b)) * (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination hMvPolySpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesEq_2
    have hValueEqZero_16 : ∀ i f b, ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) =
        wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
          ev (ResGeo.PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(hpullImpl _ (injectiveInlInr b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuImpl f b)) (fun j => complexAux_13 f b j)
    have hd : wittVector_19 p n S hMvPolySpecialises * wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) = 1 := by
      rw [← map_mul, hHahnSeriesEq_2, map_one]
    have hcoordEach : ∀ i f b, ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) *
        wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) = wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
          wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) * ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [hValueEqZero_16, hQ i f, map_mul]
      linear_combination -(wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
        wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) *
        ev (ResGeo.PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f))) *
          ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (derivationAux_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) j b) *
          ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f'))) * hcoordEach i f b
    have hprodA : ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
    have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
    have hidImpl_2 := congrArg (wittVector_19 p n S) hidAux
    simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
    have hEquivPerm : ∀ i (j : Fin 4) b, ev (ResGeo.PFC p) _ x (cexpAux_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) := fun i j b => by
      simp only [cexpAux_3, map_sum, map_mul, coeffEq_9 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm, coeffEq_9 hn,
        coeffEq_9 hn, coeffEq_9 hn]
      refine (mul_left_inj' hprodA).1 ?_
      rw [zero_mul]
      linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
        ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) * hPowBoundEqZero
    ·
      have hSubfieldEq_3 : ev (ResGeo.PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den)) =
          wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) den) := by
        rw [aevalEqInl, map_pow, aevalEqEqCoeff_2 hn Sum.inl, derivationEq_4]
        rfl
      have tendsto16 := grpOverEqAeval (K := ResGeo.PFC p) hn (fun l => t (.inl l)) h
      have hSubfieldGt : ev (ResGeo.PFC p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ => n) x
          (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h))) =
          wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := by
        rw [grpOverEqAeval hn, aeval_rename, aevalEq_38 he _ (fun l => wittVector_19 p n S (t (.inl l))) (fun l => by
          show wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
            wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← tendsto16, hEq34, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (ResGeo.PFC p) _ x (pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i))) =
          wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hpullImpl _ Sum.inl_injective).2.2.1, aevalEqCof, map_mul, map_pow,
          aevalEqEqCoeff_2 hn (fun a => a), (hpullImpl _ injectiveAux_22).2.2.1, derivationEq_4,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ LeadInlCarrier.isOfFinOrderEqValEq) (fun l => t (.inl l)) (coeffNeZero hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hSubfieldEq_3, hSubfieldGt, map_sum]
      simp only [map_mul, hAv, inlInr_32, coeffEq_9 hn, hEquivPerm]
      refine (mul_left_inj' hprodA).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i)) * (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 true f) (R' i f)))) *
            ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
          wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl)
              (derivationAux_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) * ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) * wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) *
        ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i)) * hidImpl_2 - hs
  refine ⟨m, fun i => inlInr_32 p _ n (R' i), fun i => cexpInr p _ n (R' i),
    fun i => aevalEqCof p _ n c' cof (A' i), aevalEq_19 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aevalEqNeZero_2 he h0, aevalEqIsHomog he,
    evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulDep (submodDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (submodDepMembership hn τ _) (hτ f).2.1) (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith)
  · exact add_mem (qMemDep (hInrMembership i 3 false) (by linarith))
      (qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith))
  · refine qMemDep (mulDep (aevalEqMemTotalDegree hn _)
      ((hpullImpl _ injectiveAux_22).1 1 _ _ (by rw [Pi.one_comp]; exact SuppWt.qDep (hA' i).1))) ?_
    have := carrierAux_29 (WittVector p (ResGeo.PFC p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ naturalAux_78 := by exact_mod_cast this
    linarith
  · exact evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M66370 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open NumberField Module AbcStatement
open Arithmetic.modularCard (varLocalHeight logDiscr)
section Laws
variable {F : Type} [Field F] [NumberField F]
/-- 估计 varLocalHeight (x * y) 的上界。 -/ private lemma mulLeAdd_3 (bGt : NumFieldMaxCond) (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1
/-- 估计 varLocalHeight (x + y) 的上界。 -/ private lemma addLeMax_5 (bGt : NumFieldMaxCond) (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 :=
  ((bGt F).2 x y).2.1
/-- 给出 intHt (Algebra.norm ℤ x) 的等价表达式。 -/ private lemma normEqInfinitePlace (bGt : NumFieldMaxCond) (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.1 hx
/-- 证明两组条件等价。 -/ private lemma infinitePlaceIff (bGt : NumFieldMaxCond) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL
/-- 证明 varLocalHeight (n : 𝓞 F) = intHt n。 -/ private lemma arithmeticEqLog (bGt : NumFieldMaxCond) (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n
/-- 证明 varLocalHeight (0 : 𝓞 F) = 0。 -/ private lemma valueEqZero_33 (bGt : NumFieldMaxCond) : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [intHt]
/-- 估计 varLocalHeight (k : 𝓞 F) 的上界。 -/ private lemma mulBoundAux_99 (bGt : NumFieldMaxCond) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    varLocalHeight (k : 𝓞 F) ≤ (⌈intHt k⌉₊ : ℝ) * L := by
  rw [arithmeticEqLog bGt]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)
/-- 估计 varLocalHeight (A + B) 的上界。 -/ private lemma addBound_274 (bGt : NumFieldMaxCond) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : varLocalHeight A ≤ N₁ * L)
    (h₂ : varLocalHeight B ≤ N₂ * L) (hL : 1 ≤ L) : varLocalHeight (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (addLeMax_5 bGt A B).trans ?_
  have hMulEqMulNonneg_16 : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hMulEqMulNonneg_24 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (varLocalHeight A) (varLocalHeight B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith
/-- 估计 varLocalHeight (A * B) 的上界。 -/ private lemma mulLeAdd_30 (bGt : NumFieldMaxCond) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : varLocalHeight A ≤ N * L) (h₂ : varLocalHeight B ≤ L) :
    varLocalHeight (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (mulLeAdd_3 bGt A B).trans ?_
  push_cast
  linarith
end Laws
section Substitution
variable {γ α R : Type} [CommRing R]
/-- 化简左端为 MvPolynomial.C (k : R)。 -/ private lemma mvPolyEq_157 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp
/-- 给出 specialize c (p + q) 的等价表达式。 -/ private lemma addEq_571 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp
/-- 化简左端为 specialize c p * MvPolynomial.C (c g)。 -/ private lemma mvPolyEq_185 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp
/-- 化简左端为 specialize c p * MvPolynomial.X l。 -/ private lemma mvPolyEq_217 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp
/-- 以 1 作为左端的上界。 -/ private lemma mvPolyLeOne_2 (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp
/-- 化简左端为 k。 -/ private lemma derivationEqMvPoly (c : γ → R) (x : α → R) (k : ℤ) :
    derivationAux_2 c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [Arithmetic.V.derivationAux_2]
/-- 化简左端为 c g。 -/ private lemma derivationEq_95 (c : γ → R) (x : α → R) (g : γ) :
    derivationAux_2 c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [Arithmetic.V.derivationAux_2]
/-- 化简左端为 x l。 -/ private lemma derivationEq_125 (c : γ → R) (x : α → R) (l : α) :
    derivationAux_2 c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [Arithmetic.V.derivationAux_2]
end Substitution
/-- 证明条件 MvPolyTotalDegreeCond_37。 -/ theorem mvPolyInductionOn_11 (bGt : NumFieldMaxCond) : MvPolyTotalDegreeCond_37 := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈intHt k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [mvPolyEq_157, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [mvPolyEq_157, MvPolynomial.coeff_C]
        split_ifs
        · exact mulBoundAux_99 bGt k hL
        · rw [valueEqZero_33 bGt]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [derivationEqMvPoly]
        exact mulBoundAux_99 bGt k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [addEq_571]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [addEq_571, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact addBound_274 bGt ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact addBound_274 bGt ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvPolyEq_185]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvPolyEq_185, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact mulLeAdd_30 bGt ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, derivationEq_95]
          exact mulLeAdd_30 bGt ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvPolyEq_217]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (mvPolyLeOne_2 l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvPolyEq_217, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [valueEqZero_33 bGt]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, derivationEq_125]
          exact mulLeAdd_30 bGt ((hs F c L hL hc).2 x hx) (hx l)
/-- 证明条件 NumFieldIdealCond。 -/ theorem finrankCastPos (bGt : NumFieldMaxCond) (cofAux : NumFieldIdealCond_15) : NumFieldIdealCond := by
  intro F _ _ I hI t ht
  classical
  have hd0Aux : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have inlInr : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hNpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hDBound : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 hd0Aux.le)
  have hExpEqLeCeil : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have hXPos : (0 : ℝ) < X := by linarith
  have hXLeMax : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have hLogEqLogLeLog_23 : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hExpEqLeCeil
    rwa [Real.log_exp] at this
  have hLogEqBy_158 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log hXPos hXLeMax
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have hprodA : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have e3A : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => e3A w), Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, hDBound, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log hNpos]
  obtain ⟨u, hIntegerEq_2, hu0, hubAux⟩ :=
    cofAux F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) hprodA.ge
  have hKMem3 : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hValEqZeroLtIff_2 : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr hKMem3
  have hupAux : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ logDiscr F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (hValEqZeroLtIff_2 w) (hubAux w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← normEqInfinitePlace bGt u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 hIntegerEq_2)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hNeA : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hNeA) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold intHt
    exact Real.log_le_log hNpos (hle.trans (le_max_right _ _))
  have hXne : X ≠ 0 := by exact_mod_cast hXPos.ne'
  have hClBallMem : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact hXne (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have hLogEqBy_18 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul hXPos.ne' (hValEqZeroLtIff_2 w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have hA0Aux : 0 ≤ logDiscr F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have germAux_15 : ∀ w, e w ≤ logDiscr F + Real.log 2 := by
    intro w
    rw [he, hLogEqBy_18]
    linarith [hupAux w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, hLogEqBy_18]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hmult]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left hLogEqLogLeLog_23 hd0Aux.le
      rwa [hDBound] at this
    rw [hD] at h1
    linarith
  have hlowAux : ∀ w, -((finrank ℚ F : ℝ) * (logDiscr F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (logDiscr F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (germAux_15 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) hA0Aux)
    rw [← Finset.sum_mul, hmult] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (logDiscr F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases hIsInt3 : 0 ≤ e w
    · linarith [mul_nonneg hd0Aux.le hA0Aux]
    · have hNotLeEq := not_le.mp hIsInt3
      nlinarith
  have hLog3 : Real.log 2 ≤ logDiscr F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ hIntegerEq_2, mul_ne_zero hClBallMem hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := hlowAux w
    nlinarith
  · have := germAux_15 w
    nlinarith
/-- 证明条件 NumFieldLogCond_2。 -/ theorem mvPolyAux_128 (bGt : NumFieldMaxCond) : NumFieldLogCond_2 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy diffExp hw using fun i => logPos_9 (x i)
  choose y₀ hy₀ using hy
  have hRkE : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => hRkE j) (Finset.mem_univ i)
  have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hNpos : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have hLogBound_38 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => diffExp i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, hNpos, hLogBound_38,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two hd0Aux) (Finset.sum_nonneg fun j _ => hRkE j)
  rw [infinitePlaceIff bGt _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have hExpEqLtOfLtOfLe : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast hNpos
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hLogBound_38
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) hd0Aux)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul hExpEqLtOfLtOfLe hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf
/-- 证明条件 SubmodMatrixCoreCond_3。 -/ theorem bGtMvPoly : SubmodMatrixCoreCond_3 := fun bGt => ⟨finrankCastPos bGt, mvPolyInductionOn_11 bGt, mvPolyAux_128 bGt⟩
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M70218 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
namespace MemMulMemMulInductionOnTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 证明 A ∈ smDep p _ K ω y。 -/ theorem qMemDep {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω x) (hxy : x ≤ y) :
    A ∈ smDep p _ K ω y := depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hxy
/-- 归纳得左端属于 smDep p _ K ω (∑ i ∈ s, d i)。 -/ theorem prodMemDep {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ smDep p _ K ω (d i)) : ∏ i ∈ s, A i ∈ smDep p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
/-- 证明 ∏ j, A j ∈ smDep p _ K ω (a * γ)。 -/ theorem prodMemSubmodDep {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatCoeffCarrier K n ι)
    (h : ∀ j, A j ∈ smDep p _ K ω γ) : ∏ j, A j ∈ smDep p _ K ω (a * γ) := by
  have := prodMemDep Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
/-- 归纳得 x * y ∈ M * smDep p _ K 1 (c + c')。 -/ theorem mulMemDep_2 {ι : Type} {M : Submodule K (MatCoeffCarrier K n ι)} {c c' : ℝ} {x y : MatCoeffCarrier K n ι}
    (hx : x ∈ M * smDep p _ K 1 c) (hy : y ∈ smDep p _ K 1 c') : x * y ∈ M * smDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mulDep hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz
/-- 估计 sm15 p K n b r * smDep p _ K 1 c 的上界。 -/ theorem submodBound_11 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    sm15 p K n b r * smDep p _ K 1 c ≤ sm15 p K n k r * smDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => qMemDep h (by exact_mod_cast hb)))
    fun _ h => qMemDep h hc
/-- 取值为 ⟨(l, j), h⟩。 -/ def isOfFinOrderEqValEq {ι : Type} (l : ι) (j : ℕ) (h : j < n) : inrE fun _ : ι => n := ⟨(l, j), h⟩
/-- 用多项式取值定义 grpOverInr。 -/ def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)
/-- 用维特向量定义 wittVector_63。 -/ def wittVector_63 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff
/-- 给出 wittVector_63 p n S y 的等价表达式。 -/ theorem wittVectorEqCoeff_22 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_63 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl
/-- 证明 grpOverInr p K n l ∈ smDep p _ K 1 1。 -/ theorem submodDepMembership_3 {ι : Type} (hn : 0 < n) (l : ι) : grpOverInr p K n l ∈ smDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aevalId p (fun _ : ι => n) K l).coeff 0 = (X (isOfFinOrderEqValEq l 0 hn) : MatCoeffCarrier K n ι) := dif_pos hn
  rw [grpOverInr, hu, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natBd, isOfFinOrderEqValEq, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp
omit [Fact p.Prime] in
/-- 给出 pull 的计算公式。 -/ theorem aevalEqEq_53 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aevalId p (fun _ : α => n) K a).coeff j) =
      (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = X (isOfFinOrderEqValEq a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]
/-- 证明条件 EvalCond。 -/ theorem evalCondDen_2 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatCoeffCarrier K n (α ⊕ β)) (g : MatCoeffCarrier K n (α ⊕ β))
    (h : ∀ j, EvalCond p K n den num (P j - g * R j)) :
    EvalCond p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]
/-- 证明条件 EvalCond p K n den num (Y ^ a - Z ^ a)。 -/ theorem evalCondDen_3 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatCoeffCarrier K n (α ⊕ β)} (a : ℕ) (h : EvalCond p K n den num (Y - Z)) :
    EvalCond p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]
/-- 给出 aevalEqInl_2 的计算公式。 -/ theorem pullInl {α β : Type} (u : α) :
    aevalEqInl_2 p K n (β := β) u = pull p K n Sum.inl (grpOverInr p K n u) := by
  rw [grpOverInr, map_pow, aevalEqEq_53]
  rfl
/-- 给出 aevalEqInl 的计算公式。 -/ theorem denPull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    aevalEqInl p K n (β := β) den =
      pull p K n Sum.inl ((mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, aevalEqInl]
  congr 1
  have hmapAux : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (mvPolyWittVector p K (aevalId p (fun _ : α => n) K)) = mvPolyWittVector p K fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [mvPolyWittVector, comp_eval₂Hom, mvPolyWittVector]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact aevalEqEq_53 a j
  rw [← hmapAux, RingHom.comp_apply, WittVector.map_coeff]
  rfl
variable [CharP K p]
/-- 证明给定元素属于指定的滤过层。 -/ theorem denSubmodDep {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : aevalEqInl p K n (β := β) den ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := by
  have key : aevalEqInl p K n (β := β) den =
      ((wittVector_63 p n (MatCoeffCarrier K n (α ⊕ β))).comp (mvPolyWittVector p K fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, mvPolyWittVector, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittVector_63 p n (MatCoeffCarrier K n (α ⊕ β))).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatCoeffCarrier K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, wittVectorEqCoeff_22, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => powDep (submodDepMembership_3 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this
end MemMulMemMulInductionOnTheory
open MemMulMemMulInductionOnTheory in
/-- 证明条件 BirationalDataCond_7。 -/ theorem mulLeMulLeftLeSucc : BirationalDataCond_7 := by
  intro hGGIndepHspanHsize n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEq34 hτ hfam
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨hPull_12, -, -, hdiscAux_3, -⟩ := hGGIndepHspanHsize p K n
  obtain ⟨T, hCoeffNormDen_2, cofNorm, hNatDegreeEq_2, hCoeffNormDen⟩ := hPull_12 α β den num N 1 hn one_pos hden hnum hEq34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aevalEqInl p K n (β := β) den with den12
  set H : MatCoeffCarrier K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h) with hP3
  set sm41 : MatCoeffCarrier K n (α ⊕ β) := aevalEqInl_2 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeA : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := denSubmodDep hn hden
  have hH : H ∈ smDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupp.2 fun c hc => le_of_eq (depIffSupp2.1 h1 c hc)
  have hSubmodEqInl : sm41 ∈ smDep p (fun _ : α ⊕ β => n) K 1 1 := submodDepMembership_3 hn (Sum.inl u : α ⊕ β)
  have hXMemSubmodDep : ∀ x : MatCoeffCarrier K n α, x ∈ smDep p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ smDep p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hdiscAux_3 Sum.inl Sum.inl_injective).1 1 _ x hx
  have ncardAux_5 : ∀ x : MatCoeffCarrier K n (α ⊕ β), x ∈ smDep p _ K 1 (a * k) → T x ∈ smDep p _ K 1 k' := fun x hx =>
    qMemDep (hNatDegreeEq_2 1 1 _ x zero_le_one honeA hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelEq_5 : ∀ c : ℕ, maxIdealId p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = sm15 p K n c (rel p K n den num) :=
    fun c => by simp only [maxIdealId, sm15, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, listHeightLog, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact ncardAux_5 _ (prodMemSubmodDep _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeEq_2 τ t₀ _ _ ht₀ hτ (prodMemSubmodDep _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * B) ∈
          sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), ncardAux_5 _ (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := evalCondDen_2 (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) sm41
        fun j => (hPR (f j)).2.2.2.2
      have hdegAux : ∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j) ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (prodMemSubmodDep _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulDep (powDep hSubmodEqInl a) (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hCoeffNormDen b _ hb1 hdegAux hvan
      rw [hRelEq_5] at hT
      have sumCond_5 : T (∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, pullInl, ← map_pow, hCoeffNormDen_2]
      rw [sumCond_5] at hT
      have hmul := mulMemDep_2 hT (powDep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine submodBound_11 _ (by rw [hk']; omega) ?_ hmul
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
          D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - sm41 ^ a * B₂) := by ring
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
    have hLamEq : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hAlgebraMapEqAeval, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : EvalCond p K n den num ((D * H) ^ a - Y ^ a) := evalCondDen_3 a hY
    have hSgEqSm : Y ∈ smDep p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mulDep ((hdiscAux_3 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegAux : (D * H) ^ a - Y ^ a ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powDep (mulDep hD hH) a) ?_) (qMemDep (powDep hSgEqSm a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoeffNormDen b _ hb1 hdegAux hvan
    rw [hRelEq_5] at hT
    have realAux_52 : (D * H) ^ a = pull p K n Sum.inl
        (((mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscAux_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← denPull]
      rfl
    have hPowEq_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realAux_52, hCoeffNormDen_2, cofNorm, ← realAux_52]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamEq, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoeffNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hPowEq_47, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' ≤ (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * _) ?_
      refine submodBound_11 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulDep (powDep hD _) (hXMemSubmodDep _ (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M26584 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
namespace MvPowerSeriesCond
section Height
variable {F : Type} [Field F] [NumberField F]
/-- 证明 (0 : ℝ) < finrank ℚ F。 -/ theorem finrankStrictBound_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
/-- 给出 ((totalWeight F : ℕ) : ℝ) 的等价表达式。 -/ theorem totalWeightEqFinrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F
/-- 证明 ht (0 : F) = 0。 -/ theorem valueEqZero_19 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]
/-- 证明 ht (1 : F) = 0。 -/ theorem singleEq_7 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]
/-- 证明 ht (x + y) ≤ Real.log 2 + ht x + ht y。 -/ theorem addLeLog_2 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrankStrictBound_3 (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeightEqFinrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr
/-- 证明 ht (x * y) ≤ ht x + ht y。 -/ theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y
/-- 证明 ht x⁻¹ = ht x。 -/ theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]
/-- 证明 ht (-x) = ht x。 -/ theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]
/-- 证明 ht (x / y) ≤ ht x + ht y。 -/ theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := mulLeAdd_2 x y⁻¹
  rwa [unfoldLogHeightEq] at h
/-- 归纳得 ht (n : F) ≤ n * Real.log 2。 -/ theorem logBound_29 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, valueEqZero_19, le_refl]
  | succ n ih =>
    push_cast
    have h := addLeLog_2 (n : F) 1
    rw [singleEq_7] at h
    linarith
/-- 证明 ht (a : F) ≤ a.natAbs * Real.log 2。 -/ theorem natAbsBound (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact logBound_29 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, unfoldLogHeightEq_2]
    exact logBound_29 _
end Height
/-- 选取 A 使 0 ≤ A。 -/ theorem evalLeAdd_7 {V : Type} (P : MvPolynomial V ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : V → F) (L : ℝ), 0 ≤ L → (∀ v, ht (x v) ≤ L) →
      ht (eval₂ (Int.castRingHom F) x P) ≤ A * (L + 1) := by
  have diffExp : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ x L hL _ => ?_⟩
    rw [eval₂_C, eq_intCast]
    have h := natAbsBound (F := F) a
    have h1 : (a.natAbs : ℝ) * Real.log 2 ≤ a.natAbs * Real.log 2 * (L + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  | add p q hp hq =>
    obtain ⟨expAevalEq, hFinsumNonneg, hp⟩ := hp
    obtain ⟨subalgebraAux_20, hSubalgebra_12, hq⟩ := hq
    refine ⟨expAevalEq + subalgebraAux_20 + Real.log 2, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_add]
    have h := addLeLog_2 (eval₂ (Int.castRingHom F) x p) (eval₂ (Int.castRingHom F) x q)
    have h1 := hp F x L hL hx
    have h2 := hq F x L hL hx
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right diffExp (by linarith)
    linear_combination h + h1 + h2 + h3
  | mul_X p v hp =>
    obtain ⟨expAevalEq, hFinsumNonneg, hp⟩ := hp
    refine ⟨expAevalEq + 1, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_mul, eval₂_X]
    have h := mulLeAdd_2 (eval₂ (Int.castRingHom F) x p) (x v)
    have h1 := hp F x L hL hx
    have h2 := hx v
    linear_combination h + h1 + h2
/-- 选取 A 使 0 ≤ A。 -/ theorem derivationLeAdd_2 {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht (derivationAux_2 c x P) ≤ A * (L + 1) := by
  obtain ⟨A, hA0Aux, hA⟩ := evalLeAdd_7 P
  refine ⟨A, hA0Aux, fun F _ _ c x L hL hc hx => hA F (Sum.elim c x) L hL ?_⟩
  rintro (g | l)
  exacts [hc g, hx l]
/-- 选取 A 使 0 ≤ A。 -/ theorem addBound_239 {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L → ht (evalDerivation c x ϑ P) ≤ A * (L + 1) := by
  have diffExp : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, hA0Aux, hA⟩ := derivationLeAdd_2 a
    refine ⟨A, hA0Aux, fun F _ _ c x ϑ L hL hc hx _ => ?_⟩
    unfold evalDerivation
    rw [Polynomial.eval₂_C]
    exact hA F c x L hL hc hx
  | add p q hp hq =>
    obtain ⟨expAevalEq, hFinsumNonneg, hp⟩ := hp
    obtain ⟨subalgebraAux_20, hSubalgebra_12, hq⟩ := hq
    refine ⟨expAevalEq + subalgebraAux_20 + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx hValuePos_4 => ?_⟩
    have e : evalDerivation c x ϑ (p + q) = evalDerivation c x ϑ p + evalDerivation c x ϑ q := by
      unfold evalDerivation; rw [Polynomial.eval₂_add]
    rw [e]
    have h := addLeLog_2 (evalDerivation c x ϑ p) (evalDerivation c x ϑ q)
    have h1 := hp F c x ϑ L hL hc hx hValuePos_4
    have h2 := hq F c x ϑ L hL hc hx hValuePos_4
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right diffExp (by linarith)
    linear_combination h + h1 + h2 + h3
  | monomial m a hp =>
    obtain ⟨A, hA0Aux, hA⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx hValuePos_4 => ?_⟩
    have e : evalDerivation c x ϑ (Polynomial.C a * Polynomial.X ^ (m + 1)) =
        evalDerivation c x ϑ (Polynomial.C a * Polynomial.X ^ m) * ϑ := by
      unfold evalDerivation
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_succ, mul_assoc]
    rw [e]
    have h := mulLeAdd_2 (evalDerivation c x ϑ (Polynomial.C a * Polynomial.X ^ m)) ϑ
    have h1 := hA F c x ϑ L hL hc hx hValuePos_4
    linear_combination h + h1 + hValuePos_4
/-- 证明 a.degree ≤ g.totalDegree。 -/ theorem degreeLeTotalDegree_2 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S} {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]
/-- 给出 N ^ D * eval₂ f x g 的等价表达式。 -/ theorem evalEqSupport {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdegAux : a.degree ≤ D := (degreeLeTotalDegree_2 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel hdegAux]]
  ring
/-- 给出结构映射的取值的等价表达式。 -/ theorem algebraMapEqDerivation {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (derivationAux_2 c x P) = derivationAux_2 (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold derivationAux_2
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1
/-- 证明条件 AevalCond_2。 -/ theorem mulGt_11 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AevalCond_2 I c) (N : ℕ) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R) (hu : s N * u = 1) :
    AevalCond_2 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := evalEqSupport (Int.castRingHom F) P D le_rfl (N : F) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * (N : 𝓞 F) ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have hClBallMem : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast, eq_intCast, hy]
  have hR := evalEqSupport (Int.castRingHom R) P D le_rfl (s N) fun g => u * s (y g)
  have hSumSupp : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s N ^ (D - a.degree) * ∏ i, (s N * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hSumSupp, hClBallMem, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s N ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR
/-- 证明条件 MvPolyAevalCond_2 κ r t。 -/ theorem supportDegree {σ F : Type} [Fintype σ] [Field F] [NumberField F] (bGt : NumFieldMaxCond) {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : MvPolyIsHomogCond_5 κ r P) : MvPolyAevalCond_2 κ r t := by
  classical
  obtain ⟨H, hH0, hconstAux, hHc, hSumElim⟩ := h
  have hdegAux : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun hNeA => (mem_support_iff.mp ha) (hconstAux.coeff_eq_zero hNeA)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [hdegAux a ha, hab] at h1
      rw [hdegAux b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with hHAux
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b = algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [hHAux, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha hNeA => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => hNeA (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp hH0
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((bGt F).2 (H.coeff a0) 0).2.2.2.1).trans (hHc a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [hHAux, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha hNeA => ?_, coeff_monomial, ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => hNeA (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← hdegAux a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, MvPowerSeriesCond.valueEqZero_19]; exact hr
    · rw [h]; exact (((bGt F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (hHc a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, hHAux, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod, Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← hdegAux a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [hSumElim, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 := fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')
/-- 给出 inrInl_2 A x D B j s 的等价表达式。 -/ theorem inrInlEqInr {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : LeadInlCarrier ι φ → F) (D : F) (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    inrInl_2 A x D B j s = (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPoly_5 f s) ^ A / (B f / D) := by
  classical
  unfold inrInl_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]
/-- 证明 intHt (N : ℤ) = Real.log N。 -/ theorem logEq_3 (N : ℕ) (h : 0 < N) : intHt (N : ℤ) = Real.log N := by
  show Real.log (max 1 |((N : ℤ) : ℝ)|) = _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast h)]
end MvPowerSeriesCond
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M31305 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]
/-- 给出 rename k (aeval f P) 的等价表达式。 -/ theorem renameEqAeval_3 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]
/-- 给出 eval₂ f y (specialize c P) 的等价表达式。 -/ theorem evalEqDerivation_5 (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (specialize c P) = derivationAux_2 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize, derivationAux_2]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [specialize, derivationAux_2]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize, derivationAux_2]
/-- 给出 eval y (specialize c P) 的等价表达式。 -/ theorem evalEqDerivation_3 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (specialize c P) = derivationAux_2 c y P := by
  exact evalEqDerivation_5 (RingHom.id S) c y P
/-- 给出 map f (specialize c P) 的等价表达式。 -/ theorem mvPolyInductionOnEq (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]
/-- 给出 f (derivationAux_2 c x P) 的等价表达式。 -/ theorem wittVectorEqDerivation (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (derivationAux_2 c x P) = derivationAux_2 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [derivationAux_2]
  | add P Q hP hQ => simp_all [derivationAux_2]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [derivationAux_2]
/-- 给出 specialize c (rename (Sum.map id k) P) 的等价表达式。 -/ theorem renameEq (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, renameEqAeval_3]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp
/-- 化简左端为 rename k (map (Int.castRingHom S) Q)。 -/ theorem renameEq_5 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]
end Substitution
section TowerComparisons
variable {γ α β σ μ R : Type} [CommRing R]
/-- 按构造子分别给出 mvPolyAux_71 的值。 -/ def mvPolyAux_71 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))
/-- 给出 specialize 的计算公式。 -/ theorem mvPolyEq_36 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (mvPolyAux_71 den num e u a E mon q) =
      mvPolyAux_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ArithCarrier_2 α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddAux : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowA : ∀ (P : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, hmul, hX, renameEq]
  · cases b <;> simp only [mvPolyAux_71, mvPolyAux_28, hsub, hmul, hpowA, hX, renameEq]
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, haddAux, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ArithCarrier_2 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      renameEq_5]
    simp
/-- 按构造子分别给出 inlInr_47 的值。 -/ def inlInr_47 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : ArithCarrier_2 α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i
/-- 化简左端为 0。 -/ theorem evalEqZero_37 (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (inlInr_47 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (mvPolyAux_28 den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolyAux_28, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [mvPolyAux_28, eval_rename, inlInr_47, Function.comp_def]
  · simp [mvPolyAux_28, eval_rename, inlInr_47, Function.comp_def]
end TowerComparisons
end Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
end
end

/- P.M54193 -/
section
namespace Arithmetic.V.EffectiveForm.MatFld.RelationsTotalDegreeMonomTheory
open MvPolynomial Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
section relationsAux_3
variable {G : ℕ → ℕ}
/-- 证明 b < G b。 -/ theorem bStrictBound_2 (hG : ValH G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b
/-- 证明 G^[i] b ≤ G^[j] b。 -/ theorem powBoundAux_6 (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (bStrictBound_2 hG b).le) h b
/-- 归纳得 i ≤ G^[i] b。 -/ theorem bLePow (hG : ValH G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (bStrictBound_2 hG _))
/-- 证明 x ≤ G^[j] b。 -/ theorem xLePow_4 (hG : ValH G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (powBoundAux_6 hG h b)
/-- 证明 x + y ≤ G^[i + 1] b 等条件。 -/ theorem addLePow_49 (hG : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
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
/-- 证明 x + y ≤ G^[max i j + 1] b。 -/ theorem addmem (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).1
/-- 证明 x * y ≤ G^[max i j + 1] b。 -/ theorem mulLeMax (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).2.1
/-- 证明 x ^ y ≤ G^[max i j + 1] b。 -/ theorem derivle (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).2.2
/-- 证明 x.factorial ≤ G^[i + 1] b。 -/ theorem factorialLeExp (hG : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (addLePow_49 hG hx hx).2.2
/-- 证明 G x ≤ G^[i + 1] b。 -/ theorem powBoundAux_4 (hG : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx
/-- 证明 G^[i] b ≤ jump G b。 -/ theorem powLeJump_2 (hG : ValH G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ jump G b :=
  powBoundAux_6 hG (hi.trans (bLePow hG 99 b)) b
end relationsAux_3
section Norms
variable {σ τ : Type*}
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 给出 supportCoeff_2 P 的等价表达式。 -/ theorem supportCoeffEqCoeff_3 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]
/-- 估计 supportCoeff_2 (P + Q) 的上界。 -/ theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff_3 support_add,
    supportCoeffEqCoeff_3 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _
/-- 证明 supportCoeff_2 (-P) = supportCoeff_2 P。 -/ theorem supportCoeffEq_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, support_neg]
/-- 估计 supportCoeff_2 (P - Q) 的上界。 -/ theorem supportCoeffBound_22 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P - Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  rw [sub_eq_add_neg, ← supportCoeffEq_2 Q]
  exact supportCoeffBound_6 P (-Q)
/-- 估计 supportCoeff_2 (∑ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound_4 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) :=
  Finset.le_sum_of_subadditive supportCoeff_2 (by simp [supportCoeff_2]) supportCoeffBound_6 s f
/-- 证明 supportCoeff_2 (monomial a c) ≤ c.natAbs。 -/ theorem supportCoeffLeNatAbs_3 (a : σ →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_3 support_monomial_subset]
  simp [coeff_monomial]
/-- 估计 supportCoeff_2 (monomial a c * Q) 的上界。 -/ theorem supportCoeffLeNatAbs_5 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (monomial a c * Q) ≤ c.natAbs * supportCoeff_2 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (supportCoeffBound_4 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact supportCoeffLeNatAbs_3 _ _
/-- 估计 supportCoeff_2 (P * Q) 的上界。 -/ theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (supportCoeffBound_4 _ _).trans ((Finset.sum_le_sum fun a _ =>
    supportCoeffLeNatAbs_5 _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)
/-- 估计 supportCoeff_2 (rename f P) 的上界。 -/ theorem supportCoeffBound_11 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (rename f P) ≤ supportCoeff_2 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact supportCoeffLeNatAbs_3 _ _
/-- 以 1 作为系数大小的上界。 -/ theorem supportCoeffLeOne (i : σ) (m : ℕ) : supportCoeff_2 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact supportCoeffLeNatAbs_3 _ _
/-- 以 1 作为系数大小的上界。 -/ theorem supportCoeffLeOne_2 (i : σ) : supportCoeff_2 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using supportCoeffLeOne i 1
end Norms
section Relations
variable {γ α β σ μ : Type}
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeDen (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (haE : a + E ≤ g)
    (hκ : κ ≤ g) (hmonAux : ∀ i, (mon i).degree = κ) (hden : BddDegA g den)
    (hnum : ∀ l, BddDegA g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    BddDegA (g + 1) (mvPolyAux_71 den num e u a E mon q) := by
  have hpowA : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have hDerivativeEq_3 : ∀ v, (X v : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have hValuePos_32 : ∀ v, supportCoeff_2 (X v : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) ≤ 1 := supportCoeffLeOne_2
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, BddDegA g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ ArithCarrier_2 α β μ) P).totalDegree ≤ g ∧
      supportCoeff_2 (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ ArithCarrier_2 α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (supportCoeffBound_11 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ ArithCarrier_2 α β μ, (X v : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ).totalDegree = 1 ∧
      supportCoeff_2 (X v : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) ≤ 1 := fun v => ⟨hDerivativeEq_3 v, hValuePos_32 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolyAux_71]
    obtain ⟨d2, n2A⟩ := hrd (num l) (hnum l)
    obtain ⟨derivationRatFunc_2, casesZero⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (supportCoeffBound_22 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ)
      omega
    · have h1 := (supportCoeffBound_8 (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 casesZero)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨hAlgebraMapEqHd, hNeZeroIffDistinct⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, n2A⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [mvPolyAux_71]
      refine ⟨(totalDegree_sub _ _).trans ?_, (supportCoeffBound_22 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (supportCoeffBound_8
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [mvPolyAux_71]
      refine ⟨(totalDegree_sub _ _).trans ?_, (supportCoeffBound_22 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ ArithCarrier_2 α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ ArithCarrier_2 α β μ) E
        omega
      · have h1 := (supportCoeffBound_8
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (supportCoeffLeOne _ a) (supportCoeffLeOne _ E))
        omega
  · simp only [mvPolyAux_71]
    set finsuppAntidiagIffDegree : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have complexDimension : finsuppAntidiagIffDegree.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (hmonAux i).le
    have nm : supportCoeff_2 finsuppAntidiagIffDegree ≤ 1 := (supportCoeffBound_11 _ _).trans (supportCoeffLeNatAbs_3 _ _)
    set x₁ : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := hDerivativeEq_3 _
    have e2 : x₂.totalDegree = 1 := hDerivativeEq_3 _
    have e3A : x₃.totalDegree = 1 := hDerivativeEq_3 _
    have e4 : x₄.totalDegree = 1 := hDerivativeEq_3 _
    have f1 : supportCoeff_2 x₁ ≤ 1 := hValuePos_32 _
    have f2 : supportCoeff_2 x₂ ≤ 1 := hValuePos_32 _
    have f3A : supportCoeff_2 x₃ ≤ 1 := hValuePos_32 _
    have f4 : supportCoeff_2 x₄ ≤ 1 := hValuePos_32 _
    refine ⟨(totalDegree_sub x₁ (x₂ * finsuppAntidiagIffDegree + x₃ * x₄)).trans ?_,
      (supportCoeffBound_22 x₁ (x₂ * finsuppAntidiagIffDegree + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * finsuppAntidiagIffDegree) (x₃ * x₄)
      have := totalDegree_mul x₂ finsuppAntidiagIffDegree
      have := totalDegree_mul x₃ x₄
      omega
    · have := supportCoeffBound_6 (x₂ * finsuppAntidiagIffDegree) (x₃ * x₄)
      have h1 := (supportCoeffBound_8 x₂ finsuppAntidiagIffDegree).trans (Nat.mul_le_mul f2 nm)
      have h2 := (supportCoeffBound_8 x₃ x₄).trans (Nat.mul_le_mul f3A f4)
      omega
end Relations
/-- 由 b 构造 DegreeCarrier_2。 -/ abbrev DegreeCarrier_2 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}
/-- 以 (κ + 1) ^ Fintype.card σ 作为基数的上界。 -/ theorem cardBound_64 (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf
/-- 证明给定的有限和界。 -/ theorem rangeLeMul_2 (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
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
end Arithmetic.V.EffectiveForm.MatFld.RelationsTotalDegreeMonomTheory
end

end
