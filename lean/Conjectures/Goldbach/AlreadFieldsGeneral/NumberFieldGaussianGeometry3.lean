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

/- P.M92991 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
namespace MemMulMemMulInductionOn
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ smDep p _ K ω y := depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hxy
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ smDep p _ K ω (d i)) : ∏ i ∈ s, A i ∈ smDep p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
/-- 由prodMemDep推出属于smDep。 -/
theorem prodMemSubmDep {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatCoeffCarrier K n ι)
    (h : ∀ j, A j ∈ smDep p _ K ω γ) : ∏ j, A j ∈ smDep p _ K ω (a * γ) := by
  have := prodMemDep Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
/-- 用归纳法证明属于smDep。 -/
theorem mulMemDep_2 {ι : Type} {M : Submodule K (MatCoeffCarrier K n ι)} {c c' : ℝ} {x y : MatCoeffCarrier K n ι}
    (hx : x ∈ M * smDep p _ K 1 c) (hy : y ∈ smDep p _ K 1 c') : x * y ∈ M * smDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mulDep hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz
/-- 由mul_le_mul'推出乘积的上界。 -/
theorem submBound_11 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    sm15 p K n b r * smDep p _ K 1 c ≤ sm15 p K n k r * smDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      qMemDep h (by exact_mod_cast hb)))
    fun _ h => qMemDep h hc
/-- 取该量为⟨(l, j), h⟩。 -/
def isOfFinOrderEqValuationEq {ι : Type} (l : ι) (j : ℕ) (h : j < n) : inrE fun _ : ι => n := ⟨(l, j), h⟩
/-- 逐点定义grpOverInr。 -/
def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)
/-- 由iterateFrobenius构造wittVector_63。 -/
def wittVector_63 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff
/-- 由定义得wittVector_63恒等式。 -/
theorem wittVectorEqCoeff_22 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_63 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl
/-- 清分母后证明属于smDep。 -/
theorem submDepMembership_3 {ι : Type} (hn : 0 < n) (l : ι) : grpOverInr p K n l ∈ smDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aevalId p (fun _ : ι => n) K l).coeff 0 = (X (isOfFinOrderEqValuationEq l 0 hn) : MatCoeffCarrier K n ι) := dif_pos hn
  rw [grpOverInr, hu, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natBd, isOfFinOrderEqValuationEq, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp
omit [Fact p.Prime] in
/-- 分情形证明系数恒等式。 -/
theorem aevalEqEq_53 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aevalId p (fun _ : α => n) K a).coeff j) =
      (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = X (isOfFinOrderEqValuationEq a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]
/-- 改写后证明EvalCond。 -/
theorem evalCondDen_2 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatCoeffCarrier K n (α ⊕ β)) (g : MatCoeffCarrier K n (α ⊕ β))
    (h : ∀ j, EvalCond p K n den num (P j - g * R j)) :
    EvalCond p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]
/-- 改写后证明EvalCond。 -/
theorem evalCondDen_3 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatCoeffCarrier K n (α ⊕ β)} (a : ℕ) (h : EvalCond p K n den num (Y - Z)) :
    EvalCond p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]
/-- 改写后证明aevalEqInl_2恒等式。 -/
theorem pullInl {α β : Type} (u : α) :
    aevalEqInl_2 p K n (β := β) u = pull p K n Sum.inl (grpOverInr p K n u) := by
  rw [grpOverInr, map_pow, aevalEqEq_53]
  rfl
/-- 逐点验证aevalEqInl恒等式。 -/
theorem denPull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    aevalEqInl p K n (β := β) den =
      pull p K n Sum.inl ((mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, aevalEqInl]
  congr 1
  have hmapAux : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (mvPolyWittVector p K (aevalId p (fun _ : α => n) K)) = mvPolyWittVector p K fun a =>
          aevalId p (fun _ : α ⊕ β => n) K (.inl a) := by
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
/-- 改写后证明属于smDep。 -/
theorem denSubmDep {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : aevalEqInl p K n (β := β) den ∈ smDep p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : aevalEqInl p K n (β := β) den =
      ((wittVector_63 p n (MatCoeffCarrier K n (α ⊕ β))).comp
          (mvPolyWittVector p K fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, mvPolyWittVector, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittVector_63 p n (MatCoeffCarrier K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (MatCoeffCarrier K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatCoeffCarrier K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, wittVectorEqCoeff_22, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => powDep (submDepMembership_3 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this
end MemMulMemMulInductionOn
end Arithmetic.V.AlgOfSizeQuotOfSizeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond.RelMemVars
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.NumberFieldFinrankCond_6
section grpPrimes2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
/-- 取elimInr_16为⟨(l, 0), Nat.succ_pos m⟩。 -/
def elimInr_16 (m : ℕ) (l : ι) : inrE fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqSuccPos (m : ℕ) (l : ι) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff 0 = X (elimInr_16 m l) := by
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl
/-- 改写后证明和式恒等式。 -/
theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalEqEqSuccPos, Nat.add_sub_cancel]
/-- 清分母后证明幂恒等式。 -/
theorem depAux_48 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natBd p (elimInr_16 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natBd, elimInr_16, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
/-- 改写后证明属于sm15。 -/
theorem coeffMemAdd (m : ℕ) {κ : Type} (r : Pt p κ (psIdl K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ sm15 p K (m + 1) k r := by
  have hd : idlEqP p (1 : κ → ℝ)
      (Finsupp.single (elimInr_16 m i) (p ^ m)) = 1 := by
    rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
    exact depAux_48 m 1 i
  have hs : ∀ a ∈ (X (elimInr_16 m i) ^ p ^ m :
      psIdl K fun _ : κ => m + 1).support, a = Finsupp.single (elimInr_16 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (elimInr_16 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨depIffSupp3.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (elimInr_16 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl
/-- 单项式代换后，各变量的权重由原变量的上界控制。求和即得总次数对应的加权界。 -/
theorem grpOverMemSubmDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ smDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupp.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := APF.PPM.WCP.FinsuppWt.bMonomial
    (φ := grpOver p (fun _ : ι => m + 1) K) (Q := F) (f := elimInr_16 m) (e := fun _ => p ^ m)
    (fun l => grpOverEqSuccPos (K := K) (p := p) m l) hb
  -- 每一项的幂指数为 p 的 m 次幂，恰好抵消零坐标上的归一化因子。
  have hw : idlEqP p τ (APF.PPM.WCP.FinsuppWt.up (fun l => elimInr_16 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    APF.PPM.WCP.FinsuppWt.finsupp9 (f := elimInr_16 m) (e := fun _ => p ^ m) (w := τ)
      (w' := fun i => τ i.1.1 * natBd p i) (fun l => depAux_48 (p := p) m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end grpPrimes2
section frobenius
variable {p : ℕ} [Fact p.Prime]
/-- 由iterateFrobenius构造wittVector_25。 -/
def wittVector_25 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff
/-- 由定义得wittVector_25恒等式。 -/
theorem wittVectorEqCoeff_3 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittVector_25 R m w = w.coeff 0 ^ p ^ m := rfl
variable {K : Type} [Field K] [CharP K p]
/-- 化简后证明和式恒等式。 -/
theorem wittVectorEqGrpOver {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittVector_25 (psIdl K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (wittVector_25 K m) P)) := by
  have h : (wittVector_25 (psIdl K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalId p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (wittVector_25 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, wittVectorEqCoeff_3,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', wittVectorEqCoeff_3, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P
/-- 改写后证明和式恒等式。 -/
theorem denGrpOver {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aevalEqInl p K (m + 1) (β := β) den = grpOver p _ K (rename Sum.inl (map (wittVector_25 K m) den)) := by
  rw [← wittVectorEqGrpOver m Sum.inl den, wittVectorEqCoeff_3, aevalEqInl, mvPolyWittVector, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]
/-- 改写后证明aevalEqInl_2恒等式。 -/
theorem grpOverInl {α β : Type} (n : ℕ) (a : α) : aevalEqInl_2 p K n (β := β) a =
    grpOver p _ K (X (.inl a)) := by
  rw [aevalEqInl_2, grpOver, aeval_X]
/-- 改写后证明属于sm15。 -/
theorem grpOverMemEval {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    grpOver p (fun _ : ι => m + 1) K (rename (y q) (map (wittVector_25 K m) (Rel q))) ∈
      sm15 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← wittVectorEqGrpOver, wittVectorEqCoeff_3]
  exact coeffMemAdd m _ k q hk
/-- 由totalDegree推出map的上界。 -/
theorem mvPolyLeTotalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
/-- 改写后证明属于smDep。 -/
theorem depMembership_4 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p _ K τ (τ l) := by
  have h := grpOverMemSubmDep_2 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius
section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明pull恒等式。 -/
theorem pullEq_23 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c
/-- 分情形证明WittVector.map恒等式。 -/
theorem wittVectorEqAevalEq_3 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aevalId p (fun _ : σ => n) K l) =
        aevalId p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aevalId p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact depEqCoeff _ _
  · simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]
/-- 逐点验证WittVector.map恒等式。 -/
theorem wittVectorEqEval {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pullEq_23]
  · funext l
    exact wittVectorEqAevalEq_3 n e (y l)
end pull
section sm82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由线性关系推出属于smDep。 -/
theorem powMemDep_3 {M : Submodule K (psIdl K dep)} {x y : psIdl K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ smDep p dep K 1 c)
    (hy : y ∈ smDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * smDep p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine depBound_5 ?_ (mulDep (powDep hx i) (powDep hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith
end sm82
end Arithmetic.V.AlgOfSizeQuotOfSizeCond.RelMemVars
end
end
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond
open NumberField Module Arithmetic.modularCard Arithmetic.F AbcStatement
/-- 改写后证明ht的上界。 -/
theorem oneNeZeroHspanLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ localHeight x := by
  have h := finrankCastPos_2 F x 1 one_ne_zero
  have hspanA : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : normFinrank (1 : 𝓞 F) = 0 := by simp [normFinrank]
  rw [hspanA, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * localHeight x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold localHeight
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (houseBound_14 w _))
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_4] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * localHeight x := h ▸ hle
  exact le_of_mul_le_mul_left this hd
/-- 改写后证明mvPPoly恒等式。 -/
theorem normEqNormFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = normFinrank x := by
  unfold intHt normFinrank
  rw [max_eq_right (NormEqProdEmbeddingsHxy.absNormBound x hx)]
/-- 分情形证明NumberFieldMaxCond。 -/
theorem finrankFinrankPos : NumberFieldMaxCond := by
  intro F _ _
  refine ⟨oneLeLogDiscr_2, fun x y => ?_⟩
  obtain ⟨hmul, haddAux, hneg, hnn, hdivAux, hnorm, -, hint⟩ := finrankBoundFinrankNonneg F x y
  refine ⟨hmul, haddAux, hneg, hnn, hdivAux, oneNeZeroHspanLe x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * localHeight (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [intHt] using this
    · rw [normEqNormFinrank x hx]
      exact (hnorm hx).2
  · intro hx
    rw [normEqNormFinrank x hx, infinitePlaceEqNormFinrank x hx]
  · intro L hL
    refine ⟨fun h w => ?_, lBound_8 hL⟩
    have h1 : w (x : F) ≤ Real.exp (localHeight x) := by
      unfold localHeight
      rw [Real.exp_log (by positivity)]
      exact (houseBound_14 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)
end Arithmetic.V.AlgOfSizeQuotOfSizeCond
end
end

/- P.M06796 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond.SubstitutionMon
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]
/-- 用归纳法证明求值恒等式。 -/
theorem renameEqAeval_3 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]
/-- 用归纳法证明map恒等式。 -/
theorem mvPolyInductionOnEq (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]
/-- 逐点验证specialize恒等式。 -/
theorem renameEq (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, renameEqAeval_3]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp
/-- 用归纳法证明specialize恒等式。 -/
theorem renameEq_5 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]
end Substitution
section PrAxioms
variable {γ α β σ μ R : Type} [CommRing R]
/-- 定义mvPolyAux_71的取值规则。 -/
def mvPolyAux_71 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename
                           (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X
                          (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))
/-- 改写后证明specialize恒等式。 -/
theorem mvPolyEq_36 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (mvPolyAux_71 den num e u a E mon q) =
      mvPolyAux_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ArithCarrier_2 α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddAux : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowA : ∀ (P : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, hmul, hX, renameEq]
  · cases b <;> simp only [mvPolyAux_71, mvPolyAux_28, hsub, hmul, hpowA, hX, renameEq]
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, haddAux, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ArithCarrier_2 α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      renameEq_5]
    simp
end PrAxioms
end Arithmetic.V.AlgOfSizeQuotOfSizeCond.SubstitutionMon
end
end
section
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond
open MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Height
open Arithmetic.modularCard (localHeight logDiscr)
namespace MvPowerSeriesCond
section Height
variable {F : Type} [Field F] [NumberField F]
/-- 由finrank_pos推出维数的上界。 -/
theorem finrankStrictBound_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
/-- 验证totalWeight恒等式。 -/
theorem totalWeightEqFinrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F
/-- 改写后证明ht为零。 -/
theorem valueEqZero_19 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]
/-- 改写后证明ht为零。 -/
theorem singleEq_7 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]
/-- 借助单调性证明和式的上界。 -/
theorem addLeLog_2 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrankStrictBound_3 (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeightEqFinrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr
/-- 借助单调性证明乘积的上界。 -/
theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y
/-- 改写后证明ht恒等式。 -/
theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]
/-- 改写后证明商的上界。 -/
theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := mulLeAdd_2 x y⁻¹
  rwa [unfoldLogHeightEq] at h
end Height
/-- 改写后证明a.degree的上界。 -/
theorem degreeLeTotalDegree_2 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S}
    {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]
/-- 整理多项式得幂恒等式。 -/
theorem evalEqSupport {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i,
        (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdegAux : a.degree ≤ D := (degreeLeTotalDegree_2 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel hdegAux]]
  ring
/-- 改写后证明algebraMap恒等式。 -/
theorem algebraMapEqDerivation {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (evalAt c x P) = evalAt (fun g => algebraMap (𝓞 F) F (c g))
        (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold evalAt
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1
/-- 用反证法证明MvPolyAevalCond_2。 -/
theorem supportDegree {σ F : Type} [Fintype σ] [Field F] [NumberField F] (bGt : NumberFieldMaxCond)
    {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : MvPolyHomogCond_5 κ r P) : MvPolyAevalCond_2 κ r t := by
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
  set H' : MvPolynomial σ F := ∑ a ∈ H.support,
      monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with hHAux
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b =
      algebraMap (𝓞 F) F (H.coeff a) := by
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
    rw [hHAux, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha hNeA => ?_, coeff_monomial,
        ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => hNeA (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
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
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
          Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← hdegAux a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [hSumElim, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
        fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')
/-- 清分母后证明inrInl_2恒等式。 -/
theorem inrInlEqInr {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : LeadInlCarrier ι φ → F) (D : F)
    (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    inrInl_2 A x D B j s = (∏ f, B f) * ∑ f,
        x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPoly_5 f s) ^ A / (B f / D) := by
  classical
  unfold inrInl_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]
end MvPowerSeriesCond
end Arithmetic.V.AlgOfSizeQuotOfSizeCond
end
end
end

/- P.M70581 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.AlgOfSizeQuotOfSizeCond
open Arithmetic.modularCard (localHeight logDiscr)
open Fintype (card)
namespace LiftCond_15
/-- 由hQ推出smDep的上界。 -/
theorem submDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    smDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ smDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans (Nat.cast_le.2 h)
/-- 由map_mono推出sm15的上界。 -/
theorem unfoldSubmLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : Pt p κ (psIdl K fun _ : ι => n)) (h : k ≤ k') : sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submDepBound h))
/-- 由h1推出SubmDenCond。 -/
theorem denNum_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : SubmDenCond p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    SubmDenCond p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmLe _ hk) _) (submDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submDepBound hk hB, SetLike.le_def.1
      (mul_le_mul' (unfoldSubmLe _ hk) (submDepBound hk)) hB'⟩
/-- 由h.1.trans推出BddDegA。 -/
theorem boundedDegree {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩
end LiftCond_15
end Arithmetic.V.EffectiveForm.MatFld
end
end
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.AlgOfSizeQuotOfSizeCond Height
open Arithmetic.modularCard (localHeight logDiscr)
open Fintype (card)
namespace EffectiveFormLiftCond
/-- 用幂运算定义hcoverAux。 -/
def hcoverAux (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2
/-- 由h.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 由boundedDegree推出BoundedDegreeCond_2。 -/
theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : UniformlyEncardCond γ ι ζ φ} {g g' : ℕ} (h : BoundedDegreeCond_2 g 𝒜)
    (hg : g ≤ g') :
    BoundedDegreeCond_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, ⟨h.2.1.1.trans hg, fun k => boundedDegree (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => boundedDegree ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => boundedDegree ((h.2.2.2 f).2 k) hg⟩⟩
section Height
variable {F : Type} [Field F] [NumberField F]
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul_16 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, MvPowerSeriesCond.singleEq_7, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := MvPowerSeriesCond.mulLeAdd_2 (x ^ i) x
    push_cast
    linarith
/-- 用归纳法证明和式的上界。 -/
theorem rangeBound_57 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, MvPowerSeriesCond.valueEqZero_19, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := MvPowerSeriesCond.addLeLog_2 (∑ i ∈ Finset.range m, y i) (y m)
    linarith
/-- 由线性关系推出ht的上界。 -/
theorem derivationLeCard {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (evalAt c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSizeCore g (Sum.elim c t) (evalAt c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0Aux : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (evalAt c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG0Aux
/-- 由多项式不等式推出ht的上界。 -/
theorem cardBound_98 {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : PolyDegreeBound g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hValuePos_4 : ht ϑ ≤ L) :
    ht (evalOver c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have diffExp : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hG0Aux : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalOver
  rw [Polynomial.eval₂_eq_sum_range]
  have htermA : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (evalAt c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := MvPowerSeriesCond.mulLeAdd_2 (evalAt c t (P.coeff i)) (ϑ ^ i)
    have h2 := powLeMul_16 ϑ i
    have h3 := derivationLeCard hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hdegAux : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), evalAt c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (evalAt c t (P.coeff i) * ϑ ^ i)) :=
        rangeBound_57 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum htermA
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hdegAux hB0
/-- 由多项式不等式推出商的上界。 -/
theorem evalDerivationLeMul {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : PolyDegreeBound g P)
    (hD : BddDegA g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hJA : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (hValuePos_4 : ht ϑ ≤ (g + 1) * J) :
    ht (evalOver c t ϑ P / evalAt c t D) ≤ hcoverAux G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hG0Aux : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := cardBound_98 hQ hP c t ϑ hL hc ht' hValuePos_4
  have h2 := derivationLeCard hQ hD c t hc ht'
  have h3 := MvPowerSeriesCond.logBound_11 (evalOver c t ϑ P) (evalAt c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hG0Aux
    linarith
  have h6Aux : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by positivity : (0 : ℝ) ≤ g + 1)
  unfold hcoverAux
  push_cast
  nlinarith
end Height
end EffectiveFormLiftCond
end Arithmetic.V.EffectiveForm.MatFld
end
end

/- P.M04525 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
/-- 由Fin构造ComputableIrr。 -/
abbrev ComputableIrr (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
open Classical in
/-- 按条件分段定义matrixFinrank_3。 -/
def matrixFinrank_3 (ι : Type) : Matrix (ι × ComputableIrr F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x
open Classical in
/-- 按条件分段定义matrixFinrank_4。 -/
def matrixFinrank_4 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x
/-- 逐点定义matrixAux_198。 -/
def matrixAux_198 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × ComputableIrr F) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_21 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_17 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 用外延性验证和式恒等式。 -/
private theorem reprEq_24 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 用外延性验证和式恒等式。 -/
private theorem reprEq_23 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_12 (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [reprEq_24, reprEq_23, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_9 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 用外延性验证乘积为一。 -/
theorem matrixFinrankEqOne [DecidableEq ι] : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      reprEq_21, reprEq_17, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]
/-- 用外延性验证乘积为一。 -/
theorem matrixFinrankEqOne_2 [DecidableEq ι] : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    reprEq_12, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixFinrankEqMatrix (t : Matrix κ ι (𝓞 F)) :
    matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t) = matrixAux_198 e t * matrixFinrank_3 ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [matrixFinrank_3, matrixAux_198, funcGtCardEq, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, reprEq_24, reprEq_23, reprEq_9, -Fintype.sum_sum_type]
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixEq_192 (t : Matrix κ ι ℤ) : funcGtCardEq ω (matZ (𝓞 F) t) = matrixAux_109 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [funcGtCardEq, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证matrixAux_198恒等式。 -/
theorem matrixEq_228 (t : Matrix κ ι ℤ) : matrixAux_198 e (matZ (𝓞 F) t) = matrixAux_109 (ComputableIrr F) t := by
  ext k i
  simp only [matrixAux_198, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all
/-- 逐点验证Function.Injective。 -/
theorem injectiveMatrix_18 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_198 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : matrixAux_198 e g = matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g) *
      matrixFinrank_4 ω e ι := by
    rw [matrixFinrankEqMatrix, Matrix.mul_assoc, matrixFinrankEqOne_2, Matrix.mul_one]
  have hR : Function.Injective (funcGtCardEq ω g).mulVec := StableProdCongrApply.injectiveMatrix_16 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (matrixFinrank_3 ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne] using congrArg (matrixFinrank_4 ω e κ).mulVec h
  have hC' : Function.Injective (matrixFinrank_4 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne_2] using congrArg (matrixFinrank_3 ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))
omit [Fintype ι] [Fintype κ] in
/-- 由he推出matrixAux_198的上界。 -/
theorem matrixExp (he : ReprExpCond e) (t : Matrix κ ι (𝓞 F)) (k : κ × ComputableIrr F) (i : ι × ComputableIrr F) :
    |(matrixAux_198 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M71744 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
/-- 用外延性验证X.comap恒等式。 -/
private theorem comapSubmEqSubmSystem_2 {R : Type} [CommRing R] {M : SMS.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.comap a).directSum (X'.comap a') = SMS.Sub.comap (Matrix.fromBlocks a 0 0 a') (X.directSum X') :=
  SMS.Sub.ext fun x => by
    simp only [SMS.Sub.dirIffInl, SMS.Sub.sysActIff, arEqElim2, arEqZero, add_zero, zero_add]
    rfl
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 由AGG.ratIm构造subAux_51。 -/
def subAux_51 (S : B.M.Sub ι) : A.M.Sub (ι × ComputableIrr F) :=
  AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))
omit [Fintype κ] in
/-- 改写后证明SMS.Sub.comap恒等式。 -/
private theorem submSystemEqBot_3 :
    SMS.Sub.comap (matZ ℚ (matrixFinrank_3 ω e ι)) (⊥ : A.M.Sub (ι × ComputableIrr F)) = ⊥ := by
  classical
  exact SMS.Sub.comapSmEqBot (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8])
omit [Fintype κ] in
/-- 改写后证明SMS.Sub.map恒等式。 -/
private theorem submSystemEq_30 (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z =
        SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z
/-- 改写后证明AGG.dirSp恒等式。 -/
private theorem evalDistinctEq_13 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    AGG.dirSp (AGG.ratIm t X) (AGG.ratIm t X) =
        AGG.ratIm (Matrix.fromBlocks t 0 0 t) (AGG.dirSp X X) := by
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [MatCalculus.mat140, SMS.Sub.dirSubmodules6]
/-- 改写后证明subAux_51恒等式。 -/
theorem subEqEvalDistinct (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (mvPolyFractionRing t) : B.M.Sub κ) =
        AGG.ratIm (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.st.map, StableProdCongrApply.matrixOfApplyEq ω parAux_2.b_eq, ← MatCalculus.evalNeE,
      ← matrixFinrankEqMatrix,
    MatCalculus.evalNeE]
  exact congrArg _ (evalDistinctEq_13 _ _)
/-- 用外延性验证subAux_51恒等式。 -/
theorem matrixEqEvalDistinct_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (matZ F t) : B.M.Sub κ) =
        AGG.ratIm (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) := by
  have h : (matZ F t : Matrix κ ι F) = mvPolyFractionRing (matZ (𝓞 F) t) := by ext; simp [mvPolyFractionRing, matZ]
  rw [h, subEqEvalDistinct, matrixEq_228]
/-- 改写后证明subAux_51恒等式。 -/
theorem matrixEqProdCongr (f : ι ≃ κ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (reindexMat F f) : B.M.Sub κ) =
      AGG.reindexSp (f.prodCongr (Equiv.refl (ComputableIrr F))) (subAux_51 parAux_2 e S) := by
  rw [← StableProdCongrApply.applyCastEq, matrixEqEvalDistinct_2, StableProdCongrApply.prodCongrEq, AGG.ratIm,
    StableProdCongrApply.applyCastEq]
/-- 逐步推得subAux_51恒等式。 -/
theorem comapSubmEqSubmSystem (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.comap (matZ F t) : B.M.Sub ι) =
      SMS.Sub.comap (matZ ℚ (matrixAux_109 (ComputableIrr F) t)) (subAux_51 parAux_2 e S) := by
  classical
  have hV := matrixFinrankEqMatrix ω e (matZ (𝓞 F) t)
  rw [matrixEq_192, matrixEq_228] at hV
  have hN : Matrix.fromBlocks (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0 (matrixAux_109 (Fin (finrank ℚ F)) t) *
      matrixFinrank_4 ω e ι = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
    calc _ = matrixFinrank_4 ω e κ * (matrixFinrank_3 ω e κ * Matrix.fromBlocks
          (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0
            (matrixAux_109 (Fin (finrank ℚ F)) t)) * matrixFinrank_4 ω e ι := by
          rw [← Matrix.mul_assoc, matrixFinrankEqOne, Matrix.one_mul]
      _ = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrixFinrankEqOne_2,
              Matrix.mul_one]
  unfold subAux_51
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [parAux_2.st.comap, StableProdCongrApply.matrixOfApplyEq_2, comapSubmEqSubmSystem_2, ← MatCalculus.mat140,
      submSystemEq_30,
    submSystemEq_30, SMS.Sub.comapEqV, SMS.Sub.comapEqV, ← MatCalculus.cast3, ← MatCalculus.cast3, hN]
/-- 改写后证明交恒等式。 -/
theorem submSystemEqMatrix (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) =
      AGG.restrictedKernel (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  have hX : parAux_2.st.e ι (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) =
      AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
    rw [map_inf, parAux_2.st.comap, map_bot, StableProdCongrApply.matrixOfApplyEq ω parAux_2.b_eq]
    rfl
  have hZImpl : AGG.dirSp (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S))
      (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S)) =
      AGG.restrictedKernel (matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t))
        (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)) := by
    dsimp only [AGG.dirSp, AGG.restrictedKernel]
    rw [MatCalculus.cast3, ← SMS.Sub.comapEqV, submSystemEqBot_3,
      MatCalculus.mat140, MatCalculus.dirEqComap2]
  unfold subAux_51
  rw [hX, hZImpl, matrixFinrankEqMatrix, MatCalculus.evalNe4]
/-- 整理多项式得秩恒等式。 -/
theorem finrankEq_10 (S : B.M.Sub ι) : FMS.rank (subAux_51 parAux_2 e S) =
    2 * (finrank ℚ F : ℝ) * FMS.rank S := by
  have h := FMS.rankMapKer (matZ ℚ (matrixFinrank_3 ω e ι)) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))
  rw [submSystemEqBot_3, inf_bot_eq, FMS.rank_bot, add_zero, FMS.rank_directSum, parAux_2.st.logAbs,
    Fintype.card_fin] at h
  rw [subAux_51, AGG.ratIm, ← h]
  ring
/-- 由AGG.sub16推出A.StepGen。 -/
theorem wordAux_2 {S : B.M.Sub ι} (hS : B.StepGen S) : A.StepGen (subAux_51 parAux_2 e S) :=
  AGG.sub16 _ (AGG.smsSubmodules (parAux_2.word ι S hS) (parAux_2.word ι S hS))
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M72821 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']
/-- 改写后证明arAct恒等式。 -/
private theorem arithActionEq_95 (f : ι → ι') (y : ι' × ComputableIrr F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inl (f a.1, a.2)) =
      arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp
/-- 改写后证明arAct恒等式。 -/
private theorem arithActionEq_93 (f : ι → ι') (y : ι' × ComputableIrr F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inr (f a.1, a.2)) =
      arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp
/-- 改写后证明SMS.Sub.map恒等式。 -/
private theorem submSystemEq_34 {M : SMS.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z =
        SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z
end Helpers
/-- 逐点验证属于U.1。 -/
private theorem arithActionMembership_15 {M : SMS.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => arAct M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => arAct M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [arEqSum, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 改写后证明subAux_51恒等式。 -/
theorem directSumSubmsEqEquiv_2 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.directSum S' : B.M.Sub (ι ⊕ κ)) =
      AGG.reindexSp (Equiv.sumProdDistrib ι κ (ComputableIrr F)).symm
          (AGG.dirSp (subAux_51 parAux_2 e S) (subAux_51 parAux_2 e S')) := by
  unfold subAux_51
  rw [StableProdCongrApply.directSumSubmsEqEquiv parAux_2.st]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submSystemEq_34, submSystemEq_34, submSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [MatCalculus.iffSub, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.sysActIff, SMS.Sub.sysActIff,
      SMS.Sub.dirIffInl,
    SMS.Sub.dirIffInl, SMS.Sub.dirIffInl, MatCalculus.iffSub, MatCalculus.iffSub, SMS.Sub.dirIffInl,
        SMS.Sub.dirIffInl]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    arithActionEq_95 ω e (Sum.inl : ι → ι ⊕ κ),
        arithActionEq_95 ω e (Sum.inr : κ → ι ⊕ κ),
    arithActionEq_93 ω e (Sum.inl : ι → ι ⊕ κ),
        arithActionEq_93 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm
/-- 改写后证明subAux_51恒等式。 -/
theorem actEq_8 (g : renamingGroup MAI) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.act, ← WordComm.app23]
  exact ((A.act.hom g).app_map _ _).symm
/-- 改写后证明subAux_51恒等式。 -/
theorem submSystemEq_25 (U : A.M.Sub Unit) : subAux_51 parAux_2 e (B.ext U) = SMS.Sub.pi fun _ :
    ComputableIrr F => U := by
  classical
  unfold subAux_51
  rw [parAux_2.zEqW]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.smsIff, SMS.Sub.smsIff, SMS.Sub.smsIff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : arAct A.M.W (matZ ℚ (matrixFinrank_3 ω e Unit))
        (arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y) = y := by
      rw [arAct4, ← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8, arEqEval]
    rw [← hy]
    exact arithActionMembership_15 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => arithActionMembership_15 U _ y hz (Sum.inl ((), q)),
      fun q => arithActionMembership_15 U _ y hz (Sum.inr ((), q))⟩
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M95301 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
omit parAux_2 in
/-- 改写后证明对数的上界。 -/
theorem logBound_319 (he : ReprExpCond e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, localHeight (g k i) ≤ c) :
    Real.log (maxAbs (matrixAux_198 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have hNeA : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (StableProdCongrApply.valueNonneg_84 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × ComputableIrr F) × (ι × ComputableIrr F) => (matrixAux_198 e g p.1 p.2).natAbs)
  rw [maxAbs, hp]
  rcases Nat.eq_zero_or_pos (matrixAux_198 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (matrixExp e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (localHeight (g p.1.1 p.2.1)) := by
    rw [localHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le
/-- 由多项式不等式推出对数的上界。 -/
theorem degBoundAux_9 (d : ArakDeg A) (he : ReprExpCond e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.StepGen S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, localHeight (g k i) ≤ c) :
    d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (mvPolyFractionRing g) : B.M.Sub ι) = S := SMS.Sub.aEqB fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := subAux_51 parAux_2 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := wordAux_2 parAux_2 e hS
  have h := d.ratIm (matrixAux_198 e g) Y hY (injectiveMatrix_18 e hg)
  rw [← subEqEvalDistinct parAux_2 e g S] at h
  have hUnfoldE := WordComm.valNonneg29 (matrixAux_198 e g) hY
  have hlg : FMS.rank Y ≤ m * (D + D) := by
    refine (FMS.strictrank.monotone le_top).trans_eq ?_
    rw [FMS.rankmass, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (StableProdCongrApply.valueNonneg_84 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hLogNonneg : 0 ≤ Real.log (maxAbs (matrixAux_198 e g)) := Real.log_natCast_nonneg _
  have diffExp := logBound_319 e he g c hc
  have hmgCore := StableProdCongrApply.cardBd11 (matrixAux_198 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at hmgCore
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hOneLeLogDiscr : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have hprodA : FMS.rank Y * Real.log (maxAbs (matrixAux_198 e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg diffExp hLogNonneg (by positivity)
  have hMLeD : 0 ≤ m * (D + D) := by positivity
  have hAddEqAddMul_2 : logCost (matrixAux_198 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    hmgCore.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hMLeD)
  have hr := StableProdCongrApply.valueNonneg_48 F
  have hr' : 0 ≤ m * (D + D) * logRootDiscriminant F := mul_nonneg hMLeD hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold logFinrank_2
  nlinarith
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M66626 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 改写后证明A.localReal恒等式。 -/
theorem matrixEqMul_32 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_198 e t) (subAux_51 parAux_2 e S) =
        2 * A.localReal ℓ (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
  classical
  have hV : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := matrixFinrankEqOne ω e
  have hV' : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := matrixFinrankEqOne_2 ω e
  have hVLeK : matrixFinrank_4 ω e κ * matrixFinrank_3 ω e κ = 1 := matrixFinrankEqOne ω e
  have hPowLePowLeftEq : matZ ℚ (matrixFinrank_4 ω e ι) * matZ ℚ (matrixFinrank_3 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV, MatCalculus.one8]
  have hMatrixFinrankEq : matZ ℚ (matrixFinrank_3 ω e ι) * matZ ℚ (matrixFinrank_4 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV', MatCalculus.one8]
  have hMatrixFinrankEq_2 : matZ ℚ (matrixFinrank_4 ω e κ) * matZ ℚ (matrixFinrank_3 ω e κ) = 1 := by
    rw [← MatCalculus.cast3, hVLeK, MatCalculus.one8]
  have hc := matrixFinrankEqMatrix ω e t
  set Z := AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)
  have ha := AGG.relEqEvalNe ℓ (matrixAux_198 e t) (matrixFinrank_3 ω e ι) Z
  have hb := AGG.relEqEvalNe ℓ (matrixFinrank_3 ω e κ)
      (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z
  rw [AGG.localImInverse ℓ hV, add_zero] at ha
  rw [AGG.localImInverse ℓ hVLeK, zero_add] at hb
  have hkbCore : AGG.restrictedKernel (matrixFinrank_3 ω e κ)
      (AGG.ratIm (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z) = ⊥ := by
    rw [AGG.restrictedKernel, SMS.Sub.comapSmEqBot hMatrixFinrankEq_2, inf_bot_eq]
  rw [hkbCore, AGG.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hc] at hb
  have hka : AGG.restrictedKernel (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) =
      AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.restrictedKernel (matrixAux_198 e t * matrixFinrank_3 ω e ι) Z) := by
    rw [AGG.ratIm, AGG.ratIm, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, AGG.restrictedKernel,
        AGG.restrictedKernel,
      SMS.Sub.comapSmId3, SMS.Sub.comapEqV, MatCalculus.cast3, Matrix.mul_assoc, hMatrixFinrankEq, Matrix.mul_one]
  rw [hka, AGG.grpOver3 ℓ hV, (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, add_zero] at ha
  show A.localReal ℓ (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) = _
  rw [← ha, hb, AGG.localDiagonal, two_mul]
/-- 改写后证明A.localReal恒等式。 -/
theorem matrixEqFinrank_3 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) = 2 * finrank ℚ F * B.localReal ℓ t S := by
  have h := matrixEqMul_32 parAux_2 e ℓ (matZ (𝓞 F) t) S
  rw [matrixEq_228, matrixEq_192, ← parAux_2.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]
omit parAux_2 e in
/-- 改写后证明维数恒等式。 -/
theorem primesMatrix_4 (rkEqSm : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S =
        A.localReal ℓ (funcGtCardEq ω t) (rkEqSm.st.e ι S) := by
  have hp := (rkEqSm.pow ℓ).rel (B.realize ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.realize ℓ S))
  rw [Fintype.card_fin, rkEqSm.hGrpOverEq_5, rkEqSm.e_op, rkEqSm.hGrpOverEq_5, rkEqSm.st.map,
      StableProdCongrApply.matrixOfApplyEq ω rkEqSm.b_eq] at hp
  exact hp
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M54622 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
section Cut
variable {A : AGG} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
/-- 逐点验证SMS.Sub.comap恒等式。 -/
private theorem submSystemEqFlat (X : A.M.Sub ((ι ⊕ κ) × n)) :
    SMS.Sub.comap (matZ ℚ (matrixAux_109 n (inclRightMat ι κ))) X = AGG.flat (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) := by
  refine SMS.Sub.aEqB fun y => ?_
  simp only [SMS.Sub.sysActIff, StableProdCongrApply.arithActionEq_70, MatCalculus.arHom, MatCalculus.iffSub]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl
/-- 逐点验证AGG.ratIm恒等式。 -/
private theorem evalDistinctEqElim (X : A.M.Sub ((ι ⊕ κ) × n)) :
    AGG.ratIm (matrixAux_109 n (projLeftMat ι κ)) X = AGG.firstProj (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) := by
  refine SMS.Sub.aEqB fun y => ?_
  dsimp only [AGG.ratIm]
  rw [SMS.Sub.specIffTop, SMS.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatCalculus.iffSub.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApply.arithActionEq_70, MatCalculus.arEqInl]
  · rintro ⟨x, hx, rfl⟩
    rw [MatCalculus.iffSub] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApply.arithActionEq_70, MatCalculus.arEqInl]
end Cut
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 逐点验证A.globalDefect恒等式。 -/
private theorem finrankEq_48 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.globalDefect (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) = 2 * finrank ℚ F * B.globalDefect t S := by
  simp only [AGG.globalDefect, AGG.toRealE, matrixEqFinrank_3, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, NumberFieldPrimesPlaceDegData.globalDefect, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring
/-- 逐点定义degFinrank。 -/
def degFinrank (d : ArakDeg A) (he : ReprExpCond e) : NumberFieldDegSubDegData d B where
  deg S := d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F)
  summable t S hS := StableProdCongrApply.summRankNe parAux_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (wordAux_2 parAux_2 e hS)) (by positivity)
  directSum S S' hS hS' := by
    rw [directSumSubmsEqEquiv_2, d.reindex _ _ (AGG.smsSubmodules (wordAux_2 parAux_2 e hS) (wordAux_2 parAux_2 e hS')),
      d.directSum _ _ (wordAux_2 parAux_2 e hS) (wordAux_2 parAux_2 e hS'), add_div]
  reindex f S hS := by
    rw [matrixEqProdCongr, d.reindex _ _ (wordAux_2 parAux_2 e hS)]
  act g := fun S hS => by
    rw [actEq_8, d.act _ _ (wordAux_2 parAux_2 e hS)]
  evalNe g S hS hg := by
    have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (ComputableIrr F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.ratIm (matrixAux_109 (ComputableIrr F) g) (subAux_51 parAux_2 e S) (wordAux_2 parAux_2 e hS)
      (StableProdCongrApply.injectiveMulVec_6 hg)
    rw [← matrixEqEvalDistinct_2, StableProdCongrApply.leAntisymmSupLeEq_3, StableProdCongrApply.cardEq_50,
      finrankEq_48, finrankEq_10, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := wordAux_2 parAux_2 e hS
    have h := d.cut _ (AGG.sub16 (reindexMat ℚ (Equiv.sumProdDistrib _ _ (ComputableIrr F))) hX)
    rw [d.reindex _ _ hX, StableProdCongrApply.equivEq_11, finrankEq_48, ← submSystemEqFlat,
      ← evalDistinctEqElim, ← comapSubmEqSubmSystem, ← matrixEqEvalDistinct_2] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  matrixSub_7 g S c hS hg hc := degBoundAux_9 parAux_2 e d he g S c hS hg hc
  hDegEq U hU := by
    rw [submSystemEq_25, MatCalculus.subEqDeg d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
    push_cast
    field_simp
    ring
/-- 由定义得秩恒等式。 -/
theorem degFinrankEqDeg (d : ArakDeg A) (he : ReprExpCond e) (S : B.M.Sub ι) :
    (degFinrank parAux_2 e d he).deg S = d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F) :=
  rfl
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M50729 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
open scoped Kronecker
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n]
  (ω : Basis n ℤ (𝓞 𝔽))
  (ι : Type) [DecidableEq ι]
/-- 由funcGtCardEq构造matrixAux_293。 -/
def matrixAux_293 (a : 𝓞 𝔽) : Matrix (ι × n) (ι × n) ℤ := funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem matrixEq_207 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis n R S) (x : S) :
    funcGtCardEq b (x • (1 : Matrix ι ι S)) = (1 : Matrix ι ι R) ⊗ₖ Algebra.leftMulMatrix b x := by
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, Matrix.kroneckerMap_apply]
  · simp [funcGtCardEq, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
variable {ι}
omit [DecidableEq n] in
/-- 改写后证明b.repr恒等式。 -/
private theorem reprEq_22 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (x : 𝓞 𝔽) (k : n) :
    b.repr (x : 𝔽) k = ω.repr x k := by
  have hx : (x : 𝔽) = ∑ j, ((ω.repr x j : ℤ) : ℚ) • b j := by
    have h := congrArg (algebraMap (𝓞 𝔽) 𝔽) (ω.sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]
/-- 用外延性验证matZ恒等式。 -/
private theorem leftMulMatrixEq_5 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (Algebra.leftMulMatrix ω a) = Algebra.leftMulMatrix b (a : 𝔽) := by
  ext k i
  simp only [matZ, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← reprEq_22 ω hb (a * ω i)]
  rfl
variable [Fintype ι]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEq_342 (a b : 𝓞 𝔽) : matrixAux_293 ω ι (a * b) =
    matrixAux_293 ω ι a * matrixAux_293 ω ι b := by
  simp only [matrixAux_293, matrixEq_207, map_mul]
  rw [← Matrix.mul_kronecker_mul, one_mul]
/-- 改写后证明matrixAux_293恒等式。 -/
theorem matrixEq_294 (q : ℤ) : matrixAux_293 ω ι (q : 𝓞 𝔽) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  have hq : (q : 𝓞 𝔽) = q • (1 : 𝓞 𝔽) := by simp
  rw [matrixAux_293, matrixEq_207, hq, map_zsmul, map_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
/-- 分情形证明matZ恒等式。 -/
theorem matrixEq_313 (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (matrixAux_293 ω ι a) = funcGtCardEq b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) := by
  rw [matrixAux_293, matrixEq_207, matrixEq_207, ← leftMulMatrixEq_5 ω hb]
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [matZ, Matrix.kroneckerMap_apply]
  · simp [matZ, Matrix.kroneckerMap_apply, h]
/-- 逐点验证Function.Injective。 -/
theorem injectiveMatrix_15 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    Function.Injective (matrixAux_293 ω ι a).mulVec := by
  set L := Algebra.leftMulMatrix ω a
  have hL : ∀ u : n → ℤ, L.mulVec u = ω.equivFun (a * ω.equivFun.symm u) := by
    intro u
    conv_lhs => rw [← ω.equivFun.apply_symm_apply u]
    simp only [Basis.equivFun_apply]
    exact Algebra.leftMulMatrix_mulVec_repr ω a _
  have mulLeAdd : ∀ (v : ι × n → ℤ) (k : ι) (k' : n),
      (matrixAux_293 ω ι a).mulVec v (k, k') = L.mulVec (fun i' => v (k, i')) k' := by
    intro v k k'
    simp [matrixAux_293, matrixEq_207, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
  intro v w hvw
  funext ⟨k, k'⟩
  have hk : L.mulVec (fun i' => v (k, i')) = L.mulVec (fun i' => w (k, i')) := by
    funext k''
    rw [← mulLeAdd, ← mulLeAdd, hvw]
  rw [hL, hL] at hk
  have := ω.equivFun.symm.injective (mul_left_cancel₀ ha (ω.equivFun.injective hk))
  exact congrFun this k'
/-- 改写后证明maxAbs的上界。 -/
private theorem univSupLeB {κ μ : Type} [Fintype κ] [Fintype μ] {t : Matrix κ μ ℤ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ k i, |(t k i : ℝ)| ≤ B) : (maxAbs t : ℝ) ≤ B := by
  have hle : maxAbs t ≤ ⌊B⌋₊ :=
    Finset.sup_le fun p _ => Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h p.1 p.2)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)
omit [DecidableEq n] in
/-- 整理多项式得所需的C存在。 -/
private theorem reprNonneg_4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 𝔽) (k : n), |(ω.repr x k : ℝ)| ≤
    C * house (x : 𝔽) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α : 𝓞 𝔽) (i : 𝔽 →+* ℂ),
      ‖((((integralBasis 𝔽).reindex (equivReindex 𝔽).symm).repr α i : ℚ) : ℂ)‖ ≤
        c * house (algebraMap (𝓞 𝔽) 𝔽 α) := ⟨_, house.basis_repr_norm_le_const_mul_house 𝔽⟩
  set BaseVarArithActionCond := RingOfIntegers.basis 𝔽
  set c' := max c 0
  have hAlgebraMapMemO : ∀ (x : 𝓞 𝔽) j, |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c' * house (x : 𝔽) := by
    intro x j
    have h := hc x ((equivReindex 𝔽).symm j)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        integralBasis_repr_apply] at h
    have h' : |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c * house (x : 𝔽) := by
      simpa [Complex.norm_intCast] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  set D : ℝ := ∑ j, ∑ k, |(ω.repr (BaseVarArithActionCond j) k : ℝ)|
  have hD : 0 ≤ D := by positivity
  refine ⟨c' * D, mul_nonneg (le_max_right _ _) hD, fun x k => ?_⟩
  have hsum : (ω.repr x k : ℝ) = ∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k := by
    have h := congrArg (fun y => ω.repr y k) (BaseVarArithActionCond.sum_repr x)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  have hh : 0 ≤ c' * house (x : 𝔽) := mul_nonneg (le_max_right _ _) (house_nonneg _)
  rw [hsum]
  calc |∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k|
      ≤ ∑ j, |(BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c' * house (x : 𝔽) * |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hAlgebraMapMemO x j) (abs_nonneg _)
    _ = c' * house (x : 𝔽) * ∑ j, |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ c' * house (x : 𝔽) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh
        exact Finset.single_le_sum (f := fun k => |(ω.repr (BaseVarArithActionCond j) k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = c' * D * house (x : 𝔽) := by ring
/-- 用反证法证明所需的C存在。 -/
theorem logLeAdd_3 :
    ∃ C : ℝ, ∀ a : 𝓞 𝔽, a ≠ 0 → Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ localHeight a + C := by
  obtain ⟨C₁, hC₁, hrep⟩ := reprNonneg_4 ω
  set W : ℝ := ∑ j, house ((ω j : 𝓞 𝔽) : 𝔽)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => house_nonneg _
  set K : ℝ := C₁ * W + 1 with hLogEq_4
  have hK : 1 ≤ K := by have := mul_nonneg hC₁ hW; linarith
  refine ⟨Real.log K, fun a _ => ?_⟩
  have hentry : ∀ p q, |(matrixAux_293 ω ι a p q : ℝ)| ≤ K * house (a : 𝔽) := by
    rintro ⟨k, k'⟩ ⟨i, i'⟩
    have hw : house ((ω i' : 𝓞 𝔽) : 𝔽) ≤ W :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 𝔽) : 𝔽)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i')
    have hprodA : house (((a * ω i' : 𝓞 𝔽)) : 𝔽) ≤ house (a : 𝔽) * W := by
      have := house_mul_le (a : 𝔽) ((ω i' : 𝓞 𝔽) : 𝔽)
      push_cast
      exact this.trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
    have isPrimeMemOrMem := house_nonneg (a : 𝔽)
    by_cases h : k = i
    · subst h
      have e : matrixAux_293 ω ι a (k, k') (k, i') = ω.repr (a * ω i') k' := by
        simp [matrixAux_293, matrixEq_207, Matrix.kroneckerMap_apply,
            Algebra.leftMulMatrix_eq_repr_mul]
      rw [e]
      calc |(ω.repr (a * ω i') k' : ℝ)| ≤ C₁ * house (((a * ω i' : 𝓞 𝔽)) : 𝔽) := hrep _ _
        _ ≤ C₁ * (house (a : 𝔽) * W) := mul_le_mul_of_nonneg_left hprodA hC₁
        _ = (C₁ * W) * house (a : 𝔽) := by ring
        _ ≤ K * house (a : 𝔽) := mul_le_mul_of_nonneg_right (by rw [hLogEq_4]; linarith) isPrimeMemOrMem
    · have e : matrixAux_293 ω ι a (k, k') (i, i') = 0 := by
        simp [matrixAux_293, matrixEq_207, Matrix.kroneckerMap_apply, h]
      rw [e]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) isPrimeMemOrMem
  have hsup := univSupLeB (mul_nonneg (by linarith) (house_nonneg (a : 𝔽))) hentry
  have hlh : 0 ≤ localHeight a := Real.log_nonneg (le_max_left _ _)
  have realAux_80 : 0 ≤ Real.log K := Real.log_nonneg hK
  rcases (Nat.cast_nonneg (α := ℝ) (maxAbs (matrixAux_293 ω ι a))).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · have isPrimeMemOrMem : 0 < house (a : 𝔽) := by
      by_contra hle
      push Not at hle
      have : K * house (a : 𝔽) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    calc Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ Real.log (K * house (a : 𝔽)) :=
          Real.log_le_log hpos hsup
      _ = Real.log K + Real.log (house (a : 𝔽)) := Real.log_mul (by linarith) isPrimeMemOrMem.ne'
      _ ≤ Real.log K + localHeight a := by
          gcongr
          exact Real.log_le_log isPrimeMemOrMem (le_max_right _ _)
      _ = localHeight a + Real.log K := add_comm _ _
/-- 借助单调性证明logCost的上界。 -/
theorem cardBd11 {κ μ : Type} [Fintype κ] [Fintype μ] (g : Matrix κ μ ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card μ) := by
  classical
  unfold logCost
  calc ∑ k, Real.log (1 + ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ))
      ≤ ∑ _k : κ, Real.log (1 + Fintype.card μ) := by
        refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
        have := Finset.card_filter_le (Finset.univ : Finset μ) fun i => g k i ≠ 0
        rw [Finset.card_univ] at this
        gcongr
    _ = Fintype.card κ * Real.log (1 + Fintype.card μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Arithmetic.AllDegreesForm
end
end

/- P.M88399 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)
/-- 改写后证明AGG.ratIm恒等式。 -/
theorem evalDistinctEq_15 {a : 𝓞 𝔽} (ha : a ≠ 0) : AGG.ratIm (matrixAux_293 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [AGG.ratIm, matrixEq_313 ω E.b E.b_eq (ι := ι), ← E.st.map, SMS.Sub.smulSmulEq (IsUnit.mk0 _ ha'),
    SMS.Sub.matEqS]
/-- 用外延性验证维数恒等式。 -/
private theorem submSystemEqBot_5 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : matZ ℚ (matrixAux_293 ω ι b * matrixAux_293 ω ι a) =
        matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← matrixEq_342, mul_comm, ← hb, matrixEq_294]
    ext i j
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι b)) ⊥) :=
        SMS.Sub.monotoneSetoid _ bot_le
    _ = ⊥ := by
        rw [SMS.Sub.comapEqV, hinv, SMS.Sub.comapSm6 (IsUnit.mk0 _ hN), SMS.Sub.comapIffVal4]
/-- 改写后证明乘积恒等式。 -/
theorem mulEqAdd_20 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (a * b)) (E.st.e ι S) =
      A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) + A.localReal ℓ (matrixAux_293 ω ι b) (E.st.e ι S) := by
  have h := AGG.relEqEvalNe ℓ (matrixAux_293 ω ι a) (matrixAux_293 ω ι b) (E.st.e ι S)
  rw [evalDistinctEq_15 E S hb, AGG.restrictedKernel, submSystemEqBot_5 ha, inf_bot_eq, AGG.subEqBot,
    (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, ← matrixEq_342] at h
  exact h
/-- 用外延性验证A.localReal恒等式。 -/
theorem eNNRealEq_6 (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * FMS.rank S)) := by
  have h1 : matZ ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [matZ, Matrix.one_apply]
  rw [matrixEq_294, AGG.localzsmul ℓ hq, AGG.localImInverse ℓ (Matrix.one_mul 1), zero_add, AGG.ratIm, h1,
    SMS.Sub.matEqS, E.st.logAbs, Fintype.card_fin]
/-- 由nonempDeg推出A.localReal不等。 -/
theorem topDistinct (hS : A.StepGen (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempDeg A
  exact AGG.matNe ℓ (d.summable _ _ hS)
/-- 用外延性验证A.globalDefect恒等式。 -/
theorem finrankEq_17 (char : NumberFieldNormFinrankCond_2) (hS : A.StepGen (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.globalDefect (matrixAux_293 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S * normFinrank a := by
  obtain ⟨d⟩ := nonempDeg A
  have hlg : FMS.rank (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S := by rw [E.st.logAbs, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := logLeAdd_3 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := FMS.rank (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.globalDefect (matrixAux_293 ω ι x) (E.st.e ι S)) (FMS.rank (E.st.e ι S)) C (FMS.valNonneg5 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [AGG.globalDefect]
    rw [← (AGG.summGtLog (d.summable _ _ hS)).tsum_add (AGG.summGtLog (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [AGG.toRealE, AGG.toRealE, AGG.toRealE, mulEqAdd_20 E S p hx hy,
      ENNReal.toReal_add (topDistinct E S hS p x) (topDistinct E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have himgAux := d.ratIm (matrixAux_293 ω ι x) (E.st.e ι S) hS (injectiveMatrix_15 ω hx)
    rw [evalDistinctEq_15 E S hx] at himgAux
    have h1 := hC₁ x hx
    have h2 := cardBd11 (matrixAux_293 ω ι x)
    have h3 : FMS.rank (E.st.e ι S) * Real.log (maxAbs (matrixAux_293 ω ι x)) ≤ FMS.rank (E.st.e ι S) * (localHeight x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (FMS.valNonneg5 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : matZ ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [matZ, Matrix.one_apply]
    have h0 : A.globalReal (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [AGG.globalReal, AGG.localImInverse _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have hq1Aux : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.globalDefect (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [AGG.primesReal (d.summable _ _ hS), matrixEq_294, AGG.primesReal2 hq, h0, zero_add, AGG.ratIm, h1,
      SMS.Sub.matEqS, ENNReal.toReal_ofReal (mul_nonneg (FMS.valNonneg5 _) (Real.log_nonneg hq1Aux)), intHt,
      max_eq_right hq1Aux]
end Arithmetic.AllDegreesForm
end
end

/- P.M82468 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators
open APF APF.Ultralimits RMA
variable {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 汇集g、one等数据。 -/
structure SeparatedFamily (Z : σ → sm16) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → APF.Ultralimits.sgEquiv
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, saMvP (submAux_21 (g v) Z) (sm42 Z α γ 1 (N v)) π'
  E : AGG.SuppDeg A k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
namespace SeparatedFamily
variable {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : SeparatedFamily Z α γ y ρ k N H π')
/-- 取fiber为F.E.rHBd (atTopElim s)。 -/
def fiber (s : ℤ × ℤ) : A.M.F := F.E.rHBd (atTopElim s)
/-- 要求IsCoprime等条件同时成立。 -/
def SrLam (_F : SeparatedFamily Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
/-- 取对数定义suppLeUniv。 -/
def suppLeUniv (_F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end SeparatedFamily
end Arithmetic.E.PminBigOperators
end
end

/- P.M56630 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators
open APF APF.Ultralimits RMA Arithmetic.E.InlH
/-- 要求Nonempty。 -/
def SubmInjectiveCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    LocMes Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y →
        BinFm.IntStep y ρ →
    Nonempty (SeparatedFamily Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))
/-- 要求F.E.saMvP。 -/
def SubmCond_14 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') (s : ℤ × ℤ), F.SrLam s → F.E.saMvP (atTopElim s)
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SubmSupportMonomialCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ),
    A.IsFinGenerated y → F.SrLam s → A.IsFinGenerated (F.fiber s) ∧ BinFm.IntStep (F.fiber s) (k * ρ) ∧ (F.fiber s).mom1 =
        k * y.mom1 ∧
      d.D (F.fiber s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s
/-- 要求radius恒等式。 -/
def SubmCond_18 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.SrLam s → F.SrLam s' →
        radius (F.fiber s).negShift = radius (F.fiber s').negShift
/-- 要求乘积的上界。 -/
def SubmLocCond_3 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → SmBd S Z a y e p m →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧
        2 * H < S.pmin → F.SrLam s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T
    SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', GradedFam S Z (p - π') m'' → m' + m'' < S.W.card →
        k * valLtOne S a 0 ^ 2 - μ - δ * valLtOne S a 0 ≤ radius (F.fiber s).negShift * valLtOne S a 0 ∧ radius (F.fiber s).negShift ≤
            k * valLtOne S a 0 + δ
/-- 要求幂的上界。 -/
def NumberFieldFinrankCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → MSS → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    SmOnePt ζ κ κ₁ l → Ar5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → LocU (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω)
        a) ≤ e₀) →
    dist x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v : ZMod p)) u
        (oneCl ((s₁ : ZMod p) / s₂))) ≤ b →
    let EsCore := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := radius (ζ E a)
    let δ := k * e₀ + b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ cPair x (ζ EsCore a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ EsCore a) ≤ δ / k + √(2 * μ / k) ∧
      radius x ≤ k * r + δ
/-- 要求S.EvalGtNcard等条件同时成立。 -/
def SubmPminCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ) (T : ℝ),
    F.SrLam s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.EvalGtNcard (4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFil P (F.fiber s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)
/-- 要求所需的τ₀存在。 -/
def SubmPrimesCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n),
    A.IsFinGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.suppLeUniv S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.fiber (0, 1)))
            ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (radius (F.fiber (0, 1)).negShift / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)
/-- 要求乘积非负。 -/
def ArithCond_65 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → SubMem a a' →
    0 ≤ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ≤ n * κ
/-- 要求幂为正。 -/
def SubmContainsSpecialLinear : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PowSqLe S b J t → ContainsSpecialLinearCore n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y →
            SmBd S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.SrLam s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fiber s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5)
/-- 要求两项条件等条件同时成立。 -/
def SubmCondCond : Prop := NumberFieldFinrankCond_14 ∧ SubmPminCond ∧ SubmInjectiveCond ∧ SubmCond_14 ∧ SubmSupportMonomialCond ∧ SubmCond_18 ∧ SubmLocCond_3 ∧
    SubmPrimesCond ∧ ArithCond_65
/-- 要求该结论。 -/
def ArithCond_74 : Prop := SubmContainsSpecialLinear
end Arithmetic.E.PminBigOperators
end
end

/- P.M64616 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.HtsPmin
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 整理多项式得幂恒等式。 -/
theorem powEq_259 {J : ℝ} (hJA : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]; congr 1; ring
/-- 由hB推出SmBd。 -/
theorem unfoldMulLeMulOfNonnegRight {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : PrimesPmin d n)
    {Z : σ → sm16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : SmBd S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : SmBd S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (hq P hP logHt8 E hE).trans he⟩
/-- 由多项式不等式推出F.suppLeUniv的上界。 -/
theorem sEval {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : PowSqLe S b J t) (hB : ContainsSpecialLinearCore n b C S.c₀ J t) (hClosedBallMembership : 0 ≤ X) (algebraicClosureAux_18 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hk0Aux : 0 < k) (realAux_48 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (htsAux : ht s ≤ J ^ (3 / 2 : ℝ))
    (hENNRealGt : eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.fiber s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.hLamNonneg k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T)) :
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fiber s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have hByEq_5 : (20 : ℝ) ≤ J := hB.powBd9
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith
  have hLog12 : (20 : ℝ) ≤ t := by
    have h1 := hB.hLe_6.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have ht0Aux : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with starProjectionAux
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJ0Aux _
  have hpowA : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => powEq_259 hJ0Aux j
  have formallyUnramifiedAux_5 : J = u ^ 20 := by rw [← hpowA 20]; norm_num
  have hLogEqLogLeSubOneOfPos : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hpowA 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hpowA 30]; norm_num
  have hPowEq_382 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hpowA 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [formallyUnramifiedAux_5]; ring
  have isCM4 : J ^ 5 = u ^ 100 := by rw [formallyUnramifiedAux_5]; ring
  have hValueNeZero_34 : J ^ 10 = u ^ 200 := by rw [formallyUnramifiedAux_5]; ring
  have hbig : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← formallyUnramifiedAux_5]; exact hB.hPowLeJ_3
  have htbAux : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := hbig
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.hBBd2
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
        _ ≤ u ^ 20 := hbig
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have httAux : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ ht1Aux hj).trans htu
  have hLeAddSelfEq : (20 : ℝ) ≤ u := by
    have := httAux 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hIdealGtElim : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hUnderEq : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hClosedBallMembership algebraicClosureAux_18 j
  have hMatrixEq_3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have kAux : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hH0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := realAux_48.trans ((hUnderEq 9).trans (httAux 9 (by norm_num)))
  have valuationAeval : (H : ℝ) ≤ u := hH.trans ((hUnderEq 10).trans (httAux 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hUnderEq 3).trans (httAux 3 (by norm_num)))
  have sqrtAux_22 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (realAux_48.trans (hUnderEq 9)) (hρ.trans (hUnderEq (b + 16))) kAux (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ u ^ 2 := htbAux
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hValueNonneg_53 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hValueNonneg_53)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact httAux 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hAddBound_22 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans hLogEqLogLeSubOneOfPos.le) hMatrixEq_3
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have hCardEq_17 : F.suppLeUniv S ≤ u ^ 30 := by
    unfold SeparatedFamily.suppLeUniv
    have a1 := hIdealGtElim 26 29 (by norm_num)
    have a2 := hIdealGtElim 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have coeff52 : F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ hCardEq_17
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htsAux
  have hSLeUniv : d.D (F.fiber s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := hIdealGtElim 30 39 (by norm_num)
    have a2 := hIdealGtElim 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMulEq_55 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [hPowEq_382]; push_cast; exact sqrtAux_22
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hLeAddSelfEq hu0
    have h2 := hIdealGtElim 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hpmAux : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hValueNeZero_34]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨coeff52, hSLeUniv, hMulEq_55, unfoldMulLeMulOfNonnegRight S hR ?_ ?_⟩
  ·
    have hkAux : (0 : ℝ) < k := Nat.cast_pos.mpr hk0Aux
    have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0Aux
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := hIdealGtElim 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hkAux]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hk1Aux]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.zilberHeights
    obtain ⟨-, hcb⟩ := hN.hLamNonneg k (∑ x, (a x : ℝ))
        (hku.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hn0Aux : (0 : ℝ) ≤ n := n.cast_nonneg
    have hltCore : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hn0Aux hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [hLog12]
    have hc2Core : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hn0Aux
    have hμ : 2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hENNRealGt, hcb, hc1, hc2Core, hltCore]
    have hsq : √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.hLamNonneg k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [isCM4]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.suppLeUniv S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.suppLeUniv S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have diffExp : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := hIdealGtElim 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', diffExp, valuationAeval]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := hIdealGtElim 72 99 (by norm_num)
    have a2 := hIdealGtElim 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hLeAddSelfEq]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]
end Arithmetic.E.PminBigOperators.WinWt.HtsPmin
end
end

/- P.M96003 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.CoeIntIsUnitIffIsCoprimePrimeIff
open APF APF.Ultralimits RMA APF.ResGeo APF.Ultralimits.PrimesMass APF.Ultralimits.IdxDiscrete
  Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 分情形证明LocU。 -/
theorem updateGt {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) {α γ : σ} (hNeA : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    LocU fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (cardEqSubtype (poly8 α γ b c) (surjPoly hNeA hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [poly8]
  · simp [poly8, hδ]
/-- 由线性关系推出该结论。 -/
theorem dsimpZMod : NumberFieldFinrankCond_14 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeA hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [zMod37 hn] using hN) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ hp])
  simp only [zMod37 hn] at bound
  have hinj : Function.Injective fun v => oneCl (((N v : ℤ) : ZMod p)) := injGtMod.comp hN
  have hSizeNonneg : ∀ v, LocU fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using updateGt hE hNeA isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := updateGt hE hNeA isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have hZMod_11 := sqEqNonnegEq2 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := oneCl (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (((N v : ℤ) : ZMod p))) z s with hh
  have evalBd := distBd22 p hinj u z s
  have normLeMul := distBd22 p hinj z z s
  have hAddBd20 : RMA.radius h ≤ k * RMA.radius (ζ E a) := normLeMul.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 hζ (hSizeNonneg v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have opTgt : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (evalE7 (K := AlgebraicClosure (ZMod p)) p
        (fun v => oneCl (((N v : ℤ) : ZMod p))) u s) h
    linarith [evalBd.1]
  have cPair : k * RMA.radius (ζ E a) ^ 2 -
      (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e) ≤
      RMA.cPair h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have notBallCountable := powLeMat10 hk hAddBd20 hZMod_11 cPair opTgt
  refine ⟨notBallCountable.1, notBallCountable.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : RMA.radius h = dist h 0 := rfl
  linarith
end Arithmetic.E.PminBigOperators.WinWt.CoeIntIsUnitIffIsCoprimePrimeIff
end
end

/- P.M01980 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperators.WinWt.CoeSumSumFilter
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 用外延性验证属于Finset.range。 -/
theorem inrLeMul (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, subMemL a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Ultralimits.subMemL
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring
/-- 整理多项式得eNNRealLeMetric恒等式。 -/
theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMemL a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (inrLeMul n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
/-- 由线性关系推出ArithCond_65。 -/
theorem mulSubSumSubDistrib : ArithCond_65 := by
  intro n κ a a' hκ ilCore
  simp only [matEqRange]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (subMemL a l : ℝ) - subMemL a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (ilCore l).1)
  have h1 : ∀ l ∈ Finset.range n, (subMemL a l : ℝ) - subMemL a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (ilCore l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((subMemL a l : ℝ) - subMemL a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith
/-- 由线性关系推出该结论。 -/
theorem offData (hoff : SubmCond_14) : SubmSupportMonomialCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.saMvP (atTopElim s) := hoff F s hs
  have dEqAdd : F.E.sumR = k * ρ := by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨AGG.imSubset F.E.toData F.E.fin (atTopElim s), ?_, ?_, ?_⟩
  · have h := IsCoprimeInt.oneInfty F.E off
    rw [dEqAdd] at h
    exact h
  · show (F.E.rHBd (atTopElim s)).mom1 = k * y.mom1
    rw [IsCoprimeInt.sum3 F.E off]
    have e : ∀ v, (F.E.z v).mom1 = y.mom1 := fun v => by
      rw [F.lab v]
      exact GsGeo.sgMatEq A.toGsGeo (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.clsA F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actAbsEq (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dEqAdd,
        F.diteEqLeftConstEq] at h
    show d.D (F.E.rHBd (atTopElim s)) ≤ _
    unfold SeparatedFamily.suppLeUniv
    push_cast at h ⊢
    linarith
end Arithmetic.E.PminBigOperators.WinWt.CoeSumSumFilter
end

/- P.M74246 -/
/- 以矩阵记录坐标依赖，控制代换产生的变化。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 汇集var、leAddRightGood等数据。 -/
structure VarRepInlCondLiouvilleData : Prop where
  var : SubmCondZSubm
  leAddRightGood : MaxCondCardCondCond
  rep : InlH.HeightTransferSubmCond
  arithArithFilter : InlH.ArithInlCondCond_2
  fib : PminBigOperators.SubmCondCond
  arithAux_71 : PminBigOperators.ArithCond_74
  steps : BoundCond.LieSubringCond_2
  cardBd : UnivFilterH.SubmCondCond_2
  exact : ValMvP.PostCarrier
  unifEqRoot : AtomRulesTh.ArithOrderReductionHypotheses_2
end Arithmetic.E.UFRep
end
end

/- P.M20422 -/
/- 以矩阵记录坐标依赖，控制代换产生的变化。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 逐点验证乘积恒等式。 -/
theorem locEq_19 {Γ : Type} (g h : APF.Ultralimits.sgEquiv) (X : MSS → Γ) : moveVar (g * h * g⁻¹) (moveVar g X) =
    moveVar g (moveVar h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
end Arithmetic.E.UFRep
end
end

/- P.M19687 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 由整数约束推出T.n的上界。 -/
theorem powBoundAux_74 {T : FinRules} {s : PPM.UFRep} {m : ℕ} (hyp : AtomRulesTh.OrderHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have maxLeMaxRightMap : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩
end Arithmetic.E.UFRep
end
end
