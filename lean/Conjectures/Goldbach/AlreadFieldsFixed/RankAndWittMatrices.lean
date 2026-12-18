import Conjectures.Goldbach.AlreadFieldsFixed.WeightedVanishingIndex
import Conjectures.Goldbach.AlreadFieldsFixed.ProductsInPositiveCharacteristic
import Conjectures.Goldbach.AlreadFieldsFixed.PrimeSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 结合维特矩阵的秩与维数估计，给出非零性和大小界。 -/

/- P.M82122 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA)
open APF.ResGeo (PFC)
open Fintype (card)
open Arithmetic.AllDegreesForm
namespace IsUnitOfDvdOneLawsTheory
section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}
/-- 借助单调性证明OfEquivEquivCond。 -/
theorem gcongrAux (hL : UniformlyEncardCond.PrimeCharPCond_2) {c c' : ℝ} {a : WittVector p S}
    (h : UniformlyEncardCond.OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : UniformlyEncardCond.OfEquivEquivCond p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)
/-- 由gcongrAux推出OfEquivEquivCond。 -/
theorem gcongrAux_2 (hL : UniformlyEncardCond.PrimeCharPCond_2) {c c' : ℕ} {a : WittVector p S}
    (h : UniformlyEncardCond.OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : UniformlyEncardCond.OfEquivEquivCond p K n x c' a :=
  gcongrAux hL h (Nat.cast_le.2 hc)
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
theorem wittVector_12 (c : ℝ) : UniformlyEncardCond.OfEquivEquivCond p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
theorem wittVectorAlgebraMap (w : WittVector p K) (c : ℕ) :
    UniformlyEncardCond.OfEquivEquivCond p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine UniformlyEncardCond.monotoneAux_3 p K n x ?_ (UniformlyEncardCond.algebraMapMemSubmod_2 p K n x _)
  positivity
/-- 改写后证明OfEquivEquivCond。 -/
theorem castOne (hL : UniformlyEncardCond.PrimeCharPCond_2) (l : η) : UniformlyEncardCond.OfEquivEquivCond p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l
/-- 由gcongrAux推出OfEquivEquivCond。 -/
theorem wittVector_27 (hL : UniformlyEncardCond.PrimeCharPCond_2) (c : ℕ) (m : ℤ) :
    UniformlyEncardCond.OfEquivEquivCond p K n x c (m : WittVector p S) :=
  gcongrAux hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)
/-- 由hL推出OfEquivEquivCond。 -/
theorem arithmeticFixedDegree (hL : UniformlyEncardCond.PrimeCharPCond_2) {c : ℕ} {a b : WittVector p S}
    (ha : UniformlyEncardCond.OfEquivEquivCond p K n x c a)
    (hb : UniformlyEncardCond.OfEquivEquivCond p K n x c b) : UniformlyEncardCond.OfEquivEquivCond p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1
/-- 由hL推出OfEquivEquivCond。 -/
theorem lenAux (hL : UniformlyEncardCond.PrimeCharPCond_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : UniformlyEncardCond.OfEquivEquivCond p K n x c a)
    (hb : UniformlyEncardCond.OfEquivEquivCond p K n x c' b) : UniformlyEncardCond.OfEquivEquivCond p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem wittVectorSucc (hL : UniformlyEncardCond.PrimeCharPCond_2) {c : ℕ} {a : WittVector p S}
    (ha : UniformlyEncardCond.OfEquivEquivCond p K n x c a) (m : ℕ) :
    UniformlyEncardCond.OfEquivEquivCond p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenAux hL ih ha
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem sumMembership_4 (hL : UniformlyEncardCond.PrimeCharPCond_2) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, UniformlyEncardCond.OfEquivEquivCond p K n x c (f i)) : UniformlyEncardCond.OfEquivEquivCond p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12 (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact arithmeticFixedDegree hL (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem cardMembership_2 (hL : UniformlyEncardCond.PrimeCharPCond_2) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, UniformlyEncardCond.OfEquivEquivCond p K n x c (f i)) :
        UniformlyEncardCond.OfEquivEquivCond p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_27 hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine gcongrAux_2 hL (lenAux hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem evalCastRingHom_6 (hL : UniformlyEncardCond.PrimeCharPCond_2) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (hvAux : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    UniformlyEncardCond.OfEquivEquivCond p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine sumMembership_4 hL _ _ fun d hd => ?_
  have hprodA : ∀ s : Finset α,
      UniformlyEncardCond.OfEquivEquivCond p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using wittVector_27 hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact gcongrAux_2 hL (lenAux hL (wittVectorSucc hL (hvAux i) (d i)) ih) (le_of_eq (by ring))
  have hdegAux : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine gcongrAux_2 hL (lenAux hL (wittVector_27 hL 0 (f.coeff d)) (hprodA d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T hdegAux
/-- 由hL推出OfEquivEquivCond。 -/
theorem elimGt_23 (hL : UniformlyEncardCond.PrimeCharPCond_2) {α β : Type} (c : α → WittVector p S)
    (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n x T (c i)) (hz : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) :
        UniformlyEncardCond.OfEquivEquivCond p K n x ((g * T : ℕ) : ℝ) (derivationAux_2 c z f) :=
  evalCastRingHom_6 hL (Sum.elim c z) (fun i => by
      cases i with | inl i => exact hc i | inr i => exact hz i) f hf
omit [Fact p.Prime] [CharP K p] in
/-- 由h0推出属于submodAux_17。 -/
theorem coeffMemPow_2 (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : UniformlyEncardCond.OfEquivEquivCond p K n x c a) :
    a.coeff 0 ∈ UniformlyEncardCond.submodAux_17 p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0
omit [CharP K p] in
/-- 借助单调性证明属于submodAux_17。 -/
theorem evalAdj {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ v, f v ∈ UniformlyEncardCond.submodAux_17 p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) :
        aeval f P ∈ UniformlyEncardCond.submodAux_17 p K n x (D * q) := by
  refine UniformlyEncardCond.mvPolyMemSubmod p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr
end Laws
/-- 化简后证明系数恒等式。 -/
theorem derivationEqEval {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R]
    (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (derivationAux_2 c z f).coeff 0 = derivationAux_2 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (derivationAux_2 c z) =
      derivationAux_2 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [derivationAux_2]) fun i => by cases i <;> simp [derivationAux_2]
  exact DFunLike.congr_fun h f
/-- 由整数约束推出乘积的上界。 -/
theorem powBoundAux_140 {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤
        (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have hgT : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), hgT.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega)
        (Nat.add_le_add (hgT.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _
        (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)
end IsUnitOfDvdOneLawsTheory
variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ]
open IsUnitOfDvdOneLawsTheory in
/-- 逐点验证WittVector。 -/
theorem wittVector_59 (hL : UniformlyEncardCond.PrimeCharPCond_2) (𝒜 : MvPLenD γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, XEqGetCond (𝒜.val6 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.CardAbs g)
    (hb : ∀ j, BddDegA g (den j) ∧ BddDegA g (cof j) ∧ ∀ l, BddDegA g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVectorSubfieldCarrier p) (c : γ → WittVectorSubfieldCarrier p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (PFC p) S] [CharP S p]
    (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : mvPolyWittVector p (PFC p) X
        (specialize c' (∏ j, rename (algebraMapEq_9 j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (PFC p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (AuxiliaryModularForms u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ derivationAux_2 cS t 𝒜.D * AuxiliaryModularForms = 1 ∧
      u * (WittVector.map (algebraMap (PFC p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (((g + 2) ^ 8 : ℕ) : ℝ) AuxiliaryModularForms ∧
          UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (derivationAux_2 cS t 𝒜.D) ∧
      (∀ j f, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (derivationAux_2 cS t (𝒜.β j f))) ∧
      (∀ j f i, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (derivationAux_2 cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (derivationAux_2 cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with circleMapAux_6
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with maxAux_117
  obtain ⟨hWittVectorAlgebraMap, hByEq_74⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o =
      WittVector.map (algebraMap (PFC p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨wittVectorInl, hEvalAddMonoidHomEq⟩ : ∃ f : μ → LeadInlCarrier ι φ → WittVector p S, ∀ j w, f j w =
      X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, wittVectorInl j (.inl none) = X (.inl none) := fun j => by rw [hEvalAddMonoidHomEq]; rfl
  have hxs : ∀ j l, wittVectorInl j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [hEvalAddMonoidHomEq]; rfl
  have hcSImpl : ∀ a, hWittVectorAlgebraMap (some a) = hWittVectorAlgebraMap none * cS a := fun a => by rw [hByEq_74, hByEq_74, hc a, map_mul]
  have hprodA : (∏ j, derivationAux_2 hWittVectorAlgebraMap (wittVectorInl j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [Arithmetic.V.DegreeOneTransfer.DenCofCond.derivationEq_4, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [derivationAux_2, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [hByEq_74, hEvalAddMonoidHomEq, algebraMapEq_9]
  obtain ⟨zMod_273, univErase_22⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, derivationAux_2 hWittVectorAlgebraMap (wittVectorInl j') (den j') := ⟨_, fun _ => rfl⟩
  have hDenEqOne : ∀ j, derivationAux_2 hWittVectorAlgebraMap (wittVectorInl j) (den j) * zMod_273 j = 1 := fun j => by
    rw [univErase_22]
    refine Eq.trans ?_ hprodA
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (derivationAux_2 hWittVectorAlgebraMap (wittVectorInl j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (hDenEqOne j).symm⟩
  obtain ⟨j0A⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP j0A) (WittVector p S) hWittVectorAlgebraMap (wittVectorInl j0A)).1 (hdu j0A)
  rw [hx0] at hxu
  obtain ⟨ixA, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, adicAbvAddLeMax_2⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * ixA :=
      ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by
    rw [adicAbvAddLeMax_2, mul_left_comm, hix, mul_one]
  have oneLeExpExp : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j,
      evalDerivation c t 0 (𝒜.val6 j).W = 0 := by
    intros; simp [MvPLenD.val6, evalDerivation]
  have hSpaceHchart_2 : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : LeadInlCarrier ι φ → R)
      (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (derivationAux_2 c' x (den j)) → IsUnit (derivationAux_2 c t 𝒜.D) ∧ ∀ f,
          IsUnit (derivationAux_2 c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (oneLeExpExp R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [MvPLenD.val6, evalDerivation] using h1.2.2.2.1 f
  have hxj : ∀ j l, wittVectorInl j (.inl (some l)) = wittVectorInl j (.inl none) * t l := fun j l => by
    rw [hxs, hx0]; exact ht l
  have hValEqOne : IsUnit (derivationAux_2 cS t 𝒜.D) := (hSpaceHchart_2 j0A _ hWittVectorAlgebraMap cS (wittVectorInl j0A) t hcSImpl (hxj j0A) (hdu j0A)).1
  obtain ⟨AuxiliaryModularForms, hWittVecGt⟩ := hValEqOne.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (hWittVectorAlgebraMap none).coeff 0 = 0
    rw [hByEq_74, WittVector.map_coeff, h0, map_zero]
  obtain ⟨isIntegrallyMvP, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have hWittVectorEqMapMul : hWittVectorAlgebraMap none * WittVector.map (algebraMap (PFC p) S) isIntegrallyMvP = 1 := by
    rw [hByEq_74, ← map_mul, hic, map_one]
  have hBallMembership_5 : ∀ v, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) (X v) := fun v => castOne hL (some v)
  have hESImpl : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) E := castOne hL none
  have hSubfieldEq_20 : ∀ j, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (B : ℝ) (zMod_273 j) := fun j => by
    rw [univErase_22]
    have hf : ∀ j' ∈ Finset.univ.erase j,
        UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((g * 1 : ℕ) : ℝ) (derivationAux_2 hWittVectorAlgebraMap (wittVectorInl j') (den j')) :=
      fun j' _ => elimGt_23 hL hWittVectorAlgebraMap (wittVectorInl j') (fun o => by rw [hByEq_74]; exact wittVectorAlgebraMap _ 1)
        (fun w => by rw [hEvalAddMonoidHomEq]; exact hBallMembership_5 _) (den j') (hb j').1.1
    refine gcongrAux_2 hL (lenAux hL hESImpl (cardMembership_2 hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), BddDegA g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : LeadInlCarrier ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (derivationAux_2 c' x (den j)) → IsUnit (derivationAux_2 c t P)) →
      ixA.coeff 0 ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (derivationAux_2 cS t P).coeff 0 * b = 1 := by
    intro j P hPb hAsIdealIff
    obtain ⟨v, w, m, hvAux, hw, hm, hS⟩ := derivationEqInl_2 (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) hAsIdealIff (fun o => (c' o).coeff 0)
          (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨sm41, hxb⟩ : ∃ f : LeadInlCarrier ι φ → S, ∀ w, f w = (wittVectorInl j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : derivationAux_2 (fun o => algebraMap (PFC p) S ((c' o).coeff 0)) sm41 (den j) *
        (zMod_273 j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (hDenEqOne j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, derivationEqEval] at h1
      have hCoeffEqPosOfNeZero : (fun i => (hWittVectorAlgebraMap i).coeff 0) = fun o => algebraMap (PFC p) S ((c' o).coeff 0) :=
        funext fun o => by rw [hByEq_74, WittVector.map_coeff]
      have hAbvEq_2 : (fun i => (wittVectorInl j i).coeff 0) = sm41 := funext fun w => (hxb w).symm
      rw [hCoeffEqPosOfNeZero, hAbvEq_2] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S sm41 ((zMod_273 j).coeff 0) hden
    have hSubmodEq_67 : sm41 (.inl none) * ixA.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : ixA.coeff 0 = aeval sm41 v * (zMod_273 j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (hSubmodEq_67.trans h0.symm)
    have hSubmodEq_73 : ∀ w, sm41 w ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, hEvalAddMonoidHomEq]; exact coeffMemPow_2 hn (hBallMembership_5 _)
    have hq1Aux : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have triMapIntCastEq : (zMod_273 j).coeff 0 ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y ((B : ℝ) * q) :=
        coeffMemPow_2 hn (hSubfieldEq_20 j)
    have hvSImpl := evalAdj sm41 hq1Aux hSubmodEq_73 v hvAux
    constructor
    · rw [heq]
      refine UniformlyEncardCond.monotoneAux_3 p (PFC p) n y (le_of_eq ?_)
          (UniformlyEncardCond.mulMemAdd p (PFC p) n y hvSImpl triMapIntCastEq)
      push_cast; ring
    · refine ⟨aeval sm41 w * (zMod_273 j).coeff 0 ^ m, ?_, ?_⟩
      · have hwS := evalAdj sm41 hq1Aux hSubmodEq_73 w hw
        have hem := UniformlyEncardCond.powMemMul p (PFC p) n y triMapIntCastEq m
        refine UniformlyEncardCond.monotoneAux_3 p (PFC p) n y ?_ (UniformlyEncardCond.mulMemAdd p (PFC p) n y hwS hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have hQExpansionEq : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' hQExpansionEq
        push_cast at this ⊢
        nlinarith
      · have ht0Aux : (fun l => (t l).coeff 0) = fun l =>
            sm41 (.inl (some l)) * (aeval sm41 v * (zMod_273 j).coeff 0) := by
          funext l
          rw [adicAbvAddLeMax_2, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have hAlgebraMapDistinct_3 : (fun i => (cS i).coeff 0) = fun a => algebraMap (PFC p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [derivationEqEval, ht0Aux, hAlgebraMapDistinct_3]
        exact h1
  obtain ⟨hKeyHsize_2, -⟩ := key j0A 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (hSpaceHchart_2 j0A R c' c x t hc hx h).1
  have hSubfieldEq_22 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) ixA :=
    subsingletonOrNontrivial_3 hL y (c := 1) (c₀ := g + B) (hBallMembership_5 (.inl none))
        (by rw [mul_div_assoc]; exact hKeyHsize_2) hix
  have htS : ∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [adicAbvAddLeMax_2]; exact lenAux hL (hBallMembership_5 _) hSubfieldEq_22
  have hAevalEqAlgebraMap_3 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (derivationAux_2 cS t P) :=
          fun P hP =>
    elimGt_23 hL cS t (fun a => wittVectorAlgebraMap (c a) _) htS P hP
  obtain ⟨-, derivOfComplex, algebraMapAux_157, hKeyHsize⟩ := key j0A 𝒜.D hsize.1 fun R _ c' c x t hc hx h =>
      (hSpaceHchart_2 j0A R c' c x t hc hx h).1
  have hCoeffEq_43 : AuxiliaryModularForms.coeff 0 = derivOfComplex := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hWittVecGt
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hKeyHsize) (h2.trans hKeyHsize.symm)
  have hPowEq_299 := subsingletonOrNontrivial_3 hL y (c := g * (1 + n * (1 + (g + B))))
      (c₀ := (g + 2) ^ 3 * (1 + B))
    (hAevalEqAlgebraMap_3 𝒜.D hsize.1.1) (by rw [mul_div_assoc, hCoeffEq_43]; exact algebraMapAux_157) hWittVecGt
  have hbnd := powBoundAux_140 hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [circleMapAux_6, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, AuxiliaryModularForms, (WittVector.map (algebraMap (PFC p) S) isIntegrallyMvP * ixA) ^ g, ht, hWittVecGt, ?_, fun l => ?_,
      ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (PFC p) S) isIntegrallyMvP * ixA * (hWittVectorAlgebraMap none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (PFC p) S) isIntegrallyMvP * ixA * (hWittVectorAlgebraMap none * X (.inl none)) =
        (hWittVectorAlgebraMap none * WittVector.map (algebraMap (PFC p) S) isIntegrallyMvP) * (X (.inl none) * ixA) by
          ring, hWittVectorEqMapMul, hix, one_mul]
    rw [← mul_pow, ← hByEq_74, h3, one_pow]
  · exact gcongrAux_2 hL (htS l) hbnd.1
  · exact gcongrAux_2 hL hPowEq_299 hbnd.2.2.1
  · refine gcongrAux_2 hL (wittVectorSucc hL (lenAux hL (wittVectorAlgebraMap isIntegrallyMvP 0) hSubfieldEq_22) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans hbnd.2.1
  · exact gcongrAux_2 hL (hAevalEqAlgebraMap_3 𝒜.D hsize.1.1) hbnd.2.1
  · exact gcongrAux_2 hL (hAevalEqAlgebraMap_3 _ (hsize.2.2.1 j f).1) hbnd.2.1
  · exact gcongrAux_2 hL (hAevalEqAlgebraMap_3 _ (hsize.2.1 j f i).1) hbnd.2.1
  · obtain ⟨-, b, hbSAux, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (hSpaceHchart_2 j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine UniformlyEncardCond.monotoneAux_3 p (PFC p) n y ?_ (UniformlyEncardCond.powMemMul p (PFC p) n y hbSAux (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 hbnd.2.2.2
end Arithmetic.FixedDegree
end
end

/- P.M04846 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
namespace RelativeFormEffectiveFormCond_2
variable {p : ℕ} {K : Type} [Field K]
/-- 改写后证明ev恒等式。 -/
theorem aevalEq_11 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : Pt p ι S) (Q : psIdl K dep) :
    ev K dep (Pt.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [Pt.map, WittVector.map_coeff]
/-- 逐点验证ev恒等式。 -/
theorem evalId5L {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2
/-- 逐点验证WittVector.truncate恒等式。 -/
theorem wittVectorEq_87 [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : Pt p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (mvPolyWittVector p K z P) = WittVector.truncate n (mvPolyWittVector p K z' P) := by
  unfold mvPolyWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEqSubfield [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : Pt p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (mvPolyWittVector p K z P) = mvPolyWittVector p K (Pt.map f.toRingHom z) P := by
  unfold mvPolyWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl
/-- 由aeval_X推出ev恒等式。 -/
theorem depEqCoeff {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S) (v : inrE dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
/-- 用外延性验证WittVector.truncate恒等式。 -/
theorem wittVecE2 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : Pt p ι S) (l : ι) :
    WittVector.truncate n
        (Pt.map (ev K (fun _ : ι => n) z).toRingHom (aevalId p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, Pt.map, WittVector.map_coeff, aevalId, WittVector.coeff_mk, j.2,
    dite_true]
  exact depEqCoeff _ z _
section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))
/-- 逐点定义aevalEqDen。 -/
def aevalEqDen : MatCoeffCarrier K n α := (mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0
/-- 由Localization.Away构造该量。 -/
abbrev LocalizationAwayCarrier_4 : Type := Localization.Away (aevalEqDen p K n den)
/-- 逐点定义denAux_2。 -/
def denAux_2 : Pt p α (LocalizationAwayCarrier_4 p K n den) :=
  Pt.map (IsScalarTower.toAlgHom K (MatCoeffCarrier K n α) (LocalizationAwayCarrier_4 p K n den)).toRingHom
    (aevalId p (fun _ : α => n) K)
/-- 改写后证明系数恒等式。 -/
theorem denEqAlgebraMap :
    (mvPolyWittVector p K (denAux_2 p K n den) den).coeff 0 =
      algebraMap _ (LocalizationAwayCarrier_4 p K n den) (aevalEqDen p K n den) := by
  rw [denAux_2, ← wittVectorEqSubfield, WittVector.map_coeff]
  rfl
/-- 由WittVector.mkUnit构造wittVectorDen。 -/
def wittVectorDen [CharP (LocalizationAwayCarrier_4 p K n den) p] : (WittVector p (LocalizationAwayCarrier_4 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (aevalEqDen p K n den)).unit)
    (A := mvPolyWittVector p K (denAux_2 p K n den) den) (by
      rw [denEqAlgebraMap, IsUnit.unit_spec])
/-- 逐点定义denAux。 -/
def denAux [CharP (LocalizationAwayCarrier_4 p K n den) p] : Pt p (α ⊕ β) (LocalizationAwayCarrier_4 p K n den) :=
  Sum.elim (denAux_2 p K n den) fun l =>
    ↑(wittVectorDen p K n den)⁻¹ * mvPolyWittVector p K (denAux_2 p K n den) (num l)
/-- 改写后证明ev恒等式。 -/
theorem denEq_12 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S) :
    ev K (fun _ : α => n) x (aevalEqDen p K n den) = (mvPolyWittVector p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (wittVectorEq_87 n _ x (wittVecE2 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← wittVectorEqSubfield, WittVector.map_coeff]
  rfl
/-- 逐点定义denAux_6。 -/
def denAux_6 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S)
    (h : IsUnit ((mvPolyWittVector p K x den).coeff 0)) : LocalizationAwayCarrier_4 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (aevalEqDen p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, denEq_12 p K n den hn]
    exact h.pow k)
/-- 改写后证明denAux_6恒等式。 -/
theorem denEq_10 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S)
    (h : IsUnit ((mvPolyWittVector p K x den).coeff 0)) (r : MatCoeffCarrier K n α) :
    denAux_6 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [denAux_6, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl
/-- 用外延性验证ev恒等式。 -/
theorem denEq_7 [CharP (LocalizationAwayCarrier_4 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : Pt p (α ⊕ β) S) (h : IsUnit ((mvPolyWittVector p K (x ∘ .inl) den).coeff 0))
    (hEval6 : ∀ l, mvPolyWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ .inl) (num l))
    (A : MatCoeffCarrier K n (α ⊕ β)) :
    ev K _ x A = denAux_6 p K n den hn (x ∘ .inl) h (ev K _ (denAux p K n den num) A) := by
  set ψ := denAux_6 p K n den hn (x ∘ .inl) h
  have transcendentalAlgebraMap_9 : ∀ a, WittVector.truncate n (Pt.map ψ.toRingHom (denAux_2 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : Pt.map ψ.toRingHom (denAux_2 p K n den) a =
        Pt.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (aevalId p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [Pt.map, denAux_2, WittVector.map_coeff]
      exact denEq_10 p K n den hn _ h _
    rw [e, wittVecE2]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (mvPolyWittVector p K (denAux_2 p K n den) P)) =
      WittVector.truncate n (mvPolyWittVector p K (x ∘ .inl) P) := fun P => by
    rw [wittVectorEqSubfield]
    exact wittVectorEq_87 n _ _ transcendentalAlgebraMap_9 P
  have key : ∀ l, WittVector.truncate n (Pt.map ψ.toRingHom (denAux p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact transcendentalAlgebraMap_9 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(wittVectorDen p K n den)⁻¹) *
          WittVector.truncate n (mvPolyWittVector p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(wittVectorDen p K n den) : WittVector p (LocalizationAwayCarrier_4 p K n den)) =
            mvPolyWittVector p K (denAux_2 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : Pt.map ψ.toRingHom (denAux p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(wittVectorDen p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (mvPolyWittVector p K (denAux_2 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← hEval6 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← aevalEq_11, evalId5L n x (Pt.map ψ.toRingHom (denAux p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm
end Universal
/-- 改写后证明PrimeCharPCond_27。 -/
theorem polynomialDegreeModByMonicLt : PrimeCharPCond_27 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 hEval6 hA
  have hu : IsUnit ((mvPolyWittVector p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (LocalizationAwayCarrier_4 p K n den) :=
    (denAux_6 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (LocalizationAwayCarrier_4 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have hzeroA : ev K _ (denAux p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (aevalEqDen p K n den))
      (ev K _ (denAux p K n den num) A)
    have h1 := congrArg (denAux_6 p K n den hn _ hu) hrm
    rw [map_mul, ← denEq_7 p K n den num hn x hu hEval6 A, hA, zero_mul, denEq_10] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h0Aux hSysEq
  rw [denEq_7 p K n den num hn x' (isUnit_iff_ne_zero.mpr h0Aux) hSysEq A, hzeroA, map_zero]
end RelativeFormEffectiveFormCond_2
open RelativeFormEffectiveFormCond_2 in
/-- 验证该结论。 -/
theorem truncateAux_2 : RelativeFormEffectiveFormCond_2 := fun _ => polynomialDegreeModByMonicLt
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
/-- 逐点验证ev恒等式。 -/
private theorem denInlGt_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : Pt p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (aevalEqInl p K n (β := β) den) =
      (mvPolyWittVector p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [aevalEqInl, map_pow]
  congr 1
  have key : ∀ W : WittVector p (MatCoeffCarrier K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (MatCoeffCarrier K n (α ⊕ β)))) (fun a => aevalId p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, aevalId, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _
/-- 用归纳法证明该结论。 -/
theorem specEqLen : RelativeFormEffectiveFormCond := by
  intro hGGIndepHspanHsize monotoneWittVector specIdentity N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ hkill_4 x hx hkill
  by_cases h0 : aevalEqInl p (PFC p) n (β := β) den = 0
  · have h := congrArg (ev (PFC p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [denInlGt_2 hn, map_zero] at h
    have hw : mvPolyWittVector p (PFC p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [mvPolyWittVector, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, hpullImpl, honeA, hdegAux, hvan⟩ :=
    (hGGIndepHspanHsize p (PFC p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : RelativeFormEffectiveFormCond.Data p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, nStrictBound := hn, range9 := hc, hPowBound_30 := hk',
      hDenLeN := hden, num_le := hnum, hTotalDegreeLeN := hρ, hValueNonneg_11 := hτ, hSubfieldNeZero := h0, T := T,
      topLeMapMatrix := hpullImpl, T_one := by rw [honeA, mul_one],
      natDegreeLeAdd := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using hdegAux ω t₀ δ A ht₀ hω hA,
      submodDepSubfield := fun b A hb hA hV => by simpa [maxIdealId, sm15] using hvan b A hb hA hV,
      primeCharP_2 := (hGGIndepHspanHsize p (PFC p) n).2.2.2.1, monotoneWittVector := monotoneWittVector, specIdentity := specIdentity }
  obtain ⟨𝒞, h𝒞⟩ := D.existsSubmodSubfield hkill_4
  have lenAux_12 : ∀ a ≤ D.len, D.ContainsSpecialLinearNumField 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.powZeroPowOne 𝒞 h𝒞
    | succ a ih => exact fun ha => D.algebEqHQ 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.evalEqZero_46 𝒞 h𝒞 (lenAux_12 _ le_rfl) x hx hkill
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA)
open APF.ResGeo (PFC)
open Fintype (card)
open Arithmetic.AllDegreesForm
namespace TaylorExpansionEffectiveForm
variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}
/-- 由2推出乘积的上界。 -/
private theorem mulLeAdd_11 (hL : UniformlyEncardCond.PrimeCharPCond_2) (x : η → WittVector p S) (a b : ℝ) :
    UniformlyEncardCond.submodAux_17 p K n x a * UniformlyEncardCond.submodAux_17 p K n x b ≤ UniformlyEncardCond.submodAux_17 p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz
/-- 化简后证明乘积的上界。 -/
private theorem mLeMul (hL : UniformlyEncardCond.PrimeCharPCond_2) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * UniformlyEncardCond.submodAux_17 p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)
omit [CharP K p] in
/-- 由map_mono推出submodAux_57的上界。 -/
private theorem submodMapMonoLe_2 {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    submodAux_57 p K n k r ≤ submodAux_57 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans (by exact_mod_cast h))
/-- 由线性关系推出幂的上界。 -/
private theorem powBoundAux_516 {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith
end TaylorExpansionEffectiveForm
open TaylorExpansionEffectiveForm in
/-- 逐点验证该结论。 -/
theorem lenDen : TaylorExpansionEffectiveForm := by
  intro hL relativeFormAvoidsCenters γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g evalEqZero_3 den cof num ρ' hn hP hg hsize hb hLamBd4 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
  obtain ⟨t, AuxiliaryModularForms, u, hX, hWittVecGt, hu, ht, hCof, hus, hDs, hSStrictBound, -, hSubfieldMembership⟩ :=
    wittVector_59 hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, hstepA, hlast⟩ := hchain S t AuxiliaryModularForms hWittVecGt
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (PFC p) S) (c a)
  let J := UniformlyEncardCond.submodAux_17 p (PFC p) n y
  let subfieldElim_3 := UniformlyEncardCond.submodAux_17 p (PFC p) n (fun o : Option ι => o.elim AuxiliaryModularForms t) k
  let subfieldDerivation := submodAux_57 p (PFC p) n k fun i => derivationAux_2 cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (PFC p) n _ S y
  have hKLeG : k ≤ g := by omega
  have hKBound_7 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := powBoundAux_516 hKLeG
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans hKBound_7)
  have hLeAddRightEq : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans hKBound_7)
  have hO : subfieldElim_3 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim AuxiliaryModularForms t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [hCof, ht _]
    simpa using this
  have hρ : ∀ i, derivationAux_2 cS t (𝒜.ρ i) = mvPolyWittVector p (PFC p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [DegreeOneTransfer.DenCofCond.derivationEq_4, hLamBd4 (WittVector p S)
      (fun a => WittVector.map (algebraMap (PFC p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-derivationAux_2 cS t (𝒜.ρ i)) * hu
  have hR : subfieldDerivation ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => submodAux_57 p (PFC p) n k r) (funext hρ)).le.trans
      ((mulLeAdd_10 hL _ _ u hus k).trans (mul_le_mul' (submodMapMonoLe_2 _ (hKLeG.trans hLeAddRightEq)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (PFC p) S, (C ⊔ subfieldDerivation) * subfieldElim_3 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ subfieldDerivation) * subfieldElim_3
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((mLeMul hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (mulLeAdd_11 hL _ _ _)
  have hprev : ∀ C : Submodule (PFC p) S,
      (C ⊔ subfieldDerivation) * subfieldElim_3 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((mulLeAdd_11 hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans hKBound_7
  refine ⟨𝒞, h0, fun a ha => ⟨(hstepA a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, hPMemSubmodDep, coneAux_46, aevalCoeff_5, hqPImpl, hPR⟩ := pMemSubmodDep_4 relativeFormAvoidsCenters 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' hKBound_7 S x E hE hnum t AuxiliaryModularForms hX hWittVecGt hDs hSubfieldMembership (evalEqZero_3 a) q
      ((𝒞 a ⊔ subfieldDerivation) * subfieldElim_3) fun f => (hstepA a ha).2 f hq
    exact ⟨P, R, hPMemSubmodDep, coneAux_46, aevalCoeff_5, sup_le_sup_left (hprev _) _ hqPImpl, hprev _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA
end Arithmetic.FixedDegree
end
end

/- P.M88864 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht)
open Fintype (card)
namespace CardCondLenCondCond_5
variable {F : Type} [Field F]
/-- 由线性关系推出幂的上界。 -/
theorem powIffLog (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (x * u ^ (-k)) ≤ 1 ↔ k * -Real.log (v u) ≤ -Real.log (v x) := by
  have hxp : 0 < v x := v.pos hx
  have hupAux : 0 < v u := v.pos hu
  have hpos : 0 < v (x * u ^ (-k)) := by rw [map_mul, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_mul, map_zpow₀, Real.log_mul hxp.ne' (zpow_pos hupAux _).ne',
    Real.log_zpow]
  push_cast
  constructor <;> intro h <;> linarith
/-- 由线性关系推出幂的上界。 -/
theorem powIffLog_2 (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (u ^ k / x) ≤ 1 ↔ -Real.log (v x) ≤ k * -Real.log (v u) := by
  have hxp : 0 < v x := v.pos hx
  have hupAux : 0 < v u := v.pos hu
  have hpos : 0 < v (u ^ k / x) := by rw [map_div₀, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_div₀, map_zpow₀, Real.log_div (zpow_pos hupAux _).ne' hxp.ne',
    Real.log_zpow]
  constructor <;> intro h <;> linarith
/-- 由线性关系推出商的上界。 -/
theorem natAbsLeAdd_3 {a t : ℝ} {W : ℕ} (ht : 0 < t) (ha : |a| ≤ W * t) :
    (⌊a / t⌋).natAbs ≤ W ∧ (⌊a / t⌋ : ℝ) * t ≤ a ∧ a ≤ ((⌊a / t⌋ + 1 : ℤ) : ℝ) * t := by
  have hq : |a / t| ≤ W := by rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact ha
  have h1 := Int.floor_le (a / t)
  have h2 := Int.lt_floor_add_one (a / t)
  have hlo : -(W : ℝ) ≤ a / t := (abs_le.1 hq).1
  have hhi : a / t ≤ W := (abs_le.1 hq).2
  refine ⟨?_, ?_, ?_⟩
  · have e1 : -(W : ℤ) ≤ ⌊a / t⌋ := Int.le_floor.2 (by push_cast; linarith)
    have e2 : ⌊a / t⌋ ≤ (W : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
    omega
  · have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  · have := mul_le_mul_of_nonneg_right h2.le ht.le
    rw [div_mul_cancel₀ _ ht.ne'] at this
    push_cast
    linarith
/-- 由线性关系推出对数恒等式。 -/
theorem infinitePlaceEqHeight_3 [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * |Real.log (w x)| + ∑ᶠ w :
        FinitePlace F, |Real.log (w x)| =
      2 * Height.logHeight₁ x := by
  have hsupp : ∀ y : F, y ≠ 0 → (Function.support fun w : FinitePlace F =>
      Real.posLog (w y)).Finite := by
    intro y hy
    refine (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.posLog_one]
  have hinv : ∀ w : FinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  have hinv' : ∀ w : InfinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  simp_rw [Real.abs_log_eq_posLog_add_posLog_inv, hinv, hinv']
  rw [finsum_add_distrib (hsupp x hx) (hsupp _ (inv_ne_zero hx))]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 := NumberField.logHeight₁_eq x
  have e2 := NumberField.logHeight₁_eq x⁻¹
  rw [Height.logHeight₁_inv] at e2
  linarith
/-- 用反证法证明两项为一。 -/
theorem oneEq_140 [NumberField F] (w : FinitePlace F) {W : ℕ}
    (hw : w (primorial W : F) = 1) {e : ℤ}
    (he : e ≠ 0) (hW : e.natAbs ≤ W) : w (e : F) = 1 := by
  have habs : w (e : F) = w (e.natAbs : F) := by
    rcases Int.natAbs_eq e with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [habs]
  by_contra hNeA
  have hlt : w (e.natAbs : F) < 1 := lt_of_le_of_ne (NumFieldFinitePlaceCond_13.oneBound_61 w _) hNeA
  obtain ⟨q, hq, hNatDegreeStrictBound, hValEqBy_19⟩ := NumFieldFinitePlaceCond_13.primeLtOne w (Int.natAbs_ne_zero.2 he) hlt
  have hqW : q ≤ W := (Nat.le_of_dvd (Int.natAbs_pos.2 he) hNatDegreeStrictBound).trans hW
  obtain ⟨c, hc⟩ := (hq.dvd_primorial_iff).2 hqW
  have h1 : w (primorial W : F) = w (q : F) * w (c : F) := by
    rw [hc]; push_cast; exact map_mul w _ _
  have h2 := NumFieldFinitePlaceCond_13.oneBound_61 w c
  have h3 : 0 ≤ w (q : F) := by positivity
  nlinarith
/-- 改写后证明所需的e存在。 -/
theorem heightOneSpectrumEqFilter {ι : Type} (v : AbsoluteValue F ℝ) {x : ι → F} (hx : ∀ l, x l ≠ 0) {u : F}
    (hu : u ≠ 0)
    {W : ℕ} (ht : 0 < -Real.log (v u)) (hW : ∀ l, |Real.log (v (x l))| ≤ W * -Real.log (v u)) :
    ∃ e : ι → ℤ, (∀ l, (e l).natAbs ≤ W) ∧ ∀ l, v (x l * u ^ (-e l)) ≤ 1 ∧
        v (u ^ (e l + 1) / x l) ≤ 1 := by
  refine ⟨fun l => ⌊-Real.log (v (x l)) / -Real.log (v u)⌋, fun l => ?_, fun l => ?_⟩
  · exact (natAbsLeAdd_3 ht (by rw [abs_neg]; exact hW l)).1
  · obtain ⟨-, h1, h2⟩ := natAbsLeAdd_3 (a := -Real.log (v (x l))) ht (by rw [abs_neg]; exact hW l)
    exact ⟨(powIffLog v (hx l) hu _).2 h1, (powIffLog_2 v (hx l) hu _).2 h2⟩
/-- 由多项式不等式推出赋值的上界。 -/
theorem cardBound_210 {ι : Type} [Fintype ι] {κ : DepTauDep ι} {W : ℕ} (D : ℕ) (hL : κ.ShiftCond W)
    (hk : κ.kind = 2) : (κ.valuationEqOne_2 D W : ℝ) ≤ (card ι + 1) * W := by
  have hs : ∑ l, (κ.e l).natAbs ≤ card ι * W := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ W fun l _ => hL.1 l
  have hp : κ.valuationEqOne_2 D W = W + ∑ l, (κ.e l).natAbs := by simp [DepTauDep.valuationEqOne_2, hk]
  have : κ.valuationEqOne_2 D W ≤ (card ι + 1) * W := by rw [hp]; nlinarith
  exact_mod_cast this
/-- 清分母后证明所需的κ存在。 -/
theorem realEqKind {ι : Type} [Fintype ι] [Nonempty ι] [NumberField F]
    (w : InfinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (hW : 0 < W) (D : ℕ)
    (hlo : (∑ l, |Real.log (w (x l))|) / W + 1 ≤ -Real.log (w u))
    (hhi : -Real.log (w u) ≤ (∑ l, |Real.log (w (x l))|) / W + 3) :
    ∃ κ : DepTauDep ι, κ.ShiftCond W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.valuationEqOne_2 D W : ℝ) * -Real.log (w u) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq0Aux : 0 ≤ (∑ l, |Real.log (w (x l))|) / W := div_nonneg hs0 hW'.le
  have ht : 0 < -Real.log (w u) := by linarith
  have hsWImpl : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u) := by
    rw [mul_comm, ← div_le_iff₀ hW']
    linarith
  obtain ⟨e, he, htRank⟩ := heightOneSpectrumEqFilter w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hsWImpl
  let κ : DepTauDep ι := ⟨2, true, e, Classical.arbitrary ι⟩
  have hL : κ.ShiftCond W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, htRank, ?_⟩
  have hp := cardBound_210 D hL rfl
  calc (κ.valuationEqOne_2 D W : ℝ) * -Real.log (w u) ≤
        ((card ι + 1) * W) * ((∑ l, |Real.log (w (x l))|) / W + 3) :=
        mul_le_mul hp hhi ht.le (by positivity)
    _ = _ := by field_simp
/-- 由neg_nonneg.2推出对数非负。 -/
theorem logNonneg_63 [NumberField F] (w : FinitePlace F) (W : ℕ) :
    0 ≤ -Real.log (w (primorial W : F)) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (NumFieldFinitePlaceCond_13.oneBound_61 w _))
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeMax_2 [NumberField F] (w : FinitePlace F) {W : ℕ} (hw : w (primorial W : F) ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (primorial W : F)) := by
  have h0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_ne_zero W)
  have hlt : w (primorial W : F) < 1 := lt_of_le_of_ne (NumFieldFinitePlaceCond_13.oneBound_61 w _) hw
  have h1 := NumFieldFinitePlaceCond_13.oneLeHahnSeries w h0 hlt
  have h2 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) > 0 :=
      Real.log_pos (NumFieldFinitePlaceCond_13.idealStrictBound w)
  have h1Impl : (1 : ℝ) ≤ order w (primorial W : F) := by exact_mod_cast h1
  rw [NumFieldFinitePlaceCond_13.logEqOrder w h0]
  nlinarith
/-- 分情形证明所需的κ存在。 -/
theorem orderEqLog {ι : Type} [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ)
    (hwu : w u = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (hn0Aux : ∑ l, |Real.log (w (x l))| ≠ 0)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : DepTauDep ι, κ.ShiftCond W ∧ κ.real = false ∧ κ.kind ≠ 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.valuationEqOne_2 D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        2 * ∑ l, |Real.log (w (x l))| + W * -Real.log (w (primorial W : F)) := by
  set L := Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) with hL
  have hL0Aux : 0 < L := Real.log_pos (NumFieldFinitePlaceCond_13.idealStrictBound w)
  have ht : -Real.log (w u) = L := by rw [hwu, Real.log_inv, neg_neg]
  have onePosFinrank : order w u = 1 := by
    have h := NumFieldFinitePlaceCond_13.logEqOrder w hu
    rw [ht] at h
    have : (order w u : ℝ) = 1 := by
      have := mul_right_cancel₀ hL0Aux.ne' (h.symm.trans (one_mul L).symm)
      exact this
    exact_mod_cast this
  set e : ι → ℤ := fun l => order w (x l) with he
  have ha : ∀ l, -Real.log (w (x l)) = e l * L := fun l => NumFieldFinitePlaceCond_13.logEqOrder w (hx l)
  have habs : ∀ l, |Real.log (w (x l))| = (e l).natAbs * L := by
    intro l
    rw [← abs_neg, ha l, abs_mul, abs_of_pos hL0Aux, Nat.cast_natAbs, Int.cast_abs]
  have hsum : ∑ l, |Real.log (w (x l))| = (∑ l, (e l).natAbs : ℕ) * L := by
    rw [Finset.sum_congr rfl fun l _ => habs l, ← Finset.sum_mul]
    push_cast
    rfl
  have hsn : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have heW : ∀ l, (e l).natAbs ≤ W := by
    intro l
    have h1 : |Real.log (w (x l))| ≤ W * L :=
      (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans hn
    rw [habs l] at h1
    have : ((e l).natAbs : ℝ) ≤ W := le_of_mul_le_mul_right h1 hL0Aux
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn0Aux
    refine ⟨i, fun h0 => hi ?_⟩
    rw [habs i, h0]
    simp
  have hcondImpl : ∀ (δ : ℤ), 0 ≤ δ → ∀ l, w (x l * u ^ (-e l)) ≤ 1 ∧ w (u ^ (e l + δ) / x l) ≤ 1 := by
    intro δ hδ l
    refine ⟨(powIffLog w.1 (hx l) hu _).2 ?_,
        (powIffLog_2 w.1 (hx l) hu _).2 ?_⟩
    · change (e l : ℝ) * -Real.log (w u) ≤ -Real.log (w (x l))
      rw [ht, ha l]
    · change -Real.log (w (x l)) ≤ ((e l + δ : ℤ) : ℝ) * -Real.log (w u)
      rw [ht, ha l]
      push_cast
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
  have hprim := logNonneg_63 w W
  by_cases hp : w (primorial W : F) = 1
  · let κ : DepTauDep ι := ⟨1, false, e, i₀⟩
    refine ⟨κ, ⟨heW, by simp [κ], fun _ => hi₀⟩, rfl, by simp [κ], fun l => ?_, fun _ =>
        ⟨onePosFinrank, ?_⟩, ?_⟩
    · simpa [κ] using hcondImpl 0 le_rfl l
    · exact oneEq_140 w hp hi₀ (heW i₀)
    · have valuationWithZero_4 : (κ.valuationEqOne_2 D W : ℝ) = D + 2 * (∑ l, (e l).natAbs : ℕ) + 1 := by
        simp [κ, DepTauDep.valuationEqOne_2]
      rw [valuationWithZero_4, ite_eq_left rfl, hsum, ht]
      nlinarith
  · let κ : DepTauDep ι := ⟨2, false, e, i₀⟩
    refine ⟨κ, ⟨heW, by simp [κ], by simp [κ]⟩, rfl, by simp [κ], fun l => ?_, fun h =>
        absurd h (by simp [κ]), ?_⟩
    · simpa [κ] using hcondImpl 1 zero_le_one l
    · have valuationWithZero_4 : (κ.valuationEqOne_2 D W : ℝ) = W + (∑ l, (e l).natAbs : ℕ) := by
        simp [κ, DepTauDep.valuationEqOne_2]
      have hNl := logLeMax_2 w hp
      rw [valuationWithZero_4, ite_eq_right (by simp [κ]), hsum, ht]
      have hPolyGtMap : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hs0 : (0 : ℝ) ≤ (∑ l, (e l).natAbs : ℕ) := Nat.cast_nonneg _
      nlinarith
/-- 化简后证明所需的κ存在。 -/
theorem realEqKind_3 {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) (u : F) (W D : ℕ) (hn0Aux : ∑ l, |Real.log (w (x l))| = 0) :
    ∃ κ : DepTauDep ι, κ.ShiftCond W ∧ κ.real = false ∧ κ.kind = 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      κ.valuationEqOne_2 D W = 0 := by
  have h1 : ∀ l, w (x l) = 1 := by
    intro l
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 hn0Aux l
        (Finset.mem_univ l)
    exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 (hx l)) (abs_eq_zero.1 h)
  refine ⟨⟨0, false, 0, Classical.arbitrary ι⟩,
      ⟨fun l => by simp, fun _ => rfl, fun h => by simp at h⟩,
    rfl, rfl, fun l => ?_, by simp [DepTauDep.valuationEqOne_2]⟩
  simp [h1 l]
/-- 改写后证明所需的κ存在。 -/
theorem realEqKind_2 {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ) (hlt : w u < 1)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u)) :
    ∃ κ : DepTauDep ι, κ.ShiftCond W ∧ κ.real = false ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.valuationEqOne_2 D W : ℝ) * -Real.log (w u) ≤ (card ι + 1) * W * -Real.log (w u) := by
  have ht : 0 < -Real.log (w u) := neg_pos.2 (Real.log_neg (FinitePlace.pos_iff.2 hu) hlt)
  obtain ⟨e, he, htRank⟩ := heightOneSpectrumEqFilter w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hn
  let κ : DepTauDep ι := ⟨2, false, e, Classical.arbitrary ι⟩
  have hL : κ.ShiftCond W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, fun l => by rw [ite_eq_left (rfl : κ.kind = 2)]; exact htRank l, ?_⟩
  exact mul_le_mul_of_nonneg_right (cardBound_210 D hL rfl) ht.le
/-- 分情形证明所需的κ存在。 -/
theorem orderEqLog_2 {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) (hu1 : w u ≤ 1) {W : ℕ} (D : ℕ) (P : Prop)
        [Decidable P]
    (hinAux : P → w u < 1 ∧ ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u))
    (hout : ¬P → ∑ l, |Real.log (w (x l))| = 0 ∨ w u =
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : DepTauDep ι, κ.ShiftCond W ∧ κ.real = false ∧ (¬P → ∑ l, |Real.log (w (x l))| = 0 → κ.kind = 0) ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.valuationEqOne_2 D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        (if P then (card ι + 1) * W * -Real.log (w u) else 0) + 2 * ∑ l, |Real.log (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpr := mul_nonneg (Nat.cast_nonneg W : (0 : ℝ) ≤ W) (logNonneg_63 w W)
  by_cases hP : P
  · obtain ⟨hlt, hn⟩ := hinAux hP
    obtain ⟨κ, hL, hr, hk, hc, hp⟩ := realEqKind_2 w hx hu D hlt hn
    refine ⟨κ, hL, hr, fun h => absurd hP h, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
    rw [ite_eq_left hP, ite_eq_right (by rw [hk]; decide)]
    linarith
  · have hu1 : 0 ≤ -Real.log (w u) := neg_nonneg.2 (Real.log_nonpos (apply_nonneg w u) hu1)
    by_cases hn0Aux : ∑ l, |Real.log (w (x l))| = 0
    · obtain ⟨κ, hL, hr, hk, hc, hp⟩ := realEqKind_3 w hx u W D hn0Aux
      refine ⟨κ, hL, hr, fun _ _ => hk, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
      rw [hp, ite_eq_right (by rw [hk]; decide), ite_eq_right hP]
      simp only [Nat.cast_zero, zero_mul]
      linarith
    · rcases hout hP with h | ⟨hwu, hn⟩
      · exact absurd h hn0Aux
      obtain ⟨κ, hL, hr, -, hc, h1, hp⟩ := orderEqLog w hx hu D hwu hn0Aux hn
      refine ⟨κ, hL, hr, fun _ h => absurd h hn0Aux, hc, h1, ?_⟩
      rw [ite_eq_right hP]
      linarith
/-- 改写后证明对数恒等式。 -/
theorem logOrder [NumberField F] (w : FinitePlace F) {z : F} (hz : z ≠ 0) :
    |Real.log (w z)| = (order w z).natAbs * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  rw [← abs_neg, NumFieldFinitePlaceCond_13.logEqOrder w hz, abs_mul,
    abs_of_pos (Real.log_pos (NumFieldFinitePlaceCond_13.idealStrictBound w)), Nat.cast_natAbs, Int.cast_abs]
/-- 由多项式不等式推出对数恒等式。 -/
theorem logEq_99 [NumberField F] {ι : Type} [Fintype ι] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) : ∑ l, |Real.log (w (x l))| = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ l, |Real.log (w (x l))| := by
  have hL := Real.log_pos (NumFieldFinitePlaceCond_13.idealStrictBound w)
  have hsum : ∑ l, |Real.log (w (x l))| =
      (∑ l, (order w (x l)).natAbs : ℕ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [Finset.sum_congr rfl fun l _ => logOrder w (hx l), ← Finset.sum_mul]
    push_cast
    rfl
  rw [hsum]
  rcases Nat.eq_zero_or_pos (∑ l, (order w (x l)).natAbs) with h | h
  · left
    rw [h]
    simp
  · right
    have : (1 : ℝ) ≤ (∑ l, (order w (x l)).natAbs : ℕ) := by exact_mod_cast h
    nlinarith
/-- 用反证法证明Function.support。 -/
theorem supportGtLog_9 [NumberField F] {ι : Type} [Fintype ι] {x : ι → F}
    (hx : ∀ l, x l ≠ 0) :
    (Function.support fun w : FinitePlace F => ∑ l, |Real.log (w (x l))|).Finite := by
  refine (Set.finite_iUnion fun l => FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at h
  exact hw (by simp [h])
/-- 改写后证明对数恒等式。 -/
theorem infinitePlaceEqHeight [NumberField F] {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ l, x l ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| +
      ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| = 2 * ∑ l, Height.logHeight₁ (x l) := by
  have hfsImpl : ∀ l ∈ (Finset.univ : Finset ι),
      Function.HasFiniteSupport fun w : FinitePlace F => |Real.log (w (x l))| := by
    intro l _
    refine (FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.log_one, abs_zero]
  rw [finsum_sum_comm _ _ hfsImpl]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => infinitePlaceEqHeight_3 (hx l)
/-- 由多项式不等式推出cfAux_2至少为一。 -/
theorem oneBound_11 (F : Type) [Field F] [NumberField F] : 1 ≤ cfAux_2 F := by
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd1Aux
  have h2 : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold cfAux_2
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
theorem powLeMul_26 {K W : ℕ} {E J : ℝ} (hE : 1 ≤ E)
    (hJA : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * E ≤ J) :
    (100 : ℝ) * (K + 1) * (W + 1) ^ 2 ≤ J ∧ 100 * E ≤ J := by
  have h1 : (100 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ (K + 1) * (W + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast (by nlinarith : 100 ≤ 100 * (K + 1) * (W + 1) ^ 2)
  have h0 : (0 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have := mul_le_mul_of_nonneg_left hE h0
    push_cast at this hJA ⊢
    linarith
  · nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem hLeAdd_2 {h B d E K J : ℝ} {c : ℝ} (hd : 0 < d) (hB : B ≤ 3 * (2 * (d * (K * J))))
    (hh : h ≤ B / d + c * E) (hMulLeJ : c * E ≤ J) : h ≤ (6 * K + 1) * J := by
  have h1 : B / d ≤ 6 * (K * J) := by
    rw [div_le_iff₀ hd]
    linarith
  nlinarith
/-- 由多项式不等式推出和式的上界。 -/
theorem addLePow_84 {d K W J primorialAux_3 primorialAux_4 AnalyticOnNhdPolyCond FAux X Y : ℝ} (hd0Aux : 0 ≤ d) (hK0 : 0 ≤ K) (hPolyGtMap : 0 ≤ W)
    (hJA : 100 * (K + 1) * (W + 1) ^ 2 ≤ J) (hI0 : 0 ≤ primorialAux_3) (coeff52 : primorialAux_3 + primorialAux_4 ≤ 2 * (d * (K * J)))
    (hA : AnalyticOnNhdPolyCond ≤ (K + 1) * primorialAux_3 + 3 * (K + 1) * W * d)
    (hB : FAux ≤ X + (K + 1) * W * Y + 2 * primorialAux_4 + W * (d * (3 * W)))
    (hY : W * Y ≤ 2 * primorialAux_4) : AnalyticOnNhdPolyCond + FAux ≤ X + d * (10 * (K + 1) ^ 2 * J) := by
  have hJ0Aux : 0 ≤ J := le_trans (by positivity) hJA
  have hMulLeMulOfNonnegLeftEq_29 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ K + 1)
  have ha : (K + 1) * primorialAux_3 + (2 * K + 4) * primorialAux_4 ≤ (2 * K + 4) * (primorialAux_3 + primorialAux_4) := by nlinarith
  have hb : (2 * K + 4) * (primorialAux_3 + primorialAux_4) ≤ (2 * K + 4) * (2 * (d * (K * J))) :=
    mul_le_mul_of_nonneg_left coeff52 (by positivity)
  have hc : d * (3 * (K + 1) * W + 3 * W ^ 2) ≤ d * J :=
      mul_le_mul_of_nonneg_left (by nlinarith) hd0Aux
  have hdd := mul_nonneg (mul_nonneg hd0Aux hJ0Aux) (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 + 12 * K + 9)
  nlinarith
end CardCondLenCondCond_5
open CardCondLenCondCond_5 in
/-- 用反证法证明该结论。 -/
theorem finrankFinrankPos_12 : CardCondLenCondCond_5 := by
  intro hTypeAux_10 rpowNonneg_2 F ι _ _ _ _ K D W x J hK hDW hW hx hJA hRkE
  classical
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfE := oneBound_11 F
  have hK' : (card ι : ℝ) ≤ K := by exact_mod_cast hK
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨hJ1, hPrimorial⟩ := powLeMul_26 hfE hJA
  have hJ0Aux : 0 ≤ J := le_trans (by positivity) hJ1
  have diffExp : ∑ l, Height.logHeight₁ (x l) ≤ finrank ℚ F * (K * J) := by
    have h : ∑ l, ht (x l) = (∑ l, Height.logHeight₁ (x l)) / finrank ℚ F := by
      rw [Finset.sum_div]; rfl
    rw [h, div_le_iff₀ (by positivity)] at hRkE
    linarith
  have coeff52 := infinitePlaceEqHeight hx (F := F)
  set primorialAux_3 := ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| with infinitePlaceMult_13
  set primorialAux_4 := ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| with hMapNeZeroEq
  have hSumNonnegEq_17 : 0 ≤ primorialAux_3 := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hFinsumNonnegEq : 0 ≤ primorialAux_4 := finsum_nonneg fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsupp := supportGtLog_9 hx (F := F)
  obtain ⟨t, hBB, htsAux⟩ := rpowNonneg_2 F (fun w => (∑ l, |Real.log (w (x l))|) / W) fun w =>
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
  obtain ⟨m, S', hm0, hLogHsupp, hS, hnS, hLogEq_10⟩ :=
      hTypeAux_10 F (fun w => ∑ l, |Real.log (w (x l))|) W hW hsupp
    fun w => logEq_99 w hx
  have ht0Aux : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (htsAux w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    have : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    linarith
  have isHomogGt : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hm1 : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
    have h := FinitePlace.norm_le_one F w.maximalIdeal m
    rwa [FinitePlace.norm_embedding_eq] at h
  have hinf : ∀ w : InfinitePlace F, ∃ κ : DepTauDep ι, κ.ShiftCond W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * t ^ (-κ.e l)) ≤ 1 ∧ w (t ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.valuationEqOne_2 D W : ℝ) * -Real.log (w t) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W :=
    fun w => realEqKind w hx ht0Aux hW D (htsAux w).1 (htsAux w).2
  choose infPlace hInfinitePlaceNonneg using hinf
  have hfin := fun w : FinitePlace F => orderEqLog_2 w hx isHomogGt (hm1 w) D (w ∈ S')
      (hS w) (hnS w)
  choose κ₁ hκ₁ using hfin
  set S := S' ∪ hsupp.toFinset with hSdef
  refine ⟨fun b => if b then t else (m : F), infPlace, κ₁, S, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a
    · refine ⟨isHomogGt, ?_⟩
      change ht (m : F) ≤ _
      have hArithEq_11 : Arithmetic.modularCard.varLocalHeight m ≤ 3 * primorialAux_4 / finrank ℚ F + 2 * cfAux_2 F := hLogHsupp
      exact hLeAdd_2 (d := (finrank ℚ F : ℝ)) (B := 3 * primorialAux_4) (c := 2) (E := cfAux_2 F)
          (by positivity)
        (by linarith) ((Arithmetic.V.DegreeOneTransfer.oneNeZeroHspanLe m).trans hArithEq_11) (by linarith)
    · refine ⟨ht0Aux, ?_⟩
      change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((∑ l, |Real.log (w (x l))|) / W) =
          primorialAux_3 / W := by
        rw [infinitePlaceMult_13, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : primorialAux_3 / W ≤ primorialAux_3 := div_le_self hSumNonnegEq_17 (by exact_mod_cast hW)
      have h4 : primorialAux_3 / W / finrank ℚ F ≤ primorialAux_3 / finrank ℚ F :=
          div_le_div_of_nonneg_right h2 (by positivity)
      have hFinrankEq_44 : ht t ≤ primorialAux_3 / W / finrank ℚ F + 4 * cfAux_2 F := by rw [← h1]; exact hBB
      exact hLeAdd_2 (d := (finrank ℚ F : ℝ)) (B := primorialAux_3) (c := 4) (E := cfAux_2 F)
          (by positivity)
        (by linarith) (hFinrankEq_44.trans (by linarith)) (by linarith)
  · intro w
    obtain ⟨hL, hr, hk, hc, -⟩ := hInfinitePlaceNonneg w
    refine ⟨hL, hr, hk, ?_, hc⟩
    change w t ≤ 1
    have h := (htsAux w).1
    have h0 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    by_contra hc'
    push Not at hc'
    have := Real.log_pos hc'
    linarith
  · intro w
    obtain ⟨hL, hr, h0, hc, h1, -⟩ := hκ₁ w
    refine ⟨hL, hr, fun hw => h0 (fun h => hw (Finset.mem_union_left _ h))
      (Classical.byContradiction fun hNeA =>
          hw (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hNeA))),
      hm1 w, hc, h1⟩
  · have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg   K
    have hI : ∀ w : InfinitePlace F, (w.mult : ℝ) * ((infPlace w).valuationEqOne_2 D W : ℝ) * -Real.log (w t) ≤
        (w.mult : ℝ) * ((K + 1) * ∑ l, |Real.log (w (x l))| + 3 * (K + 1) * W) := by
      intro w
      obtain ⟨-, -, -, -, hp⟩ := hInfinitePlaceNonneg w
      have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hp.trans ?_) (Nat.cast_nonneg _)
      have : (card ι : ℝ) + 1 ≤ K + 1 := by linarith
      nlinarith
    have hInfinitePlaceBound : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((infPlace w).valuationEqOne_2 D W : ℝ) * -Real.log (w t) ≤
        (K + 1) * primorialAux_3 + 3 * (K + 1) * W * finrank ℚ F := by
      refine (Finset.sum_le_sum fun w _ => hI w).trans (le_of_eq ?_)
      have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [infinitePlaceMult_13, Finset.mul_sum, ← hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hF : ∀ w ∈ S, ((κ₁ w).valuationEqOne_2 D W : ℝ) * -Real.log (w (m : F)) ≤
        (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) +
        (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) + 2 * ∑ l, |Real.log
            (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
      intro w _
      obtain ⟨-, -, -, -, -, hp⟩ := hκ₁ w
      refine hp.trans ?_
      have hT : 0 ≤ -Real.log (w (m : F)) :=
          neg_nonneg.2 (Real.log_nonpos (apply_nonneg w _) (hm1 w))
      have h1 : ((card ι : ℝ) + 1) * W ≤ (K + 1) * W :=
          mul_le_mul_of_nonneg_right (by linarith) hW'.le
      have h2 : (if w ∈ S' then ((card ι : ℝ) + 1) * W * -Real.log (w (m : F)) else 0) ≤
          (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) := by
        by_cases hP : w ∈ S'
        · rw [ite_eq_left hP, ite_eq_left hP]
          exact mul_le_mul_of_nonneg_right h1 hT
        · rw [ite_eq_right hP, ite_eq_right hP, mul_zero]
      linarith
    have e1 : ∑ w ∈ S, (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) =
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    have e2 : ∑ w ∈ S, (if w ∈ S' then -Real.log (w (m : F)) else 0) = ∑ w ∈ S',
        -Real.log (w (m : F)) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
    have e3A : ∑ w ∈ S, ∑ l, |Real.log (w (x l))| = primorialAux_4 :=
      (finsum_eq_sum_of_support_subset _ fun w hw =>
        Finset.mem_coe.2 (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hw))).symm
    have e4 : ∑ w ∈ S, -Real.log (w (primorial W : F)) ≤ finrank ℚ F * (3 * W) := by
      refine (NumFieldFinitePlaceCond_13.logLeFinrank_5 S (primorial_ne_zero W)).trans
          (mul_le_mul_of_nonneg_left ?_ hd0Aux)
      have h4 : ((primorial W : ℕ) : ℝ) ≤ (4 : ℝ) ^ W := by exact_mod_cast primorial_le_four_pow W
      have hp0 : (0 : ℝ) < (primorial W : ℕ) := by exact_mod_cast primorial_pos W
      have h5 := Real.log_le_log hp0 h4
      rw [Real.log_pow] at h5
      have h6Aux : Real.log 4 ≤ 3 := by linarith
                                            [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc Real.log (primorial W : ℕ) ≤ W * Real.log 4 := h5
        _ ≤ W * 3 := mul_le_mul_of_nonneg_left h6Aux hW'.le
        _ = 3 * W := by ring
    have hLogBd57 : ∑ w ∈ S, ((κ₁ w).valuationEqOne_2 D W : ℝ) * -Real.log (w (m : F)) ≤
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) +
          (K + 1) * W * ∑ w ∈ S', -Real.log (w (m : F)) + 2 * primorialAux_4 + W *
              (finrank ℚ F * (3 * W)) := by
      refine (Finset.sum_le_sum hF).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, e3A]
      have := mul_le_mul_of_nonneg_left e4 hW'.le
      linarith
    have hLogEq_53 : ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * primorialAux_4 / W := hLogEq_10
    have hWY : W * ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * primorialAux_4 := by
      rw [le_div_iff₀ hW'] at hLogEq_53
      linarith
    have key : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((infPlace w).valuationEqOne_2 D W : ℝ) * Real.log (w t) +
        ∑ w ∈ S, ((κ₁ w).valuationEqOne_2 D W : ℝ) * Real.log (w (m : F))) ≤
        ((D : ℝ) + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (m : F))) +
          (finrank ℚ F : ℝ) * (10 * ((K : ℝ) + 1) ^ 2 * J) := by
      have eL : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((infPlace w).valuationEqOne_2 D W : ℝ) * Real.log (w t) +
          ∑ w ∈ S, ((κ₁ w).valuationEqOne_2 D W : ℝ) * Real.log (w (m : F))) =
          ∑ w : InfinitePlace F, (w.mult : ℝ) * ((infPlace w).valuationEqOne_2 D W : ℝ) * -Real.log (w t) +
            ∑ w ∈ S, ((κ₁ w).valuationEqOne_2 D W : ℝ) * -Real.log (w (m : F)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      rw [eL, ← Finset.sum_neg_distrib]
      exact addLePow_84 hd0Aux hK0 hW'.le hJ1 hSumNonnegEq_17 (by linarith) hInfinitePlaceBound hLogBd57 hWY
    exact key
end Arithmetic.FixedDegree
end
end

/- P.M28866 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial
open scoped Pointwise
variable {A ι : Type} [CommRing A]
/-- 组合各分量定义idealMvPoly_40。 -/
private def idealMvPoly_40 (n : ℕ) : Ideal (MvPolynomial ι A) :=
  { carrier := {p | ∀ a ∈ p.support, n ≤ a.degree}
    zero_mem' := by simp
  , add_mem' := by
      intro p q hp hq a ha
      classical
      rcases Finset.mem_union.1 (support_add ha) with h | h
      exacts [hp a h, hq a h]
    smul_mem' := by
      intro r p hp a ha
      classical
      obtain ⟨b, -, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul r p ha)
      rw [map_add]
      exact (hp d hd).trans (Nat.le_add_left _ _) }
/-- 由Nat.zero_le推出属于idealMvPoly_40。 -/
private theorem pMembership_15 (p : MvPolynomial ι A) : p ∈ idealMvPoly_40 0 :=
  fun _ _ => Nat.zero_le _
/-- 由hp推出idealMvPoly_40的上界。 -/
private theorem idealBound_25 {m n : ℕ} (h : m ≤ n) :
    (idealMvPoly_40 n : Ideal (MvPolynomial ι A)) ≤ idealMvPoly_40 m :=
  fun _ hp a ha => h.trans (hp a ha)
/-- 改写后证明属于idealMvPoly_40。 -/
private theorem mulMemAdd_22 {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ idealMvPoly_40 m)
    (hq : q ∈ idealMvPoly_40 n) : p * q ∈ idealMvPoly_40 (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)
/-- 改写后证明属于idealMvPoly_40。 -/
private theorem mvPolyMembership_31 (j : ι) : (X j : MvPolynomial ι A) ∈ idealMvPoly_40 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha
/-- 由整数约束推出系数为零。 -/
private theorem coeffEqZero_51 {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ idealMvPoly_40 n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)
/-- 由整数约束推出属于idealMvPoly_40。 -/
private theorem mulMemAdd_13 {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ idealMvPoly_40 β) (hx' : x' ∈ idealMvPoly_40 α) (hx : x - x' ∈ idealMvPoly_40 (n + α - 1))
    (hy' : y - y' ∈ idealMvPoly_40 (n + β - 1)) : x * y - x' * y' ∈ idealMvPoly_40 (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (idealBound_25 ?_ (mulMemAdd_22 hx hy))
    (idealBound_25 ?_ (mulMemAdd_22 hx' hy')) <;> omega
/-- 用归纳法证明属于idealMvPoly_40。 -/
private theorem powMembership_42 {x : MvPolynomial ι A} (hx : x ∈ idealMvPoly_40 1) (e : ℕ) :
    x ^ e ∈ idealMvPoly_40 e := by
  induction e with
  | zero => exact pMembership_15 _
  | succ e ih => rw [pow_succ]; exact mulMemAdd_22 ih hx
/-- 用归纳法证明属于idealMvPoly_40。 -/
private theorem powMemDep_3 {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ idealMvPoly_40 1)
    (hy : y ∈ idealMvPoly_40 1) (hxy : x - y ∈ idealMvPoly_40 n) (e : ℕ) :
    x ^ e - y ^ e ∈ idealMvPoly_40 (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact mulMemAdd_13 (α := e) (β := 1) hx (powMembership_42 hy e) ih (by simpa using hxy)
/-- 用归纳法证明属于idealMvPoly_40。 -/
private theorem prodMemSupport {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ idealMvPoly_40 1)
    (hvAux : ∀ i, v i ∈ idealMvPoly_40 1) (huv : ∀ i, u i - v i ∈ idealMvPoly_40 n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ idealMvPoly_40 (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ idealMvPoly_40 (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using pMembership_15 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨mulMemAdd_22 (powMembership_42 (hu i) _) ih.1,
      mulMemAdd_13 ih.1 (powMembership_42 (hvAux i) _) (powMemDep_3 (hu i) (hvAux i) (huv i) _)
        ih.2⟩
/-- 改写后证明求值恒等式。 -/
private theorem aevalEqSupport_7 (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
/-- 改写后证明属于idealMvPoly_40。 -/
private theorem aevalMembership_12 {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ idealMvPoly_40 1)
    {p : MvPolynomial ι A} (hp : p ∈ idealMvPoly_40 k) : aeval u p ∈ idealMvPoly_40 k := by
  rw [aevalEqSupport_7]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (prodMemSupport (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact idealBound_25 (hp a ha) this
/-- 由整数约束推出属于idealMvPoly_40。 -/
private theorem aevalMemDep_2 {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ idealMvPoly_40 1) (hvAux : ∀ i, v i ∈ idealMvPoly_40 1) (huv : ∀ i, u i - v i ∈ idealMvPoly_40 n)
    {p : MvPolynomial ι A} (hp : p ∈ idealMvPoly_40 k) :
    aeval u p - aeval v p ∈ idealMvPoly_40 (n + k - 1) := by
  rw [aevalEqSupport_7, aevalEqSupport_7, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (idealBound_25 ?_ (prodMemSupport hu hvAux huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega
/-- 改写后证明求值恒等式。 -/
private theorem aevalEq_52 (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
section Matrix
variable [Fintype ι]
/-- 取mvPolyAux_595为∑ j, C (M i j) * y j。 -/
private def mvPolyAux_595 (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j
/-- 化简后证明mvPolyAux_595恒等式。 -/
private theorem mvPolyEq_212 (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    mvPolyAux_595 M (mvPolyAux_595 N y) i = mvPolyAux_595 (M * N) y i := by
  simp only [mvPolyAux_595, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm
/-- 化简后证明mvPolyAux_595恒等式。 -/
private theorem mvPolyEq_312 [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    mvPolyAux_595 1 y i = y i := by
  simp [mvPolyAux_595, Matrix.one_apply]
/-- 化简后证明差恒等式。 -/
private theorem mvPolyEq_296 (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    mvPolyAux_595 M y i - mvPolyAux_595 M z i = mvPolyAux_595 M (fun j => y j - z j) i := by
  simp [mvPolyAux_595, mul_sub, Finset.sum_sub_distrib]
/-- 由Ideal.sum_mem推出属于给定集合。 -/
private theorem mvPolyMemI {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : mvPolyAux_595 M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)
/-- 化简后证明求值恒等式。 -/
private theorem aevalEqMvPoly_6 (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (mvPolyAux_595 M X i) = mvPolyAux_595 M g i := by
  simp [mvPolyAux_595, algebraMap_eq]
/-- 化简后证明系数恒等式。 -/
private theorem mvPolyEq_300 (M : Matrix ι ι A) (i j : ι) :
    (mvPolyAux_595 M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [mvPolyAux_595, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
/-- 改写后证明系数为零。 -/
private theorem mvPolyEqZero_51 (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (mvPolyAux_595 M X i).coeff a = 0 := by
  classical
  simp only [mvPolyAux_595, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]
/-- 逐点定义matrixAux_432。 -/
private def matrixAux_432 (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)
/-- 由mvPolyAux_595构造mvPolyAux_631。 -/
private def mvPolyAux_631 (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - mvPolyAux_595 (matrixAux_432 h) X i
/-- 化简后证明和式恒等式。 -/
private theorem mvPolyEq_295 (h : ι → MvPolynomial ι A) (i : ι) :
    h i = mvPolyAux_595 (matrixAux_432 h) X i + mvPolyAux_631 h i := by
  simp [mvPolyAux_631]
/-- 用反证法证明属于idealMvPoly_40。 -/
private theorem mvPolyMembership_44 {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    mvPolyAux_631 h i ∈ idealMvPoly_40 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [mvPolyAux_631, coeff_sub, h0, mvPolyEqZero_51 _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [mvPolyAux_631, coeff_sub, mvPolyEq_300, matrixAux_432, Matrix.of_apply, sub_self]
end Matrix
/-- 要求属于idealMvPoly_40。 -/
private def CoeffDegreeCond_2 (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ idealMvPoly_40 k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)
/-- 由整数约束推出乘积恒等式。 -/
private theorem addLeMax_8 {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have e3A : 3 * c * d = 3 * (c * d) := by ring
  have e4 : 2 * c * k = 2 * (c * k) := by ring
  have e5 : 3 * c * e = 3 * (c * e) := by ring
  have e6 : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, e3A, e4, e5, e6]
  omega
/-- 由整数约束推出乘积的上界。 -/
private theorem addLeMul_21 {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega
/-- 由整数约束推出乘积的上界。 -/
private theorem stepEqRead {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega
section Bounds
variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul
/-- 分情形证明CoeffDegreeCond_2。 -/
private theorem CoeffDegreeCond_2.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : CoeffDegreeCond_2 Φ c k f)
    (hg : CoeffDegreeCond_2 Φ c l g) : CoeffDegreeCond_2 Φ c (k + l) (f * g) := by
  refine ⟨mulMemAdd_22 hf.1 hg.1, fun a => ?_⟩
  classical
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ∈ f.support
  swap
  · rw [notMem_support_iff.1 hx1, zero_mul]; exact zero_mem _
  by_cases hx2 : x.2 ∈ g.support
  swap
  · rw [notMem_support_iff.1 hx2, mul_zero]; exact zero_mem _
  have hd : x.1.degree + x.2.degree = a.degree := by rw [← hx, map_add]
  have := hmul _ _ _ _ (hf.2 x.1) (hg.2 x.2)
  rwa [← addLeMax_8 (hf.1 _ hx1) (hg.1 _ hx2), hd] at this
include h1 in
/-- 用归纳法证明CoeffDegreeCond_2。 -/
private theorem CoeffDegreeCond_2.prodMemCard_2 {u : ι → MvPolynomial ι A}
    (hu : ∀ i, CoeffDegreeCond_2 Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    CoeffDegreeCond_2 Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have honeA : CoeffDegreeCond_2 Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨pMembership_15 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have hpowA : ∀ i n, CoeffDegreeCond_2 Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using honeA
    | succ n ih => rw [pow_succ]; exact CoeffDegreeCond_2.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using honeA
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact CoeffDegreeCond_2.mul hmul (hpowA i _) ih
variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)
omit hmul in
include h0 hc in
/-- 分情形证明属于给定集合。 -/
private theorem mvPolyMembership_29 (j : ι) (b : ι →₀ ℕ) : (mvPolyAux_631 h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (mvPolyAux_631 h j).support
  · have := mvPolyMembership_44 h0 j b hb
    rw [mvPolyAux_631, coeff_sub, mvPolyEqZero_51 _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _
include hmono h1 h0 hc in
/-- 分情形证明属于a.degree。 -/
private theorem aevalMemDegree_2 {g : ι → MvPolynomial ι A}
    (hg : ∀ i, CoeffDegreeCond_2 Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (mvPolyAux_631 h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [aevalEqSupport_7, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := mvPolyMembership_44 h0 j b hb
    have hP := CoeffDegreeCond_2.prodMemCard_2 h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (addLeMul_21 hb2 (hP.1 a ha))
        (hmul _ _ _ _ (mvPolyMembership_29 h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _
/-- 逐点定义mvPolyAux_668。 -/
private def mvPolyAux_668 (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  mvPolyAux_595 B (fun j => X j - aeval g (mvPolyAux_631 h j)) i
include hmono h1 h0 hc in
/-- 分情形证明CoeffDegreeCond_2。 -/
private theorem mvPolyAux_541 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, CoeffDegreeCond_2 Φ c 1 (g i)) (i : ι) :
    CoeffDegreeCond_2 Φ c 1 (mvPolyAux_668 h B g i) := by
  have hordAux : mvPolyAux_668 h B g i ∈ idealMvPoly_40 1 :=
    mvPolyMemI B (fun j => sub_mem (mvPolyMembership_31 j) (idealBound_25 (by norm_num)
      (aevalMembership_12 (fun l => (hg l).1) (mvPolyMembership_44 h0 j)))) i
  refine ⟨hordAux, fun a => ?_⟩
  by_cases ha : a ∈ (mvPolyAux_668 h B g i).support
  · have hd := hordAux a ha
    rw [mvPolyAux_668, mvPolyAux_595, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (stepEqRead hd)
      (hmul _ _ _ _ (hB i j) (aevalMemDegree_2 hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _
include hmono h1 h0 hc in
/-- 用归纳法证明CoeffDegreeCond_2等条件同时成立。 -/
private theorem cardEq_70 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, CoeffDegreeCond_2 Φ c 1 ((mvPolyAux_668 h B)^[n] 0 i)) ∧
      ∀ i, (mvPolyAux_668 h B)^[n + 1] 0 i - (mvPolyAux_668 h B)^[n] 0 i ∈ idealMvPoly_40 (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, CoeffDegreeCond_2 Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (mvPolyAux_541 hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (mvPolyAux_668 h B)^[n + 1] 0 = mvPolyAux_668 h B ((mvPolyAux_668 h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (mvPolyAux_668 h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := mvPolyAux_541 hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [mvPolyAux_668, mvPolyAux_668, mvPolyEq_296]
    refine mvPolyMemI B (fun j => ?_) i
    have := aevalMemDep_2 (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (mvPolyMembership_44 h0 j)
    have e : X j - aeval (mvPolyAux_668 h B s) (mvPolyAux_631 h j) - (X j - aeval s (mvPolyAux_631 h j)) =
        -(aeval (mvPolyAux_668 h B s) (mvPolyAux_631 h j) - aeval s (mvPolyAux_631 h j)) := by ring
    rw [e]
    exact neg_mem (idealBound_25 (by omega) this)
end Bounds
/-- 由整数约束推出所需的g存在。 -/
private theorem mvPolyMembership_51 [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (hAlgMap8 : B * matrixAux_432 h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, CoeffDegreeCond_2 Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ idealMvPoly_40 (t + 1)) ∧
      ∀ i, g i - mvPolyAux_595 B X i ∈ idealMvPoly_40 2 := by
  have hlowerEq : matrixAux_432 h * B = 1 := mul_eq_one_comm.1 hAlgMap8
  obtain ⟨hbs, hdiff⟩ := cardEq_70 hmono h1 hmul h0 hc hB t
  refine ⟨(mvPolyAux_668 h B)^[t + 1] 0, (cardEq_70 hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (mvPolyAux_668 h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := mvPolyAux_541 hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hlinAux : mvPolyAux_595 (matrixAux_432 h) (mvPolyAux_668 h B s) i = X i - aeval s (mvPolyAux_631 h i) := by
      rw [show mvPolyAux_668 h B s = mvPolyAux_595 B (fun j => X j - aeval s (mvPolyAux_631 h j)) from rfl,
        mvPolyEq_212, hlowerEq, mvPolyEq_312]
    rw [mvPolyEq_295 h i, map_add, aevalEqMvPoly_6, hlinAux]
    have := aevalMemDep_2 (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (mvPolyMembership_44 h0 i)
    have e : X i - aeval s (mvPolyAux_631 h i) + aeval (mvPolyAux_668 h B s) (mvPolyAux_631 h i) - X i =
        aeval (mvPolyAux_668 h B s) (mvPolyAux_631 h i) - aeval s (mvPolyAux_631 h i) := by ring
    rw [e]
    exact idealBound_25 (by omega) this
  · rw [mvPolyAux_668, mvPolyEq_296]
    refine mvPolyMemI B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (aevalMembership_12 (fun l => (hbs l).1) (mvPolyMembership_44 h0 j))
/-- 用反证法证明该结论。 -/
theorem hmonoCoeff : AddSubgroupMvPolyCond := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB hAlgMap8
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have hDivLeOneEq : B * matrixAux_432 h = 1 := hAlgMap8
  obtain ⟨g, hgb, hMulEqOne_3, hGEqPoly⟩ := mvPolyMembership_51 Φ c t h B hmono h1 hmul h0 hc hB hDivLeOneEq
  have hMatrixEq_74 : matrixAux_432 g = B := by
    ext i j
    have := coeffEqZero_51 (hGEqPoly i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, mvPolyEq_300, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => coeffEqZero_51 (hgb i).1 (by simp)
  obtain ⟨k, hkbAux, hgk, -⟩ := mvPolyMembership_51 (fun _ => (⊤ : AddSubgroup A)) 0 t g (matrixAux_432 h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [hMatrixEq_74]; exact mul_eq_one_comm.1 hDivLeOneEq)
  have hg1 : ∀ i, g i ∈ idealMvPoly_40 1 := fun i => (hgb i).1
  have hk1Aux : ∀ i, k i ∈ idealMvPoly_40 1 := fun i => (hkbAux i).1
  have hh1Impl : ∀ i, h i ∈ idealMvPoly_40 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ idealMvPoly_40 (t + 1) := by
    intro i
    have hAevalEqAevalMembership : ∀ j, aeval k (g j) ∈ idealMvPoly_40 1 := fun j => aevalMembership_12 hk1Aux (hg1 j)
    have e1 := aevalMemDep_2 hAevalEqAevalMembership mvPolyMembership_31 hgk (hh1Impl i)
    rw [aeval_X_left_apply, ← aevalEq_52] at e1
    have e2 := aevalMembership_12 hk1Aux (hMulEqOne_3 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => hMulEqOne_3 i a ha, fun a ha => ?_⟩⟩
  have e3A := aevalMemDep_2 hh1Impl hk1Aux hhk (hg1 i)
  have := add_mem e3A (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ idealMvPoly_40 (t + 1)) a ha
end Arithmetic.FixedDegree
end
end
