import Conjectures.Goldbach.AlreadFieldsFixed.WeightedVanishingIndex

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 估计满足给定界的系数数目，再用迭代幂函数统一控制常数。 -/

/- P.M21585 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace ConstantCoeffApplyTeichmullerTheory
section NumFieldFiniteDimensional_2
variable {p m Γ : ℕ} {κ S : Type} [CommRing S]
/-- 逐点定义idealAux_21。 -/
def idealAux_21 (p m Γ : ℕ) (κ S : Type) [CommRing S] (B : ℕ) :
    Ideal (psIdl S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | B ≤ index p m Γ a})
/-- 改写后证明属于idealAux_21。 -/
lemma idealIffSupport_3 {B : ℕ} {P : psIdl S fun _ : κ => m + 1} :
    P ∈ idealAux_21 p m Γ κ S B ↔ ∀ a ∈ P.support, B ≤ index p m Γ a := by
  unfold idealAux_21
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine le_trans hb ?_
  unfold index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _
/-- 用反证法证明系数为零。 -/
lemma coeffEqZero_8 {B : ℕ} {P : psIdl S fun _ : κ => m + 1}
    (hP : P ∈ idealAux_21 p m Γ κ S B) {I : ProjH fun _ : κ => m + 1} (hI : index p m Γ I < B) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (idealIffSupport_3.mp hP I (mem_support_iff.mpr h)) (not_le.mpr hI)
/-- 改写后证明和式恒等式。 -/
lemma indexEq (a b : ProjH fun _ : κ => m + 1) :
    index p m Γ (a + b) = index p m Γ a + index p m Γ b := by
  unfold index; rw [map_add]
/-- 由整数约束推出index为正。 -/
lemma indexPos [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {a : ProjH fun _ : κ => m + 1}
    (ha : a ≠ 0) : 0 < index p m Γ a := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp ha
  unfold index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun v => a v • (p ^ v.1.2 * (Γ - 2 * v.1.2))) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hvAux))
  have h2 : v.1.2 < m + 1 := v.2
  have : 0 < Γ - 2 * v.1.2 := by omega
  have hv' : a v ≠ 0 := by simpa using hvAux
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv')
    (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) this)
/-- 要求index的上界。 -/
def SupportIndexCond (p m Γ : ℕ) {κ S : Type} [CommRing S] (w : ℕ) (P : psIdl S fun _ : κ => m + 1) :
    Prop :=
  ∀ a ∈ P.support, w ≤ index p m Γ a
/-- 改写后证明SupportIndexCond。 -/
lemma SupportIndexCond.mul {a b : ℕ} {P P' : psIdl S fun _ : κ => m + 1}
    (hP : SupportIndexCond p m Γ a P) (hP' : SupportIndexCond p m Γ b P') :
        SupportIndexCond p m Γ (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [indexEq]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)
/-- 用归纳法证明SupportIndexCond。 -/
lemma SupportIndexCond.pow {a : ℕ} {P : psIdl S fun _ : κ => m + 1} (hP : SupportIndexCond p m Γ a P)
    (n : ℕ) : SupportIndexCond p m Γ (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro c hc
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP
/-- 改写后证明SupportIndexCond。 -/
lemma memSupportIffConstantCoeffEq_2 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : psIdl S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) : SupportIndexCond p m Γ 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact indexPos hΓ this
/-- 改写后证明属于idealAux_21。 -/
lemma powMemIdeal_3 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : psIdl S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) (B : ℕ) : P ^ B ∈ idealAux_21 p m Γ κ S B := by
  rw [idealIffSupport_3]
  intro a ha
  have := ((memSupportIffConstantCoeffEq_2 (p := p) hΓ hP).pow B) a ha
  simpa using this
/-- 改写后证明IsUnit。 -/
private lemma isUnitIdeal [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {B : ℕ}
    {b : psIdl S fun _ : κ => m + 1} (hb : IsUnit (constantCoeff b)) :
    IsUnit (Ideal.Quotient.mk (idealAux_21 p m Γ κ S B) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealAux_21 p m Γ κ S B) (C (constantCoeff b))) :=
    hb.map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealAux_21 p m Γ κ S B) (b - C (constantCoeff b))) :=
    ⟨B, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact powMemIdeal_3 hΓ (by simp) B⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this
end NumFieldFiniteDimensional_2
section Vanishing
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
/-- 取submodAux_406为if 0 ≤ z then ⊤ else ⊥。 -/
def submodAux_406 (K S : Type) [Field K] [CommRing S] [Algebra K S] (z : ℤ) : Submodule K S :=
  if 0 ≤ z then ⊤ else ⊥
/-- 由整数约束推出Monotone。 -/
lemma monotoneSubmod_6 : Monotone (submodAux_406 K S) := by
  intro a b hab
  unfold submodAux_406
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact bot_le
  · exact le_rfl
/-- 化简后证明属于submodAux_406。 -/
lemma submodMembership_113 : (1 : S) ∈ submodAux_406 K S 0 := by
  simp [submodAux_406]
/-- 由整数约束推出乘积的上界。 -/
lemma submodBound_65 (a b : ℤ) : submodAux_406 K S a * submodAux_406 K S b ≤ submodAux_406 K S (a + b) := by
  unfold submodAux_406
  split_ifs with ha hb hab hab <;> simp_all
  omega
/-- 用幂运算定义wittVector_38。 -/
def wittVector_38 (p m Γ : ℕ) {κ : Type} (v : inrE fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)
/-- 化简后证明Finsupp.weight恒等式。 -/
lemma finsuppEqIndex_2 (I : ProjH fun _ : κ => m + 1) :
    Finsupp.weight (wittVector_38 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, wittVector_38, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]
/-- 由整数约束推出两项为零。 -/
lemma sEqZero_4 {z : ℤ} {s : S} (h : s ∈ submodAux_406 K S z) (hz : z < 0) :
    s = 0 := by
  unfold submodAux_406 at h
  rw [if_neg (by omega)] at h
  exact (Submodule.mem_bot K).mp h
end Vanishing
section Error
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
/-- 要求属于submodAux_406。 -/
def CardFilterCardCond (p m Γ : ℕ) (K : Type) {S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (γ : ℤ) (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submodAux_406 K S (Finsupp.weight (wittVector_38 p m Γ) I - p ^ j * (γ - 2 * j))
/-- 由多项式不等式推出CardFilterCardCond。 -/
lemma wittVectorMapCoeff (a : WittVector p S) :
    CardFilterCardCond p m Γ K (κ := κ) 0 (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) a) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with h
  · subst h
    unfold submodAux_406
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [map_zero, zero_sub]
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  · exact Submodule.zero_mem _
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
lemma aevalIdEqZero (v : inrE fun _ : κ => m + 1) :
    (aevalId p (fun _ : κ => m + 1) S v.1.1).coeff v.1.2 = X v := by
  simp only [aevalId, WittVector.coeff_mk, dif_pos v.2]
  rfl
/-- 由整数约束推出CardFilterCardCond。 -/
lemma aevalEqElimInr (hΓ : 2 * m + 2 ≤ Γ) (o : κ) :
    CardFilterCardCond p m Γ K (κ := κ) Γ (aevalId p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  obtain ⟨v, hvAux⟩ : ∃ v : inrE fun _ : κ => m + 1, v.1 = (o, j) :=
    ⟨⟨(o, j), Nat.lt_succ_of_le hj⟩, rfl⟩
  have ho : o = v.1.1 := by rw [hvAux]
  have hOneBound_32 : j = v.1.2 := by rw [hvAux]
  rw [ho, hOneBound_32, aevalIdEqZero v, coeff_X']
  split_ifs with h
  · subst h
    unfold submodAux_406
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, one_smul, wittVector_38]
      have h2 : 2 * v.1.2 ≤ Γ := by have := v.2; simp at this; omega
      push_cast [Nat.cast_sub h2]
      simp
  · exact Submodule.zero_mem _
/-- 由整数约束推出系数为零。 -/
lemma CardFilterCardCond.coeffEqZero2 {γ : ℤ} {a : WittVector p (psIdl S fun _ : κ => m + 1)}
    (h : CardFilterCardCond p m Γ K γ a) {j : ℕ} (hj : j ≤ m) {I : ProjH fun _ : κ => m + 1}
    (hI : (index p m Γ I : ℤ) < p ^ j * (γ - 2 * j)) : (a.coeff j).coeff I = 0 := by
  refine sEqZero_4 (h j hj I) ?_
  rw [finsuppEqIndex_2]
  omega
include K in
/-- 用归纳法证明属于idealAux_21。 -/
lemma wittVectorMemIdeal (hSub : PhaseSurjectiveSurjectivePhaseData) (hΓ : 2 * m + 2 ≤ Γ) (o : κ)
    (b : WittVector p S) (n B : ℕ) (hn : B < n) {j : ℕ} (hj : j ≤ m) :
    ((-(WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) b * aevalId p (fun _ : κ => m + 1) S o)) ^
      n).coeff j ∈ idealAux_21 p m Γ κ S B := by
  obtain ⟨haddAux, hmul, -⟩ := hSub p m K S κ (submodAux_406 K S) (wittVector_38 p m Γ) monotoneSubmod_6
    submodMembership_113 submodBound_65
  have hh : CardFilterCardCond p m Γ K (κ := κ) Γ
      (-(WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) b * aevalId p
          (fun _ : κ => m + 1) S o)) := by
    have := hmul 0 Γ _ _ (wittVectorMapCoeff (K := K) (Γ := Γ) b) (aevalEqElimInr (K := K) (S := S) hΓ o)
    rw [zero_add] at this
    exact (haddAux _ _ _ this this).2
  have hpowA : ∀ r : ℕ, CardFilterCardCond p m Γ K (κ := κ) ((r : ℤ) * Γ)
      ((-(WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) b * aevalId p (fun _ : κ => m + 1) S o)) ^
        r) := by
    intro r
    induction r with
    | zero =>
      have := wittVectorMapCoeff (K := K) (Γ := Γ) (m := m) (κ := κ) (1 : WittVector p S)
      simpa using this
    | succ r ih =>
      have := hmul _ _ _ _ ih hh
      rw [pow_succ, show (((r + 1 : ℕ) : ℤ) * Γ) = (r : ℤ) * Γ + Γ by push_cast; ring]
      exact this
  rw [idealIffSupport_3]
  intro I hI
  by_contra hlt
  push Not at hlt
  refine (mem_support_iff.mp hI) ((hpowA n).coeffEqZero2 hj ?_)
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h2 : (n : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (2 * j + 2 : ℤ) ≤ Γ := by exact_mod_cast (by omega : 2 * j + 2 ≤ Γ)
    have hn0Aux : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h3 : (index p m Γ I : ℤ) < n := by exact_mod_cast (by omega : index p m Γ I < n)
  have h4 : (0 : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  nlinarith
end Error
section EtaleCoord
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι : Type} [CommRing S]
/-- 用外延性验证rowAux的等价刻画。 -/
private lemma wittVectorIff {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    rowAux n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this
/-- 用外延性验证WittVector.truncate为零。 -/
lemma wittVectorEqZero_6 {A : Type} [CommRing A] {n : ℕ} {a : WittVector p A}
    (h : ∀ j < n, a.coeff j = 0) : WittVector.truncate n a = 0 := by
  ext j
  rw [WittVector.coeff_truncate, h j j.2]
  simp
/-- 整理多项式得幂恒等式。 -/
lemma algebraMapEq_37 {R : Type} [CommRing R] (X U U' E T P G : R) (a b : ℕ)
    (hx : X * U ^ b = U ^ a * U') (hg : T * P = G) :
    X * (P ^ a * T ^ b) * E * (U * P) ^ b = (U * P) ^ a * (U' * E) * G ^ b := by
  rw [← hg, mul_pow, mul_pow, mul_pow]
  calc X * (P ^ a * T ^ b) * E * (U ^ b * P ^ b) = (X * U ^ b) * P ^ a * E * (T ^ b * P ^ b) := by
        ring
    _ = _ := by rw [hx]; ring
/-- 改写后证明C'。 -/
lemma wittVectorAevalEq_8 (x u' : Pt p ι S) (u u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hu : u * u₁ = 1) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (l : ι) :
    let C' := WittVector.map (C : S →+* psIdl S fun _ : Option ι => m + 1)
    let h := (δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) * C' u₁ *
      aevalId p (fun _ : Option ι => m + 1) S none
    wittVectorWittVector p m x u₁ e δ n l *
        (C' u + (δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) * aevalId p
            (fun _ : Option ι => m + 1) S none) ^ (-e l).toNat =
      (C' u + (δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) * aevalId p
          (fun _ : Option ι => m + 1) S none) ^ (e l).toNat *
        (C' (u' l) * (1 + aevalId p (fun _ : Option ι => m + 1) S (some l))) *
        (1 - (-h) ^ n) ^ (-e l).toNat := by
  intro C' h
  have hU : C' u + (δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) * aevalId p
      (fun _ : Option ι => m + 1) S none = C' u * (1 + h) := by
    have : C' u * C' u₁ = 1 := by rw [← map_mul, hu, map_one]
    simp only [h]
    linear_combination (-(δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) * aevalId p
        (fun _ : Option ι => m + 1) S none) * this
  have hx : C' (x l) * C' u ^ (-e l).toNat = C' u ^ (e l).toNat * C' (u' l) := by
    rw [← map_pow, ← map_mul, hxu l, map_mul, map_pow]
  have hg : (∑ i ∈ Finset.range n, (-h) ^ i) * (1 + h) = 1 - (-h) ^ n := by
    have := mul_neg_geom_sum (-h) n
    rw [sub_neg_eq_add] at this
    rw [mul_comm, this]
  rw [hU]
  exact algebraMapEq_37 _ _ _ _ _ _ _ _ _ hx hg
end EtaleCoord
section FinalStage
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
/-- 由comp构造wittVector_83。 -/
def wittVector_83 (p m : ℕ) [Fact p.Prime] (S κ : Type) [CommRing S] :
    WittVector p (psIdl S fun _ : κ => m + 1) →+* S :=
  MvPolynomial.constantCoeff.comp WittVector.constantCoeff
/-- 化简后证明wittVector_83恒等式。 -/
lemma wittVectorEqCoeff_26 {κ : Type} (a : WittVector p S) :
    wittVector_83 p m S κ (WittVector.map C a) = a.coeff 0 := by
  simp [wittVector_83, WittVector.constantCoeff_apply, WittVector.map_coeff]
/-- 改写后证明和式为零。 -/
lemma wittVectorEqZero_7 {κ : Type} (o : κ) :
    wittVector_83 p m S κ (aevalId p (fun _ : κ => m + 1) S o) = 0 := by
  obtain ⟨v, hvAux⟩ : ∃ v : inrE fun _ : κ => m + 1, v.1 = (o, 0) := ⟨⟨(o, 0), Nat.succ_pos m⟩, rfl⟩
  have ho : o = v.1.1 := by rw [hvAux]
  have h0 : (0 : ℕ) = v.1.2 := by rw [hvAux]
  simp only [wittVector_83, RingHom.comp_apply, WittVector.constantCoeff_apply]
  rw [ho, h0, aevalIdEqZero v, constantCoeff_X]
/-- 改写后证明属于Finset.range。 -/
lemma rangeEqOne_2 {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (0 : A) ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h
/-- 化简后证明wittVector_83恒等式。 -/
lemma wittVectorEqCoeff_28 (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hn : 0 < n) (l : ι) :
    wittVector_83 p m S (Option ι) (wittVectorWittVector p m x u₁ e δ n l) = (x l).coeff 0 := by
  simp only [wittVectorWittVector, wittVector_24, map_mul, map_add, map_pow, map_sum, map_neg,
    map_one, wittVectorEqCoeff_26, wittVectorEqZero_7, mul_zero, add_zero, neg_zero, one_pow, one_mul,
    mul_one, rangeEqOne_2 hn]
end FinalStage
section Identity
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι]
/-- 逐点定义wittVector_64。 -/
def wittVector_64 (p m : ℕ) [Fact p.Prime] {S : Type} (ι : Type) [CommRing S] (u : WittVector p S)
    (δ : ℕ) : WittVector p (psIdl S fun _ : Option ι => m + 1) :=
  WittVector.map C u + (δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) *
    aevalId p (fun _ : Option ι => m + 1) S none
/-- 逐点定义wittVectorAevalEq_6。 -/
def wittVectorAevalEq_6 (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (u' : Pt p ι S) :
    Pt p ι (psIdl S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (u' l) * (1 + aevalId p (fun _ : Option ι => m + 1) S (some l))
/-- 以求和定义coeffRange。 -/
def coeffRange (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (n : ℕ) (t : Pt p ι S) :
    ι → psIdl S fun _ : Option ι => m + 1 := fun l =>
  C ((t l).coeff 0) * ∑ i ∈ Finset.range n,
      (-(aevalId p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ i
omit [CharP K p] [Fintype ι] in
/-- 改写后证明ev恒等式。 -/
lemma depEq_36 {T T' : Type} [CommRing T] [Algebra K T] [CommRing T'] [Algebra K T']
    {dep : ι → ℕ} (f : T →ₐ[K] T') (x : Pt p ι T) (Q : psIdl K dep) :
    f (ev K dep x Q) = ev K dep (Pt.map f.toRingHom x) Q := by
  unfold ev Pt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1
/-- 逐点验证系数恒等式。 -/
lemma idealEq_24 (hSub : PhaseSurjectiveSurjectivePhaseData) (hΓ : 2 * m + 2 ≤ Γ) {B n : ℕ} (hn : B < n)
    (Q : MatCoeffCarrier K (m + 1) ι) (D N ε : ℕ) (e : ι → ℤ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : Pt p ι S) (u u₁ : WittVector p S) (δ : ℕ) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0) :
    Ideal.Quotient.mk (idealAux_21 p m Γ (Option ι) S B)
        ((wittVector_64 p m ι u δ).coeff 0 ^ (N * p ^ m) * arithmeticFixedDegree_2 p m Q x u₁ e δ n) =
      Ideal.Quotient.mk (idealAux_21 p m Γ (Option ι) S B)
        ((∏ l, (wittVectorWittVector p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) *
          ev K _ (Sum.elim (fun o : Option ι => o.elim (wittVector_64 p m ι u δ) (wittVectorAevalEq_6 p m u'))
            fun l => WittVector.teichmuller p (coeffRange p m n t l)) R) := by
  set J := idealAux_21 p m Γ (Option ι) S B with hJA
  set mk := Ideal.Quotient.mk J with hmkImpl
  have hn0Aux : 0 < n := by omega
  have hzeroA : ∀ w : WittVector p (psIdl S fun _ : Option ι => m + 1),
      constantCoeff (w.coeff 0) = wittVector_83 p m S (Option ι) w := fun w => rfl
  have hxU : ∀ l, IsUnit ((Pt.map mk (wittVectorWittVector p m x u₁ e δ n) l).coeff 0) := fun l => by
    rw [Pt.map, WittVector.map_coeff]
    exact isUnitIdeal hΓ (by
        rw [hzeroA, wittVectorEqCoeff_28 _ _ _ _ _ hn0Aux]; exact hx l)
  have hAddGt : IsUnit ((WittVector.map mk (wittVector_64 p m ι u δ)).coeff 0) := by
    rw [WittVector.map_coeff]
    refine isUnitIdeal hΓ ?_
    rw [hzeroA]
    simp only [wittVector_64, map_add, map_mul, map_natCast, wittVectorEqCoeff_26, wittVectorEqZero_7, mul_zero,
        (add_zero)]
    exact hu0
  have hAevalEqEq_17 : ∀ l, ((-(aevalId p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n) ∈ J :=
      fun l => by
    have hc : constantCoeff (-(aevalId p (fun _ : Option ι => m + 1) S (some l)).coeff 0) = 0 := by
      rw [map_neg, hzeroA, wittVectorEqZero_7, neg_zero]
    rw [show n = B + (n - B) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (powMemIdeal_3 hΓ hc B)
  have htU : ∀ l, mk (coeffRange p m n t l) * (Pt.map mk (wittVectorAevalEq_6 p m u') l).coeff 0 =
      (WittVector.map mk (wittVector_64 p m ι u δ)).coeff 0 ^ ε := fun l => by
    have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
      have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
      simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
      exact this
    rw [Pt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow]
    have hg : coeffRange p m n t l * (wittVectorAevalEq_6 p m u' l).coeff 0 =
        C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) *
          (-(aevalId p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n := by
      simp only [coeffRange, wittVectorAevalEq_6, WittVector.mul_coeff_zero, WittVector.add_coeff_zero,
        WittVector.one_coeff_zero, WittVector.map_coeff]
      rw [← h0, map_mul]
      have := mul_neg_geom_sum (-(aevalId p (fun _ : Option ι => m + 1) S (some l)).coeff 0) n
      rw [sub_neg_eq_add] at this
      linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
    rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (hAevalEqEq_17 l), mul_zero, sub_zero]
    rcases hεδ with h | h
    · simp [h]
    · simp [wittVector_64, h, WittVector.map_coeff]
  have hRow : ∀ l, rowAux (m + 1) (Pt.map mk (wittVectorWittVector p m x u₁ e δ n) l *
      WittVector.map mk (wittVector_64 p m ι u δ) ^ (-e l).toNat)
      (WittVector.map mk (wittVector_64 p m ι u δ) ^ (e l).toNat * Pt.map mk (wittVectorAevalEq_6 p m u') l) :=
      fun l => by
    have hrel := wittVectorAevalEq_8 (m := m) x u' u u₁ e δ n hu hxu l
    have hh : (δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) * WittVector.map C u₁ *
        aevalId p (fun _ : Option ι => m + 1) S none =
        WittVector.map C ((δ : WittVector p S) * u₁) * aevalId p
            (fun _ : Option ι => m + 1) S none := by
      rw [map_mul, map_natCast]
    have hEvalEq_2 : wittVectorWittVector p m x u₁ e δ n l * wittVector_64 p m ι u δ ^ (-e l).toNat =
        wittVector_64 p m ι u δ ^ (e l).toNat * wittVectorAevalEq_6 p m u' l *
          (1 - (-(WittVector.map C ((δ : WittVector p S) * u₁) *
            aevalId p (fun _ : Option ι => m + 1) S none)) ^ n) ^ (-e l).toNat := by
      rw [← hh]; exact hrel
    have hg0 : WittVector.truncate (m + 1) (WittVector.map mk
        ((-(WittVector.map C ((δ : WittVector p S) * u₁) *
          aevalId p (fun _ : Option ι => m + 1) S none)) ^ n)) = 0 := by
      apply wittVectorEqZero_6
      intro j hj
      rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact wittVectorMemIdeal (K := K) hSub hΓ none _ n B hn (Nat.le_of_lt_succ hj)
    rw [wittVectorIff]
    simp only [Pt.map]
    rw [← map_pow, ← map_mul, hEvalEq_2, ← map_pow, ← map_mul, map_mul (WittVector.map mk),
      map_mul (WittVector.truncate (m + 1)), map_pow (WittVector.map mk),
      map_pow (WittVector.truncate (m + 1)), map_sub (WittVector.map mk),
      map_sub (WittVector.truncate (m + 1)), map_one, map_one, hg0, sub_zero, one_pow, mul_one]
  have key := hR ((psIdl S fun _ : Option ι => m + 1) ⧸ J) (Pt.map mk (wittVectorWittVector p m x u₁ e δ n))
    (Pt.map mk (wittVectorAevalEq_6 p m u')) (WittVector.map mk (wittVector_64 p m ι u δ))
    (fun l => mk (coeffRange p m n t l)) hxU hAddGt htU hRow
  have hIdealEqRingHom : (Ideal.Quotient.mkₐ K J).toRingHom = mk := RingHom.ext fun _ => rfl
  have e1 : ev K _ (Pt.map mk (wittVectorWittVector p m x u₁ e δ n)) Q =
      mk (arithmeticFixedDegree_2 p m Q x u₁ e δ n) := by
    rw [arithmeticFixedDegree_2, ← hIdealEqRingHom, ← depEq_36]; rfl
  have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk (wittVector_64 p m ι u δ))
      (Pt.map mk (wittVectorAevalEq_6 p m u'))) fun l => WittVector.teichmuller p (mk (coeffRange p m n t l))) R =
      mk (ev K _ (Sum.elim (fun o : Option ι => o.elim (wittVector_64 p m ι u δ) (wittVectorAevalEq_6 p m u'))
        fun l => WittVector.teichmuller p (coeffRange p m n t l)) R) := by
    refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R)
        (funext fun z => ?_))
      (depEq_36 (Ideal.Quotient.mkₐ K J) _ R).symm
    rw [hIdealEqRingHom]
    rcases z with (_ | l) | l
    · rfl
    · rfl
    · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
      rw [WittVector.map_teichmuller]
  rw [e1, e2] at key
  simpa only [map_mul, map_pow, map_prod, Pt.map, WittVector.map_coeff] using key
end Identity
end ConstantCoeffApplyTeichmullerTheory
end Arithmetic.FixedDegree
end
end

/- P.M45656 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
namespace Arithmetic.FixedDegree.CardCondLenCondCond_3.NumHt
/-- 要求和式的上界。 -/
def TowerConstsAux (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z
/-- 改写后证明幂恒等式。 -/
theorem powEq_321 (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]
/-- 由h.trans推出TowerConstsAux。 -/
theorem TowerConstsAux.mono {z z' x : ℕ} (h : TowerConstsAux z x) (hz : z ≤ z') : TowerConstsAux z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))
/-- 由hy推出TowerConstsAux。 -/
theorem TowerConstsAux.lam2 {z x y : ℕ} (h : TowerConstsAux z x) (hy : y ≤ x) : TowerConstsAux z y :=
  (Nat.add_le_add_right hy 2).trans h
/-- 由多项式不等式推出TowerConstsAux。 -/
theorem TowerConstsAux.add {z a b : ℕ} (ha : TowerConstsAux z a) (hb : TowerConstsAux z b) : TowerConstsAux (z + 1) (a + b) := by
  unfold TowerConstsAux at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := powEq_321          z
/-- 由多项式不等式推出TowerConstsAux。 -/
theorem TowerConstsAux.mul {z a b : ℕ} (ha : TowerConstsAux z a) (hb : TowerConstsAux z b) : TowerConstsAux (z + 1) (a * b) := by
  unfold TowerConstsAux at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := powEq_321          z
/-- 由多项式不等式推出TowerConstsAux。 -/
theorem TowerConstsAux.pow {z a e w : ℕ} (ha : TowerConstsAux z a) (he : e + 2 ≤ 2 ^ w) : TowerConstsAux (z + w) (a ^ e) := by
  unfold TowerConstsAux at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]
/-- 由整数约束推出TowerConstsAux。 -/
theorem TowerConstsAux.towerConstants_10 {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    TowerConstsAux z a := by
  unfold TowerConstsAux
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz
/-- 由lt_two_pow_self推出和式的上界。 -/
theorem addLeLog_4 (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
/-- 用归纳法证明幂的上界。 -/
theorem powStrictBound_23 {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
/-- 由整数约束推出幂的上界。 -/
theorem factorialLePow_11 {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (addLeLog_4 _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm
/-- 由多项式不等式推出幂的上界。 -/
theorem factorialBound_27 {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
theorem indicatorEqBound_2 {K k L s r submodSubfield_4 l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : submodSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submodSubfield_4) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ submodSubfield_4 ∧ 80 * (K + 1) ^ 4 * submodSubfield_4 ≤ l ∧
      K * (10 * K + 15 + submodSubfield_4) + 1 ≤ l ∧ submodSubfield_4 + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have hFactorialBoundEq := factorialBound_27 hs
  have hSubmodSubfieldEq_5 : 40 * (K + 1) ^ 2 ≤ submodSubfield_4 := by omega
  have extAux_14 : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hSubmodSubfieldEqBy_2 : 80 * (K + 1) ^ 4 * submodSubfield_4 ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * submodSubfield_4 = 80 * 1 * (K + 1) ^ 4 * 1 * submodSubfield_4 := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submodSubfield_4 := by    gcongr; all_goals omega
  clear hl
  have hIsIntegralEq : 10 * K + 15 ≤ submodSubfield_4 := by nlinarith
  have h1 : K * (10 * K + 15 + submodSubfield_4) ≤ K * (2 * submodSubfield_4) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * submodSubfield_4) + 1 ≤ 80 * (K + 1) ^ 4 * submodSubfield_4 := by nlinarith
  have h3 : submodSubfield_4 ≤ (K + 1) ^ 4 * submodSubfield_4 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ submodSubfield_4 := by nlinarith
  refine ⟨hFactorialBoundEq, by omega, hSubmodSubfieldEq_5, hSubmodSubfieldEqBy_2, by omega, by linarith, by linarith, by linarith⟩
/-- 逐步推得幂的上界。 -/
theorem powBoundAux_769 (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (addLeLog_4 l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]
/-- 由多项式不等式推出和式的上界。 -/
theorem addLePow_61 {K l W : ℕ} (hKLeL : K ≤ l) (h10Aux : 10 * K + 10 ≤ l)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    W + 2 ≤ 2 ^ (3 * l + 1) := by
  have h1 : K * (l + 10 * K + 10) + 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := by
    have e : W = 2 ^ l * (K * (l + 10 * K + 10)) := by rw [hW]; ring
    generalize K * (l + 10 * K + 10) = X at e ⊢
    generalize 2 ^ l = P at e hp ⊢
    subst e
    nlinarith only [hp]
  calc W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := h2
    _ ≤ 2 ^ l * (2 * 2 ^ (2 * l)) := Nat.mul_le_mul_left _
        (h1.trans (by have := powBoundAux_769 l; omega))
    _ = 2 ^ (3 * l + 1) := by ring
/-- 由整数约束推出幂的上界。 -/
theorem powLeW {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega
/-- 由多项式不等式推出幂的上界。 -/
theorem powLeSubmodSubfield {K k L s submodSubfield_4 l : ℕ} (hKStrictBound : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : submodSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submodSubfield_4) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ submodSubfield_4 := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have hMidId3 : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ factorialLePow_11 hsK
  generalize hP : 2 ^ L = P at hKStrictBound
  have hL1Aux : L + 1 ≤ P := hP ▸ addLeLog_4 L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hSubmodSubfieldEq_3 : submodSubfield_4 ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * submodSubfield_4 ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have h6Aux : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have hG1Aux : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have hpowA : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (addLeLog_4 K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ hpowA
    _ = 2 ^ submodSubfield_4 := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf
/-- 由多项式不等式推出幂至少为一。 -/
theorem addLtCard {K k L s r submodSubfield_4 l D W T submodZMod_12 : ℕ} (hk : 0 < k) (hKStrictBound : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : submodSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submodSubfield_4) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + submodSubfield_4) + 1)
    (hyP : submodZMod_12 = K * (K * (10 * K + 15 + submodSubfield_4) + submodSubfield_4 + 5) + 3) :
    1 ≤ K ∧ submodSubfield_4 + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - submodSubfield_4 - 4) + submodZMod_12 ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (submodZMod_12 + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ submodSubfield_4 := by
  obtain ⟨hFactorialBoundEq, hK2, hSubmodSubfieldEq_5, hSubmodSubfieldEqBy_2, hIsIntegralEq_5, hy4Aux, hKInclusion, hLogEqLogNonneg_6⟩ := indicatorEqBound_2 (L := L) hk hs hr hK hyA hl
  have hKLeL : K ≤ l := by nlinarith only [hKInclusion, hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := powLeW (by omega) hW
  refine ⟨by omega, hy4Aux, ?_, ?_, ?_, ?_, ?_, ?_,
    powLeSubmodSubfield hKStrictBound (by omega) hK2 hFactorialBoundEq hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * submodSubfield_4), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [hIsIntegralEq_5]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (addLeLog_4 K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hKInclusion
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (submodSubfield_4 + 4) := ⟨l - (submodSubfield_4 + 4), by omega⟩
    have hθ : l - submodSubfield_4 - 4 = l' := by omega
    have hNormLeK : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + submodSubfield_4) + submodSubfield_4 + 5) hNormLeK
    rw [hT, hθ, hyP, hl']
    nlinarith only [this]
  · have h1 : submodZMod_12 + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * submodSubfield_4 := by rw [hyP]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (submodZMod_12   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * submodSubfield_4)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have h10Aux : 10 * K + 15 ≤ l := by
            nlinarith only [hIsIntegralEq_5, hK2, Nat.zero_le (K * K), Nat.zero_le (K * submodSubfield_4)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := powStrictBound_23 hLogEqLogNonneg_6
/-- 由ha.add推出TowerConstsAux。 -/
theorem TowerConstsAux.addmem {z z' a b : ℕ} (ha : TowerConstsAux z a) (hb : TowerConstsAux z' b) (hz : z' ≤ z) :
    TowerConstsAux (z + 1) (a + b) :=
  ha.add (hb.mono hz)
/-- 由h.trans推出和式的上界。 -/
theorem addLePow_69 {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)
/-- 由多项式不等式推出和式的上界。 -/
theorem addLePow_117 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (ha2Aux : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith
/-- 由多项式不等式推出和式的上界。 -/
theorem addLePow_56 {K l D W Y : ℕ} (hK : 1 ≤ K) (frameAux_25 : D + 5 ≤ 2 ^ l)
    (hW2Impl : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := addLeLog_4 K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have hE1 : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have hE2Aux : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left hW2Impl _
          _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
      have h' := Nat.one_le_two_pow (n := (3 * l + 1) * (4 * K))
      rw [pow_succ]; omega
    have h2 : (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ (3 * K + 6) := by
      have h3 : (K + 2) ^ 3 ≤ 2 ^ (3 * K + 3) := by
        rw [show 3 * K + 3 = (K + 1) * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hK2 3
      have h4 : (K + 2) * (5 * (K + 1) ^ 2) ≤ 5 * (K + 2) ^ 3 := by nlinarith
      calc (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ 3 * 2 ^ (3 * K + 3) := by omega
        _ = 2 ^ (3 * K + 6) := by rw [← pow_add]; ring_nf
    calc ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2))
        ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) * 2 ^ (3 * K + 6) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (12 * K * l + 7 * K + 7) := by rw [← pow_add]; ring_nf
  have hMap_3 : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    calc K * (K + 1) ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (by omega) hK1
      _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by omega)
  have hE : 2 ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ 12 * K * l + 7 * K + 7 by omega)
  calc Y + 2 ≤ 4 * 2 ^ (12 * K * l + 7 * K + 7) := by omega
    _ = 2 ^ (12 * K * l + 7 * K + 9) := by
      rw [show 12 * K * l + 7 * K + 9 = (12 * K * l + 7 * K + 7) + 2 from (by ring),
        pow_add 2 (12 * K * l + 7 * K + 7) 2]
      ring
/-- 由多项式不等式推出幂的上界。 -/
theorem powLeFactorial_4 {K k L s submodSubfield_4 l : ℕ} (hk : 0 < k) (hyA : submodSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submodSubfield_4) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ factorialAux_16 K k L s := by
  unfold factorialAux_16
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have h6Aux : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have hSubmodSubfieldEq_3 : submodSubfield_4 ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have logAux_156 : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * submodSubfield_4 ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ logAux_156 ⊢
  have hKLeL : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) logAux_156
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have hMulDistinct_2 : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at hKLeL hQR hMulDistinct_2 ⊢
  nlinarith only [hKLeL, hQR, hMulDistinct_2, hQ, logAux_156]
/-- 由ha.mul推出TowerConstsAux。 -/
theorem TowerConstsAux.mulLeMax {z z' a b : ℕ} (ha : TowerConstsAux z a) (hb : TowerConstsAux z' b) (hz : z' ≤ z) :
    TowerConstsAux (z + 1) (a * b) :=
  ha.mul (hb.mono hz)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_908 (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := powBoundAux_769 l; norm_num; omega
/-- 由多项式不等式推出幂的上界。 -/
theorem towerA {K k L s r submodSubfield_4 l D W sa8 G2 mvPolynomialInl maxAux_7 Y equivFinAux : ℕ} (hk : 0 < k) (hKStrictBound : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : submodSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submodSubfield_4) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (monicAux_33 : sa8 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (hG2Aux : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (hSmSF2 : mvPolynomialInl = s + r + D + W + (l + K * (10 * K + 15 + submodSubfield_4) + 1) + sa8 + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (hMaxEqAdd : maxAux_7 = (mvPolynomialInl + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (constantH : equivFinAux = (maxAux_7 + 2) ^ 100 + Y) :
    (equivFinAux + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ factorialAux_16 K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
             2 ^ factorialAux_16 K k L s := by
  obtain ⟨-, hK2, -, -, hIsIntegralEq_5, -, hKInclusion, hLogEqLogNonneg_6⟩ := indicatorEqBound_2 (L := L) hk hs hr hK hyA hl
  have hKLeL : K ≤ l := by nlinarith only [hKInclusion, hK2]
  have h10Aux : 10 * K + 15 ≤ l := by nlinarith
                                         only [hIsIntegralEq_5, hK2, Nat.zero_le (K * K), Nat.zero_le (K * submodSubfield_4)]
  have hW2Impl := addLePow_61 hKLeL (by omega) hW
  have hWl := powLeW (by omega) hW
  have isUnitAux_123 : 2 * l ≤ 2 ^ l := by
    have := powStrictBound_23 hLogEqLogNonneg_6
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have frameAux_25 : D + 5 ≤ 2 ^ l := by omega
  have hMvPolyPrimeCompl : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have hz1Aux : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (addLeLog_4 z)
  have rangeEq_4 : TowerConstsAux z W := TowerConstsAux.towerConstants_10 (X := 3 * l + 1) (by omega) (by omega) (hz1Aux _ (by omega))
  have forAllDataIntegralBound : ∀ a, a ≤ W → TowerConstsAux z a := fun a ha => rangeEq_4.lam2 ha
  have t2 : TowerConstsAux z 2 := TowerConstsAux.towerConstants_10 (X := 1) (by norm_num) le_rfl (hz1Aux 1 (by omega))
  have hTowerConstantsEqBy_4 : TowerConstsAux z sa8 := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have hSubalgebraEq_12 : sa8 ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc sa8 ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            monicAux_33.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have hHahnSeriesEq : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have hl2Aux : l + 2 ≤ 2 ^ (l + 1) := addLeLog_4 (l + 1)
    refine TowerConstsAux.towerConstants_10 hSubalgebraEq_12 (Nat.mul_pos (by omega) hHahnSeriesEq)
        (addLePow_69 (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at hHahnSeriesEq ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [hHahnSeriesEq]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ hl2Aux
  have hTowerConstantsEqBy : TowerConstsAux z G2 := by
    have hPowEqPowLePowRight_3 : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := addLePow_117 (a := W + 2) (b := 2 ^ 2 ^ L) hW2Impl le_rfl (by omega) hPowEqPowLePowRight_3
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have hFinrankEqBy_3 : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            hG2Aux.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine TowerConstsAux.towerConstants_10 hFinrankEqBy_3 (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (addLePow_69 (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (addLeLog_4 (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have hTowerConstantsEqBy_2 : TowerConstsAux z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left hW2Impl _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine TowerConstsAux.towerConstants_10 hb (Nat.mul_pos (by omega) (by omega))
        (addLePow_69 (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := powBoundAux_908 l
    nlinarith only [h1, h2]
  have hTowerConstantsEq : TowerConstsAux z (2 ^ 2 ^ L) :=
    TowerConstsAux.towerConstants_10 le_rfl Nat.one_le_two_pow (addLePow_69 (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : TowerConstsAux (z + 8) mvPolynomialInl := by
    rw [hSmSF2]
    have := (((((((forAllDataIntegralBound s (by omega)).addmem (forAllDataIntegralBound r (by omega)) le_rfl).addmem (forAllDataIntegralBound D (by omega))
        (by omega)).addmem
      rangeEq_4 (by omega)).addmem (forAllDataIntegralBound (l + K * (10 * K + 15 + submodSubfield_4) + 1) (by omega)) (by omega)).addmem hTowerConstantsEqBy_4
               (by omega)).addmem hTowerConstantsEqBy (by omega)).addmem hTowerConstantsEqBy_2
      (by omega)
    exact (this.addmem hTowerConstantsEq (by omega)).mono (by omega)
  have hTowerConstantsEqAddMem : TowerConstsAux (z + 9) (mvPolynomialInl + 2) := tX.addmem t2 (by omega)
  have hTowerConstantsEq_3 : TowerConstsAux (z + 9 + 5) ((mvPolynomialInl + 2) ^ 20) := hTowerConstantsEqAddMem.pow (by norm_num)
  have t10 : TowerConstsAux z 10 := TowerConstsAux.towerConstants_10 (X := 4) (by norm_num) (by norm_num) (hz1Aux 4 (by omega))
  have hTowerConstantsEqBy_3 : TowerConstsAux z (2 ^ 2 ^ L + 1) := by
    refine TowerConstsAux.towerConstants_10 (X := 2 ^ L + 1) ?_ (by omega)
        (addLePow_69 (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have tendstoGtCoeff : TowerConstsAux z (2 ^ l) := TowerConstsAux.towerConstants_10 le_rfl (by omega) (hz1Aux l (by omega))
  have tB : TowerConstsAux (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (forAllDataIntegralBound _ (by omega))).mulLeMax hTowerConstantsEqBy_3 (by omega)).mulLeMax rangeEq_4 (by omega)
  have submodMembership_4 : TowerConstsAux (z + 17) maxAux_7 := by
    rw [hMaxEqAdd]
    exact (((hTowerConstantsEq_3.addmem tB (by omega)).addmem tendstoGtCoeff (by omega)).addmem tendstoGtCoeff (by omega)).mono (by omega)
  have hTowerConstantsEqSubmod : TowerConstsAux (z + 18 + 7) ((maxAux_7 + 2) ^ 100) := (submodMembership_4.addmem t2 (by omega)).pow (by norm_num)
  have hYbEqLam : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := addLePow_56 (by omega) frameAux_25 hW2Impl hY
  have algebraMapTrace : TowerConstsAux z Y := by
    refine TowerConstsAux.towerConstants_10 (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (addLePow_69 (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [hKLeL]
    have h2 := powBoundAux_908 l
    nlinarith only [h1, h2, hKLeL]
  have tFA : TowerConstsAux (z + 26) equivFinAux := by
    rw [constantH]; exact (hTowerConstantsEqSubmod.addmem algebraMapTrace (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hYbEqLam _
  have hM := powLeFactorial_4 hk hyA hl
  have hzMImpl : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ factorialAux_16 K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (equivFinAux + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left tFA _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ factorialAux_16 K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hzMImpl)
end Arithmetic.FixedDegree.CardCondLenCondCond_3.NumHt
end

/- P.M10652 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.SubIffFam.PrimeCharPCond_12
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace ConstantCoeffApplyTeichmullerTheory
/-- 逐点定义finsuppWeight_3。 -/
def finsuppWeight_3 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => p ^ v.1.2) a
/-- 由x.support构造depAux_53。 -/
def depAux_53 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (psIdl K dep) :=
  {x | ∀ a ∈ x.support, (finsuppWeight_3 p a : ℤ) ≤ γ}
/-- 由整数约束推出属于depAux_53。 -/
lemma mulMemDep_11 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : psIdl K dep} (hx : x ∈ depAux_53 p dep K γ) (hy : y ∈ depAux_53 p dep K δ) :
    x * y ∈ depAux_53 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold finsuppWeight_3 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega
/-- 由ha推出属于depAux_53。 -/
lemma depBound_6 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : psIdl K dep} (hx : x ∈ depAux_53 p dep K γ) (h : γ ≤ δ) : x ∈ depAux_53 p dep K δ :=
  fun a ha => (hx a ha).trans h
/-- 改写后证明属于depAux_53。 -/
lemma depMembership_20 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : inrE dep) :
    X v ∈ depAux_53 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 逐点定义dep4。 -/
def dep4 (p m : ℕ) (ζ μ K : Type) [Field K] :
    WVD.MulSubgroups (psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ depAux_53 p (fun _ : ζ => m + 1) K (γ + finsuppWeight_3 p b)}
    , add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [finsuppWeight_3]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := mulMemDep_11 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : finsuppWeight_3 p b = finsuppWeight_3 p b₁ + finsuppWeight_3 p b₂ := by rw [← hb]; unfold finsuppWeight_3; rw [map_add]
    rw [this, Nat.cast_add]
    linarith
/-- 由线性关系推出Monotone。 -/
lemma monotoneDep (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (dep4 p m ζ μ K).F :=
  fun _ _ h _ hP b => depBound_6 (hP b) (by linarith)
/-- 改写后证明属于dep4。 -/
lemma addMemDep_2 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : psIdl K fun _ : ζ => m + 1} (hc : c ∈ depAux_53 p _ K γ) :
    (C c : psIdl _ fun _ : μ => m + 1) ∈ (dep4 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppWeight_3] using hc a ha
  · simp at ha
/-- 改写后证明属于dep4。 -/
lemma addMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (v : inrE fun _ : μ => m + 1) :
    (X v : psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (dep4 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha
/-- 化简后证明WVD.AnalyticAtH。 -/
lemma univGt {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) (-1) m (aevalId p (fun _ : μ => m + 1) (psIdl K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := addMemDep (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : inrE fun _ : μ => m + 1)
  simpa using this
/-- 用归纳法证明属于Φ.F。 -/
lemma powMembership_4 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx
/-- 用归纳法证明属于Φ.F。 -/
lemma prodMembership_5 {S α : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 化简后证明属于depAux_53。 -/
lemma aevalEqMemDep {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aevalId p (fun _ : ζ => m + 1) K v).coeff j ∈ depAux_53 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := depMembership_20 (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h
/-- 清分母后证明幂恒等式。 -/
lemma powEqFinsupp {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : ProjH fun _ : ζ => m + 1) :
    idlEqP p 1 a * (p : ℝ) ^ m = finsuppWeight_3 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring
/-- 化简后证明幂恒等式。 -/
lemma finsuppEqFinsuppWeight {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v : inrE dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppWeight_3 p a : ℤ) := by
  simp only [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]
/-- 取elimInr_27为⟨(o, 0), Nat.succ_pos m⟩。 -/
def elimInr_27 (m : ℕ) {μ : Type} (o : μ) : inrE fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩
/-- 取elimInr_33为X (elimInr_27 m o)。 -/
def elimInr_33 (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : psIdl S fun _ : μ => m + 1 :=
  X (elimInr_27 m o)
/-- 化简后证明系数恒等式。 -/
lemma aevalEqEqBottom {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (aevalId p (fun _ : μ => m + 1) S o).coeff 0 = elimInr_33 m o := by
  simp [aevalId, WittVector.coeff_mk, elimInr_33, elimInr_27]
/-- 以求和定义rangeElimInr。 -/
def rangeElimInr (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    psIdl S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-elimInr_33 m o) ^ i
/-- 逐点定义elimWittVector_3。 -/
def elimWittVector_3 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    Pt p (Option ι ⊕ ι) (psIdl S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * aevalId p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + aevalId p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (rangeElimInr m b (t l) (some l))
/-- 化简后证明WittVector恒等式。 -/
lemma wittVectorEq_84 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp
/-- 逐点验证Pt.map恒等式。 -/
lemma mvPolyEqWittVector_2 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    Pt.map (MvPolynomial.map f) (elimWittVector_3 p m b δ u u' t) =
      elimWittVector_3 p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* psIdl S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [Pt.map, elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      wittEqEval2]
  · simp only [Pt.map, elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      wittEqEval2]
  · simp only [Pt.map, elimWittVector_3, Sum.elim_inr, WittVector.map_teichmuller, rangeElimInr,
      elimInr_33, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]
/-- 改写后证明ev恒等式。 -/
lemma wittVectorTruncateEq {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : rowAux (m + 1) u v) (hu' : ∀ l, rowAux (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : psIdl K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (elimWittVector_3 p m b δ u u' t) R = ev K _ (elimWittVector_3 p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, rowAux (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* psIdl S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← wittVectorIff]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply PrimeCharPCond_12.evalId5L
  rintro ((_ | l) | l)
  · rw [wittVectorIff]
    simp only [elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [wittVectorIff]
    simp only [elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl
/-- 改写后证明属于depAux_53。 -/
lemma depMembership_33 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : psIdl K dep) ∈ depAux_53 p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [finsuppWeight_3] using hγ
  · exact absurd rfl ha
/-- 改写后证明WVD.AnalyticAtH。 -/
lemma depWittVector_5 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (psIdl K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ depAux_53 p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := addMemDep_2 (μ := μ) (ha j hj)
  simpa using this
/-- 由monotoneDep推出属于dep4。 -/
lemma elimInrMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (elimInr_33 m o : psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (dep4 p m ζ μ K).F 0 :=
  monotoneDep p m ζ μ K (by norm_num) (addMemDep (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : inrE fun _ : μ => m + 1))
/-- 以乘积定义elimInr_24。 -/
def elimInr_24 (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : psIdl K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : psIdl S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m)) * ev K _ (elimWittVector_3 p m b δ u u' t) R
/-- 取aevalEq_149为aevalId p _ K。 -/
def aevalEq_149 (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    Pt p ((Option ι ⊕ ι) ⊕ Option ι × κ) (psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  aevalId p _ K
/-- 由多项式不等式推出属于smDep。 -/
lemma elimInrMemAdd {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : ProjH fun _ : Option ι => m + 1)
    (hJA : finsuppWeight_3 p J < (θ + 1) * p ^ m) :
    (elimInr_24 p m b δ D R (aevalEq_149 p m K ι κ (.inl (.inl none)))
      (fun l => aevalEq_149 p m K ι κ (.inl (.inl (some l))))
      (fun l => (aevalEq_149 p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      smDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := aevalEq_149 p m K ι κ with huniv
  have hΦ := monotoneDep p m ζ (Option ι) K
  set Φ := dep4 p m ζ (Option ι) K with depAux_147
  have hu1 : ∀ v : ζ, WVD.AnalyticAtH Φ 1 m (WittVector.map C (univ v)) := fun v =>
    depWittVector_5 _ 1 fun j hj => by
      have := aevalEqMemDep (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, WVD.AnalyticAtH Φ 2 m (WittVector.map C (univ v)) := fun v =>
    depWittVector_5 _ 2 fun j hj => depBound_6 (p := p) (x := (univ v).coeff j)
      (aevalEqMemDep (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, WVD.AnalyticAtH Φ 1 m (elimWittVector_3 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [elimWittVector_3, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [wittVectorEq_84 hδ, ← map_natCast (C : psIdl K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : psIdl K fun _ : ζ => m + 1)) ∈ depAux_53 p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* psIdl K fun _ : ζ => m + 1)]
        exact depMembership_33 _ (by norm_num)
      have h := (WVD.AnalyticAtH.lamVec (m := m) (p := p) (addMemDep_2 (μ := Option ι) hc)).mul
        (univGt (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [elimWittVector_3, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (univGt (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [elimWittVector_3, Sum.elim_inr]
      refine WVD.AnalyticAtH.lamVec ?_
      have ht0Aux : (univ (.inl (.inr l))).coeff 0 ∈ depAux_53 p (fun _ : ζ => m + 1) K 1 := by
        have := aevalEqMemDep (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := addMemDep_2 ht0Aux
      have hs : ∑ i ∈ Finset.range (b + 1), (-elimInr_33 m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => powMembership_4 _ (AddSubgroup.neg_mem _ (elimInrMemDep _)) i
      simpa [rangeElimInr] using Φ.mul ht hs
  have hG : ev K _ (elimWittVector_3 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WVD.MulSubgroups.mvPLeSupp Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine addMemDep_2 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [finsuppWeight_3]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [finsuppEqFinsuppWeight]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := powEqFinsupp (p := p) a
      have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hpmAux.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    prodMembership_5 _ _ _ fun l _ => powMembership_4 _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (elimInrMemDep _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [smDep, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := powEqFinsupp (p := p) a
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change idlEqP p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have h1Impl : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppWeight_3 p J := by exact_mod_cast h1
  have hJ' : (finsuppWeight_3 p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast hJA.le
  have : idlEqP p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hpmAux
/-- 由整数约束推出finsuppWeight_3的上界。 -/
lemma finsuppWeightLeIndex {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : ProjH fun _ : μ => m + 1) : finsuppWeight_3 p J ≤ index p m Γ J := by
  unfold finsuppWeight_3 index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have hvAux := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at hvAux; omega
/-- 改写后证明和式恒等式。 -/
lemma indexEq_2 {p : ℕ} {m Γ : ℕ} {ι : Type} (J : ProjH fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (elimInr_27 m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [elimInr_27, mul_comm]
/-- 用归纳法证明属于submodAux_17。 -/
lemma powMemMul_6 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ submodAux_17 p K n w d) (e : ℕ) : a ^ e ∈ submodAux_17 p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := hSLImpl p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring
/-- 改写后证明属于submodAux_17。 -/
lemma addMembership_4 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ submodAux_17 p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := hSLImpl p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this
/-- 清分母后证明属于submodAux_17。 -/
lemma coeffMemAdd_5 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : OfEquivEquivCond p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ submodAux_17 p K (m + 1) w c := by
  have h := powMemMul_6 hSLImpl (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring
end ConstantCoeffApplyTeichmullerTheory
end Arithmetic.FixedDegree
end
end

/- P.M67809 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace ConstantCoeffApplyTeichmullerTheory
/-- 用幂运算定义elimInr_54。 -/
def elimInr_54 (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : psIdl S fun _ : Option ι => m + 1 :=
  C r * elimInr_33 m none ^ p ^ m
/-- 改写后证明幂恒等式。 -/
lemma elimInrEq_9 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : psIdl S fun _ : Option ι => m + 1) * C a * elimInr_33 m none) ^ p ^ m =
      elimInr_54 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have hpmAux : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have integerAux_21 : ((δ : psIdl S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow hpmAux]
  rw [mul_pow, mul_pow, integerAux_21, elimInr_54, map_mul, map_pow, map_natCast]
/-- 改写后证明幂恒等式。 -/
lemma elimInrEq_8 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : psIdl S fun _ : Option ι => m + 1) * C a * elimInr_33 m none) ^ p ^ m =
      1 + elimInr_54 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, elimInrEq_9 hδ]
/-- 改写后证明和式恒等式。 -/
lemma rangeEq_160 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : psIdl S fun _ : Option ι => m + 1) * C a * elimInr_33 m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-elimInr_54 p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := psIdl S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, elimInrEq_9 hδ]
/-- 改写后证明系数恒等式。 -/
lemma coeffEq_191 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (wittVector_64 p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have hCoeffEq_3 : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (wittVector_64 p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : psIdl S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * elimInr_33 m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [wittVector_64, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, aevalEqEqBottom]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : psIdl S fun _ : Option ι => m + 1) := by
      rw [← map_mul, hCoeffEq_3, map_one]
    linear_combination (-(δ : psIdl S fun _ : Option ι => m + 1) * elimInr_33 m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, elimInrEq_8 hδ]
/-- 改写后证明系数恒等式。 -/
lemma coeffEq_151 {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (wittVectorWittVector p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : psIdl S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * elimInr_33 m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : psIdl S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          elimInr_33 m none)) ^ i) ^ (-e l).toNat) * (1 + elimInr_33 m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVectorWittVector, wittVector_24, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, aevalEqEqBottom]
/-- 整理多项式得乘积恒等式。 -/
lemma coeffEq_186 {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (wittVectorWittVector p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m) := by
  simp only [coeffEq_151, ← Finset.prod_pow]
  rw [← elimInrEq_8 hδ, ← rangeEq_160 hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring
/-- 改写后证明和式恒等式。 -/
theorem idealQuotient_2 (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : MatCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : Pt p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (idealAux_21 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (idealAux_21 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          elimInr_24 p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := idealEq_24 (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (wittVector_64 p m ι u δ) (wittVectorAevalEq_6 p m u'))
      fun l => WittVector.teichmuller p (coeffRange p m (B + 1) t l)) R =
      ev K _ (elimWittVector_3 p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [coeffEq_191 hδ u u₁ hu N, coeffEq_186 hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with hZImpl
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (idealAux_21 p m Γ (Option ι) S B) with hmkImpl
  have hpmAux : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hZ0 : constantCoeff (-Z) = 0 := by
    rw [map_neg, hZImpl, elimInr_54, map_mul, map_pow, elimInr_33, constantCoeff_X, zero_pow hpmAux, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (powMemIdeal_3 hΓ hZ0 B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have htRank : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [htRank]
  unfold elimInr_24
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (elimWittVector_3 p m B δ u u' fun l => (t l).coeff 0) R)) * hw
/-- 用反证法证明属于submodAux_17。 -/
theorem polynomialEval_3 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : psIdl S fun _ : Option ι => m + 1) (J : ProjH fun _ : Option ι => m + 1)
    (hJA : index p m Γ J < (θ + 1) * p ^ m)
    (hlowAux : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * submodAux_17 p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ submodAux_17 p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (elimInr_54 p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * submodAux_17 p K (m + 1) w (a + b) := by
  classical
  set v0 := elimInr_27 m (none : Option ι) with hv0Aux
  have hE : Polynomial.eval₂ (Int.castRingHom _) (elimInr_54 p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [elimInr_54, elimInr_33, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, hv0Aux]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (elimInr_54 p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have hJJ : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := indexEq_2 (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← hJJ] at hidx
    have hpmAux : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have hAlgebraMapEq_62 : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have hLow3 : index p m Γ J' < θ * p ^ m := by omega
    have hcoefA := hlowAux J' hLow3
    have hSqrtEqSqrtNonneg_5 : s * ((F.coeff j : S) * r ^ j) ∈ submodAux_17 p K (m + 1) w b := by
      have hF' := addMembership_4 hSLImpl (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j hAlgebraMapEq_62)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * submodAux_17 p K (m + 1) w a * submodAux_17 p K (m + 1) w b := Submodule.mul_mem_mul hcoefA hSqrtEqSqrtNonneg_5
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _
/-- 逐点验证属于submodAux_17。 -/
theorem elimInrMemSubmod {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : psIdl K fun _ : Option ι ⊕ ι => m + 1) (aevalCoeff_5 : R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : Pt p ι S) (y : Option ι × κ → WittVector p S)
    (J : ProjH fun _ : Option ι => m + 1) (hJA : finsuppWeight_3 p J < (θ + 1) * p ^ m) :
    (elimInr_24 p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      submodAux_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set evalEqZero_3 : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hfam
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) evalEqZero_3 with hφ
  set U := aevalEq_149 p m K ι κ with hU
  have hdegAux := elimInrMemAdd (κ := κ) b δ D k θ hδ R aevalCoeff_5 J hJA
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := inrE fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (evalEqZero_3 v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, rowAux (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (evalEqZero_3 v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, aevalEq_149, aevalId, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have ht0Aux : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (elimInr_24 p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      elimInr_24 p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold elimInr_24
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, elimInr_33, map_X]
    · have h1 := PrimeCharPCond_12.aevalEq_11
          (MvPolynomial.mapAlgHom (σ := inrE fun _ : Option ι => m + 1) φ)
        (elimWittVector_3 p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have hmapAux : (MvPolynomial.mapAlgHom (σ := inrE fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [hmapAux, mvPolyEqWittVector_2, ht0Aux] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact wittVectorTruncateEq m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem hdegAux
end ConstantCoeffApplyTeichmullerTheory
end Arithmetic.FixedDegree
end
end

/- P.M93746 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Fintype (card)
/-- 化简后证明mvPolyWittVector恒等式。 -/
private lemma renameEq_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    mvPolyWittVector p K x (rename f P) = mvPolyWittVector p K (x ∘ f) P := by
  simp only [mvPolyWittVector, coe_eval₂Hom, eval₂_rename]
/-- 用归纳法证明系数恒等式。 -/
private lemma aevalEqCoeff_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolyWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolyWittVector, coe_eval₂Hom, eval₂_X]
/-- 用外延性验证Matrix.of恒等式。 -/
private lemma matrixEqRename {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det = rename e (matrixDependent ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [mvPolyWittVector_7, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, matrixDependent, AlgHom.map_det]
  rfl
/-- 化简后证明系数恒等式。 -/
private lemma aevalEqEqElimInr_3 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff 0 = X (elimInr_2 m a) := by
  simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl
/-- 由整数约束推出系数恒等式。 -/
private lemma aevalEqEq_29 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (elimInr_6 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl
/-- 由整数约束推出求值恒等式。 -/
private lemma evalEqAeval_6 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WVD.PolyH (analyticAtMatrix p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvPolyAux_86 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvPolyAux_86
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have existsCongr : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, existsCongr]
  have hprodA : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have hpowA : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [hprodA, ← hpowA]
  ring
section Degrees
variable {σ τ K : Type} [Field K]
/-- 改写后证明系数的上界。 -/
private lemma coeffLeAdd {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))
/-- 用归纳法证明系数的上界。 -/
private lemma coeffLeMul {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffLeAdd ih hP c
/-- 用归纳法证明乘积的上界。 -/
private lemma coeffLeSum {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeffLeAdd (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c
end Degrees
/-- 改写后证明pderiv的上界。 -/
private lemma pderivEqZero {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))
/-- 由totalDegree推出map的上界。 -/
private lemma totalDegreeBound_6 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)
/-- 改写后证明M.det.totalDegree的上界。 -/
private lemma detLeCard_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodA : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]
/-- 用归纳法证明PolyH。 -/
private lemma succPowSucc_3 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : PolyH w N P) (k : ℕ) : PolyH w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using PolyH.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSupport {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b = ∑ v ∈ b.support, b v * analyticAtMatrix p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
/-- 以乘积定义mvPolyAux_179。 -/
private def mvPolyAux_179 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 改写后证明mvPolyAux_86恒等式。 -/
private lemma coeffEq_25 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvPolyAux_86 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvPolyAux_179 p K D w Δ η b := by
  unfold mvPolyAux_86
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvPolyAux_179, smul_eq_C_mul, map_mul, mul_assoc]
/-- 整理多项式得系数的上界。 -/
private lemma coeffLePow (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * analyticAtMatrix p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((mvPolyAux_86 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [coeffEq_25 p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [mvPolyAux_179, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (coeffLeSum _ _ (fun v => b v * (B * analyticAtMatrix p v))
      (fun v _ c' => coeffLeMul (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * analyticAtMatrix p v) = B * Finsupp.weight (analyticAtMatrix p) b := by
          rw [finsuppEqSupport, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)
/-- 改写后证明PolyH。 -/
private lemma unfoldMono (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ N) :
    PolyH (analyticAtMatrix p) N (mvPolyAux_86 p K D w Δ η q) := by
  unfold mvPolyAux_86
  refine PolyH.mprA fun b hb => ?_
  refine ((PolyH.C 0 _).mul (PolyH.inlMemInr fun v _ => succPowSucc_3 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsuppEqSupport]
  exact hwt b hb
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSum_6 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [mvPolynomialWittVector_3, hi']]
  simp [mvPolynomialWittVector_3]
/-- 由整数约束推出和式的上界。 -/
private lemma finsuppBound_16 {p n M : ℕ} (b : Fin n × Fin M →₀ ℕ) :
    ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ Finsupp.weight (analyticAtMatrix p) b := by
  classical
  simp only [finsuppEqSum_6]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [analyticAtMatrix, smul_eq_mul]
  calc b (i, j) * p ^ ((j : ℕ) + 1) = b (i, j) * (1 * p ^ ((j : ℕ) + 1)) := by ring
    _ ≤ b (i, j) * (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
section weightAux_6
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
private lemma qMemDep2 {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由depIffSupp3.2推出属于smDep3。 -/
private lemma qMemDep_4 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : psIdl K dep} (hQ : Q ∈ smDep3 p dep K ω γ) :
    Q ∈ smDep3 p dep K ω γ' :=
  depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
/-- 改写后证明两项为零。 -/
private lemma aEqZero_6 {r : K} {a : ProjH dep} (ha : a ∈ (C r : psIdl K dep).support) :
    a = 0 := by
  classical
  rw [support_C] at ha
  split_ifs at ha <;> simp_all
/-- 改写后证明属于smDep。 -/
private lemma depMembership_5 (r : K) : (C r : psIdl K dep) ∈ smDep p dep K ω 0 :=
  depIffSupp.2 fun _ ha => by rw [aEqZero_6 ha, idlEqP, map_zero]
/-- 用归纳法证明属于smDep。 -/
private lemma prodDep2 {α : Type} (s : Finset α) (f : α → psIdl K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep p dep K ω (γ i) ∧ f i ∈ smDep3 p dep K ω (γ i)) :
    ∏ i ∈ s, f i ∈ smDep p dep K ω (∑ i ∈ s, γ i) ∧ ∏ i ∈ s, f i ∈ smDep3 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact ⟨depMembership_5 1, depIffSupp3.2 fun _ ha => by rw [aEqZero_6 ha, idlEqP, map_zero]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨mulDep (h i (by simp)).1 h1, mulDep4 (h i (by simp)).2 h2⟩
/-- 改写后证明属于smDep。 -/
private lemma depMembership_13 (v : inrE dep) (c : ℕ) :
    (X v ^ c : psIdl K dep) ∈ smDep p dep K ω (c * (ω v.1.1 * natBd p v)) ∧
      (X v ^ c : psIdl K dep) ∈ smDep3 p dep K ω (c * (ω v.1.1 * natBd p v)) := by
  classical
  have h : ∀ a ∈ (X v ^ c : psIdl K dep).support, idlEqP p ω a = c * (ω v.1.1 * natBd p v) := by
    intro a ha
    rw [X_pow_eq_monomial, support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
    subst ha
    simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
  exact ⟨depIffSupp.2 fun a ha => (h a ha).le, depIffSupp3.2 fun a ha => (h a ha).ge⟩
end weightAux_6
/-- 改写后证明natBd恒等式。 -/
private lemma powEq_376 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) (j : Fin M) :
    natBd p (elimInr_6 M (a, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / (p : ℝ) ^ M := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
/-- 改写后证明natBd恒等式。 -/
private lemma elimInrEqPow_2 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) :
    natBd p (elimInr_2 M a) = 1 / (p : ℝ) ^ M := by
  change (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [zero_add, pow_one, pow_succ, div_mul_cancel_right₀ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero), one_div]
/-- 整理多项式得属于smDep。 -/
private lemma prodMemSum_13 {p : ℕ} [Fact p.Prime] {K τ α : Type} [Field K] [Fintype α]
    (M : ℕ) (t : α → τ) (c : α → Fin M → ℕ) :
    (∏ a, ∏ j : Fin M, X (elimInr_6 M (t a, j)) ^ c a j : psIdl K (fun _ : τ => M + 1)) ∈
        smDep p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) ∧
      (∏ a, ∏ j : Fin M, X (elimInr_6 M (t a, j)) ^ c a j : psIdl K (fun _ : τ => M + 1)) ∈
        smDep3 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) := by
  have hγ : (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) =
      ∑ a, ∑ j : Fin M, (c a j : ℝ) * ((1 : τ → ℝ) (elimInr_6 M (t a, j)).1.1 *
      natBd p (elimInr_6 M (t a, j))) := by
    simp only [Pi.one_apply, one_mul, powEq_376]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hγ]
  exact prodDep2 _ _ _ fun a _ => prodDep2 _ _ _ fun j _ => depMembership_13 _ _
/-- 整理多项式得属于smDep。 -/
private lemma renameMemTotalDegree {p : ℕ} [Fact p.Prime] {K τ : Type} [Field K] {n : ℕ}
    (M : ℕ) (φ : Fin n → τ) (c : MvPolynomial (Fin n) K) :
    rename (fun i => elimInr_2 M (φ i)) c ∈
      smDep p (fun _ : τ => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  rw [show rename (fun i => elimInr_2 M (φ i)) c = ∑ a ∈ c.support,
      rename (fun i => elimInr_2 M (φ i)) (monomial a (c.coeff a)) by
    rw [← map_sum, ← c.as_sum]]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [rename_monomial, monomial_eq]
  refine qMemDep2 ?_ (mulDep (depMembership_5 _) (prodDep2
    (a.mapDomain fun i => elimInr_2 M (φ i)).support _ _ fun v _ => depMembership_13 v _).1)
  rw [zero_add]
  change ∑ v ∈ (a.mapDomain fun i => elimInr_2 M (φ i)).support,
      ((a.mapDomain fun i => elimInr_2 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * natBd p v) ≤ _
  have hsum : ∑ v ∈ (a.mapDomain fun i => elimInr_2 M (φ i)).support,
      ((a.mapDomain fun i => elimInr_2 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * natBd p v) =
      (a.mapDomain fun i => elimInr_2 M (φ i)).sum
        (fun v e => (e : ℝ) * ((1 : τ → ℝ) v.1.1 * natBd p v)) := rfl
  rw [hsum, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp only [Pi.one_apply, one_mul, elimInrEqPow_2]
  rw [Finsupp.sum, ← Finset.sum_mul, ← div_eq_mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have h2 := le_totalDegree ha
  rw [Finsupp.sum] at h2
  exact_mod_cast h2
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_570 {n g l δ : ℕ} (hg : n ≤ g) (P : ℕ) :
    n * P + (n * ((l + 10 * g + 10) * P) + 2 * (g * 2 ^ l * (l + 10 * g + 10) * P) * (n * 2 ^ δ) +
      4 * (n + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10) * P)) +
      g * 2 ^ l * (l + 10 * g + 10) * P ≤
    10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) * P := by
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set A := 2 ^ δ with hA
  have hm : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hD1 : 1 ≤ D := by omega
  have a1 : n + n * D ≤ 2 * W := by
    calc n + n * D = n * (1 + D) := by ring
      _ ≤ g * (2 * D) := Nat.mul_le_mul hg (by omega)
      _ = 2 * (g * 1 * D) := by ring
      _ ≤ 2 * W := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : 2 * W * (n * A) ≤ 2 * W * ((g + 1) * (A + 1)) := Nat.mul_le_mul_left _ hB
  have a3 : 4 * (n + 1) * (A + 1) * W ≤ 4 * (g + 1) * (A + 1) * W := by gcongr
  have hB1 : 1 ≤ (g + 1) * (A + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have a4A : W ≤ (g + 1) * (A + 1) * W := Nat.le_mul_of_pos_left _ hB1
  have inner : n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W ≤
      10 * (g + 1) * (A + 1) * W := by nlinarith
  calc n * P + (n * (D * P) + 2 * (W * P) * (n * A) + 4 * (n + 1) * (A + 1) * (W * P)) + W * P
        = (n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W) * P := by ring
    _ ≤ 10 * (g + 1) * (A + 1) * W * P := Nat.mul_le_mul_right _ inner
/-- 由整数约束推出属于maxIdealId。 -/
private lemma evalMemCard_2 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K]
    [Finite σ] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν (MatCoeffCarrier K (M + 1) (σ ⊕ ν)))
    (f : MvPolynomial (Fin n) K →+* MatCoeffCarrier K (M + 1) (σ ⊕ ν))
    (hf : ∀ c, f c ∈ smDep p (fun _ : σ ⊕ ν => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M))
    (g : Fin n × Fin M → MatCoeffCarrier K (M + 1) (σ ⊕ ν))
    (hgν : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1))
    (finiteIndexAux_21 : ∀ s (j : Fin M), g (e (.inl s), j) = X (elimInr_6 M (.inl s, j)))
    (L V k : ℕ) (b : Fin n × Fin M →₀ ℕ) (c : MvPolynomial (Fin n) K)
    (hL : ∀ i, L * p ^ M ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b)
    (hV : ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ V * p ^ M) (hVLeK : V ≤ k)
    (hTotalLePow : c.totalDegree + V * p ^ M ≤ k * p ^ M) :
    eval₂ f g (monomial b c) ∈ maxIdealId p K (M + 1) ((card ν * L : ℕ) : ℝ) k R *
      smDep p (fun _ : σ ⊕ ν => M + 1) K 1 k := by
  classical
  have := Fintype.ofFinite σ
  have hP : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  have hsplit : ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b =
      ∑ s : σ, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inl s))) b +
        ∑ k' : ν, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inr k'))) b := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hValueNonneg_75 : ∑ s : σ, ∑ j : Fin M, b (e (.inl s), j) * p ^ ((j : ℕ) + 1) =
      ∑ s : σ, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inl s))) b := by simp only [finsuppEqSum_6]
  have hLogHeightEqSumNonneg : ∑ k' : ν, ∑ j : Fin M, b (e (.inr k'), j) * p ^ ((j : ℕ) + 1) =
      ∑ k' : ν, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inr k'))) b := by simp only [finsuppEqSum_6]
  have hCardEqBy_96 : card ν * L * p ^ M ≤ ∑ k' : ν, Finsupp.weight (mvPolynomialWittVector_3 p (e (.inr k'))) b := by
    calc card ν * L * p ^ M = ∑ cardCardUniv : ν, L * p ^ M := by simp [Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun k' _ => hL _
  obtain ⟨hMulEqCastLe, hWeight_5⟩ := prodMemSum_13 (p := p) (K := K) (τ := ν) M (fun k' => k')
    (fun k' j => b (e (.inr k'), j))
  obtain ⟨hBBound_11, -⟩ := prodMemSum_13 (p := p) (K := K) (τ := σ ⊕ ν) M Sum.inl
    (fun s j => b (e (.inl s), j))
  rw [hLogHeightEqSumNonneg] at hMulEqCastLe hWeight_5
  rw [hValueNonneg_75] at hBBound_11
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)), Fintype.prod_sum_type]
  simp only [hgν, finiteIndexAux_21]
  have htRank : ∏ k' : ν, ∏ j : Fin M, ((R k').coeff ((j : ℕ) + 1)) ^ b (e (.inr k'), j) =
      ev K (fun _ : ν => M + 1) R
        (∏ k' : ν, ∏ j : Fin M, X (elimInr_6 M (k', j)) ^ b (e (.inr k'), j)) := by
    simp only [map_prod, map_pow, APF.PPM.WCP.depEqCoeff]
    rfl
  rw [htRank, show ∀ x y z : MatCoeffCarrier K (M + 1) (σ ⊕ ν), x * (y * z) = z * (x * y) from
    fun x y z => by ring]
  refine Submodule.mul_mem_mul ⟨_, Submodule.mem_inf.2 ⟨qMemDep_4 ?_ hWeight_5, qMemDep2 ?_ hMulEqCastLe⟩,
    rfl⟩ (qMemDep2 ?_ (mulDep (hf c) hBBound_11))
  · rw [le_div_iff₀ hP]
    exact_mod_cast hCardEqBy_96
  · rw [div_le_iff₀ hP]
    exact_mod_cast (show _ ≤ k * p ^ M by
      have := Nat.mul_le_mul_right (p ^ M) hVLeK
      omega)
  · rw [← add_div, div_le_iff₀ hP]
    exact_mod_cast (show c.totalDegree + _ ≤ k * p ^ M by omega)
/-- 逐点验证card。 -/
theorem coeffCard (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K]
    [Fintype σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ)
    (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
    (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 ^
          (2 * analyticAtMatrix p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_7 e ρ v'.1)).coeff (v'.2 + 1)) (η v))
    (polynomialCond_13 : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * analyticAtMatrix p v)
    (hg : card (σ ⊕ ν) ≤ g) (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hq : ∀ b, q.coeff b ∈ submodMvPoly_2 p K (card (σ ⊕ ν)) (2 ^ l))
    (hw : PolyH (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q)
    (hvan : ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
      (mvPolyAux_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
        (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q).coeff b = 0) :
    AevalEqMatrixDependent_2 p (2 ^ l) ρ (card ν * (l - y - 4))
      (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)))
      (supportRename p K e (2 ^ l) (l + 10 * g + 10) q) := by
  classical
  set U := APF.PPM.WCP.aevalId p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : Pt p (Fin (card (σ ⊕ ν))) (MatCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 =
      (mvPolyWittVector p K U (matrixDependent ρ)).coeff 0 := by
    rw [matrixEqRename, renameEq_2, hxe]
  have weierstrassCurve_32 : aeval (fun l => (x l).coeff 0) (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) =
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 :=
    aevalEqCoeff_3 x _
  have hlift : (mvPolyWittVector p K U (matrixDependent ρ)).coeff 0 ^
        (2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)) *
        supportRename p K e (2 ^ l) (l + 10 * g + 10) q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_7 e ρ v'.1)).coeff (v'.2 + 1))
        (mvPolyAux_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
          (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q) := by
    generalize g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l = w at hw ⊢
    generalize l + 10 * g + 10 = D
    rw [evalEqAeval_6 _ _ _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [weierstrassCurve_32]; exact hη _ x v) hw, weierstrassCurve_32, hΔ]
    refine congrArg (fun t => _ * t) ?_
    unfold supportRename
    refine Finset.sum_congr rfl fun b _ => ?_
    have hEval4 : (aeval fun i => (X (elimInr_2 (2 ^ l) (e.symm i)) :
        MatCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν))) = rename fun i => elimInr_2 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp
    simp only [hx, hU, aevalEqEqElimInr_3, aevalEqEq_29, hEval4]
  set R := mvPolyAux_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
    (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q with hR
  have hf : ∀ i, (mvPolyWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolyWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hJA : (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)).totalDegree ≤
      card (σ ⊕ ν) * 2 ^ δ := by
    unfold mvPolyAux_85
    refine (totalDegreeBound_6 _ _).trans (detLeCard_2 _ _ fun i j => ?_)
    exact (pderivEqZero _ _).trans (hf i)
  have hPolyIntegral : ∀ b, (q.coeff b).totalDegree ≤ card (σ ⊕ ν) * p ^ 2 ^ l := by
    intro b
    have hmem := (mem_restrictSupport_iff K).1 (hq b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => p ^ 2 ^ l) fun i _ => hmem ha i).trans (by simp)
  have hIsGtOne : PolyH (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) R :=
    unfoldMono p K _ _ _ _ η q (fun v => (polynomialCond_13 v).1) (fun b hb => hw b hb)
  have hfl : ∀ c : MvPolynomial (Fin (card (σ ⊕ ν))) K,
      (aeval fun l => (x l).coeff 0).toRingHom c ∈
        smDep p (fun _ : σ ⊕ ν => 2 ^ l + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ 2 ^ l) := by
    intro c
    have hEval4 : (aeval fun i => (x i).coeff 0 :
        MvPolynomial (Fin (card (σ ⊕ ν))) K →ₐ[K] MatCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν)) =
        rename fun i => elimInr_2 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp [hx, hU, aevalEqEqElimInr_3]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hEval4]
    exact renameMemTotalDegree (2 ^ l) e.symm c
  have hk : 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) := by
    have h1 : 1 ≤ (g + 1) * (2 ^ δ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        10 * ((g + 1) * (2 ^ δ + 1)) * (g * 2 ^ l * (l + 10 * g + 10)) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = _ := by ring
  refine ⟨2 * (g * 2 ^ l * (l + 10 * g + 10)), hk, ?_⟩
  rw [show 2 * (g * 2 ^ l * (l + 10 * g + 10)) * p ^ 2 ^ l =
    2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) by ring, hlift]
  rw [show R = ∑ b ∈ R.support, monomial b (R.coeff b) from R.as_sum, eval₂_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hallAux : ¬ ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
    fun h => (mem_support_iff.1 hb) (hvan b h)
  simp only [not_exists, not_lt] at hallAux
  have h1 := coeffLePow p K (l + 10 * g + 10)
    (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (card (σ ⊕ ν) * p ^ 2 ^ l)
    (card (σ ⊕ ν) * 2 ^ δ) (4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1)) _ η q hPolyIntegral hJA
    (fun v c => (polynomialCond_13 v).2 c) (fun b hb => hw b hb) b
  have h2 := powBoundAux_570 (n := card (σ ⊕ ν)) (g := g) (l := l) (δ := δ) hg (p ^ 2 ^ l)
  refine evalMemCard_2 e (fun i => mvPolyWittVector p K U (ρ i)) _ hfl _ (fun k j => ?_)
    (fun s j => ?_) (l - y - 4) (g * 2 ^ l * (l + 10 * g + 10)) _ b (R.coeff b) (fun i => ?_)
    ((finsuppBound_16 b).trans (hIsGtOne b hb)) (Nat.le_mul_of_pos_left _ ?_)
    ((Nat.add_le_add_right h1 _).trans h2)
  · simp only [hx]
    rw [show mvPolyWittVector_7 e ρ (e (.inr k)) = rename e (ρ k) by simp [mvPolyWittVector_7],
      renameEq_2, hxe]
  · simp only [hx]
    rw [show mvPolyWittVector_7 e ρ (e (.inl s)) = X (e (.inl s)) by simp [mvPolyWittVector_7]]
    simp only [mvPolyWittVector, coe_eval₂Hom, eval₂_X, Equiv.symm_apply_apply]
    exact aevalEqEq_29 (2 ^ l) (Sum.inl s) j
  · rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (hallAux i)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)
end Arithmetic.FixedDegree
end
end
