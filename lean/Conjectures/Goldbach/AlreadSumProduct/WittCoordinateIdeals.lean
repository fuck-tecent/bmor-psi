import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution2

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

/-! 在维特向量的坐标环中研究关系理想。控制局部坐标代换产生的次数变化。 -/

/- P.M81451 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_7
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 给出 degNeEval p m J (X v) 的等价表达式。 -/ lemma sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _
omit [Fact p.Prime] in
/-- 化简左端为 C s。 -/ lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    degNeEval p m J (C s : psIdl S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _
/-- 给出 degNeEval p m B (degNeEval p m J P) 的等价表达式。 -/ lemma sumEq_25 {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m B (degNeEval p m J P) = degNeEval p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (degNeEval p m B).comp (degNeEval p m J) = degNeEval p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, sumEq_35, sumEq_35, map_sum]
    simp only [map_mul, coeffEqZero_3, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [sumEq_35]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h
omit [Fact p.Prime] in
/-- 给出 (degNeEval p m J P).map f 的等价表达式。 -/ lemma mvPolyEq_28 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) :
    (degNeEval p m J P).map f = degNeEval p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (degNeEval p m J).toRingHom =
      (degNeEval p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeffEqZero_3,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sumEq_35,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h
/-- 给出 f (ev K dep z Q) 的等价表达式。 -/ lemma sfE {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : Pt p ι S) (Q : psIdl K dep) :
    f (ev K dep z Q) = ev K dep (Pt.map (f : S →+* S') z) Q := by
  simp only [APF.PPM.WCP.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
/-- 证明含给定参数的等式。 -/ lemma shiftEqAlgebraMap {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (Pt.map (f : S →+* S') x) Q := by
  have h := sfE (MvPolynomial.mapAlgHom (σ := inrE fun _ : ι => m + 1) f)
    (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : Pt.map ((MvPolynomial.mapAlgHom (σ := inrE fun _ : ι => m + 1) f :
      psIdl S (fun _ : ι => m + 1) →ₐ[K] psIdl S' fun _ : ι => m + 1) :
      psIdl S (fun _ : ι => m + 1) →+* psIdl S' fun _ : ι => m + 1)
      (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) =
      Pt.map (C : S' →+* psIdl S' fun _ : ι => m + 1) (Pt.map (f : S →+* S') x) + aevalId p _ S' := by
    funext l
    simp only [Pt.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, APF.PPM.WCP.aevalId, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]
omit [Fact p.Prime] in
/-- 给出 (zRange p m w P).map f 的等价表达式。 -/ lemma coeffMapCoeffWeightedHomogEq {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : psIdl S fun _ : ι => m + 1) : (zRange p m w P).map f = zRange p m w (P.map f) := by
  classical
  ext a
  simp only [zRange, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp
omit [Fact p.Prime] in
/-- 证明条件 HermiteH p m w (P.map f)。 -/ lemma subE7 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : psIdl S fun _ : ι => m + 1} (h : HermiteH p m w P) : HermiteH p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)
/-- 证明 shift p m x Q = shift p m y Q。 -/ lemma shiftEq_4 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : Pt p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : MatCoeffCarrier K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply APF.PPM.WCP.evalId5L
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [Pt.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]
omit [Fact p.Prime] in
/-- 化简左端为 X v。 -/ lemma evalEqInr {ι S : Type} [CommRing S] (v : inrE fun _ : ι => m + 1) :
    (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold APF.PPM.WCP.aevalId
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 化简左端为 monomial I 1。 -/ lemma depEqMonom {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : ProjH fun _ : ι => m + 1) :
    ev K _ (aevalId p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [APF.PPM.WCP.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (evalEqInr (p := p) v)
/-- 给出 (shift p m x Q).coeff a 的等价表达式。 -/ lemma mvPolyEqCoeff_2 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (Q : MatCoeffCarrier K (m + 1) ι) (a : ProjH fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := eval10 (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x) (aevalId p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [APF.PPM.WCP.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, depEqMonom, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [pderiv2, h, map_zero]
/-- 选取满足所列约束的 b。 -/ lemma supportBound_5 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, domDeg p a l ≤ domDeg p b l := by
  intro a ha
  rw [mem_support_iff, mvPolyEqCoeff_2] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := add12 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩
/-- 证明 Q.coeff a = constantCoeff (D p K a Q)。 -/ lemma coeffEqConstantCoeff_5 {ι K : Type} [Field K] (Q : MatCoeffCarrier K (m + 1) ι)
    (a : ProjH fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : Pt p ι K) Q = Q := by
    have h0 : Pt.map (C : K →+* psIdl K fun _ : ι => m + 1) (0 : Pt p ι K) + aevalId p _ K =
        aevalId p _ K := by
      funext l
      simp [Pt.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [APF.PPM.WCP.ev]
    congr 2
    funext v
    exact evalEqInr v
  have h2 := mvPolyEqCoeff_2 (p := p) (m := m) (0 : Pt p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [APF.PPM.WCP.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl
omit [Fact p.Prime] in
/-- 证明 a v * p ^ v.1.2 ≤ domDeg p a v.1.1。 -/ lemma xBound {ι : Type} [DecidableEq ι] (a : ProjH fun _ : ι => m + 1)
    (v : inrE fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ domDeg p a v.1.1 := by
  classical
  rw [domDeg, Finsupp.weight_apply, Finsupp.sum]
  by_cases hvAux : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) hvAux)
    simp
  · rw [Finsupp.notMem_support_iff.mp hvAux, zero_mul]
    exact Nat.zero_le _
/-- 选取 w 使 HermiteH p m w (shift p m x Q)。 -/ lemma shiftNeZero {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (Q : MatCoeffCarrier K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, HermiteH p m w (shift p m x Q) ∧ zRange p m w (shift p m x Q) ≠ 0 := by
  classical
  have hNeA : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (domDeg p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := add12 ha'
      have hle : domDeg p I ≤ domDeg p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have hgeAux := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, domDeg p a' l = 0 := by
        intro l
        have h1 := hgeAux l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra hvAux
      have h1 := xBound (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero hvAux) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hvAux
      omega
    have nextCoeffAux : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeffEqConstantCoeff_5 (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, hahnEqPS]
    rw [mvPolyEqCoeff_2, nextCoeffAux] at h1
    simp only [APF.PPM.WCP.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hNeA)
  obtain ⟨a₀, ha₀, hminAux⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a₀,
    fun a ha => hminAux a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : psIdl Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [hahnEqPS] at h1
  rw [zRange, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1
omit [Fact p.Prime] in
/-- 给出 ∑ k ∈ U, domDeg p a k 的等价表达式。 -/ lemma sumEqFinsupp_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : ProjH dep)
    (U : Finset ι) :
    ∑ k ∈ U, domDeg p a k =
      Finsupp.weight (fun v : inrE dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
omit [Fact p.Prime] in
/-- 给出 Finsupp.weight ω (Finsupp.single v 1) 的等价表达式。 -/ lemma finsupp10 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 证明 Finsupp.weight ω a ≤ c + d。 -/ lemma finsuppLeAdd {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)
/-- 归纳得 Finsupp.weight ω a ≤ n * c。 -/ lemma finsuppLeMul {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := finsuppLeAdd ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]
/-- 归纳得 Finsupp.weight ω a ≤ ∑ i ∈ s, c i。 -/ lemma supportLeSum_2 {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact finsuppLeAdd ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha
/-- 选取满足所列不等式的 b。 -/ lemma supportLeSum {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (degNeEval p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, domDeg p a k ≤ ∑ l ∈ V, domDeg p b l := by
  classical
  set elimInr_90 : inrE (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set hOneLtEq : inrE (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : inrE (fun _ : ι => m + 1), ∀ a ∈ (degNeEval p m J (X v)).support,
      Finsupp.weight elimInr_90 a ≤ hOneLtEq v := by
    intro v a ha
    simp only [degNeEval, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have hz0Aux := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst hz0Aux
    rw [zero_add]
    erw [finsupp10]
    simp only [elimInr_90, hOneLtEq]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have hmonAux : ∀ (b : ProjH fun _ : ι => m + 1) (c : S), ∀ a ∈ (degNeEval p m J (monomial b c)).support,
      Finsupp.weight elimInr_90 a ≤ Finsupp.weight hOneLtEq b := by
    intro b c a ha
    simp only [degNeEval, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (psIdl S fun _ : κ => m + 1) c).support, Finsupp.weight elimInr_90 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := supportLeSum_2 elimInr_90 b.support (fun v => (degNeEval p m J (X v)) ^ b v) (fun v => b v * hOneLtEq v)
      (fun v _ => finsuppLeMul elimInr_90 (hX v) (b v))
    have := finsuppLeAdd elimInr_90 h1 (by simpa [Finsupp.prod, degNeEval] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sumEqFinsupp_2, sumEqFinsupp_2]
  exact hmonAux b _ a hab
/-- 给出 idlEqP 的计算公式。 -/ lemma depE {ι : Type} [Fintype ι] [DecidableEq ι] (I : ProjH fun _ : ι => m + 1) :
    idlEqP p (1 : ι → ℝ) I = ((∑ i, domDeg p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, domDeg p I i) = ∑ i ∈ Finset.univ, domDeg p I i from rfl, sumEqFinsupp_2]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring
/-- 证明按所给权重的齐次性。 -/ lemma polynomialAeval {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
/-- 化简左端为 w。 -/ lemma finsuppEqW {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : psIdl S fun _ : ι => m + 1) :
    ∀ a ∈ (degNeEval p m J (zRange p m w P)).support,
      Finsupp.weight (fun v => depAux_2 p m v.1.2) a = w := by
  intro a ha
  have hom := polynomialAeval
    (w := fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)
    (w' := fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)
/-- 用和定义 homOfLEImpl。 -/ def homOfLEImpl (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    inrE (fun _ : μ => m + 1) → inrE (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩
/-- 证明 (homOfLEImpl m e) 单射。 -/ lemma injectiveHomOfLE (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (homOfLEImpl m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [homOfLEImpl, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2
omit [Fact p.Prime] in
/-- 给出 degNeEval 的计算公式。 -/ lemma renameEq_8 {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : psIdl S fun _ : μ => m + 1) :
    degNeEval p m (fun i j => a (e.symm i) (e.symm j)) (rename (homOfLEImpl m e) P) =
      rename (homOfLEImpl m e) (degNeEval p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [degNeEval, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [homOfLEImpl]
  · exact (rename_X (R := S) (homOfLEImpl m e) (⟨(k, v.1.2), v.2⟩ : inrE fun _ : μ => m + 1)).symm
omit [Fact p.Prime] in
/-- 化简左端为 domDeg p I i。 -/ lemma finsupp31 {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : ProjH fun _ : μ => m + 1) (i : μ) :
    domDeg p (Finsupp.mapDomain (homOfLEImpl m e) I) (e i) = domDeg p I i := by
  unfold domDeg
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [homOfLEImpl]
/-- 给出 (degNeEval p m a P).coeff I 的等价表达式。 -/ lemma coeffEq_82 (hT : FromBlocksDetCondition) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : psIdl S fun _ : μ => m + 1)
    (I : ProjH fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => domDeg p I' (e.symm i)) ≤
      toLex (fun i => domDeg p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I := by
  classical
  have htwAux : ∀ J : ProjH fun _ : μ => m + 1,
      domDeg p (Finsupp.mapDomain (homOfLEImpl m e) J) = fun i => domDeg p J (e.symm i) := by
    intro J
    funext i
    simpa using finsupp31 (p := p) e J (e.symm i)
  have key := hT p m n S (rename (homOfLEImpl m e) P) (Finsupp.mapDomain (homOfLEImpl m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [renameEq_8, coeff_rename_mapDomain _ (injectiveHomOfLE m e),
      coeff_rename_mapDomain _ (injectiveHomOfLE m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [finsupp31]
  · intro I' hI'
    rw [support_rename_of_injective (injectiveHomOfLE m e), Finset.mem_image] at hI'
    obtain ⟨J, hJA, rfl⟩ := hI'
    rw [htwAux, htwAux]
    exact hI J hJA
  · intro i j hij
    apply ha
    simpa using hij
/-- 给出 (degNeEval p m a P).coeff I 的等价表达式。 -/ lemma coeffEq_30 (hT : FromBlocksDetCondition) {r' r : ℕ} {S : Type} [CommRing S]
    (P : psIdl S fun _ : Fin r' ⊕ Fin r => m + 1) (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => domDeg p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => domDeg p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I :=
  coeffEq_82 hT finSumFinEquiv P I a hI ha
end Helpers
end Arithmetic.V.SubIffFam.PrimeCharPCond_7
end
end

/- P.M05811 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_7
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 根据输入逐点分情况定义 elimCoeff_2。 -/ def elimCoeff_2 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : Pt p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0
/-- 用多项式取值定义 denAux。 -/ def denAux (K σ : Type) [Field K] (r' r : ℕ) :
    Pt p (σ ⊕ Fin r) (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => aevalId p _ K (.inl l)
/-- 用多项式取值定义 wittVector_54。 -/ def wittVector_54 (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => aevalId p _ K (.inr la)
/-- 用系数定义 elimCoeffDen。 -/ def elimCoeffDen (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
    (zRange p m w (shift p m (denAux K σ r' r) Q))).coeff I
/-- 将左端的代入值写成右端的系数。 -/ lemma elimAux_42 {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : Pt p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      (degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((aevalId p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (aevalId p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : inrE fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact APF.PPM.WCP.depEqCoeff (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k)) =
      elimCoeff_2 x ν := by
    funext l k
    rcases k with a | k
    · simp only [elimCoeff_2, Sum.elim_inl, denAux, wittVector_54, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [elimCoeff_2, Sum.elim_inr, denAux, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (Pt.map (φ : _ →+* Ω) (denAux (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shiftEq_4 (fun l j hj => ?_) Q
    simp only [Pt.map, denAux, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      ((degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
        (zRange p m w (shift p m (denAux K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, mvPolyEq_28, coeffMapCoeffWeightedHomogEq, shiftEqAlgebraMap φ, hshift, hcols]
/-- 证明 f ∈ smDep p dep K 1 γ'。 -/ lemma fMemDep {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : psIdl K dep} (hf : f ∈ smDep p dep K 1 γ) : f ∈ smDep p dep K 1 γ' := by
  rw [depIffSupp] at hf ⊢
  exact fun a ha => (hf a ha).trans h
omit [Fact p.Prime] in
/-- 证明 idlEqP 非负。 -/ lemma valNonneg32 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    0 ≤ idlEqP p (1 : ι → ℝ) a := by
  rw [idlEqP, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, natBd, nsmul_eq_mul]
    positivity
/-- 证明 (1 : psIdl K dep) ∈ smDep p dep K 1 0。 -/ lemma depMembership_2 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  rw [depIffSupp]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : psIdl K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [idlEqP]
/-- 归纳得 f ^ n ∈ smDep p dep K 1 (n * γ)。 -/ lemma powMemDep_4 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : psIdl K dep}
    (hf : f ∈ smDep p dep K 1 γ) (n : ℕ) : f ^ n ∈ smDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_2
  | succ n ih =>
    rw [pow_succ]
    have := mulDep ih hf
    convert this using 2
    push_cast
    ring
/-- 证明左端属于 smDep p _ K 1 (1 / (p : ℝ) ^ m)。 -/ lemma addMemPow_2 {ι K : Type} [CommRing K] (v : inrE fun _ : ι => m + 1)
    (hvAux : v.1.2 = 0) : (X v : psIdl K fun _ : ι => m + 1) ∈ smDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [depIffSupp]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, natBd, hvAux,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl
/-- 证明左端属于 smDep p dep K 1 (γ + γ')。 -/ lemma coeffMemDep {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : psIdl (psIdl K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ smDep p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ smDep p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ smDep p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulDep (hF _) (hG _)
/-- 证明左端属于 smDep p dep K 1 0。 -/ lemma depMembership_27 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : psIdl (psIdl K dep) fun _ : κ => m + 1).coeff b ∈ smDep p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact depMembership_2
  · exact Submodule.zero_mem _
/-- 归纳得左端属于 smDep p dep K 1 (n * γ)。 -/ lemma coeffMemDep_2 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : psIdl (psIdl K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ smDep p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ smDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_27 (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeffMemDep ih hF b
    convert this using 2
    push_cast
    ring
/-- 归纳得左端属于 smDep p dep K 1 (∑ i ∈ s, γ i)。 -/ lemma coeffMemDep_3 {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → psIdl (psIdl K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ smDep p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ smDep p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_27 (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffMemDep (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
/-- 证明左端属于 smDep p _ K 1 γ。 -/ lemma denAux_5 {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : psIdl K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ smDep p _ K 1 γ) :
    ev K _ (denAux (p := p) (m := m) K σ r' r) f ∈ smDep p _ K 1 γ := by
  let φ : (inrE fun _ : σ ⊕ Fin r => m + 1) →
      inrE fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (denAux (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (denAux (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [APF.PPM.WCP.depEqCoeff, rename_X]
      simp only [denAux, APF.PPM.WCP.aevalId, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, depIffSupp]
  rw [depIffSupp] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl
/-- 证明 APF.PPM.WCP.D p K a Q 属于右端集合。 -/ lemma coeffMemMvPoly {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : psIdl K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, domDeg p b l ≤ (d + 1) * p ^ m)
    (a : ProjH fun _ : ι => m + 1) :
    APF.PPM.WCP.D p K a Q ∈
      smDep p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - idlEqP p 1 a) := by
  rw [depIffSupp]
  intro c hc
  obtain ⟨b, hb, htwAux⟩ := add12 hc
  rw [depE, depE]
  have hsum : ∑ i, domDeg p b i = ∑ i, domDeg p c i + ∑ i, domDeg p a i := by
    rw [htwAux]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, domDeg p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (domDeg p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, domDeg p c i : ℕ) : ℝ) + ((∑ i, domDeg p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith
/-- 证明左端属于 smDep p _ K 1 (1 / (p : ℝ) ^ m)。 -/ lemma aevalEqMemPow {ι K : Type} [Field K] (i : ι) :
    (aevalId p (fun _ : ι => m + 1) K i).coeff 0 ∈ smDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (aevalId p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [APF.PPM.WCP.aevalId, WittVector.coeff_mk]
  rw [this]
  exact addMemPow_2 _ rfl
/-- 证明左端属于 smDep p _ K 1 (2 / (p : ℝ) ^ m)。 -/ lemma elimCoeffDen_4 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k ∈
      smDep p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mulDep (aevalEqMemPow (p := p) (m := m) (K := K) (Sum.inl l))
      (aevalEqMemPow (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine fMemDep (le_of_eq ?_) this
    ring
  · simp only [elimCoeff_2, Sum.elim_inr]
    split_ifs
    · refine fMemDep ?_ (aevalEqMemPow (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _
omit [Fact p.Prime] in
/-- 证明左端属于 smDep p dep K 1 γ。 -/ lemma depMembership_24 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : psIdl K dep}
    (hc : c ∈ smDep p dep K 1 γ) (w : inrE fun _ : κ => m + 1) (b : ProjH fun _ : κ => m + 1) :
    (C c * X w : psIdl (psIdl K dep) fun _ : κ => m + 1).coeff b ∈ smDep p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _
/-- 证明左端属于 smDep p _ K 1 (2 * natBd p v)。 -/ lemma elimCoeffDen_2 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : inrE fun _ : σ ⊕ Fin r => m + 1) (b : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : psIdl _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      smDep p _ K 1 (2 * natBd p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => depMembership_24 ?_ _ _
  refine fMemDep (le_of_eq ?_) (powMemDep_4 (elimCoeffDen_4 v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natBd]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp
/-- 证明左端属于 smDep p _ K 1 (2 * θ)。 -/ lemma elimCoeffDen_3 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : psIdl (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ smDep p _ K 1 (θ - idlEqP p 1 a)) (hdegAux : ∀ a ∈ F.support, idlEqP p 1 a ≤ θ)
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    (degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
      F).coeff I ∈
      smDep p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [degNeEval, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprodA := coeffMemDep_3 (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * natBd p v))
    (fun v _ => coeffMemDep_2 (elimCoeffDen_2 (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : psIdl _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      smDep p _ K 1 (θ - idlEqP p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeffMemDep hC hprodA I
  refine fMemDep ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * natBd p v) = 2 * idlEqP p 1 a := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := hdegAux a ha
  linarith
/-- 证明给定元素属于指定的滤过层。 -/ lemma cardShift {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m)
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    elimCoeffDen (p := p) (m := m) K σ r' r w Q I ∈
      smDep p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have hValuePos_26 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      smDep p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - idlEqP p 1 a) := by
    intro a
    rw [zRange, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [mvPolyEqCoeff_2]
      exact denAux_5 (coeffMemMvPoly D Q hQ a)
    · exact Submodule.zero_mem _
  have hdegAux : ∀ a ∈ (zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).support,
      idlEqP p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have hNeA := mem_support_iff.mp ha
    have h := hF a
    rw [depIffSupp] at h
    obtain ⟨c, hc⟩ : ((zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hNeA (support_eq_empty.mp h)
    have := h c hc
    have := valNonneg32 (p := p) c
    linarith
  refine fMemDep ?_ (elimCoeffDen_3 _ hF hdegAux I)
  push_cast
  push_cast at hValuePos_26
  linarith
/-- 化简左端为 P。 -/ lemma linearMapAux {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : degNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [degNeEval, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl
/-- 证明左端非零。 -/ lemma elimCoeffNeZero (hInv : PrimeCharPCond_13) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : HermiteH p m w (shift p m x Q)) (hslAux : HermiteCondCond p m K x fun l k => (x l).coeff 0 * A l k)
    (hspanA : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : zRange p m w (shift p m x Q) ≠ 0) :
    degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose bbA hAddEqMatrixEq hbbImpl using fun l' : σ ⊕ Fin r => hspanA fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let sgEquiv3 : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => hAddEqMatrixEq l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * hAddEqMatrixEq l' a - ∑ k', A (.inr k) k' * bbA l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => bbA l' k
  have binLam : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, elimCoeff_2 x ν l a * sgEquiv3 a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := hbbImpl l' s
      have hx0 := hx (.inl s)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sgEquiv3, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * hAddEqMatrixEq l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * bbA l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * bbA l' k + ∑ a, (ν (.inl s, a)).coeff 0 * hAddEqMatrixEq l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sgEquiv3, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    hslAux Ω (fun l l' => ∑ a, elimCoeff_2 x ν l a * sgEquiv3 a l') b
  have hfunAux : (fun l a => ∑ a', elimCoeff_2 x ν l a' * sgEquiv3 a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (binLam l a).symm
  rw [hfunAux, Algebra.algebraMap_self, MvPolynomial.map_id, linearMapAux, ← sumEq_25, hT, map_zero] at key
  exact key
end Section
end Arithmetic.V.SubIffFam.PrimeCharPCond_7
end
end

/- P.M55630 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
open Arithmetic.V.SubIffFam.PrimeCharPCond_7
section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 用有限积定义 inrSuccPos。 -/ def inrSuccPos {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    psIdl K fun _ : LeadCarrier ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀
/-- 证明给定元素属于指定的滤过层。 -/ private lemma depMembership_13 {ι : Type} {K : Type} [Field K] (v : inrE fun _ : ι => m + 1)
    (hvAux : v.1.2 = 0) (a : ℕ) :
    (X v : psIdl K fun _ : ι => m + 1) ^ a ∈ smDep p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [depIffSupp]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : inrE (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * natBd p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [natBd, hvAux, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)
/-- 归纳得给定元素属于指定的滤过层。 -/ private lemma prodMemSubmodDep_9 {ι κ : Type} {K : Type} [Field K] (v : κ → inrE fun _ : ι => m + 1)
    (hvAux : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : psIdl K fun _ : ι => m + 1) ^ b j) ∈
      smDep p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [depIffSupp]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : psIdl K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [idlEqP]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mulDep (depMembership_13 (p := p) (K := K) (v j) (hvAux j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this
/-- 证明给定元素属于指定的滤过层。 -/ private lemma renameMemSubmodDep_3 {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : psIdl K fun _ : ι => m + 1} (hR : R ∈ smDep p _ K 1 γ) :
    (rename (fun v : inrE (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      inrE fun _ : ζ => m + 1)) R : psIdl K fun _ : ζ => m + 1) ∈ smDep p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := depIffSupp.1 hR
  refine depIffSupp.2 ?_
  have hinj : Function.Injective (fun v : inrE (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      inrE fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [idlEqP]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl
/-- 证明给定元素属于指定的滤过层。 -/ private lemma submodDepCApply {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ smDep p _ K 1 γ) :
    inrSuccPos (m := m) c a b R₀ ∈ smDep p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : psIdl K fun _ : LeadCarrier ι r' r => m + 1) ∈ smDep p _ K 1 0 := by
    rw [depIffSupp]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [idlEqP]
  have h1 := mulDep (mulDep (mulDep hC (depMembership_13 (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : inrE fun _ : LeadCarrier ι r' r => m + 1) rfl a))
    (prodMemSubmodDep_9 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      inrE fun _ : LeadCarrier ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (renameMemSubmodDep_3 (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1
omit [Fact p.Prime] in
/-- 将左端的代入值写成右端的结构映射的取值。 -/ private lemma algebraMapInr {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : Pt p (LeadCarrier ι r' r) S) :
    ev K _ z (inrSuccPos (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold inrSuccPos
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact APF.PPM.WCP.depEqCoeff z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact APF.PPM.WCP.depEqCoeff z _
  · exact aeval_rename _ _ _
/-- 证明 R ∈ smDep p dep K ω γ'。 -/ private lemma depBound_11 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : psIdl K dep} (h : R ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : R ∈ smDep p dep K ω γ' := by
  rw [depIffSupp] at h ⊢
  exact fun a ha => (h a ha).trans hγ
/-- 给出 artinLSeriesFilter 的等价表达式。 -/ private lemma algebraMapEq_37 {F : Type} [Field F] {artinLSeriesFilter b U E binaryPolySubIff_2 n1 n2A toNNRealSubm X colEqMemValSubring BinaryPolynomial MumfordTateBounds ConstAlgebraMapMemCond submodAux_31 : F}
    (hR : U * (submodAux_31 * artinLSeriesFilter) = X * ConstAlgebraMapMemCond) (hMp : submodAux_31 * MumfordTateBounds = E * n2A) (hMulEqOne_5 : E * binaryPolySubIff_2 = 1)
    (h12 : n1 * n2A = toNNRealSubm) (hP : colEqMemValSubring * BinaryPolynomial = MumfordTateBounds) (hβ : b * toNNRealSubm * U = X * BinaryPolynomial)
    (hNeA : U * E * n2A * BinaryPolynomial ≠ 0) : artinLSeriesFilter = b * (binaryPolySubIff_2 * n1 * colEqMemValSubring * ConstAlgebraMapMemCond) := by
  apply mul_left_cancel₀ hNeA
  linear_combination (-(U * BinaryPolynomial * artinLSeriesFilter)) * hMp + (BinaryPolynomial * MumfordTateBounds) * hR -
    (U * n2A * n1 * colEqMemValSubring * BinaryPolynomial * b * ConstAlgebraMapMemCond) * hMulEqOne_5 - (U * b * ConstAlgebraMapMemCond * colEqMemValSubring * BinaryPolynomial) * h12 -
    (U * b * ConstAlgebraMapMemCond * toNNRealSubm) * hP - (MumfordTateBounds * ConstAlgebraMapMemCond) * hβ
end Section
/-- 给出 ∑ i, X * f i * (E * g i / P) 的等价表达式。 -/ private lemma sumEq_192 {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- 证明条件 ArithCond_52。 -/ theorem hspanCharP : ArithCond_52 := by
  intro hInv hNO hTypeAux_8 hIntegrableGtMul p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ hjacImpl hx hslAux hν
    hspanA θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨hAevalGtElim, hSection_2, hQV, hLogLePow_11⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := shiftNeZero x Q hAevalGtElim
  have hT := elimCoeffNeZero hInv Q x A ν w hx hw hslAux hspanA hP
  set T := degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q)) with hTdef
  obtain ⟨I, hI, hIsMaximalEqIdeal_2⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => domDeg p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → elimCoeff_2 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, domDeg p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := supportLeSum _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold zRange at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := supportBound_5 x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (hSection_2 c hc l))
  have hper : ∀ k : Fin r, domDeg p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' hNeA
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact hNeA (by simp [elimCoeff_2, hl]))
    simpa using this
  have coeff52 : ∑ i, domDeg p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have hAddEq_64 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w hQV
    (fun i j _ => by rw [hρ i]) hjacImpl htan hw I hI
  have hlowAux : ∀ j : Fin r, l' * p ^ m ≤ domDeg p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => domDeg p I (.inr k))
      (Finset.mem_univ j)
    have hrestA : ∑ k ∈ Finset.univ.erase j, domDeg p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have hByEq_12 : idlEqP p 1 I ≤ θ := by
    rw [PrimeCharPCond_7.depE, div_le_iff₀ hpos]
    exact_mod_cast coeff52
  refine ⟨elimCoeffDen (p := p) (m := m) K σ r' r w Q I, cardShift D w Q hSection_2 I, ?_, ?_⟩
  · rw [elimAux_42]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ sectionAux he₀
  obtain ⟨R₀, hR₀, hPowEqPowMul_5⟩ := hIntegrableGtMul p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (hLogLePow_11 e ε N sectionAux) hByEq_12
  refine ⟨inrSuccPos (m := m) ((e₀ : K)⁻¹ ^ (∑ i, domDeg p I i)) (θ * p ^ m - ∑ a, domDeg p I (.inl a))
    (fun j => domDeg p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine depBound_11 (submodDepCApply _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, domDeg p I (.inl a) + ∑ j, (domDeg p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (domDeg p I (.inr j) - l' * p ^ m) ≤ ∑ j, domDeg p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, domDeg p I (.inr j) ≤ ∑ i, domDeg p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, domDeg p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have hdivAux : (((θ * p ^ m - ∑ a, domDeg p I (.inl a) +
        ∑ j, (domDeg p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at hdivAux ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy gam_3 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', Pt.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have hsh : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := shiftEqAlgebraMap (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : HermiteH p m w (shift p m x' Q) := hsh ▸ subE7 _ hw
  have hwI := finsuppEqW (p := p) (m := m) (elimCoeff_2 x ν) w _ I hI
  have hR := hPowEqPowMul_5 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := gam_3
  choose indepCond hAddEqEq using hA1
  choose bjImpl sectionAux_2 cjA sectionAux_4 hValDistinct_6 sectionAux_3 using hA2
  set E : Ω' := (e₀ : Ω') with hBall2
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * sectionAux_2 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * cjA j i / π₀ (some j)) a) b
  let matA20 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * indepCond a' k) (fun j => E * bjImpl j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (elimCoeff_2 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * matA20 k a := by
    funext l a
    have hCoeffEqAlgebraMap_2 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', Pt.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := hAddEqEq a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * indepCond a k) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      simp only [Fintype.sum_sum_type, elimCoeff_2, M, matA20, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := sectionAux_3 j l
      simp only at h
      have hSection : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * bjImpl j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * sectionAux_2 j a +
            Sum.elim (fun _ => 0) (cjA j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matA20]
        simp only [sumEq_192]
        ring
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matA20]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sumEq_192]
        ring
  have hlinAux : degNeEval p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (zRange p m w (shift p m x' Q)) =
      degNeEval p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, hsh, ← coeffMapCoeffWeightedHomogEq,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw hslAux
        Ω' _ matA20, hTdef, mvPolyEq_28, sumEq_25]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, hValDistinct_6 j i (by rw [Fin.lt_def]; omega)]
  have htriAux := coeffEq_30 hTypeAux_8 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => hIsMaximalEqIdeal_2 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [hlinAux, htriAux, MvPolynomial.coeff_map] at hR
  have filter54 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at filter54
  rw [elimAux_42, algebraMapInr]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at filter54
  have hValueNeZero : ∀ o, π₀ o ≠ 0 := hπ
  have zMod_271 : ∑ a, domDeg p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ coeff52
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ domDeg p I i) * ∏ j, π₀ (some j) ^ domDeg p I (.inr j) =
      E ^ (∑ i, domDeg p I i) * π₀ none ^ (∑ a, domDeg p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ domDeg p I (.inr j) * π₀ (some j) ^ domDeg p I (.inr j) =
        E ^ domDeg p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, sectionAux_4, mul_one]
      field_simp [hValueNeZero (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine algebraMapEq_37 hR hMp (E := E ^ (∑ i, domDeg p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, domDeg p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel zMod_271]) ?_ filter54 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (domDeg p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ domDeg p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (hlowAux j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (hValueNeZero none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => hValueNeZero (some j)
end Arithmetic.V.SubIffFam
end
end

/- P.M55378 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_9
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
section Weight
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]
/-- 证明条件 HermiteH p m 0 P。 -/ theorem zeroLe_3 (P : psIdl S fun _ : ι => m + 1) : HermiteH p m 0 P :=
  fun _ _ => Nat.zero_le _
/-- 证明条件 HermiteH p m w P。 -/ theorem HermiteH.mono {w w' : ℕ} {P : psIdl S fun _ : ι => m + 1} (h : w ≤ w')
    (hP : HermiteH p m w' P) : HermiteH p m w P :=
  fun a ha => h.trans (hP a ha)
/-- 证明条件 HermiteH p m w (P + Q)。 -/ theorem HermiteH.add {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P)
    (hQ : HermiteH p m w Q) : HermiteH p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 证明条件 HermiteH p m (w + w') (P * Q)。 -/ theorem HermiteH.mul {w w' : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P)
    (hQ : HermiteH p m w' Q) : HermiteH p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q ha)
  rw [map_add]
  exact add_le_add (hP b hb) (hQ c hc)
/-- 证明条件 HermiteH p m w (-P)。 -/ theorem HermiteH.exAlgClos {w : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P) :
    HermiteH p m w (-P) := by
  intro a ha
  exact hP a (by simpa using ha)
/-- 用理想定义 idealAux_11。 -/ def idealAux_11 (w : ℕ) : Ideal (psIdl S fun _ : ι => m + 1) :=
  { carrier := {P | HermiteH p m w P}
  , add_mem' := HermiteH.add
    zero_mem' := fun a ha => by simp at ha
    smul_mem' c P hP := by
      simpa using HermiteH.mul (zeroLe_3 (p := p) c) hP }
/-- 以 1 作为单项式权重的下界。 -/ theorem oneLeFinsupp_2 [Fact p.Prime] {a : inrE (fun _ : ι => m + 1) →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 ha
  have hw : 1 ≤ depAux_2 p m v.1.2 := by
    have : v.1.2 < m + 1 := v.2
    unfold depAux_2
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (by omega))
  have := Finsupp.le_weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)
    (s := v) (by omega) a
  have hv' : a v ≠ 0 := by simpa using hvAux
  omega
/-- 证明条件 HermiteH p m 1 P。 -/ theorem mvPolyMemSupportIff [Fact p.Prime] {P : psIdl S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  intro a ha
  refine oneLeFinsupp_2 (p := p) fun h0 => ?_
  subst h0
  exact (MvPolynomial.mem_support_iff.1 ha) (by simpa [constantCoeff_eq] using h)
/-- 证明 constantCoeff P = 0。 -/ theorem constantCoeffEqZero {w : ℕ} (hw : 0 < w) {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have := hP 0 (MvPolynomial.mem_support_iff.2 h)
  simp at this
  omega
end Weight
section Unit
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι Ω : Type} [Field Ω]
/-- 证明条件 HermiteH p m t q。 -/ theorem HermiteH.aAux {t : ℕ} {s q : psIdl Ω fun _ : ι => m + 1} (hs : constantCoeff s ≠ 0)
    (h : HermiteH p m t (s * q)) : HermiteH p m t q := by
  set c := constantCoeff s
  set n := s - C c
  have hn : HermiteH p m 1 n := mvPolyMemSupportIff (by simp [n, c])
  have hq : q = C c⁻¹ * (s * q) - C c⁻¹ * (n * q) := by
    simp only [n]
    rw [← mul_sub, sub_mul, sub_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
  suffices ∀ k ≤ t, HermiteH p m k q from this t le_rfl
  intro k
  induction k with
  | zero => exact fun _ => zeroLe_3 q
  | succ k ih =>
    intro hk
    have h1 : HermiteH p m (k + 1) (C c⁻¹ * (s * q)) := by
      simpa using HermiteH.mul (zeroLe_3 (p := p) (C c⁻¹)) (HermiteH.mono hk h)
    have h2 : HermiteH p m (k + 1) (C c⁻¹ * (n * q)) := by
      have := HermiteH.mul (zeroLe_3 (p := p) (C c⁻¹)) (HermiteH.mul hn (ih (by omega)))
      simpa [add_comm] using this
    rw [hq, sub_eq_add_neg]
    exact HermiteH.add h1 (HermiteH.exAlgClos h2)
end Unit
section Local
variable {Ω V : Type} [Field Ω]
/-- 归纳得 q - C (eval a q) 属于右端集合。 -/ theorem evalMemIdeal_2 (a : V → Ω) (q : MvPolynomial V Ω) :
    q - C (eval a q) ∈ Ideal.span (Set.range fun w => X w - C (a w)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr =>
    rw [map_add, C_add, add_sub_add_comm]
    exact Ideal.add_mem _ hq hr
  | mul_X q v hq =>
    have e : q * X v - C (eval a (q * X v)) =
        (q - C (eval a q)) * X v + C (eval a q) * (X v - C (a v)) := by
      simp only [map_mul, eval_X]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩))
/-- 选取 s 使 eval a s ≠ 0。 -/ theorem mulMemIdeal [Fintype V] [DecidableEq V] (E : V → MvPolynomial V Ω)
    (a : V → Ω) (hE : ∀ v, eval a (E v) = 0)
    (hdetAux : (Matrix.of fun v w => eval a (pderiv w (E v))).det ≠ 0) :
    ∃ s, eval a s ≠ 0 ∧ ∀ q, eval a q = 0 → s * q ∈ Ideal.span (Set.range E) := by
  set D : V → MvPolynomial V Ω := fun w => X w - C (a w)
  have hD : ∀ q, eval a q = 0 → q ∈ Ideal.span (Set.range D) := fun q hq => by
    simpa [hq] using evalMemIdeal_2 a q
  choose G hG using fun v => (Ideal.mem_span_range_iff_exists_fun).1 (hD (E v) (hE v))
  have hPolyEqZero_2 : ∀ v u, eval a (pderiv u (E v)) = eval a (G v u) := by
    intro v u
    rw [← hG v, map_sum, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, D, map_sub, pderiv_X, pderiv_C,
      sub_zero, eval_X, eval_C, sub_self]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
  refine ⟨(Matrix.of G).det, ?_, fun q hq => ?_⟩
  · rw [RingHom.map_det]
    convert hdetAux using 2
    ext v w
    simp [hPolyEqZero_2]
  · have hDE : ∀ w, (Matrix.of G).det * D w ∈ Ideal.span (Set.range E) := by
      intro w
      have e : (Matrix.of G).det * D w =
          ∑ v, (Matrix.of G).adjugate w v * E v := by
        have h1 : (Matrix.of G).adjugate.mulVec ((Matrix.of G).mulVec D) =
            (Matrix.of G).det • D := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 := congrFun h1 w
        have h3 : (Matrix.of G).mulVec D = E := by
          funext v
          simp [Matrix.mulVec, dotProduct, hG v]
        rw [h3] at h2
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
        exact h2.symm
      rw [e]
      exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hD q hq)
    rw [← hc, Finset.mul_sum]
    refine Ideal.sum_mem _ fun w _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hDE w)
end Local
section Eval
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι : Type} [Field K]
/-- 化简左端为 (mvPolyWittVector p K x F).coeff j。 -/ theorem aevalEqEqCoeff {S : Type} [CommRing S] [Algebra K S] (x : Pt p ι S)
    (F : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < m + 1) :
    ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F).coeff j) =
      (mvPolyWittVector p K x F).coeff j := by
  set mvPMonomial := (ev K (fun _ : ι => m + 1) x).toRingHom
  have h1 : ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F).coeff j) =
      (WittVector.map mvPMonomial (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  have hf : ((WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mvPMonomial)).comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))) =
      (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map (algebraMap K S)) := by
    refine RingHom.ext fun w => TruncatedWittVector.ext fun i => ?_
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact (ev K (fun _ : ι => m + 1) x).commutes _
  have hg : (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mvPMonomial) ∘
      aevalId p (fun _ : ι => m + 1) K = (WittVector.truncate (p := p) (m + 1)) ∘ x := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, WittVector.coeff_truncate,
      WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left i.2]
    exact aeval_X _ _
  have key : WittVector.truncate (p := p) (m + 1) (WittVector.map mvPMonomial
      (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F)) =
      WittVector.truncate (m + 1) (mvPolyWittVector p K x F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [← RingHom.comp_apply, MvPolynomial.eval₂_comp_left, hf, hg, MvPolynomial.eval₂_comp_left]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) key
  simpa only [WittVector.coeff_truncate] using this
/-- 给出 constantCoeff ((x' l).coeff j) 的等价表达式。 -/ theorem constantCoeffEqCoeff_4 {Ω κ : Type} [CommRing Ω] [Fintype κ] {x : Pt p ι Ω}
    {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : EffectiveCurveHeights p m x J x') (l : ι) {j : ℕ}
    (hj : j < m + 1) : constantCoeff ((x' l).coeff j) = (x l).coeff j := by
  set d := x' l - WittVector.map C (x l)
  have hd : ∀ j < m + 1, constantCoeff (d.coeff j) = 0 := by
    intro j hj
    have h0 := constantCoeffEqZero (Nat.succ_pos _) (h ⟨(l, j), hj⟩)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, degNeEval]
    erw [aeval_X]
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    erw [constantCoeff_X]
    exact mul_zero _
  have hx : WittVector.map constantCoeff (x' l) =
      x l + WittVector.map (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) d := by
    have e : x' l = WittVector.map C (x l) + d := by simp [d]
    rw [e, map_add]
    congr 1
    ext n
    simp [WittVector.map_coeff]
  have ht : WittVector.truncate (m + 1) (WittVector.map constantCoeff (x' l)) =
      WittVector.truncate (m + 1) (x l) := by
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) d) = 0 := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.map_coeff, hd i i.2]
      simp
    rw [hx, map_add, h0, add_zero]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) ht
  simpa only [WittVector.coeff_truncate, WittVector.map_coeff] using this
/-- 给出 constantCoeff 的计算公式。 -/ theorem constantCoeffEqAdd_2 {Ω κ : Type} [CommRing Ω] [Algebra K Ω] [Fintype κ]
    {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : EffectiveCurveHeights p m x J x')
    (f : MatCoeffCarrier K (m + 1) ι) :
    constantCoeff (ev K (fun _ : ι => m + 1) x' f) = ev K (fun _ : ι => m + 1) x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [ev, aeval_X]
    exact constantCoeffEqCoeff_4 h v.1.1 v.2
end Eval
end Arithmetic.V.SubIffFam.PrimeCharPCond_9
end
end

/- P.M44845 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
/-- 归纳得两侧 eval₂ 的值相同。 -/ private theorem evalEq_132 {R S σ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] (f : R →+* S) (x : σ → S) (l : σ) {d : S} (hd : d * d = 0)
    (F : MvPolynomial σ R) :
    eval₂ f (fun v => x v + if v = l then d else 0) F =
      eval₂ f x F + d * eval₂ f x (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]; ring
  | mul_X a v ha =>
    simp only [eval₂_mul, eval₂_X, ha, Derivation.leibniz, smul_eq_mul, eval₂_add, pderiv_X]
    by_cases h : v = l
    · subst h
      simp only [ite_true, Pi.single_eq_same, eval₂_one, mul_one]
      linear_combination (eval₂ f x (pderiv v a)) * hd
    · simp only [h, ite_false, Pi.single_apply, eval₂_zero, mul_zero, add_zero]
      ring
/-- 给出 WittVector.verschiebung^[j] (c + e) 的等价表达式。 -/ private theorem wittVectorEq_16 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (c e : WittVector p R) (j : ℕ) :
    WittVector.verschiebung^[j] (c + e) =
      WittVector.verschiebung^[j] c + WittVector.verschiebung^[j] e := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]
/-- 证明所列各项维特向量条件。 -/ private theorem wittVectorEqCoeff_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (z w : WittVector p R) (j : ℕ) :
    (∀ k < j, (z + WittVector.verschiebung^[j] w).coeff k = z.coeff k) ∧
      (z + WittVector.verschiebung^[j] w).coeff j = z.coeff j + w.coeff 0 := by
  classical
  set a : WittVector p R := WittVector.mk p fun k => if k < j then z.coeff k else 0
  set b : WittVector p R := WittVector.mk p fun k => z.coeff (k + j)
  have hdis : ∀ c : WittVector p R, ∀ n,
      a.coeff n = 0 ∨ (WittVector.verschiebung^[j] c).coeff n = 0 := by
    intro c n
    by_cases hn : n < j
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero c hn)
    · left; simp [a, hn]
  have hcoeff : ∀ c : WittVector p R, ∀ n, (a + WittVector.verschiebung^[j] c).coeff n =
      a.coeff n + (WittVector.verschiebung^[j] c).coeff n :=
    fun c n => WittVector.coeff_add_of_disjoint n _ _ (hdis c)
  have hz : z = a + WittVector.verschiebung^[j] b := by
    ext n
    rw [hcoeff]
    by_cases hn : n < j
    · simp [a, hn, WittVector.iterate_verschiebung_coeff_eq_zero b hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff]
      simp [a, b, hn]
  have hsum : z + WittVector.verschiebung^[j] w = a + WittVector.verschiebung^[j] (b + w) := by
    rw [wittVectorEq_16, ← add_assoc, ← hz]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
    conv_rhs => rw [hz, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
  · rw [hsum, hcoeff]
    have h0 := WittVector.iterate_verschiebung_coeff (b + w) j 0
    rw [zero_add] at h0
    rw [h0, WittVector.add_coeff_zero]
    simp [a, b]
/-- 给出 (mvPolyWittVector p K x G).coeff 0 的等价表达式。 -/ private theorem coeffEqAeval_3 {p : ℕ} [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] (x : Pt p ι Ω) (G : MvPolynomial ι (WittVector p K)) :
    (mvPolyWittVector p K x G).coeff 0 =
      aeval (fun l => (x l).coeff 0) (G.map WittVector.constantCoeff) := by
  have h1 : (mvPolyWittVector p K x G).coeff 0 = WittVector.constantCoeff (mvPolyWittVector p K x G) := rfl
  rw [h1, mvPolyWittVector, coe_eval₂Hom, eval₂_comp_left, aeval_def, eval₂_map]
  congr 1
/-- 证明条件 PrimeCharPCond_39。 -/ theorem charPCharPOfInjectiveAlgebraMap : PrimeCharPCond_39 := by
  intro p _ m K Ω ι _ _ _ _ ρ x i l j hj
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (DualNumber Ω) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom Ω Ω) TrivSqZeroExt.inl_injective p
  set dualNumber_37 : Ω →ₐ[K] DualNumber Ω := TrivSqZeroExt.inlAlgHom K Ω Ω with hAlgebraMapNeRoot
  set F := ρ i with hF
  set v0 : inrE (fun _ : ι => m + 1) := ⟨(l, j), hj⟩ with hv0Aux
  set P := expAux_29 (m := m) ρ i j with hP
  set b : inrE (fun _ : ι => m + 1) → Ω := fun v => (x v.1.1).coeff v.1.2 with hb
  set x' : Pt p ι (DualNumber Ω) := fun l' => WittVector.map (dualNumber_37 : Ω →+* DualNumber Ω) (x l')
  set d : WittVector p (DualNumber Ω) :=
    WittVector.verschiebung^[j] (WittVector.teichmuller p DualNumber.eps) with hd
  set y : Pt p ι (DualNumber Ω) := fun l' => x' l' + if l' = l then d else 0 with hy
  set y2 : Pt p ι (DualNumber Ω) := fun l' => WittVector.mk p fun k =>
    dualNumber_37 ((x l').coeff k) + if l' = l ∧ k = j then DualNumber.eps else 0 with hy2
  have hι : ∀ Q : psIdl K (fun _ : ι => m + 1), aeval (fun v => dualNumber_37 (b v)) Q = dualNumber_37 (aeval b Q) := by
    intro Q
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : ev K (fun _ : ι => m + 1) y2 P =
      dualNumber_37 (ev K (fun _ : ι => m + 1) x P) +
        DualNumber.eps * dualNumber_37 (ev K (fun _ : ι => m + 1) x (pderiv v0 P)) := by
    have hptAux : (fun v : inrE (fun _ : ι => m + 1) => (y2 v.1.1).coeff v.1.2) =
        fun v => dualNumber_37 (b v) + if v = v0 then DualNumber.eps else 0 := by
      funext v
      have hiff : v = v0 ↔ (v.1.1 = l ∧ v.1.2 = j) := by
        constructor
        · rintro rfl
          simp [hv0Aux]
        · rintro ⟨e1, e2⟩
          exact Subtype.ext (Prod.ext e1 e2)
      simp only [hy2, WittVector.coeff_mk, hb]
      by_cases h : v.1.1 = l ∧ v.1.2 = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.1 h))]
    have e1 : ev K (fun _ : ι => m + 1) y2 P =
        eval₂ (algebraMap K (DualNumber Ω)) (fun v => dualNumber_37 (b v) + if v = v0 then DualNumber.eps
          else 0) P := by
      rw [← hptAux]; rfl
    rw [e1, evalEq_132 _ _ _ DualNumber.eps_mul_eps, ← aeval_def, ← aeval_def,
      hι, hι]
    rfl
  have h2 : ev K (fun _ : ι => m + 1) y2 P = (mvPolyWittVector p K y2 F).coeff j :=
    PrimeCharPCond_9.aevalEqEqCoeff y2 F hj
  have ht : ∀ l', WittVector.truncate (j + 1) (y2 l') = WittVector.truncate (j + 1) (y l') := by
    intro l'
    refine TruncatedWittVector.ext fun k => ?_
    simp only [WittVector.coeff_truncate, hy2, hy, WittVector.coeff_mk]
    by_cases hl : l' = l
    · subst hl
      have hc := wittVectorEqCoeff_4 (x' l') (WittVector.teichmuller p DualNumber.eps) j
      simp only [ite_true, true_and]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), add_zero, hc.1 _ hk]
        simp [x', WittVector.map_coeff]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hc.2, WittVector.teichmuller_coeff_zero]
        simp [x', WittVector.map_coeff]
    · simp [hl, x', WittVector.map_coeff]
  have h3 : (mvPolyWittVector p K y2 F).coeff j = (mvPolyWittVector p K y F).coeff j := by
    have key : WittVector.truncate (j + 1) (mvPolyWittVector p K y2 F) =
        WittVector.truncate (j + 1) (mvPolyWittVector p K y F) := by
      simp only [mvPolyWittVector, coe_eval₂Hom]
      rw [eval₂_comp_left, eval₂_comp_left]
      congr 1
      funext l'
      exact ht l'
    have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using this
  have hdd : d * d = 0 := by
    rw [hd, WittVector.iterate_verschiebung_mul, ← iterate_map_mul, ← map_mul,
      DualNumber.eps_mul_eps, WittVector.teichmuller_zero, iterate_map_zero, iterate_map_zero]
  have h4 : mvPolyWittVector p K y F = mvPolyWittVector p K x' F + d * mvPolyWittVector p K x' (pderiv l F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    exact evalEq_132 _ x' l hdd F
  have h5 : ∀ G, mvPolyWittVector p K x' G =
      WittVector.map (dualNumber_37 : Ω →+* DualNumber Ω) (mvPolyWittVector p K x G) := by
    intro G
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [eval₂_comp_left]
    congr 1
  set submodAux_24 := mvPolyWittVector p K x F
  set unifIffSr := mvPolyWittVector p K x (pderiv l F)
  have h6Aux : (mvPolyWittVector p K y F).coeff j =
      dualNumber_37 (submodAux_24.coeff j) + DualNumber.eps * dualNumber_37 (unifIffSr.coeff 0 ^ p ^ j) := by
    rw [h4, h5, h5, hd, WittVector.iterate_verschiebung_mul_left,
      (wittVectorEqCoeff_4 _ _ j).2, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.map_coeff, WittVector.map_coeff, map_pow]
    rfl
  have h7 := congrArg TrivSqZeroExt.snd (h1.symm.trans (h2.trans (h3.trans h6Aux)))
  simp only [hAlgebraMapNeRoot, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps] at h7
  simp only [smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
    zero_add, MulOpposite.op_pow, MulOpposite.unop_pow] at h7
  rw [pderiv_map, ← coeffEqAeval_3]
  exact h7
end Arithmetic.V.SubIffFam
end
end

end
