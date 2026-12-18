import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination3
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

/-! 控制局部坐标代换产生的次数变化。 -/

/- P.M32738 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} {m : ℕ}
section HermiteH
/-- 证明条件 HermiteH。 -/ private lemma hermiteCondGtAdd {ι S : Type} [CommRing S] (w : ℕ) :
    HermiteH p m w (0 : psIdl S fun _ : ι => m + 1) := by
  intro a ha; simp at ha
/-- 证明条件 HermiteH p m w' P。 -/ private lemma hermiteCond {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P) : HermiteH p m w' P :=
  fun a ha => h.trans (hP a ha)
/-- 证明条件 HermiteH p m w (P + Q)。 -/ private lemma memUnionSupportAdd {ι S : Type} [CommRing S] {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w Q) : HermiteH p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 证明条件 HermiteH p m w (-P)。 -/ private lemma supportNeg {ι S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) : HermiteH p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha
/-- 证明条件 HermiteH p m w (P - Q)。 -/ private lemma subEqAddNegSupportNeg {ι S : Type} [CommRing S] {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w Q) : HermiteH p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact memUnionSupportAdd hP (supportNeg hQ)
/-- 证明条件 HermiteH p m (w + w') (P * Q)。 -/ private lemma memAddSupportMul {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (hQ : HermiteH p m w' Q) : HermiteH p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 证明条件 HermiteH p m w (P * Q)。 -/ private lemma zeroLe_2 {ι S : Type} [CommRing S] {w : ℕ} (P : psIdl S fun _ : ι => m + 1)
    {Q : psIdl S fun _ : ι => m + 1} (hQ : HermiteH p m w Q) : HermiteH p m w (P * Q) := by
  simpa using memAddSupportMul (w := 0) (fun a _ => Nat.zero_le _) hQ
/-- 证明条件 HermiteH p m w (∑ k ∈ s, f k)。 -/ private lemma sumMembership_6 {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → psIdl S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteH p m w (f k)) :
    HermiteH p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (HermiteH p m w) (fun _ _ => memUnionSupportAdd) (hermiteCondGtAdd w) h
/-- 归纳得条件 HermiteH p m (k * w) (P ^ k)。 -/ private lemma succPowSucc_9 {ι S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) (k : ℕ) : HermiteH p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact memAddSupportMul ih hP
/-- 归纳得条件 HermiteH。 -/ private lemma sumMemProd_3 {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → psIdl S fun _ : ι => m + 1) (h : ∀ k ∈ s, HermiteH p m (w k) (f k)) :
    HermiteH p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact memAddSupportMul (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
/-- 将左端的单项式权重写成右端的有限和。 -/ private lemma finsuppEqInl {ι : Type} (a : inrE (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a =
      ∑ v ∈ a.support, a v * depAux_2 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl
/-- 证明 depAux_2 p m j 为正。 -/ private lemma valuePos_35 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < depAux_2 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)
/-- 证明条件 HermiteH。 -/ private lemma addGt_23 {ι S : Type} [CommRing S] (v : inrE fun _ : ι => m + 1) :
    HermiteH p m (depAux_2 p m v.1.2) (X v : psIdl S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [finsuppEqInl]
/-- 证明条件 HermiteH p m 1 P。 -/ private lemma memSupportIffConstantCoeffEq [Fact p.Prime] {ι S : Type} [CommRing S] {P : psIdl S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr hvAux
  rw [finsuppEqInl]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * depAux_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hvAux (valuePos_35 v.2).ne')
/-- 证明条件 HermiteH。 -/ private lemma aevalXSumMembership {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) : HermiteH p m (depAux_2 p m v.1.2) (degNeEval p m J (X v)) := by
  rw [degNeEval, aeval_X]
  exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (addGt_23 (S := S) ⟨(k, v.1.2), v.2⟩)
/-- 证明条件 HermiteH p m (w + s) (eval₂ φ g P)。 -/ private lemma evalAux_15 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* psIdl S fun _ : ι => m + 1) (g : inrE (fun _ : κ₁ => m + 1) → psIdl S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : psIdl A fun _ : κ₁ => m + 1} (hP : HermiteH p m w P) : HermiteH p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine sumMembership_6 _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine zeroLe_2 _ ?_
  have hDistBound_9 := hP d hd
  have hd0Aux : d ≠ 0 := by rintro rfl; simp at hDistBound_9; omega
  obtain ⟨v0, hv0Aux⟩ := Finsupp.support_nonempty_iff.mpr hd0Aux
  rw [Finsupp.prod]
  refine hermiteCond ?_ (sumMemProd_3 d.support (fun v => d v * (depAux_2 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => succPowSucc_9 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv0Aux)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) hv0Aux)
  rw [finsuppEqInl] at hDistBound_9
  simp only [mul_add, Finset.sum_add_distrib]
  omega
end HermiteH
section Witt
variable [Fact p.Prime]
/-- 给出 WittVector.truncate (j + 1) a 的等价表达式。 -/ private lemma wittVectorEq_70 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)
/-- 证明 a.coeff j = a'.coeff j。 -/ private lemma coeffEq_105 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this
/-- 证明 (a - b).coeff j = a.coeff j。 -/ private lemma coeffEq_109 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeffEq_105
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    wittVectorEq_70 fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]
omit [Fact p.Prime] in
/-- 化简左端为 X ⟨(k, j), hj⟩。 -/ private lemma aevalIdEqZero {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [aevalId, WittVector.coeff_mk, show j ≤ m by omega]
/-- 给出 (eval x f).coeff 0 的等价表达式。 -/ private lemma powerSeriesEq {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl
end Witt
section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]
omit [Fact p.Prime] in
/-- 证明 constantCoeff P = 0。 -/ private lemma constantCoeffEqZero {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : psIdl S fun _ : ι => m + 1} (h : HermiteH p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega
/-- 证明条件 HermiteH。 -/ private lemma coeffAux_18 (pAux : PrimeCharPCond_4) {κ : Type} (s : ℕ)
    (a b : WittVector p (psIdl Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := pAux p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* psIdl Ω fun _ : Fin 2 => m + 1)
      ((0 : Pt p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * aevalId p (fun _ : Fin 2 => m + 1) Ω k) =
      aevalId p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : HermiteH p m (depAux_2 p m j + 1)
      ((eval₂ (WittVector.map C) (aevalId p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : Pt p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        degNeEval p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : HermiteH p m (depAux_2 p m j + 1)
      ((aevalId p (fun _ : Fin 2 => m + 1) Ω 0 + aevalId p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [degNeEval]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : inrE (fun _ : Fin 2 => m + 1) → psIdl Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := evalAux_15 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (psIdl Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (aevalId p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply wittVectorEq_70
    intro i hi
    rw [WittVector.map_coeff, aevalIdEqZero k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((aevalId p (fun _ : Fin 2 => m + 1) Ω 0 +
      aevalId p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeffEq_105
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring
omit [CharP Ω p] in
/-- 化简左端为 (eval x f).coeff 0。 -/ private lemma powerSeriesEq_8 {ι κ : Type} (x : Pt p ι Ω)
    (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [powerSeriesEq, powerSeriesEq, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]
omit [CharP Ω p] in
/-- 给出 constantCoeff ((x' l).coeff 0) 的等价表达式。 -/ private lemma constantCoeffEqCoeff_3 {ι κ : Type} [Fintype κ] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : EffectiveCurveHeights p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : HermiteH p m (depAux_2 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - degNeEval p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := constantCoeffEqZero (by omega) h0
  have e1 := constantCoeffEqZero (valuePos_35 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (aevalXSumMembership (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0
/-- 选取满足所列约束的 M。 -/ private lemma idealOfVarsEq {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvAux
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun hvAux i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this
end Newton
section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]
/-- 选取 x' 使 EffectiveCurveHeights p m x J x'。 -/ private lemma evalBoundAux_10 (pAux : PrimeCharPCond_4) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, rowAux (m + 1) (eval x (ρ i)) 0)
    (hJA : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : Pt p ι (psIdl Ω fun _ : κ => m + 1), EffectiveCurveHeights p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := pAux p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : HermiteH p m (depAux_2 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hlinAux : degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [degNeEval]
    refine (aeval_X _ _).trans ?_
    simp [hJA i hi, zero_pow hp0]
  rw [hlinAux, sub_zero, coeffEq_109] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]
/-- 选取满足所列约束的 x''。 -/ private lemma xLeEval (pAux : PrimeCharPCond_4) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (hLogLePow_14 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (hx' : EffectiveCurveHeights p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : Pt p ι (psIdl Ω fun _ : κ => m + 1), EffectiveCurveHeights p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      HermiteH p m (depAux_2 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (psIdl Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with hBall2
  have hEImpl : ∀ i ∉ T, ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s) ((E i).coeff j) := hE
  set c : inrE (fun _ : ι => m + 1) → psIdl Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have hCNotMemAdjoin : ∀ v, HermiteH p m (depAux_2 p m v.1.2 + s) (c v) := by
    intro v
    have hvAux : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact hermiteCondGtAdd _
    · exact supportNeg (hEImpl _ h _ (by omega))
  have hMatrixNeHA : ∀ k j (hj1 : j < m + 1), HermiteH p m (depAux_2 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => hCNotMemAdjoin _
  set σ : (psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* psIdl Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have hMulEqSubMem : ∀ {w : ℕ} (_ : 0 < w) {P : psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      HermiteH p m w P → HermiteH p m (w + s) (σ P) :=
    fun hw _ hP => evalAux_15 (RingHom.id _) c s hCNotMemAdjoin hw hP
  have bijOnAux_6 : ∀ y : WittVector p (psIdl Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have hAddGt_3 : ∀ (K : ι → ι → psIdl Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (degNeEval p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [degNeEval]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → psIdl Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set algebraicNumbers_3 : ι → MvPolynomial ι (WittVector p (psIdl Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with hRStrictBound
  obtain ⟨h3, hY⟩ := pAux p m (psIdl Ω fun _ : κ => m + 1) ι ι x' J'
  set powBdA2 : Pt p ι (psIdl (psIdl Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      aevalId p (fun _ : ι => m + 1) (psIdl Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → psIdl Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0 * J' l k with hG
  have hY' : EffectiveCurveHeights p m (fun i => eval x' (algebraicNumbers_3 i)) G
      (fun i => eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i)) := hY powBdA2 h3 ι algebraicNumbers_3
  have hx0 := constantCoeffEqCoeff_3 hx'
  refine ⟨fun l => WittVector.map σ (powBdA2 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        HermiteH p m (depAux_2 p m j + s) ((WittVector.map σ (powBdA2 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((powBdA2 l - WittVector.map C (x' l)).coeff j - degNeEval p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (powBdA2 l) - x' l).coeff j =
          σ ((powBdA2 l - WittVector.map C (x' l)).coeff j - degNeEval p m J' (X ⟨(l, j), hj1⟩)) +
            σ (degNeEval p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnAux_6]
      rw [e1, hAddGt_3]
      refine memUnionSupportAdd (hermiteCond (by omega) (hMulEqSubMem (by omega) h)) ?_
      exact sumMembership_6 _ _ fun k _ => zeroLe_2 _ (hMatrixNeHA _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have hCardEqMulLeMul_2 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change HermiteH p m (depAux_2 p m j + 1)
      ((WittVector.map σ (powBdA2 l) - WittVector.map C (x l)).coeff j -
        degNeEval p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : HermiteH p m (depAux_2 p m j) (degNeEval p m J (X ⟨(l, j), hj2⟩)) := aevalXSumMembership J _
      simpa using memUnionSupportAdd (hermiteCond (by omega) h) h'
    have hsum := coeffAux_18 pAux 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (powBdA2 l) - x' l) ha (fun j hj => hermiteCond (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (powBdA2 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l) := by ring
    have h : HermiteH p m (depAux_2 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have e3A : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l)).coeff j -
        degNeEval p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (powBdA2 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (powBdA2 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - degNeEval p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (powBdA2 l) - x' l).coeff j := by ring
    rw [e3A]
    exact memUnionSupportAdd (memUnionSupportAdd (by simpa using hsum) h) (hermiteCond (by omega) (hδ l j hj))
  ·
    intro i hi
    have hring : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* psIdl Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have hvalAux : eval₂ (WittVector.map C) (fun l => WittVector.map σ (powBdA2 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i)) := by
      rw [eval₂_comp_left, hRStrictBound]
      simp only
      rw [eval₂_map, hring]
      rfl
    set Y := eval₂ (WittVector.map C) powBdA2 (algebraicNumbers_3 i) with hAlgebraMapEqAeval
    have hEi : eval x' (algebraicNumbers_3 i) = E i := by simp only [hRStrictBound, hBall2]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (algebraicNumbers_3 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [hRStrictBound]
        rw [pderiv_map]
        exact powerSeriesEq_8 x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, hLogLePow_14 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), HermiteH p m (depAux_2 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : HermiteH p m (depAux_2 p m j + 1)
          ((Y - WittVector.map C (eval x' (algebraicNumbers_3 i))).coeff j - degNeEval p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [hEi] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - degNeEval p m G (X ⟨(i, j), hj1⟩)) +
            σ (degNeEval p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, bijOnAux_6]
      have hMvPolyEqZero : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have hOneBd24 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases hkT : k ∈ T
          · simp [hkT, hc]
          · simp [hkT, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have hOneBound_31 : HermiteH p m (depAux_2 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine sumMembership_6 _ _ fun k _ => ?_
        have hn : HermiteH p m 1 (G i k - C (constantCoeff (G i k))) := memSupportIffConstantCoeffEq (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have hpowA : HermiteH p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact zeroLe_2 _ hn
        exact hermiteCond (by omega) (memAddSupportMul hpowA (hMatrixNeHA k j hj1))
      have e3A : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← hOneBd24, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hMvPolyEqZero, add_mul]
      rw [e1, hAddGt_3, e3A]
      have hQ := hermiteCond
        (show depAux_2 p m j + (s + 1) ≤ depAux_2 p m j + 1 + s by omega) (hMulEqSubMem (by omega) h)
      convert memUnionSupportAdd hQ hOneBound_31 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have hdA : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := subEqAddNegSupportNeg (hermiteCond (by omega) (hd j (by omega))) (hEImpl i hi j hj)
      simpa using this
    have hcar := coeffAux_18 pAux s (E i) (WittVector.map σ Y - E i) (hEImpl i hi) hdA j hj
    rw [hvalAux]
    have e5 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [e5]
    convert memUnionSupportAdd (hermiteCond (by omega) hcar) (hd j hj1) using 1
    ring
end Step
/-- 证明条件 ArithCond_51。 -/ theorem aevalCoeff_2 : ArithCond_51 := by
  intro pAux p _ m t Ω ι κ _ _ _ _ T ρ x J hz hEt hJA
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, powerSeriesEq, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, hLogLePow_14, hM⟩ := idealOfVarsEq T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v hvT hvAux => hEt.2 v hvT fun i hi => by simpa only [hD] using hvAux i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : Pt p ι (psIdl Ω fun _ : κ => m + 1), EffectiveCurveHeights p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, HermiteH p m (depAux_2 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact evalBoundAux_10 pAux T ρ x J hz hJA
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact xLeEval pAux T ρ x J M hLogLePow_14 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => hermiteCond (by omega) (h2 i hi j hj)⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M46986 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.SubIffFam.AevalEqBindAlgHomCTheory
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 证明两组条件等价。 -/ private theorem iffIff_4 {κ S : Type} [CommRing S] {t : ℕ} {P : psIdl S fun _ : κ => m + 1} :
    P ∈ idealAux_11 p m κ S t ↔ HermiteH p m t P :=
  Iff.rfl
omit [Fact p.Prime] in
/-- 给出 polynomialAux_21 的计算公式。 -/ private theorem renameAux_3 {μ ν Ω : Type} [Field Ω] (q : psIdl Ω fun _ : μ => m + 1) :
    polynomialAux_21 p m μ ν Ω (rename (elimInr_23 (m := m) (ν := ν)) q) =
      Polynomial.C (rename (elimInr_23 (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polynomialAux_21]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [polynomialAux_21, aeval_X]
    simp [elimInr_23]
/-- 给出维特向量映射的等价表达式。 -/ private theorem wittVectorEq_66 {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom
        (APF.PPM.WCP.aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (APF.PPM.WCP.aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [WVD.wittEqCoeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomialAux_21]
    erw [aeval_X]
    rfl
  · simp
/-- 化简左端为 WittVector.map (g.comp f)。 -/ private theorem wittVector_74 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]
/-- 给出维特向量映射的等价表达式。 -/ private theorem wittVectorEqSubfield {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : Pt p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (mvPolyWittVector p K z f) = mvPolyWittVector p K (fun l => WittVector.map φ (z l)) f := by
  simp only [mvPolyWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, wittVector_74, hφ]
  rfl
omit [Fact p.Prime] in
/-- 给出 polynomialAux_21 的计算公式。 -/ private theorem monomialEqPoly {μ ν Ω : Type} [Field Ω] (b : ProjH fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    polynomialAux_21 p m μ ν Ω (monomial b c) = Polynomial.monomial (sumElimAux p m b) (monomial b c) := by
  classical
  rw [polynomialAux_21, aeval_monomial, monomial_eq, sumElimAux, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring
omit [Fact p.Prime] in
/-- 归纳得关于系数的条件。 -/ private theorem coeffEq_104 {μ ν Ω : Type} [Field Ω] (P : psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : ProjH fun _ : μ ⊕ ν => m + 1) :
    ((polynomialAux_21 p m μ ν Ω P).coeff k).coeff a = if sumElimAux p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [monomialEqPoly, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : sumElimAux p m b = k <;> simp [hk]
    · rw [Finsupp.single_apply]
      split_ifs <;> simp [coeff_monomial, hab]
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all
/-- 证明左端属于 idealAux_9 p m μ ν Ω t (p ^ j)。 -/ private theorem wittVectorGt_6 {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : Pt p ι (psIdl Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, HermiteH p m t ((mvPolyWittVector p K x₀ f).coeff r)) :
    (mvPolyWittVector p K (fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      idealAux_9 p m μ ν Ω t (p ^ j) := by
  classical
  set R := psIdl Ω fun _ : μ ⊕ ν => m + 1
  set suppAlg : (psIdl Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (elimInr_23 (m := m) (ν := ν))
  set x₁ : Pt p ι R := fun l => WittVector.map suppAlg.toRingHom (x₀ l) with hx₁
  set y : Pt p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have hToRingHomEq : (polynomialAux_21 p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change polynomialAux_21 p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : suppAlg.toRingHom.comp (algebraMap K (psIdl Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [suppAlg, IsScalarTower.algebraMap_apply K Ω R]
  have hptAux : (fun l => WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact renameAux_3 _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, wittVectorEq_66,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (polynomialAux_21 p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [polynomialAux_21, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom (mvPolyWittVector p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [wittVectorEqSubfield _ hToRingHomEq, ← hptAux]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact evalMemI _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map suppAlg.toRingHom (mvPolyWittVector p K x₀ f)) := by
    rw [wittVectorEqSubfield _ hRK, wittVectorEqSubfield _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (idealAux_11 p m (μ ⊕ ν) Ω t)
  have hALeAdd : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = (0 : Polynomial R ⧸ I) := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (iffIff_4.2 (renameElimInr_2 (hx₀ r (hr.trans hj))))
  have hQExpansionEq : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    change (WittVector.map (R := Polynomial R) (S := Polynomial R ⧸ I) (Ideal.Quotient.mk I) B).coeff j = _
    rw [hBA, map_add, coeffEq_28 _ _ _ hALeAdd,
      WittVector.map_coeff, WVD.wittEqCoeff]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hQExpansionEq, sub_self]
  have castAux_95 : B.coeff j = polynomialAux_21 p m μ ν Ω ((mvPolyWittVector p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [idealIffSupport]
  intro a ha
  rcases le_or_gt (p ^ j) (sumElimAux p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeffEq_104 (p := p) ((mvPolyWittVector p K (x₁ + y) f).coeff j) (sumElimAux p m a) a
  simp only [ite_true] at hc
  have hk : (polynomialAux_21 p m μ ν Ω ((mvPolyWittVector p K (x₁ + y) f).coeff j)).coeff (sumElimAux p m a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimAux p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', castAux_95]
    simp [not_le.2 hlt]
  have hab : HermiteH p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimAux p m a)) :=
    iffIff_4.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha
/-- 化简左端为 (mvPolyWittVector p K x P).coeff 0。 -/ private theorem aevalEqCoeff_3 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (mvPolyWittVector p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, mvPolyWittVector, coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl
/-- 证明条件 AevalPderivCond。 -/ private theorem univGt_4 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) Ω) (h0 : ∀ i, (mvPolyWittVector p K x (ρ i)).coeff 0 = 0)
    (hJA : (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0) :
    AevalPderivCond (Finset.univ.map Function.Embedding.inl)
      (fun i => (mvPolyWittVector_10 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v hvAux hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [mvPolyWittVector_10, aevalEqCoeff_3] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (mvPolyWittVector p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have hdetAux : N.det ≠ 0 := by
      have h1 : φ (matrixDependent ρ) = N.det := by
        rw [matrixDependent, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using hJA
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [mvPolyWittVector_10, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aevalEqCoeff_3] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => hvAux _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hN
    funext l
    cases l with
    | inl s => exact hvAux _ (by simp)
    | inr j => exact congrFun hz j
/-- 证明 1 ≤ depAux_2 p m v.1.2。 -/ private theorem oneLeDep {μ ν : Type} (v : inrE fun _ : μ ⊕ ν => m + 1) :
    1 ≤ depAux_2 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold depAux_2
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))
/-- 以 1 作为单项式权重的下界。 -/ private theorem oneLeFinsupp_3 {μ ν : Type} {b : ProjH fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) b := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp hb
  have hv0Aux : b v ≠ 0 := by simpa using hvAux
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr hv0Aux
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • depAux_2 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hv0Aux (Nat.pos_iff_ne_zero.mp (oneLeDep v)))
    _ ≤ ∑ x ∈ b.support, b x • depAux_2 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • depAux_2 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'
/-- 证明 d ≤ sumElimAux p m a。 -/ private theorem dBound_4 {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : psIdl Ω fun _ : μ ⊕ ν => m + 1) (hF : HermiteH p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ idealAux_9 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (zRange p m w F).support, d ≤ sumElimAux p m a := by
  classical
  intro a ha
  set wt : ProjH (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ sumElimAux p m b ∨ w + 1 ≤ finsuppWeight_4 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [zRange, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc hNeA
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact hNeA (by rw [hbc])
        have h1 : 1 ≤ wt b := oneLeFinsupp_3 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have hNeA : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr hNeA) with h1 | h1
  · exact h1
  · exfalso
    have h4 : finsuppWeight_4 p m a = w := hwa
    omega
/-- 化简左端为 mvPolyWittVector p K x P。 -/ private theorem evalEq_129 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = mvPolyWittVector p K x P := by
  rw [MvPolynomial.eval_map]
  rfl
/-- 化简左端为 mvPolyWittVector p K y P。 -/ private theorem evalEq_148 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = mvPolyWittVector p K y P := by
  rw [MvPolynomial.eval₂_map, wittVector_74]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (psIdl Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]
/-- 证明条件 ArithCond_59。 -/ theorem hlengthCharP : ArithCond_59 := by
  intro hlength hENNRealBound hWittVecGt p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV hEqAux reflAux_10 hSubmodCompletionWitt hAb I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (mvPolyWittVector p K x (ρ i)).coeff 0 = 0 := fun i =>
    (hEqAux i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, hUnivEmbedding, finsuppSingle_53⟩ := hWittVecGt p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (mvPolyWittVector_10 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [mvPolyWittVector_10, Sum.elim_inr, evalEq_129]
        exact hEqAux i)
    (univGt_4 ρ x h0 reflAux_10) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [mvPolyWittVector_10, Sum.elim_inr, MvPolynomial.pderiv_map, evalEq_129]
        exact hSubmodCompletionWitt i k)
  have hIsUnitEq_2 : ∀ i, ∀ r ≤ m, HermiteH p m (w + 1) ((mvPolyWittVector p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := finsuppSingle_53 (.inr i) (by simp) r hr
    simp only [mvPolyWittVector_10, Sum.elim_inr, evalEq_148] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have hHlengthEq := (hlength p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have hlinAux := ofFiniteElim hlength x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (wittVectorGt_2 (ν := ν) x v x₀ hUnivEmbedding) hHlengthEq
  let x'' : Pt p (σ ⊕ ν) (psIdl Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : Pt p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have hJA : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', hJA] at hlinAux
  obtain ⟨hXAux_24, nonnegativeLeMax⟩ := hENNRealBound p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w hAb hlinAux
  rw [← nonnegativeLeMax] at hI
  obtain ⟨E, hE⟩ := hV
  have hEImpl := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at hEImpl
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ smDep3 p (fun _ : ν => m + 1) K 1 θ})) ≤ idealAux_9 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : inrE fun _ : ν => m + 1 => (mvPolyWittVector p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have htRank : ev K (fun _ : ν => m + 1)
          (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P = aeval (fun u :
            inrE fun _ : ν => m + 1 =>
              (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [htRank, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact aevalEqEqCoeff x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aevalMemIdeal _ (fun u => wittVectorGt_6 (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (hIsUnitEq_2 u.1.1)) hP
  have hmem := hsub hEImpl
  rw [map_mul, map_pow, aevalEqEqCoeff x'' (matrixDependent ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((mvPolyWittVector p K x'' (matrixDependent ρ)).coeff 0) ≠ 0 := by
    rw [constantCoeffEqCoeff_2 x _ x'' hlinAux]
    exact reflAux_10
  have := dBound_4 _ _ hXAux_24 hu hmem I hI
  rwa [sumElimEqInr] at this
end Arithmetic.V.SubIffFam
end
end

/- P.M99665 -/
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
variable (p : ℕ) [Fact p.Prime]
omit [Fact p.Prime] in
open Classical in
/-- 估计 eNNReal_3 p x A 的上界。 -/ private theorem eNNRealBound_8 {s m : ℕ} (x : ℝ≥0∞) (A B : (Fin s × Fin m →₀ ℕ) → Prop)
    (C : Fin s → (Fin s × Fin m →₀ ℕ) → Prop) (h : ∀ b, A b → B b ∨ ∃ i, C i b) :
    eNNReal_3 p x A ≤ eNNReal_3 p x B + ∑ i, eNNReal_3 p x (C i) := by
  unfold eNNReal_3
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hA : A b
  · rcases h b hA with hB | ⟨i, hC⟩
    · simp only [hA, hB, ite_true]
      exact le_self_add
    · refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => if C i b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      simp [hA, hC]
  · simp [hA]
/-- 以 8 ^ s * 2⁻¹ ^ k 作为级数和的上界。 -/ private theorem natAbsLePow_5 (s k : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ k := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ k * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine powBoundAux_244 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ k * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact sumEq_33 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ k * 8 ^ s := by gcongr; exact natAbsBound_3
    _ = _ := mul_comm _ _
/-- 估计级数和的上界。 -/ private theorem finsuppWeight_15 {s l : ℕ} {x Z : ℝ≥0∞}
    (hupAux : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 4 * Z)
    (k : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard : ℕ) :
        ℝ≥0∞) ≤
      ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * (Z * (1 - x)⁻¹) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), eNNReal_3 p (m := 2 ^ l) x
      (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) ≤
        4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := aLePow_4 (hupAux i₀ (2 * k + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
              (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mulBoundAux_56 ?_ _
        refine (sumBound_23 _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        exact Finset.sum_le_sum fun i₀ _ => ncardLeCount _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
            (1 - x)⁻¹ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i₀ _ => countEqENNReal p x _
    _ ≤ ∑' e : Fin s → ℤ, ∑ htailAux_5 : Fin s,
          4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹ :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mulBoundAux_68 (hq e i₀) _
    _ = (s * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ k) :=
        mulBoundAux_56 (natAbsLePow_5 s k) _
    _ = _ := by push_cast; ring
/-- 估计级数和的上界。 -/ private theorem finsuppWeight_13 {s l y H : ℕ} {x Z : ℝ≥0∞}
    (hlowAux : ∀ i : Fin s, 2 ^ 2 ^ y * eNNReal_3 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤ 16 * Z) :
    ∑' w, x ^ w * ((H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
        ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard : ℕ) : ℝ≥0∞) ≤
      ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y * (Z * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, (H : ℝ≥0∞) * (x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
            ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, mul_left_comm]
        gcongr
        exact ncardLeCount _
    _ = H * (eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) * (1 - x)⁻¹) := by
        rw [ENNReal.tsum_mul_left, countEqENNReal]
    _ ≤ H * ((0 + ∑ _i : Fin s, 16 * Z * 2⁻¹ ^ 2 ^ y) * (1 - x)⁻¹) := by
        gcongr
        refine (eNNRealBound_8 p x
          (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          (fun _ => False)
          (fun i b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          fun b hb => Or.inr hb).trans ?_
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ => aLePow_4 (hlowAux i))
        simp [eNNReal_3]
    _ = _ := by
        simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
/-- 以 2⁻¹ * (Z * (1 - x)⁻¹) 作为级数和的下界。 -/ private theorem eNNRealFinsupp {s l : ℕ} {x Z : ℝ≥0∞}
    (hZImpl : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z) (hMem_26 : Z ≠ ⊤)
    (hupAux : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 4 * Z)
    (k : ℕ) (hk : s * 4 * 2 ≤ 2 ^ k) :
    2⁻¹ * (Z * (1 - x)⁻¹) ≤ ∑' w, x ^ w * (({b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
        ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l}.ncard : ℕ) :
        ℝ≥0∞) := by
  have hJA : 2⁻¹ * Z ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) := by
    have h1 := eNNRealBound_8 p x (fun _ => True)
      (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l)
      (fun i b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) fun b _ => by
        by_cases h : ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l
        · exact Or.inl h
        · simp only [not_forall, not_le] at h
          exact Or.inr h
    rw [hZImpl] at h1
    have h2 : ∑ i : Fin s, eNNReal_3 p (m := 2 ^ l) x
        (fun b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 2⁻¹ * Z := by
      calc _ ≤ ∑ _i : Fin s, 4 * Z * 2⁻¹ ^ k := Finset.sum_le_sum fun i _ => by
              have h := aLePow_4 (hupAux i (2 * k))
              rwa [Nat.mul_div_cancel_left k two_pos] at h
        _ = ((s * 4 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * Z := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 * Z :=
            mulBoundAux_68
              (powBoundAux_124 (by rw [pow_one, one_mul]; exact hk)) _
        _ = 2⁻¹ * Z := by rw [Nat.cast_one, one_mul, pow_one]
    have h4 : 2⁻¹ * Z + 2⁻¹ * Z ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
        ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) + 2⁻¹ * Z := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h1.trans (add_le_add le_rfl h2)
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) hMem_26) h4
  calc 2⁻¹ * (Z * (1 - x)⁻¹) = 2⁻¹ * Z * (1 - x)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) * (1 - x)⁻¹ :=
        mulBoundAux_68 hJA _
    _ = ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l} :=
        (countEqENNReal p x _).symm
    _ = _ := by
        refine tsum_congr fun w => ?_
        refine congrArg (fun t : ℝ≥0∞ => x ^ w * t) (Eq.symm (ncardEqCount ?_))
        exact (finsuppBd2 p w).subset fun b hb => hb.1
/-- 以 β + γ 作为级数和的上界。 -/ private theorem sumLeAdd_4 {x β γ : ℝ≥0∞} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((B w + C w : ℕ) : ℝ≥0∞) ≤ β + γ := by
  calc _ = ∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ β + γ := add_le_add hB hC
/-- 估计 s * 4 * 8 ^ s * 2 ^ 3 的上界。 -/ private theorem powBoundAux_392 (s : ℕ) : s * 4 * 8 ^ s * 2 ^ 3 ≤ 1 * 2 ^ (5 * s + 5) := by
  have hs : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  calc s * 4 * 8 ^ s * 2 ^ 3 ≤ 2 ^ s * 4 * 8 ^ s * 2 ^ 3 := by gcongr
    _ = 2 ^ (4 * s + 5) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        ring
    _ ≤ 1 * 2 ^ (5 * s + 5) := by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 证明条件 PrimeCharPCond_69。 -/ theorem hZtopHtail : PrimeCharPCond_69 := by
  intro hM hD p _ s l y H hs hl hH
  obtain ⟨x, hx0, hx1, hxTAux, hZ0, hZtop, htail⟩ := hM p s l hl
  have hupAux := fun (i : Fin s) (y : ℕ) => (htail i y).1
  have hlowAux := fun i : Fin s => hD p s l x hl hx0 hx1 hxTAux i y
  rw [show l + 10 * s + 10 = l + 2 * (5 * s + 5) by ring]
  have hToRealEqENNReal_3 : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero hZ0 (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hENNRealNeTop : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hZtop (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  refine existsPushNegENNReal (x := x)
    (Q := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)
    (a := ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3) (b := 2⁻¹) _ _ hToRealEqENNReal_3 hENNRealNeTop ?_ ?_ ?_
  · refine (sumLeAdd_4 (finsuppWeight_15 p hupAux (5 * s + 5)) (finsuppWeight_13 p (H := H) hlowAux)).trans ?_
    have c1 : ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (5 * s + 5) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 :=
      powBoundAux_124 (powBoundAux_392 s)
    have c2 : ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y ≤ ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      refine powBoundAux_124 ?_
      calc H * s * 16 * 2 ^ 3 = 2 * (64 * s * H) := by ring
        _ ≤ 2 * 2 ^ 2 ^ y := Nat.mul_le_mul_left 2 hH
    generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z' at *
    calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' + ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' :=
          (add_le_add) (mulBoundAux_68 c1 _) (mulBoundAux_68 c2 _)
      _ = _ := by push_cast; ring
  · refine eNNRealFinsupp p rfl hZtop hupAux (5 * s + 5) ?_
    have hs2Aux : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    calc s * 4 * 2 ≤ 2 ^ s * 2 ^ 3 := by omega
      _ = 2 ^ (s + 3) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (5 * s + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤ ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := powBoundAux_104 h1
    omega
end Arithmetic.V.SubIffFam
end
end

/- P.M40394 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section EtaleCoordinates_2
variable {F Ω V : Type}
/-- 用多元多项式定义 mvPolyAux_436。 -/ private def mvPolyAux_436 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _
/-- 由定义得 (mvPolyAux_436 l q).coeff n = l (q.coeff n)。 -/ private theorem mvPolyEqCoeff_12 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mvPolyAux_436 l q).coeff n = l (q.coeff n) :=
  rfl
/-- 化简左端为 mvPolyAux_436 l c * g。 -/ private theorem mvPolyEq_163 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mvPolyAux_436 l (c * map (algebraMap F Ω) g) = mvPolyAux_436 l c * g := by
  classical
  ext n
  rw [mvPolyEqCoeff_12, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, mvPolyEqCoeff_12, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]
open Classical in
/-- 证明关于 basisOfVectorSpace 的条件。 -/ private theorem basisOfVectorSpace [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mvPolyAux_436 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, mvPolyEqCoeff_12, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]
open Classical in
/-- 选取满足条件的多元多项式 q。 -/ private theorem evalNeIdeal_2 [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mvPolyAux_436 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [basisOfVectorSpace (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mvPolyAux_436 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← mvPolyEq_163, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, mvPolyEq_163]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))
end EtaleCoordinates_2
section NumFieldInfinitePlaceCond_5
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]
omit [IsDomain R] [IsFractionRing R F] in
/-- 选取满足条件的多元多项式 q'。 -/ private theorem dNeMvPoly (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have hqnAux : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ hqnAux
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr
open Classical in
/-- 选取满足条件的多元多项式 t。 -/ private theorem evalNeIdeal (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    dNeMvPoly (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hb0Aux : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hb0Aux) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))
end NumFieldInfinitePlaceCond_5
open Classical in
/-- 选取 t 使 eval a (map e t) ≠ 0。 -/ private theorem evalNeIdeal_3 {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have hmapAux : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have hfunAux : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext hmapAux
  rw [hmapAux, hfunAux] at hmem
  obtain ⟨q, hq, hMaximalIdealEq⟩ := evalNeIdeal_2
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, htmemImpl⟩ := evalNeIdeal S f₀ q a hq hMaximalIdealEq
  exact ⟨t, by rwa [hcomp] at ht, htmemImpl⟩
section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)
/-- 取值为 ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩。 -/ private def elimInr_46 (v : inrE fun _ : ι => m + 1) (h : v.1.1 ∈ T) : inrE fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩
/-- 取值为 ⟨(w.1.1.1, w.1.2), w.2⟩。 -/ private def elimInr_41 (w : inrE fun _ : T => m + 1) : inrE fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩
/-- 用代入值定义 mvPolyElimInr。 -/ private def mvPolyElimInr [DecidableEq ι] :
    MvPolynomial (inrE fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (elimInr_46 T v h)) else X v
/-- 用多元多项式定义 mvPolyElimInr_8。 -/ private def mvPolyElimInr_8 :
    MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K) →+*
      MvPolynomial (inrE fun _ : ι => m + 1) K :=
  eval₂Hom (rename (elimInr_41 T)).toRingHom X
/-- 归纳得 mvPolyElimInr_8 T (mvPolyElimInr T q) = q。 -/ private theorem qEq_10 [DecidableEq ι] (q : MvPolynomial (inrE fun _ : ι => m + 1) K) :
    mvPolyElimInr_8 T (mvPolyElimInr T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolyElimInr, mvPolyElimInr_8, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolyElimInr, mvPolyElimInr_8, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [mvPolyElimInr, mvPolyElimInr_8, h]
end Variables
/-- 证明 ev K d z (X v) = (z v.1.1).coeff v.1.2。 -/ private theorem depEqCoeff {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : Pt p ι S) (v : inrE d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
/-- 给出 mvPolyElimInr_3 T x q 的等价表达式。 -/ private theorem toRingHomEq_3 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω)
    (q : MvPolynomial (inrE fun _ : ι => m + 1) K) :
    mvPolyElimInr_3 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolyElimInr T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolyElimInr_3, mvPolyElimInr, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolyElimInr_3, coeffAux_4, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        mvPolyElimInr, elimInr_46, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (depEqCoeff K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [mvPolyElimInr_3, mvPolyElimInr, h]
/-- 给出代入值的等价表达式。 -/ private theorem addEqEval_2 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : Pt p ι Ω)
    (u : MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (mvPolyElimInr_8 T u) =
      eval (coeffAux_4 x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (elimInr_41 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, depEqCoeff]
      rfl
    simp only [mvPolyElimInr_8, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [mvPolyElimInr_8, ev, coeffAux_4]
/-- 证明条件 PrimeInjectiveCond_2。 -/ theorem htmemToRingHom : PrimeInjectiveCond_2 := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, htmemImpl⟩ := evalNeIdeal_3
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (mvPolyElimInr T '' G) (mvPolyElimInr T f) s
    (coeffAux_4 x) hs (by
      have hfunAux : ⇑(mvPolyElimInr_3 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolyElimInr T q) :=
        funext (toRingHomEq_3 T x)
      rw [hfunAux] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨mvPolyElimInr_8 T t, ?_, ?_⟩
  · rw [addEqEval_2]
    exact ht
  · have h := Ideal.mem_map_of_mem (mvPolyElimInr_8 T) htmemImpl
    rw [Ideal.map_span, Set.image_image] at h
    simp only [qEq_10, Set.image_id'] at h
    rwa [map_mul, qEq_10] at h
end Arithmetic.V.SubIffFam
end
end

/- P.M96591 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section Weight
variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)
/-- 规定 n ≤ Finsupp.weight wt a。 -/ private def SupportFinsuppCond_2 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a
/-- 证明条件 SupportFinsuppCond_2。 -/ private lemma mvPolyAux_413 (n : ℕ) : SupportFinsuppCond_2 wt n (0 : MvPolynomial σ S) := by
  simp [SupportFinsuppCond_2]
/-- 证明条件 SupportFinsuppCond_2 wt n (P + Q)。 -/ private lemma memUnionSupportAdd_2 {n : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCond_2 wt n P)
    (hQ : SupportFinsuppCond_2 wt n Q) : SupportFinsuppCond_2 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 证明条件 SupportFinsuppCond_2 wt n P。 -/ private lemma arithmeticAux_173 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : SupportFinsuppCond_2 wt n' P) : SupportFinsuppCond_2 wt n P :=
  fun a ha => h.trans (hP a ha)
/-- 证明条件 SupportFinsuppCond_2。 -/ private lemma memAddSupportMul_2 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCond_2 wt n P)
    (hQ : SupportFinsuppCond_2 wt n' Q) : SupportFinsuppCond_2 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 归纳得条件 SupportFinsuppCond_2。 -/ private lemma sumMembership_34 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, SupportFinsuppCond_2 wt n (f i)) : SupportFinsuppCond_2 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyAux_413 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionSupportAdd_2 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 证明条件 SupportFinsuppCond_2 wt n P。 -/ private lemma memSupportIff {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : SupportFinsuppCond_2 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge
/-- 由外延性得 weightedHomogeneousComponent wt n P = 0。 -/ private lemma weightedHomogComponentEqZero {n : ℕ} {P : MvPolynomial σ S} (h : SupportFinsuppCond_2 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra hNeA
      have := h d (mem_support_iff.2 hNeA)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]
/-- 规定 IsWeightedHomogeneous 的适用条件。 -/ private def PrimeAlgNumbersPadicAlgClMul (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ SupportFinsuppCond_2 wt (n + 1) (P - Q)
/-- 证明条件 SupportFinsuppCond_2 wt n P。 -/ private lemma PrimeAlgNumbersPadicAlgClMul.evalEqZero3 {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgNumbersPadicAlgClMul wt n P Q) :
    SupportFinsuppCond_2 wt n P := by
  have := memUnionSupportAdd_2 wt (memSupportIff wt h.1) (arithmeticAux_173 wt n.le_succ h.2)
  simpa using this
/-- 证明条件 PrimeAlgNumbersPadicAlgClMul。 -/ private lemma PrimeAlgNumbersPadicAlgClMul.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : PrimeAlgNumbersPadicAlgClMul wt n P Q)
    (h' : PrimeAlgNumbersPadicAlgClMul wt n' P' Q') : PrimeAlgNumbersPadicAlgClMul wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine memUnionSupportAdd_2 wt ?_ ?_
  · exact arithmeticAux_173 wt (by omega) (memAddSupportMul_2 wt h.2 (h'.evalEqZero3 wt))
  · exact arithmeticAux_173 wt (by omega) (memAddSupportMul_2 wt (memSupportIff wt h.1) h'.2)
/-- 归纳得条件 PrimeAlgNumbersPadicAlgClMul。 -/ private lemma PrimeAlgNumbersPadicAlgClMul.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgNumbersPadicAlgClMul wt n P Q) (k : ℕ) :
    PrimeAlgNumbersPadicAlgClMul wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact mvPolyAux_413 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h
variable (maxAbsoluteValue : τ → ℕ)
/-- 归纳得条件 PrimeAlgNumbersPadicAlgClMul。 -/ private lemma finsuppWeight_12 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C maxAbsoluteValue c, by rw [sub_self]; exact mvPolyAux_413 maxAbsoluteValue _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow maxAbsoluteValue k).mul maxAbsoluteValue ih
/-- 证明所列各项支撑条件。 -/ private lemma monomialEqWeightedHomog (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    SupportFinsuppCond_2 maxAbsoluteValue n (f (monomial a c)) ∧ weightedHomogeneousComponent maxAbsoluteValue n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := finsuppWeight_12 wt maxAbsoluteValue f g hX a c
  refine ⟨arithmeticAux_173 maxAbsoluteValue ha (hc.evalEqZero3 maxAbsoluteValue), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weightedHomogComponentEqZero maxAbsoluteValue hc.2,
      (add_zero)]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weightedHomogComponentEqZero maxAbsoluteValue (arithmeticAux_173 maxAbsoluteValue h (hc.evalEqZero3 maxAbsoluteValue))
/-- 证明所列各项支撑条件。 -/ private lemma weightedHomogComponentAux (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : SupportFinsuppCond_2 wt n P) :
    SupportFinsuppCond_2 maxAbsoluteValue n (f P) ∧
      weightedHomogeneousComponent maxAbsoluteValue n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨sumMembership_34 maxAbsoluteValue _ _ fun a ha => (monomialEqWeightedHomog wt maxAbsoluteValue f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (monomialEqWeightedHomog wt maxAbsoluteValue f g hX a _ (hP a ha)).2⟩
end Weight
/-- 证明 (A + B).coeff j = (A + B').coeff j。 -/ private lemma coeffEq_34 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 化简左端为 (x' l).coeff j。 -/ private lemma wittVectorEqCoeff_20 {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : Pt p ι S) (x' : Pt p ι (psIdl S fun _ : κ => m + 1))
    (φ : psIdl S (fun _ : ι => m + 1) →+* psIdl S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (hXv : ∀ v : inrE (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + aevalId p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeffEq_34 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact hXv ⟨(l, i), hi⟩
/-- 证明条件 PrimeShiftCond。 -/ theorem aevalWittVector : PrimeShiftCond := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ hlinAux
  let φ : psIdl S (fun _ : ι => m + 1) →ₐ[S] psIdl S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have htRank : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, sfE]
    unfold ev
    congr 2
    funext v
    exact (wittVectorEqCoeff_20 x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : inrE (fun _ : ι => m + 1),
      PrimeAlgNumbersPadicAlgClMul (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2) (depAux_2 p m v.1.2)
        (φ (X v)) (degNeEval p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [degNeEval, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
          _).C_mul _
    · change HermiteH p m (depAux_2 p m v.1.2 + 1) (φ (X v) - degNeEval p m J (X v))
      simpa [φ, aeval_X] using hlinAux v
  rw [htRank]
  exact weightedHomogComponentAux (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) _ φ (degNeEval p m J)
    hX hQ
end Arithmetic.V.SubIffFam
end
end

/- P.M39352 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)
/-- 规定 Finsupp.weight ω e < w。 -/ private def BelowA (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w
/-- 规定 BelowA 的适用条件。 -/ private def BelowFinsuppCond (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  BelowA ω (Finsupp.weight ω e) (P - monomial e γ)
/-- 证明条件 BelowA ω w (∑ i ∈ s, f i)。 -/ private lemma belowMembership {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, BelowA ω w (f i)) : BelowA ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he
/-- 证明 Finsupp.weight ω d ≤ Finsupp.weight ω e。 -/ private lemma finsuppBound_11 {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
/-- 证明 e = Finsupp.single s 1。 -/ private lemma eEqFinsupp {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)
/-- 证明 Finsupp.weight ω d ≤ Finsupp.weight ω e。 -/ private lemma BelowFinsuppCond.finsuppBd {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact finsuppBound_11 ω h
/-- 证明条件 BelowA ω (w + w') (P * Q)。 -/ private lemma belowAux_13 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : BelowA ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : BelowA ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)
/-- 证明条件 BelowA ω (w + w') (P * Q)。 -/ private lemma belowAux_16 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : BelowA ω w' Q) :
    BelowA ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)
/-- 证明条件 BelowFinsuppCond。 -/ private lemma BelowFinsuppCond.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ e P) (hQ : BelowFinsuppCond ω δ f Q) : BelowFinsuppCond ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold BelowFinsuppCond
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact belowAux_13 ω hP (fun _ h' => hQ.finsuppBd ω h') d h
  · exact belowAux_16 ω (fun _ h' => finsuppBound_11 ω h') hQ d h
/-- 证明条件 BelowFinsuppCond。 -/ private lemma mvPolyAux_391 : BelowFinsuppCond ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he
/-- 归纳得条件 BelowFinsuppCond。 -/ private lemma prodMemSum_3 [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, BelowFinsuppCond ω (γ i) (e i) (P i)) :
    BelowFinsuppCond ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyAux_391 ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 归纳得条件 BelowFinsuppCond。 -/ private lemma BelowFinsuppCond.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : BelowFinsuppCond ω γ e P)
    (k : ℕ) : BelowFinsuppCond ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using mvPolyAux_391 ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP
/-- 证明条件 BelowFinsuppCond。 -/ private lemma prodGtMonom [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, BelowFinsuppCond ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    BelowFinsuppCond ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := prodMemSum_3 ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this
/-- 证明条件 coeff。 -/ private lemma BelowFinsuppCond.coeffEq_5 [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra hNeA
    exact absurd (hP e (mem_support_iff.2 hNeA)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0
end Weighted
/-- 用幂定义 lexAux。 -/ private def lexAux (p n m : ℕ) (v : inrE fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0
/-- 给出 Finsupp.weight (lexAux p n m) I 的等价表达式。 -/ private lemma finsuppEqToLex (p n m : ℕ) (I : ProjH fun _ : Fin n => m + 1) :
    Finsupp.weight (lexAux p n m) I = toLex (domDeg p I) := by
  rw [← toLex_ofLex (Finsupp.weight (lexAux p n m) I)]
  congr 1
  funext l
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (lexAux p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, lexAux]
/-- 化简左端为 ∏ i, a i i ^ domDeg p I i。 -/ private lemma prodEq_42 (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : ProjH fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ domDeg p I i := by
  classical
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp
/-- 证明条件 FromBlocksDetCondition。 -/ theorem outPrime_9 : FromBlocksDetCondition := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (lexAux p n m) (Finsupp.single w 1) = lexAux p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, BelowFinsuppCond (lexAux p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (degNeEval p m a (X v)) := by
    intro v
    have hsplit : degNeEval p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [degNeEval, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold BelowFinsuppCond
    rw [hsplit, hw]
    refine belowMembership _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [eEqFinsupp he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [lexAux, hi.ne', (hi.trans hgt).ne'],
        by simp [lexAux, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (lexAux p n m) d ≤ Finsupp.weight (lexAux p n m) I := by
    intro d hd
    rw [finsuppEqToLex, finsuppEqToLex]
    exact hI d hd
  have hC : ∀ b, degNeEval p m a (C b) = C b := fun b => by simp [degNeEval]
  have htermA : ∀ d ∈ P.support, (degNeEval p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (prodGtMonom _ (degNeEval p m a) _ hX d).coeffEq_5 _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl htermA, Finset.sum_ite_eq', prodEq_42]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]
end Arithmetic.V.SubIffFam
end
end

end
