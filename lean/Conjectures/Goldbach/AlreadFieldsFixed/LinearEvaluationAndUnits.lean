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

/-! 对线性求值施加单位条件，控制消失项与参数增长。 -/

/- P.M99769 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
variable {p : ℕ} [Fact p.Prime]
/-- 取elimInr_28为⟨(f v.1.1, v.1.2), v.2⟩。 -/
private def elimInr_28 {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : inrE fun _ : ι => n) :
    inrE fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩
/-- 用外延性验证Function.Injective。 -/
private theorem injectiveElimInr_9 {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (elimInr_28 n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [elimInr_28, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩
omit [Fact p.Prime] in
/-- 改写后证明idlEqP恒等式。 -/
private theorem finsupp5 {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : ProjH fun _ : ι => n) :
    idlEqP p 1 (Finsupp.mapDomain (elimInr_28 n f) a) = idlEqP p 1 a := by
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl
omit [Fact p.Prime] in
/-- 逐点验证交的上界。 -/
private theorem submodDepBound_15 (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : Pt p κ S) (r' : Pt p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (smDep3 p (fun _ : κ => n) K 1 a ⊓ smDep p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (smDep3 p (fun _ : κ' => n) K 1 a' ⊓ smDep p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := elimInr_28 n f) (p := P) (injectiveElimInr_9 n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (elimInr_28 n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, smDep3, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have lamAux_79 := h1 he
    simp only [Set.mem_ofPred_eq, finsupp5] at lamAux_79 ⊢
    exact ha.trans lamAux_79
  · simp only [SetLike.mem_coe, smDep, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h2Aux_5 := h2 he
    simp only [Set.mem_ofPred_eq, finsupp5] at h2Aux_5 ⊢
    exact h2Aux_5.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [elimInr_28, h])
section IdxMat
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
/-- 由2推出乘积的上界。 -/
private theorem mulLeAdd_11 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S) (a b : ℝ) :
    submodAux_17 p K n w a * submodAux_17 p K n w b ≤ submodAux_17 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hSLImpl p K n η S w).2.2.1 a b _ _ hy hz
/-- 改写后证明属于submodAux_17。 -/
private theorem mulLeftMemSubmodule (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * submodAux_17 p K n w a)
    (hz : z ∈ submodAux_17 p K n w b) : z * y ∈ M * submodAux_17 p K n w (a + b) := by
  have h1 : z * y ∈ submodAux_17 p K n w b * (M * submodAux_17 p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : submodAux_17 p K n w b * submodAux_17 p K n w a ≤ submodAux_17 p K n w (a + b) := by
    rw [add_comm a b]
    exact mulLeAdd_11 hSLImpl w b a
  exact mul_le_mul' le_rfl h2 h1
/-- 由mul_le_mul'推出乘积的上界。 -/
private theorem submodBound_56 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * submodAux_17 p K n w a ≤ M' * submodAux_17 p K n w b :=
  mul_le_mul' hM ((hSLImpl p K n η S w).1 hab)
/-- 借助单调性证明OfEquivEquivCond。 -/
private theorem indexMonotonicity (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : OfEquivEquivCond p K n w c a) : OfEquivEquivCond p K n w c' a := by
  intro j hj
  refine (hSLImpl p K n η S w).1 ?_ (ha j hj)
  gcongr
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVectorAlgebraMap (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S) (b : WittVector p K) :
    OfEquivEquivCond p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (hSLImpl p K n η S w).2.1
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem wittVectorSucc (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : OfEquivEquivCond p K n w c a) (e : ℕ) :
    OfEquivEquivCond p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := hSLImpl p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem subfieldAux_58 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, OfEquivEquivCond p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    OfEquivEquivCond p K n w (d * c : ℕ) (mvPolyWittVector p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, haddAux, hmul, -⟩ := hSLImpl p K n η S w
  have hzeroA : OfEquivEquivCond p K n w (d * c : ℕ) 0 :=
    indexMonotonicity hSLImpl w (by positivity) (by simpa using hint 0)
  rw [mvPolyWittVector, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (OfEquivEquivCond p K n w (d * c : ℕ)) (fun a b ha hb => (haddAux _ a b ha hb).1)
    hzeroA fun s hs => ?_
  have key : ∀ t : Finset ι, OfEquivEquivCond p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (wittVectorSucc hSLImpl w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using wittVectorAlgebraMap hSLImpl w (f.coeff s)) (key s.support)
  refine indexMonotonicity hSLImpl w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)
end IdxMat
omit [Fact p.Prime] in
/-- 改写后证明pderiv的上界。 -/
private theorem pderivLeTotalDegree_2 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)
omit [Fact p.Prime] in
/-- 由整数约束推出和式的上界。 -/
private theorem sumLeIndex_2 {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : ProjH fun _ : κ => m + 1) : 2 * ∑ a, domDeg p I a ≤ index p m Γ I := by
  simp only [domDeg, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr
omit [Fact p.Prime] in
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqSupport_10 {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : Pt p ι (psIdl S fun _ : κ => m + 1)) (P : psIdl S fun _ : ι => m + 1)
    (I : ProjH fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_800 (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e3A : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega
/-- 由整数约束推出乘积的上界。 -/
private theorem qLeAdd {q θ t k a b u i s : ℕ} (hq : 0 < q) (mulEq_19 : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q mulEq_19
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega
/-- 由线性关系推出该结论。 -/
theorem mulEqPowPos : ArithFixedDegreeCond_30 := by
  intro hSLImpl hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk mulEq_19
    hρ hQ hxv hg hlowAux hordAux hI hA
  have hq0Aux : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hMulLeM : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hq0Aux
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    coeffEqSupport_10]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, haddAux, hmul, hGt_18⟩ := hSLImpl p K (m + 1) η S w
  have hτ : ∀ i, OfEquivEquivCond p K (m + 1) w ((k * c + c : ℕ) : ℝ) (pderivAux p ρ x v A i) := by
    intro i
    unfold pderivAux
    refine Finset.sum_induction _ (OfEquivEquivCond p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (haddAux _ a b ha hb).1)
      (indexMonotonicity hSLImpl w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (subfieldAux_58 hSLImpl w x (fun l => (hxv l).1) _
      ((pderivLeTotalDegree_2 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have hFinsuppEq_4 := sumLeIndex_2 (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => domDeg p I a)
  have submodAux_683 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have hSumMemPowerset : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := powBoundAux_800 c k
  have hWittVector_17 : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast hSumMemPowerset
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨extAux, hU2Impl⟩ := hU
  have hUkImpl : U ≤ k * p ^ m := by omega
  have hPowEqBy_236 : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ hMulLeM]
    exact_mod_cast hUkImpl
  have hEMemSubmod : e ∈ submodAux_17 p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (mulLeAdd_11 hSLImpl w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (hGt_18 _ _ _ _ hτ)
  have hDU : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left hPowEqBy_236 (by positivity)
  rcases qLeAdd hq0Aux mulEq_19 extAux hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have hIndexEq : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg hIndexEq
    have heAux : e ∈ submodAux_57 p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (mvPolyWittVector p K x (ρ i.1)) fun a => ∑ l, mvPolyWittVector p K x (pderiv l (ρ i.1)) * v l a) *
        submodAux_17 p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have hBallEqBy : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ hMulLeM, one_mul]
        exact_mod_cast h1
      have hle : submodAux_201 p m ρ x v A U ≤ submodAux_57 p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (mvPolyWittVector p K x (ρ i.1)) fun a =>
            ∑ l, mvPolyWittVector p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold submodAux_201 submodAux_57
        exact submodDepBound_15 K (m + 1) _ hinj (pderivAux p ρ x v A) _
          (fun i => by simp [pderivAux]) hBallEqBy hPowEqBy_236
      exact submodBound_56 hSLImpl w hle le_rfl he
    have := mulLeftMemSubmodule hSLImpl w _ heAux hc
    refine submodBound_56 hSLImpl w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := hordAux I' h3 h2
    have := mulLeftMemSubmodule hSLImpl w _ hc hEMemSubmod
    rw [mul_comm e] at this
    refine submodBound_56 hSLImpl w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact submodDepBound_15 K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := hlowAux I' h3
    have := mulLeftMemSubmodule hSLImpl w _ hc hEMemSubmod
    rw [mul_comm e] at this
    exact submodBound_56 hSLImpl w le_sup_left (by linarith) this
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCondCond_2
/-- 改写后证明和式恒等式。 -/
theorem sumEqFinsupp {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : ProjH dep) :
    ∑ l, domDeg p b l = Finsupp.weight (fun v : inrE dep => p ^ v.1.2) b := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp
/-- 由整数约束推出和式的上界。 -/
theorem sumLeIndex_3 {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : ProjH fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, domDeg p I l ≤ index p m Γ I := by
  rw [sumEqFinsupp]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
/-- 分情形证明P.UnivSupCond_2。 -/
theorem unfoldInl_3 {s r : ℕ} {φ : Type} (P : ShapeKind s r φ) {p m W T θ g : ℕ}
    (hnum : P.NumHt W T θ g)
    (I : ProjH fun _ : Fin (s + r) => m + 1) (hN : ∑ k, domDeg p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.UnivSupCond_2 p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold ShapeKind.UnivSupCond_2
  by_cases h1 : ∃ k, T * p ^ m ≤ domDeg p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val,
      domDeg p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have presheaf2 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← presheaf2, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, domDeg p I k + ∑ k ∈ U, domDeg p I k = ∑ k, domDeg p I k := by
    rw [presheaf2, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (domDeg p I k : ℤ)) with hAlgEqEval
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (domDeg p I k : ℤ) := by
    rw [hAlgEqEval, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have hExpEqLeCeil : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, domDeg p I k : ℕ) : ℤ) + ((∑ k ∈ U, domDeg p I k : ℕ) : ℤ) =
        ((∑ k, domDeg p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, domDeg p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have e3A : ((∑ k, domDeg p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by
      push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
      push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 e3A
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * domDeg p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k,
          (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (domDeg p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have hlowAux : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (domDeg p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (domDeg p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (domDeg p I k : ℤ)) := by
          rw [hAlgEqEval, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (domDeg p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hq0Aux : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left hExpEqLeCeil ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hq0Aux
  zify
  push_cast at hG' hsum hlowAux ⊢
  rw [hsum]
  linarith
/-- 由多项式不等式推出和式的上界。 -/
theorem sumLePow_16 {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = wittVector_39 m D n) (hθ : θ' ≤ wittVector_36 m D n) (I : ProjH fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, domDeg p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, wittVector_39, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : wittVector_36 m D n = Γ * (E + 1) := by rw [wittVector_36, hΓ]
      omega
    have hLe_67 : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, wittVector_39]
    rw [hG]
    refine h0.trans ?_
    rw [hLe_67]
    nlinarith
  have h1 := sumLeIndex_3 (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, domDeg p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, domDeg p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega
/-- 由整数约束推出幂的上界。 -/
theorem sizeLeTower {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2)
      (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]
end PrimeCondCond_2
open PrimeCondCond_2 in
/-- 分情形证明PrimeCondCond_2。 -/
theorem hkill_2 : PrimeCondCond_2 := by
  intro hSLImpl loc62 hAO hWD hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk
      hkill I hI
  have hjs : P.j₁ ≤ s := hC.addLtCard.2.1
  obtain ⟨M, -, hValueNonneg_31, hIndex_6⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have hMatrixEq_65 : P.matrixAux_75 z P.j₁ * M = 1 := hValueNonneg_31
  have hAddEqBy_87 : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, wittVector_39]; omega
  obtain ⟨coreAux_2, hMc, htRank⟩ := loc62 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have hsh : (shift p m z.x Q).coeff I = (filter3 p m z.x (P.matrixAux_75 z P.j₁ * M) Q).coeff I := by
    rw [hMatrixEq_65, hAO]
  rw [hsh, (htRank S M I).1 _ z.x (P.matrixAux_75 z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : coreAux_2 I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := hMc I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (filter3 p m z.x (P.matrixAux_75 z P.j₁) Q).coeff I' ∈ 𝔅 :=
    hkill ⟨I', hI', unfoldInl_3 P hC.addLtCard I' (sumLePow_16 hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have hSumEq_7 : ∑ l, domDeg p I l ≤ (θ' + 1) * p ^ m := by
    have := sumLeIndex_3 (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : coreAux_2 I' I ∈ smDep p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine hWD p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (coreAux_2 I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, htwAux, -⟩ := hMc I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [htwAux] using hSumEq_7
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (coreAux_2 I' I) ∈
      submodAux_17 p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (hSLImpl p K (m + 1) η S w).2.2.2.2.2.2.2 _
      (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => hIndex_6 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast sizeLeTower (by omega)
  exact Submodule.mul_mem_mul hmem ((hSLImpl p K (m + 1) η S w).1 hle hJ2)
end Arithmetic.FixedDegree
end
end

/- P.M89857 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond PrimeCharPCond_2)
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]
/-- 由hL推出submodAux_17的上界。 -/
theorem monotoneAux_3 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    submodAux_17 p K n w k ≤ submodAux_17 p K n w k' :=
  (hL p K n η S w).1 h
/-- 由hL推出属于submodAux_17。 -/
theorem mulMemAdd (hL : PrimeCharPCond_2) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ submodAux_17 p K n w a) (hz : z ∈ submodAux_17 p K n w b) : y * z ∈ submodAux_17 p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz
/-- 整理多项式得属于submodAux_17。 -/
theorem powMemMul (hL : PrimeCharPCond_2) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ submodAux_17 p K n w a) : ∀ k : ℕ, y ^ k ∈ submodAux_17 p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact mulMemAdd hL w (powMemMul hL w hy k) hy
/-- 由hL推出submodAux_17的上界。 -/
theorem submodBound_24 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, OfEquivEquivCond p K n w c (y l)) (k : ℝ) : submodAux_17 p K n y k ≤
        submodAux_17 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h
/-- 借助单调性证明OfEquivEquivCond。 -/
theorem gcongrAux (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) : OfEquivEquivCond p K n w c' a := fun j hj =>
  monotoneAux_3 hL w (by gcongr) (ha j hj)
/-- 由gcongrAux推出OfEquivEquivCond。 -/
theorem wittVector_40 (hL : PrimeCharPCond_2) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    OfEquivEquivCond p K n w c (z : WittVector p S) :=
  gcongrAux hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)
/-- 化简后证明OfEquivEquivCond。 -/
theorem wittVector_12 (hL : PrimeCharPCond_2) (w : η → WittVector p S) (c : ℕ) :
    OfEquivEquivCond p K n w c (0 : WittVector p S) := by
  simpa using wittVector_40 (K := K) hL w c 0
/-- 化简后证明OfEquivEquivCond。 -/
theorem wittVector_62 (hL : PrimeCharPCond_2) (w : η → WittVector p S) (c : ℕ) :
    OfEquivEquivCond p K n w c (1 : WittVector p S) := by
  simpa using wittVector_40 (K := K) hL w c 1
/-- 由hL推出OfEquivEquivCond。 -/
theorem arithmeticFixedDegree_9 (hL : PrimeCharPCond_2) (w : η → WittVector p S) (l : η) : OfEquivEquivCond p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l
/-- 由hL推出OfEquivEquivCond。 -/
theorem arithmeticFixedDegree (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) (hb : OfEquivEquivCond p K n w c b) : OfEquivEquivCond p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1
/-- 由hL推出OfEquivEquivCond。 -/
theorem arithmeticFixedDegree_4 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) : OfEquivEquivCond p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2
/-- 改写后证明OfEquivEquivCond。 -/
theorem subEqAddNeg_5 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) (hb : OfEquivEquivCond p K n w c b) : OfEquivEquivCond p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact arithmeticFixedDegree hL w ha (arithmeticFixedDegree_4 hL w hb)
/-- 由hL推出OfEquivEquivCond。 -/
theorem lenAux (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) (hb : OfEquivEquivCond p K n w c' b) : OfEquivEquivCond p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem sumMembership_4 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCond p K n w c (f i)) :
        OfEquivEquivCond p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12 hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact arithmeticFixedDegree hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem cardMembership_2 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCond p K n w (c i) (f i)) :
    OfEquivEquivCond p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_62 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact lenAux hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 改写后证明OfEquivEquivCond。 -/
theorem cardMembership_10 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, OfEquivEquivCond p K n w c (f i)) :
    OfEquivEquivCond p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact cardMembership_2 hL w s h
/-- 整理多项式得幂恒等式。 -/
theorem wittVectorSucc (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) : ∀ k : ℕ, OfEquivEquivCond p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using wittVector_62 hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact lenAux hL w (wittVectorSucc hL w ha k) ha
/-- 改写后证明OfEquivEquivCond。 -/
theorem cardDet (hL : PrimeCharPCond_2) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, OfEquivEquivCond p K n w c (M i j)) :
    OfEquivEquivCond p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine sumMembership_4 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := lenAux hL w (wittVector_40 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (cardMembership_10 hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1
/-- 改写后证明OfEquivEquivCond。 -/
theorem cardAdjugate (hL : PrimeCharPCond_2) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, OfEquivEquivCond p K n w c (M i j)) (i j : ι) :
    OfEquivEquivCond p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine cardDet hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact wittVector_62 hL w c
    · exact wittVector_12 hL w c
  · exact h a b
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
theorem wittVectorTeichmuller_9 {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) : OfEquivEquivCond p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _
/-- 由整数约束推出属于submodAux_17。 -/
theorem coeffMembership_15 (hL : PrimeCharPCond_2) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ submodAux_17 p K n w 1 := by
  refine monotoneAux_3 hL w ?_ (arithmeticFixedDegree_9 hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)
/-- 化简后证明属于submodAux_17。 -/
theorem coeffMembership_10 (hL : PrimeCharPCond_2) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ submodAux_17 p K n w k := by
  simpa using powMemMul hL w (coeffMembership_15 hL w hn l) k
/-- 改写后证明系数为一。 -/
theorem coeffEqOne_5 {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
/-- 改写后证明FilterAevalEqCond。 -/
theorem haHb_2 (hL : PrimeCharPCond_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : FilterAevalEqCond p m K w c a) (hb : FilterAevalEqCond p m K w c' b) :
        FilterAevalEqCond p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', haaAux, ha'⟩ := ha
  obtain ⟨hb, b', hbbImpl, hb'⟩ := hb
  exact ⟨lenAux hL w ha hb, a' * b', by rw [mul_mul_mul_comm, haaAux, hbbImpl, one_mul],
      lenAux hL w ha' hb'⟩
/-- 改写后证明FilterAevalEqCond。 -/
theorem haMulPow (hL : PrimeCharPCond_2) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : FilterAevalEqCond p m K w c a) (k : ℕ) : FilterAevalEqCond p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', haaAux, ha'⟩ := ha
  exact ⟨wittVectorSucc hL w ha k, a' ^ k, by rw [← mul_pow, haaAux, one_pow], wittVectorSucc hL w ha' k⟩
/-- 由ha推出FilterAevalEqCond。 -/
theorem haGcongr (hL : PrimeCharPCond_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : FilterAevalEqCond p m K w c a) : FilterAevalEqCond p m K w c' a := by
  obtain ⟨ha, a', haaAux, ha'⟩ := ha
  exact ⟨gcongrAux hL w (by exact_mod_cast h) ha, a', haaAux,
      gcongrAux hL w (by exact_mod_cast h) ha'⟩
omit [CharP K p] in
/-- 改写后证明IsUnit。 -/
theorem isUnitCoeff {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : FilterAevalEqCond p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', haaAux, -⟩ := ha
  have h := coeffEqOne_5 haaAux
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
/-- 改写后证明OfEquivEquivCond。 -/
theorem matrixMulApply_9 (hL : PrimeCharPCond_2) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, OfEquivEquivCond p K n w c (A i k))
    (hB : ∀ k j, OfEquivEquivCond p K n w c' (B k j)) (i : ι) (j : μ) :
        OfEquivEquivCond p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sumMembership_4 hL w _ fun k _ => lenAux hL w (hA i k) (hB k j)
/-- 改写后证明所需的N存在。 -/
theorem mulEqCard_2 (hL : PrimeCharPCond_2) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, OfEquivEquivCond p K (m + 1) w c (M i j))
    (hd : FilterAevalEqCond p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, OfEquivEquivCond p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', hdd, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hdd, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hdd, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact lenAux hL w hd' (cardAdjugate hL w M h i j)
end Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond PrimeCharPCond_2)
open Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
namespace WittVectorCond_8
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]
/-- 改写后证明FilterAevalEqCond。 -/
theorem cardAux_82 {ι : Type} [Fintype ι] (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, FilterAevalEqCond p m K w c (f i)) :
    FilterAevalEqCond p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact cardMembership_10 hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact cardMembership_10 hL w Finset.univ fun i _ => hf' i
/-- 改写后证明所需的M存在。 -/
theorem mulEqBlockTriangular {N : ℕ} (hL : PrimeCharPCond_2) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, OfEquivEquivCond p K (m + 1) w c (a i k)) (hd : ∀ i, FilterAevalEqCond p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, OfEquivEquivCond p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have hdetAux : FilterAevalEqCond p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := cardAux_82 hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := mulEqCard_2 hL w a h hdetAux
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk
/-- 由多项式不等式推出乘积的上界。 -/
theorem degLeDeg {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) =
        2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring
end WittVectorCond_8
open WittVectorCond_8 in
/-- 用外延性验证WittVectorCond_8。 -/
theorem linUnits : WittVectorCond_8 := by
  intro hL lin traceEqZero p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI hdegAux
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.addLtCard
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, elimSym_2⟩ := hC.completionGt
  obtain ⟨-, -, hFEqMvPoly⟩ := elimSym_2 f
  obtain ⟨-, hzeroA, hfr, -⟩ := hFEqMvPoly j
  obtain ⟨⟨-, u', huu', -⟩, ⟨hvAux, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hHvEq : FilterAevalEqCond p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', hvAux⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, OfEquivEquivCond p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hspanA : ∀ i k, OfEquivEquivCond p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact gcongrAux hL w (by exact_mod_cast Nat.add_le_add_left
                                 (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (lenAux hL w (hb (i, k)) (wittVectorSucc hL w hv' (P.σ j k)))
  have hdiag : ∀ i, FilterAevalEqCond p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact haGcongr hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (haHb_2 hL w ((hU j).2 f i) (haMulPow hL w hHvEq (P.σ j i)))
  have htriAux : a.BlockTriangular id := fun i k hki => by
    rw [ha, hzeroA (i, k) hki, zero_mul]
  obtain ⟨M, haM, flipCond_12, hM⟩ := mulEqBlockTriangular hL w a htriAux hspanA hdiag
  have hShapeEqMulPow : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixAux_75 z j = P.chartA z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [ShapeKind.matrixAux_75, ShapeKind.chartA, Matrix.mul_apply, ha]
    calc z.x l * P.fldE z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.fldE z j l k) := by
          linear_combination (-(z.x l * P.fldE z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.fldE z j l k * hShapeEqMulPow (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hchart : P.chartA z j f = P.matrixAux_75 z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := traceEqZero hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.matrixAux_75 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => flipCond_12 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 hdegAux)
  rw [hchart]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (monotoneAux_3 hL w ?_) key
  exact_mod_cast degLeDeg (s := s) (r := r) (by omega) (by omega)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCharPCond_5
/-- 改写后证明和式恒等式。 -/
theorem sumEqFinsupp {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : ProjH dep) :
    ∑ l, domDeg p b l = Finsupp.weight (fun v : inrE dep => p ^ v.1.2) b := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp
/-- 由整数约束推出幂的上界。 -/
theorem finsuppLeIndex_2 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : ProjH fun _ : κ => m + 1) :
    Finsupp.weight (fun v : inrE (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have hvAux : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)
/-- 用归纳法证明属于b.support。 -/
theorem prodMemSupport {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have hpowA : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact hmul _ _ _ _ (hpowA v (b v)) ih
end PrimeCharPCond_5
open PrimeCharPCond_5 in
/-- 分情形证明PrimeCharPCond_5。 -/
theorem matrixAux_252 : PrimeCharPCond_5 := by
  intro hSLImpl loc62 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := loc62 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hSLImpl p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : inrE (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have htRank : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [htRank, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases hUnivGtGood : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, hvAux, hi, hk⟩ := hUnivGtGood
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero hvAux ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp hvAux]
    simp [hz]
  push Not at hUnivGtGood
  obtain ⟨mulLeAdd, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hzeroA : ∀ i k, i ∉ A → k ∈ A → domDeg p b (i, k) = 0 := by
    intro i k hi hk
    simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v hvAux => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (hUnivGtGood v hvAux (h ▸ hi))
    · simp
  have hsizeAux_2 : Finsupp.weight (fun v : inrE (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : inrE (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sumEqFinsupp, ← sumEqFinsupp, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have dependsOnAux_14 := finsuppLeIndex_2 (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, domDeg p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, domDeg p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← mulLeAdd i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => hzeroA i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, domDeg p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, domDeg p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have hprodA := prodMemSupport (submodAux_17 p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ hprodA
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : inrE (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : inrE (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : inrE (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith
end Arithmetic.FixedDegree
end
end

/- P.M32990 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond PrimeCharPCond_2)
open Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory
namespace WittVectorCond_7
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]
/-- 改写后证明属于submodAux_17。 -/
theorem mulMemSubmod_4 (hL : PrimeCharPCond_2) (w : η → WittVector p S) (𝔅 : Submodule K S) {a b : ℝ}
    {y y' : S}
    (hy : y ∈ 𝔅 * submodAux_17 p K (m + 1) w a) (hy' : y' ∈ submodAux_17 p K (m + 1) w b) :
    y * y' ∈ 𝔅 * submodAux_17 p K (m + 1) w (a + b) := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [mul_assoc] at h
  refine (Submodule.mul_le.2 fun c hc d hd => Submodule.mul_mem_mul hc ?_) h
  exact (Submodule.mul_le.2 fun c hc d hd => mulMemAdd hL w hc hd) hd
/-- 清分母后证明属于submodAux_17。 -/
theorem depMemFinsupp (hL : PrimeCharPCond_2) (w : η → WittVector p S) {α β : Type} {c : ℕ}
    (a : Matrix α β (WittVector p S)) (ha : ∀ i k, OfEquivEquivCond p K (m + 1) w c (a i k))
    (b : ProjH fun _ : α × β => m + 1) :
    ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ submodAux_17 p K (m + 1) w
      ((c : ℝ) * (Finsupp.weight (fun v : inrE (fun _ : α × β => m + 1) => p ^ v.1.2) b : ℕ) /
          p ^ m) := by
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hL p K (m + 1) η S w
  have hprodA := PrimeCharPCond_5.prodMemSupport (submodAux_17 p K (m + 1) w) h1 hmul
    (fun v : inrE (fun _ : α × β => m + 1) => (a v.1.1.1 v.1.1.2).coeff v.1.2)
    (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
  have htRank : ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) =
      b.prod fun v e => (a v.1.1.1 v.1.1.2).coeff v.1.2 ^ e := by
    simp [ev, aeval_monomial]
  rw [htRank]
  refine hmono (le_of_eq ?_) hprodA
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp
omit [Fact p.Prime] in
/-- 改写后证明幂恒等式。 -/
theorem expEqIci {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (b : ProjH fun _ : κ × μ => m + 1) (I : ProjH fun _ : μ => m + 1)
    (hcol : ∀ k, ∑ i, domDeg p b (i, k) = domDeg p I k) :
    Finsupp.weight (fun v : inrE (fun _ : κ × μ => m + 1) => p ^ v.1.2) b =
      Finsupp.weight (fun v : inrE (fun _ : μ => m + 1) => p ^ v.1.2) I := by
  rw [← PrimeCharPCond_5.sumEqFinsupp, ← PrimeCharPCond_5.sumEqFinsupp, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => hcol k
/-- 由线性关系推出属于submodAux_17。 -/
theorem monomialMemSubmod {Γ θ : ℕ} (hL : PrimeCharPCond_2) (hΓ : 2 * m + 2 ≤ Γ)
    (w : η → WittVector p S)
    {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {c : ℕ}
    (a : Matrix κ μ (WittVector p S)) (ha : ∀ i k, OfEquivEquivCond p K (m + 1) w c (a i k))
    (b : ProjH fun _ : κ × μ => m + 1)
    (I : ProjH fun _ : μ => m + 1) (hcol : ∀ k, ∑ i, domDeg p b (i, k) = domDeg p I k)
    (hI : index p m Γ I < θ * p ^ m) :
    ev K (fun _ : κ × μ => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ submodAux_17 p K (m + 1) w
        ((c * θ : ℕ) : ℝ) := by
  refine monotoneAux_3 hL w ?_ (depMemFinsupp hL w a ha b)
  have hW := PrimeCharPCond_5.finsuppLeIndex_2 (p := p) (m := m) (Γ := Γ) (by omega) I
  rw [expEqIci b I hcol]
  have hle : (Finsupp.weight (fun v : inrE (fun _ : μ => m + 1) => p ^ v.1.2) I : ℝ) ≤
      θ * p ^ m := by
    exact_mod_cast (by omega : Finsupp.weight (fun v : inrE (fun _ : μ => m + 1) => p ^ v.1.2) I ≤
                         θ * p ^ m)
  have hpos : (0 : ℝ) < p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
                                    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith
/-- 由整数约束推出属于submodAux_17。 -/
theorem filterMemSubmod (hL : PrimeCharPCond_2) (lin : PrimeCharPCond_19) {Γ θ c : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    {ι μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
    (ν : Matrix ι μ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
    (hν : ∀ l i, OfEquivEquivCond p K (m + 1) w c (ν l i)) (hlowAux : SmH p m Γ θ x Q 𝔅)
    (I : ProjH fun _ : μ => m + 1)
    (hI : index p m Γ I < θ * p ^ m) :
    (filter3 p m x ν Q).coeff I ∈ 𝔅 * submodAux_17 p K (m + 1) w ((c * θ : ℕ) : ℝ) := by
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K ι μ (by omega)
  rw [(hM' S ν I).2 x Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨-, hcol, hidx⟩ := hM I' I b hb
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (hlowAux I' (by omega))
    (monomialMemSubmod hL hΓ w ν hν b I hcol hI))
/-- 由定义得所需的e₁存在。 -/
theorem mulEqAdd_40 {A : Type} [CommRing A] [Algebra K A] {E₁ E₂ submodAux_701 : Submodule K A}
    {U V U' V' X Y β C N : A}
    (hU : U * U' = 1) (hV : V * V' = 1) (hXY : X * Y = β * U * V)
    (hC : U * C ∈ Submodule.span K {X} * E₁ ⊔ submodAux_701) (hN : V * N ∈ Submodule.span K {Y} * E₂) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ b ∈ submodAux_701, C * N = β * (e₁ * e₂) + b * (U' * N) := by
  obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 hC
  obtain ⟨e₁, he₁, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨e₂, he₂, he⟩ := Submodule.mem_span_singleton_mul.1 hN
  refine ⟨e₁, he₁, e₂, he₂, b, hb, ?_⟩
  linear_combination (-U' * N) * hyb - C * N * hU - U' * X * e₁ * N * hV - U' * X * e₁ * V' * he +
    U' * V' * e₁ * e₂ * hXY + β * e₁ * e₂ * V * V' * hU + β * e₁ * e₂ * hV
/-- 由整数约束推出赋值的上界。 -/
theorem natAbsBound_2 {ι : Type} [Fintype ι] (κ : DepTauDep ι) {D W : ℕ} (h : κ.ShiftCond W) :
    κ.valuationEqOne_2 D W ≤ D + 1 + W + 3 * (Fintype.card ι * W) := by
  have hs : ∑ l, (κ.e l).natAbs ≤ Fintype.card ι * W := by
    calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : ι, W := Finset.sum_le_sum fun l _ => h.1 l
      _ = Fintype.card ι * W := by simp
  have hk : ∀ i : Fin 3, ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] i ≤
      D + 1 + W + 3 * ∑ l, (κ.e l).natAbs := by
    intro i
    fin_cases i <;> simp <;> omega
  unfold DepTauDep.valuationEqOne_2
  exact (hk κ.kind).trans (by omega)
/-- 由整数约束推出乘积的上界。 -/
theorem mulLePow_63 {a : ℕ} (h1 : 1 ≤ a) : 3 * (a * a) ≤ 4 * a ^ 3 := by
  have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ h1
  calc 3 * (a * a) = 3 * (a * a * 1) := by ring
    _ ≤ 3 * (a * a * a) := Nat.mul_le_mul_left _ this
    _ ≤ 4 * a ^ 3 := by ring_nf; omega
/-- 由多项式不等式推出幂的上界。 -/
theorem addLePow_47 {a : ℕ} (h2 : 2 ≤ a) : 4 * a ^ 3 ≤ a ^ 5 ∧ a ^ 5 ≤ a ^ 10 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have : 4 ≤ a ^ 2 := by nlinarith
  calc 4 * a ^ 3 ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ this
    _ = a ^ 5 := by ring
end WittVectorCond_7
open WittVectorCond_7 in
/-- 分情形证明WittVectorCond_7。 -/
theorem linAevalEq : WittVectorCond_7 := by
  intro hL lin aevalId triA hWD hIntegrableGtMul hCD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f
      I hC hΓ hk finrankLog_3 hB
    hI adicAbvAux hIMem
  obtain ⟨-, -, -, hShape, hσ, -⟩ := hC.addLtCard
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨hxE, -, hE⟩ := hC.elements
  obtain ⟨-, elimSym_2⟩ := hC.completionGt
  obtain ⟨-, -, hFEqMvPoly⟩ := elimSym_2 f
  obtain ⟨-, hzeroA, hfr, hβ⟩ := hFEqMvPoly j
  obtain ⟨⟨-, u', huu', hu'⟩, ⟨hvAux, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hsize := hC.size
  have hbalanced := hC.degree_lt
  have hT : 1 ≤ T := by omega
  have submodAux_683 : θ' ≤ k := by omega
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  have hinv : Ring.inverse (z.u (P.shape f).real) = u' := by
    calc Ring.inverse (z.u (P.shape f).real) =
          Ring.inverse (z.u (P.shape f).real) * (z.u (P.shape f).real * u') := by
          rw [huu', mul_one]
      _ = u' := by rw [← mul_assoc, mul_comm (Ring.inverse _), hu, one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, OfEquivEquivCond p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hspanA : ∀ i k, OfEquivEquivCond p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact gcongrAux hL w (by exact_mod_cast Nat.add_le_add_left
                                 (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (lenAux hL w (hb (i, k)) (wittVectorSucc hL w hv' (P.σ j k)))
  have hShapeEqMulPow : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixAux_75 z j = P.chartA z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [ShapeKind.matrixAux_75, ShapeKind.chartA, Matrix.mul_apply, ha]
    calc z.x l * P.fldE z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.fldE z j l k) := by
          linear_combination (-(z.x l * P.fldE z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.fldE z j l k * hShapeEqMulPow (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hy : ∀ q, OfEquivEquivCond p K (m + 1) w g (z.y j f q) := fun q => hE (some j) f (Sum.inl (Sum.inr q))
  have hch : ∀ l i, OfEquivEquivCond p K (m + 1) w (g + (g + g) : ℕ) (P.chartA z j f l i) := fun l i => by
    unfold ShapeKind.chartA
    rw [hinv]
    refine lenAux hL w (hxE l).1 (arithmeticFixedDegree hL w ?_ ?_)
    · exact gcongrAux hL w (by exact_mod_cast Nat.le_add_right g g) (hy _)
    · have h := lenAux hL w (lenAux hL w (wittVector_40 (K := K) hL w 0 ((P.shape f).e l))
          (hy (none, i))) hu'
      simpa using h
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K (Fin (s + r)) (Fin (s + r)) (by omega)
  rw [hcol, (hM' S a I).1 _ z.x (P.chartA z j f) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hbMAux => ?_
  obtain ⟨mulLeAdd, hPolyEqBy, hidx⟩ := hM I' I b hbMAux
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hN := monomialMemSubmod hL hΓ w a hspanA b I hPolyEqBy hI
  have hDLeN : (g + g * g) * (θ' + 1) ≤ (g + k + 2) ^ 3 := by
    calc (g + g * g) * (θ' + 1) ≤ ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = (g + k + 2) ^ 3 := by ring
  have hK := addLePow_47 (a := g + k + 2) (by omega)
  have hright : ∀ d : ℕ, d ≤ (g + k + 2) ^ 5 →
      (filter3 p m z.x (P.chartA z j f) Q).coeff I' ∈ 𝔅 * submodAux_17 p K (m + 1) w (d : ℝ) →
      (filter3 p m z.x (P.chartA z j f) Q).coeff I' * ev K _ (fun q => a q.1 q.2) (monomial b 1) ∈
        Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
          submodAux_17 p K (m + 1) (P.evalE2 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
        𝔅 * submodAux_17 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ) := by
    intro d hd carrierAux_16
    refine Submodule.mem_sup_right ?_
    have h := mulMemSubmod_4 hL w 𝔅 carrierAux_16 hN
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (monotoneAux_3 hL w ?_ hd')) h
    exact_mod_cast (by omega : d + (g + g * g) * (θ' + 1) ≤ 2 * (g + k + 2) ^ 10)
  have hsr : s + r ≤ g + k + 2 := by omega
  have hToNatEq : g ≤ g + k + 2 := by omega
  by_cases hlo : index p m Γ I' < θ' * p ^ m
  · refine hright _ ?_ (filterMemSubmod hL lin hΓ Q z.x (P.chartA z j f) w 𝔅 hch finrankLog_3 I' hlo)
    calc (g + (g + g)) * θ' ≤ (3 * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((g + k + 2) * (g + k + 2)) := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := mulLePow_63 (by omega)
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hUc : ∃ i, T * p ^ m ≤ domDeg p I' i
  · obtain ⟨i, hi⟩ := hUc
    have hQ : Q ∈ smDep p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hWD p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, domDeg p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hC.primeCharP_3.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hspecA : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hC.normLePow
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := aevalId p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + (g + g)) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.chartA z j f) w 𝔅 I' i (by omega)
          (by have := hC.hGLtP; omega) hspecA hQ hC.aevalPderiv hch finrankLog_3 hI'
      (by rwa [Nat.sub_add_cancel hT])
    refine hright _ ?_ h
    calc (g + (g + g)) * ((s + r) * (D + 1)) ≤ (3 * (g + k + 2)) * ((g + k + 2) * (g + k + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsr (by omega))
      _ = 3 * (g + k + 2) ^ 3 := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := by omega
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hDrestrict : ∑ i : Fin (s + r) with j.val ≤ i.val,
      domDeg p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m
  · exact hright _ le_rfl (hCD p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f hC hΓ hk finrankLog_3
        hB I' hI' hDrestrict)
  simp only [not_exists, not_le] at hUc
  have hv0Aux : (z.v (P.shape f).real).coeff 0 ≠ 0 :=
      (isUnitCoeff ⟨hvAux, v', hvv', hv'⟩).ne_zero
  have hw2Aux : 2 * Finsupp.weight (fun q : inrE (fun _ : Fin (s + r) × Fin (s + r) => m + 1) =>
      q.1.2 * p ^ q.1.2) b <
      p ^ m := by
    have : (θ' + 1) * p ^ m = θ' * p ^ m + p ^ m := by ring
    omega
  have htriAux := triA p m (s + r) j T (P.y j) (P.G j) (Finset.univ.sup (P.σ j)) K S
      (fun q => a q.1 q.2) (z.b j f)
    (z.v (P.shape f).real) (P.σ j) b hv0Aux
        (fun q => by rw [ha]; linear_combination z.b j f q * hShapeEqMulPow (P.σ j q.2))
    (fun q hq => hzeroA q hq) (fun k => Finset.le_sup (Finset.mem_univ k)) hw2Aux
        (fun i => by rw [mulLeAdd i]; exact (hUc i).le)
    (fun k => by rw [hPolyEqBy k]; exact adicAbvAux k) (by simp only [mulLeAdd]; exact not_lt.1 hDrestrict)
        (by simp only [hPolyEqBy]; exact hIMem)
  have hcc := hIntegrableGtMul p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I' hC hΓ hk finrankLog_3 hI'
  have hXY : (∏ l, (z.x l).coeff 0) ^ (D * p ^ m) *
      (∏ i : Fin (s + r) with (j : ℕ) ≤ i.val,
          (z.b j f (i, i)).coeff 0) ^ ((T - 2 * P.y j - 1) * p ^ m) =
      (z.β (some j) f).coeff 0 ^ p ^ m *
          (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) *
        (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) := by
    have h0 := congrArg (fun x => WittVector.constantCoeff x ^ p ^ m) hβ
    simp only [map_mul, map_pow, map_prod, WittVector.constantCoeff_apply] at h0
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← h0, mul_pow, mul_pow]
  have extAux : (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) *
      u'.coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) = 1 := by
    rw [← mul_pow, coeffEqOne_5 huu', one_pow]
  have hV1 : (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) * v'.coeff
      0 ^ (P.G j * p ^ m) = 1 := by
    rw [← mul_pow, coeffEqOne_5 hvv', one_pow]
  obtain ⟨e₁, he₁, e₂, he₂, b₁, hb₁, heq⟩ := mulEqAdd_40 extAux hV1 hXY hcc htriAux
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
    have hNormLeX : ∀ o : Option (Fin (s + r) × Fin (s + r)),
        OfEquivEquivCond p K (m + 1) (P.evalE2 z (some j) f) ((1 : ℕ) : ℝ)
            (o.elim (z.v (P.shape f).real) (z.b j f)) := by
      intro o
      rcases o with _ | q
      · simpa [ShapeKind.evalE2] using arithmeticFixedDegree_9 (K := K) (n := m + 1) hL (P.evalE2 z (some j) f)
            (Sum.inr none)
      · simpa [ShapeKind.evalE2] using arithmeticFixedDegree_9 (K := K) (n := m + 1) hL (P.evalE2 z (some j) f)
            (Sum.inr (some q))
    have hTMemRange_3 := submodBound_24 hL (P.evalE2 z (some j) f) _ hNormLeX _ he₂
    refine monotoneAux_3 hL _ ?_ (mulMemAdd hL _ he₁ hTMemRange_3)
    have hFAux := (hσ j).1
    have hsTImpl : (s + r) * T ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hsr (by omega)
    have hsq := Nat.le_mul_self (g + k + 2)
    have h3 := mulLePow_63 (a := g + k + 2) (by omega)
    have hPowEqLeSelfPow_5 : (k + 2) ^ 10 ≤ (g + k + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    exact_mod_cast (by omega : (k + 2) ^ 10 + 1 * (P.G j + (s + r) * T) ≤ 2 * (g + k + 2) ^ 10)
  · have hu0 : u'.coeff 0 ∈ submodAux_17 p K (m + 1) w (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
        hu' 0 (by omega)
    have hU'' := powMemMul hL w hu0 ((P.shape f).valuationEqOne_2 D W * p ^ m)
    have h := mulMemSubmod_4 hL w 𝔅 hb₁ (mulMemAdd hL w hU'' hN)
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (monotoneAux_3 hL w ?_ hd')) h
    have valuationWithZero_4 := natAbsBound_2 (P.shape f) (D := D) (hShape f)
    simp only [Fintype.card_sum, Fintype.card_fin] at valuationWithZero_4
    have hpg : (P.shape f).valuationEqOne_2 D W * g ≤ 4 * (g + k + 2) ^ 3 := by
      have : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
      have hsq := Nat.le_mul_self (g + k + 2)
      have hgg : g * g ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hToNatEq hToNatEq
      have h1 : (P.shape f).valuationEqOne_2 D W ≤ 4 * ((g + k + 2) * (g + k + 2)) := by omega
      calc (P.shape f).valuationEqOne_2 D W * g ≤ 4 * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
            Nat.mul_le_mul h1 hToNatEq
        _ = 4 * (g + k + 2) ^ 3 := by ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : (((P.shape f).valuationEqOne_2 D W * p ^ m : ℕ) : ℝ) * (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) =
        (((P.shape f).valuationEqOne_2 D W * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have dualCond_5 : (g + k + 2) ^ 3 ≤ (g + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hPowEqBy_146 : 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 10 := by
      have h2 : 2 ≤ (g + k + 2) ^ 5 := le_trans (by norm_num)
          (Nat.pow_le_pow_left (by omega : 2 ≤ g + k + 2) 5)
      calc 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 5 * (g + k + 2) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = (g + k + 2) ^ 10 := by ring
    exact_mod_cast (by omega :
      (g + k + 2) ^ 10 + ((P.shape f).valuationEqOne_2 D W * g + (g + g * g) * (θ' + 1)) ≤ 2 * (g + k + 2) ^ 10)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}
/-- 借助单调性证明OfEquivEquivCond。 -/
private theorem wittBoundMonotonicity (h : Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2) {c c' : ℝ} (hc : c ≤ c')
    {a : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) : OfEquivEquivCond p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)
/-- 由gcongrAux推出OfEquivEquivCond。 -/
private theorem wittVector_40 (h : Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2) (c : ℕ) (k : ℤ) :
    OfEquivEquivCond p K n w (c : ℝ) (k : WittVector p S) :=
  wittBoundMonotonicity h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem sumMembership_4 (h : Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, OfEquivEquivCond p K n w (c : ℝ) (f i)) : OfEquivEquivCond p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using wittVector_40 (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))).1
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem cardMembership_2 (h : Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, OfEquivEquivCond p K n w (c : ℝ) (f i)) :
    OfEquivEquivCond p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using wittVector_40 (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c =
        c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))
/-- 改写后证明OfEquivEquivCond。 -/
private theorem cardDet (h : Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, OfEquivEquivCond p K n w (c : ℝ) (A a b)) :
    OfEquivEquivCond p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine sumMembership_4 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (wittVector_40 h 0 (Equiv.Perm.sign σ : ℤ))
    (cardMembership_2 h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this
/-- 改写后证明OfEquivEquivCond。 -/
private theorem cardAdjugate (h : Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, OfEquivEquivCond p K n w (c : ℝ) (A a b))
    (i l : ι) :
    OfEquivEquivCond p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine cardDet h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using wittVector_40 (K := K) (w := w) h c 1
    · simpa using wittVector_40 (K := K) (w := w) h c 0
  · exact hA a b
end
/-- 逐点验证WittVectorCond_9。 -/
theorem unitsElements : WittVectorCond_9 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, hdetAux⟩ := hc.units
  obtain ⟨hOneEq_13, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.fldE z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, hTotalDegreeLeS⟩ := (hdetAux j).1
  choose x' hx' hxAux_2 using fun l => (hx l).2
  have hC : P.matrixAux_75 z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [ShapeKind.matrixAux_75, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have hSubEq_3 : ∀ a b, OfEquivEquivCond p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, ShapeKind.fldE]
    split_ifs
    · exact (hOneEq_13 _).2 _
    · simpa using wittVector_40 (K := K) (w := w) (n := m + 1) h g 1
    · simpa using wittVector_40 (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'),
        Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
          mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv,
          Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := cardAdjugate (n := m + 1) h F g hSubEq_3 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ hTotalDegreeLeS hadj) (hxAux_2 l)
    refine wittBoundMonotonicity h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)
end Arithmetic.FixedDegree
end
end

/- P.M34490 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace ArithFixedDegreeCond_17
/-- 用幂运算定义submodAux_461。 -/
private def submodAux_461 (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  submodAux_17 p K (m + 1) w ((n : ℝ) / p ^ m)
/-- 用幂运算定义natCastNonneg。 -/
private def natCastNonneg (p m D : ℕ) {κ : Type} (v : inrE fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)
/-- 化简后证明Monotone等条件同时成立。 -/
private theorem monotoneLeSubmod_2 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (submodAux_461 p m K w) ∧ (1 : S) ∈ submodAux_461 p m K w 0 ∧
      ∀ a b, submodAux_461 p m K w a * submodAux_461 p m K w b ≤ submodAux_461 p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [submodAux_461] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [submodAux_461, Int.cast_add] at this ⊢
    rwa [add_div]
/-- 要求属于submodAux_461。 -/
private def IsLocalIdeal (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submodAux_461 p m K w (Finsupp.weight (natCastNonneg p m D) I - p ^ j * (γ - 2 * j))
section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}
/-- 由多项式不等式推出IsLocalIdeal。 -/
private theorem IsLocalIdeal.mono (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : IsLocalIdeal p m D K w γ a) :
    IsLocalIdeal p m D K w γ' a := by
  intro j hj I
  refine (monotoneLeSubmod_2 hSLImpl w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith
omit [CharP K p] in
/-- 化简后证明IsLocalIdeal。 -/
private theorem wittVectorGtAdd_2 (γ : ℤ) :
    IsLocalIdeal p m D K w γ (0 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  intro j _ I
  simp
/-- 改写后证明IsLocalIdeal。 -/
private theorem dep34 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) :
    IsLocalIdeal p m D K w 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [submodAux_461] using (hSLImpl p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]
/-- 清分母后证明IsLocalIdeal。 -/
private theorem wittVectorGtAdd (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) {e : ℕ} {s : WittVector p S}
    (hs : OfEquivEquivCond p K (m + 1) w (e : ℝ) s) :
    IsLocalIdeal p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((hSLImpl p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hpmAux.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _
/-- 化简后证明IsLocalIdeal。 -/
private theorem aevalEqGtAdd (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (a : κ) :
    IsLocalIdeal p m D K w (D : ℤ) (aevalId p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aevalId, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : inrE fun _ : κ => m + 1,
        Finsupp.weight (natCastNonneg p m D) (Finsupp.single v 1) = natCastNonneg p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [natCastNonneg, sub_self]
    simpa [submodAux_461] using (hSLImpl p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded
section EtaleCoord
variable (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include hSLImpl hSub
/-- 由hmono推出WittVector等条件同时成立。 -/
private theorem wittVector_84 :
    (∀ γ (a b : WittVector p (psIdl S fun _ : κ => m + 1)), IsLocalIdeal p m D K w γ a →
      IsLocalIdeal p m D K w γ b → IsLocalIdeal p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (psIdl S fun _ : κ => m + 1)), IsLocalIdeal p m D K w γ a →
      IsLocalIdeal p m D K w γ' b → IsLocalIdeal p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeSubmod_2 (p := p) (m := m) (K := K) hSLImpl w
  obtain ⟨haddAux, hprodA, -⟩ := hSub p m K S κ (submodAux_461 p m K w) (natCastNonneg p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (haddAux γ a b ha hb).1, hprodA⟩
/-- 用归纳法证明IsLocalIdeal。 -/
private theorem sumMembership_11 {α : Type} (γ : ℤ) (f : α → WittVector p (psIdl S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, IsLocalIdeal p m D K w γ (f i)) :
    IsLocalIdeal p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorGtAdd_2 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wittVector_84 hSLImpl hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明IsLocalIdeal。 -/
private theorem aevalEqGtPow (a : κ) (n : ℕ) :
    IsLocalIdeal p m D K w ((D : ℤ) * n) (aevalId p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using dep34 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) hSLImpl
  | succ n ih =>
    rw [pow_succ]
    refine IsLocalIdeal.mono hSLImpl (le_of_eq ?_)
      ((wittVector_84 hSLImpl hSub).2 _ _ _ _ ih (aevalEqGtAdd (D := D) (K := K) (w := w) hSLImpl a))
    push_cast
    ring
/-- 用归纳法证明IsLocalIdeal。 -/
private theorem sumMemAevalEq (e : κ →₀ ℕ) (s : Finset κ) :
    IsLocalIdeal p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, aevalId p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dep34 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) hSLImpl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine IsLocalIdeal.mono hSLImpl (le_of_eq ?_)
      ((wittVector_84 hSLImpl hSub).2 _ _ _ _ (aevalEqGtPow hSLImpl hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring
/-- 整理多项式得IsLocalIdeal。 -/
private theorem evalGtAdd [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, OfEquivEquivCond p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    IsLocalIdeal p m D K w 0 (eval₂Hom (WittVector.map C) (aevalId p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine sumMembership_11 hSLImpl hSub _ _ _ fun a _ => ?_
  refine IsLocalIdeal.mono hSLImpl (le_of_eq ?_)
    ((wittVector_84 hSLImpl hSub).2 _ _ _ _ (wittVectorGtAdd hSLImpl (hf a))
      (sumMemAevalEq hSLImpl hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end EtaleCoord
/-- 由整数约束推出IsLocalIdeal。 -/
private theorem wittVectorGtAdd_3 (hSLImpl : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : Pt p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, OfEquivEquivCond p K (m + 1) w c (x l))
    (hg : ∀ l a, OfEquivEquivCond p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    IsLocalIdeal p m D K w (-(c : ℤ)) (wittVectorEval p m x g l) := by
  have h := (wittVector_84 hSLImpl hSub).1 _ _ _ (wittVectorGtAdd (D := D) hSLImpl (hx l))
    (IsLocalIdeal.mono hSLImpl (by omega) (evalGtAdd hSLImpl hSub (g l) (hg l)))
  exact h
/-- 由多项式不等式推出Finsupp.weight的上界。 -/
private theorem finsuppBound_12 {p m D : ℕ} {κ : Type} (I : ProjH fun _ : κ => m + 1) :
    Finsupp.weight (natCastNonneg p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, natCastNonneg]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]
/-- 由多项式不等式推出幂的上界。 -/
private theorem finsuppBound_7 {p m : ℕ} {ι : Type} (c : ℕ) (I : ProjH fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : inrE fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]
/-- 清分母后证明幂的上界。 -/
private theorem finsuppLeMul {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : ProjH fun _ : ι => m + 1) (h : idlEqP p 1 I ≤ k) :
    Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      idlEqP p 1 I * p ^ m := by
    simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h hpmAux.le
  exact_mod_cast this
/-- 由整数约束推出幂的上界。 -/
private theorem finsuppLeIndex_3 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : ProjH fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_170 {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring
end ArithFixedDegreeCond_17
open ArithFixedDegreeCond_17 in
/-- 清分母后证明该结论。 -/
theorem hmonoSubmod : ArithFixedDegreeCond_17 := by
  intro hSLImpl hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeSubmod_2 (p := p) (m := m) (K := K) hSLImpl w
  obtain ⟨-, -, hmonAux⟩ := hSub p m K S (σ ⊕ ν) (submodAux_461 p m K w)
    (natCastNonneg p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have hptAux := fun l => wittVectorGtAdd_3 hSLImpl hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := hmonAux (σ ⊕ ν) (fun _ => -(c : ℤ)) _ hptAux
  have dependsOnAux_14 : Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (finsuppLeIndex_3 (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have hFinsuppEqIndex : Finsupp.weight (natCastNonneg p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (finsuppBound_12 I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast dependsOnAux_14) (by positivity))
  have injRingHom : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (powBoundAux_170 injRingHom)
  have hfin : submodAux_461 p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      submodAux_17 p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [submodAux_461]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have hHIEq := finsuppLeMul (p := p) (m := m) (k := k) I' (hB hI')
  have hn := finsuppBound_7 (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left hHIEq hA
  push_cast at hbound hFinsuppEqIndex hB' hn ⊢
  nlinarith
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCondCond_9
/-- 整理多项式得OfEquivEquivCond。 -/
private theorem gcongrAux {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (submodAux_17 p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n w c a) (hc : c ≤ c') : OfEquivEquivCond p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring
/-- 分情形证明和式的上界。 -/
private theorem sumEq_287 {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]
end PrimeCondCond_9
open PrimeCondCond_9 in
/-- 分情形证明PrimeCondCond_9。 -/
theorem hclosureHkill : PrimeCondCond_9 := by
  intro hSLImpl loc62 hclosureImpl hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁
      hjs hkill
  have hAddEq_185 : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, haddAux, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.matrixAux_75 z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.matrixAux_75 z j with mvPowerSeriesSlice
  have hcol : ν * a = P.matrixAux_75 z j := by rw [mvPowerSeriesSlice, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have hzeroA : ∀ c : ℕ, OfEquivEquivCond p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact gcongrAux hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, OfEquivEquivCond p K (m + 1) w c (f l)) →
      OfEquivEquivCond p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (OfEquivEquivCond p K (m + 1) w c) (fun x y hx hy => (haddAux c x y hx hy).1)
        (hzeroA c)
      fun l _ => hf l
  have hx := hC.elements.1
  have hNormLeX : ∀ l i, OfEquivEquivCond p K (m + 1) w (g + g : ℕ) (P.matrixAux_75 z j l i) := by
    intro l i
    have hfr : OfEquivEquivCond p K (m + 1) w g (P.fldE z j l i) := by
      unfold ShapeKind.fldE
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact gcongrAux hmono h1 (Nat.cast_nonneg _)
      · exact hzeroA g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, OfEquivEquivCond p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [mvPowerSeriesSlice, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (hNormLeX l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have hMatrixEq_114 : ∀ l, P.matrixAux_75 z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, ShapeKind.matrixAux_75, ShapeKind.fldE, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [mvPowerSeriesSlice, Matrix.mul_apply, hMatrixEq_114]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have hDerivationLam : ∀ I : ProjH fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, domDeg p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.UnivSupCond_2 p m T (j + 1) I := by
    intro I hd
    by_cases hConeEqBy : ∃ k, T * p ^ m ≤ domDeg p I k
    · exact Or.inl hConeEqBy
    push Not at hConeEqBy
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, domDeg p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [sumEq_287 hAddEq_185] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : domDeg p I ⟨j, hAddEq_185⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.addLtCard.2.2.2.2.2.1 ⟨j, hAddEq_185⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, hAddEq_185⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, hAddEq_185⟩, σ k * domDeg p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, hAddEq_185⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hConeEqBy k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * domDeg p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, hAddEq_185⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, hAddEq_185⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have hmjAux := Nat.mul_le_mul_left (σ ⟨j, hAddEq_185⟩) hd'
    have hnPAux := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have hhyp : ∀ I : ProjH fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, domDeg p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m →
          (filter3 p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact hkill ⟨I, hI, hDerivationLam I (by omega), rfl⟩
  intro I hI hsmImpl
  have h := hclosureImpl hSLImpl loc62 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g))
      ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat hhyp I hI
        (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have h6Aux : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb
end Arithmetic.FixedDegree
end
end

/- P.M75001 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace ArithFixedDegreeCond_42
/-- 要求属于Finsupp.weight。 -/
private def CoeffFinsuppCond_2 (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S)
    (ω : (inrE fun _ : κ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
section IsCMCond_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (inrE fun _ : κ => m + 1) → ℤ}
omit [Fact p.Prime] in
/-- 由线性关系推出CoeffFinsuppCond_2。 -/
private theorem CoeffFinsuppCond_2.normLeSingle (hΦ : Monotone Φ) {γ γ' : ℤ}
    {a : WittVector p (psIdl S fun _ : κ => m + 1)}
    (h : CoeffFinsuppCond_2 p m Φ ω γ a) (hγ : γ' ≤ γ) : CoeffFinsuppCond_2 p m Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (h j hj I)
/-- 化简后证明CoeffFinsuppCond_2。 -/
private theorem CoeffFinsuppCond_2.aevalIff (γ : ℤ) :
    CoeffFinsuppCond_2 p m Φ ω γ (0 : WittVector p (psIdl S fun _ : κ => m + 1)) :=
  fun j _ I => by simp
/-- 改写后证明CoeffFinsuppCond_2。 -/
private theorem CoeffFinsuppCond_2.ackMem (h1 : (1 : S) ∈ Φ 0) :
    CoeffFinsuppCond_2 p m Φ ω 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos p _ j hj]
    simp
/-- 用归纳法证明CoeffFinsuppCond_2。 -/
private theorem CoeffFinsuppCond_2.pow (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, CoeffFinsuppCond_2 p m Φ ω γ a → CoeffFinsuppCond_2 p m Φ ω γ' b →
        CoeffFinsuppCond_2 p m Φ ω (γ + γ') (a * b))
    {γ : ℤ} {a : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : CoeffFinsuppCond_2 p m Φ ω γ a) (n : ℕ) :
    CoeffFinsuppCond_2 p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using CoeffFinsuppCond_2.ackMem h1
  | succ n ih =>
    rw [pow_succ]
    convert hmul _ _ _ _ ih ha using 1
    push_cast
    ring
/-- 用归纳法证明CoeffFinsuppCond_2。 -/
private theorem CoeffFinsuppCond_2.inlMemInr (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, CoeffFinsuppCond_2 p m Φ ω γ a → CoeffFinsuppCond_2 p m Φ ω γ' b →
        CoeffFinsuppCond_2 p m Φ ω (γ + γ') (a * b))
    {ι : Type} (s : Finset ι) (γ : ι → ℤ) (f : ι → WittVector p (psIdl S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, CoeffFinsuppCond_2 p m Φ ω (γ i) (f i)) :
        CoeffFinsuppCond_2 p m Φ ω (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffFinsuppCond_2.ackMem h1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact hmul _ _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
/-- 用归纳法证明CoeffFinsuppCond_2。 -/
private theorem CoeffFinsuppCond_2.mprA
    (haddAux : ∀ γ a b, CoeffFinsuppCond_2 p m Φ ω γ a → CoeffFinsuppCond_2 p m Φ ω γ b →
      CoeffFinsuppCond_2 p m Φ ω γ (a + b) ∧ CoeffFinsuppCond_2 p m Φ ω γ (-a))
    {ι : Type} (s : Finset ι) (γ : ℤ) (f : ι → WittVector p (psIdl S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, CoeffFinsuppCond_2 p m Φ ω γ (f i)) : CoeffFinsuppCond_2 p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffFinsuppCond_2.aevalIff γ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (haddAux _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).1
/-- 整理多项式得CoeffFinsuppCond_2。 -/
private theorem CoeffFinsuppCond_2.eval₂ (hΦ : Monotone Φ) (h1 : (1 : S) ∈ Φ 0)
    (haddAux : ∀ γ a b, CoeffFinsuppCond_2 p m Φ ω γ a → CoeffFinsuppCond_2 p m Φ ω γ b →
      CoeffFinsuppCond_2 p m Φ ω γ (a + b) ∧ CoeffFinsuppCond_2 p m Φ ω γ (-a))
    (hmul : ∀ γ γ' a b, CoeffFinsuppCond_2 p m Φ ω γ a → CoeffFinsuppCond_2 p m Φ ω γ' b →
        CoeffFinsuppCond_2 p m Φ ω (γ + γ') (a * b))
    {γ mvPolyWittVector_16 : ℤ} (q : MvPolynomial κ (WittVector p S))
    (hε : ∀ l, CoeffFinsuppCond_2 p m Φ ω mvPolyWittVector_16 (aevalId p (fun _ : κ => m + 1) S l))
    (hq : ∀ a ∈ q.support, CoeffFinsuppCond_2 p m Φ ω (γ - a.degree * mvPolyWittVector_16)
      (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) (q.coeff a))) :
    CoeffFinsuppCond_2 p m Φ ω γ (eval₂Hom (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1))
      (aevalId p (fun _ : κ => m + 1) S) q) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine CoeffFinsuppCond_2.mprA haddAux _ _ _ fun a ha => ?_
  have hp := CoeffFinsuppCond_2.inlMemInr h1 hmul a.support (fun i => (a i : ℤ) * mvPolyWittVector_16) _ fun i _ =>
    CoeffFinsuppCond_2.pow h1 hmul (hε i) (a i)
  refine (hmul _ _ _ _ (hq a ha) hp).normLeSingle hΦ (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (a.degree : ℤ) = ∑ i ∈ a.support, (a i : ℤ) := by
    rw [show (a.degree : ℤ) = ((∑ i ∈ a.support, a i : ℕ) : ℤ) from rfl]
    push_cast
    rfl
  rw [this]
  ring
end IsCMCond_2
section Lemmas
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由整数约束推出系数恒等式。 -/
private theorem aevalIdEqZero {S κ : Type} [CommRing S] (l : κ) {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : κ => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : inrE fun _ : κ => m + 1) := by
  have h' : j ≤ m := by omega
  simp [aevalId, h']
  rfl
/-- 化简后证明Finsupp.weight恒等式。 -/
private theorem finsupp2 {V : Type} (f : V → ℕ) (I : V →₀ ℕ) :
    ((Finsupp.weight f I : ℕ) : ℤ) = Finsupp.weight (fun v => (f v : ℤ)) I := by
  simp [Finsupp.weight_apply, Finsupp.sum]
/-- 化简后证明Finsupp.weight的上界。 -/
private theorem finsuppBound_3 {V : Type} {f f' : V → ℕ} (h : ∀ v, f v ≤ f' v) (I : V →₀ ℕ) :
    Finsupp.weight f I ≤ Finsupp.weight f' I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)
/-- 整理多项式得乘积恒等式。 -/
private theorem finsuppEq_45 {V : Type} (c : ℕ) (f : V → ℕ) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 化简后证明Finsupp.weight恒等式。 -/
private theorem finsuppEq_56 {V : Type} (f : V → ℤ) (v : V) :
    Finsupp.weight f (Finsupp.single v 1) = f v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
omit [Fact p.Prime] in
/-- 逐点验证幂恒等式。 -/
private theorem finsuppEqIndex {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I : ProjH fun _ : ι => m + 1) :
    Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I =
      (index p m Γ I : ℤ) := by
  rw [index, finsupp2]
  congr 2
  funext v
  have hvAux := v.2
  simp only at hvAux
  push_cast [Nat.cast_sub (show 2 * v.1.2 ≤ Γ by omega)]
  ring
omit [Fact p.Prime] in
/-- 由整数约束推出幂的上界。 -/
private theorem finsuppLeIndex {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (I : ProjH fun _ : ι => m + 1) :
    2 * Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [← finsuppEq_45, index]
  refine finsuppBound_3 (fun v => ?_) I
  have hvAux := v.2
  simp only at hvAux
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)
omit [Fact p.Prime] in
/-- 由整数约束推出幂的上界。 -/
private theorem finsuppBound_18 {ι : Type} (I : ProjH fun _ : ι => m + 1) :
    Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) I ≤
      m * Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) I := by
  rw [← finsuppEq_45]
  refine finsuppBound_3 (fun v => ?_) I
  have hvAux := v.2
  simp only at hvAux
  exact Nat.mul_le_mul_right _ (by omega)
/-- 用外延性验证wittVectorEval_3恒等式。 -/
private theorem evalEq_202 {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) :
    wittVectorEval_3 p m x g Q = ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (shift p m x Q) := by
  have key := sfE (K := K) ((ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l))).restrictScalars K) (Pt.map C x + aevalId p _ S) Q
  rw [AlgHom.restrictScalars_apply] at key
  rw [shift, key, wittVectorEval_3]
  refine congrArg (fun f => f Q) (evalId5L (p := p) (dep := fun _ : σ ⊕ ν => m + 1) (K := K)
      (S := psIdl S fun _ : σ ⊕ ν => m + 1) fun l => ?_)
  simp only [Pi.add_apply, Pt.map, map_add]
  congr 1
  · congr 1
    ext n
    simp [WittVector.map_coeff, ev]
  · refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, aevalIdEqZero l i.2]
    exact (depEqCoeff (K := S) (dep := fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)) ⟨(l, i), i.2⟩).symm
/-- 改写后证明系数恒等式。 -/
private theorem aevalEqSupport_3 {V W R : Type} [CommRing R] (f : V → MvPolynomial W R)
    (P : MvPolynomial V R)
    (I : W →₀ ℕ) :
    (aeval f P).coeff I = ∑ I' ∈ P.support,
        P.coeff I' * (aeval f (monomial I' (1 : R))).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = P.coeff I' • monomial I'
      (1 : R) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul]
end Lemmas
section Core
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
/-- 整理多项式得乘积恒等式。 -/
private theorem finsuppEq_93 {V R : Type} [CommSemiring R] (c : R) (f : V → R) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring
omit [Fact p.Prime] [CharP K p] in
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqSupport_3 (η : Pt p (σ ⊕ ν) (psIdl S fun _ : σ ⊕ ν => m + 1))
    (P : psIdl S fun _ : σ ⊕ ν => m + 1)
    (I : ProjH fun _ : σ ⊕ ν => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev K (fun _ : σ ⊕ ν => m + 1) η (monomial I' 1)).coeff I := by
  rw [ev, aevalEqSupport_3]
  refine Finset.sum_congr rfl fun I' _ => ?_
  congr 2
  simp only [ev, aeval_monomial, map_one, one_mul]
/-- 分情形证明系数为零。 -/
private theorem evalEqZero_83 (hSub : PhaseSurjectiveSurjectivePhaseData) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hg : ∀ l, (g l).coeff 0 = 0)
    (I I' : ProjH fun _ : σ ⊕ ν => m + 1) (h : index p m Γ I < index p m Γ I') :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I = 0 := by
  classical
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else ⊤
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp [Φ, ha, show ¬ b < 0 by omega]
  have h1 : (1 : S) ∈ Φ 0 := by simp [Φ]
  have hAddEqBy_25 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    · simp [Φ, ha, hb, show ¬ a + b < 0 by omega]
  have hpos : ∀ {n : ℤ} (y : S), 0 ≤ n → y ∈ Φ n := fun y hn => by simp [Φ, not_lt.2 hn]
  let ω : (inrE fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 hAddEqBy_25
  dsimp only at key
  obtain ⟨haddAux, hmul, hsub⟩ := key
  have hcondImpl : ∀ l, CoeffFinsuppCond_2 p m Φ ω Γ
      (eval₂Hom (WittVector.map C) (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine CoeffFinsuppCond_2.eval₂ (mvPolyWittVector_16 := Γ) hΦ h1 haddAux hmul (g l) (fun l' j hj J => ?_)
        (fun a ha j hj J => ?_)
    · rw [aevalIdEqZero l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with hJA
      · subst hJA
        refine hpos _ (le_of_eq ?_)
        erw [finsuppEq_56]
        simp only [ω]
        push_cast [Nat.cast_sub (show 2 * j ≤ Γ by omega)]
        ring
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with hJA
      · subst hJA
        refine hpos _ ?_
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact (mem_support_iff.mp ha) (hg l)
        have hdegAux : 1 ≤ a.degree := Nat.one_le_iff_ne_zero.mpr
            (by rwa [Ne, Finsupp.degree_eq_zero_iff])
        have hRMemIcc : (Γ : ℤ) ≤ a.degree * Γ := by exact_mod_cast Nat.le_mul_of_pos_left Γ hdegAux
        have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
        rw [map_zero, zero_sub, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (Γ : ℤ)) _ hcondImpl I' I
  have hFinsuppEqIndex : Finsupp.weight ω I = (index p m Γ I : ℤ) := by
    rw [index, finsupp2]
  rw [hFinsuppEqIndex, finsuppEqIndex hΓ I'] at hmem
  simpa [Φ, show (index p m Γ I : ℤ) - index p m Γ I' < 0 by omega] using hmem
/-- 分情形证明属于submodAux_17。 -/
private theorem evalMemFinsupp (spanAux_20 : UniformlyEncardCond.PrimeCharPCond_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {d : ℕ} {η : Type}
    (w : η → WittVector p S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (hgs : ∀ l a, OfEquivEquivCond p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a))
    (I I' : ProjH fun _ : σ ⊕ ν => m + 1) :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I ∈
      submodAux_17 p K (m + 1) w ((d : ℝ) / p ^ m *
        (Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' :
              ℕ)) := by
  classical
  obtain ⟨hmono, h0, hHmono_16, -⟩ := spanAux_20 p K (m + 1) η S w
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : ℝ := (d : ℝ) / p ^ m with hD
  have hD0 : 0 ≤ D := by positivity
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else submodAux_17 p K (m + 1) w (D * n)
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp only [Φ, ha, show ¬ b < 0 by omega, if_false]
      exact hmono (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hD0)
  have h1 : (1 : S) ∈ Φ 0 := by simpa [Φ] using h0
  have hAddEqBy_25 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    simp only [Φ, ha, hb, show ¬ a + b < 0 by omega, if_false]
    refine Submodule.mul_le.mpr fun y hy z hz => ?_
    have := hHmono_16 _ _ y z hy hz
    rwa [← mul_add, ← Int.cast_add] at this
  have hpos : ∀ {n : ℤ} {y : S} {r : ℝ}, y ∈ submodAux_17 p K (m + 1) w r → r ≤ D * n → 0 ≤ n →
      y ∈ Φ n := by
    intro n y r hy hr hn
    simp only [Φ, not_lt.2 hn, if_false]
    exact hmono hr hy
  let ω : (inrE fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 hAddEqBy_25
  dsimp only at key
  obtain ⟨haddAux, hmul, hsub⟩ := key
  have hcondImpl : ∀ l, CoeffFinsuppCond_2 p m Φ ω 0
      (eval₂Hom (WittVector.map C) (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine CoeffFinsuppCond_2.eval₂ (mvPolyWittVector_16 := 1) hΦ h1 haddAux hmul (g l) (fun l' j hj J => ?_)
        (fun a _ j hj J => ?_)
    · rw [aevalIdEqZero l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with hJA
      · subst hJA
        have hargAux : (0 : ℤ) ≤ Finsupp.weight ω (Finsupp.single ⟨(l', j), Nat.lt_succ_of_le hj⟩ 1) -
            (p : ℤ) ^ j * (1 - 2 * j) := by
          erw [finsuppEq_56]
          simp only [ω]
          have := pow_nonneg (Int.natCast_nonneg p) j
          push_cast
          nlinarith
        exact hpos h0 (mul_nonneg hD0 (by exact_mod_cast hargAux)) hargAux
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with hJA
      · subst hJA
        have e1 : (((Finsupp.weight ω (0 : ProjH fun _ : σ ⊕ ν => m + 1) - (p : ℤ) ^ j *
            (0 - (a.degree : ℤ) * 1 - 2 * j) : ℤ)) : ℝ) =
            (p : ℝ) ^ j * (a.degree + 2 * j) := by
          rw [map_zero]
          push_cast
          ring
        have hpj := pow_nonneg hp.le j
        refine hpos (hgs l a j (by omega)) ?_ ?_
        · rw [e1]
          calc ((d * a.degree : ℕ) : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)
              = D * ((p : ℝ) ^ j * a.degree) := by
                rw [hD]
                push_cast
                field_simp
                ring
            _ ≤ D * ((p : ℝ) ^ j * (a.degree + 2 * j)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hpj) hD0
        · have : (0 : ℝ) ≤ (p : ℝ) ^ j * (a.degree + 2 * j) := by positivity
          rw [← e1] at this
          exact_mod_cast this
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (0 : ℤ)) _ hcondImpl I' I
  have hargAux : Finsupp.weight ω I -
      Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
      ((Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
    have e1 : Finsupp.weight ω I =
        ((Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
      rw [finsupp2]
    have e2 : Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
        -2 * ((Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
      rw [finsupp2, ← finsuppEq_93]
      congr 2
      funext v
      push_cast
      ring
    rw [e1, e2]
    push_cast
    ring
  rw [hargAux] at hmem
  dsimp only [Φ] at hmem
  rw [if_neg (not_lt.2 (Int.natCast_nonneg _)), Int.cast_natCast] at hmem
  exact hmem
end Core
end ArithFixedDegreeCond_42
open ArithFixedDegreeCond_42 in
/-- 分情形证明该结论。 -/
theorem hchartCoeff : ArithFixedDegreeCond_42 := by
  intro spanAux_20 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w 𝔅 I hΓ hk _ _ hchart finrankLog_3 hI
  have hg0 : ∀ l, (g l).coeff 0 = 0 := fun l => (hchart l).1
  have hgs : ∀ l a, OfEquivEquivCond p K (m + 1) w (((c + k + 2) ^ 4 * a.degree : ℕ)) ((g l).coeff a) :=
    fun l a => (hchart l).2.1 a
  obtain ⟨hmono, -⟩ := spanAux_20 p K (m + 1) η S w
  rw [evalEq_202, coeffEqSupport_3 (K := K)]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h : index p m Γ I' ≤ index p m Γ I
  · refine Submodule.mul_mem_mul (finrankLog_3 I' (lt_of_le_of_lt h hI))
        (hmono ?_ (evalMemFinsupp spanAux_20 hSub w g hgs I I'))
    have hW := finsuppLeIndex (p := p) hΓ I
    have hW' := finsuppLeIndex (p := p) hΓ I'
    have hlev := finsuppBound_18 (p := p) I'
    have realAux_58 : m * index p m Γ I ≤ m * (θ * p ^ m) := Nat.mul_le_mul_left m hI.le
    have hIndexEqMulLeMulLeft : m * index p m Γ I' ≤ m * index p m Γ I := Nat.mul_le_mul_left m h
    have hA : Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
        (m + 1) * (θ * p ^ m) := by
      have hl2Aux : 2 * Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
          m * index p m Γ I' := by
        calc _ ≤ 2 * (m * Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I') :=
              Nat.mul_le_mul_left 2 hlev
          _ = m * (2 * Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2)
              I') := by ring
          _ ≤ m * index p m Γ I' := Nat.mul_le_mul_left m hW'
      have hWeight := hI.le
      nlinarith
    have hk1Aux : m + 1 ≤ k := by omega
    have hθ : θ ≤ k := by omega
    have hN : (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 6 := by
      have : (m + 1) * θ ≤ (c + k + 2) ^ 2 := by
        calc (m + 1) * θ ≤ k * k := Nat.mul_le_mul hk1Aux hθ
          _ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ = (c + k + 2) ^ 2 := by ring
      calc (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 4 * (c + k + 2) ^ 2 :=
            Nat.mul_le_mul_left _ this
        _ = (c + k + 2) ^ 6 := by ring
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m *
          ((Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : inrE fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) : ℝ)
        ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m * (((m + 1) * (θ * p ^ m) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)
      _ = (((c + k + 2) ^ 4 * ((m + 1) * θ) : ℕ) : ℝ) := by
          push_cast
          field_simp
      _ ≤ (((c + k + 2) ^ 6 : ℕ) : ℝ) := by exact_mod_cast hN
  · rw [evalEqZero_83 hSub hΓ g hg0 I I' (not_le.mp h), mul_zero]
    exact zero_mem _
end Arithmetic.FixedDegree
end
end
