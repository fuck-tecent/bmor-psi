import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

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

/- P.M20409 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomial
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
/-- 分情形证明所需的m存在。 -/
theorem jEqPow {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R]
    [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm
/-- 由2推出乘积的上界。 -/
theorem mulBoundAux_229 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
/-- 由degNonneg推出idlEqP非负。 -/
theorem valNonneg32 (a : ProjH fun _ : ι => n) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a
/-- 整理多项式得幂恒等式。 -/
theorem powEq_333 (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring
/-- 用反证法证明幂至少为一。 -/
theorem oneLePow_15 (hn : 0 < n) {m : ProjH fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
  obtain ⟨v, hvAux⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hvAux)
  have hs : idlEqP p 1 (Finsupp.single v 1 : ProjH fun _ : ι => n) =
      (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [idlEqP, Finsupp.weight_single, natBd]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, mLeAdd, hs, mul_add, powEq_333 hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (valNonneg32 _)
  linarith
/-- 改写后证明idlEqP至少为一。 -/
theorem oneBound_129 [CharP K p] (hn : 0 < n) (Z : psIdl K fun _ : ι => n)
    {J : ProjH fun _ : ι => n}
    (hJA : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ idlEqP p 1 J := by
  rw [pderiv2, map_pow] at h
  obtain ⟨m, rfl⟩ := jEqPow (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact hJA (smul_zero _)
  have e : idlEqP p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
    rw [idlEqP, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact oneLePow_15 hn hm
/-- 由hQ推出smDep的上界。 -/
theorem depBound_9 {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => n) K 1 γ ≤ smDep p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 用归纳法证明属于smDep。 -/
theorem evalMemTotalDegree_2 {σ : Type} (φ : WittVector p K →+* psIdl K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ smDep p (fun _ : ι => n) K 1 0) (x : σ → psIdl K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ smDep p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ smDep p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have hprodA : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ smDep p (fun _ : ι => n) K 1
      (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mulDep (powDep (hx i) (s i)) ih
  refine depBound_9 ?_ (mulDep (hφ (F.coeff s)) (hprodA s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ
/-- 改写后证明属于smDep。 -/
theorem aevalEqMemTotalDegree [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ smDep p
        (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) ∈
      smDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine depIffSupp.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) =
        (aevalId p (fun _ : ι => n) K l).coeff 0 from rfl,
      DepVec.aevalIdL (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [idlEqP, Finsupp.weight_single]
    simp [natBd, DepVec.elimInrDep4]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => n)))) a ∈
      smDep p (fun _ : ι => n) K 1 0 := fun a => by
    refine depIffSupp.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (psIdl K fun _ : ι => n),
        WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff,
          coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [idlEqP]
    · exact absurd rfl hm
  have hF' := evalMemTotalDegree_2 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine depBound_9 ?_ (powDep hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, powEq_333 hn 0, pow_zero, mul_one]
  exact_mod_cast hF
variable [Fintype ι] [DecidableEq ι]
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_2 {N : Submodule K (psIdl K fun _ : ι => n)} {x y : psIdl K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * smDep p (fun _ : ι => n) K 1 γ) (hy : y ∈ smDep p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * smDep p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mulBoundAux_229 le_rfl (Submodule.mul_le.2 fun a ha b hb => mulDep ha hb) h
/-- 由mul_mem_mul推出属于Submodule.span。 -/
theorem mul_mem_span_singleton_mul {s t x : psIdl K fun _ : ι => n}
    {M : Submodule K (psIdl K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h
/-- 由mul_mem_mul推出属于Submodule.span。 -/
theorem yMemSubm_7 {y : psIdl K fun _ : ι => n} {γ : ℝ} (hy : y ∈ smDep p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : psIdl K fun _ : ι => n)} * smDep p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : psIdl K fun _ : ι => n)) hy
  rwa [one_mul] at h
/-- 改写后证明乘积的上界。 -/
theorem submBound_10 {s t : psIdl K fun _ : ι => n} {γ δ : ℝ}
    (ht : t ∈ smDep p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * smDep p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * smDep p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact mulBoundAux_229 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    mulDep ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)
variable {g : psIdl K fun _ : ι => n} {c : ℕ}
/-- 用归纳法证明属于Submodule.span。 -/
theorem powMemSubm_3 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) :
    ∀ (N k : ℕ) (I : ProjH fun _ : ι => n), k ≤ N → idlEqP p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * smDep p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : psIdl K fun _ : ι => n) ∈ smDep p (fun _ : ι => n) K 1 0 := by simpa using powDep hg 0
    exact yMemSubm_7 (depBound_9 (sub_le_self _ (valNonneg32 I)) (depMem I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', mulEqHasAntidiagonal]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, depEqOne, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := mul_mem_span_singleton_mul     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine yMemSubm_7         (depBound_9 ?_ (mulDep hg (depMem I (powDep hg N))))
        have := valNonneg32        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := valNonneg32 (p := p) q.2
        have hk1Aux : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : idlEqP p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := mulMemDep_2 h4 (depMem q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - idlEqP p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact mulBoundAux_229 le_rfl (depBound_9 hle) h5
/-- 由线性关系推出属于Submodule.span。 -/
theorem powMemSubm_10 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) (a e : ℕ) (b : ℝ)
    {A : psIdl K fun _ : ι => n} (hA : A ∈ smDep p (fun _ : ι => n) K 1 b) (I : ProjH fun _ : ι => n)
    (hI : idlEqP p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p (fun _ : ι => n) K 1
        (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (valNonneg32 I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [mulEqHasAntidiagonal]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
  have h0 := valNonneg32 (p := p) q.2
  have hq1Aux : idlEqP p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := powMemSubm_3 hg hD (a + (k + 1)) k q.1 (by omega) hq1Aux
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := mulMemDep_2 (submBound_10 hg h1) (depMem q.2 hA)
  refine mulBoundAux_229 le_rfl (depBound_9 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]
/-- 用归纳法证明属于Submodule.span。 -/
theorem submStrictBound (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J)
    (A : psIdl K fun _ : ι => n) :
    ∀ (e : ℕ) (I : ProjH fun _ : ι => n), idlEqP p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K
          {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} *
        smDep p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact valNonneg32 (p := p) I))
  | succ e ih =>
    intro I hI
    have key := mulEqHasAntidiagonal (p := p) I g A
    have hmem : ((0 : ProjH fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [depEqOne, Module.End.one_apply] at key
    have hrestA := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, hrestA, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩))
            (depBound_9 ?_ (powDep hg e))
      push_cast
      nlinarith
    · obtain ⟨hNeA, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply hNeA
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine mulBoundAux_229 le_rfl (depBound_9 ?_)
          (mulMemDep_2 (mulBoundAux_229 h5 le_rfl h4) (depMem q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]
end
end Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomial
open Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomial APF.PPM.WCP in
/-- 由hn推出该结论。 -/
theorem Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_8 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.RationalPointAux.MvPolyWittVectorCond_2 p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ smDep p (fun _ : ι => n) K 1 c := aevalEqMemTotalDegree hn F hF
  have hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J :=
    fun J hJA h => oneBound_129 hn _ hJA h
  refine ⟨?_, fun a b hA => powMemSubm_10 hg hD a e b hA I hI⟩
  have h := submStrictBound hg hD A e I hI
  rwa [← Nat.cast_mul] at h
end
end
end

/- P.M09182 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section HermiteH
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]
/-- 改写后证明HermiteH。 -/
private lemma HermiteH.mul {a b : ℕ} {P P' : psIdl S fun _ : κ => m + 1} (hP : HermiteH p m a P)
    (hP' : HermiteH p m b P') : HermiteH p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)
/-- 用归纳法证明HermiteH。 -/
private lemma HermiteH.pow {a : ℕ} {P : psIdl S fun _ : κ => m + 1} (hP : HermiteH p m a P) (n : ℕ) :
    HermiteH p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP
end HermiteH
namespace PrimeCharPCond_12
section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]
/-- 逐点定义finsuppWeight_2。 -/
def finsuppWeight_2 (p : ℕ) (m : ℕ) {κ : Type} (a : ProjH fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => depAux_2 p m v.1.2) a
/-- 逐点定义idealAux_9。 -/
def idealAux_9 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (psIdl S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < finsuppWeight_2 p m a})
/-- 由整数约束推出depAux_2为正。 -/
lemma valuePos_35 (v : inrE fun _ : κ => m + 1) : 0 < depAux_2 p m v.1.2 := by
  have hvAux := v.2
  unfold depAux_2
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at hvAux; omega)
/-- 改写后证明finsuppWeight_2为正。 -/
lemma finsuppWeightPos {a : ProjH fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < finsuppWeight_2 p m a := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp ha
  unfold finsuppWeight_2
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • depAux_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hvAux))
  exact Nat.mul_pos (Nat.pos_of_ne_zero hvAux) (valuePos_35 v)
omit [Fact p.Prime] in
/-- 改写后证明属于idealAux_9。 -/
lemma idealIffSupport_2 {w : ℕ} {P : psIdl S fun _ : κ => m + 1} :
    P ∈ idealAux_9 p m κ S w ↔ ∀ a ∈ P.support, w < finsuppWeight_2 p m a := by
  unfold idealAux_9
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold finsuppWeight_2
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _
omit [Fact p.Prime] in
/-- 用反证法证明系数为零。 -/
lemma coeffEqZero_19 {w : ℕ} {P : psIdl S fun _ : κ => m + 1}
    (hP : P ∈ idealAux_9 p m κ S w) {I : ProjH fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (idealIffSupport_2.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)
/-- 改写后证明HermiteH。 -/
lemma mvPolyMemSupportIff {P : psIdl S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    HermiteH p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact finsuppWeightPos this
/-- 由整数约束推出属于idealAux_9。 -/
lemma powMemIdeal_2 {P : psIdl S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ idealAux_9 p m κ S w := by
  rw [idealIffSupport_2]
  intro a ha
  have := (mvPolyMemSupportIff (p := p) (m := m) hP).pow (w + 1) a ha
  unfold finsuppWeight_2
  omega
/-- 用反证法证明系数恒等式。 -/
lemma coeffEqConstantCoeff_6 {w : ℕ} {F : psIdl S fun _ : κ => m + 1} (hF : HermiteH p m w F)
    (c : psIdl S fun _ : κ => m + 1) {I : ProjH fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab hNeA
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact hNeA (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := finsuppWeightPos (p := p) (m := m) hα
      have h3 : finsuppWeight_2 p m I = finsuppWeight_2 p m α + finsuppWeight_2 p m β := by
        rw [← hab]; unfold finsuppWeight_2; rw [map_add]
      unfold finsuppWeight_2 at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h
end Weights
section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]
/-- 改写后证明IsUnit。 -/
lemma isUnitIdeal {w : ℕ} {b : psIdl Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact powMemIdeal_2 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this
/-- 整理多项式得系数恒等式。 -/
lemma constantCoeffEq_4 {w : ℕ} {F G a b : psIdl Ω fun _ : κ => m + 1} (hF : HermiteH p m w F)
    (h : Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : ProjH fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (idealAux_9 p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, hvAux⟩ := (isUnitIdeal (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, hvAux]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeffEqZero_19 (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeffEqZero_19 (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [finsuppWeight_2])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeffEqConstantCoeff_6 hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst
end Cancel
section Witt
variable {p : ℕ} [Fact p.Prime]
/-- 用外延性验证rowAux的等价刻画。 -/
lemma wittVectorIff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    rowAux n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this
omit [Fact p.Prime] in
/-- 逐点验证和式恒等式。 -/
lemma evalId5L {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : Pt p ι S} (h : ∀ l, rowAux (m + 1) (x l) (x' l)) (Q : psIdl K fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)
/-- 改写后证明ev恒等式。 -/
lemma aevalEq_11 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : Pt p ι S) (Q : psIdl K dep) :
    f (ev K dep x Q) = ev K dep (Pt.map f.toRingHom x) Q := by
  unfold ev Pt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1
/-- 以求和定义wittVector_9。 -/
def wittVector_9 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (psIdl S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * aevalId p (fun _ : μ => m + 1) S k
/-- 以求和定义elimInrSuccPos。 -/
def elimInrSuccPos (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    psIdl S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := inrE fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩
/-- 改写后证明constantCoeff为零。 -/
lemma constantCoeffEqZero_2 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (elimInrSuccPos m c) = 0 := by
  unfold elimInrSuccPos
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]
/-- 以求和定义mvPolyAux_174。 -/
def mvPolyAux_174 (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    psIdl S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i
/-- 化简后证明MvPolynomial.map恒等式。 -/
lemma mvPolyEq_149 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (elimInrSuccPos m c) = elimInrSuccPos m (f ∘ c) := by
  simp only [elimInrSuccPos, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)
/-- 化简后证明MvPolynomial.map恒等式。 -/
lemma mvPolyEq_146 (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (mvPolyAux_174 m w t c) = mvPolyAux_174 m w (f t) (f ∘ c) := by
  unfold mvPolyAux_174
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, mvPolyEq_149]
variable (p) in
/-- 逐点定义elimWittVector。 -/
def elimWittVector (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    Pt p (Option ι ⊕ ι) (psIdl S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (wittVector_9 m u (y none))
      fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (mvPolyAux_174 m w (t l) (y (some l)))
/-- 用外延性验证WittVector.map恒等式。 -/
lemma wittEqEval2 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (aevalId p dep S k) = aevalId p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _
/-- 用外延性验证WittVector.map恒等式。 -/
lemma wittVectorEq_77 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (wittVector_9 m a c) = wittVector_9 m (WittVector.map f a) (f ∘ c) := by
  unfold wittVector_9
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, wittEqEval2, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]
/-- 逐点验证Pt.map恒等式。 -/
lemma mvPolyEqWittVector (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    Pt.map (MvPolynomial.map f) (elimWittVector p m w u u' t y) =
      elimWittVector p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [Pt.map, elimWittVector, wittVectorEq_77]; rfl
  · simp [Pt.map, elimWittVector, wittVectorEq_77, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, mvPolyEq_146]
    rfl
/-- 改写后证明rowAux。 -/
lemma wittVector_73 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : rowAux (m + 1) a a') (c : μ → S) : rowAux (m + 1) (wittVector_9 m a c) (wittVector_9 m a' c) := by
  have hC : rowAux (m + 1) (WittVector.map (C : S →+* psIdl S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [wittVectorIff] at hC ⊢
  unfold wittVector_9
  rw [map_add, map_add, hC]
/-- 化简后证明ev恒等式。 -/
lemma evalEqWittVectorEq {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : rowAux (m + 1) u v)
    (hu' : ∀ l, rowAux (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0) (t : ι → S)
    (y : Option ι → μ → S) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (elimWittVector p m w u u' t y) R = ev K _ (elimWittVector p m w v v' t y) R := by
  apply evalId5L
  rintro ((_ | l) | l)
  · exact wittVector_73 m hu _
  · simp only [elimWittVector, Sum.elim_inl, Option.elim, h0]
    exact wittVector_73 m (hu' l) _
  · exact fun _ _ => rfl
/-- 化简后证明系数恒等式。 -/
lemma wittVectorEqCoeff_5 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (wittVector_9 m a c).coeff 0 = C (a.coeff 0) + elimInrSuccPos m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : wittVector_9 m a c = wittVector_9 m a c)
  simp only [wittVector_9, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, aevalId, elimInrSuccPos]
end Witt
end PrimeCharPCond_12
end Arithmetic.V.SubIffFam
end
end
end

/- P.M58875 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
namespace PrimeCharPCond_12
/-- 化简后证明乘积恒等式。 -/
lemma mulEq_163 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : S) (d : μ → S) :
    elimInrSuccPos m (fun a => c * d a) = C c * elimInrSuccPos m d := by
  simp only [elimInrSuccPos, map_mul, Finset.mul_sum, mul_assoc]
/-- 以求和定义mvPolyWittVector_6。 -/
def mvPolyWittVector_6 {p : ℕ} [Fact p.Prime] {ι : Type} {Ω : Type} [CommRing Ω] (u v : WittVector p Ω) (M :
    ℕ) (e : ℤ)
    (l : ι) : MvPolynomial (Option ι) (WittVector p Ω) :=
  X none ^ e.toNat * X (some l) *
    (C v * ∑ i ∈ Finset.range (M + 1), (-(C v * (X none - C u))) ^ i) ^ (-e).toNat
/-- 改写后证明系数恒等式。 -/
lemma powerSeriesEq {p : ℕ} [Fact p.Prime] {σ Ω : Type} [CommRing Ω]
    (sm41 : σ → WittVector p Ω) (P : MvPolynomial σ (WittVector p Ω)) :
    (eval sm41 P).coeff 0 = eval (fun o => (sm41 o).coeff 0) (MvPolynomial.map WittVector.constantCoeff
        P) := by
  rw [eval_map, ← WittVector.constantCoeff_apply, MvPolynomial.eval, coe_eval₂Hom, hom_eval₂]
  rfl
/-- 改写后证明和式为一。 -/
lemma evalEqOne_2 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o : σ) (b : σ → Ω)
    (hb : b o = u₀) :
    eval b (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 1 := by
  simp only [map_sum, map_pow, map_neg, map_mul, map_sub, eval_C, eval_X, hb, sub_self, mul_zero,
    neg_zero]
  rw [Finset.sum_eq_single 0 (fun i _ hi => zero_pow hi) (by simp)]
  simp
/-- 由整数约束推出和式恒等式。 -/
lemma evalEq_153 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ)
    (hM : 1 ≤ M) (o : σ) (b : σ → Ω) (hb : b o = u₀) :
    eval b (pderiv o (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i)) = -v₀ := by
  classical
  simp only [map_sum, Derivation.leibniz_pow, map_neg, Derivation.leibniz, pderiv_C, map_sub,
      pderiv_X,
    Pi.single_eq_same, add_zero, sub_zero, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast,
    eval_C, eval_X, hb, sub_self, mul_zero, neg_zero, map_pow, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · interval_cases i; simp
    · rw [zero_pow (by omega)]; simp
  · intro h; simp at h; omega
/-- 化简后证明和式为零。 -/
lemma pderivEqZero_11 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o o' : σ)
    (h : o' ≠ o) :
    pderiv o' (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 0 := by
  classical
  simp [map_sum, h.symm]
/-- 逐点验证coeff等条件同时成立。 -/
lemma coeffEq_88 (hL : PrimeCharPCond_4) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u v : WittVector p Ω)
    (y : Option ι → μ → Ω) (M : ℕ) (huv : u * v = 1)
    (hM : 1 ≤ M) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    CharZeroIntermediateFieldCond_2 p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0))
      (fun l => eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
        fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v M (e l) l))
            ∧
    ∀ l, constantCoeff ((eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
        fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v M (e l)
            l)).coeff 0) =
      (x l).coeff 0 := by
  have := Fintype.ofFinite ι
  classical
  set sm41 : Option ι → WittVector p Ω := fun o => o.elim u u' with hxb
  set Jb : Option ι → μ → Ω := fun o a => o.elim (y none a) fun l => (u' l).coeff 0 * y (some l) a
      with hJb
  set wittVectorElim : Option ι → WittVector p (psIdl Ω fun _ : μ => m + 1) := fun o => o.elim (wittVector_9 m u (y
      none))
    fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hSpanEqSpanMono
  obtain ⟨h1, h2⟩ := hL p m Ω (Option ι) μ sm41 Jb
  have h1Core : CharZeroIntermediateFieldCond_2 p m sm41 Jb wittVectorElim := by
    convert h1 using 1
    funext o
    rcases o with _ | l <;> rfl
  have hL2 := h2 wittVectorElim h1Core ι fun l => mvPolyWittVector_6 u v M (e l) l
  have hu0 : u.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) huv
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have hxe : ∀ l, eval sm41 (mvPolyWittVector_6 u v M (e l) l) = x l := by
    intro l
    have h3 : eval sm41 (mvPolyWittVector_6 u v M (e l) l) = u ^ (e l).toNat * u' l * v ^ (-e l).toNat := by
      simp only [mvPolyWittVector_6, map_mul, map_pow, eval_X, eval_C]
      rw [evalEqOne_2 u v M none sm41 rfl, mul_one]
      rfl
    rw [h3]
    calc u ^ (e l).toNat * u' l * v ^ (-e l).toNat
        = (x l * u ^ (-e l).toNat) * v ^ (-e l).toNat := by rw [hxu l]
      _ = x l * (u * v) ^ (-e l).toNat := by ring
      _ = x l := by rw [huv, one_pow, mul_one]
  set b0A : Option ι → Ω := fun o => (sm41 o).coeff 0 with hb0Aux
  set sf4 : ι → MvPolynomial (Option ι) Ω := fun l =>
    X none ^ (e l).toNat * X (some l) * (C (v.coeff 0) * ∑ i ∈ Finset.range (M + 1),
      (-(C (v.coeff 0) * (X none - C (u.coeff 0)))) ^ i) ^ (-e l).toNat with hF0
  have hFinrankBoundEqMvPoly : ∀ l, MvPolynomial.map WittVector.constantCoeff (mvPolyWittVector_6 u v M (e l) l) = sf4 l := by
    intro l
    simp [mvPolyWittVector_6, hF0, map_sum, WittVector.constantCoeff_apply]
  have hx0 : ∀ l, (x l).coeff 0 = u.coeff 0 ^ (e l).toNat * (u' l).coeff 0 * v.coeff 0 ^ (-e
      l).toNat := by
    intro l
    rw [← hxe l, powerSeriesEq, hFinrankBoundEqMvPoly, hF0]
    simp only [map_mul, map_pow, eval_X, eval_C]
    rw [evalEqOne_2 (u.coeff 0) (v.coeff 0) M none (fun o => (sm41 o).coeff 0) rfl, mul_one]
    rfl
  refine ⟨?_, fun l => ?_⟩
  · have hJA : (fun i k => ∑ o, (eval sm41 (pderiv o (mvPolyWittVector_6 u v M (e i) i))).coeff 0 * Jb o k) =
        fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0) := by
      funext l a
      simp only [powerSeriesEq, ← pderiv_map, hFinrankBoundEqMvPoly]
      rw [Fintype.sum_option, Finset.sum_eq_single l]
      · have hs := evalEqOne_2 (u.coeff 0) (v.coeff 0) M none (fun o => (sm41 o).coeff 0) rfl
        have hd := evalEq_153 (u.coeff 0) (v.coeff 0) M hM none (fun o => (sm41 o).coeff
            0) rfl
        have hz := pderivEqZero_11 (u.coeff 0) (v.coeff 0) M none (some l) (by simp)
        simp only [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C, hz,
            map_add, map_mul,
          map_pow, smul_eq_mul, nsmul_eq_mul, eval_X, eval_C, map_natCast, hs, hd, smul_zero,
              mul_zero,
          (add_zero), zero_add, mul_one]
        simp only [Pi.single_apply, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, zero_add,
          mul_one, hJb, hxb, Option.elim, hx0, map_one, map_zero]
        have hu : u.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hu0
        have hvAux : v.coeff 0 = (u.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right hu0
        rw [hvAux]
        rcases le_or_gt 0 (e l) with he | he
        · have h1 : (-e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = n := ⟨(e l).toNat, (Int.toNat_of_nonneg he).symm⟩
          rw [h1, hn, Int.toNat_natCast]
          rcases n with _ | n
          · simp
          · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_one, Nat.add_sub_cancel,
              Int.cast_natCast]
            field_simp
            ring
        · have h1 : (e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = -n := ⟨(-e l).toNat, by omega⟩
          rw [h1, hn, neg_neg, Int.toNat_natCast]
          rcases n with _ | n
          · simp at hn; omega
          · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, Nat.add_sub_cancel,
              Int.cast_neg, Int.cast_natCast]
            have hinv := mul_inv_cancel₀ hu
            field_simp
            push_cast
            linear_combination ((u' l).coeff 0 * ((n : Ω) + 1) * (u.coeff 0)⁻¹ ^ n * y none a) *
                hinv
      · intro l' _ hl'
        have hz := pderivEqZero_11 (u.coeff 0) (v.coeff 0) M none (some l') (by simp)
        simp [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hz, hl'.symm]
      · simp
    have hxf : (fun i => eval sm41 (mvPolyWittVector_6 u v M (e i) i)) = x := funext hxe
    rw [hxf, hJA] at hL2
    exact hL2
  · have : ∀ P : MvPolynomial (Option ι) (WittVector p Ω), MvPolynomial.constantCoeff
      (WittVector.constantCoeff
        (eval₂ (WittVector.map C) wittVectorElim P)) = eval b0A (MvPolynomial.map WittVector.constantCoeff P)
            := by
      intro P
      rw [eval_map]
      change (MvPolynomial.constantCoeff.comp WittVector.constantCoeff) (eval₂ _ wittVectorElim P) = _
      rw [hom_eval₂]
      have hb : ∀ o, MvPolynomial.constantCoeff (WittVector.constantCoeff (wittVectorElim o)) = b0A o := by
        intro o
        rcases o with _ | l
        · simp [hSpanEqSpanMono, WittVector.constantCoeff_apply, wittVectorEqCoeff_5, constantCoeffEqZero_2,
            hb0Aux, hxb]
        · simp [hSpanEqSpanMono, WittVector.constantCoeff_apply, wittVectorEqCoeff_5, constantCoeffEqZero_2,
            hb0Aux, hxb]
      congr 1
      · ext c
        simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
      · funext o; exact hb o
    rw [← hxe l, powerSeriesEq, hFinrankBoundEqMvPoly, ← WittVector.constantCoeff_apply, this, hFinrankBoundEqMvPoly]
/-- 组合各分量定义mvPolyAux_97。 -/
def mvPolyAux_97 (p : ℕ) (m : ℕ) (μ Ω : Type) [CommRing Ω] :
    WVD.MulSubgroups (psIdl Ω fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ a ∈ P.support, γ ≤ (finsuppWeight_2 p m a : ℤ)}
      zero_mem' := by simp, add_mem' := by
        classical
        intro P P' hP hP' a ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP a h
        · exact hP' a h
      neg_mem' := by
        intro P hP a ha
        rw [support_neg] at ha
        exact hP a ha }
  one := by
    classical
    intro a ha
    have : a = 0 := by
      by_contra h'
      apply mem_support_iff.mp ha
      rw [coeff_one, ite_eq_right (Ne.symm h')]
    subst this
    simp [finsuppWeight_2]
  mul := by
    classical
    intro x y P P' hP hP' a ha
    obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
    have h3 : finsuppWeight_2 p m (c₁ + c₂) = finsuppWeight_2 p m c₁ + finsuppWeight_2 p m c₂ := by
      unfold finsuppWeight_2; rw [map_add]
    rw [h3]
    push_cast
    exact add_le_add (hP c₁ h₁) (hP' c₂ h₂)
/-- 用反证法证明属于mvPolyAux_97。 -/
lemma mvPolyMembership_26 {p : ℕ} {m : ℕ} {μ Ω : Type} [CommRing Ω] (r : Ω) :
    C r ∈ (mvPolyAux_97 p m μ Ω).F 0 := by
  classical
  intro a ha
  have : a = 0 := by
    by_contra h'
    apply mem_support_iff.mp ha
    rw [coeff_C, ite_eq_right (Ne.symm h')]
  subst this
  simp [finsuppWeight_2]
/-- 由多项式不等式推出属于idealAux_9。 -/
lemma coeffMemIdeal_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (w n : ℕ)
    (hn : w < n) {z : WittVector p (psIdl Ω fun _ : μ => m + 1)} (hz : WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m
        z) :
    ∀ j < m + 1, (z ^ n).coeff j ∈ idealAux_9 p m μ Ω w := by
  intro j hj
  have h := hz.pow n j (Nat.lt_succ_iff.mp hj)
  rw [idealIffSupport_2]
  intro a ha
  have h1 := h a ha
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Nat.Prime.pos Fact.out))
  have h3 : (n : ℤ) * 1 * (p : ℤ) ^ j ≥ (n : ℤ) := by nlinarith
  have : (n : ℤ) ≤ (finsuppWeight_2 p m a : ℤ) := le_trans h3 h1
  omega
/-- 由多项式不等式推出WVD.AnalyticAtH。 -/
lemma mvPolyWittVector_12 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [Fintype μ] [CommRing Ω]
    (a : WittVector p Ω) (c : μ → Ω) :
    WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m (wittVector_9 m a c - WittVector.map C a) := by
  classical
  rw [wittVector_9, add_sub_cancel_left]
  have hC : ∀ r : Ω, C r ∈ (mvPolyAux_97 p m μ Ω).F 0 := mvPolyMembership_26
  have huni : ∀ k : μ, WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m (aevalId p (fun _ : μ => m + 1) Ω k) := by
    intro k j hj a ha
    simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)] at ha
    have ha2Aux : a ∈ ({Finsupp.single _ 1} : Finset _) := support_monomial_subset ha
    rw [Finset.mem_singleton] at ha2Aux
    subst ha2Aux
    unfold finsuppWeight_2 depAux_2
    erw [Finsupp.weight_single]
    simp only [one_mul, smul_eq_mul]
    push_cast
    have : (1 : ℤ) ≤ ((m + 1 - j : ℕ) : ℤ) := by omega
    nlinarith [pow_pos (show (0 : ℤ) < p by exact_mod_cast (Nat.Prime.pos Fact.out)) j]
  refine Finset.sum_induction _ (WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m) (fun _ _ h h' => h.add h') ?_ ?_
  · intro j _ a ha; simp at ha
  · intro k _
    have := (WVD.AnalyticAtH.lamVec (m := m) (p := p) (hC (c k))).mul (huni k)
    simpa using this
/-- 改写后证明WVD.AnalyticAtH。 -/
lemma wittVectorGt_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (v : WittVector p Ω) :
    WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 0 m (WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact mvPolyMembership_26 _
/-- 由整数约束推出rowAux。 -/
lemma wittVectorGtCoeff {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Fintype μ] [Field Ω]
    (e : ι → ℤ) (u' : Pt p ι Ω) (u v : WittVector p Ω) (y : Option ι → μ → Ω) (w : ℕ) (huv : u * v
        = 1)
    (l : ι) :
    rowAux (m + 1) (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
            (eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
              fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v (w + 1)
                  (e l) l) *
              wittVector_9 m u (y none) ^ (-e l).toNat))
      (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
        (wittVector_9 m u (y none) ^ (e l).toNat * wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l)
            a)) := by
  set U := wittVector_9 m u (y none) with hU
  set U' := wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hU'
  set z := WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v * (U - WittVector.map C u) with hz
  set mk := Ideal.Quotient.mk (idealAux_9 p m μ Ω w)
  set φ := (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mk) with hφ
  have hzI : WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m z := by
    have := (wittVectorGt_3 (m := m) (μ := μ) v).mul (mvPolyWittVector_12 (m := m) u (y none))
    simpa using this
  have hz0Aux : φ ((-z) ^ (w + 2)) = 0 := by
    have h1 : rowAux (m + 1) (WittVector.map mk (z ^ (w + 2))) 0 := by
      intro j hj
      rw [WittVector.map_coeff, WittVector.zero_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact coeffMemIdeal_3 w (w + 2) (by omega) hzI j hj
    rw [wittVectorIff, map_zero] at h1
    rw [neg_pow, map_mul, hφ, RingHom.comp_apply, RingHom.comp_apply, h1, mul_zero]
  have hgU : (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) * U = 1 - (-z) ^ (w +
      2) := by
    have h1 : WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v * U = 1 + z := by
      rw [hz, mul_sub, ← map_mul, mul_comm v u, huv, map_one]; ring
    have := mul_neg_geom_sum (-z) (w + 2)
    rw [sub_neg_eq_add] at this
    rw [← this, ← h1]; ring
  have hE : eval₂ (WittVector.map C) (fun o : Option ι => o.elim U fun l => wittVector_9 m (u' l)
      fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v (w + 1) (e l) l) =
      U ^ (e l).toNat * U' * (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) ^ (-e
          l).toNat := by
    simp [mvPolyWittVector_6, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sum, eval₂_neg, eval₂_sub, hz,
        hU']
  rw [wittVectorIff]
  change φ _ = φ _
  rw [hE, mul_assoc, ← mul_pow, hgU, map_mul, map_pow, map_sub, map_one, hz0Aux, sub_zero, one_pow,
      mul_one]
/-- 由ofFinite推出所需的x'存在。 -/
lemma coeffEq_38 (hL : PrimeCharPCond_4) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (w : ℕ) (hu : u.coeff 0 ≠ 0)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    ∃ x' : Pt p ι (psIdl Ω fun _ : μ => m + 1),
      CharZeroIntermediateFieldCond_2 p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0)) x' ∧
      (∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0) ∧
      ∀ l, rowAux (m + 1)
        (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w)) (x' l * wittVector_9 m u (y none) ^ (-e
            l).toNat))
        (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
          (wittVector_9 m u (y none) ^ (e l).toNat * wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l)
              a)) := by
  have := Fintype.ofFinite ι
  obtain ⟨v, huv⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero u hu).exists_right_inv
  obtain ⟨hlinAux, h0⟩ := coeffEq_88 (m := m) hL e x u' u v y (w + 1) huv (Nat.succ_le_succ
      (Nat.zero_le w)) hxu
  exact ⟨_, hlinAux, h0, fun l => wittVectorGtCoeff e u' u v y w huv l⟩
end PrimeCharPCond_12
end Arithmetic.V.SubIffFam
end
end
end

/- P.M75903 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.SubIffFam.PrimeCharPCond_12
/-- 逐点验证系数恒等式。 -/
private lemma coeffEq_81 (hL : PrimeCharPCond_4) (hI : PrimeShiftCond) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : ProjH fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : HermiteH p m (finsuppWeight_2 p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (degNeEval p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (zRange p m (finsuppWeight_2 p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := finsuppWeight_2 p m I with hw
  obtain ⟨x', hlinAux, hx0, hrel⟩ := coeffEq_38 (m := m) hL e x u' u y w hu hxu
  obtain ⟨hAb, nonnegativeLeMax⟩ := hI p m K Ω ι μ Q x _ x' w hA hlinAux
  set mk := Ideal.Quotient.mk (idealAux_9 p m μ Ω w) with hmkCore
  set U := wittVector_9 m u (y none) with hU
  set U' : Pt p ι (psIdl Ω fun _ : μ => m + 1) := fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → psIdl Ω fun _ : μ => m + 1 := fun l => mvPolyAux_174 m w ((t l).coeff 0) (y (some l)) with hT
  have hU0Aux : U.coeff 0 = C (u.coeff 0) + elimInrSuccPos m (y none) := wittVectorEqCoeff_5 m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [hU0Aux, map_add, constantCoeffEqZero_2, constantCoeff_C, add_zero]
  have hIdealEqRingHom : (Ideal.Quotient.mkₐ K (idealAux_9 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((psIdl Ω fun _ : μ => m + 1) ⧸ idealAux_9 p m μ Ω w) (Pt.map mk x') (Pt.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [Pt.map, WittVector.map_coeff]
      exact isUnitIdeal (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact isUnitIdeal (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have hCoeffEq_13 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l))) := by
        rw [hU', wittVectorEqCoeff_5, mulEq_163]; ring
      rw [Pt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, hCoeffEq_13, hT]
      simp only [mvPolyAux_174]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-elimInrSuccPos m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-elimInrSuccPos m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (powMemIdeal_2 (by rw [map_neg, constantCoeffEqZero_2, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [hU0Aux, show y none = fun _ => 0 from funext (hy h)]
        simp [elimInrSuccPos, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, Pt.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (Pt.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← hIdealEqRingHom, ← aevalEq_11]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (Pt.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (aevalEq_11 (Ideal.Quotient.mkₐ K (idealAux_9 p m μ Ω w)) _ R).symm
      rw [hIdealEqRingHom]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, Pt.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := constantCoeffEq_4 hAb hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← nonnegativeLeMax]
  simp only [zRange, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim
/-- 逐点定义finsuppWeight_3。 -/
private def finsuppWeight_3 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => p ^ v.1.2) a
/-- 由x.support构造depAux_53。 -/
private def depAux_53 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (psIdl K dep)
    :=
  {x | ∀ a ∈ x.support, (finsuppWeight_3 p a : ℤ) ≤ γ}
/-- 由整数约束推出属于depAux_53。 -/
private lemma mulMemDep_11 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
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
private lemma depBound_6 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : psIdl K dep} (hx : x ∈ depAux_53 p dep K γ) (h : γ ≤ δ) : x ∈ depAux_53 p dep K δ :=
  fun a ha => (hx a ha).trans h
/-- 改写后证明属于depAux_53。 -/
private lemma depMembership_20 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : inrE dep) :
    X v ∈ depAux_53 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 逐点定义dep4。 -/
private def dep4 (p m : ℕ) (ζ μ K : Type) [Field K] :
    WVD.MulSubgroups (psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ depAux_53 p (fun _ : ζ => m + 1) K (γ + finsuppWeight_3 p b)}, add_mem' := fun {P Q} hP hQ b a ha => by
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
private lemma monotoneDep (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (dep4 p m ζ μ K).F :=
  fun _ _ h _ hP b => depBound_6 (hP b) (by linarith)
/-- 改写后证明属于dep4。 -/
private lemma addMemDep_2 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : psIdl K fun _ : ζ => m + 1}
    (hc : c ∈ depAux_53 p _ K γ) : (C c : psIdl _ fun _ : μ => m + 1) ∈ (dep4 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppWeight_3] using hc a ha
  · simp at ha
/-- 改写后证明属于dep4。 -/
private lemma addMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (v : inrE fun _ : μ => m + 1) :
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
/-- 用归纳法证明WVD.AnalyticAtH。 -/
private lemma sumMembership_30 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, WVD.AnalyticAtH Φ γ m (f i)) :
    WVD.AnalyticAtH Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))
/-- 化简后证明WVD.AnalyticAtH。 -/
private lemma univGt {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) (-1) m (aevalId p (fun _ : μ => m + 1) (psIdl K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : inrE fun _ : μ
      => m + 1)
  simpa using this
/-- 改写后证明WVD.AnalyticAtH。 -/
private lemma depWittVector_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (psIdl K fun _ : ζ => m + 1)) (c : μ → psIdl K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ depAux_53 p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ depAux_53 p _ K 2) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) 1 m (wittVector_9 m a c) := by
  unfold wittVector_9
  refine WVD.AnalyticAtH.add ?_ (sumMembership_30 _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := addMemDep_2 (μ := μ) (ha j hj)
    simpa using this
  · have h := (WVD.AnalyticAtH.lamVec (m := m) (p := p) (addMemDep_2 (μ := μ) (hc k))).mul (univGt (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h
/-- 用归纳法证明属于Φ.F。 -/
private lemma powMembership_4 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx
/-- 化简后证明属于dep4。 -/
private lemma depMembership_26 {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : psIdl K fun _ : ζ => m + 1} {c : μ → psIdl K fun _ : ζ => m + 1} (ht : t ∈ depAux_53 p _ K 1)
    (hc : ∀ k, c k ∈ depAux_53 p _ K 1) : mvPolyAux_174 m w t c ∈ (dep4 p m ζ μ K).F 1 := by
  unfold mvPolyAux_174
  have hL : elimInrSuccPos m c ∈ (dep4 p m ζ μ K).F 0 := by
    unfold elimInrSuccPos
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (dep4 p m ζ μ K).mul (addMemDep_2 (μ := μ) (hc k))
      (addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : inrE fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i ∈ (dep4 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => powMembership_4 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (dep4 p m ζ μ K).mul (addMemDep_2 (μ := μ) ht) hs
/-- 化简后证明属于depAux_53。 -/
private lemma aevalEqMemDep {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aevalId p (fun _ : ζ => m + 1) K v).coeff j ∈ depAux_53 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := depMembership_20 (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h
/-- 化简后证明属于depAux_53。 -/
private lemma aevalEqMemPow {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (aevalId p (fun _ : ζ => m + 1) K v).coeff 0 ∈ depAux_53 p (fun _ : ζ => m + 1) K 1 := by
  simpa using aevalEqMemDep (p := p) (K := K) v 0 (Nat.zero_le m)
/-- 清分母后证明幂恒等式。 -/
private lemma powEqFinsupp {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : ProjH fun _ : ζ => m + 1) :
    idlEqP p 1 a * (p : ℝ) ^ m = finsuppWeight_3 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring
/-- 化简后证明幂恒等式。 -/
private lemma finsuppEqFinsuppWeight {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v : inrE dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppWeight_3 p a : ℤ) := by
  simp only [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]
/-- 由多项式不等式推出univ。 -/
private lemma univAux_13 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : ProjH fun _ : μ => m + 1)
    (hI : idlEqP p 1 I ≤ θ) :
    let univ := aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      smDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := monotoneDep p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := dep4 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with depAux_147
  have hargs : ∀ z, WVD.AnalyticAtH Φ 1 m (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact depWittVector_3 _ _ (fun j hj => aevalEqMemDep _ j hj)
        (fun k => depBound_6 (aevalEqMemPow _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          depAux_53 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := mulMemDep_11
          (aevalEqMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (aevalEqMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact depWittVector_3 _ _ (fun j hj => aevalEqMemDep _ j hj) hc
    · exact WVD.AnalyticAtH.lamVec (depMembership_26 (aevalEqMemPow _) fun k => aevalEqMemPow _)
  have hG : ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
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
  rw [smDep, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := powEqFinsupp (p := p) a
  have h3 := powEqFinsupp (p := p) I
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change idlEqP p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h1Core : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppWeight_3 p I := by exact_mod_cast h1
  have h4 : idlEqP p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI hpmAux.le
  have : idlEqP p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hpmAux
/-- 逐点验证ArithCond_61。 -/
theorem univCoeffEq : ArithCond_61 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, aevalCoeff_5, hR⟩ := hT
  refine ⟨_, univAux_13 k θ R aevalCoeff_5 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = finsuppWeight_2 p m I := hw.symm
  subst hww
  rw [coeffEq_81 hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : psIdl (psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have hmapAux : (MvPolynomial.mapAlgHom (σ := inrE fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, aevalEq_11 (MvPolynomial.mapAlgHom φ), hmapAux, mvPolyEqWittVector]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := inrE fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, rowAux (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [aevalId, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := evalEqWittVectorEq (K := K) m (finsuppWeight_2 p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have ht0Aux : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [ht0Aux, hy0]
end Arithmetic.V.SubIffFam
end
end
end

/- P.M19514 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppEqMul_3 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (analyticAtMatrix p) (Finsupp.equivFunOnFinite.symm a) = p * WVD.ProjH.wt (WVD.wittVector_10 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • analyticAtMatrix p v) (fun _ => zero_smul ℕ _),
      WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, analyticAtMatrix, WVD.wittVector_10, pow_succ]
  ring
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppEqMul_4 (p : ℕ) {s m : ℕ} (i : Fin s)
    (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a) =
        p * WVD.ProjH.wt (WVD.wittVector_8 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • mvPolynomialWittVector_3 p i v)
      (fun _ => zero_smul ℕ _), WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mvPolynomialWittVector_3, WVD.wittVector_8]
  split_ifs <;> ring
/-- 分情形证明和式恒等式。 -/
theorem finsuppEq_50 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞)
    (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    eNNReal_3 p (m := m + 1) x A =
      WVD.eNNRealLeMetric (n := s) (m := m) (x ^ p) (WVD.wittVector_10 p)
          (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold eNNReal_3 WVD.eNNRealLeMetric
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsuppEqMul_3, pow_mul]
  · simp only [h, ↓reduceIte]
/-- 借助单调性证明幂的上界。 -/
theorem finsuppWeight_14 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * eNNReal_3 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      2 * 2 ^ h * eNNReal_3 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [finsuppEq_50, finsuppEq_50, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p)
        (fun a => K < Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p)
          (fun a => 2 * u * p ^ m < a.wt (WVD.wittVector_8 p i)) := by
        gcongr
        refine WVD.CountCore.sumLeSumOfSubsetOfNonnegLogNonnegLe _ _ fun a ha => ?_
        rw [finsuppEqMul_4] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WVD.mat88 hp hz' hh i
/-- 由整数约束推出幂的上界。 -/
theorem finsuppWeight_16 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * eNNReal_3 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with ratFunc_83
  have hz2 : z ^ 2 = x := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := finsuppWeight_14 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := eNNReal_3 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (mvPolynomialWittVector_3 p i) b)
  set Z := eNNReal_3 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hNeA : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hNeA hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring
end Arithmetic.submoduleMatrix.elim2
/-- 由整数约束推出ENNRealENNRealCond_3。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_3 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_3 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic.submoduleMatrix.elim2.finsuppWeight_16 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivial
open MvPolynomial WVD
section Weight
variable {σ R : Type} [CommRing R] (w : σ → ℕ)
/-- 由P.support构造该量。 -/
def addSubgroupMvPolynomial (x : ℤ) : AddSubgroup (MvPolynomial σ R) := {
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}, add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb) }
/-- 由定义得属于P.support。 -/
theorem supportIff_4 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl
/-- 改写后证明属于给定集合。 -/
theorem supportIffCApplyMem (a : R) : C a ∈ addSubgroupMvPolynomial (σ := σ) w 0 := (supportIff_4 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp
/-- 改写后证明属于给定集合。 -/
theorem mvPolyMembership_12 (v : σ) : (X v : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (w v) :=
  (supportIff_4 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 组合各分量定义mvPolyAux_97。 -/
def mvPolyAux_97 : WVD.MulSubgroups (MvPolynomial σ R) where
  F := addSubgroupMvPolynomial w
  one := C_1 (R := R) ▸ supportIffCApplyMem w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)
/-- 由hxy推出Monotone。 -/
theorem monotoneMvPoly_3 : Monotone (mvPolyAux_97 (R := R) w).F := fun _ _ hxy _ hP =>
  (supportIff_4 w).2 fun b hb => ((supportIff_4 w).1 hP b hb).trans hxy
/-- 化简后证明属于PolyH。 -/
theorem iffSupportIffCastLe {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w (N : ℤ) ↔ PolyH w N P := by
  simp only [supportIff_4, PolyH, Nat.cast_le]
/-- 用归纳法证明属于Φ.F。 -/
theorem powMemMul_2 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring
/-- 用归纳法证明属于w'。 -/
theorem prodMemFinsupp {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ addSubgroupMvPolynomial w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ addSubgroupMvPolynomial w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (mvPolyAux_97 w').one
    | insert v t hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.cast_add]
      have h1 := powMemMul_2 (mvPolyAux_97 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (mvPolyAux_97 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support
/-- 改写后证明属于w'。 -/
theorem aevalMembership_5 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ addSubgroupMvPolynomial w x) :
    aeval φ Q ∈ addSubgroupMvPolynomial w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (mvPolyAux_97 w').mul (supportIffCApplyMem w' (Q.coeff b)) (prodMemFinsupp w w' φ hφ b)
  rw [zero_add] at h
  exact monotoneMvPoly_3 w' ((supportIff_4 w).1 hQ b hb) h
end Weight
variable (p : ℕ) [Fact p.Prime]
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEq_13 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A)
    (y : Fin m → A) :
    WittVector.map g (inlE p x₀ y) = inlE p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [inlE]
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs <;> simp
/-- 按条件分段定义wittVector_70。 -/
def wittVector_70 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else inlE p 1 fun j => y (i, j))
/-- 化简后证明WittVector.map恒等式。 -/
theorem wittVectorEq_53 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittVector_70 p y n i₀ i) = wittVector_70 p (fun v => g (y v)) n i₀ i := by
  unfold wittVector_70
  split_ifs <;> simp [wittVectorEq_13]
/-- 用幂运算定义wittVectorToNat。 -/
def wittVectorToNat (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    mvPolyWittVector_2 R s m :=
  (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)
/-- 由定义得aevalInlEq恒等式。 -/
theorem aevalEq_161 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    aevalInlEq p R m e i₀ = aeval (wittVectorToNat p R m e i₀) :=
  rfl
/-- 整理多项式得Coeff3。 -/
theorem mvPolyAux_358 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
            (inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPoly_3 _ (le_of_eq ?_)
          (mvPolyMembership_12 (R := R) (analyticAtMatrix p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [analyticAtMatrix]
      push_cast
      ring
    · exact zero_mem _
/-- 由整数约束推出属于analyticAtMatrix。 -/
theorem coeffMembership_8 {R : Type} [CommRing R] {s m : ℕ} [CharP (mvPolyWittVector_2 R s m) p] (n : ℕ)
    (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      addSubgroupMvPolynomial (analyticAtMatrix p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPoly_3 (R := R) (analyticAtMatrix p (s := s) (m := m))
  have h1 : Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact AnalyticAtH.toR hm AnalyticAtH.ackMem
    · exact mvPolyAux_358 p v.1
  have h : Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) n i₀ v.1) := by
    unfold wittVector_70
    simpa only [add_zero] using Coeff3.mul hm (Coeff3.pow hm (mvPolyAux_358 p i₀) n) h1
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring
variable (K : Type) [Field K] [CharP K p]
/-- 改写后证明PolyH。 -/
theorem subsingletonOrNontrivialAbsurd_3 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : mvPolyWittVector_2 R s m) (N : ℕ) (hQ : PolyH (analyticAtMatrix p) N Q) : PolyH (analyticAtMatrix p) N (aevalInlEq p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (mvPolyWittVector_2 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (mvPolyWittVector_2 R s m)).injective p
    rw [← iffSupportIffCastLe] at hQ ⊢
    rw [aevalEq_161]
    exact aevalMembership_5 _ _ _ (fun v => coeffMembership_8 p _ i₀ v) hQ
/-- 改写后证明属于给定集合。 -/
theorem coeffMemV {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s)
    (Q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (aevalInlEq p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      wittVectorToNat p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
          fun v =>
    RingHom.mem_range.2 ⟨wittVectorToNat p K m e i₀ v, by
      unfold wittVectorToNat
      rw [← WittVector.map_coeff, wittVectorEq_53]
      simp [map_X]⟩
  rw [aevalEq_161, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hprodA : (c.prod fun v k => wittVectorToNat p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, wittVectorToNat p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hprodA
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)
/-- 逐点验证eval₂恒等式。 -/
theorem evalEq_264 {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : mvPolyWittVector_2 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (aevalInlEq p R m e i₀ Q) =
      eval₂ f (fun v => (wittVector_70 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (mvPolyWittVector_2 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (aevalInlEq p R m e i₀ Q) = _
  rw [aevalEq_161, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, wittVectorToNat]
  rw [← WittVector.map_coeff, wittVectorEq_53]
  simp
end Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivial
open Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivial in
/-- 由i₀推出SubmCoeffCond。 -/
theorem Arithmetic.submoduleMatrix.elim2.coordBlowupSubst : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.SubmCoeffCond p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => subsingletonOrNontrivialAbsurd_3 p K e i₀ Q N hN, fun V hV b => coeffMemV p K e i₀ Q V hV b,
    fun A _ f v' => evalEq_264 p e i₀ Q f v'⟩
end
end
end

/- P.M96972 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreCondCond.SubmCoeffCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivial
section Universal
variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}
/-- 逐点定义wittVectorMvPoly_13。 -/
def wittVectorMvPoly_13 (i : Fin s) : WittVector p (MvPolynomial (jacAux s m) L) :=
  inlE p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))
/-- 逐点定义wittVectorMvPoly_12。 -/
def wittVectorMvPoly_12 : WittVector p (MvPolynomial (jacAux s m) L) :=
  inlE p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))
/-- 按条件分段定义mvPolyWittVector_6。 -/
def mvPolyWittVector_6 (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (jacAux s m) L :=
  if v.1 = i₀ then (wittVectorMvPoly_12 p L * wittVectorMvPoly_13 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (wittVectorMvPoly_13 p L v.1 * (wittVectorMvPoly_13 p L i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1)
end Universal
section Weights
variable {σ R : Type} [CommRing R]
/-- 由MvPolynomial构造mvPolyAux_502。 -/
def mvPolyAux_502 (w : σ → ℕ) : WVD.MulSubgroups (MvPolynomial σ R) where
  F r := addSubgroupMvPolynomial w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (2 * 0)
    rw [mul_zero]
    exact (mvPolyAux_97 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ addSubgroupMvPolynomial w (2 * (x + y))
    rw [mul_add]
    exact (mvPolyAux_97 (R := R) w).mul ha hb
/-- 由定义得属于mvPolyAux_502。 -/
theorem pMemMvPoly_2 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvPolyAux_502 (R := R) w).F r ↔ P ∈ addSubgroupMvPolynomial w (2 * r) := Iff.rfl
/-- 由整数约束推出Monotone。 -/
theorem monotoneMvPoly_7 (w : σ → ℕ) : Monotone (mvPolyAux_502 (R := R) w).F := fun _ _ h =>
  monotoneMvPoly_3 (R := R) w (by omega)
variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}
/-- 由多项式不等式推出Coeff3。 -/
theorem mvPolyAux_656 (i : Fin s) :
    Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPoly_13 p L i) := by
  intro j hj
  rw [pMemMvPoly_2]
  rcases j with _ | j
  · simp only [wittVectorMvPoly_13, inlE, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one,
        mul_zero]
    exact (mvPolyAux_97 (R := L) _).one
  · simp only [wittVectorMvPoly_13, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPoly_3 _ ?_ ((mvPolyAux_97 _).mul
      (powMemMul_2 (mvPolyAux_97 _) (mvPolyMembership_12 _ (Sum.inr i)) _) (mvPolyMembership_12 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [smoothTransitionLog, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]
/-- 由整数约束推出AnalyticAtH。 -/
theorem mvPolyAux_629 : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 m (wittVectorMvPoly_12 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [wittVectorMvPoly_12, inlE, WittVector.coeff_mk]
    refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 _ _)
    simp [smoothTransitionLog]
  · simp only [wittVectorMvPoly_12, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 _ _)
    simp [smoothTransitionLog]
/-- 由多项式不等式推出属于smoothTransitionLog。 -/
theorem etaleLamMembership [CharP (MvPolynomial (jacAux s m) L) p] (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ)
    (v : Fin s × Fin m) :
    mvPolyWittVector_6 p L i₀ e' etaleLam v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) := by
  have hm2Aux := monotoneMvPoly_7 (R := L) (smoothTransitionLog p (s := s) (m := m))
  have hε : Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPoly_13 p L i₀ ^ e') :=
    Coeff3.pow hm2Aux (mvPolyAux_656 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hvAux : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold mvPolyWittVector_6
  split_ifs with h
  · have hIccEqNNReal : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m)))
        ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (wittVectorMvPoly_13 p L i₀ ^ e') := by
      intro j hj
      have h1 := Coeff3.toI hm2Aux (fun j' hj' => hε j' (hj'.trans hk) :
        Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [pMemMvPoly_2] at h1
      refine monotoneMvPoly_3 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1)
        (wittVectorMvPoly_12 p L) :=
      fun j hj => mvPolyAux_629 p L j (hj.trans hk)
    refine monotoneMvPoly_3 _ ?_ (AnalyticAtH.mul hu hIccEqNNReal ((v.2 : ℕ) + 1) le_rfl)
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvAux hq]
  · have h1 := Coeff3.mul hm2Aux (mvPolyAux_656 p L v.1) (Coeff3.pow hm2Aux hε (p ^ m - etaleLam v.1))
        ((v.2 : ℕ) + 1) hk
    rw [pMemMvPoly_2] at h1
    refine monotoneMvPoly_3 _ ?_ h1
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvAux hq]
end Weights
section Lemmas
variable (p : ℕ) [Fact p.Prime]
/-- 整理多项式得所需的e'存在。 -/
theorem toNatEqPow (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpmAux.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]
/-- 化简后证明Finsupp.weight的上界。 -/
theorem finsuppBound_14 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _
/-- 整理多项式得乘积恒等式。 -/
theorem finsuppEq_65 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * analyticAtMatrix p v) b = 3 * Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 由supportIff_4推出属于给定集合。 -/
theorem supportIffSupportMapSubsetMem {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ addSubgroupMvPolynomial w x) : map g P ∈ addSubgroupMvPolynomial w x :=
  (supportIff_4 w).2 fun b hb => (supportIff_4 w).1 h b (support_map_subset g P hb)
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEq_178 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this
/-- 用外延性验证和式恒等式。 -/
theorem wittVectorEq_99 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (inlE p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [inlE, h0]
  · simp only [inlE, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]
end Lemmas
end Arithmetic.submoduleMatrix.SubgroupCoreCondCond.SubmCoeffCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivial Arithmetic.submoduleMatrix.SubgroupCoreCondCond.SubmCoeffCond_2 in
/-- 分情形证明该结论。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeCharP_6 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreCondCond.ArithSubmMatrixCond_9 p K := by
  intro p _ K _ _
  unfold Arithmetic.submoduleMatrix.SubgroupCoreCondCond.ArithSubmMatrixCond_9 Arithmetic.submoduleMatrix.SubgroupCoreCondCond.SubmCoeffCond_2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond.SubalgebraEndMvPolyCond
  intro wittVector_115 hconstAux R _ _ s m W V q hqV hqW e i₀ N he hNatDegreeBound
  obtain ⟨hc1, hc2Core, hc3⟩ := Arithmetic.submoduleMatrix.elim2.coordBlowupSubst p K s m R e i₀ q
  have hPolyCondEq : PolyH (analyticAtMatrix p) W (aevalInlEq p R m e i₀ q) := hc1 W hqW
  have hMinEq_7 : PolyH (mvPolynomialWittVector_3 p i₀) (min N W) (aevalInlEq p R m e i₀ q) := fun b hb =>
    le_min (hNatDegreeBound b hb) ((finsuppBound_14 p i₀ b).trans (hPolyCondEq b hb))
  obtain ⟨etaleLam, het⟩ : ∃ etaleLam : Fin s → ℕ, ∀ i, etaleLam i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', heAux⟩ := toNatEqPow p m (e i₀) he
  rw [← het] at heAux
  haveI : CharP (MvPolynomial (jacAux s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (jacAux s m) R,
      ∀ v, G v = map (algebraMap K R) (mvPolyWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (aevalInlEq p R m e i₀ q).support, C ((aevalInlEq p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have htermA : C ((aevalInlEq p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((aevalInlEq p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
            ∏ v ∈ b.support, mvPolyWittVector_6 p K i₀ e' etaleLam v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [htermA, coeff_C_mul, coeff_map, mul_comm ((aevalInlEq p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (hc2Core V hqV b)
  · rw [← iffSupportIffCastLe]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have monicAux_33 : ∀ v, G v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) :=
        fun v => by
      rw [hG]
      exact supportIffSupportMapSubsetMem (algebraMap K R) _ (etaleLamMembership p K i₀ e' etaleLam v)
    have hprodA := prodMemFinsupp (fun v => 3 * analyticAtMatrix p v) (smoothTransitionLog p (s := s) (m := m)) G monicAux_33 b
    have hX := powMemMul_2 (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
      (mvPolyMembership_12 (R := R) (smoothTransitionLog p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b)
    have h := (mvPolyAux_97 (R := R) _).mul ((mvPolyAux_97 (R := R) _).mul
      (supportIffCApplyMem (smoothTransitionLog p (s := s) (m := m)) ((aevalInlEq p R m e i₀ q).coeff b)) hX) hprodA
    refine monotoneMvPoly_3 _ ?_ h
    have h2 := hPolyCondEq b hb
    have h3 : min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : smoothTransitionLog p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [smoothTransitionLog]
    rw [finsuppEq_65 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have ht1Aux : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, etaleLam i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hpmAux
      have h2 := Int.emod_nonneg (e i) hpmAux.ne'
      have h3 : ((etaleLam i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (jacAux s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (elimCoeff p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have hn0Aux : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, wittEqCoeff, pow_zero, pow_one, ht1Aux]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [ToIZero.coeff24, hn0Aux, one_pow]
    have hU0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [wittEqCoeff, pow_zero, pow_one, mul_comm, ha]
    have hz0Aux : elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [elimCoeff]
    have hTuCore : WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPoly_12 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [wittVectorMvPoly_12, wittVectorEq_13]
      refine wittVectorEq_99 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [elimCoeff]
      · rw [hφ]; simp [elimCoeff]
    have hTn : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPoly_13 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [wittVectorMvPoly_13, wittVectorEq_13]
      refine wittVectorEq_99 p _ _ (n i) ?_ fun j => ?_
      · rw [hn0Aux, map_one]
      · rw [hn, wittEqCoeff, hφ]; simp [elimCoeff]
    have hEtaleLamEq : ∀ v : Fin s × Fin m, φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold mvPolyWittVector_6
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeffEq_178 p ?_ hk
        simp only [map_mul, map_pow, hTuCore, hTn]
      · rw [← WittVector.map_coeff]
        refine coeffEq_178 p ?_ hk
        simp only [map_mul, map_pow, hTn]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (mvPolyWittVector_6 p K i₀ e' etaleLam v)
        else φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
    have hEq36 : ∀ v, eval₂ f.toRingHom (elimCoeff p u u' t) (G v) = φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) :=
        fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have polynomialEval_19 : ∀ v, elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ mvPolynomialWittVector_3 p i₀ v * y v =
        eval₂ f.toRingHom (elimCoeff p u u' t) (G v) := fun v => by
      rw [hEq36, hz0Aux, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, mvPolynomialWittVector_3, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, mvPolynomialWittVector_3, if_neg h, pow_zero, one_mul]
    have hH := hconstAux R A (Fin s × Fin m) (jacAux s m) f.toRingHom (mvPolynomialWittVector_3 p i₀) (min N W)
      (aevalInlEq p R m e i₀ q) y G (elimCoeff p u u' t) (Sum.inl (none, 0)) hMinEq_7 polynomialEval_19
    rw [hz0Aux] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c)
        (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine wittVectorEq_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hU0Aux, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, hEtaleLamEq, if_pos rfl, mul_assoc, wittEqCoeff]
    have hFilterEq : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - etaleLam i')) := fun i' hi' => by
      refine wittVectorEq_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hn0Aux, ToIZero.coeff24, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', hEtaleLamEq, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i *
          (if i = i₀ then 1 else inlE p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * etaleLam i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul,
                  map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [ToIZero.wittVec9 (hn0Aux i₀) (e' * etaleLam i₀), heAux,
                  ← ToIZero.wittVec9 (hn0Aux i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = etaleLam i + (p ^ m - etaleLam i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1)
              ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i * inlE p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ etaleLam i *
                (n i * (n i₀ ^ e') ^ (p ^ m - etaleLam i))) := by
              simp only [map_mul, map_pow, hV0, hFilterEq i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i *
                (n i₀ ^ e') ^ (etaleLam i + (p ^ m - etaleLam i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1))
                  ((WittVector.teichmuller p a * u) ^ etaleLam i * n i),
                wittEqOne hε0, mul_one]
    have hN := wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [wittEqCoeff, WittVector.mul_coeff_zero, wittEqCoeff, ToIZero.coeff24,
          hU0Aux] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * ht1Aux i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [wittEqCoeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ etaleLam i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeffEq_178 p hT hk).symm
end
end
end

/- P.M25230 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreCondCond.HqSubsingletonOrNontrivial
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivial
variable (p : ℕ) [Fact p.Prime]
/-- 取arithSubmMatrix_58为Option (Fin s) × Fin m。 -/
abbrev arithSubmMatrix_58 (s m : ℕ) := Option (Fin s) × Fin m
/-- 用幂运算定义arithSubmMatrix_60。 -/
def arithSubmMatrix_60 {s m : ℕ} (v : arithSubmMatrix_58 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)
/-- 取arithSubmMatrix_52为p ^ ((v.2 : ℕ) + 1)。 -/
def arithSubmMatrix_52 {s m : ℕ} (v : arithSubmMatrix_58 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)
/-- 逐点定义wittVector_95。 -/
def wittVector_95 {A : Type} [CommRing A] {s m : ℕ} (y : arithSubmMatrix_58 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (none, j)) ^ n * inlE p 1 (fun j => y (some i, j))
/-- 用幂运算定义mvPolyAux_628。 -/
def mvPolyAux_628 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (arithSubmMatrix_58 s m) R :=
  (wittVector_95 p (X : arithSubmMatrix_58 s m → MvPolynomial (arithSubmMatrix_58 s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)
/-- 定义mvPolyAux_601的取值规则。 -/
def mvPolyAux_601 (R : Type) [CommRing R] {s m : ℕ} : arithSubmMatrix_58 s m → MvPolynomial (jacAux s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))
/-- 定义coeffAux_25的取值规则。 -/
def coeffAux_25 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : arithSubmMatrix_58 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)
/-- 以求和定义mvPolyAux_430。 -/
def mvPolyAux_430 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) :
    MvPolynomial (jacAux s m) R :=
  ∑ b ∈ (aeval (mvPolyAux_628 p R e) q).support, C ((aeval (mvPolyAux_628 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (arithSubmMatrix_52 p) b) * ∏ v ∈ b.support,
        mvPolyAux_601 p R v ^ b v
/-- 化简后证明系数恒等式。 -/
theorem inlEqEq_6 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (inlE p x₀ y).coeff 0 = x₀ := by
  simp [inlE]
/-- 化简后证明系数恒等式。 -/
theorem inlEqEq_4 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (inlE p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [inlE, h]
/-- 用归纳法证明系数恒等式。 -/
theorem coeffEq_4 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 化简后证明WittVector.map恒等式。 -/
theorem wittVectorEq_110 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : arithSubmMatrix_58 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (wittVector_95 p y n i) =
        wittVector_95 p (fun v => g (y v)) n i := by
  simp [wittVector_95, wittVectorEq_13]
/-- 整理多项式得Coeff3。 -/
theorem mvPolyAux_650 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    Coeff3 (mvPolyAux_97 (R := R) (arithSubmMatrix_60 p (s := s) (m := m))) 0 m
      (inlE p (A := MvPolynomial (arithSubmMatrix_58 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (mvPolyAux_97 (R := R) (arithSubmMatrix_60 p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPoly_3 _ (le_of_eq ?_)
          (mvPolyMembership_12 (R := R) (arithSubmMatrix_60 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [arithSubmMatrix_60]
      push_cast
      ring
    · exact zero_mem _
/-- 由整数约束推出属于arithSubmMatrix_60。 -/
theorem mvPolyMembership_47 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (arithSubmMatrix_58 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : mvPolyAux_628 p R e v ∈ addSubgroupMvPolynomial (arithSubmMatrix_60 p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPoly_3 (R := R) (arithSubmMatrix_60 p (s := s) (m := m))
  have h : Coeff3 (mvPolyAux_97 (R := R) (arithSubmMatrix_60 p (s := s) (m := m))) 0 m
      (wittVector_95 p (X : arithSubmMatrix_58 s m → MvPolynomial (arithSubmMatrix_58 s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold wittVector_95
    simpa only [add_zero] using
      Coeff3.mul hm (Coeff3.pow hm (mvPolyAux_650 p none) _) (mvPolyAux_650 p (some v.1))
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring
/-- 改写后证明PolyH。 -/
theorem aevalMvPoly_13 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) (hq : PolyH (analyticAtMatrix p) W q) :
        PolyH (arithSubmMatrix_60 p) W (aeval (mvPolyAux_628 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (arithSubmMatrix_58 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (arithSubmMatrix_58 s m) R)).injective p
    rw [← iffSupportIffCastLe] at hq ⊢
    exact aevalMembership_5 _ _ _ (fun v => mvPolyMembership_47 p e v) hq
/-- 化简后证明Finsupp.weight的上界。 -/
theorem finsuppBound_20 {s m : ℕ} (b : arithSubmMatrix_58 s m →₀ ℕ) :
    Finsupp.weight (arithSubmMatrix_52 p) b ≤ Finsupp.weight (arithSubmMatrix_60 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, arithSubmMatrix_52, arithSubmMatrix_60]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
/-- 改写后证明属于给定集合。 -/
theorem algebraMapRange {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr
/-- 改写后证明属于给定集合。 -/
theorem aevalMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : arithSubmMatrix_58 s m →₀ ℕ) :
    (aeval (mvPolyAux_628 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvPolyAux_628 p R e v ∈ (MvPolynomial.map (σ := arithSubmMatrix_58 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨mvPolyAux_628 p K e v, by
      unfold mvPolyAux_628
      rw [← WittVector.map_coeff, wittVectorEq_110]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : (c.prod fun v k => mvPolyAux_628 p R e v ^ k) ∈
      (MvPolynomial.map (σ := arithSubmMatrix_58 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, mvPolyAux_628 p R e v ^ c v) ∈ _)
  exact algebraMapRange V (hq c) hprodA b
/-- 整理多项式得属于smoothTransitionLog。 -/
theorem mvPolyMemMul {R : Type} [CommRing R] {s m : ℕ} (v : arithSubmMatrix_58 s m) :
    mvPolyAux_601 p R v ∈ addSubgroupMvPolynomial (smoothTransitionLog p) ((2 * arithSubmMatrix_52 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine monotoneMvPoly_3 _ (Nat.cast_le.2 ?_)
        (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, j.succ)))
    simp only [smoothTransitionLog, arithSubmMatrix_52, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m))).mul
      (powMemMul_2 (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
        (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (some i, j.succ)))
    refine monotoneMvPoly_3 _ (le_of_eq ?_) h
    simp only [smoothTransitionLog, arithSubmMatrix_52, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring
/-- 由线性关系推出PolyH。 -/
theorem mvPolyAux_408 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) (hq : PolyH (analyticAtMatrix p) W q) :
        PolyH (smoothTransitionLog p) (2 * W) (mvPolyAux_430 p R W e q) := by
  classical
  have hq'' := aevalMvPoly_13 p K e q hq
  rw [← iffSupportIffCastLe]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (arithSubmMatrix_52 p) b ≤ W := (finsuppBound_20 p b).trans (hq'' b hb)
  have hG := prodMemFinsupp (fun v => 2 * arithSubmMatrix_52 p v) (smoothTransitionLog p) (mvPolyAux_601 p R)
      (mvPolyMemMul p) b
  rw [Finsupp.prod] at hG
  have h := (mvPolyAux_97 (smoothTransitionLog p)).mul ((mvPolyAux_97 (smoothTransitionLog p)).mul
    (supportIffCApplyMem (smoothTransitionLog p) ((aeval (mvPolyAux_628 p R e) q).coeff b))
    (powMemMul_2 (mvPolyAux_97 (smoothTransitionLog p))
        (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, 0) : jacAux s m))
      (W - Finsupp.weight (arithSubmMatrix_52 p) b))) hG
  refine monotoneMvPoly_3 (smoothTransitionLog p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * arithSubmMatrix_52 p v) b = 2 * Finsupp.weight (arithSubmMatrix_52 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : smoothTransitionLog p (Sum.inl (none, 0) : jacAux s m) = 1 := by simp [smoothTransitionLog]
  have hFinsuppEqCastLe : (Finsupp.weight (arithSubmMatrix_52 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith
/-- 改写后证明属于给定集合。 -/
theorem mvPolyMemV_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : jacAux s m →₀ ℕ) :
    (mvPolyAux_430 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : jacAux s m,
      (X v : MvPolynomial (jacAux s m) R) ∈
          (MvPolynomial.map (σ := jacAux s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : arithSubmMatrix_58 s m,
      mvPolyAux_601 p R v ∈ (MvPolynomial.map (σ := jacAux s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [mvPolyAux_601]
      exact hX _
    · simp only [mvPolyAux_601]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvPolyAux_430, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact algebraMapRange V (aevalMemV p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a
/-- 逐点验证求值恒等式。 -/
theorem evalEq_261 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m)
    (f : R →+* A) (y : arithSubmMatrix_58 s m → A) :
    eval₂ f y (aeval (mvPolyAux_628 p R e) q) =
      eval₂ f (fun v => (wittVector_95 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (arithSubmMatrix_58 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (mvPolyAux_628 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvPolyAux_628]
  rw [← WittVector.map_coeff, wittVectorEq_110]
  simp
/-- 改写后证明幂恒等式。 -/
theorem powEqMul_39 {A : Type} [CommRing A] {x₀ x' u₀ wittVector_125 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * wittVector_125 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * wittVector_125) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux
/-- 由整数约束推出系数恒等式。 -/
theorem wittVectorCoeff_4 {A : Type} [CommRing A] [CharP A p] (wittVector_115 : CharPWittVectorCond_2 p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittVector_95 p (coeffAux_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (inlE p 1 fun j =>
      coeffAux_25 p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [inlEqEq_6, pow_zero, pow_one]
      linear_combination -ha
    · rw [inlEqEq_4 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (inlE p 1 fun j => coeffAux_25 p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [inlEqEq_6, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [inlEqEq_4 p _ _ (by omega : j < m)]
      rfl
  have htrAux : WittVector.truncate (m + 1)
      (wittVector_95 p (coeffAux_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittVector_95, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffEq_4, coeffEq_4] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      powEqMul_39 (hx i) ha (ht i) h0
  rw [WVD.wittIffCoeff.1 htrAux n hn, ← hc,
      ← wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WVD.wittEqCoeff]
/-- 改写后证明系数恒等式。 -/
theorem inlCoeff_4 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : arithSubmMatrix_58 s m) :
    elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ arithSubmMatrix_52 p v * coeffAux_25 p u u' a
        (fun i => t i * a) v =
      eval₂ f (elimCoeff p u u' t) (mvPolyAux_601 p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolyAux_601, coeffAux_25, arithSubmMatrix_52, eval₂_X, elimCoeff, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolyAux_601, coeffAux_25, arithSubmMatrix_52, eval₂_mul, eval₂_pow, eval₂_X, elimCoeff, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h
end Arithmetic.submoduleMatrix.SubgroupCoreCondCond.HqSubsingletonOrNontrivial
open MvPolynomial Arithmetic.submoduleMatrix.SubgroupCoreCondCond.HqSubsingletonOrNontrivial in
/-- 逐点验证该结论。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeCharP_4 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreCondCond.ArithSubmMatrixCond_7 p K := by
  intro p _ K _ _ wittVector_115 familyAux_3 R _ _ s m W V q hV hW e
  unfold Arithmetic.submoduleMatrix.SubgroupCoreCondCond.SubalgebraEndMvPolyCond
  refine ⟨mvPolyAux_430 p R W e q, mvPolyMemV_2 p e q V hV, mvPolyAux_408 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : Arithmetic.submoduleMatrix.SubgroupCoreCondCond.elimCoeff p u u' t (Sum.inl (none, 0) : Arithmetic.submoduleMatrix.SubgroupCoreCondCond.jacAux s m) =
      u.coeff 0 := by
    simp [Arithmetic.submoduleMatrix.SubgroupCoreCondCond.elimCoeff]
  have key := familyAux_3 R A (arithSubmMatrix_58 s m) (Arithmetic.submoduleMatrix.SubgroupCoreCondCond.jacAux s m) f.toRingHom (arithSubmMatrix_52 p) W
    (aeval (mvPolyAux_628 p R e) q) (coeffAux_25 p u u' a fun i => t i * a) (mvPolyAux_601 p R)
        (Arithmetic.submoduleMatrix.SubgroupCoreCondCond.elimCoeff p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (finsuppBound_20 p b).trans (aevalMvPoly_13 p K e q hW b hb))
    (inlCoeff_4 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [mvPolyAux_430]
  refine Eq.trans ?_ key
  rw [evalEq_261]
  congr 2
  funext v
  rw [wittVectorCoeff_4 p wittVector_115 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
end
end
end
