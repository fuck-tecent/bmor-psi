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

/-! 验证截断后的坐标映射及其单射性，并比较相应的基数。 -/

/- P.M22837 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
section Truncated
variable {R : Type} [CommRing R]
/-- 汇集one、add等数据。 -/
private structure HindepCond (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)
variable {P : R → Prop} {h : R}
/-- 化简后证明该结论。 -/
private lemma HindepCond.aevalIff (hP : HindepCond P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)
/-- 改写后证明该结论。 -/
private lemma HindepCond.midFldGt (hP : HindepCond P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)
/-- 改写后证明该结论。 -/
private lemma HindepCond.natAbsMvP (hP : HindepCond P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.aevalIff
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.midFldGt hi hP.one
/-- 验证pow_zero。 -/
private lemma HindepCond.pow (hP : HindepCond P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha
/-- 整理多项式得所需的q'存在。 -/
private lemma HindepCond.powEq_223 (hP : HindepCond P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.aevalIff, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.powEq_223 hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.natAbsMvP a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.natAbsMvP _))
        (hP.mul _ _ (hP.mul _ _ (hP.natAbsMvP _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring
/-- 整理多项式得所需的g存在。 -/
private lemma HindepCond.rangeEqPow_5 (hP : HindepCond P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.aevalIff, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.rangeEqPow_5 hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring
/-- 由整数约束推出所需的c存在。 -/
private lemma HindepCond.toNatEqPow_4 (hP : HindepCond P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, hDLeG⟩ := hP.rangeEqPow_5 hh k
  rw [hDLeG]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.powEq_223 hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.powEq_223 hh 1 hP.aevalIff (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring
end Truncated
section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 要求属于Finsupp.weight。 -/
private def IsLocalIdeal (Φ : ℤ → Submodule K S) (ω : (inrE fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
variable {Φ : ℤ → Submodule K S} {ω : (inrE fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
/-- 化简后证明IsLocalIdeal。 -/
private lemma wittVectorGtAdd_2 (γ : ℤ) : IsLocalIdeal (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]
omit [Fact p.Prime] in
/-- 由线性关系推出IsLocalIdeal。 -/
private lemma IsLocalIdeal.mono (hΦ : Monotone Φ) (ha : IsLocalIdeal Φ ω γ a) (h : γ' ≤ γ) :
    IsLocalIdeal Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private lemma aevalIdEqZero {o : κ} {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : inrE fun _ : κ => m + 1) := by
  simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明IsLocalIdeal。 -/
private lemma aevalEqGtAdd (honeA : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : IsLocalIdeal Φ ω γ (aevalId p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [aevalIdEqZero hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : inrE fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using honeA
  · exact zero_mem _
/-- 改写后证明IsLocalIdeal。 -/
private lemma wittVectorGtAdd {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    IsLocalIdeal Φ ω γ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _
/-- 改写后证明HindepCond。 -/
private lemma eqZeroOrPosWittVector (hΦ : Monotone Φ) (honeA : (1 : S) ∈ Φ 0)
    (haddAux : ∀ γ (a b : WittVector p (psIdl S fun _ : κ => m + 1)), IsLocalIdeal Φ ω γ a → IsLocalIdeal Φ ω γ b →
      IsLocalIdeal Φ ω γ (a + b) ∧ IsLocalIdeal Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (psIdl S fun _ : κ => m + 1)), IsLocalIdeal Φ ω γ a →
      IsLocalIdeal Φ ω γ' b → IsLocalIdeal Φ ω (γ + γ') (a * b)) :
    HindepCond (IsLocalIdeal (p := p) Φ ω 0) where
  one := by
    have h := wittVectorGtAdd (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using honeA
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (haddAux 0 a b ha hb).1
  neg := fun a ha => (haddAux 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h
omit [Fact p.Prime] in
/-- 由整数约束推出index恒等式。 -/
private lemma finsuppEqIndex {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : ProjH fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : inrE (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring
end Graded
section ArithCardCondCarrier
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]
/-- 按条件分段定义submodAux_58。 -/
private def submodAux_58 (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (submodAux_17 p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))
end ArithCardCondCarrier
/-- 用归纳法证明该结论。 -/
theorem hmonoOut : ArithFixedDegreeCond_27 := by
  intro hSLImpl hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, honeA, hHmono_16, hgen, -⟩ := hSLImpl p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hCoeffEqBy_5 : u.coeff 0 ∈ submodAux_17 p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt hpmAux)]
    push_cast
    ring
  have hpowA : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      submodAux_17 p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) honeA
    · rw [one_mul]
      induction k with
      | zero => simpa using honeA
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (hHmono_16 _ _ _ _ ih hCoeffEqBy_5)
        push_cast
        ring
  let Φ := submodAux_58 p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, submodAux_58]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (hHmono_16 _ _ _ _ (hpowA _) hs)
      rw [Nat.cast_sub hle]
      ring
  have hone' : (1 : S) ∈ Φ 0 := by
    simp only [Φ, submodAux_58, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using honeA
  have hAddEqBy_25 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, submodAux_58] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := hHmono_16 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨haddAux, hmulN, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ hone' hAddEqBy_25
  have hP := eqZeroOrPosWittVector (p := p) hΦ hone' haddAux hmulN
  have hY : ∀ o, IsLocalIdeal (p := p) Φ (fun v : inrE (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (aevalId p (fun _ : Option ι => m + 1) S o) :=
    fun o => aevalEqGtAdd hone' (fun _ => rfl) o
  set h : WittVector p (psIdl S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* psIdl S fun _ : Option ι => m + 1) u₁ *
      aevalId p (fun _ : Option ι => m + 1) S none with hHEqSum
  have hh : IsLocalIdeal (p := p) Φ (fun v : inrE (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [hHEqSum, Nat.cast_zero, zero_mul, zero_mul]
      exact wittVectorGtAdd_2 _
    · rw [hHEqSum, Nat.cast_one, one_mul]
      have hu₁ : IsLocalIdeal (p := p) Φ (fun v : inrE (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* psIdl S fun _ : Option ι => m + 1) u₁) :=
        wittVectorGtAdd fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold submodAux_58
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact IsLocalIdeal.mono hΦ (hmulN _ _ _ _ hu₁ (hY none)) (by linarith)
  have listHeightLog := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, IsLocalIdeal (p := p) Φ (fun v : inrE (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (aevalEqWittVector p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.toNatEqPow_4 listHeightLog (e l) hn
      have hdefAux : aevalEqWittVector p m u₁ e δ n (some l) =
          (1 + aevalId p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (psIdl S fun _ : Option ι => m + 1)) * h) *
            wittVector_24 p h (-e l) n - 1 := rfl
      rw [hdefAux, wittVector_24, neg_neg, hW]
      set E : WittVector p (psIdl S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have numAux_6 := hP.natAbsMvP (e l)
      rw [← hE] at numAux_6
      rw [show (1 + aevalId p (fun _ : Option ι => m + 1) S (some l) + E * h) *
          (1 - E * h + h ^ 2 * c) - 1 =
        aevalId p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.midFldGt hP.one (hP.mul _ _ numAux_6 listHeightLog)) (hP.mul _ _ (hP.pow listHeightLog 2) hc)
      have hc' := hP.add _ _ (hP.midFldGt hc (hP.mul _ _ numAux_6 numAux_6)) (hP.mul _ _ (hP.mul _ _ numAux_6 listHeightLog) hc)
      have h1 := hmulN _ _ _ _ (hY (some l)) hT
      have h2 := hmulN _ _ _ _ (hmulN _ _ _ _ hh hh) hc'
      exact (haddAux _ _ _ (IsLocalIdeal.mono hΦ h1 (by linarith)) (IsLocalIdeal.mono hΦ h2 (by linarith))).1
  have hvAux := hsub (Option ι) (fun _ => (Γ : ℤ)) (aevalEqWittVector p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [finsuppEqIndex (by omega) I, finsuppEqIndex (by omega) J]
    exact hvAux
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, submodAux_58] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, submodAux_58] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree.PrimeCond_8
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.FixedDegree
variable {p : ℕ} [Fact p.Prime]
/-- 取elimInr_11为⟨(f v.1.1, v.1.2), v.2⟩。 -/
def elimInr_11 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : inrE fun _ : κ' => n) : inrE fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩
omit [Fact p.Prime] in
/-- 改写后证明idlEqP恒等式。 -/
theorem finsupp5 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : ProjH fun _ : κ' => n) :
    idlEqP p (1 : κ → ℝ) (Finsupp.mapDomain (elimInr_11 n f) a) = idlEqP p 1 a := by
  unfold idlEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h :=
      fun (i : inrE fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * natBd p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl
/-- 改写后证明属于smDep。 -/
theorem renameMembership {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : psIdl R fun _ : κ' => n} (hP : P ∈ smDep p (fun _ : κ' => n) R 1 γ) :
    rename (elimInr_11 n f) P ∈ smDep p (fun _ : κ => n) R 1 γ' := by
  rw [depIffSupp] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [finsupp5]
  exact (hP u (mem_support_iff.2 hu)).trans h
/-- 改写后证明属于smDep3。 -/
theorem renameMemDep {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ}
    {P : psIdl R fun _ : κ' => n}
    (hP : P ∈ smDep3 p (fun _ : κ' => n) R 1 γ) :
        rename (elimInr_11 n f) P ∈ smDep3 p (fun _ : κ => n) R 1 γ := by
  rw [depIffSupp3] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [finsupp5]
  exact hP u (mem_support_iff.2 hu)
end PrimeCond_8
open MvPolynomial
/-- 改写后证明PrimeCond_8。 -/
theorem primeCond_4 : PrimeCond_8 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (PrimeCond_8.elimInr_11 n e) P,
    ⟨PrimeCond_8.renameMemDep e hP.1, PrimeCond_8.renameMembership e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCondCond_3
/-- 借助单调性证明OfEquivEquivCond。 -/
theorem gcongrAux (bGt : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : OfEquivEquivCond p K n w c a) : OfEquivEquivCond p K n w c' a := fun j hj =>
  (bGt p K n η S w).1 (by gcongr) (ha j hj)
/-- 化简后证明OfEquivEquivCond。 -/
theorem fieldEq_14 (bGt : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type}
    (P : ShapeKind s r φ)
    (z : IterateClass s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, OfEquivEquivCond p K n w g (z.ν l a))
    (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : OfEquivEquivCond p K n w g (P.fldE z j l a) := by
  have hint := (bGt p K n η S w).2.2.2.2.1
  have h0 : OfEquivEquivCond p K n w g (0 : WittVector p S) :=
    gcongrAux bGt (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : OfEquivEquivCond p K n w g (1 : WittVector p S) :=
    gcongrAux bGt (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold ShapeKind.fldE
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0
end PrimeCondCond_3
/-- 逐点验证PrimeCondCond_3。 -/
theorem bGtNormal : PrimeCondCond_3 := by
  intro bGt normal strictMonotoneLe_3 weight primeCond_28 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w
      𝔅 I hC hΓ hk
    finrankLog_3 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x
      (P.matrixAux_75 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ finrankLog_3 hI ?_
  · have hrel : submodAux_57 p K (m + 1) k (fun i : Fin r × Option A =>
        i.2.elim (mvPolyWittVector p K z.x (ρ i.1))
          fun a => ∑ l, mvPolyWittVector p K z.x (pderiv l (ρ i.1)) * P.matrixAux_75 z s l a) ≤
              submodAux_161 p m k ρ z := by
      have h := primeCond_28 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold submodAux_161
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [evalEqZero_4, mvPolyWittVector, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, evalEqZero_4, ShapeKind.matrixAux_75, ShapeKind.fldE,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, domDeg p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.primeCharP_3.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact strictMonotoneLe_3 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.valuationIff_16
  · intro l
    have hx : OfEquivEquivCond p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨PrimeCondCond_3.gcongrAux bGt hle hx, fun a => ?_⟩
    have h := (bGt p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (PrimeCondCond_3.fieldEq_14 bGt P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show OfEquivEquivCond p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.fldE z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.matrixDependent_2
    exact ⟨PrimeCondCond_3.gcongrAux bGt hle h1, a', ha', PrimeCondCond_3.gcongrAux bGt hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.addLtCard.2.2.1
    rw [add_mul, add_mul] at h1
    omega
end Arithmetic.FixedDegree
end
end
end

/- P.M39654 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace PrimeCharPCond_62
/-- 化简后证明系数恒等式。 -/
private theorem wittVectorEqCoeff_32 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.init j x).coeff i = if i < j then x.coeff i else 0 := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl
/-- 化简后证明系数恒等式。 -/
private theorem wittVectorEqCoeff_27 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.tail j x).coeff i = if j ≤ i then x.coeff i else 0 := by
  simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl
/-- 分情形证明系数恒等式。 -/
private theorem coeffEqWittVector_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (Y U : WittVector p R) (j : ℕ) :
    (Y + U).coeff j = (Y + WittVector.init j U).coeff j + U.coeff j := by
  set Z := Y + WittVector.init j U with hZImpl
  have h1 : Y + U = WittVector.init j Z + (WittVector.tail j Z + WittVector.tail j U) := by
    rw [← add_assoc, WittVector.init_add_tail, hZImpl, add_assoc, WittVector.init_add_tail]
  have hz : ∀ x : WittVector p R, WittVector.tail j x =
      WittVector.verschiebung^[j] ((WittVector.tail j x).shift j) := fun x =>
    WittVector.eq_iterate_verschiebung fun i hi => by simp [wittVectorEqCoeff_27, Nat.not_le.mpr hi]
  have hV : WittVector.tail j Z + WittVector.tail j U = WittVector.verschiebung^[j]
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) := by
    rw [iterate_map_add, ← hz, ← hz]
  have hsum : ∀ i < j, (WittVector.tail j Z + WittVector.tail j U).coeff i = 0 := fun i hi => by
    rw [hV]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  have hj : (WittVector.tail j Z + WittVector.tail j U).coeff j = Z.coeff j + U.coeff j := by
    have := WittVector.iterate_verschiebung_coeff
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) j 0
    rw [zero_add] at this
    rw [hV, this, WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff,
      (add_zero),
      wittVectorEqCoeff_27, wittVectorEqCoeff_27]
    simp only [le_refl, ↓reduceIte]
  rw [h1, WittVector.coeff_add_of_disjoint, hj, wittVectorEqCoeff_32]
  · simp only [lt_irrefl, ↓reduceIte, zero_add]
  intro n
  by_cases hn : n < j
  · exact Or.inr (hsum n hn)
  · left; rw [wittVectorEqCoeff_32]; simp only [hn, ↓reduceIte]
section supportedAux_5
variable {V K : Type} [Field K]
/-- 用反证法证明系数为零。 -/
private theorem coeffEqZero_58 {s : Set V} {P : MvPolynomial V K}
    (hP : P ∈ supported K s) {b : V →₀ ℕ} {v : V} (hvAux : v ∉ s) (hb : b v ≠ 0) : P.coeff b = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact hvAux (hP ((mem_vars_iff_mem_support v).mpr
    ⟨b, mem_support_iff.mpr h, Finsupp.mem_support_iff.mpr hb⟩))
/-- 分情形证明系数恒等式。 -/
private theorem coeffEq_133 {s : Set V} {v : V} (hvAux : v ∉ s) {h P : MvPolynomial V K}
    (hh : h ∈ supported K s) (hP : P ∈ supported K s) {i k : ℕ} (hik : i ≤ k) {b' : V →₀ ℕ}
    (hb' : b' v = 0) :
    ((X v + h) ^ i * P).coeff (b' + Finsupp.single v k) = if i = k then P.coeff b' else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have htermA : ∀ r ∈ Finset.range (i + 1),
      (X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P).coeff
        (b' + Finsupp.single v k) = if r = k then P.coeff b' else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQ : h ^ (i - r) * (i.choose r : MvPolynomial V K) * P ∈ supported K s :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _)
        (Subalgebra.natCast_mem _ _)) hP
    rw [show X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P =
      X v ^ r * (h ^ (i - r) * (i.choose r : MvPolynomial V K) * P) by ring, X_pow_eq_monomial,
      coeff_monomial_mul']
    have hle : Finsupp.single v r ≤ b' + Finsupp.single v k := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hb', hri.trans hik]
      · classical
        simp [Ne.symm hu]
    simp only [hle, ↓reduceIte, one_mul]
    by_cases hrk : r = k
    · subst hrk
      have hi : i = r := le_antisymm hik hri
      subst hi
      simp
    · simp only [hrk, ↓reduceIte]
      apply coeffEqZero_58 hQ hvAux
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hb',
        Finsupp.single_eq_same, zero_add]
      omega
  rw [Finset.sum_congr rfl htermA, Finset.sum_ite_eq' (Finset.range (i + 1)) k]
  by_cases hik' : i = k
  · subst hik'; simp
  · have hk : k ∉ Finset.range (i + 1) := fun hk =>
      hik' (le_antisymm hik (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [hik', hk, ↓reduceIte]
end supportedAux_5
section supportedAux_6
variable {V K : Type} [Field K]
/-- 以求和定义lead。 -/
private def lead (f : MvPolynomial V K) (v : V) (k : ℕ) : MvPolynomial V K :=
  ∑ b ∈ f.support.filter (fun b => b v = k), monomial (b.erase v) (f.coeff b)
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqLead {s : Set V} {v : V} (hvAux : v ∉ s)
    (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (supportedAux : σ (X v) - X v ∈ supported K s) {f : MvPolynomial V K}
    (hf : ∀ b ∈ f.support, ∀ c : K, σ (monomial (b.erase v) c) ∈ supported K s)
    {k : ℕ} (hk : ∀ b ∈ f.support, b v ≤ k) {b' : V →₀ ℕ} (hb' : b' v = 0) :
    (σ f).coeff (b' + Finsupp.single v k) = (σ (lead f v k)).coeff b' := by
  classical
  have hmono : ∀ (b : V →₀ ℕ) (c : K), σ (monomial b c) =
      (X v + (σ (X v) - X v)) ^ b v * σ (monomial (b.erase v) c) := by
    intro b c
    rw [add_sub_cancel, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum, lead, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hmono, coeffEq_133 hvAux supportedAux (hf b hb _) (hk b hb) hb']
/-- 整理多项式得属于supported。 -/
private theorem supportedMembership_5 (key : V → ℕ) (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hσ : ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (t : ℕ) {P : MvPolynomial V K}
    (hP : P ∈ supported K {w | key w < t}) : σ P ∈ supported K {w | key w < t} := by
  rw [supported_eq_adjoin_X] at hP
  have : (Algebra.adjoin K (X '' {w | key w < t})).map σ ≤ supported K {w | key w < t} := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : σ (X u) = X u + (σ (X u) - X u) := by ring
    rw [h1]
    refine Subalgebra.add_mem _ (X_mem_supported.mpr hu) ?_
    refine supported_mono ?_ (hσ u)
    intro w hw
    exact lt_trans (show key w < key u from hw) hu
  exact this ⟨P, hP, rfl⟩
end supportedAux_6
section Induction
variable {V K : Type} [Field K]
/-- 改写后证明和式恒等式。 -/
private theorem finsupp39 (ω : V → ℕ) (b : V →₀ ℕ) (v : V) (k : ℕ) :
    Finsupp.weight ω (b + Finsupp.single v k) = Finsupp.weight ω b + k * ω v := by
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 用归纳法证明两项为零。 -/
private theorem fEqZero_25 (key : V → ℕ) (hinj : Function.Injective key) (N : ℕ) (ω ω' : V → ℕ)
    (hω : ∀ v, N ≤ key v → ω' v = ω v) (G : Set (MvPolynomial V K →ₐ[K] MvPolynomial V K))
    (hG : ∀ σ ∈ G, ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (c₀ D : ℕ)
    (base : ∀ (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N} → c₀ < 2 * τ →
      (∀ b ∈ f.support, Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0) :
    ∀ (n : ℕ) (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N + n} →
      (∀ b ∈ f.support, c₀ + 2 * Finsupp.weight ω' b < 2 * τ ∧ Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f τ hf hb hσ
    by_cases rEqZero : f = 0
    · exact rEqZero
    obtain ⟨b, hb0Aux⟩ := ne_zero_iff.mp rEqZero
    have hAlgebraMapNeMapNeZero : b ∈ f.support := mem_support_iff.mpr hb0Aux
    exact base f τ (by simpa using hf) (by have := (hb b hAlgebraMapNeMapNeZero).1; omega) (fun b h => (hb b h).2) hσ
  | succ n ih =>
    intro f τ hf hb hσ
    by_cases hex : ∃ v, key v = N + n
    swap
    · simp only [not_exists] at hex
      refine ih f τ (supported_mono ?_ hf) hb hσ
      intro w hw
      change key w < N + (n + 1) at hw
      change key w < N + n
      have := hex w
      omega
    obtain ⟨v, hvAux⟩ := hex
    by_contra rEqZero
    set s : Set V := {w | key w < N + n} with hs
    have hvs : v ∉ s := by simp [hs, hvAux]
    set k := f.support.sup (fun b => b v) with hLogHeight_12
    have hk : ∀ b ∈ f.support, b v ≤ k := fun b hb => Finset.le_sup (f := fun b => b v) hb
    have hEq36 : ∀ σ ∈ G, σ (X v) - X v ∈ supported K s := fun σ hPowBound_95 => by
      have := hG σ hPowBound_95 v
      rwa [hvAux] at this
    have hmonAux : ∀ b ∈ f.support, ∀ c : K, monomial (b.erase v) c ∈ supported K s := by
      intro b hb c
      rw [mem_supported] at hf ⊢
      intro u hu
      obtain ⟨d, hd, hud⟩ := (mem_vars_iff_mem_support u).mp hu
      have hdb : d = b.erase v := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [hdb, Finsupp.support_erase, Finset.mem_erase] at hud
      have hu1 : key u < N + (n + 1) := hf ((mem_vars_iff_mem_support u).mpr ⟨b, hb, hud.2⟩)
      have hu2 : key u ≠ N + n := fun h => hud.1 (hinj (h.trans hvAux.symm))
      change key u < N + n
      omega
    have hSupportedEq : ∀ σ ∈ G, ∀ P ∈ supported K s, σ P ∈ supported K s := fun σ hPowBound_95 P hP =>
      supportedMembership_5 key σ (hG σ hPowBound_95) (N + n) hP
    have hLeadEq : lead f v k ∈ supported K s :=
      Subalgebra.sum_mem _ fun b hb => hmonAux b (Finset.mem_filter.mp hb).1 _
    have hidAux : ∀ b' : V →₀ ℕ, b' v = 0 →
        f.coeff (b' + Finsupp.single v k) = (lead f v k).coeff b' := by
      intro b' hb'
      have := coeffEqLead (σ := AlgHom.id K _) hvs (by simp) (fun b hb c => hmonAux b hb c) hk hb'
      simpa using this
    have hzeroA : ∀ P ∈ supported K s, ∀ b' ∈ P.support, b' v = 0 := by
      intro P hP b' hb'
      by_contra h
      exact (mem_support_iff.mp hb') (coeffEqZero_58 hP hvs h)
    have hNeA : lead f v k ≠ 0 := by
      have hsupp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact rEqZero
      obtain ⟨b0A, hb0Aux, hExistsMemEqSupHsupp⟩ := Finset.exists_mem_eq_sup _ hsupp (fun b => b v)
      intro h0
      have h1 := hidAux (b0A.erase v) (Finsupp.erase_same)
      rw [h0, hLogHeight_12, hExistsMemEqSupHsupp, Finsupp.erase_add_single] at h1
      exact (mem_support_iff.mp hb0Aux) (by simpa using h1)
    have hSc4 : ω' v = ω v := hω v (by omega)
    refine hNeA (ih (lead f v k) (τ - k * ω v) (by simpa [hs] using hLeadEq) ?_ ?_)
    · intro b' hb'
      have hHzeroEq := hzeroA _ hLeadEq b' hb'
      have hB : b' + Finsupp.single v k ∈ f.support := by
        rw [mem_support_iff, hidAux b' hHzeroEq]; exact mem_support_iff.mp hb'
      have h1 := hb _ hB
      rw [finsupp39, finsupp39, hSc4] at h1
      constructor
      · omega
      · omega
    · intro σ hPowBound_95 c hc
      have hσ' := hSupportedEq σ hPowBound_95 _ hLeadEq
      have hcvImpl := hzeroA _ hσ' c hc
      have h1 := coeffEqLead hvs σ (hEq36 σ hPowBound_95) (fun b hb c => hSupportedEq σ hPowBound_95 _ (hmonAux b hb c)) hk hcvImpl
      have hC : c + Finsupp.single v k ∈ (σ f).support := by
        rw [mem_support_iff, h1]; exact mem_support_iff.mp hc
      have h2 := hσ σ hPowBound_95 _ hC
      rw [finsupp39] at h2
      omega
end Induction
section Witt
variable {p : ℕ} [Fact p.Prime]
/-- 用归纳法证明系数恒等式。 -/
private theorem wittVectorEqN {R : Type} [CommRing R] (n : ℕ) :
    ((n : WittVector p R)).coeff 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, WittVector.add_coeff_zero, ih, WittVector.one_coeff_zero, Nat.cast_succ]
/-- 用外延性验证属于给定集合。 -/
private theorem coeffMemT {K R : Type} [Field K] [CommRing R] [Algebra K R] (T : Subalgebra K R)
    {Y Z : WittVector p R} (hY : ∀ i, Y.coeff i ∈ T) (hZImpl : ∀ i, Z.coeff i ∈ T) (i : ℕ) :
    (Y + Z).coeff i ∈ T := by
  let Y' : WittVector p T := WittVector.mk p fun i => ⟨Y.coeff i, hY i⟩
  let Z' : WittVector p T := WittVector.mk p fun i => ⟨Z.coeff i, hZImpl i⟩
  have hMBound_7 : WittVector.map T.val.toRingHom Y' = Y := by
    ext j; simp [Y', WittVector.map_coeff]
  have realAux_34 : WittVector.map T.val.toRingHom Z' = Z := by
    ext j; simp [Z', WittVector.map_coeff]
  rw [← hMBound_7, ← realAux_34, ← map_add, WittVector.map_coeff]
  exact (Y' + Z').coeff i |>.2
variable {K ι : Type} [Field K] {m : ℕ}
/-- 取elimInr14为⟨(l, 0), Nat.succ_pos m⟩。 -/
private def elimInr14 (l : ι) : inrE fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩
/-- 逐点定义evalE10。 -/
private def evalE10 (a : ι → ℕ) : (psIdl K fun _ : ι => m + 1) →ₐ[K] psIdl K fun _ : ι => m + 1 :=
  ev K _ (fun l => (a l : WittVector p (psIdl K fun _ : ι => m + 1)) + aevalId p _ K l)
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private theorem aevalIdEqZero (l : ι) (i : ℕ) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff i =
      if h : i < m + 1 then X (⟨(l, i), h⟩ : inrE fun _ : ι => m + 1) else 0 := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs <;> rfl
/-- 化简后证明evalE10恒等式。 -/
private theorem evalEq_283 (a : ι → ℕ) (u : inrE fun _ : ι => m + 1) :
    evalE10 (p := p) (K := K) a (X u) =
      ((a u.1.1 : WittVector p (psIdl K fun _ : ι => m + 1)) + aevalId p _ K u.1.1).coeff u.1.2 := by
  simp only [evalE10, ev]
  exact aeval_X _ _
/-- 分情形证明属于supported。 -/
private theorem evalEq_281 (a : ι → ℕ) (u : inrE fun _ : ι => m + 1) :
    evalE10 (p := p) (K := K) a (X u) - X u ∈
      supported K {w : inrE fun _ : ι => m + 1 | w.1.2 < u.1.2} := by
  rcases u with ⟨⟨l, j⟩, hj⟩
  have hX := evalEq_283 (p := p) (K := K) a ⟨(l, j), hj⟩
  rw [hX]
  change ((a l : WittVector p (psIdl K fun _ : ι => m + 1)) + aevalId p _ K l).coeff j - X ⟨(l, j), hj⟩ ∈
    supported K {w : inrE fun _ : ι => m + 1 | w.1.2 < j}
  rw [coeffEqWittVector_4]
  convert coeffMemT (supported K {w : inrE fun _ : ι => m + 1 | w.1.2 < j})
    (Y := (a l : WittVector p (psIdl K fun _ : ι => m + 1)))
    (Z := WittVector.init j (aevalId p _ K l)) ?_ ?_ j
    using 1
  · rw [aevalIdEqZero, dite_eq_left_of_eq_true (eq_true hj)]
    exact add_sub_cancel_right _ _
  · intro i
    rw [← map_natCast (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))),
      WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro i
    rw [wittVectorEqCoeff_32, aevalIdEqZero]
    by_cases h1 : i < j
    · by_cases h2 : i < m + 1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact (X_mem_supported (R := K) (s := {w : inrE fun _ : ι => m + 1 | w.1.2 < j})
          (i := ⟨(l, i), h2⟩)).mpr h1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact Subalgebra.zero_mem _
    · simp only [h1, ↓reduceIte]
      exact Subalgebra.zero_mem _
/-- 改写后证明evalE10恒等式。 -/
private theorem evalEq_290 (a : ι → ℕ) (l : ι) :
    evalE10 (p := p) (K := K) (m := m) a (X (elimInr14 l)) = C (a l : K) + X (elimInr14 l) := by
  rw [evalEq_283]
  change ((a l : WittVector p (psIdl K fun _ : ι => m + 1)) + aevalId p _ K l).coeff 0 = _
  rw [WittVector.add_coeff_zero, wittVectorEqN, aevalIdEqZero,
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    map_natCast]
  rfl
end Witt
section Base
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [Fintype ι] {m : ℕ}
/-- 由v.1.2构造cardEquivFin_2。 -/
private def cardEquivFin_2 (v : inrE fun _ : ι => m + 1) : ℕ :=
  v.1.2 * card ι + (Fintype.equivFin ι v.1.1 : ℕ)
/-- 用外延性验证Function.Injective。 -/
private theorem injectiveAux_133 : Function.Injective (cardEquivFin_2 (ι := ι) (m := m)) := by
  rintro ⟨⟨l, j⟩, hj⟩ ⟨⟨l', j'⟩, hj'⟩ h
  simp only [cardEquivFin_2] at h
  have hi := (Fintype.equivFin ι l).2
  have hi' := (Fintype.equivFin ι l').2
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * card ι ≤ j' * card ι := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      linarith
    · exact heq
    · have : (j' + 1) * card ι ≤ j * card ι := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this
      linarith
  subst hjj
  have h1 : Fintype.equivFin ι l = Fintype.equivFin ι l' := Fin.ext (by omega)
  have hl : l = l' := (Fintype.equivFin ι).injective h1
  subst hl
  rfl
/-- 用反证法证明v.1.2为零。 -/
private theorem valueEqZero_452 {v : inrE fun _ : ι => m + 1}
    (h : cardEquivFin_2 v < card ι) :
    v.1.2 = 0 := by
  by_contra h0
  have : card ι ≤ v.1.2 * card ι := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  simp only [cardEquivFin_2] at h
  omega
/-- 由整数约束推出cardEquivFin_2的上界。 -/
private theorem cardStrictBound_6 (v : inrE fun _ : ι => m + 1) : cardEquivFin_2 v < card ι + card ι * m := by
  have hvAux : v.1.2 ≤ m := Nat.lt_succ_iff.mp v.2
  have hi := (Fintype.equivFin ι v.1.1).2
  have : v.1.2 * card ι ≤ m * card ι := Nat.mul_le_mul_right _ hvAux
  simp only [cardEquivFin_2]
  rw [mul_comm (card ι) m]
  omega
omit [Fintype ι] in
/-- 化简后证明Function.Injective。 -/
private theorem injectiveElimInr_6 : Function.Injective (elimInr14 (ι := ι) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : inrE fun _ : ι => m + 1 => v.1.1) h
  simpa [elimInr14] using this
omit [Fact p.Prime] [Fintype ι] in
/-- 改写后证明幂恒等式。 -/
private theorem finsuppEqDegree_3 (b : ι →₀ ℕ) :
    Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) (Finsupp.mapDomain elimInr14 b) =
      b.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simp [elimInr14, Finsupp.degree_apply, Finsupp.sum]
end Base
section Main
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p] [Fintype ι] {m : ℕ}
/-- 由evalE10构造normLePow。 -/
private def normLePow (B : ℕ) : Set ((psIdl K fun _ : ι => m + 1) →ₐ[K] psIdl K fun _ : ι => m + 1) :=
  {σ | ∃ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) ∧ σ = evalE10 (p := p) a}
/-- 由整数约束推出两项为零。 -/
private theorem supportFinsupp_2 (supportedAux_2 : MvPolyTotalDegreeCond_15) {B d : ℕ} (hBLtP : B < p) (hB : 2 * card ι * d < B)
    (f : psIdl K fun _ : ι => m + 1) (τ : ℕ) (hf : f ∈ supported K {w | cardEquivFin_2 w < card ι})
    (hτ : p ^ m < 2 * τ)
    (hdegAux : ∀ b ∈ f.support,
      Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m)
    (hordAux : ∀ σ ∈ normLePow (p := p) B, ∀ b ∈ (σ f).support,
      τ ≤ Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) b) : f = 0 := by
  classical
  have hrange : (f.vars : Set (inrE fun _ : ι => m + 1)) ⊆ Set.range (elimInr14 (m := m)) := by
    intro w hw
    have hk : cardEquivFin_2 w < card ι := (mem_supported.mp hf) hw
    have h0 := valueEqZero_452 hk
    refine ⟨w.1.1, ?_⟩
    rcases w with ⟨⟨l, j⟩, hj⟩
    simp only at h0
    subst h0
    rfl
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (elimInr14 (m := m))
    (injectiveElimInr_6 (ι := ι) (m := m)) hrange
  suffices hg : g = 0 by rw [hg, map_zero]
  set A : Finset K := (Finset.Icc 1 B).image (fun i : ℕ => (i : K)) with hA
  have hCardEq_31 : A.card = B := by
    rw [hA, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : i < p := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hBLtP
    have hj' : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hBLtP
    have := (CharP.natCast_eq_natCast K p).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this hi' hj'
  refine supportedAux_2 K ι A (d * p ^ m) τ g ?_ ?_ ?_
  · refine Finset.sup_le fun b hb => ?_
    have hb' : Finsupp.mapDomain (elimInr14 (m := m)) b ∈ (rename (elimInr14 (m := m)) g).support := by
      rw [support_rename_of_injective (injectiveElimInr_6 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := hdegAux _ hb'
    rw [finsuppEqDegree_3] at this
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  · rw [hCardEq_31]
    have h1 : (2 * card ι * d + 1) * p ^ m ≤ B * p ^ m := Nat.mul_le_mul_right _ hB
    have h2 : B * p ^ m < B * (2 * τ) := Nat.mul_lt_mul_of_pos_left hτ (by omega)
    have e1 : (2 * card ι * d + 1) * p ^ m = 2 * (card ι * (d * p ^ m)) + p ^ m := by ring
    have e2 : B * (2 * τ) = 2 * (B * τ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    generalize card ι * (d * p ^ m) = X at *
    generalize B * p ^ m = Y at *
    generalize B * τ = Z at *
    omega
  · intro a ha b hb
    have hMonomialE : ∀ l, ∃ i : ℕ, (1 ≤ i ∧ i ≤ B) ∧ (i : K) = a l := fun l => by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (ha l)
      exact ⟨i, Finset.mem_Icc.mp hi, hia⟩
    choose a' ha' hcast using hMonomialE
    have hcomp : (evalE10 (p := p) (K := K) (m := m) a').comp (rename (elimInr14 (m := m))) =
        (rename (elimInr14 (m := m))).comp (aeval fun l => C (a l) + X l) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, rename_X, aeval_X, map_add, algHom_C, evalEq_290,
        hcast]
      rfl
    have hmem : Finsupp.mapDomain (elimInr14 (m := m)) b ∈
        (evalE10 (p := p) (K := K) (m := m) a' (rename (elimInr14 (m := m)) g)).support := by
      have := congrArg (fun φ => φ g) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [this, support_rename_of_injective (injectiveElimInr_6 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := hordAux _ ⟨a', ha', rfl⟩ _ hmem
    rwa [finsuppEqDegree_3] at this
end Main
end PrimeCharPCond_62
open PrimeCharPCond_62 in
/-- 由整数约束推出PrimeCharPCond_62。 -/
theorem injectiveCard : PrimeCharPCond_62 := by
  intro supportedAux_2 p _ m B d K ι _ _ _ f hBLtP hB hf hordAux
  classical
  refine fEqZero_25 (cardEquivFin_2 (ι := ι) (m := m)) injectiveAux_133 (card ι)
    (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2)
    (fun v : inrE fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) ?_ (normLePow (p := p) B) ?_
    (p ^ m) (d * p ^ m) ?_ (card ι * m) f (p ^ m) ?_ ?_ ?_
  · intro v hvAux
    have : v.1.2 ≠ 0 := fun h0 => by
      simp only [cardEquivFin_2, h0, zero_mul, zero_add] at hvAux
      exact absurd hvAux (not_le.mpr (Fintype.equivFin ι v.1.1).2)
    simp [this]
  · rintro σ ⟨a, -, rfl⟩ u
    refine supported_mono ?_ (evalEq_281 a u)
    intro w hw
    change w.1.2 < u.1.2 at hw
    change cardEquivFin_2 w < cardEquivFin_2 u
    have hi := (Fintype.equivFin ι w.1.1).2
    have h1 : (w.1.2 + 1) * card ι ≤ u.1.2 * card ι := Nat.mul_le_mul_right _ hw
    rw [add_mul, one_mul] at h1
    unfold cardEquivFin_2
    omega
  · intro g τ hg hτ hdegAux hg'
    exact supportFinsupp_2 supportedAux_2 hBLtP hB g τ hg hτ hdegAux hg'
  · rw [mem_supported]
    intro w _
    exact cardStrictBound_6 w
  · intro b hb
    obtain ⟨h1, h2⟩ := hf b hb
    refine ⟨?_, h2⟩
    have hle :
        Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) b ≤
        Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  · rintro σ ⟨a, ha, rfl⟩ c hc
    exact hordAux a ha c hc
end Arithmetic.FixedDegree
end
end

/- P.M54789 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 要求属于Finsupp.weight。 -/
private def WittWeightBound (Φ : ℤ → Submodule K S) (ω : (inrE fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
/-- 要求WittVector等条件同时成立。 -/
private def WittWeightArithmetic (Φ : ℤ → Submodule K S) (ω : (inrE fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (psIdl S fun _ : κ => m + 1)), WittWeightBound Φ ω γ a → WittWeightBound Φ ω γ b →
    WittWeightBound Φ ω γ (a + b) ∧ WittWeightBound Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (psIdl S fun _ : κ => m + 1)), WittWeightBound Φ ω γ a → WittWeightBound Φ ω γ' b →
    WittWeightBound Φ ω (γ + γ') (a * b)
variable {Φ : ℤ → Submodule K S} {ω : (inrE fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a : WittVector p (psIdl S fun _ : κ => m + 1)}
/-- 化简后证明IsLocalIdeal。 -/
private lemma wittWeightBoundZero (γ : ℤ) : WittWeightBound (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]
omit [Fact p.Prime] in
/-- 由线性关系推出IsLocalIdeal。 -/
private lemma WittWeightBound.mono (hΦ : Monotone Φ) (ha : WittWeightBound Φ ω γ a) (h : γ' ≤ γ) :
    WittWeightBound Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)
omit [Fact p.Prime] in
/-- 由ha推出IsLocalIdeal。 -/
private lemma WittWeightBound.congr (ha : WittWeightBound Φ ω γ a) (h : γ = γ') : WittWeightBound Φ ω γ' a := h ▸ ha
/-- 验证IsLocalIdeal。 -/
private lemma WittWeightBound.pow (hC : WittWeightArithmetic (p := p) Φ ω)
    (h1 : WittWeightBound Φ ω 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1))) (ha : WittWeightBound Φ ω γ a) :
    ∀ i : ℕ, WittWeightBound Φ ω ((i : ℤ) * γ) (a ^ i)
  | 0 => by
    rw [pow_zero]
    exact h1.congr (by simp)
  | i + 1 => by
    rw [pow_succ]
    exact (hC.2 _ _ _ _ (WittWeightBound.pow hC h1 ha i) ha).congr (by push_cast; ring)
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private lemma aevalIdCoeffVar {o : κ} {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : inrE fun _ : κ => m + 1) := by
  simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明IsLocalIdeal。 -/
private lemma aevalIdWeightBound (honeA : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : WittWeightBound Φ ω γ (aevalId p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [aevalIdCoeffVar hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : inrE fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using honeA
  · exact zero_mem _
/-- 改写后证明IsLocalIdeal。 -/
private lemma wittMapWeightBound {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    WittWeightBound Φ ω γ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _
end Graded
section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由整数约束推出index恒等式。 -/
private lemma indexAsWeight {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : ProjH fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : inrE (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring
/-- 由整数约束推出该量非负。 -/
private lemma valueNonneg_129 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩
/-- 组合各分量定义idealAux_35。 -/
private def idealAux_35 (p : ℕ) [Fact p.Prime] (m Γ n : ℕ) (κ S : Type) [CommRing S] :
    Ideal (psIdl S fun _ : κ => m + 1) :=
  { carrier := {P | ∀ a ∈ P.support, n ≤ index p m Γ a}
    zero_mem' := by simp
  , add_mem' := by
      classical
      intro P Q hP hQ a ha
      rcases Finset.mem_union.1 (support_add ha) with h | h
      · exact hP a h
      · exact hQ a h
    smul_mem' := by
      classical
      intro c P hP a ha
      rw [smul_eq_mul] at ha
      obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
      exact (hP a' ha').trans (by unfold index; rw [map_add]; exact Nat.le_add_left _ _) }
end Weights
section Reduction
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
/-- 由WittVector.truncate构造polyE。 -/
private def polyE (m : ℕ) (I₀ : Ideal A) :
    WittVector p A →+* TruncatedWittVector p (m + 1) (A ⧸ I₀) :=
  (WittVector.truncate (m + 1)).comp (WittVector.map (Ideal.Quotient.mk I₀))
/-- 用外延性验证polyE恒等式。 -/
private lemma polyIffCoeff (m : ℕ) (I₀ : Ideal A) {a b : WittVector p A} :
    polyE m I₀ a = polyE m I₀ b ↔ ∀ j < m + 1, a.coeff j - b.coeff j ∈ I₀ := by
  constructor
  · intro h j hj
    have := congrArg (fun y => y.coeff ⟨j, hj⟩) h
    simp only [polyE, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact Ideal.Quotient.eq.1 this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    simp only [polyE, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact Ideal.Quotient.eq.2 (h i i.2)
/-- 化简后证明wittVector_24恒等式。 -/
private lemma wittVectorEqToNat_2 {B : Type} [CommRing B] (f : WittVector p A →+* B)
    (h : WittVector p A) (e : ℤ) (n : ℕ) :
    f (wittVector_24 p h e n) =
      (1 + f h) ^ e.toNat * (∑ i ∈ Finset.range n, (-f h) ^ i) ^ (-e).toNat := by
  simp [wittVector_24, map_mul, map_pow, map_add, map_one, map_sum, map_neg]
/-- 整理多项式得乘积恒等式。 -/
private lemma wittVectorEqToNat (h : WittVector p A) (e : ℤ) (n : ℕ) :
    wittVector_24 p h e n * wittVector_24 p h (-e) n =
      (1 - (-h) ^ n) ^ (e.toNat + (-e).toNat) := by
  have hg : (1 + h) * ∑ i ∈ Finset.range n, (-h) ^ i = 1 - (-h) ^ n := by
    rw [← mul_neg_geom_sum, sub_neg_eq_add]
  rw [wittVector_24, wittVector_24, neg_neg, ← hg]
  generalize ∑ i ∈ Finset.range n, (-h) ^ i = g
  rw [mul_pow, pow_add, pow_add]
  ring
end Reduction
section Evaluation
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 逐点验证属于I₀。 -/
private lemma subMembership_15 (I₀ : Ideal (psIdl S fun _ : κ => m + 1))
    (z z' : Pt p ι (psIdl S fun _ : κ => m + 1)) (Q : MatCoeffCarrier K (m + 1) ι)
    (h : ∀ l, polyE m I₀ (z l) = polyE m I₀ (z' l)) : ev K _ z Q - ev K _ z' Q ∈ I₀ := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ y : Pt p ι (psIdl S fun _ : κ => m + 1), Ideal.Quotient.mk I₀ (ev K _ y Q) =
      aeval (fun v : inrE (fun _ : ι => m + 1) =>
        Ideal.Quotient.mkₐ K I₀ ((y v.1.1).coeff v.1.2)) Q := by
    intro y
    rw [← Ideal.Quotient.mkₐ_eq_mk K]
    exact MvPolynomial.comp_aeval_apply (R := K)
      (f := fun v : inrE (fun _ : ι => m + 1) => (y v.1.1).coeff v.1.2) (Ideal.Quotient.mkₐ K I₀) Q
  rw [key, key]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq.2 ((polyIffCoeff m I₀).1 (h v.1.1) v.1.2 v.2)
/-- 逐点验证ev恒等式。 -/
private lemma mapWittEvaluationOverScalars (φ : (psIdl S fun _ : κ => m + 1) →ₐ[S] psIdl S fun _ : κ => m + 1)
    (z : Pt p ι (psIdl S fun _ : κ => m + 1)) (Q : MatCoeffCarrier K (m + 1) ι) :
    φ (ev K _ z Q) = ev K _ (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  change (φ.restrictScalars K) (aeval (fun v : inrE (fun _ : ι => m + 1) =>
      (z v.1.1).coeff v.1.2) Q) = aeval (fun v : inrE (fun _ : ι => m + 1) =>
      (WittVector.map φ.toRingHom (z v.1.1)).coeff v.1.2) Q
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [WittVector.map_coeff]
  rfl
end Evaluation
/-- 用反证法证明该结论。 -/
theorem aevalEqWittVector_2 : ArithFixedDegreeCond_47 := by
  intro hSub p _ m Γ δ n K S ι _ _ _ _ _ _ Q e x u₁ I hΓ hI
  classical
  have hn : 1 ≤ n := by omega
  let Y := aevalId p (fun _ : Option ι => m + 1) S
  let h : WittVector p (psIdl S fun _ : Option ι => m + 1) :=
    (δ : WittVector p _) * WittVector.map C u₁ * Y none
  let η := aevalEqWittVector p m u₁ e δ n
  let φ : (psIdl S fun _ : Option ι => m + 1) →ₐ[S] psIdl S fun _ : Option ι => m + 1 :=
    aeval fun v => (η v.1.1).coeff v.1.2
  let A' : Pt p ι (psIdl S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * (1 + Y (some l) + (e l : WittVector p _) * h)
  have hA : ∀ l, WittVector.map C (x l) + ∑ o, WittVector.map C (matrixWittVector_4 p x u₁ e δ l o) *
      aevalId p (fun _ : Option ι => m + 1) S o = A' l := by
    intro l
    rw [Fintype.sum_option]
    have hs : ∀ l' : ι, WittVector.map (C : S →+* psIdl S fun _ : Option ι => m + 1)
        (matrixWittVector_4 p x u₁ e δ l (some l')) * Y (some l') =
        if l = l' then WittVector.map C (x l) * Y (some l) else 0 := by
      intro l'
      by_cases hl : l = l'
      · subst hl
        simp [matrixWittVector_4]
      · simp [matrixWittVector_4, hl]
    simp only [Y] at hs
    rw [Finset.sum_congr rfl fun l' _ => hs l', Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [A', h, Y, matrixWittVector_4, Option.elim, map_mul, map_natCast, map_intCast]
    ring
  have halAux : filter3 p m x (matrixWittVector_4 p x u₁ e δ) Q = ev K _ A' Q :=
    congrArg (fun z : Pt p ι (psIdl S fun _ : Option ι => m + 1) => ev K _ z Q) (funext hA)
  have h1 : ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ n).support,
      (arithmeticFixedDegree_2 p m Q x u₁ e δ n).coeff J *
        (ev K _ (aevalEqWittVector p m u₁ e δ n) (monomial J 1)).coeff I =
      (φ (arithmeticFixedDegree_2 p m Q x u₁ e δ n)).coeff I := by
    conv_rhs => rw [(arithmeticFixedDegree_2 p m Q x u₁ e δ n).as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [φ, η, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]
  have h2 : φ (arithmeticFixedDegree_2 p m Q x u₁ e δ n) = ev K _ (fun l =>
      WittVector.map φ.toRingHom (wittVectorWittVector p m x u₁ e δ n l)) Q := mapWittEvaluationOverScalars φ _ Q
  rw [h1, halAux, h2]
  let idealAux_75 := idealAux_35 p m Γ n (Option ι) S
  let ψ := polyE (p := p) m idealAux_75
  let ψ' := ψ.comp (WittVector.map φ.toRingHom)
  have hWittVectorEq_10 : ∀ s : WittVector p S, WittVector.map φ.toRingHom (WittVector.map C s) =
      WittVector.map C s := by
    intro s
    ext j
    simp [WittVector.map_coeff, φ]
  have hWittVector_16 : ∀ o, ψ' (Y o) = ψ (η o) := by
    intro o
    refine (polyIffCoeff m idealAux_75).2 fun j hj => ?_
    rw [WittVector.map_coeff, aevalIdCoeffVar hj]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [aeval_X]
    rw [sub_self]
    exact zero_mem _
  have hh : ψ' h = ψ h := by
    have e1 : ψ' h = ψ (δ : WittVector p _) * ψ (WittVector.map C u₁) * ψ' (Y none) := by
      simp only [ψ', h, RingHom.comp_apply, map_mul, map_natCast, hWittVectorEq_10]
    rw [e1, hWittVector_16]
    simp only [h, map_mul]
    rfl
  let M' : Pt p ι (psIdl S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * wittVector_24 p h (e l) n * (1 + η (some l))
  have hP : ∀ l, ψ' (wittVectorWittVector p m x u₁ e δ n l) = ψ (M' l) := by
    intro l
    have hx : ψ' (WittVector.map C (x l)) = ψ (WittVector.map C (x l)) := by
      simp only [ψ', RingHom.comp_apply, hWittVectorEq_10]
    change ψ' (WittVector.map C (x l) * wittVector_24 p h (e l) n * (1 + Y (some l))) = _
    rw [map_mul, map_mul, map_add, map_one, hx, wittVectorEqToNat_2, hh, hWittVector_16]
    simp only [M', h, map_mul, map_add, map_one, wittVectorEqToNat_2, map_natCast]
  have hη : ∀ l, 1 + η (some l) =
      (1 + Y (some l) + (e l : WittVector p _) * h) * wittVector_24 p h (-e l) n := by
    intro l
    change 1 + ((1 + Y (some l) + (e l : WittVector p _) * h) * wittVector_24 p h (-e l) n - 1) = _
    ring
  let c : ι → WittVector p (psIdl S fun _ : Option ι => m + 1) := fun l =>
    (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * (-(-1) ^ n)
  have hM : ∀ l, M' l = A' l + A' l * (h ^ n * c l) := by
    intro l
    have hprodA := wittVectorEqToNat h (e l) n
    have hgeom := geom_sum_mul (1 - (-h) ^ n) ((e l).toNat + (-e l).toNat)
    have hneg : (-h) ^ n = (-1) ^ n * h ^ n := neg_pow h n
    simp only [M', A', c]
    rw [hη]
    have hB : ∃ B, B = WittVector.map C (x l) * (1 + Y (some l) +
        ((e l : ℤ) : WittVector p (psIdl S fun _ : Option ι => m + 1)) * h) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ := hB
    rw [← hB]
    have hB' : WittVector.map C (x l) * wittVector_24 p h (e l) n * ((1 + Y (some l) +
        ((e l : ℤ) : WittVector p (psIdl S fun _ : Option ι => m + 1)) * h) *
          wittVector_24 p h (-e l) n) =
              B * (wittVector_24 p h (e l) n * wittVector_24 p h (-e l) n) := by
      rw [hB]; ring
    rw [hB']
    linear_combination B * hprodA - B * hgeom -
      B * (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * hneg
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have hCardEqBy_28 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have hAddEqBy_23 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  let ω : (inrE fun _ : Option ι => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  obtain ⟨hWittVector_21, hWittVector_25, -⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ hCardEqBy_28 hAddEqBy_23
  have hC₁ : WittWeightArithmetic (p := p) Φ₁ ω := ⟨hWittVector_21, hWittVector_25⟩
  have hconst : ∀ s : WittVector p S, WittWeightBound Φ₁ ω 0 (WittVector.map C s) := fun s =>
    wittMapWeightBound fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have honeA : WittWeightBound Φ₁ ω 0 (1 : WittVector p (psIdl S fun _ : Option ι => m + 1)) := by
    have := hconst 1
    rwa [map_one] at this
  let midFrame : Subring (WittVector p (psIdl S fun _ : Option ι => m + 1)) :=
    { carrier := {a | WittWeightBound Φ₁ ω 0 a}
      zero_mem' := wittWeightBoundZero 0
      one_mem' := honeA
    , add_mem' := fun ha hb => (hC₁.1 0 _ _ ha hb).1
      neg_mem' := fun ha => (hC₁.1 0 _ _ ha ha).2
      mul_mem' := fun ha hb => (hC₁.2 0 0 _ _ ha hb).congr (add_zero 0) }
  have hValueNonneg_44 : (0 : ℤ) ≤ Γ := Int.natCast_nonneg Γ
  have hWittVector_12 : ∀ o, WittWeightBound Φ₁ ω Γ (Y o) := fun o => aevalIdWeightBound hCardEqBy_28 (fun _ => rfl) o
  have hY0Aux : ∀ o, Y o ∈ midFrame := fun o => (hWittVector_12 o).mono hΦ₁ hValueNonneg_44
  have hValueNonneg : (δ : WittVector p (psIdl S fun _ : Option ι => m + 1)) ∈ midFrame := by
    have := hconst (δ : WittVector p S)
    rwa [map_natCast] at this
  have hWittVector_15 : WittWeightBound Φ₁ ω Γ h :=
    (hC₁.2 _ _ _ _ (hC₁.2 _ _ _ _ hValueNonneg (hconst u₁)) (hWittVector_12 none)).congr (by ring)
  have listHeightLog : h ∈ midFrame := hWittVector_15.mono hΦ₁ hValueNonneg_44
  have hA0Aux : ∀ l, A' l ∈ midFrame := by
    intro l
    have he : ((e l : ℤ) : WittVector p (psIdl S fun _ : Option ι => m + 1)) ∈ midFrame := by
      have := hconst ((e l : ℤ) : WittVector p S)
      rwa [map_intCast] at this
    exact midFrame.mul_mem (hconst _) (midFrame.add_mem (midFrame.add_mem midFrame.one_mem (hY0Aux _)) (midFrame.mul_mem he listHeightLog))
  have hc0 : ∀ l, c l ∈ midFrame := fun l =>
    midFrame.mul_mem (midFrame.sum_mem fun i _ => midFrame.pow_mem (midFrame.sub_mem midFrame.one_mem
      (midFrame.pow_mem (midFrame.neg_mem listHeightLog) n)) i) (midFrame.neg_mem (midFrame.pow_mem (midFrame.neg_mem midFrame.one_mem) n))
  have hE : ∀ l, ∀ j < m + 1, (A' l * (h ^ n * c l)).coeff j ∈ idealAux_75 := by
    intro l j hj a ha
    have hg : WittWeightBound Φ₁ ω (0 + ((n : ℤ) * Γ + 0)) (A' l * (h ^ n * c l)) :=
      hC₁.2 _ _ _ _ (hA0Aux l) (hC₁.2 _ _ _ _ (WittWeightBound.pow hC₁ honeA hWittVector_15 n) (hc0 l))
    have hmem := hg j (by omega) a
    obtain ⟨hnn, -⟩ := valueNonneg_129 hmem (Finsupp.mem_support_iff.1 ha)
    have hidx := indexAsWeight (p := p) (κ := Option ι) (by omega : 2 * m ≤ Γ) a
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hjm : (j : ℤ) ≤ m := by omega
    have hAddEqBy_82 : (n : ℤ) * (2 * m + 2) ≤ n * Γ := by
      have := Nat.mul_le_mul_left n hΓ
      exact_mod_cast this
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hmn : (m : ℤ) ≤ m * n := by nlinarith
    have hX : (n : ℤ) ≤ n * Γ - 2 * j := by linarith
    have hUnderEq : (n : ℤ) * Γ - 2 * j ≤ (p : ℤ) ^ j * (n * Γ - 2 * j) := by
      nlinarith [mul_le_mul_of_nonneg_right hpj (by linarith : (0 : ℤ) ≤ n * Γ - 2 * j)]
    have hfin : (n : ℤ) ≤ index p m Γ a := by
      rw [hidx]
      have : Finsupp.weight ω a - (p : ℤ) ^ j * (0 + ((n : ℤ) * Γ + 0) - 2 * j) ≥ 0 := hnn
      simp only [zero_add, add_zero] at this
      linarith
    exact_mod_cast hfin
  have hred : ∀ l, ψ (A' l) = ψ' (wittVectorWittVector p m x u₁ e δ n l) := by
    intro l
    have h0 : ψ (A' l * (h ^ n * c l)) = ψ 0 :=
      (polyIffCoeff m idealAux_75).2 fun j hj => by simpa [WittVector.zero_coeff] using hE l j hj
    rw [hP, hM, map_add, h0, map_zero, add_zero]
  have hd := subMembership_15 idealAux_75 A' (fun l => WittVector.map φ.toRingHom
    (wittVectorWittVector p m x u₁ e δ n l)) Q hred
  by_contra hNeA
  have hs : I ∈ (ev K _ A' Q - ev K _ (fun l => WittVector.map φ.toRingHom
      (wittVectorWittVector p m x u₁ e δ n l)) Q).support := by
    rw [MvPolynomial.mem_support_iff, coeff_sub]
    exact sub_ne_zero.2 hNeA
  have := hd I hs
  omega
end Arithmetic.FixedDegree
end
end

/- P.M35204 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 用外延性验证WittVector.truncate恒等式。 -/
private theorem wittVectorEq_139 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private theorem evalEqInr {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (aevalId p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : inrE fun _ : ι => m + 1) := by
  simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 化简后证明ev恒等式。 -/
private theorem powerSeriesEqAeval {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]
/-- 改写后证明filter3恒等式。 -/
private theorem filterEq_25 {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (psIdl S fun _ : κ => m + 1) →ₐ[K] psIdl S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : Pt p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : Pt p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : MatCoeffCarrier K (m + 1) ι) :
    F (filter3 p m x ν Q) = filter3 p m x' ν' Q := by
  unfold filter3
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  simp only [Pt.map, map_add, map_sum, map_mul]
  congr 1
  · exact wittVectorEq_139 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact wittVectorEq_139 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact wittVectorEq_139 fun j hj => by
        rw [WittVector.map_coeff, evalEqInr _ hj, evalEqInr _ hj]; exact hX _
/-- 改写后证明shift恒等式。 -/
private theorem shiftEqAlgebraMap {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (psIdl S fun _ : ι => m + 1) →ₐ[K] psIdl S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : Pt p ι S} {x' : Pt p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : MatCoeffCarrier K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  simp only [Pt.map, Pi.add_apply, map_add]
  congr 1
  · exact wittVectorEq_139 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact wittVectorEq_139 fun j hj => by
      rw [WittVector.map_coeff, evalEqInr _ hj, evalEqInr _ hj]; exact hX _
/-- 改写后证明系数恒等式。 -/
private theorem mvPolyEqCoeff_2 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (Q : MatCoeffCarrier K (m + 1) ι) (I : ProjH fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := shiftEqAlgebraMap (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := aevalId p _ K) (x' := x) (fun l j hj => by rw [evalEqInr _ hj]; exact depEqCoeff (K := K) x _) Q
  rw [← h, pderiv2, mapAlgHom_apply, coeff_map]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
private theorem sumEqFinsupp {ι : Type} [Fintype ι] [DecidableEq ι] (a : ProjH fun _ : ι => m + 1) :
    ∑ l, domDeg p a l = Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp
/-- 清分母后证明idlEqP恒等式。 -/
private theorem finsupp4 {ι : Type} (a : ProjH fun _ : ι => m + 1) :
    idlEqP p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp
end Helpers
section PrimeSubfieldCond
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)
/-- 取elimInr_53为⟨(v.1.1.1, v.1.2), v.2⟩。 -/
private def elimInr_53 (v : inrE fun _ : ι × κ => m + 1) : inrE fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩
/-- 逐点定义finsuppMapDomain_4。 -/
private def finsuppMapDomain_4 (b : ProjH fun _ : ι × κ => m + 1) : ProjH fun _ : ι => m + 1 :=
  Finsupp.mapDomain elimInr_53 (b.filter fun v => v.1.1.2 = k)
/-- 逐点定义该量。 -/
private def submodSubfieldSubfield_4 (b : ProjH fun _ : ι × κ => m + 1) : ProjH fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
private theorem finsuppEq_74 (w : ℕ → ℕ) (b : ProjH fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => w v.1.2) (finsuppMapDomain_4 k b) +
      Finsupp.weight (fun v : inrE fun _ : ι × κ => m + 1 => w v.1.2) (submodSubfieldSubfield_4 k b) =
    Finsupp.weight (fun v : inrE fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => w v.1.2) (finsuppMapDomain_4 k b) =
      Finsupp.weight (fun v : inrE fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [finsuppMapDomain_4, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, submodSubfieldSubfield_4, ← map_add, Finsupp.filter_add_filter_not]
omit [Fact p.Prime] in
/-- 改写后证明finsuppMapDomain_4恒等式。 -/
private theorem finsuppEq_58 (v : inrE fun _ : ι × κ => m + 1) (n : ℕ) :
    finsuppMapDomain_4 k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (elimInr_53 v) n else 0 := by
  split_ifs with h
  · rw [finsuppMapDomain_4, Finsupp.filter_single_of_pos
      (p := fun v : inrE fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [finsuppMapDomain_4, Finsupp.filter_single_of_neg
      (p := fun v : inrE fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]
omit [Fact p.Prime] in
/-- 由split_ifs推出Finsupp.single恒等式。 -/
private theorem finsuppEq_77 (v : inrE fun _ : ι × κ => m + 1) (n : ℕ) :
    submodSubfieldSubfield_4 k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : inrE fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : inrE fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
private theorem addEq_436 (b b' : ProjH fun _ : ι × κ => m + 1) :
    finsuppMapDomain_4 k (b + b') = finsuppMapDomain_4 k b + finsuppMapDomain_4 k b' := by
  rw [finsuppMapDomain_4, finsuppMapDomain_4, finsuppMapDomain_4, Finsupp.filter_add, Finsupp.mapDomain_add]
omit [Fact p.Prime] in
/-- 由filter_add推出和式恒等式。 -/
private theorem addEq_543 (b b' : ProjH fun _ : ι × κ => m + 1) :
    submodSubfieldSubfield_4 k (b + b') = submodSubfieldSubfield_4 k b + submodSubfieldSubfield_4 k b' :=
  Finsupp.filter_add
/-- 用归纳法证明ev恒等式。 -/
private theorem depEqSupport {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : Pt p (ι × κ) (psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : inrE fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (elimInr_53 v) else C (X v))
    (b : ProjH fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (finsuppMapDomain_4 k b) (monomial (submodSubfieldSubfield_4 k b) (algebraMap K S c)) := by
  have hprodA : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (finsuppMapDomain_4 k b) (monomial (submodSubfieldSubfield_4 k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, finsuppMapDomain_4, submodSubfieldSubfield_4, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b hvAux hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, addEq_436, addEq_543,
        finsuppEq_58, finsuppEq_77]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [hprodA, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]
end PrimeSubfieldCond
section IsOpenValCondCond
variable {S σ τ α β : Type} [CommRing S]
omit [CommRing S] in
/-- 由定义得属于submodMvPoly_8。 -/
private theorem coeffIff_20 {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ submodMvPoly_8 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl
/-- 用反证法证明所需的i存在。 -/
private theorem mEq_8 (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (hNeA : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hNeA
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp
/-- 用反证法证明所需的i存在。 -/
private theorem existsPushNegCoeffSum {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ submodMvPoly_8 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [coeffIff_20]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem
end IsOpenValCondCond
section FilterH
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明幂的上界。 -/
private theorem finsuppLePow_3 {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : MatCoeffCarrier K (m + 1) ι} (hQ : Q ∈ smDep p _ K 1 d) (x : Pt p ι S)
    {I : ProjH fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [mvPolyEqCoeff_2] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, htwAux⟩ := add12 (mem_support_iff.2 ha)
  have hdegAux := depIffSupp.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [finsupp4, div_le_iff₀ hp] at hdegAux
  have h1 : Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← sumEqFinsupp, ← sumEqFinsupp, htwAux]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast hdegAux
  exact h1.trans h2
variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqElimInr {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (matrixWittVector_6 p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : inrE fun _ : ι => m + 1) := by
  simp only [matrixWittVector_6, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact evalEqInr l hj
/-- 分情形证明系数恒等式。 -/
private theorem filterEq_30 (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (I : ProjH fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (filter3 p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((filter3 p m (Pt.map C (Pt.map C x)) (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (psIdl S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then aevalId p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((Pt.map (C : (psIdl S fun _ : ι × κ => m + 1) →+*
          psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (Pt.map (C : S →+* psIdl S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [Pt.map, WittVector.map_coeff, mapAlgHom_apply, hφ, powerSeriesEqAeval]
  have onePoint_30 : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = aevalId p _ S l := by simp [hν₁]
      rw [coeffEqElimInr _ _ l hj, e, evalEqInr _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [matrixWittVector_6, matrixWittVector_5, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        evalEqInr _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact depEqCoeff (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := filterEq_25 (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 onePoint_30 Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((Pt.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [Pt.map, WittVector.map_coeff, hψ, powerSeriesEqAeval]
  have onePoint_34 : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, evalEqInr _ hj, AlgHom.coe_restrictScalars', hψ]
      exact depEqCoeff (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, powerSeriesEqAeval]
  have h2 := filterEq_25 (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 onePoint_34 Q
  have e1 : ((filter3 p m (Pt.map C (Pt.map C x)) (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ))
      Q).coeff I).map φ.toRingHom = (filter3 p m (Pt.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((filter3 p m (Pt.map C x) ν₁ Q).coeff I) = (filter3 p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]
end FilterH
section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 改写后证明幂恒等式。 -/
private theorem finsuppEq_82 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : ProjH fun _ : ι × κ => m + 1} {I' : ProjH fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, domDeg p b (i, k) = domDeg p I' i) :
    Finsupp.weight (fun v : inrE fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← sumEqFinsupp, ← sumEqFinsupp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i
/-- 用反证法证明PrimeCharPCond_59。 -/
theorem hxFilter : PrimeCharPCond_59 := by
  intro loc62 p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ finrankLog_3 hI
  classical
  set x' : Pt p ι (psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    Pt.map C (Pt.map C x) with hx'
  refine ⟨(filter3 p m x' (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ)) Q).coeff I,
    fun ν => filterEq_30 Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (psIdl S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        aevalId p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', Pt.map, WittVector.map_coeff, hf, powerSeriesEqAeval]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ) l k').coeff j) =
          (matrixWittVector_6 p m b k (matrixWittVector_5 p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [coeffEqElimInr _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [matrixWittVector_6]
      · simp [matrixWittVector_6, h, WittVector.map_coeff, hf, powerSeriesEqAeval]
    have h := filterEq_25 (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, hMapAlgHomApply⟩ := loc62 p m Γ K ι κ hΓ
  have hsum : (filter3 p m x' (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (finsuppMapDomain_4 k b) (monomial (submodSubfieldSubfield_4 k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have hsh : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := shiftEqAlgebraMap (mapAlgHom (IsScalarTower.toAlgHom K S
          (psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', Pt.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : inrE fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (elimInr_53 v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, coeffEqElimInr _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [matrixWittVector_6, h, ↓reduceIte, matrixWittVector_5, WittVector.map_coeff, evalEqInr _ v.2]
        rfl
    rw [(hMapAlgHomApply _ (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [hsh I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [depEqSupport k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β hNeA => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := existsPushNegCoeffSum 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (finrankLog_3 I' (not_le.1 hlt))
    obtain ⟨mulLeAdd, -, hHjEq⟩ := hM I' I b hb
    have h1 := finsuppEq_74 k (fun j => j * p ^ j) b
    have h2 := finsuppEq_74 k (fun j => p ^ j) b
    have h3 := finsuppEq_82 mulLeAdd
    have h4 := finsuppLePow_3 hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at hNeA
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := mEq_8 _ _ _ _ _ hNeA
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨mulLeAdd, -, -⟩ := hM I' I b hb
    have h2 := finsuppEq_74 k (fun j => p ^ j) b
    have h3 := finsuppEq_82 mulLeAdd
    have h4 := finsuppLePow_3 hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [finsupp4, finsupp4, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4
end Top
end Arithmetic.FixedDegree
end
end

/- P.M61397 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
namespace ArithFixedDegreeCond_9
section rowAux_11
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 要求和式恒等式。 -/
private def InsertUnion {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y
/-- 用外延性验证InsertUnion的等价刻画。 -/
private theorem coeffIff11 {R : Type} [CommRing R] {x y : WittVector p R} :
    InsertUnion m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]
/-- 由Eq.trans推出InsertUnion。 -/
private theorem InsertUnion.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : InsertUnion m x y)
    (h' : InsertUnion m y z) : InsertUnion m x z := Eq.trans h h'
/-- 改写后证明InsertUnion。 -/
private theorem InsertUnion.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : InsertUnion m x x')
    (h' : InsertUnion m y y') : InsertUnion m (x + y) (x' + y') := by
  unfold InsertUnion at *
  rw [map_add, map_add, h, h']
/-- 改写后证明InsertUnion。 -/
private theorem InsertUnion.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : InsertUnion m x x')
    (h' : InsertUnion m y y') : InsertUnion m (x * y) (x' * y') := by
  unfold InsertUnion at *
  rw [map_mul, map_mul, h, h']
/-- 改写后证明InsertUnion。 -/
private theorem InsertUnion.mprA {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, InsertUnion m (f a) (g a)) : InsertUnion m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold InsertUnion at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a
omit [Fact p.Prime] in
/-- 由整数约束推出和式恒等式。 -/
private theorem addEq_622 {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private theorem aevalIdEqZero {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (aevalId p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := inrE fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [aevalId, WittVector.coeff_mk]
/-- 改写后证明InsertUnion。 -/
private theorem wittVectorGtToRingHom_3 {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : Pt p ι T) (l : ι) :
    InsertUnion m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (aevalId p _ R l)) (η l) := by
  rw [coeffIff11]
  intro j hj
  rw [WittVector.map_coeff, aevalIdEqZero, addEq_622 hj]
  exact aeval_X _ _
/-- 逐点验证ev恒等式。 -/
private theorem coeffIffLtSuccIffEq {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : Pt p ι A} (h : ∀ l, InsertUnion m (z l) (z' l)) (Q : psIdl R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact coeffIff11.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)
/-- 化简后证明ev恒等式。 -/
private theorem depEqEval {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : Pt p ι A) (Q : psIdl K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqSupport_3 {ι μ S : Type} [CommRing S]
    (η : Pt p ι (psIdl S fun _ : μ => m + 1)) (P : psIdl S fun _ : ι => m + 1)
    (I : ProjH fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]
end rowAux_11
section TruncCarrier
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]
/-- 以求和定义row。 -/
private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (psIdl S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * aevalId p (fun _ : μ => m + 1) S k
variable (K : Type) [Field K] (κ μ) in
/-- 逐点定义change。 -/
private def change (I' : ProjH fun _ : κ => m + 1) (I : ProjH fun _ : μ => m + 1) :
    MatCoeffCarrier K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => aevalId p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I
variable {p m}
/-- 改写后证明ev恒等式。 -/
private theorem rowEq_7 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : ProjH fun _ : κ => m + 1) (I : ProjH fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => aevalId p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := depEqEval (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => aevalId p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : psIdl S fun _ : μ => m + 1 => P.coeff I) (coeffIffLtSuccIffEq (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine InsertUnion.mprA _ fun k => InsertUnion.mul ?_ ?_
  · rw [coeffIff11]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [aevalIdEqZero, addEq_622 hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [coeffIff11]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [aevalIdEqZero, aevalIdEqZero, addEq_622 hj, addEq_622 hj]
    exact map_X (e : (psIdl K fun _ : κ × μ => m + 1) →+* S) _
/-- 改写后证明乘积恒等式。 -/
private theorem filterEqAeval {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : MatCoeffCarrier K (m + 1) ι) :
    filter3 p m x (ν * a) Q = ev S _ (row p m a) (filter3 p m x ν Q) := by
  rw [filter3, filter3, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), depEqEval]
  symm
  apply coeffIffLtSuccIffEq
  intro l
  simp only [map_add, map_sum, map_mul]
  refine InsertUnion.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (InsertUnion.add ?_ (InsertUnion.mprA _ fun k => InsertUnion.mul ?_ ?_)) ?_
  · rw [coeffIff11]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [coeffIff11]; intro j _; simp [WittVector.map_coeff, ev]
  · exact wittVectorGtToRingHom_3 (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          aevalId p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl
/-- 改写后证明filter3恒等式。 -/
private theorem filterEqRow {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p κ S) (a : Matrix κ μ (WittVector p S)) (Q : MatCoeffCarrier K (m + 1) κ) :
    filter3 p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [filter3, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), depEqEval]
  symm
  apply coeffIffLtSuccIffEq
  intro l
  simp only [Pi.add_apply, Pt.map, map_add]
  refine InsertUnion.add ?_ ?_
  · rw [coeffIff11]; intro j _; simp [WittVector.map_coeff, ev]
  · exact wittVectorGtToRingHom_3 (row p m a) l
end TruncCarrier
section rowAux_12
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 由restrictSupport构造indicatorE。 -/
private def indicatorE {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}
/-- 由hb推出Monotone。 -/
private theorem monotoneIndicatorEq {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (indicatorE (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h
/-- 改写后证明属于indicatorE。 -/
private theorem mvPolyMemIndicatorEq {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ indicatorE w 0 := by
  rw [indicatorE, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp
/-- 改写后证明乘积的上界。 -/
private theorem indicatorEq_22 {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    indicatorE (K := K) w a * indicatorE w c ≤ indicatorE w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [indicatorE, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, hvAux, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy hvAux)
/-- 改写后证明属于indicatorE。 -/
private theorem mvPolyMemIndicatorEq_2 {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ indicatorE w n := by
  rw [indicatorE, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h
/-- 要求属于Finsupp.weight。 -/
private def IsLocalIdeal {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (inrE fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (psIdl S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
/-- 用归纳法证明IsLocalIdeal。 -/
private theorem sumMembership_11 {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (inrE fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (haddAux : ∀ a b, IsLocalIdeal (p := p) Φ ω γ a → IsLocalIdeal Φ ω γ b → IsLocalIdeal Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (psIdl S fun _ : μ => m + 1)} (h : ∀ k, IsLocalIdeal Φ ω γ (f k)) :
    IsLocalIdeal Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact haddAux _ _ (h k) ih
omit [Fact p.Prime] in
/-- 整理多项式得幂恒等式。 -/
private theorem finsuppEq_94 {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : ProjH fun _ : ι => m + 1) :
    Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (domDeg p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, domDeg, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring
omit [Fact p.Prime] in
/-- 由整数约束推出index恒等式。 -/
private theorem finsuppEqIndex {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : ProjH fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : inrE (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
omit [Fact p.Prime] in
/-- 整理多项式得幂恒等式。 -/
private theorem finsuppEq_84 {ι : Type} [Finite ι] (b : ProjH fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : inrE (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
end rowAux_12
section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 逐点验证和式的上界。 -/
private theorem centerInv (hS : PhaseSurjectiveSurjectivePhaseData) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : ProjH fun _ : κ => m + 1) (I : ProjH fun _ : μ => m + 1) {b : ProjH fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : inrE (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, domDeg p b (i, k) : ℕ) : ℤ) - domDeg p I' i) +
        ∑ k, c k * (((∑ i, domDeg p b (i, k) : ℕ) : ℤ) - domDeg p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (psIdl K fun _ : κ × μ => m + 1) μ
    (indicatorE fun v : inrE (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : inrE (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (monotoneIndicatorEq _) (mvPolyMemIndicatorEq _) (indicatorEq_22 _)
  dsimp only at h
  obtain ⟨haddAux, hmul, htRank⟩ := h
  have hη : ∀ i, IsLocalIdeal (p := p) (m := m)
      (indicatorE (K := K) fun v : inrE (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : inrE (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => aevalId p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine sumMembership_11 (fun a b ha hb => (haddAux _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, aevalIdEqZero, addEq_622 hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply mvPolyMemIndicatorEq_2
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [aevalIdEqZero, addEq_622 hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert mvPolyMemIndicatorEq (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := htRank κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := finsuppEq_94 (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := finsuppEq_94 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have e3A := finsuppEq_94 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have e4 : (fun v : inrE (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 e3A
  rw [e4] at hbw
  rw [e1, e2, e3A, ← finsuppEqIndex hΓ, ← finsuppEqIndex hΓ, ← finsuppEq_84] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (domDeg p b (i, k) : ℤ))]
  linarith
end Main
end ArithFixedDegreeCond_9
open ArithFixedDegreeCond_9 in
/-- 用反证法证明该结论。 -/
theorem centerInvariantZeroApply : ArithFixedDegreeCond_9 := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := centerInv hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : inrE (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun mvPA => ?_, by omega⟩
    · have hp := centerInv hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := centerInv hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, domDeg p b (i0, k) : ℕ) : ℤ) = domDeg p I' i0 := by
        by_contra hNeA
        rcases lt_or_gt_of_ne hNeA with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := centerInv hS hΓ 0 (fun k => if k = mvPA then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := centerInv hS hΓ 0 (fun k => if k = mvPA then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, domDeg p b (i, mvPA) : ℕ) : ℤ) = domDeg p I mvPA := by
        by_contra hNeA
        rcases lt_or_gt_of_ne hNeA with h | h <;> nlinarith
      exact_mod_cast this
  · rw [filterEqAeval, coeffEqSupport_3]
    exact Finset.sum_congr rfl fun I' _ => by rw [rowEq_7]
  · rw [filterEqRow, coeffEqSupport_3]
    exact Finset.sum_congr rfl fun I' _ => by rw [rowEq_7]
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
/-- 改写后证明该结论。 -/
theorem hfinCompHspanMap : PrimeCharPCond_59 → PrimeCharPCond_43 → PrimeCharPCond_62 → PrimeCharPCond_65 →
    PrimeCharPCond_60 → ArithFixedDegreeCond_2 := by
  intro hG hfinComp hPeriodPair hfinComp_2 hSE hSLImpl loc62 hGNotMemIdeal p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ hBLtP hB hQ spacesAux hspanA finrankLog_3 hidx htwAux
  obtain ⟨G, h1, h2, h3, h4⟩ := hG loc62 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ finrankLog_3 hidx
  rw [h1 ν]
  refine hSE hSLImpl p m c d K S ι κ η ν w 𝔅 k G hspanA ?_ h4
  refine hfinComp_2 hPeriodPair hGNotMemIdeal p m B d K _ ι (submodMvPoly_8 𝔅) G hBLtP hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine hfinComp p m B T K _ ι κ Q (Pt.map C x) (matrixWittVector_5 p m S ι κ) a k I ha spacesAux htwAux e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (submodMvPoly_8 𝔅).zero_mem)
end Arithmetic.FixedDegree
end
end
