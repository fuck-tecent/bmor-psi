import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants4
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants5
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants7

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
对齐次线性式的高度求界，并控制例外子空间。逐层估计辅助常数，累积各步骤的幂塔开销。
-/

/- P.M41312 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
section Calculus
variable {α : Type} [Primcodable α]
/-- 由comp推出Computable。 -/
theorem computableGtSub_2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg
/-- 由comp推出Computable。 -/
theorem computableGt_13 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg
/-- 用归纳法证明n.factorial恒等式。 -/
theorem factorialEqRec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]
/-- 由nat_rec推出Computable。 -/
theorem computableGtFactorial_4 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (coeffMemW (coeffEq (Computable.fst.comp Computable.snd) (computableGtC 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (factorialEqRec (f a)).symm
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeEqRec (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]
/-- 由nat_rec推出属于Finset.range。 -/
theorem computableGtRange_8 {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (coeffEq (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (rangeEqRec (F a) (m a)).symm
/-- 由hC.comp推出Computable。 -/
theorem computableGt_29 {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))
/-- 由hC.comp推出Computable。 -/
theorem computableGt_25 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))
/-- 由hC.comp推出Computable。 -/
theorem computableGt_30 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))
end Calculus
variable {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalAux_49 adjoinMembership_36 : ℕ → ℕ}
/-- 改写后证明Computable。 -/
theorem computableGt_63 {α : Type} [Primcodable α]
    (hComputableGt_2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_11 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => kappa37 IsUnitSubmonoidCond C₃ finitePlace_24 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      IsUnitSubmonoidCond ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        IsUnitSubmonoidCond ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computableGt_30 hComputableGt_2
        (computableGt_13 (computableGtFactorial_4 (hn.comp Computable.fst))
          (coeffMemW (computableGtFactorial_4 Computable.snd)
            (computableGtFactorial_4 (computableGtSub_2 (hn.comp Computable.fst) Computable.snd))))
        (computableGtPow (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computableGtSub_2 (coeffMemW (coeffMemW (computableGtC 2) (coeffEq (coeffEq (hn.comp Computable.fst) (hR.comp Computable.fst))
          (computableGtC 1))) (coeffEq (hs.comp Computable.fst) (computableGtC 1))) (computableGtC 1))
        (hu.comp Computable.fst)
    refine (computableGtRange_8 (F := fun a k => IsUnitSubmonoidCond ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold kappa37
  exact coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffEq (coeffEq (computableGt_29 h₃ hn hR hd) (computableGt_29 hComputableGt_11 hn hR hd))
    (computableGtC 1)) (computableGtPow (coeffEq (coeffEq hn hR) (computableGtC 2)) (computableGtC 2))) (coeffEq hd (computableGtC 1)))
    (coeffEq (computableGtFactorial_4 hn) (computableGtC 1))) (coeffEq hs (computableGtC 1))) (coeffEq (computableGtC 1) hsum)
/-- 由matrixBlockSize推出Computable。 -/
theorem computableGt_11 {α : Type} [Primcodable α]
    (hComputableGt_2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_11 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_9 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableAux_155 : Computable naturalAux_49)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 (n a) (R a) (d a) (t a) := by
  unfold matrixBlockSize kappa38
  have hG := computableGt_63 hComputableGt_2 h₃ hComputableGt_11 hn hR hd
    (computableGtSub_2 (coeffMemW (computableGtPow hn (computableGtC 2)) (coeffEq ht (computableGtC 1))) (computableGtC 1))
    (computableGtSub_2 (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 2) (computableGtPow hR hn)) (computableGtPow hn (computableGtC 2)))
      (coeffEq (coeffEq hn hR) (computableGtC 1))) (coeffEq ht (computableGtC 1))) (computableGtC 1))
  exact coeffEq
    (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow hn (computableGtC 2))) (coeffEq ht (computableGtC 1)))
      (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffEq (coeffEq (coeffEq (computableGt_29 h₃ hn hR hd) (computableGt_29 h₇ hn hR hd))
        (computableAux_155.comp hd)) (computableGtC 1)) (coeffEq (computableGt_29 hComputableGt_9 hn hR hd) (computableGtC 1)))
        (coeffEq (coeffEq hn hR) (computableGtC 1))) (coeffEq hd (computableGtC 1))) (coeffEq (computableGtPow hR hn) (computableGtC 1))))
      (coeffEq hG (computableGtC 1)))
    (coeffMemW (coeffMemW (computableGtPow (computableGtC 4) hn) hn) (coeffEq (coeffEq (coeffMemW (computableGtC 2) (computableGt_29 hComputableGt_9 hn hR hd)) hn) (computableGtC 1)))
/-- 由hsum推出Computable。 -/
theorem computableGtAdjoinMembership {α : Type} [Primcodable α]
    (hComputableGt_2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_11 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_9 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableAux_155 : Computable naturalAux_49)
    (computableAux_157 : Computable adjoinMembership_36) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => adjoinMembership_6 IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 adjoinMembership_36 (n a) (R a) (d a) (t a) := by
  unfold adjoinMembership_6 adjoinMembership
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      computableGt_11 hComputableGt_2 h₃ hComputableGt_11 h₇ hComputableGt_9 computableAux_155 (hn.comp Computable.fst)
        (coeffMemW (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact computableGtRange_8 (F := fun a e => matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 (n a) (R a * e) e (t a))
      (coeffEq (computableGtFactorial_4 hd) (computableGtC 1)) hF
  exact coeffEq (coeffEq (coeffMemW (coeffMemW (computableGtFactorial_4 hd) (coeffEq (computableAux_157.comp hd) (computableGtC 1))) hsum)
    (computableGtFactorial_4 hd)) (computableGtC 1)
/-- 由matrixBlockSize推出ComputableCond_18。 -/
theorem computableCond_8
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableAux_143 : Computable naturalAux_49)
    (hH : NumFieldFinrankCond_19 IsUnitSubmonoidCond) (argumentAux_4 : ArithRothCond_15) (schemeAux_22 : ArithRothCond_24) (h₁ : NumFieldFinitePlaceCond_7) (h₃ : NumFieldFinrankCond_30 C₃)
    (h₄ : NumFieldFinrankCond_39 finitePlace_24) (hCB : MatrixMatrixCond_5) (hclosedAux_2 : AbsValMatrixCond_3) (hDU : AbsValMaxCond)
    (argumentAux_12 : NumFieldLinearIndependent_2) (h₇ : NumFieldFinrankCond_34 C₇) (nhdsAux : NumFieldSubmodCond_13) (hN : NumFieldSubmodCond_3) (hS : NumFieldFinrankCond_52 Cₛ)
    (hP : NumFieldFinrankCond_42 naturalAux_49) : ComputableCond_18 :=
  ⟨fun p => matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableAux_143 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    arithmeticRoth_40 hH argumentAux_4 schemeAux_22 h₁ h₃ h₄ hCB hclosedAux_2 hDU argumentAux_12 h₇ nhdsAux hN hS hP⟩
/-- 由C₃推出ComputableCond_15。 -/
theorem computableCond_10
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableAux_143 : Computable naturalAux_49)
    (computableAux_154 : Computable adjoinMembership_36)
    (hH : NumFieldFinrankCond_19 IsUnitSubmonoidCond) (argumentAux_4 : ArithRothCond_15) (schemeAux_22 : ArithRothCond_24) (h₁ : NumFieldFinitePlaceCond_7) (h₃ : NumFieldFinrankCond_30 C₃)
    (h₄ : NumFieldFinrankCond_39 finitePlace_24) (hCB : MatrixMatrixCond_5) (hclosedAux_2 : AbsValMatrixCond_3) (hDU : AbsValMaxCond)
    (argumentAux_12 : NumFieldLinearIndependent_2) (h₇ : NumFieldFinrankCond_34 C₇) (nhdsAux : NumFieldSubmodCond_13) (hN : NumFieldSubmodCond_3) (hS : NumFieldFinrankCond_52 Cₛ)
    (hP : NumFieldFinrankCond_42 naturalAux_49) (hQ : AdjoinMembershipCond) (hG : NumFieldFinrankCond_128 adjoinMembership_36) (hB : NumFieldAffineHeightCond_4)
    (hGH : NumFieldAffineHeightCond_6) (hT : NumFieldLogCond_19) : ComputableCond_15 :=
  ⟨fun p => adjoinMembership_6 IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 adjoinMembership_36 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computableGtAdjoinMembership hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableAux_143 computableAux_154 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    adjoinMembership_7 hH argumentAux_4 schemeAux_22 h₁ h₃ h₄ hCB hclosedAux_2 hDU argumentAux_12 h₇ nhdsAux hN hS hP hQ hG hB hGH hT⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M46085 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
section Choose
variable {α : Type} [Primcodable α]
/-- 由computableGt_13推出Computable。 -/
private theorem computableGt_261 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (computableGt_13 (coeffMemW hf (computableGtSub_2 hf (computableGtC 1))) (computableGtC 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm
end Choose
/-- 由定义得ComputableCond_110。 -/
theorem computableCond_64 : ComputableCond_110 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hvAux : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((coeffEq hn (computableGtC 1)).pair ((coeffEq hn (computableGtC 1)).pair (hd.pair (coeffEq (coeffMemW (computableGtC 2) ht) (computableGtC 1)))))
  exact (coeffEq (coeffEq (computableGtC 1) hd) (coeffMemW (coeffMemW hn hd) (coeffEq (coeffEq (computableGtC 3) hd)
    (coeffEq (coeffEq (coeffEq hn (computableGtC 1)) hvAux) (coeffMemW hd (coeffEq (coeffEq hn (computableGtC 2)) hvAux)))))).of_eq fun _ => rfl
/-- 由定义得ComputableCond_120。 -/
theorem computableCond_29 : ComputableCond_120 := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hvAux : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((coeffEq hk (computableGtC 1)).pair (hd.pair ht))
  exact (coeffEq (coeffEq (coeffEq (coeffMemW hvAux (coeffEq hk (computableGtC 1))) (coeffMemW hk hd))
    (coeffMemW (coeffMemW (computableGtC 2) hk) (coeffEq hk (computableGtC 2)))) (computableGtC 1)).of_eq fun _ => rfl
/-- 由定义得ComputableCond_117。 -/
theorem computableCond_7 : ComputableCond_117 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hvAux : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (coeffMemW (coeffEq ht (computableGtC 1)) (coeffEq (computableGt_261 hn) (computableGtC 1)))))
  exact (coeffEq hvAux (coeffMemW (coeffMemW (computableGtC 2) hn) hn)).of_eq fun _ => rfl
/-- 由定义得ComputableCond_112。 -/
theorem computableCond_59 : ComputableCond_112 := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have hvAux : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (computableGtC 0)))
    exact (coeffEq (coeffEq (coeffEq hvAux (coeffMemW (coeffEq (computableGt_261 hn) (computableGtC 1))
      (coeffEq (coeffMemW (computableGtC 2) hn) (computableGtC 1)))) hn) (computableGtC 1)).of_eq fun _ => rfl
  · have hvAux : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((computableGtC 1).pair (computableGtC 0)))
    exact (coeffEq (coeffEq (coeffMemW (computableGtC 2) hvAux) (computableGt_261 Computable.id)) (computableGtC 1)).of_eq fun _ => rfl
end Arithmetic.Roth.Subspace
end
end

/- P.M29144 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 用归纳法证明Finset.range恒等式。 -/
theorem rangeEqRec_2 (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]
/-- 由hstepA推出Computable。 -/
theorem computableGt_224 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => rangeSup (fun n d t => A (n, d, t)) p.1 p.2 := by
  have hstepA : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (computableGtC 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (computableGtC 0) hstepA.to₂).of_eq fun p =>
    (rangeEqRec_2 (fun n => A (n, p.2, 0)) p.1).symm
/-- 改写后证明该结论。 -/
theorem algebraMapComputable : AlgebraMapComputableCond := by
  intro A algMapA hA hAlgebraMapLeT
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => algMapA p.2.2 := hAlgebraMapLeT.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => rangeSup (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((computableGt_224 hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    coeffMemW (computableGtC 2) (coeffEq (computableGtPow hn (computableGtC 2)) (computableGtC 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * algMapA p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + rangeSup (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (algMapA p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    coeffEq (coeffMemW (coeffMemW (computableGtC 2) hc) (coeffEq (coeffMemW hq (coeffEq (coeffEq hn (computableGtC 1)) (coeffMemW hn he))) hM))
      (computableGtPow (coeffMemW hc (coeffMemW (coeffMemW hq hn) he)) (computableGtC 2))
  exact hE.of_eq fun p => by rw [algebraMapAux_16]
end Arithmetic.Roth.Subspace
end
end

/- P.M74560 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 用归纳法证明和式恒等式。 -/
theorem maxEqRec (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : maxAux_31 A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [maxAux_31] : maxAux_31 A 1 d t = d)
  | succ m ih => rw [maxAux_31, ih]
/-- 改写后证明ComputableCond_111。 -/
theorem computableCond_38 : ComputableCond_111 := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hstepA : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have hvAux : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((coeffEq k (computableGtC 2)).pair ((coeffEq k (computableGtC 3)).pair ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (coeffMemW (hd.comp f1) (coeffEq (coeffEq k (computableGtC 3)) hvAux))
      (coeffMemW e (coeffEq (computableGtC 2) hvAux))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) hstepA.to₂
  refine (Computable.nat_casesOn hm (computableGtC 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [maxAux_31] : maxAux_31 (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (maxEqRec (fun n R d t => A (n, R, d, t)) d t m).symm
end Arithmetic.Roth.Subspace
end
end

/- P.M48687 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 由succMaxHa推出ComputableCond_24。 -/
theorem computableCondMax {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithRothCond_4 A) : ComputableCond_24 (maxAux_31 A) :=
  succMaxHa hQ consInfinitePlace finrankCastPos_5 neIffCastNeZero_2
    unfoldEqSumBound unfoldLogNonneg
/-- 由hQ推出ComputableCond_81。 -/
theorem computableCond_34 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithRothCond_4 A) : ComputableCond_81 :=
  fun n d t => ⟨_, computableCondMax hQ n d t⟩
/-- 由hA推出该结论。 -/
theorem computableCond_72 (h : ComputableCond_15) : ComputableComputableCond_10 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computableCond_38 A hA, computableCondMax hW⟩
/-- 由hQ推出ComputableCond_35。 -/
theorem computableCond_80 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithRothCond_4 A) :
    ComputableCond_35 (arithmeticRoth_47 A) :=
  computableCond_26 hQ arithmeticRoth_89 expFinrank consRoundSucc
    consLinearIndependentIff unfoldLogNonneg
/-- 由hQ推出ComputableCond_85。 -/
theorem computableCond_78 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithRothCond_4 A) : ComputableCond_85 :=
  fun n d t => ⟨_, computableCond_80 hQ n d t⟩
/-- 由hA推出该结论。 -/
theorem computableCond_57 (h : ComputableCond_15) : ComputableComputableCond_11 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computableCond_64 A hA, computableCond_80 hW⟩
/-- 由hQ推出ComputableCond_37。 -/
theorem computableCondMax_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithRothCond_4 A) :
    ComputableCond_37 (arithmeticRoth_48 (maxAux_31 A)) :=
  hcoefCastRingHom (computableCondMax hQ) arithmeticRoth_95 polynomialAevalEqSumRange
    oneLeMahlerMeasureOfNeZeroUnfold polynomialAeval_4 consFinrank
    uniqueFactorMonoidAux_4 unfoldLogNonneg
/-- 由hQ推出ComputableCond_70。 -/
theorem computableCond_27 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithRothCond_4 A) : ComputableCond_70 :=
  fun k d t => ⟨_, computableCondMax_2 hQ k d t⟩
/-- 由hA推出该结论。 -/
theorem computableCond_77 (h : ComputableCond_15) : ComputableComputableCond_14 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computableCond_29 _ (computableCond_38 A hA), computableCondMax_2 hW⟩
/-- 由hS推出ManyTermAbcWith。 -/
theorem computableCond_136 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A) :
    ManyTermAbcWith (kappa40 A) :=
  computableCond_5 hS singletonNonemptyCard haveISucc listHeightUnfold
    iSupNonnegUnfold
/-- 由inlInrLog_3推出ComputableCond_23。 -/
theorem computableCond_32 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A)
    (hU : NumFieldFinitePlaceCond_21) (h1 : NumFieldFormHeightCond_4) : ComputableCond_23 (arithmeticRoth_46 (kappa40 A)) :=
  inlInrLog_3 (computableCond_136 hS) hU h1 unfoldLogNonneg
    iSupNonnegUnfold
/-- 由hS推出ComputableCond_32。 -/
theorem computableCond_65 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A)
    (hU : NumFieldFinitePlaceCond_21) (h1 : NumFieldFormHeightCond_4) : ComputableCond_32 :=
  fun n d => ⟨_, computableCond_32 hS hU h1 n d⟩
/-- 由hA推出该结论。 -/
theorem computableCond_45 (h : ComputableComputableCond) (hU : NumFieldFinitePlaceCond_21) (h1 : NumFieldFormHeightCond_4) :
    ComputableComputableCond_15 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computableCond_59 _ (computableCond_7 A hA)).1, computableCond_32 hW hU h1⟩
/-- 由oneLePowExfalso推出ComputableCond_20。 -/
theorem computableCond_84 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A)
    (hZImpl : UnivGcdCond_7) (h2 : UnivGcdCond_6) : ComputableCond_20 (arithmeticRoth_49 (kappa40 A)) :=
  oneLePowExfalso (computableCond_136 hS) hZImpl h2
/-- 由hS推出ComputableCond_31。 -/
theorem computableCond_50 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A)
    (hZImpl : UnivGcdCond_7) (h2 : UnivGcdCond_6) : ComputableCond_31 :=
  fun n => ⟨_, computableCond_84 hS hZImpl h2 n⟩
/-- 由hA推出该结论。 -/
theorem computableCond_25 (h : ComputableComputableCond) (hZImpl : UnivGcdCond_7) (h2 : UnivGcdCond_6) :
    ComputableComputableCond_9 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computableCond_59 _ (computableCond_7 A hA)).2, computableCond_84 hW hZImpl h2⟩
/-- 由corollariesExp推出UnivGcdCond_3。 -/
theorem corollariesExp_2 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A)
    (hZImpl : UnivGcdCond_7) (h2 : UnivGcdCond_6) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.UnivGcdCond_3 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40 A n 1 t)) :=
  corollariesExp (computableCond_136 hS) hZImpl h2 n t hn
/-- 由maxMaxLt推出CorollariesCond_264。 -/
theorem arithmeticRoth_122 : CorollariesCond_264 := maxMaxLt
/-- 由mulEqZeroAbsurd推出ComputableCond_10。 -/
theorem computableCondAlgebraMap {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A) :
    ComputableCond_10 (algebraMapAux_16 (kappa40 A) arithmeticRoth_27) :=
  algebraMapAux_57 (mulEqZeroAbsurd (computableCond_136 hS)
      cardCond_49 addDivDivLeDivOfNonnegRight_2) finrankCastPos_3
    evalCoeffAux consAux_5 sqrtSqrtNonneg unfoldLogNonneg
/-- 由hS推出ComputableCond_71。 -/
theorem computableCond_66 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A) : ComputableCond_71 :=
  fun n e d => ⟨_, computableCondAlgebraMap hS n e d⟩
/-- 用归纳法证明幂恒等式。 -/
private theorem powEqRec_2 (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]
/-- 由hstepA推出Computable。 -/
private theorem computableGt_7 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have hstepA : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) hstepA.to₂).of_eq fun a => (powEqRec_2 (f a) (g a)).symm
/-- 由定义得Computable。 -/
theorem computableAux_12 : Computable arithmeticRoth_27 := by
  have h6Aux : Computable fun d : ℕ => 6 ^ d := computableGt_7 (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) h6Aux) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := computableGt_7 hb Primrec.succ.to_comp
  have hc : Computable arithmeticRoth_76 :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl
/-- 由hA推出该结论。 -/
theorem computableCondComputable (h : ComputableComputableCond) : ComputableComputableCond_7 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, algebraMapComputable _ arithmeticRoth_27 (computableCond_7 A hA) computableAux_12,
    computableCondAlgebraMap hW⟩
/-- 由keyLog推出ComputableCond_45。 -/
theorem computableCond_55 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A) :
    ComputableCond_45 (arithmeticRoth_68 (kappa40 A)) :=
  keyLog (computableCond_136 hS) finrankFinrankPos_16 unfoldLogNonneg
/-- 由hn推出ComputableCond_64。 -/
theorem computableCond_47 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A) : ComputableCond_64 :=
  fun n d t hn => ⟨_, computableCond_55 hS n d t hn⟩
/-- 由hA推出该结论。 -/
theorem computableCond_40 (h : ComputableComputableCond) : ComputableComputableCond_8 := by
  obtain ⟨A, hA, hW⟩ := h
  exact primrecNatAdd_3 ⟨_, computableCond_7 A hA, computableCond_136 hW⟩
    finrankFinrankPos_16 unfoldLogNonneg
end Arithmetic.Roth.Subspace
end
end

/- P.M94934 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求affineHeightDim的上界。 -/
def NumFieldSubmodCond_2 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), IsRigid L U → affineHeightDim U ≤ (4 : ℝ) ^ n * n * (listHeight L + n)
/-- 要求两项条件等条件至少一项成立。 -/
def NumFieldFinrankCond_261 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceAux_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t : ℝ) * prodMemF L T < affHt x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), IsRigid L U ∧ x ∈ U
/-- 要求kappa38。 -/
def ArithRothCond_53 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ), NumFieldFinitePlaceCond_7 →
    NumFieldFinrankCond_30 C₃ → NumFieldFinrankCond_34 C₇ → NumFieldFinrankCond_52 Cₛ → NumFieldFinrankCond_42 naturalAux_49 → NumFieldFinrankCond_172 G →
    NumFieldFinrankCond_261 (kappa38 G C₃ C₇ Cₛ naturalAux_49)
/-- 取arithmeticRoth_64为4 ^ n * (n + 1) ^ 2。 -/
def arithmeticRoth_64 (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2
/-- 由多项式不等式推出ArithRothCond_10。 -/
theorem listHeightUnfold_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : NumFieldFinrankCond_261 A)
    (nhdsAux : NumFieldSubmodCond_2) (hN : NumFieldSubmodCond_3) (hunitAux_7 : NumFieldAffineHeightCond_2) :
    ArithRothCond_10 A arithmeticRoth_64 := by
  intro n R d t hn K _ _ hd L T infinitePlaceAux_42 submoduleZMod_2 hF x hx hl hA
  have h7 : 0 ≤ listHeight L := (hunitAux_7.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (arithmeticRoth_64 n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold arithmeticRoth_64
    push_cast
    ring
  have degreeOfAux_2 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T infinitePlaceAux_42 submoduleZMod_2 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := hunitAux_7.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := nhdsAux n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by
      nlinarith [mul_nonneg (mul_nonneg hn0Aux hn0Aux) h7, mul_nonneg hn0Aux h7]
    calc affHt y ≤ affineHeightDim U := hyh
      _ ≤ 4 ^ n * n * (listHeight L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by ring
/-- 由schemeAux_22推出ArithRothCond_10。 -/
theorem arithmeticRoth_42 {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {naturalAux_49 : ℕ → ℕ} (hH : NumFieldFinrankCond_19 IsUnitSubmonoidCond) (argumentAux_4 : ArithRothCond_15) (schemeAux_22 : ArithRothCond_53) (h₁ : NumFieldFinitePlaceCond_7)
    (h₃ : NumFieldFinrankCond_30 C₃) (h₄ : NumFieldFinrankCond_39 finitePlace_24) (hCB : MatrixMatrixCond_5) (hclosedAux_2 : AbsValMatrixCond_3)
    (hDU : AbsValMaxCond) (argumentAux_12 : NumFieldLinearIndependent_2) (h₇ : NumFieldFinrankCond_34 C₇) (nhdsAux : NumFieldSubmodCond_2)
    (hN : NumFieldSubmodCond_3) (hS : NumFieldFinrankCond_52 Cₛ) (hP : NumFieldFinrankCond_42 naturalAux_49) (hunitAux_7 : NumFieldAffineHeightCond_2) :
    ArithRothCond_10 (matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49) arithmeticRoth_64 :=
  listHeightUnfold_2 (schemeAux_22 _ C₃ C₇ Cₛ naturalAux_49 h₁ h₃ h₇ hS hP (argumentAux_4 IsUnitSubmonoidCond C₃ finitePlace_24 hH h₃ h₄ hCB hclosedAux_2 hDU argumentAux_12))
    nhdsAux hN hunitAux_7
/-- 由定义得ComputableCond_19。 -/
theorem computableCond_6 {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {naturalAux_49 : ℕ → ℕ}
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableAux_143 : Computable naturalAux_49)
    (hH : NumFieldFinrankCond_19 IsUnitSubmonoidCond) (argumentAux_4 : ArithRothCond_15) (schemeAux_22 : ArithRothCond_53) (h₁ : NumFieldFinitePlaceCond_7)
    (h₃ : NumFieldFinrankCond_30 C₃) (h₄ : NumFieldFinrankCond_39 finitePlace_24) (hCB : MatrixMatrixCond_5) (hclosedAux_2 : AbsValMatrixCond_3)
    (hDU : AbsValMaxCond) (argumentAux_12 : NumFieldLinearIndependent_2) (h₇ : NumFieldFinrankCond_34 C₇) (nhdsAux : NumFieldSubmodCond_2)
    (hN : NumFieldSubmodCond_3) (hS : NumFieldFinrankCond_52 Cₛ) (hP : NumFieldFinrankCond_42 naturalAux_49) (hunitAux_7 : NumFieldAffineHeightCond_2) :
    ComputableCond_19 :=
  ⟨fun p => matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 p.1 p.2.1 p.2.2.1 p.2.2.2, arithmeticRoth_64,
    computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableAux_143 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (coeffMemW (computableGtPow (computableGtC 4) Computable.id) (computableGtPow (coeffEq Computable.id (computableGtC 1)) (computableGtC 2))).of_eq
      fun _ => rfl,
    arithmeticRoth_42 hH argumentAux_4 schemeAux_22 h₁ h₃ h₄ hCB hclosedAux_2 hDU argumentAux_12 h₇ nhdsAux hN hS hP hunitAux_7⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M19196 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 要求affHt的上界。 -/
def NumFieldFinrankCond_142 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCond L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (idealAbsNorm T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (logDiscr_5 K h₁ + S₀) ≤ h →
      affHt (dim4 (castLEAux x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)
/-- 要求kappa37。 -/
def ArithRothCond_7 : Prop :=
  ∀ (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ), NumFieldFinrankCond_25 IsUnitSubmonoidCond → NumFieldFinrankCond_30 C₃ →
    NumFieldFinrankCond_39 finitePlace_24 → MatrixMatrixCond_5 → AbsValMatrixCond_3 → AbsValMaxCond → NumFieldLinearIndependent_2 → NumFieldFinrankCond_142 (kappa37 IsUnitSubmonoidCond C₃ finitePlace_24)
/-- 取arithmeticRoth_21为4 ^ n * n * (n + 1)。 -/
def arithmeticRoth_21 (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)
/-- 要求ComputableCond_11。 -/
def ComputableCondArithRoth : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ), NumFieldFinitePlaceCond_7 →
    NumFieldFinrankCond_30 C₃ → NumFieldFinrankCond_34 C₇ → NumFieldSubmodCond_2 → NumFieldSubmodCond_3 → NumFieldFinrankCond_52 Cₛ → NumFieldFinrankCond_42 naturalAux_49 →
    NumFieldFinrankCond_142 G → ComputableCond_11 (kappa38 G C₃ C₇ Cₛ naturalAux_49) arithmeticRoth_21
/-- 要求NoVanishingSubsum。 -/
def NumFieldSubmodCond_8 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    IsRigid (succAux (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ NoVanishingSubsum x
/-- 要求ComputableCond_6。 -/
def ComputableCondCond_2 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ), NumFieldFinitePlaceCond_7 →
    NumFieldFinrankCond_30 C₃ → NumFieldFinrankCond_34 C₇ → NumFieldFinrankCond_42 naturalAux_49 → NumFieldFinrankCond_142 G → NumFieldSubmodCond_8 →
    ComputableCond_6 fun n d t => kappa38 G C₃ C₇ (fun _ _ _ => 0) naturalAux_49 n (n + 1) d t
end Arithmetic.Roth.Subspace
end
end

/- P.M06045 -/
/- 把所有局部估计代入逐次极小值的不等式，分离判别式、维数与高度产生的项。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
open Matrix hiding zpow_neg
set_option maxHeartbeats 1600000 in
/-- 分情形证明ArithRothCond_7。 -/
theorem lamLogDiscr_2 : ArithRothCond_7 := by
  intro IsUnitSubmonoidCond C₃ finitePlace_24 hH hM hE hCB hclosedAux_2 hDU argumentAux_12 n R d s u hn K _ _ hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt a b x lam
    hminAux h S₀ hCard4 hb hV k hk hk1Aux hMatBd hG
  classical
  set X := logDiscr_5 K h₁ + S₀ with hX
  set smCompletion : ℝ := (kappa37 IsUnitSubmonoidCond C₃ finitePlace_24 n R d s u : ℝ) with hOneLeMul_4
  set realAux_131 := IsUnitSubmonoidCond (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with orderEmbOfFinAux
  have hd1Aux : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have hd0Aux : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hT0Aux : 0 ≤ Real.log (idealAbsNorm T) := by
    apply Real.log_nonneg
    unfold idealAbsNorm
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hOneLeSz : 1 ≤ logDiscr_5 K h₁ := by simp only [logDiscr_5]; linarith
  have hLogDiscrEq_2 : h₁ ≤ X := by simp only [hX, logDiscr_5]; linarith
  have hLogDiscrEq : logDiscr_5 K h₁ ≤ X := by simp only [hX]; linarith
  have hOrderEmbOfFin_2 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hValuePos_31 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have hCastNonnegEq_9 : (0 : ℝ) ≤ finitePlace_24 n R d := Nat.cast_nonneg _
  have hCastNonnegEq_13 : (0 : ℝ) ≤ realAux_131 := Nat.cast_nonneg _
  have hfac1 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hR0Aux : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hAppendEqBy : ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + realAux_131) ≤ smCompletion := by
    have hsum : (realAux_131 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (IsUnitSubmonoidCond (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (IsUnitSubmonoidCond (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + realAux_131)
        ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (IsUnitSubmonoidCond (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = smCompletion := by
          simp only [hOneLeMul_4, kappa37]
          push_cast
          ring
  have hAddEq_40 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + finitePlace_24 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAddEq_40 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have hFactorialEqBy_3 : ((n.factorial : ℝ) + 1) * realAux_131 ≤ smCompletion := by
    refine le_trans ?_ hAppendEqBy
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * realAux_131 ≤ ((n.factorial : ℝ) + 1) * (1 + realAux_131) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + realAux_131)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have hOrderEmbOfFin : ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ smCompletion := by
    refine le_trans ?_ hAppendEqBy
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + realAux_131) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + realAux_131)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have hFactorialEqBy_4 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) ≤ smCompletion := by
    refine le_trans ?_ hAppendEqBy
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + realAux_131) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have a4A : (1 : ℝ) ≤ 1 + realAux_131 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1)
        = (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + realAux_131)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have hG1Aux : 1 ≤ smCompletion := le_trans hP2 hOrderEmbOfFin
  have hGX : smCompletion * X ≤ h := hG
  have hMvPolyEq_7 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) hG1Aux) hGX
  have listHeightLog : 0 < h := by linarith
  have hn0Aux : 0 < n := by omega
  have hmono : Monotone lam := hminAux.monotoneLam
  have hx0 := (hminAux.2 ⟨0, hn0Aux⟩).1
  have hLamNonneg_2 := expLeInfMatrix hclosedAux_2 hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt.1 b (h + S₀) hb (x ⟨0, hn0Aux⟩) hx0.1
    (hminAux.1.ne_zero _)
  rw [← (hminAux.2 ⟨0, hn0Aux⟩).2.1, hd] at hLamNonneg_2
  have hExpPos : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have hLamEqLtOfLtOfLe_2 : 0 < lam ⟨0, hn0Aux⟩ := lt_of_lt_of_le hExpPos hLamNonneg_2
  have hLamEq_14 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le hLamEqLtOfLtOfLe_2 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have hLogEqLogNonneg_49 : 0 ≤ Real.log n.factorial := Real.log_nonneg hfac1
  have hLogBound_70 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, hn0Aux⟩) := by
    have := Real.log_le_log hExpPos hLamNonneg_2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have hLogEq_79 : ∀ i, Real.log (lam ⟨0, hn0Aux⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log hLamEqLtOfLtOfLe_2 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set logLam_2 := ∑ i, Real.log (lam i) with hLEqLog
  have hMk := hM n R d K hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt a b x lam hminAux
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (hLamEq_14 i).ne')] at hMk
  have hVMemL : (d : ℝ) * logLam_2 + infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b ≤ C₃ n R d * logDiscr_5 K h₁ :=
    (abs_le.mp hMk).2
  have hLogDiscrEqBy_2 : logLam_2 ≤ R * h + S₀ + C₃ n R d * logDiscr_5 K h₁ := by
    have h2 : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤ d * (C₃ n R d * logDiscr_5 K h₁) :=
      le_mul_of_one_le_left (mul_nonneg hValuePos_31 (by linarith)) hd1Aux
    have : (d : ℝ) * logLam_2 ≤ d * (R * h + S₀ + C₃ n R d * logDiscr_5 K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hSubEq_9 : k - 1 < n := by omega
  set completionE := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, hSubEq_9⟩) with completionEqLog
  have hInr : Real.log (idealAbsNorm T) / d + h / ((s : ℝ) + 1) ≤ completionE := hMatBd
  have hMatrixBound_10 : h / ((s : ℝ) + 1) ≤ completionE := by linarith [div_nonneg hT0Aux hd0Aux]
  have hCompletionEqPos : 0 ≤ completionE := le_trans (div_nonneg listHeightLog.le (by positivity)) hMatrixBound_10
  obtain ⟨g, π, hByEq_31, hSubmodZModLam, hMatrixPolyBound⟩ := hE n R d K hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt a b x lam hminAux
  have hSumEq_12 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, ht0Aux, hgjAux⟩ := hSubmodZModLam j
      exact ⟨t, ht0Aux, hgjAux⟩
  have hDimEqEq := dimEq_7 hSumEq_12 k hk.le
  obtain ⟨ξ, y, hValueNeZero_17, hOrderEmbOfFin_3, hOrderEmbOfFin_4, hGt_13, hyJImpl⟩ :=
    argumentAux_12 K n k hk g (linearIndependentAux_3 hminAux.1 hSumEq_12)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (hByEq_31 j).1 i
  have hIsIntegralEq_2 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, hJA, -, hyc⟩ := hyJImpl c
    rw [hyc]
    exact isIntegralDet _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, hIsIntegralEq_2 c i⟩
  have hIntervalIntegrableEqBy : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have hOnePointDistinct : ∀ w, (oneMod19 L (infinitePlaceAux_42 w)).det ≠ 0 := fun w => detNeZero_5 (hLinearIndependentGt.1 w)
  have hMatrixEq_5 : ∀ v ∈ T, (oneMod19 L (submoduleZMod_2 v)).det ≠ 0 :=
    fun v hvAux => detNeZero_5 (hLinearIndependentGt.2 v hvAux)
  let expSymElim : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (cardFin n (n - k) I a)) = expSymElim
  let rat : ℝ := lam ⟨k - 1, hSubEq_9⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let valLePow : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (cardFin n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (cardFin n (n - k) I j))) * F w I)
  have hIsRatEq : 0 < rat := div_pos (hLamEq_14 _) (hLamEq_14 _)
  have hRatEqDivLeOne : rat ≤ 1 := (div_le_one (hLamEq_14 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact hIsRatEq
    · exact one_pos
  have hbd0 : ∀ w I, 0 < valLePow w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (cardFin n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => hLamEq_14 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (cardFin n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (injectiveAux_41 n (n - k) I)
  have hwy : ∀ w I c, w ((matrixAux_120 (n - k) (oneMod19 L (infinitePlaceAux_42 w)) *ᵥ y c) I) ≤ valLePow w I := by
    intro w I c
    obtain ⟨J, hJA, range117, hyc⟩ := hyJImpl c
    rw [hyc, ← (hCB K n (n - k) (oneMod19 L (infinitePlaceAux_42 w)) (oneMod19 L (infinitePlaceAux_42 w))).2.2]
    have hdetAux := hclosedAux_2 K w.1 (n - k)
      (Matrix.of fun a b' => (oneMod19 L (infinitePlaceAux_42 w) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I a))
      (fun a => Real.exp (b w (cardFin n (n - k) I a)))
      (fun a => lam ((π w).symm (cardFin n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin hJA b'))
      (Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (hLamEq_14 _).le)
      (fun _ => (hLamEq_14 _).le) (fun a b' => by
        have h1 := hMatrixPolyBound w ((π w).symm (cardFin n (n - k) I a)) (J.orderEmbOfFin hJA b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have hMinLam : min (∏ a, lam ((π w).symm (cardFin n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin hJA b')) ≤
        (∏ a, lam ((π w).symm (cardFin n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (cardFin n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (cardFin n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ expSymElim, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (cardFin n (n - k) I a)) = expSymElim := hc
        have key := orderEmbOfFinLeProd hkp hk1Aux hp1 lam (fun i => (hLamEq_14 i).le) hmono J hJA
          range117
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (hLamEq_14 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (dim4 (fun b' => oneMod19 L (infinitePlaceAux_42 w) *ᵥ g (J.orderEmbOfFin hJA b')) I)
        = w.1 (Matrix.of fun a b' =>
            (oneMod19 L (infinitePlaceAux_42 w) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I a)).det := rfl
      _ ≤ _ := hdetAux
      _ ≤ valLePow w I := by
        simp only [valLePow]
        gcongr
  have hLogEq_52 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos hIsRatEq.le hRatEqDivLeOne
    · simp
  have hLogEq_91 : ∀ w I, Real.log (valLePow w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) + ∑ j, b w (cardFin n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hEImpl : Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (cardFin n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (cardFin n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => hLamEq_14 _).ne'
    simp only [valLePow]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf hEImpl) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf hEImpl) hP1, Real.log_mul hf hEImpl, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (cardFin n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (cardFin n (n - k) I j)))
        (fun j _ => (hLamEq_14 _).ne')]
    simp only [Real.log_exp]
    ring
  have hMvPolyEval : ∀ w, ∑ I, Real.log (F w I) ≤ -completionE := fun w => by
    let S : Finset (Fin n) := expSymElim.map (π w).toEmbedding
    have hCardEqSub : expSymElim.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, hCardEqSub]
    have hr : cardFin n (n - k) (cardAux_11 n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [cardFin]
    have hc : cond w (cardAux_11 n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (cardFin n (n - k) (cardAux_11 n (n - k) ⟨S, hS⟩) a)) = expSymElim
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => hLogEq_52 w I
    have h2 : Real.log (F w I₀) = -completionE := by
      simp only [F, hI₀, ↓reduceIte, rat, completionEqLog]
      rw [← inv_div, Real.log_inv]
    linarith
  have hLogBound_40 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) ≤
      logLam_2 - k * Real.log (lam ⟨0, hn0Aux⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (cardFin n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = logLam_2 :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, hn0Aux⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, hn0Aux⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, hn0Aux⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hLogEq_79 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have hExpBound_13 : ∀ w I, ∑ j, b w (cardFin n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (cardFin n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have canonicalHeights_8 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogEq_78 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have hknAux : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ finitePlace_24 n R d * logDiscr_5 K h₁ := mul_nonneg hCastNonnegEq_9 (by linarith)
  have hLogDiscrEqMulNonneg : (0 : ℝ) ≤ C₃ n R d * logDiscr_5 K h₁ := mul_nonneg hValuePos_31 (by linarith)
  have hLogFactorial_2 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (finitePlace_24 n R d * logDiscr_5 K h₁) +
      C₃ n R d * logDiscr_5 K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left hLogDiscrEq_2 (Nat.cast_nonneg _)
    have q6 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have q1A : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have hAddEq_48 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hknAux (by linarith)
    have q2A : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right hAddEq_48 hA) (mul_le_mul_of_nonneg_left q1A (by positivity))
    have hZImpl := factorialBound_11 n d (C₃ n R d) (finitePlace_24 n R d) (by omega)
    have q3A : (n : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤ n * (finitePlace_24 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogDiscrEq hCastNonnegEq_9) (Nat.cast_nonneg _)
    have q4A : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left hLogDiscrEq hValuePos_31
    have q5 : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left hOrderEmbOfFin_2 (by positivity)
    have setoidAux_19 : (((n : ℝ) + 1) + n.factorial + n * finitePlace_24 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ smCompletion * X :=
      mul_le_mul_of_nonneg_right (hZImpl.trans hOrderEmbOfFin) (by linarith)
    linarith
  have hIdealEqBy : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) listHeightLog
  have hLogEq_72 : ∀ w I, Real.log (valLePow w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [hLogEq_91]
    have e2 : ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤ n * (finitePlace_24 n R d * logDiscr_5 K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have e6 : (k : ℝ) * (-(Real.log (lam ⟨0, hn0Aux⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0Aux
    linarith [hExpBound_13 w I, hLogBound_40 w I, hLogEq_52 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with hJA
  have hJne : J ≠ 0 := hIdealEqBy.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (valLePow w I) / J
  have hexpAux : ∀ w I, Real.exp (c w I * J) = valLePow w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ hJne, Real.exp_log (hbd0 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one hIdealEqBy).mpr (hLogEq_72 w I)
  have hper : ∀ w, ∑ I, Real.log (valLePow w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 - completionE := fun w => by
    rw [Finset.sum_congr rfl fun I _ => hLogEq_91 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sumEq_62 hp1 (b w)
    have e3A : ∑ r, Real.log (lam ((π w).symm r)) = logLam_2 :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 := by
      rw [← e3A]
      exact sumEq_62 hp1 fun r => Real.log (lam ((π w).symm r))
    have := hMvPolyEval w
    linarith
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (cardFin n (n - k) I j)
  have hLogEq_21 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (cardFin n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sumEq_62 hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, idealAbsNorm_2]
    rw [hs]
    ring
  have hInfinitePlaceMult : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (valLePow w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ hJne]
  have hExpBound_14 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (valLePow w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) + ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 - completionE) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (valLePow w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) + ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 - completionE) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmult] at hsum
    linarith [hsum]
  have hInfMatrixEqMult : infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := rfl
  have hLogFactorial : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) ≤ n.factorial * (1 + finitePlace_24 n R d * logDiscr_5 K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast factorialBound_8 (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have e3A : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have inlInr : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have e4 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 inlInr) e1
    have e5 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e3A inlInr) e1
    have e6 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤
        n.factorial * (finitePlace_24 n R d * logDiscr_5 K h₁) := mul_le_mul_of_nonneg_right e5 hCs
    linarith
  have hmle : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      factorialBound_8 (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have e3A : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans e3A
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left hLogFactorial hd0Aux
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
          n.factorial * (C₃ n R d * logDiscr_5 K h₁) := mul_le_mul_of_nonneg_right hmle hLogDiscrEqMulNonneg
      have f3A : (n.factorial : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
          d * (n.factorial * (C₃ n R d * logDiscr_5 K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hLogDiscrEqMulNonneg) hd1Aux
      have f4 : 1 + finitePlace_24 n R d * logDiscr_5 K h₁ + C₃ n R d * logDiscr_5 K h₁ ≤
          ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left hLogDiscrEq hCastNonnegEq_9, mul_le_mul_of_nonneg_left hLogDiscrEq hValuePos_31]
      have f5 : (d : ℝ) * (n.factorial * (1 + finitePlace_24 n R d * logDiscr_5 K h₁ + C₃ n R d * logDiscr_5 K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f4 (by positivity)) hd0Aux
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X))) ≤
        d * (smCompletion * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFactorialEqBy_4 (by linarith : (0 : ℝ) ≤ X))
        hd0Aux
      linarith
    have e3A : (d : ℝ) * (smCompletion * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX hd0Aux
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have hAddEq_39 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have hMult : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (idealAbsNorm T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [hInfinitePlaceMult, hLogEq_21, hAddEq_39]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [hJA]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have hs0Impl : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ hs0Impl]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (idealAbsNorm T) ≤ d * completionE := by
      have e1 := mul_le_mul_of_nonneg_left hInr hd0Aux
      have e2 : (d : ℝ) * (Real.log (idealAbsNorm T) / d) = Real.log (idealAbsNorm T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have contMap : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have sgAux2 := mul_le_mul_of_nonneg_left hVMemL hm0
    rw [hInfMatrixEqMult] at sgAux2
    linarith [hExpBound_14, g1, g2, contMap, sgAux2]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - logIdeal_3 T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := logLeLogIdeal T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (arithmeticRoth_3 (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) (finFunctionFinEquiv (submoduleZMod_2 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v hvAux I c'
    rw [matrixEq_186 hCB L hIntervalIntegrableEqBy (n - k) (submoduleZMod_2 v) (hMatrixEq_5 v hvAux)]
    obtain ⟨J, hJA, -, hyc⟩ := hyJImpl c'
    change v ((matrixAux_120 (n - k) (oneMod19 L (submoduleZMod_2 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (oneMod19 L (submoduleZMod_2 v)) (oneMod19 L (submoduleZMod_2 v))).2.2]
    have hdetAux := hDU K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (oneMod19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I i))
      (fun i => idealAbsNorm_2 v ^ (-(a v (cardFin n (n - k) I i) : ℤ)))
      (fun i b' => (hByEq_31 (J.orderEmbOfFin hJA b')).2 v hvAux _)
    calc v (dim4 (fun b' => oneMod19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJA b')) I)
        = v.1 (Matrix.of fun i b' =>
            (oneMod19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I i)).det := rfl
      _ ≤ _ := hdetAux
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [idealAbsNorm_2, zpow_neg, zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hFieldTermLeMul : (IsUnitSubmonoidCond (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      logDiscr_3 (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ J := by
    have hPowEq_120 : (IsUnitSubmonoidCond (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = realAux_131 := by
      rw [Nat.choose_symm hk.le]
    rw [hPowEq_120]
    have hB : maxHouse (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) * h₁) :=
      maxHouseLeFactorial hL hh₁ (n - k)
    have hB1 : 1 ≤ maxHouse (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) := le_max_left _ _
    have hLogBound_43 : Real.log (maxHouse (matrixAux_302 L hIntervalIntegrableEqBy (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) hLogDiscrEq_2 hh₁ (Nat.cast_nonneg _)
    have hnfImpl : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have permAux_12 : logDiscr_3 (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold logDiscr_3
      have q6 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have hSubmodEq_4 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right hnfImpl (by linarith)
      have matrixGt_5 : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, logDiscr_5]
        linarith
      linarith
    calc (realAux_131 : ℝ) * logDiscr_3 (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ realAux_131 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left permAux_12 hCastNonnegEq_13
      _ = 2 * (((n.factorial : ℝ) + 1) * realAux_131) * X := by ring
      _ ≤ 2 * smCompletion * X := by
          have := mul_le_mul_of_nonneg_right hFactorialEqBy_3 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [hJA]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this listHeightLog.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (subBound_16 hk hk1Aux)
    K hd (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) (matrixNeZero_12 L hIntervalIntegrableEqBy (n - k)) T
    (fun w => finFunctionFinEquiv (infinitePlaceAux_42 w)) (fun v => finFunctionFinEquiv (submoduleZMod_2 v)) y' hOrderEmbOfFin_4 c a' J hc1
    (fun w I c' => by
      rw [hexpAux, matrixEq_186 hCB L hIntervalIntegrableEqBy (n - k) (infinitePlaceAux_42 w) (hOnePointDistinct w)]
      exact hwy w I c')
    hfin hvol hFieldTermLeMul ξ hValueNeZero_17 hGt_13
  rw [hOrderEmbOfFin_3, hDimEqEq] at hres
  exact hres
end Arithmetic.Roth.Subspace
end
end

/- P.M47743 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 逐点定义kappa39。 -/
def kappa39 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 IsUnitSubmonoidCond C₃ finitePlace_24) C₃ C₇ (fun _ _ _ => 0) naturalAux_49 n (n + 1) d t
/-- 由hE推出ComputableCond_11。 -/
theorem computableCond_4 {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalAux_49 : ℕ → ℕ}
    (hH : NumFieldFinrankCond_25 IsUnitSubmonoidCond) (hG : ArithRothCond_7) (hE : ComputableCondArithRoth)
    (h1 : NumFieldFinitePlaceCond_7) (h3 : NumFieldFinrankCond_30 C₃) (he : NumFieldFinrankCond_39 finitePlace_24) (hcb : MatrixMatrixCond_5) (hdm : AbsValMatrixCond_3)
    (hdu : AbsValMaxCond) (hw : NumFieldLinearIndependent_2) (h7 : NumFieldFinrankCond_34 C₇) (hrh : NumFieldSubmodCond_2) (hn : NumFieldSubmodCond_3)
    (hs : NumFieldFinrankCond_52 Cₛ) (hp : NumFieldFinrankCond_42 naturalAux_49) : ComputableCond_11 (matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49) arithmeticRoth_21 :=
  hE _ C₃ C₇ Cₛ naturalAux_49 h1 h3 h7 hrh hn hs hp (hG IsUnitSubmonoidCond C₃ finitePlace_24 hH h3 he hcb hdm hdu hw)
/-- 由线性关系推出ComputableCond_12。 -/
theorem computableCondGtMax_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : ComputableCond_11 A B)
    (hF : NumFieldAffineHeightCond_2) : ComputableCond_12 fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have hL0Aux : 0 ≤ listHeight L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have hmAImpl : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hmBImpl : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight L ≤ listHeightLog L := by unfold listHeightLog; linarith
  have hh1Impl : 0 ≤ listHeightLog L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 hyBAux => hy y hy0 ?_) ?_ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt
  · calc affHt y ≤ (B n : ℝ) * (1 + listHeight L) := hyBAux
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * listHeightLog L :=
        mul_le_mul hmBImpl hh (by linarith) (hB0.trans hmBImpl)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmAImpl hh1Impl) hA
/-- 由hH推出ComputableCond_12。 -/
theorem computableCondGtMax {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalAux_49 : ℕ → ℕ}
    (hH : NumFieldFinrankCond_25 IsUnitSubmonoidCond) (hG : ArithRothCond_7) (hE : ComputableCondArithRoth)
    (h1 : NumFieldFinitePlaceCond_7) (h3 : NumFieldFinrankCond_30 C₃) (he : NumFieldFinrankCond_39 finitePlace_24) (hcb : MatrixMatrixCond_5) (hdm : AbsValMatrixCond_3)
    (hdu : AbsValMaxCond) (hw : NumFieldLinearIndependent_2) (h7 : NumFieldFinrankCond_34 C₇) (hrh : NumFieldSubmodCond_2) (hn : NumFieldSubmodCond_3)
    (hs : NumFieldFinrankCond_52 Cₛ) (hp : NumFieldFinrankCond_42 naturalAux_49) (hF : NumFieldAffineHeightCond_2) :
    ComputableCond_12 fun n R d t => max (matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 n R d t) (arithmeticRoth_21 n) :=
  computableCondGtMax_2
    (computableCond_4 hH hG hE h1 h3 he hcb hdm hdu hw h7 hrh hn hs hp) hF
/-- 由hE推出ComputableCond_6。 -/
theorem computableCond_2 {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ : ℕ → ℕ → ℕ → ℕ} {naturalAux_49 : ℕ → ℕ}
    (hH : NumFieldFinrankCond_25 IsUnitSubmonoidCond) (hG : ArithRothCond_7) (hE : ComputableCondCond_2)
    (h1 : NumFieldFinitePlaceCond_7) (h3 : NumFieldFinrankCond_30 C₃) (he : NumFieldFinrankCond_39 finitePlace_24) (hcb : MatrixMatrixCond_5) (hdm : AbsValMatrixCond_3)
    (hdu : AbsValMaxCond) (hw : NumFieldLinearIndependent_2) (h7 : NumFieldFinrankCond_34 C₇) (hp : NumFieldFinrankCond_42 naturalAux_49)
    (hsub : NumFieldSubmodCond_8) : ComputableCond_6 (kappa39 IsUnitSubmonoidCond C₃ finitePlace_24 C₇ naturalAux_49) :=
  hE _ C₃ C₇ naturalAux_49 h1 h3 h7 hp (hG IsUnitSubmonoidCond C₃ finitePlace_24 hH h3 he hcb hdm hdu hw) hsub
end Arithmetic.Roth.Subspace
end
end

/- P.M12232 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix Finset
/-- 用外延性验证dim4恒等式。 -/
theorem dimEqDet_3 {R : Type} [CommRing R] {n s : ℕ} (v u : Fin s → Fin n → R) :
    dim4 v ⬝ᵥ dim4 u = (of fun a b => v a ⬝ᵥ u b).det := by
  have h : (of fun a b => v a ⬝ᵥ u b : Matrix (Fin s) (Fin s) R) =
      (of fun a i => v a i : Matrix (Fin s) (Fin n) R) * (of fun i b => u b i) := by
    ext a b
    simp [Matrix.mul_apply, dotProduct]
  rw [h, detEqSubmatrix, dotProduct]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← det_transpose]
  rfl
/-- 改写后证明两项恒等式。 -/
theorem linearMapPiApplyEqSumUnivGt {K : Type} [Field K] {n : ℕ} (f : (Fin n → K) →ₗ[K] K)
    (z : Fin n → K) : f z = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ z := by
  rw [LinearMap.pi_apply_eq_sum_univ f z, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
/-- 改写后证明所需的y存在。 -/
theorem valueNeZero_293 {K : Type} [Field K] {n : ℕ} {T : Submodule K (Fin n → K)}
    {z : Fin n → K} (hz : z ∉ T) : ∃ y : Fin n → K, (∀ w ∈ T, y ⬝ᵥ w = 0) ∧ y ⬝ᵥ z ≠ 0 := by
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun w hw => ?_, ?_⟩
  · rw [← linearMapPiApplyEqSumUnivGt]
    have hmapAux : f w ∈ T.map f := Submodule.mem_map_of_mem hw
    rwa [hf, Submodule.mem_bot] at hmapAux
  · rwa [← linearMapPiApplyEqSumUnivGt]
/-- 逐点验证所需的F存在。 -/
theorem existsMulVecLinSingle {K : Type} [Field K] {n k : ℕ} {u : Fin k → Fin n → K}
    (hu : LinearIndependent K u) :
    ∃ F : Fin k → Fin n → K, ∀ a b, F a ⬝ᵥ u b = if a = b then 1 else 0 := by
  classical
  let φ : (Fin k → K) →ₗ[K] (Fin n → K) := (of fun i b => u b i).mulVecLin
  have hφ : ∀ b, φ (Pi.single b 1) = u b := by
    intro b
    ext i
    simp [φ, mulVec, dotProduct, Pi.single_apply]
  have hkerAux : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have h0 : ∑ b, g b • u b = 0 := by
      ext i
      have hi := congrFun hg i
      simp only [φ, mulVecLin_apply, mulVec, dotProduct, of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    funext b
    exact Fintype.linearIndependent_iff.mp hu g h0 b
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective hkerAux
  refine ⟨fun a i => ψ (fun j => if i = j then 1 else 0) a, fun a b => ?_⟩
  have h1 : ψ (u b) = Pi.single b 1 := by
    rw [← hφ b, ← LinearMap.comp_apply, hψ, LinearMap.id_apply]
  have h2 := linearMapPiApplyEqSumUnivGt ((LinearMap.proj a).comp ψ) (u b)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h2
  rw [← h2, h1, Pi.single_apply]
/-- 化简后证明乘积恒等式。 -/
theorem consAux_16 {K : Type} [Field K] {n : ℕ} (y : Fin n → K) (c : K)
    (z : Fin n → K) (hz : y ⬝ᵥ z = 0) (r : Fin (n + 1)) :
    succAux n r ⬝ᵥ (fun i => (c + y i) * z i) =
      (Fin.cons c (fun i => c + y i) : Fin (n + 1) → K) r * (succAux n r ⬝ᵥ z) := by
  cases r using Fin.cases with
  | zero =>
    have hz' : ∑ i, y i * z i = 0 := hz
    simp only [succAux, dotProduct, true_or, ite_true, one_mul, Fin.cons_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, hz', add_zero]
  | succ i =>
    simp [succAux, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
set_option maxHeartbeats 1500000 in
/-- 用归纳法证明所需的I存在。 -/
theorem hTtopFinrank {K : Type} [Field K] [NumberField K] {n : ℕ}
    {T : Submodule K (Fin n → K)} (hT : IsRigid (succAux (K := K) n) T) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∀ z ∈ T, ∑ i ∈ I, z i = 0 := by
  classical
  obtain ⟨_, hTtop, dualNumber_35⟩ := hT
  set u := finrankAux_2 T
  have hSpaceMemSubmod : ∀ b, u b ∈ T := fun b => (Module.finBasisOfFinrankEq K T rfl b).2
  have hspanA : Submodule.span K (Set.range u) = T := by
    have hr : Set.range u = T.subtype '' Set.range (Module.finBasisOfFinrankEq K T rfl) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, Module.Basis.span_eq, Submodule.map_subtype_top]
  obtain ⟨z, -, hz⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hTtop)
  obtain ⟨y, hyT, hyz⟩ := valueNeZero_293 hz
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 :=
    Function.ne_iff.mp fun h => hyz (by simp [h, dotProduct])
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => -y i)
  set t : Fin n → K := fun i => c + y i
  have ht : ∀ i, t i ≠ 0 := by
    intro i h
    have h' : c + y i = 0 := h
    exact hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by linear_combination -h'⟩)
  set u' : Fin (Module.finrank K T) → Fin n → K := fun b i => t i * u b i with hu'
  have hmem : dim4 u' ∈ submodAux_107 (succAux (K := K) n) (dim4 u) := by
    intro J hJA
    rw [dimAux_6, dimEqDet_3] at hJA ⊢
    have heq : (of fun a b => succAux n (J a) ⬝ᵥ u' b) =
        of fun a b => (Fin.cons c t : Fin (n + 1) → K) (J a) * (succAux n (J a) ⬝ᵥ u b) := by
      ext a b
      exact consAux_16 y c (u b) (hyT _ (hSpaceMemSubmod b)) (J a)
    have hcol := det_mul_column (fun a => (Fin.cons c t : Fin (n + 1) → K) (J a))
      (of fun a b => succAux (K := K) n (J a) ⬝ᵥ u b)
    simp only [of_apply] at hcol
    rw [heq, hcol, hJA, mul_zero]
  rw [dualNumber_35, Submodule.mem_span_singleton] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  have hLinearIndependentEqBy_11 : LinearIndependent K u' := by
    have hLinearIndependentEq_8 : LinearIndependent K u :=
      (Module.finBasisOfFinrankEq K T rfl).linearIndependent.map' T.subtype T.ker_subtype
    rw [Fintype.linearIndependent_iff] at hLinearIndependentEq_8 ⊢
    intro g hg
    apply hLinearIndependentEq_8 g
    ext i
    have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu'] at hi ⊢
    have hi' : t i * ∑ b, g b * u b i = 0 := by
      rw [Finset.mul_sum, ← hi]
      exact Finset.sum_congr rfl fun b _ => by ring
    exact (mul_eq_zero.mp hi').resolve_left (ht i)
  obtain ⟨F, hF⟩ := existsMulVecLinSingle hLinearIndependentEqBy_11
  have hinv : ∀ b, u' b ∈ T := by
    intro b
    by_contra hb
    obtain ⟨y', hMeasurableCondEq_6, hHyEq_3⟩ := valueNeZero_293 hb
    set v := Function.update F b y' with hvAux
    have h1 : dim4 v ⬝ᵥ dim4 u' = y' ⬝ᵥ u' b := by
      rw [dimEqDet_3]
      have hmat : (of fun a d => v a ⬝ᵥ u' d) = updateRow 1 b (fun d => y' ⬝ᵥ u' d) := by
        ext a d
        by_cases h : a = b
        · subst h
          simp [hvAux]
        · simp [hvAux, h, hF, Matrix.one_apply]
      rw [hmat, ← transpose_one, updateRow_transpose, det_transpose, ← cramer_apply, cramer_one,
        Module.End.one_apply]
    have h2 : dim4 v ⬝ᵥ dim4 u' = 0 := by
      rw [← hγ, dotProduct_smul, dimEqDet_3, smul_eq_mul,
        det_eq_zero_of_row_eq_zero b (fun d => by simp [hvAux, hMeasurableCondEq_6 _ (hSpaceMemSubmod d)]), mul_zero]
    exact hHyEq_3 (h1.symm.trans h2)
  have powLePowIffRightOfLtOne : ∀ w ∈ T, (fun i => t i * w i) ∈ T := by
    intro w hw
    rw [← hspanA] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      exact hinv b
    | zero =>
      convert T.zero_mem using 1
      ext i
      simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      convert T.add_mem h₁ h₂ using 1
      ext i
      simp [mul_add]
    | smul a w _ h =>
      convert T.smul_mem a h using 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hprodA : ∀ S : Finset K, ∀ w ∈ T, (fun i => (∏ s ∈ S, (t i - s)) * w i) ∈ T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w hw
      simpa using hw
    | insert s S hs ih =>
      intro w hw
      have h1 := ih w hw
      convert T.sub_mem (powLePowIffRightOfLtOne _ h1) (T.smul_mem s h1) using 1
      ext i
      simp only [Finset.prod_insert hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  set S := (Finset.univ.image t).erase (t i₀)
  set P₀ := ∏ s ∈ S, (t i₀ - s)
  have hMvPolyOptionEquivPoly : P₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  have hP : ∀ i, ∏ s ∈ S, (t i - s) = if t i = t i₀ then P₀ else 0 := by
    intro i
    split_ifs with h
    · rw [h]
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem t
        (Finset.mem_univ i)⟩) (sub_self _)
  refine ⟨Finset.univ.filter fun i => t i = t i₀, ⟨i₀, by simp⟩, fun w hw => ?_⟩
  have hzeroA := hyT _ (hprodA S w hw)
  have hexpAux : y ⬝ᵥ (fun i => (∏ s ∈ S, (t i - s)) * w i) =
      y i₀ * P₀ * ∑ i ∈ Finset.univ.filter fun i => t i = t i₀, w i := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i]
    split_ifs with h
    · have hy : y i = y i₀ := add_left_cancel (show c + y i = c + y i₀ from h)
      rw [hy]
      ring
    · simp
  rw [hzeroA] at hexpAux
  exact (mul_eq_zero.mp hexpAux.symm).resolve_left (mul_ne_zero hi₀ hMvPolyOptionEquivPoly)
/-- 改写后证明NumFieldSubmodCond_8。 -/
theorem succEmbMemUniv : NumFieldSubmodCond_8 := by
  intro n K _ _ T hT x _ hxTAux hValLeOne
  obtain ⟨I, hI, hIT⟩ := hTtopFinrank hT
  refine hValLeOne (I.map (Fin.succEmb n)) (hI.map) ?_ ?_
  · intro h
    have h0 : (0 : Fin (n + 1)) ∈ I.map (Fin.succEmb n) := h ▸ Finset.mem_univ 0
    simp only [Finset.mem_map, Fin.coe_succEmb] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact Fin.succ_ne_zero i hi
  · rw [Finset.sum_map]
    simpa using hIT _ hxTAux
end Arithmetic.Roth.Subspace
end
end
