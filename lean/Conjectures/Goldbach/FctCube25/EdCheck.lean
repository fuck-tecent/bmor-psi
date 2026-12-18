import Conjectures.Goldbach.FctCube25.EdTable

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Uses the Mathlib 4.36.0 port in Conjectures.Erdos.Oai14Beal.
变更：保留短基底归约和整数运算。以表的成员检验替代四次幂条件，不再预设原解高度。
-/
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Edwards

namespace Cube25.Ed
open OAI.NumberTheory.Beal.Edwards.Search

noncomputable section

/-- 一次比较所有的系数。整数差使用自然数对表示，便于内核求值。 -/
def listed (v : Form Diff) : Bool :=
  forms.any fun u => slots.all fun i => (v.get i).equal ((u.get i : ℤ) : Diff)

/-- 先滤去公因数或长度关系不合的型，剩余情形必须在表内。 -/
def cfFinish (v : Form Diff) : Bool :=
  let q := ht (eval v 0 1)
  content v != 1 ||
    16*q < ht (eval v (.nat 1) 0) ||
    16*ht (eval v (.nat 1) 1) < q ||
    16*ht (eval v (-Diff.nat 1) 1) < q ||
    listed v

/-- 复原系数前，先核对最后两槽的整除必要条件。 -/
def cfRecover (v : Form Diff) (d k : Diff) : Bool :=
  let w := shear v k
  w.a11.mag % d.mag^11 != 0 ||
  w.a12.mag % d.mag^12 != 0 ||
  cfFinish (unscale w d)

/-- 首系数为零时改从第二套图表恢复整数型。 -/
def cfZero (b : ℕ) : Bool :=
  let v := frameY b
  let d := -Diff.nat (2*b^2)
  loop (b+1) fun c =>
    (3*c^2) % (4*b) != 0 ||
    both c fun k => cfRecover v d (-(b • k))

/-- 首系数非零时，由 Hessian 等式筛出可能的首个极化系数。 -/
def cfCandidatesBody (x : ℕ) (y z : Diff) : Bool :=
  let v := frameZ (.nat x) y z
  let d := z.mag
  loop ((600+d)/2+1) fun b =>
    let t := (y + Diff.nat (b^2)).mag
    t % d != 0 || !(t.ble (d * (b+2*d))) ||
      both b (cfRecover v z)

/-- 为有限枚举保留独立的归约入口。 -/
def cfCandidates : ℕ → Diff → Diff → Bool :=
  cfCandidatesBody

/-- 给出枚举入口的定义等式。 -/
lemma cfCandidates_eq : cfCandidates = cfCandidatesBody := by rfl

/-- 若和式的相反数是平方数，保留对应的非负平方根。 -/
def cfTest (y z : Diff) : Bool :=
  let a := -(z^5 + y^3)
  let d := a.pos
  let x := root (d^2)
  a.neg != 0 ||
    (x^2 < d && d < (x+1)^2) ||
    (x^2 == d && cfCandidates x y z)

/-- 对互为反号的两组坐标同时做平方检验。 -/
def cfBoth (z t : ℕ) : Bool :=
  let y : Diff := ⟨t,90000⟩
  cfTest y (-Diff.nat z) && cfTest (-y) (.nat z)

/-- 沿用原来的平方与立方同余位筛。 -/
def cfNonzero (z : ℕ) : Bool :=
  Pair.allBits (cfBoth z) 18 0 (mask z)


/-- 按首个极化系数检查首项为零的所有可能。 -/
theorem cfZeroVerified : loop 300 (fun i => cfZero (i+1)) = true := by decide +kernel

/-- 按首系数绝对值检查首项非零的所有可能。 -/
theorem cfNonzeroVerified : loop 768 (fun i => cfNonzero (i+1)) = true := by decide +kernel

end

end Cube25.Ed
