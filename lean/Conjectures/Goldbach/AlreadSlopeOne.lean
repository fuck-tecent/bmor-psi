import Mathlib
import Conjectures.Goldbach.AlreadSlopeOne.BinaryGeneration
import Conjectures.Goldbach.AlreadSlopeOne.BinaryHeight
import Conjectures.Goldbach.AlreadSlopeOne.IntegralAuxiliaries
import Conjectures.Goldbach.AlreadSlopeOne.LocalHeightSums
import Conjectures.Goldbach.AlreadSlopeOne.CoverAndHeight

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
原始压缩包 https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html
上游项目 https://github.com/AndrewVSutherland/alpoge-anon-claude
SPDX-License-Identifier: Apache-2.0
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE

Alpöge–Anonymous–Claude proofs, readable edition

Original source (the archives in original/, the proof code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an “AS IS” BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/

/-
下列 Apache 2.0 许可全文使用弯引号，百分号前后留空，行末断词以连字符标明。

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 % ) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, anno‐
      tations, el‐
      aborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, im‐
      port, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syn‐
      tax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/-!
# 任意次数数域上的相对 abc 不等式，斜率趋于一

原件为第二项目 Statements/AbcInequalityRelativeProvedB.lean 中
w079092.w765667 的第二个合取项，即 P.M25374 的 w439130.Flat.w166037。
可读版将结论写为 Arithmetic.Flat.SlopeOneExplicit。
本移植保留各段原模块号，并按证明依赖合并文件、调整记号和定理名。
公共部分由 AlreadSlopeTwo 提供。直接使用其中的统一消失估计、不同理想条件和
分式理想逼近引理，不需要假设斜率二的不等式。

令 d 为域次数。高度和根基都除以 d。一个素理想只要在 x 或 x − 1 处
赋值不为一，就向根基贡献一次对数范数。参数 t 只改变不等式的系数。
在 P.M76768 中，根基较大时直接比较高度，较小时使用三条直线的覆盖与消失估计。
P.M83890 将对数根判别式的系数控制在 2^(8192(t+2)) 之内。
P.M83202 另行估计次数项，指数至多为同一个单指数，系数至多为 2^(2^(65536(t+2)))。
P.M41463 汇集全部局部输入，P.M25374 代入数域上的无条件估计。
-/

section -- P.M41414
namespace Arithmetic.Flat.One
open Arithmetic.AllDegreesForm Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond

/-- 收集两条推导所需的条件。一条由二元型模素数的消失给出高度上界，另一条在根基偏小时构造满足消失条件的坐标。 -/
structure SlopeOneInputs : Prop where
  line : ChoiceOfLine
  extend : ExtensionCompatibility
  first : FirstEliminationStep
  second : SecondElimination
  values : ExtendedValueConstruction
  formula : BinaryHeightAssembly
  extractFactor : FactorExtraction
  base : CoordinateConstruction
  finite : FiniteConstruction
  infinite : InfiniteConstruction
  localSums : LocalHeightSums
  cover : CoverConstruction
  slope : SlopeFromCover

/-- 第一步构造辅助整元并在扩充坐标上应用高度转移。第二步取深度 n 和规模 a，在规模 7a 处调用已知估计。判别式系数只来自局部构造的高度门槛。 -/
theorem slopeOneFromVanishing (h : ConductorElementArchElementData) (s : SlopeOneInputs) (idealApproximation : SlopeTwoReduction.SubmonoidCondCond_2) (hc : NumFieldFractionalIdealCond_2)
    (hb : NumFieldFractionalIdealCond) (hr : NumFieldInfinitePlaceCond) (cert : IhCasesCond 3 (eliminationLoss 3) (lastWittIndex 3) (characteristicBound 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → NumFieldCardCond_8 (E n) n a (B n a)) :
    SlopeOneWith discriminantCoeff (fun t => arithmeticFlat (B (truncationLength (t + 1)) (7 * coverSize (t + 1))) (coverDegree (t + 1)) + discriminantCoeff t)
      fun t => E (truncationLength (t + 1)) :=
  -- 由不同理想取得辅助整元，使各个局部条件能同时施加。
  have element := h.element (h.mvPolyNorm h.hValueEqZero_4 h.conductor) hb
  -- 扩充坐标后先后应用两步消元，得到二元型的严格高度上界。
  have form := s.formula (h.elementAux element (h.arch hc) (h.place hb hr)) h.grpOver
    (s.values h.ring (h.values h.ring (h.inlDerivative hc)) (h.inlDerivative hc) (s.line hb hr)) (s.first s.extend)
    s.second
  -- 局部覆盖把反设转成符合上述消失条件的二元型。
  s.slope (s.cover element (s.base hb) (s.finite (idealApproximation hc)) (s.infinite hb) s.localSums s.extractFactor cert) _
    (fun t => arithmeticFlat (B (truncationLength (t + 1)) (7 * coverSize (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ coverSize (t + 1) := le_max_of_le_left (by
        have : 0 < candidateOrder (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end Arithmetic.Flat.One
end

section -- P.M83202
namespace Arithmetic.Flat.One
open E.LamStmt Arithmetic.AllDegreesForm.SlopeReduction BinaryForms BinaryForms.MonicCond
open SubIffFamCond_2 (belowAux_4)
open TowerConstsAux (belowAux_3)

/-- 次数项系数由两部分相加。第一项来自规模放大七倍后的消失估计，第二项来自启动局部构造所需的高度。 -/
def degreeCoeff (t : ℕ) : ℕ :=
  arithmeticFlat (transferThreshold (truncationLength (t + 1)) (7 * coverSize (t + 1))) (coverDegree (t + 1)) + discriminantCoeff t

/-- 置 l=1488(t+2)。先将截断深度加一控制在 2^(l+9) 内，再依次估计消元次数和放大后的规模，得到指数界 2^(3l+83) 与系数界 2^(2^(36l+764))。 -/
theorem degreeTermBounds (coeff : DiscriminantCoeffBound) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    maxConstantFamily (truncationLength (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ BelowA 0 (36 * l + 754) 10 (degreeCoeff t) := by
  have mvPolySubring : eliminationLoss 3 = 61 := rfl
  have el : cardMaxCandidateOrder 61 3 (t + 1) = l := by rw [cardMaxCandidateOrder, ← hl]; ring
  have hr₂ : 2 * maxCandidateOrder 3 (t + 1) ≤ l := by rw [maxCandidateOrder]; omega
  have hy : 20 ≤ l := by omega
  have D : BelowA 0 (36 * l + 754) 0 (discriminantCoeff t) :=
    belowAux ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [degreeCoeff, arithmeticFlat, coverSize, coverDegree, truncationLength, eliminationScale, candidateOrder, mvPolySubring, el]
  clear hl el
  -- 用 r 代表上式，随后只需处理这个新变量。
  generalize maxCandidateOrder 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n₁ := @belowBelow 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, BelowA 0 l c x → c ≤ 60 → BelowA 0 (2 * l + 60) 0 x := fun h hc => belowAux_4 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : BelowA 0 l 0 l := belowAux Nat.lt_two_pow_self.le
  have R : BelowA 0 l 0 r := L.lam2 hr
  have m0 : 2 * lastWittIndex 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [lastWittIndex, firstLoss, pow_succ]
    omega
  have M : BelowA 0 l 11 (lastWittIndex 3 l + 1) := (belowAux (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * lastWittIndex 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : BelowA 0 (2 * l + 60) 0 (characteristicBound 3 l) := belowAux_4 (belowAux_3
    ((((n₀ 2).mul (T.mul (L.add (n₀ (combinedLoss 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : BelowA 0 l 22 (submodMaxBeta_4 61 l (lastWittIndex 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : BelowA 0 (2 * l + 60) 20 (arithmeticFlat_2 (20 * r ^ 2 * submodMaxBeta_4 61 l (lastWittIndex 3 l) + characteristicBound 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : lastWittIndex 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (lastWittIndex 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := belowAux_4 (belowAux_15 (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((belowAux_4 Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @belowBelow 0 (36 * l + 754) (by omega)
  exact ⟨(powBoundAux_146 (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (belowAux_4 Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

/-- 令 d 为域次数。因 1+log d 至少为一且对数根判别式非负，可分别增大次数项指数、次数项系数与判别式系数，保持根基项不变。 -/
theorem slopeOneExplicit (coeff : DiscriminantCoeffBound)
    (h : SlopeOneWith discriminantCoeff degreeCoeff fun t => maxConstantFamily (truncationLength (t + 1))) : SlopeOneExplicit := by
  intro t F _ _ x h₀ h₁
  -- 取 l = 1488(t+2)，同时估计对数幂的指数 e 与系数 c。
  obtain ⟨e, c⟩ := degreeTermBounds coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have logRootDiscrNonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  -- 次数项的系数需两次使用幂函数的单调性。
  have c' : degreeCoeff t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  -- 根基系数保持不变。判别式项只用单层指数界 coeff t。
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) logRootDiscrNonneg))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

end Arithmetic.Flat.One
end

section -- P.M41463
namespace Arithmetic.Flat.One
open Arithmetic.AllDegreesForm

/-- 把一次型的选择、扩充变量后的消元、有限位与无穷位估计和最后的反证按依赖次序装入同一组引理。 -/
theorem slopeOneInputs : SlopeOneInputs where
  line := chooseLineAndSmallCoefficients
  extend := extendWittRelationsByRenaming
  first := firstStageVanishing
  second := secondStageVanishing
  values := constructNormalizedCoordinates
  formula := assembleBinaryHeight
  extractFactor := factorByWeightDecomposition
  base := chooseBalancedIntegralCoordinates
  finite := constructFinitePlaceFactors
  infinite := constructInfinitePlaceFactors
  localSums := combineLocalHeightSums
  cover := constructLocalCover
  slope := slopeFromLocalCover

/-- 用三个一次因子的消元定理产生非零齐次型。核对次数项指数至少为二，再分别放宽判别式系数和次数项的两个参数。 -/
theorem slopeOneFromInputs (vanishingEstimate : UniformVanishingBound) (h : ConductorElementArchElementData) (idealApproximation : SlopeTwoReduction.SubmonoidCondCond_2) :
    SlopeOneExplicit :=
  slopeOneExplicit discriminantCoeffBound (slopeOneFromVanishing h slopeOneInputs idealApproximation hnormUnits hnormValuePos huFractionalIdeal
    (BinaryForms.MonicCond.binaryElimination 3) (fun n hn => le_trans (by omega) (Nat.le_mul_of_pos_right (12000 * n)
      (pow_pos (by unfold E.WidthExpThry.max5; omega) 2))) vanishingEstimate)

end Arithmetic.Flat.One
end

section -- P.M25374
namespace Arithmetic.Flat

/-- 代入数域高度转移定理、辅助整元的存在性和有限位同余条件。所得根基系数为 1+1/(t+1)，同一组常数对所有数域有效。 -/
theorem slopeOneExplicit : SlopeOneExplicit :=
  One.slopeOneFromInputs uniformVanishingBound conductorElement SlopeTwoReduction.hfinCompIdeal

end Arithmetic.Flat
end

/-- 展开斜率、归一化高度、根基以及三个参数函数，就得到下列显式不等式。 -/
theorem Conjectures.Goldbach.AlreadSlopeOne : (by
  classical
  exact
    let absoluteLogHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / Module.finrank ℚ F
    let logarithmicRadical {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
      (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F
    let AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤ A * logarithmicRadical x + B * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) + C * (1 + Real.log (Module.finrank ℚ F)) ^ E
    let SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)
    SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))) := by
  exact Arithmetic.Flat.slopeOneExplicit
