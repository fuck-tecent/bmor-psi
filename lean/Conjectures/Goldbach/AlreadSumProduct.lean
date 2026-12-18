import Mathlib
import Conjectures.Goldbach.AlreadSumProduct.ErdosSzemeredi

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

/-! # 数域上三集合的显式和积二择一

原版入口为 Statements/ErdosSzemerediProved，证明取自 P.M05309 的 w097985。
在 P.M90735 中，w227842、w159041、w496674、w906684 在此分别记为
SumProductWith、ThreeSets、ManyFoldWith、ManyTerms。P.M64160 的 w846923
改名为 combineEstimates，同时给出三集合界和多重和积界。

设 η = 1/(n+1)。若两种像集均不够大，按加法与乘法纤维逐步细分，
终止时保留足够多的条件熵，得到一族带权集合。族内元素在无穷位大小相近，
在给定的有限位有定量聚集。另一方面，在足够多的大集合中挑选坐标，
先用计数排除小高度与低次代数关系，再用对数高度估计限制有限位的总贡献，
得到矛盾。高度估计使用 AlreadSlopeTwo 中的维特坐标方法与
AlreadRationalInjection 中素数处的消失判据。

P.M38159 的 towerComparisons 将两侧用到的参数都控制在九层幂塔之内。
P.M41827 的 manyFoldTransfer 对逐次和集与积集作望远镜估计。
三集合界对应 P.M05309 中合取的第一项，第二项以下用 w906684 公开。
-/

namespace Corollaries.SumProduct.ExplicitConstantsForm

/-- 对高度归纳，将递归幂塔改写为函数的迭代，避免计算塔顶的自然数。 -/
theorem towerIterate : AbcStatement.tower = fun h x : ℕ => (fun a : ℕ => 2^a)^[h] x := by
  funext h x
  induction h with
  | zero => rfl
  | succ h ih => rw [AbcStatement.tower, Function.iterate_succ_apply', ih]

/-- 多重和积的显式界。原命题编号 w906684，证明对应 P.M05309 的 w165977。 -/
theorem w906684 : ManyFoldWith fun h d n =>
    (fun a : ℕ => 2^a)^[9] (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have h := manyTerms
  unfold ManyTerms at h
  rw [towerIterate] at h
  exact h

end Corollaries.SumProduct.ExplicitConstantsForm

/-- 将三集合界中的逐点加法和乘法展开为二元像，并用迭代形式表示门槛。 -/
theorem Conjectures.Goldbach.AlreadSumProduct : (by
  classical
  exact
    let tower := fun h x : ℕ => (fun a : ℕ => 2^a)^[h] x
    let SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        A.card ≤ N → B.card ≤ N → C.card ≤ N → N₀ d n ≤ N →
        (A.card * B.card : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < (Finset.image₂ (· + ·) A B).card ∨ (A.card * C.card : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < (Finset.image₂ (· * ·) A C).card
    SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)) := by
  have h := Corollaries.SumProduct.ExplicitConstantsForm.threeSets
  unfold Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets at h
  rw [Corollaries.SumProduct.ExplicitConstantsForm.towerIterate] at h
  exact h

/-
Alpöge-Anonymous-Claude proofs, readable edition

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
License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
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

      License shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      Licensor shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      Legal Entity shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      control means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 % ) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      You (or Your) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      Source form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      Object form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      Work shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      Derivative Works shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, anno-
      tations, el-
      aborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      Contribution shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, submitted
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as Not a Contribution.

      Contributor shall mean Licensor and any individual or Legal Entity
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
      use, offer to sell, sell, im-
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

      (d) If the Work includes a NOTICE text file as part of its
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
      Contributor provides its Contributions) on an AS IS BASIS,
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
      boilerplate notice, with the fields enclosed by brackets []
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syn-
      tax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same printed page as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the License);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an AS IS BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
-- submission revision 2
