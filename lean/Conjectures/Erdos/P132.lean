import Mathlib
import Conjectures.Erdos.P132.Finite30
import Conjectures.Erdos.P132.Growth02
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace OMA.S_erdos_132

open Filter
open scoped Topology Classical

theorem main :
    (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → 2 ≤ (rareDistances A).card) ∧
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  exact ⟨Erdos132.First.erdos132_first, OMA.S_erdos_132.tendsto_minRareCount_atTop⟩

end OMA.S_erdos_132
/-
Based on Jiacheng Shi (shijc25), Erdős Problem 132, Apache-2.0.
https://github.com/shijc25/erdos-132/tree/8cf88198a4f5f97f6abdb8f56f66b27d2969ab8c
The source statement and definitions are due to YourFriendPollux in
lefttosolve2/open-math-agents, statements/erdos-132.lean (Apache-2.0).
The diameter and counting arguments draw on Tomasz Tarłowski,
Matematyka/Erdos132.lean, 02b416b5bbc2e55a66db722bdabc8ae50c541133.
The common-centre and block argument builds on Rohan Gupta,
rohanisgupta/erdos132-large-n, f0bce0654656855f15f1071913e5b614c43530a9.
Convex layers and upper ranks are adapted from sanchan's R2 reduction,
lefttosolve2/open-math-agents, blob 9a984fca90f74b4d3a5c99afeb3551e62b563722.
Changes for this submission include splitting modules, updating induction
cases for 4.36, exposing the ordered count, adding the four-point witness
and translating the uniform bound to the frozen statement.
-/

namespace P132Bridge
open Finset Matematyka.Erdos132
open scoped Classical

noncomputable def low (A : Finset Pt) :=
  (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d =>
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2*A.card)

theorem low_eq (A : Finset Pt) : low A = OMA.S_erdos_132.rareDistances A := by
  rw [OMA.S_erdos_132.rareDistances_eq]
  ext d
  simp only [low, rareDistances, distSet, mem_filter, OMA.S_erdos_132.ordered_count]
  apply and_congr_right
  intro _
  omega

set_option maxHeartbeats 2000000 in
theorem four : ∃ A : Finset Pt, A.card = 4 ∧ (low A).card < 2 := by
  let a := mkPt (-1) 0
  let b := mkPt 1 0
  let c := mkPt 0 (Real.sqrt 3)
  let d := mkPt 0 (-Real.sqrt 3)
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ab : dist a b = 2 := by
    nlinarith [dist_nonneg (x := a) (y := b), dist_sq_mkPt (-1) 0 1 0]
  have ac : dist a c = 2 := by
    nlinarith [dist_nonneg (x := a) (y := c), dist_sq_mkPt (-1) 0 0 (Real.sqrt 3)]
  have ad : dist a d = 2 := by
    nlinarith [dist_nonneg (x := a) (y := d), dist_sq_mkPt (-1) 0 0 (-Real.sqrt 3)]
  have bc : dist b c = 2 := by
    nlinarith [dist_nonneg (x := b) (y := c), dist_sq_mkPt 1 0 0 (Real.sqrt 3)]
  have bd : dist b d = 2 := by
    nlinarith [dist_nonneg (x := b) (y := d), dist_sq_mkPt 1 0 0 (-Real.sqrt 3)]
  have cd : dist c d = 2 * Real.sqrt 3 := by
    nlinarith [dist_nonneg (x := c) (y := d), Real.sqrt_nonneg 3,
      dist_sq_mkPt 0 (Real.sqrt 3) 0 (-Real.sqrt 3)]
  have diff (x y : Pt) (h : dist x y = 2) : x ≠ y := dist_pos.mp (by rw [h]; norm_num)
  have hcd : c ≠ d := dist_pos.mp (by rw [cd]; positivity)
  let A : Finset Pt := {a,b,c,d}
  have size : A.card = 4 := by
    simp [A, diff a b ab, diff a c ac, diff a d ad, diff b c bc, diff b d bd, hcd]
  have other : (A.offDiag.filter (fun p => ¬ dist p.1 p.2 = 2)) ⊆ {(c,d),(d,c)} := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,hn⟩ := mem_filter.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    simp only [A, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [ab,ac,ad,bc,bd,dist_comm b a,dist_comm c a,dist_comm c b,dist_comm d a,
        dist_comm d b] at ne hn ⊢
  have cap := card_le_card other
  rw [card_pair (by simp [hcd] : (c,d) ≠ (d,c))] at cap
  have count := card_filter_add_card_filter_not (s := A.offDiag) (fun p => dist p.1 p.2 = 2)
  rw [offDiag_card, size] at count
  refine ⟨A,size,?_⟩
  have sub : low A ⊆ {2 * Real.sqrt 3} := by
    intro t ht
    obtain ⟨hm,ht⟩ := mem_filter.mp ht
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hm
    have hn : dist x y ≠ 2 := by
      change (A.offDiag.filter (fun p => dist p.1 p.2 = dist x y)).card ≤ 2 * A.card at ht
      intro he
      rw [he, size] at ht
      omega
    have hs := other (mem_filter.mpr ⟨hp,hn⟩)
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [cd,dist_comm d c]
  exact lt_of_le_of_lt (card_le_card sub) (by simp)

end P132Bridge

open P132Bridge Filter

theorem Conjectures.Erdos.P132 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let low (A : Finset Plane) := (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d =>
  (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2*A.card);
(∃ A : Finset Plane, A.card = 4 ∧ (low A).card < 2) ∧
(∀ A : Finset Plane, 5 ≤ A.card → 2 ≤ (low A).card) ∧
(∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset Plane, A.card = n → K ≤ (low A).card)
) := by
  intro Plane low'
  have same : low' = P132Bridge.low := by
    funext A
    ext t
    simp only [low', P132Bridge.low, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag]
    congr! 3
    all_goals first | exact Subsingleton.elim _ _ | (ext p; simp only [Finset.mem_filter, Finset.mem_offDiag])
  rw [same]
  change (∃ A : Finset Matematyka.Erdos132.Pt, A.card = 4 ∧ (low A).card < 2) ∧
    (∀ A : Finset Matematyka.Erdos132.Pt, 5 ≤ A.card → 2 ≤ (low A).card) ∧
    (∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset Matematyka.Erdos132.Pt, A.card = n → K ≤ (low A).card)
  refine ⟨four, ?_, ?_⟩
  · intro A hA
    rw [low_eq]
    exact OMA.S_erdos_132.main.1 A hA
  · intro K
    obtain ⟨N,hN⟩ := OMA.S_erdos_132.tendsto_minRareCount_iff_uniform.mp OMA.S_erdos_132.main.2 K
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn A ha
    rw [low_eq]
    exact hN A (ha.symm ▸ hn)

/-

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
      otherwise, or (ii) ownership of fifty percent (50 %) or more of the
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
      editorial revisions, anno-
      tations, ELABORATIONS, or other modifications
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
      use, offer to sell, sell, IMPORT, and otherwise transfer the Work,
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
      comment syn-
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
