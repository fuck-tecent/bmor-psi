import Mathlib

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Defs/Basic.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

/-
Copyright (C) Dave Goel 2026--now.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ”License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ”Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ”Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ”control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 percent) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ”You” (or ”Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ”Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ”Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ”Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ”Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, anno-
      tations, ela-
      borations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ”Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ”submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ”Not a Contribution.”

      ”Contributor” shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a ”NOTICE” text file as part of its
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
      Contributor provides its Contributions) on an ”AS IS” BASIS,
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
      boilerplate notice, with the fields enclosed by brackets ”[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syn-
      tax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ”printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the ”License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ”AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

noncomputable section

namespace DualSmale
open Polynomial Filter Set
open scoped Topology BigOperators Classical

def criticalCopies (P : ℂ[X]) : Multiset ℂ :=
  P.derivative.roots

def criticalPoints (P : ℂ[X]) : Set ℂ :=
  {c : ℂ | P.derivative.eval c = 0}

def criticalPointFinset (P : ℂ[X]) : Finset ℂ :=
  P.derivative.roots.toFinset

def secantRatio (P : ℂ[X]) (a c : ℂ) : ℝ :=
  ‖(P.eval c - P.eval a) / ((c - a) * P.derivative.eval a)‖

def secantRatios (P : ℂ[X]) (a : ℂ) : Set ℝ :=
  secantRatio P a '' criticalPoints P

def dualSmaleD (P : ℂ[X]) (a : ℂ) : ℝ :=
  sSup (secantRatios P a)

def dualSmaleD0 (P : ℂ[X]) : ℝ :=
  dualSmaleD P 0

def IsNormalized (d : ℕ) (P : ℂ[X]) : Prop :=
  P.natDegree = d ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1

def IsFirstInverseBranch (P : ℂ[X]) (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  0 < ρ ∧
  DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧
  f 0 = 0 ∧
  (∀ w ∈ Metric.ball 0 ρ, P.eval (f w) = w) ∧
  (∀ (r : ℝ) (g : ℂ → ℂ), ρ < r →
    DifferentiableOn ℂ g (Metric.ball 0 r) →
    g 0 = 0 →
    (∀ w ∈ Metric.ball 0 r, P.eval (g w) = w) → False)

def IsFirstSingularTarget (P : ℂ[X]) (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ) : Prop :=
  ‖v‖ = ρ ∧
  P.derivative.eval c₁ = 0 ∧
  P.eval c₁ = v ∧
  Tendsto (fun t : ℝ => f ((t : ℂ) * v)) (𝓝[<] 1) (𝓝 c₁)

def logPos (x : ℝ) : ℝ :=
  max 0 (Real.log x)

def maxCritRadius (P : ℂ[X]) : ℝ :=
  sSup ((fun c : ℂ => ‖c‖) '' criticalPoints P)

def maxCritValue (P : ℂ[X]) : ℝ :=
  sSup ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P)

def critGeomMean (P : ℂ[X]) : ℝ :=
  (((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod) ^ (1 / ((P.natDegree - 1 : ℕ) : ℝ))

def tangentDisc (v : ℂ) (s : ℝ) : Set ℂ :=
  {w : ℂ | ‖w - (s : ℂ) * v‖ < s * ‖v‖}

def layerDomain (P : ℂ[X]) (v c₁ : ℂ) (h : ℝ) : Set ℂ :=
  let s : ℝ := 1 - 3 * h / 8
  connectedComponentIn {z : ℂ | ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖ ∧ h * ‖v‖ < ‖P.eval z‖} c₁

def layerMassM (P : ℂ[X]) (v c₁ : ℂ) (h : ℝ) : ℝ :=
  (P.natDegree : ℝ) *
    (((criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h)).map
      (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)).sum

end DualSmale
end

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/AffineAndEquality.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

lemma natDegree_derivative_eq_sub_one {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    P.derivative.natDegree = d - 1 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hd_pos : 0 < d := by omega
  have hlead : P.coeff d ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hcoeff_top : P.derivative.coeff (d - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    rw [hsub]
    have hdC : (((d - 1 : ℕ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by omega : d - 1 + 1 ≠ 0)
    exact mul_ne_zero hlead hdC
  have hcoeff_gt : ∀ k, d - 1 < k → P.derivative.coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_derivative]
    have hgt : P.natDegree < k + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  exact le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
    (Polynomial.le_natDegree_of_ne_zero hcoeff_top)

lemma derivative_ne_zero_of_natDegree {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    P.derivative ≠ 0 := by
  intro h0
  have hnd := natDegree_derivative_eq_sub_one hd hdeg
  rw [h0, natDegree_zero] at hnd
  omega

lemma card_criticalCopies {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    (criticalCopies P).card = d - 1 := by
  unfold criticalCopies
  have hsp : P.derivative.Splits := IsAlgClosed.splits P.derivative
  rw [Polynomial.Splits.natDegree_eq_card_roots hsp |> Eq.symm]
  exact natDegree_derivative_eq_sub_one hd hdeg

lemma criticalPoints_eq_coe_finset {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    criticalPoints P = (criticalPointFinset P : Set ℂ) := by
  have hne := derivative_ne_zero_of_natDegree hd hdeg
  ext c
  simp only [criticalPoints, criticalPointFinset, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots hne, Polynomial.IsRoot.def, Set.mem_ofPred_eq]

lemma criticalPointFinset_nonempty {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    (criticalPointFinset P).Nonempty := by
  have hcard := card_criticalCopies hd hdeg
  have hpos : 0 < (criticalCopies P).card := by omega
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨c, Multiset.mem_toFinset.mpr hc⟩

lemma secantRatio_nonneg (P : ℂ[X]) (a c : ℂ) : 0 ≤ secantRatio P a c :=
  norm_nonneg _

theorem dualSmaleD_attained (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    (criticalPoints P).Finite ∧
    (criticalPoints P).Nonempty ∧
    (∀ c ∈ criticalPoints P, c ≠ a) ∧
    (∃ c ∈ criticalPoints P, dualSmaleD P a = secantRatio P a c) ∧
    (∀ c ∈ criticalPoints P, secantRatio P a c ≤ dualSmaleD P a) := by
  have hset := criticalPoints_eq_coe_finset hd hdeg
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hdeg
  have hfin : (criticalPoints P).Finite := by
    rw [hset]
    exact (criticalPointFinset P).finite_toSet
  have hneS : (criticalPoints P).Nonempty := by
    rw [hset]
    exact hne.to_set
  have hne_a : ∀ c ∈ criticalPoints P, c ≠ a := by
    intro c hc hca
    subst hca
    exact ha hc
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (secantRatio P a) hne
  have hc₀S : c₀ ∈ criticalPoints P := by
    rw [hset]
    exact hc₀_mem
  have hgreatest : IsGreatest (secantRatios P a) (secantRatio P a c₀) := by
    refine ⟨⟨c₀, hc₀S, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [hset] at hc
    exact hc₀_max c hc
  have hsup : dualSmaleD P a = secantRatio P a c₀ := hgreatest.csSup_eq
  refine ⟨hfin, hneS, hne_a, ⟨c₀, hc₀S, hsup⟩, ?_⟩
  intro c hc
  rw [hsup]
  rw [hset] at hc
  exact hc₀_max c hc

end DualSmale.Proofs
end
