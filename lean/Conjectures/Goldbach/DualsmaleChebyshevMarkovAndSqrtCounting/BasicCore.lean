import Mathlib

section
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
end


section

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
end


section

noncomputable section

open Polynomial MeasureTheory
open scoped BigOperators

namespace DualSmale

private def criticalProduct {n : ℕ} (ζ : Fin n → ℂ) : ℂ[X] :=
  ∏ j, (C (-(ζ j)⁻¹) * X - C (-1))

def criticalPolynomial {d : ℕ} (ζ : Fin (d - 1) → ℂ) : ℂ[X] :=
  (criticalProduct ζ).sum fun k a => monomial (k + 1) (a / (k + 1 : ℕ))

theorem derivative_criticalPolynomial {d : ℕ} (ζ : Fin (d - 1) → ℂ) :
    (criticalPolynomial ζ).derivative = criticalProduct ζ := by
  unfold criticalPolynomial
  simp only [Polynomial.sum_def, map_sum, derivative_monomial, Nat.add_sub_cancel]
  conv_rhs => rw [← sum_monomial_eq (criticalProduct ζ), Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro k _
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [div_mul_cancel₀ _ hk]

theorem eval_zero_criticalPolynomial {d : ℕ} (ζ : Fin (d - 1) → ℂ) :
    (criticalPolynomial ζ).eval 0 = 0 := by
  unfold criticalPolynomial
  simp [Polynomial.sum_def, eval_finsetSum]

theorem derivative_eval_criticalPolynomial {d : ℕ} (ζ : Fin (d - 1) → ℂ) (z : ℂ) :
    (criticalPolynomial ζ).derivative.eval z = ∏ j, (1 - z / ζ j) := by
  rw [derivative_criticalPolynomial]
  change (evalRingHom z) (∏ j, (C (-(ζ j)⁻¹) * X - C (-1))) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [div_eq_mul_inv]
  ring

private theorem criticalFactor_ne {z : ℂ} (_hz : z ≠ 0) :
    C (-z⁻¹) * X - C (-1) ≠ (0 : ℂ[X]) := by
  intro h
  have this := congrArg (fun p : ℂ[X] => p.eval 0) h
  norm_num at this

theorem criticalCopies_criticalPolynomial {d : ℕ} (ζ : Fin (d - 1) → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) :
    criticalCopies (criticalPolynomial ζ) = Finset.univ.val.map ζ := by
  unfold criticalCopies criticalPolynomial
  rw [show (Polynomial.sum (criticalProduct ζ) fun k a =>
      monomial (k + 1) (a / (k + 1 : ℕ))).derivative = criticalProduct ζ
    from derivative_criticalPolynomial ζ]
  unfold criticalProduct
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ => criticalFactor_ne (hζ j))]
  simp_rw [roots_C_mul_X_sub_C _ (neg_ne_zero.mpr (inv_ne_zero (hζ _)))]
  simp

theorem normalized_criticalPolynomial {d : ℕ} (hd : 2 ≤ d) (ζ : Fin (d - 1) → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) : IsNormalized d (criticalPolynomial ζ) := by
  let P := criticalPolynomial ζ
  have hQ : (criticalProduct ζ).natDegree = d - 1 := by
    unfold criticalProduct
    rw [natDegree_prod Finset.univ (fun j => C (-(ζ j)⁻¹) * X - C (-1))
      (fun j _ => criticalFactor_ne (hζ j))]
    have hdeg (j : Fin (d - 1)) : (C (-(ζ j)⁻¹) * X - C (-1)).natDegree = 1 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · simp [hζ j]
      · simp [hζ j]
    simp_rw [hdeg]
    simp
  have hdegree : P.natDegree = d := by
    have heq : P.derivative.natDegree = P.natDegree - 1 :=
      natDegree_derivative P
    change (criticalPolynomial ζ).derivative.natDegree = _ at heq
    rw [derivative_criticalPolynomial, hQ] at heq
    omega
  exact ⟨hdegree, eval_zero_criticalPolynomial ζ, by simp [derivative_eval_criticalPolynomial]⟩

def criticalQuotient {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) *
    ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))

def normalizedEval (d : ℕ) (ζ : Fin (d - 1) → ℂ) (z : ℂ) : ℂ :=
  (z / (d : ℂ)) * criticalQuotient (fun j => z / ζ j)

set_option maxHeartbeats 1200000 in
theorem eval_criticalPolynomial {d : ℕ} (hd : 2 ≤ d) (ζ : Fin (d - 1) → ℂ) (z : ℂ) :
    (criticalPolynomial ζ).eval z = normalizedEval d ζ z := by
  let P := criticalPolynomial ζ
  let g : ℝ → ℂ := fun t => ∏ j : Fin (d - 1), (1 - (t : ℂ) * (z / ζ j))
  have hg : Continuous g := continuous_finsetProd _ fun j _ =>
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => P.eval ((s : ℂ) * z)) (z * g t) t := by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      have hcoe : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using hcoe.mul_const z
    have h := (P.hasDerivAt ((t : ℂ) * z)).comp t hlin
    change HasDerivAt (fun s : ℝ => P.eval ((s : ℂ) * z))
      (P.derivative.eval ((t : ℂ) * z) * z) t at h
    have heq : P.derivative.eval ((t : ℂ) * z) * z = z * g t := by
      dsimp only [P]
      rw [derivative_eval_criticalPolynomial, mul_comm z]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      ring
    exact heq ▸ h
  have hcont : Continuous (fun t : ℝ => z * g t) :=
    continuous_const.mul hg
  have hf : (∫ t in (0 : ℝ)..1, z * g t) =
      P.eval (((1 : ℝ) : ℂ) * z) - P.eval (((0 : ℝ) : ℂ) * z) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hcont.intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    show P.eval 0 = 0 from eval_zero_criticalPolynomial ζ, sub_zero,
    intervalIntegral.integral_const_mul] at hf
  rw [← hf]
  unfold normalizedEval criticalQuotient
  rw [show d - 1 + 1 = d by omega, ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast (show d ≠ 0 by omega))]

theorem normalizedEval_div_scale {d : ℕ} (ζ : Fin (d - 1) → ℂ)
    {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    normalizedEval d (fun j => ζ j / a) (z / a) = normalizedEval d ζ z / a := by
  have hratio (j : Fin (d - 1)) : z / a / (ζ j / a) = z / ζ j := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ ha]
  unfold normalizedEval
  simp_rw [hratio]
  ring

namespace Proofs

theorem crit_iff_index {d : ℕ} (c : Fin (d - 1) → ℂ) (hc : ∀ j, c j ≠ 0) (z : ℂ) :
    (criticalPolynomial c).derivative.eval z = 0 ↔ ∃ j, c j = z := by
  have hp : (criticalPolynomial c).derivative ≠ 0 := by
    intro h
    have hzero := derivative_eval_criticalPolynomial c 0
    simp [h] at hzero
  change (criticalPolynomial c).derivative.IsRoot z ↔ _
  rw [← Polynomial.mem_roots hp]
  change z ∈ criticalCopies (criticalPolynomial c) ↔ _
  rw [criticalCopies_criticalPolynomial c hc]
  simp

end Proofs

end DualSmale
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/Section2Discharge.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

lemma s2_harmonic_le_of_frontier_le {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : ℂ → ℝ} {M : ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ z ∈ frontier Ω, u z ≤ M) :
    ∀ z ∈ Ω, u z ≤ M := by
  intro z₀ hz₀
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨z_max, hz_max_cl, hmax⟩ :=
    hcl_comp.exists_isMaxOn ⟨z₀, subset_closure hz₀⟩ hu_cont
  suffices hle : u z_max ≤ M from le_trans (hmax (subset_closure hz₀)) hle
  by_cases hfr : z_max ∈ frontier Ω
  · exact hu_bdry z_max hfr
  · have hz_max_in : z_max ∈ Ω := by
      have h1 : z_max ∈ closure Ω \ frontier Ω := ⟨hz_max_cl, hfr⟩
      rwa [closure_sdiff_frontier, hΩ_open.interior_eq] at h1
    set U : Set ℂ := connectedComponentIn Ω z_max
    have hU_open : IsOpen U := hΩ_open.connectedComponentIn
    have hU_sub : U ⊆ Ω := connectedComponentIn_subset Ω z_max
    have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
    have hU_zmax : z_max ∈ U := mem_connectedComponentIn hz_max_in
    have hconst : ∀ z ∈ U, u z = u z_max := by
      have hA_open : IsOpen {z ∈ U | u z = u z_max} := by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzU, hzeq⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hzU)
        have hharm_ball : InnerProductSpace.HarmonicOnNhd u (Metric.ball z r) :=
          hu_harm.mono (hball.trans hU_sub)
        obtain ⟨F, hF_an, hF_re⟩ :=
          InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm_ball
        have hexp_diff : DifferentiableOn ℂ (fun w => Complex.exp (F w)) (Metric.ball z r) :=
          (hF_an.differentiableOn).cexp
        have hexp_max : IsMaxOn (fun w => ‖Complex.exp (F w)‖) (Metric.ball z r) z := by
          intro w hw
          change ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
          have hFw : (F w).re = u w := hF_re hw
          have hFz : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
          rw [Complex.norm_exp, Complex.norm_exp, hFw, hFz, hzeq]
          exact Real.exp_le_exp.mpr (hmax (subset_closure (hU_sub (hball hw))))
        have hexp_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball z r).isPreconnected Metric.isOpen_ball hexp_diff (Metric.mem_ball_self hr) hexp_max
        filter_upwards [Metric.ball_mem_nhds z hr] with w hw
        refine ⟨hball hw, ?_⟩
        have hnorm_eq := congrArg norm (hexp_eq hw)
        simp only [Function.const_apply] at hnorm_eq
        have hFw : (F w).re = u w := hF_re hw
        have hFz : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
        rw [Complex.norm_exp, Complex.norm_exp, hFw, hFz] at hnorm_eq
        exact (Real.exp_injective hnorm_eq).trans hzeq
      have hB_open : IsOpen {z ∈ U | u z ≠ u z_max} := by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzU, hzne⟩
        have hcont_z : ContinuousAt u z :=
          (hu_cont z (subset_closure (hU_sub hzU))).continuousAt
            (Filter.mem_of_superset (hΩ_open.mem_nhds (hU_sub hzU)) subset_closure)
        exact Filter.inter_mem (hU_open.mem_nhds hzU) (hcont_z.eventually_ne hzne)
      intro z hz
      by_contra hne
      have hcov : U ⊆ {w ∈ U | u w = u z_max} ∪ {w ∈ U | u w ≠ u z_max} := by
        intro w hw; by_cases h : u w = u z_max <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩]
      obtain ⟨w, _, ⟨_, hweq⟩, ⟨_, hwne⟩⟩ :=
        hU_conn _ _ hA_open hB_open hcov ⟨z_max, hU_zmax, hU_zmax, rfl⟩ ⟨z, hz, hz, hne⟩
      exact hwne hweq
    have hfront_U_ne : (frontier U).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hU_cl : IsClosed U := isClosed_of_closure_subset (fun x hx => by
        by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, by rwa [hU_open.interior_eq]⟩)
      have hU_univ : U = univ :=
        (isClopen_iff.mp ⟨hU_cl, hU_open⟩).resolve_left (Set.nonempty_of_mem hU_zmax).ne_empty
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : ℂ)
      have hbig : ((max R 0 + 1 : ℝ) : ℂ) ∈ Ω := hU_sub (by rw [hU_univ]; trivial)
      have hle := mem_closedBall_zero_iff.mp (hR hbig)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      linarith [le_max_left R 0]
    obtain ⟨b, hb_frontU⟩ := hfront_U_ne
    have hb_clU : b ∈ closure U := frontier_subset_closure hb_frontU
    have hb_notU : b ∉ U := by
      intro hmem; exact hb_frontU.2 (hU_open.interior_eq.symm ▸ hmem)
    have hb_frontΩ : b ∈ frontier Ω := by
      refine ⟨closure_mono hU_sub hb_clU, ?_⟩
      rw [hΩ_open.interior_eq]
      intro hbΩ
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ_open.mem_nhds hbΩ)
      obtain ⟨w, hwU, hw_ball⟩ := Metric.mem_closure_iff.mp hb_clU r hr
      have hw_ball' : w ∈ Metric.ball b r := Metric.mem_ball.mpr (by rwa [dist_comm])
      have hconn_union : IsPreconnected (U ∪ Metric.ball b r) :=
        hU_conn.union w hwU hw_ball' (convex_ball b r).isPreconnected
      have hsub_union : U ∪ Metric.ball b r ⊆ Ω := union_subset hU_sub hball
      exact hb_notU (hconn_union.subset_connectedComponentIn (Or.inl hU_zmax) hsub_union
        (Or.inr (Metric.mem_ball_self hr)))
    have hub_eq : u b = u z_max := by
      have hne_nhds : (𝓝[U] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_clU
      have hlim : Tendsto u (𝓝[U] b) (𝓝 (u b)) :=
        (hu_cont b (closure_mono hU_sub hb_clU)).mono_left
          (nhdsWithin_mono b (hU_sub.trans subset_closure))
      have hconst_lim : Tendsto u (𝓝[U] b) (𝓝 (u z_max)) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (fun x hx => (hconst x hx).symm))
      exact tendsto_nhds_unique hlim hconst_lim
    linarith [hu_bdry b hb_frontΩ]

private lemma odd_reflection_deriv_re_pos {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ} (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < h u)
    (htilde_odd : ∀ u : ℂ, ‖u‖ ≤ η →
      (if 0 ≤ (-star u).re then h (-star u) else -h (-star (-star u))) =
        -(if 0 ≤ u.re then h u else -h (-star u)))
    (htilde_cont : ContinuousOn (fun u => if 0 ≤ u.re then h u else -h (-star u)) (Metric.closedBall 0 η))
    {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF_hasDeriv0 : HasDerivAt F (deriv F 0) 0)
    (hF_re_P : ∀ u ∈ Metric.ball (0 : ℂ) η,
      (F u).re = if u ∈ Metric.ball (0 : ℂ) η then
        Real.circleAverage (poissonKernel 0 u • fun v => if 0 ≤ v.re then h v else -h (-star v)) 0 η
      else if 0 ≤ u.re then h u else -h (-star u)) :
    0 < (deriv F 0).re := by
  let htilde : ℂ → ℝ := fun u => if 0 ≤ u.re then h u else -h (-star u)
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have hre_d : HasDerivAt (fun t : ℝ => (F (t : ℂ)).re) (deriv F 0).re (0 : ℝ) := by
    have hcomp : HasDerivAt (fun t : ℝ => F (t : ℂ)) (deriv F 0) (0 : ℝ) := by
      simpa using hF_hasDeriv0.comp_ofReal
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  have htend : Tendsto (fun t : ℝ => P (t : ℂ) / t) (𝓝[>] 0) (𝓝 (deriv F 0).re) := by
    have hslope' := (hasDerivAt_iff_tendsto_slope.mp hre_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt (Set.mem_Ioi.mp ht)))
    refine hslope'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη] with t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht.2
    simp only [slope_def_field, sub_zero, Complex.ofReal_zero, hF0, Complex.zero_re,
      hF_re_P _ ht_ball]; rfl
  -- Compute lower bound on `P (t : ℂ) / t` on `(0, η / 2)` by folding the Poisson integral to `[-π/2, π/2]`!
  set g_bd : ℝ → ℝ := fun θ => Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_cont : ContinuousOn g_bd (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine Real.continuous_cos.continuousOn.mul ?_
    refine hh_cont.comp (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn ?_
    intro θ hθ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
    · change 0 ≤ ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg (le_of_lt hη) (Real.cos_nonneg_of_mem_Icc hθ)
  have hsub_int : Icc (-(Real.pi / 4)) (Real.pi / 4) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro θ hθ; constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩ (hg_cont.mono hsub_int)
  have hmin_pos : 0 < g_bd θ₀ := by
    dsimp [g_bd]
    have hcos_pos : 0 < Real.cos θ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2, Real.pi_pos]⟩
    have hre_pos : 0 < ((η : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_pos hη hcos_pos
    have hcb : (η : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_pos hcos_pos (hh_pos _ hcb hre_pos)
  have hint_pos : 0 < ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ := by
    have hnn : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ g_bd θ := by
      intro θ hθ
      dsimp [g_bd]
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hcb : (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hc0 : Real.cos θ = 0
      · rw [hc0, zero_mul]
      · have hcos_p : 0 < Real.cos θ := lt_of_le_of_ne hcos_nn (Ne.symm hc0)
        have hre_p : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]; exact mul_pos hη hcos_p
        exact mul_nonneg hcos_nn (le_of_lt (hh_pos _ hcb hre_p))
    have hint_full : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) :=
      hg_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
    have h1 : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) =
        (∫ θ in (-(Real.pi / 2))..(-(Real.pi / 4)), g_bd θ) +
        (∫ θ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ) +
        (∫ θ in (Real.pi / 4)..(Real.pi / 2), g_bd θ) := by
      have hI1 : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 2)) (-(Real.pi / 4)) :=
        (hg_cont.mono (fun θ hθ => ⟨(Set.mem_Icc.mp hθ).1, by linarith [(Set.mem_Icc.mp hθ).2, Real.pi_pos]⟩)).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hI2 : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 4)) (Real.pi / 4) :=
        (hg_cont.mono hsub_int).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hI3 : IntervalIntegrable g_bd MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) :=
        (hg_cont.mono (fun θ hθ => ⟨by linarith [(Set.mem_Icc.mp hθ).1, Real.pi_pos], (Set.mem_Icc.mp hθ).2⟩)).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hA := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
      have hB := intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3
      linarith
    have hL : 0 ≤ ∫ θ in (-(Real.pi / 2))..(-(Real.pi / 4)), g_bd θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        (fun θ hθ => hnn θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)
    have hR : 0 ≤ ∫ θ in (Real.pi / 4)..(Real.pi / 2), g_bd θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        (fun θ hθ => hnn θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    have hM : (Real.pi / 2) * g_bd θ₀ ≤ ∫ θ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ := by
      have hconst_int : ∫ _ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ₀ = (Real.pi / 2) * g_bd θ₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst_int]
      exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        intervalIntegrable_const
        ((hg_cont.mono hsub_int).intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
        (fun θ hθ => hmin hθ)
    have hpos_M : 0 < (Real.pi / 2) * g_bd θ₀ := mul_pos (by linarith [Real.pi_pos]) hmin_pos
    linarith
  set c_low : ℝ := (24 / (25 * Real.pi * η)) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have hlow_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, c_low ≤ P (t : ℂ) / t := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with t ht
    have ht_lt : t < η := by linarith [ht.2]
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht_lt
    -- Express `P (t : ℂ)` as an integral over `[-π/2, π/2]` using periodicity + oddness of `htilde`
    let f_pk : ℝ → ℝ := fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ)
    have hf_per : Function.Periodic f_pk (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by simp only [circleMap, h1]
      dsimp [f_pk]; rw [hcm]
    have hf_cont : Continuous f_pk := by
      have hcm : Continuous (circleMap (0 : ℂ) η) := continuous_circleMap 0 η
      have hht : Continuous (fun θ => htilde (circleMap 0 η θ)) :=
        htilde_cont.comp_continuous hcm (fun θ => by
          rw [Metric.mem_closedBall, dist_zero_right]; simp [abs_of_pos hη])
      have hpk : Continuous (fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) := by
        have heq : (fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) =
            fun θ => (‖circleMap 0 η θ‖ ^ 2 - ‖(t : ℂ)‖ ^ 2) / ‖circleMap 0 η θ - (t : ℂ)‖ ^ 2 := by
          ext θ; simp [poissonKernel_def]
        rw [heq]
        refine Continuous.div ((hcm.norm.pow 2).sub continuous_const)
          (((hcm.sub continuous_const).norm.pow 2)) (fun θ => ?_)
        have hne : circleMap (0 : ℂ) η θ - (t : ℂ) ≠ 0 := by
          intro h0
          have h1 := congrArg norm (sub_eq_zero.mp h0)
          simp [abs_of_pos hη, abs_of_pos ht.1] at h1
          linarith
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      exact hpk.mul hht
    have hPt_eq : P (t : ℂ) = (2 * Real.pi)⁻¹ * ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f_pk θ := by
      dsimp [P]; rw [ite_eq_left ht_ball]
      simp only [Real.circleAverage, smul_eq_mul]
      congr 1
      have hshift := hf_per.intervalIntegral_add_eq (-(Real.pi / 2)) 0
      have h1 : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h1, h2] at hshift
      exact hshift.symm
    have hsplit : (∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f_pk θ) =
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f_pk θ) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f_pk θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have hfold : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f_pk θ) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f_pk (Real.pi - θ) := by
      have h1 := intervalIntegral.integral_comp_sub_left f_pk Real.pi
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      have h2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have h3 : Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 := by ring
      rw [h2, h3] at h1
      exact h1.symm
    have hPt_semi : P (t : ℂ) = (2 * Real.pi)⁻¹ *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (f_pk θ + f_pk (Real.pi - θ)) := by
      have hadd := intervalIntegral.integral_add (a := -(Real.pi / 2)) (b := Real.pi / 2)
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        ((hf_cont.comp ((continuous_const (y := Real.pi)).sub continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      dsimp only [Function.comp_def, Pi.sub_apply, id_eq] at hadd
      rw [hPt_eq, hsplit, hfold, ← hadd]
    have hintegrand_ge : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        (48 * t / (25 * η)) * g_bd θ ≤ f_pk θ + f_pk (Real.pi - θ) := by
      intro θ hθ
      have hcm_eq : circleMap (0 : ℂ) η θ = (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcm_ref : circleMap (0 : ℂ) η (Real.pi - θ) = -star (circleMap (0 : ℂ) η θ) := by
        simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
            -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
        rw [hexp]; ring
      have hcm_norm : ‖circleMap (0 : ℂ) η θ‖ = η := by simp [abs_of_pos hη]
      have hht_pos : htilde (circleMap (0 : ℂ) η θ) = h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        dsimp [htilde]
        rw [hcm_eq, ite_eq_left]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        exact mul_nonneg (le_of_lt hη) (Real.cos_nonneg_of_mem_Icc hθ)
      have hht_ref : htilde (circleMap (0 : ℂ) η (Real.pi - θ)) =
          -h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [hcm_ref]
        have hodd : htilde (-star (circleMap (0 : ℂ) η θ)) = -htilde (circleMap (0 : ℂ) η θ) :=
          htilde_odd (circleMap (0 : ℂ) η θ) (le_of_eq hcm_norm)
        rw [hodd, hht_pos]
      have hD1 : ‖circleMap (0 : ℂ) η θ - (t : ℂ)‖ ^ 2 = η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ := by
        rw [hcm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hD2 : ‖circleMap (0 : ℂ) η (Real.pi - θ) - (t : ℂ)‖ ^ 2 = η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ := by
        rw [hcm_ref, hcm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hD1_pos : 0 < η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ := by
        have hle1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        nlinarith [sq_pos_of_pos (sub_pos.mpr ht_lt), mul_pos hη ht.1]
      have hD2_pos : 0 < η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ := by
        have hnn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        nlinarith [sq_pos_of_pos hη, mul_pos hη ht.1]
      have hsum_eq : f_pk θ + f_pk (Real.pi - θ) =
          (4 * η * t * (η ^ 2 - t ^ 2) / ((η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) *
            (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ))) * g_bd θ := by
        dsimp [f_pk, g_bd]
        rw [hht_pos, hht_ref]
        simp only [poissonKernel_def, sub_zero, hcm_norm,
          show ‖circleMap (0 : ℂ) η (Real.pi - θ)‖ = η by simp [abs_of_pos hη],
          show ‖(t : ℂ)‖ = t by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)],
          hD1, hD2]
        have hfrac : (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) -
            (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) =
            4 * η * t * (η ^ 2 - t ^ 2) * Real.cos θ /
              ((η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ)) := by
          rw [div_sub_div _ _ (ne_of_gt hD1_pos) (ne_of_gt hD2_pos)]; congr 1; ring
        calc
          (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) * -h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              = ((η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) -
                  (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ)) *
                  h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [hfrac]; ring
      rw [hsum_eq]
      have hg_nn : 0 ≤ g_bd θ := by
        dsimp [g_bd]
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        by_cases hc0 : Real.cos θ = 0
        · rw [hc0, zero_mul]
        · have hcos_p : 0 < Real.cos θ := lt_of_le_of_ne hcos_nn (Ne.symm hc0)
          have hcb : (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
          have hre_p : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.exp_ofReal_mul_I_re]; exact mul_pos hη hcos_p
          exact mul_nonneg hcos_nn (le_of_lt (hh_pos _ hcb hre_p))
      refine mul_le_mul_of_nonneg_right ?_ hg_nn
      have hden_le : (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) ≤
          (5 / 4 * η ^ 2) ^ 2 := by
        have hprod : (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) =
            (η ^ 2 + t ^ 2) ^ 2 - (2 * η * t * Real.cos θ) ^ 2 := by ring
        rw [hprod]
        have ht_sq : t ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) 2
        have h1 : η ^ 2 + t ^ 2 ≤ 5 / 4 * η ^ 2 := by linarith
        have h2 : (η ^ 2 + t ^ 2) ^ 2 ≤ (5 / 4 * η ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [sq_nonneg (2 * η * t * Real.cos θ)]
      have hnum_ge : 4 * η * t * (3 / 4 * η ^ 2) ≤ 4 * η * t * (η ^ 2 - t ^ 2) := by
        have ht_sq : t ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) 2
        have h1 : 3 / 4 * η ^ 2 ≤ η ^ 2 - t ^ 2 := by linarith
        have ht1 : 0 < t := ht.1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have ht1 : 0 < t := ht.1
      have h4nn : 0 ≤ 4 * η * t * (η ^ 2 - t ^ 2) := by
        have h0 : 0 ≤ 4 * η * t * (3 / 4 * η ^ 2) := by positivity
        linarith
      have hstep1 := div_le_div₀ h4nn hnum_ge (mul_pos hD1_pos hD2_pos) hden_le
      have hstep2 : 48 * t / (25 * η) = 4 * η * t * (3 / 4 * η ^ 2) / (5 / 4 * η ^ 2) ^ 2 := by
        field_simp [ne_of_gt hη]; ring
      exact le_trans (le_of_eq hstep2) hstep1
    have hint_ge : (48 * t / (25 * η)) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) ≤
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (f_pk θ + f_pk (Real.pi - θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
        ((hf_cont.add (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
        hintegrand_ge
    rw [hPt_semi]
    have hdiv_ge := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr (by positivity : 0 ≤ 2 * Real.pi)))
      (le_of_lt ht.1)
    have halg : (2 * Real.pi)⁻¹ * (48 * t / (25 * η) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) / t =
        c_low := by
      dsimp [c_low]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hη, ne_of_gt ht.1]
      ring
    linarith
  have hge : c_low ≤ (deriv F 0).re := ge_of_tendsto htend hlow_ev
  linarith

set_option maxHeartbeats 1500000 in
lemma odd_reflection_holomorphic_extension {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ}
    (hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}))
    (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < h u)
    (hh_zero : ∀ y : ℝ, |y| ≤ η → h ((y : ℂ) * Complex.I) = 0) :
    ∃ (F : ℂ → ℂ) (α : ℝ),
      0 < α ∧
      DifferentiableOn ℂ F (Metric.ball 0 η) ∧
      F 0 = 0 ∧
      deriv F 0 = (α : ℂ) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → (F u).re = h u) := by
  let htilde : ℂ → ℝ := fun u => if 0 ≤ u.re then h u else -h (-star u)
  have htilde_odd : ∀ u : ℂ, ‖u‖ ≤ η → htilde (-star u) = -htilde u := by
    intro u hu
    dsimp [htilde]
    rcases lt_trichotomy u.re 0 with hlt | heq | hgt
    · rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr hlt), neg_neg]
    · set y : ℝ := u.im
      have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u) hu
      rw [ite_eq_left (by linarith), ite_eq_left (by linarith), hneg_im, hu_im, hh_zero y hle, neg_zero]
    · rw [ite_eq_right (by linarith), ite_eq_left (le_of_lt hgt)]
      have hinv : -(starRingEnd ℂ) (-(starRingEnd ℂ) u) = u := by simp
      rw [hinv]
  have htilde_cont : ContinuousOn htilde (Metric.closedBall 0 η) := by
    have hleft_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 ≤ u.re}) :=
      Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re)
    have hright_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | u.re ≤ 0}) :=
      Metric.isClosed_closedBall.inter (isClosed_le Complex.continuous_re continuous_const)
    have hright_cont : ContinuousOn (fun u => -h (-star u)) (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine (hh_cont.comp (Complex.continuous_conj.neg).continuousOn ?_).neg
      intro u hu
      refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1, ?_⟩
      change 0 ≤ (-star u).re
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      linarith [show u.re ≤ 0 from hu.2]
    have hcov : Metric.closedBall (0 : ℂ) η =
        (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) ∪ (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      ext u; constructor
      · intro hu; rcases le_total 0 u.re with h1 | h2 <;> [exact Or.inl ⟨hu, h1⟩; exact Or.inr ⟨hu, h2⟩]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have h1 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) :=
      hh_cont.congr (fun u hu => by dsimp [htilde]; rw [ite_eq_left (show 0 ≤ u.re from hu.2)])
    have h2 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine hright_cont.congr (fun u hu => ?_)
      dsimp [htilde]
      split_ifs with h0
      · have hre0 : u.re = 0 := le_antisymm hu.2 h0
        set y : ℝ := u.im
        have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1)
        rw [hneg_im, hu_im, hh_zero y hle, neg_zero]
      · rfl
    rw [hcov]
    exact h1.union_of_isClosed h2 hleft_cl hright_cl
  let F₀ : ℂ → ℂ := fun u =>
    Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η
  have htilde_ci_C : CircleIntegrable (fun z : ℂ => (htilde z : ℂ)) 0 η :=
    (Complex.continuous_ofReal.comp_continuousOn
      (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
  have htilde_ci_R : CircleIntegrable htilde 0 η :=
    (htilde_cont.mono Metric.sphere_subset_closedBall).circleIntegrable (le_of_lt hη)
  have hF₀_diff : DifferentiableOn ℂ F₀ (Metric.ball 0 η) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul htilde_ci_C).mono (fun z hz hs => by
      rw [abs_of_pos hη, Metric.mem_sphere, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have hF₀_re : ∀ u ∈ Metric.ball (0 : ℂ) η, (F₀ u).re = P u := by
    intro u hu
    dsimp [P]; rw [ite_eq_left hu]
    change (Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η).re = _
    have hu_ns : u ∉ Metric.sphere (0 : ℂ) |η| := by
      rw [abs_of_pos hη, Metric.mem_sphere, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hu; linarith
    rw [re_circleAverage_herglotzRieszKernel_smul htilde_ci_R hu_ns]
    refine Real.circleAverage_congr_sphere (fun z _ => ?_)
    simp [poissonKernel_eq_re_herglotzRieszKernel]
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball 0 η) := by
    have hF₀_an : AnalyticOnNhd ℂ F₀ (Metric.ball 0 η) := hF₀_diff.analyticOnNhd Metric.isOpen_ball
    intro u hu
    have hev : P =ᶠ[𝓝 u] fun w => (F₀ w).re :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) (fun w hw => (hF₀_re w hw).symm)
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hF₀_an u hu).harmonicAt_re
  -- Odd symmetry of `P` on `ball 0 η`
  have hP_odd : ∀ u ∈ Metric.ball (0 : ℂ) η, P (-star u) = -P u := by
    intro u hu
    have hu_neg : -(starRingEnd ℂ) u ∈ Metric.ball (0 : ℂ) η := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    dsimp [P]
    rw [ite_eq_left hu_neg, ite_eq_left hu]
    simp only [Real.circleAverage, smul_eq_mul, Pi.mul_apply]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    have hper : Function.Periodic
        (fun θ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by simp only [circleMap, h1]
      dsimp only; rw [hcm]
    have href : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η (Real.pi - θ)) * htilde (circleMap 0 η (Real.pi - θ)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η φ) * htilde (circleMap 0 η φ)) Real.pi
        (a := 0) (b := 2 * Real.pi)
      have h2 : Real.pi - 2 * Real.pi = -Real.pi := by ring
      have h3 : Real.pi - 0 = Real.pi := by ring
      rw [h2, h3] at h1
      have h4 := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h5 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h6 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h5, h6] at h4
      linarith [h1, h4]
    simp only [Complex.star_def] at href
    rw [href]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have hcm_ref : circleMap 0 η (Real.pi - θ) = -star (circleMap 0 η θ) := by
      simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
      rw [hexp]; ring
    have hcm_norm : ‖circleMap 0 η θ‖ = η := by simp [abs_of_pos hη]
    rw [hcm_ref, htilde_odd (circleMap 0 η θ) (le_of_eq hcm_norm)]
    have hpk : poissonKernel 0 (-star u) (-star (circleMap 0 η θ)) = poissonKernel 0 u (circleMap 0 η θ) := by
      simp only [poissonKernel_def, sub_zero, norm_neg, norm_star]
      have hsub : -star (circleMap 0 η θ) - -star u = -star (circleMap 0 η θ - u) := by
        simp; ring
      rw [hsub, norm_neg, norm_star]
    simp only [Complex.star_def] at hpk ⊢
    rw [hpk]; ring
  have hP_imag_zero : ∀ y : ℝ, |y| < η → P ((y : ℂ) * Complex.I) = 0 := by
    intro y hy
    have hmem : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]; exact hy
    have hself : -star ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    have h1 := hP_odd ((y : ℂ) * Complex.I) hmem
    rw [hself] at h1
    linarith
  -- Boundary continuity of `P` on `closedBall 0 η`
  have hP_cont : ContinuousOn P (Metric.closedBall 0 η) := by
    intro ζ hζ
    by_cases hζ_in : ζ ∈ Metric.ball (0 : ℂ) η
    · exact ((hP_harm ζ hζ_in).1.continuousAt).continuousWithinAt
    · have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) η := by
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ_in
        rw [Metric.mem_sphere, dist_zero_right]; linarith
      have hPζ : P ζ = htilde ζ := by dsimp [P]; rw [ite_eq_right hζ_in]
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) η).image_of_continuousOn htilde_cont).isBounded.subset_closedBall (0 : ℝ)
      have hM_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) η, |htilde z| ≤ max M 1 := fun z hz =>
        le_trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨z, hz, rfl⟩) (le_max_left _ _)
      rw [ContinuousWithinAt, hPζ, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp (htilde_cont ζ hζ) (ε / 2) (half_pos hε)
      have hMpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδ_rad : 0 < min (δ / 2) (ε * (δ / 2) ^ 2 / (16 * η * max M 1)) :=
        lt_min (half_pos hδ) (by positivity)
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hδ_rad)) ?_
      rintro u ⟨hu_cb, hu_near⟩
      by_cases hu_ball : u ∈ Metric.ball (0 : ℂ) η
      · have hpk_one : Real.circleAverage (poissonKernel 0 u) 0 η = 1 := by
          have h1 := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
            (f := fun _ : ℂ => (1 : ℝ)) (c := 0) (R := η) (InnerProductSpace.harmonicOnNhd_const 1) hu_ball
          have heq : (poissonKernel 0 u • fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 u := funext fun _ => mul_one _
          rw [heq] at h1; exact h1
        have hpk_cont : ContinuousOn (poissonKernel 0 u) (Metric.sphere 0 η) := by
          have heq : poissonKernel 0 u = fun z => (‖z‖ ^ 2 - ‖u‖ ^ 2) / ‖z - u‖ ^ 2 := by
            ext z; simp [poissonKernel_def]
          rw [heq]
          refine ((continuousOn_id.norm.pow 2).sub continuousOn_const).div
            (((continuousOn_id.sub continuousOn_const).norm.pow 2)) (fun z hz => ?_)
          have hzu : z - u ≠ 0 := by
            intro h0; have h1 : z = u := sub_eq_zero.mp h0
            rw [Metric.mem_sphere, dist_zero_right] at hz
            rw [Metric.mem_ball, dist_zero_right] at hu_ball
            rw [h1] at hz; linarith
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hzu)
        have hdiff : P u - htilde ζ =
            Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η := by
          dsimp [P]; rw [ite_eq_left hu_ball]
          have hci1 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde z) 0 η :=
            (hpk_cont.mul (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
          have hci2 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde ζ) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have heq : (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) =
              (fun z => poissonKernel 0 u z * htilde z) - (fun z => poissonKernel 0 u z * htilde ζ) := by
            ext z; simp [mul_sub]
          rw [heq, Real.circleAverage_sub hci1 hci2]
          have hconst : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η = htilde ζ := by
            have h1 : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η =
                Real.circleAverage (poissonKernel 0 u) 0 η * htilde ζ := by
              simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
            rw [h1, hpk_one, one_mul]
          change Real.circleAverage (fun z => poissonKernel 0 u z * htilde z) 0 η - htilde ζ = _
          linarith
        rw [Real.dist_eq, hdiff]
        have hu_norm_lt : ‖u‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
        have hu_dist_δ : ‖u - ζ‖ < δ / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_left _ _) hu_near
        have hu_dist_eps : ‖u - ζ‖ < ε * (δ / 2) ^ 2 / (16 * η * max M 1) := by
          simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hu_near
        have hptwise : ∀ z ∈ Metric.sphere (0 : ℂ) η,
            |poissonKernel 0 u z * (htilde z - htilde ζ)| ≤ poissonKernel 0 u z * (ε / 2) + (ε / 4) := by
          intro z hz
          have hz_norm : ‖z‖ = η := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          have hpk_nn : 0 ≤ poissonKernel 0 u z := by
            simp only [poissonKernel_def, sub_zero, hz_norm]
            exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)
          rw [abs_mul, abs_of_nonneg hpk_nn]
          by_cases hclose : dist z ζ < δ
          · have hlt := hδ_cont (Metric.sphere_subset_closedBall hz) hclose
            rw [Real.dist_eq] at hlt
            have h1 : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ poissonKernel 0 u z * (ε / 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) hpk_nn
            linarith
          · push Not at hclose
            have hzu_ge : δ / 2 ≤ ‖z - u‖ := by
              rw [dist_eq_norm] at hclose
              have htri : ‖z - ζ‖ ≤ ‖z - u‖ + ‖u - ζ‖ := by
                calc ‖z - ζ‖ = ‖(z - u) + (u - ζ)‖ := by ring_nf
                  _ ≤ ‖z - u‖ + ‖u - ζ‖ := norm_add_le _ _
              linarith
            have hpk_small : poissonKernel 0 u z ≤ 2 * η * ‖u - ζ‖ / (δ / 2) ^ 2 := by
              simp only [poissonKernel_def, sub_zero, hz_norm]
              have hnum : η ^ 2 - ‖u‖ ^ 2 ≤ 2 * η * ‖u - ζ‖ := by
                have h1 : η - ‖u‖ ≤ ‖u - ζ‖ := by
                  have := norm_sub_norm_le ζ u
                  rw [show ‖ζ‖ = η by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph, norm_sub_rev] at this
                  exact this
                nlinarith [norm_nonneg u, hη]
              exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hδ))
                (pow_le_pow_left₀ (le_of_lt (half_pos hδ)) hzu_ge 2)
            have hdiff_le : |htilde z - htilde ζ| ≤ 2 * max M 1 := by
              have h1 := hM_bound z (Metric.sphere_subset_closedBall hz)
              have h2 := hM_bound ζ hζ
              linarith [abs_sub (htilde z) (htilde ζ)]
            have hprod_le : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ ε / 4 := by
              have hlt1 := (lt_div_iff₀ (by positivity : 0 < 16 * η * max M 1)).mp hu_dist_eps
              have hlt2 : (2 * η * ‖u - ζ‖ / (δ / 2) ^ 2) * (2 * max M 1) < ε / 4 := by
                have hden : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
                rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
                linarith
              have h1 := mul_le_mul hpk_small hdiff_le (abs_nonneg _) (by positivity)
              linarith
            have h2 : 0 ≤ poissonKernel 0 u z * (ε / 2) := mul_nonneg hpk_nn (by linarith)
            linarith
        have hci_abs : CircleIntegrable (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η :=
          ((hpk_cont.mul ((htilde_cont.mono Metric.sphere_subset_closedBall).sub continuousOn_const)).abs).circleIntegrable (le_of_lt hη)
        have hci_rhs : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η :=
          ((hpk_cont.mul continuousOn_const).add continuousOn_const).circleIntegrable (le_of_lt hη)
        have habs_le : |Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η| ≤
            Real.circleAverage (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η := by
          simpa [Real.norm_eq_abs] using Real.norm_circleAverage_le_circleAverage_norm
            (f := fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) (c := 0) (R := η)
        have hmono : Real.circleAverage (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η ≤
            Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η :=
          Real.circleAverage_mono hci_abs hci_rhs (fun z hz => hptwise z (by rwa [abs_of_pos hη] at hz))
        have hrhs_val : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η =
            3 * ε / 4 := by
          have hci_a : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2)) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have hci_b : CircleIntegrable (fun _ : ℂ => ε / 4) 0 η := circleIntegrable_const _ _ _
          have hadd := Real.circleAverage_add hci_a hci_b
          have hmul : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2)) 0 η =
              Real.circleAverage (poissonKernel 0 u) 0 η * (ε / 2) := by
            simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
          have hcst := Real.circleAverage_const (a := ε / 4) (c := 0) (R := η)
          change Real.circleAverage ((fun z => poissonKernel 0 u z * (ε / 2)) + (fun _ => ε / 4)) 0 η = _
          rw [hadd, hmul, hpk_one, hcst]
          ring
        linarith
      · have hPu : P u = htilde u := by dsimp [P]; rw [ite_eq_right hu_ball]
        rw [hPu]
        have hlt : dist u ζ < δ := lt_trans
          (by simpa [Metric.mem_ball] using Metric.ball_subset_ball (min_le_left _ _) hu_near)
          (by linarith)
        exact lt_trans (hδ_cont hu_cb hlt) (by linarith)
  -- Identify `P = h` on `H_η := ball 0 η ∩ {Re > 0}` by the harmonic max/min principle!
  set H : Set ℂ := Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}
  have hH_open : IsOpen H := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hH_bdd : Bornology.IsBounded H := Metric.isBounded_ball.subset inter_subset_left
  have hclH_sub : closure H ⊆ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 ≤ u.re} := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re))
    rintro u ⟨hu1, hu2⟩
    exact ⟨Metric.ball_subset_closedBall hu1, le_of_lt (show 0 < u.re from hu2)⟩
  have hfrontH_eq : ∀ u ∈ frontier H, P u = h u := by
    intro u hu
    have hu_cl := hclH_sub (frontier_subset_closure hu)
    have hu_notH : u ∉ H := by intro hm; exact hu.2 (hH_open.interior_eq.symm ▸ hm)
    by_cases hre0 : u.re = 0
    · have hu_im : u = (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0]
      have him_le : |u.im| ≤ η := le_trans (Complex.abs_im_le_norm u)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cl.1)
      rw [hu_im, hh_zero u.im him_le]
      by_cases hlt : |u.im| < η
      · exact hP_imag_zero u.im hlt
      · have hnotball : (u.im : ℂ) * Complex.I ∉ Metric.ball (0 : ℂ) η := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]; linarith
        dsimp [P]; rw [ite_eq_right hnotball]; dsimp [htilde]
        rw [ite_eq_left (by simp), hh_zero u.im him_le]
    · have hu_re_pos : 0 < u.re := lt_of_le_of_ne hu_cl.2 (Ne.symm hre0)
      have hnotball : u ∉ Metric.ball (0 : ℂ) η := fun hb => hu_notH ⟨hb, hu_re_pos⟩
      dsimp [P]; rw [ite_eq_right hnotball]; dsimp [htilde]; rw [ite_eq_left (show 0 ≤ u.re from hu_cl.2)]
  have hP_eq_h : ∀ u ∈ H, P u = h u := by
    have h1 := s2_harmonic_le_of_frontier_le hH_open hH_bdd (M := 0)
      ((hP_harm.mono inter_subset_left).sub hh_harm)
      ((hP_cont.mono (hclH_sub.trans inter_subset_left)).sub (hh_cont.mono hclH_sub))
      (fun u hu => by simp [hfrontH_eq u hu])
    have h2 := s2_harmonic_le_of_frontier_le hH_open hH_bdd (M := 0)
      (hh_harm.sub (hP_harm.mono inter_subset_left))
      ((hh_cont.mono hclH_sub).sub (hP_cont.mono (hclH_sub.trans inter_subset_left)))
      (fun u hu => by simp [hfrontH_eq u hu])
    intro u hu
    have ha := h1 u hu; have hb := h2 u hu
    simp only [Pi.sub_apply] at ha hb
    linarith
  -- Set `F u := F₀ u - F₀ 0`
  let F : ℂ → ℂ := fun u => F₀ u - F₀ 0
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 η) := hF₀_diff.sub (differentiableOn_const _)
  have hF0 : F 0 = 0 := sub_self _
  have hF0_re : (F₀ 0).re = 0 := by
    rw [hF₀_re 0 (Metric.mem_ball_self hη)]
    simpa using hP_imag_zero 0 (by simpa using hη)
  have hF_re_P : ∀ u ∈ Metric.ball (0 : ℂ) η, (F u).re = P u := by
    intro u hu
    change (F₀ u - F₀ 0).re = P u
    rw [Complex.sub_re, hF₀_re u hu, hF0_re, sub_zero]
  have hF_re_h : ∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → (F u).re = h u := fun u hu hre =>
    (hF_re_P u hu).trans (hP_eq_h u ⟨hu, hre⟩)
  -- Show `(deriv F 0).im = 0` from `(F (y * I)).re = 0` for `|y| < η`
  have hF_hasDeriv0 : HasDerivAt F (deriv F 0) 0 :=
    (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη))).hasDerivAt
  have hderiv_im : (deriv F 0).im = 0 := by
    have hpath : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have hF_fd : HasFDerivAt F (deriv F 0 • (1 : ℂ →L[ℝ] ℂ)) (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hF_hasDeriv0.complexToReal_fderiv
    have hcomp : HasDerivAt (fun y : ℝ => F ((y : ℂ) * Complex.I)) (deriv F 0 * Complex.I) (0 : ℝ) := by
      simpa [Function.comp_def, smul_apply, one_apply_eq_self, smul_eq_mul] using hF_fd.comp_hasDerivAt (0 : ℝ) hpath
    have hre_d : HasDerivAt (fun y : ℝ => (F ((y : ℂ) * Complex.I)).re) (deriv F 0 * Complex.I).re (0 : ℝ) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hre_zero : (fun y : ℝ => (F ((y : ℂ) * Complex.I)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with y hy
      have hy_abs : |y| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hy_ball : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one]; exact hy_abs
      rw [hF_re_P _ hy_ball, hP_imag_zero y hy_abs]
    have h0 := hre_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hre_zero)
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at h0
    linarith
  have hderiv_re_pos : 0 < (deriv F 0).re :=
    odd_reflection_deriv_re_pos hη hh_cont hh_pos htilde_odd htilde_cont hF0 hF_hasDeriv0 hF_re_P
  refine ⟨F, (deriv F 0).re, hderiv_re_pos, hF_diff, hF0, ?_, hF_re_h⟩
  apply Complex.ext <;> simp [hderiv_im]

lemma mem_tangentDisc_iff_re_pos {v w : ℂ} {s : ℝ} (hs : 0 < s) (hw : w ≠ 0) :
    w ∈ tangentDisc v s ↔ 0 < ((s : ℂ) * v / w - (1 / 2 : ℂ)).re := by
  have hw_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have h1 : ‖w - (s : ℂ) * v‖ < s * ‖v‖ ↔ ‖w - (s : ℂ) * v‖ ^ 2 < (s * ‖v‖) ^ 2 := by
    constructor
    · intro h; nlinarith [norm_nonneg (w - (s : ℂ) * v), mul_nonneg (le_of_lt hs) (norm_nonneg v)]
    · intro h; nlinarith [norm_nonneg (w - (s : ℂ) * v), mul_nonneg (le_of_lt hs) (norm_nonneg v)]
  have h2 : ‖w - (s : ℂ) * v‖ ^ 2 - (s * ‖v‖) ^ 2 =
      -2 * Complex.normSq w * ((s : ℂ) * v / w - (1 / 2 : ℂ)).re := by
    have hns_sub : ‖w - (s : ℂ) * v‖ ^ 2 = Complex.normSq (w - (s : ℂ) * v) :=
      (Complex.normSq_eq_norm_sq _).symm
    have hns_v : ‖v‖ ^ 2 = Complex.normSq v := (Complex.normSq_eq_norm_sq _).symm
    rw [hns_sub, mul_pow, hns_v, Complex.sub_re, Complex.div_re,
      show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hne : w.re * w.re + w.im * w.im ≠ 0 := by
      simpa [Complex.normSq_apply] using ne_of_gt hw_pos
    have hne2 : w.re ^ 2 + w.im ^ 2 ≠ 0 := fun h0 => hne (by linear_combination h0)
    field_simp [hne, hne2]
    ring
  change ‖w - (s : ℂ) * v‖ < s * ‖v‖ ↔ _
  rw [h1]
  constructor
  · intro h; nlinarith [h2, hw_pos]
  · intro h; nlinarith [h2, hw_pos]

end DualSmale.Proofs
end
end
