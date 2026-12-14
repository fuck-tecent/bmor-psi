import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DeligneProof
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
      tations, e-
      laborations, or other modifications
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
-/

open Finset

private theorem residue_nonzero {p x : ℕ} [Fact p.Prime] (hx : x ∈ Ico 1 p) :
    (x : ZMod p) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  obtain ⟨hx₁, hxp⟩ := mem_Ico.mp hx
  rw [ZMod.val_natCast_of_lt hxp, ZMod.val_zero] at hv
  omega

private theorem sum_units_over_residues {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    (∑ u : (ZMod p)ˣ, f u) = ∑ x ∈ Ico 1 p, f (x : ZMod p) := by
  classical
  refine sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p).val) ?_ ?_ ?_ ?_
  · intro u _
    have hn : (u : ZMod p).val ≠ 0 := by
      intro h
      exact Units.ne_zero u (by simpa only [h, Nat.cast_zero] using (ZMod.natCast_zmod_val (u : ZMod p)).symm)
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn, ZMod.val_lt _⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective p h)
  · intro x hx
    refine ⟨Units.mk0 _ (residue_nonzero hx), mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (mem_Ico.mp hx).2
  · intro u _
    rw [ZMod.natCast_zmod_val]

private theorem residue_inverse {p x y : ℕ} [Fact p.Prime]
    (hx : x ∈ Ico 1 p) (hy : y ∈ Ico 1 p) :
    ((((x * y) ^ (p - 2)) % p : ℕ) : ZMod p) = ((x : ZMod p) * (y : ZMod p))⁻¹ := by
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_mul]
  have hz := mul_ne_zero (residue_nonzero hx) (residue_nonzero hy)
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hs : p - 2 + 1 = p - 1 := by omega
  apply mul_right_cancel₀ hz
  rw [← pow_succ, hs, ZMod.pow_card_sub_one_eq_one hz, inv_mul_cancel₀ hz]

private theorem residue_phase {p x y : ℕ} [Fact p.Prime] (a : ℤ)
    (hx : x ∈ Ico 1 p) (hy : y ∈ Ico 1 p) :
    ZMod.stdAddChar ((x : ZMod p) + (y : ZMod p) + (a : ZMod p) * ((x : ZMod p) * (y : ZMod p))⁻¹) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((x : ℂ) + (y : ℂ) + (a : ℂ) * (((((x * y) ^ (p - 2)) % p : ℕ) : ℝ) : ℂ)) / (p : ℂ))) := by
  let w := ((x * y) ^ (p - 2)) % p
  let b : ℤ := (x : ℤ) + (y : ℤ) + a * (w : ℤ)
  have hb : (b : ZMod p) =
      (x : ZMod p) + (y : ZMod p) + (a : ZMod p) * ((x : ZMod p) * (y : ZMod p))⁻¹ := by
    simp only [b, Int.cast_add, Int.cast_mul, Int.cast_natCast, w, residue_inverse hx hy]
  rw [← hb, ZMod.stdAddChar_coe, mul_div_assoc]
  simp only [b, w, Int.cast_add, Int.cast_mul, Int.cast_natCast, Complex.ofReal_natCast]

private theorem hyper_kloosterman_three {R : Type*} [Field R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (a : Rˣ) :
    AddChar.hyperKloostermanSum ψ 3 a =
      ∑ x : Rˣ, ∑ y : Rˣ, ψ ((x : R) + (y : R) + (a : R) * ((x : R) * (y : R))⁻¹) := by
  classical
  rw [AddChar.hyperKloostermanSum_succ ψ 2 a]
  simp_rw [AddChar.hyperKloostermanSum_succ ψ 1, AddChar.hyperKloostermanSum_one, sum_mul]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
  congr 1
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
  ring

private theorem hyper_kloosterman_three_eq_frozen {p : ℕ} [Fact p.Prime] (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) 3 (Units.mk0 (a : ZMod p) ha) =
      ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((x : ℂ) + (y : ℂ) + (a : ℂ) * (((((x * y) ^ (p - 2)) % p : ℕ) : ℝ) : ℂ)) / (p : ℂ))) := by
  classical
  rw [hyper_kloosterman_three]
  change (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
    ZMod.stdAddChar ((x : ZMod p) + (y : ZMod p) + (a : ZMod p) * ((x : ZMod p) * (y : ZMod p))⁻¹)) = _
  rw [sum_units_over_residues (fun z : ZMod p => ∑ y : (ZMod p)ˣ,
    ZMod.stdAddChar (z + (y : ZMod p) + (a : ZMod p) * (z * (y : ZMod p))⁻¹))]
  refine sum_congr rfl (fun x hx => ?_)
  rw [sum_units_over_residues (fun z : ZMod p =>
    ZMod.stdAddChar ((x : ZMod p) + z + (a : ZMod p) * ((x : ZMod p) * z)⁻¹))]
  exact sum_congr rfl (fun y hy => residue_phase a hx hy)

theorem Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound : (letI := Classical.propDecidable;
∀ (p : ℕ) (a : ℤ),
  Nat.Prime p → ¬ ((p : ℤ) ∣ a) →
  ‖∑ x ∈ Finset.Ico 1 p, ∑ y ∈ Finset.Ico 1 p,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((x : ℂ) + (y : ℂ) + (a : ℂ) * (((((x * y) ^ (p - 2)) % p : ℕ) : ℝ) : ℂ)) / (p : ℂ)))‖ ≤
    3 * (p : ℝ)) := by
  classical
  intro p a hp ha
  letI : Fact p.Prime := ⟨hp⟩
  have hane : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hψ : (ZMod.stdAddChar (N := p)) ≠ 1 := by
    intro h
    have heq : ZMod.stdAddChar (0 : ZMod p) = ZMod.stdAddChar (1 : ZMod p) := by rw [h]; rfl
    exact zero_ne_one (ZMod.injective_stdAddChar heq)
  have h := Dwork.deligne_hyperKloosterman_bound_proof (n := 3) hψ (by decide)
    (Units.mk0 (a : ZMod p) hane)
  rw [hyper_kloosterman_three_eq_frozen a hane] at h
  simpa using h.trans_eq (by norm_num [ZMod.card])
