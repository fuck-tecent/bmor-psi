import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_NormalForm
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_WeightComparison

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC MvPolynomial

variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s]

 

def Orbit.pointMat (o : Orbit p B) (q : ℕ) (g : Reduct d s p) :
    Matrix (Ambient p B q) (Ambient p B q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val

 
def testProj (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :
    Matrix (Aperture p B q a) (Ambient p B q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0

omit [NeZero d] [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p B q a) (v : Ambient p B q) :
    testProj p B q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl

structure FrameData (o : Orbit p B) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p B q a)
  frame : Reduct d s p → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)
  left_inv (g : Reduct d s p) : testProj p B q a * frame g = 1
   

  liftAmbient (g : Reduct d s p)
      (P : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p B q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)

def FrameData.packet {o : Orbit p B} {q : ℕ} {a : ℝ}
    (fr : FrameData o q a) : Decoder.Packet (Reduct d s p) p where
  V := Ambient p B q
  B := Aperture p B q a
  inhB := fr.nonempty
  π := testProj p B q a
  F := fr.frame
  left_inv := fr.left_inv

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
