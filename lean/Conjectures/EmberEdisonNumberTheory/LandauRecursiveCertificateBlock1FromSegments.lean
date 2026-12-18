import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Conditional assembly of the whole 192-cell block 192 through 383 from six
adjacent 32-cell certificates.

The six hypotheses are exactly the six segment equalities delivered alongside this
module.  The conclusion follows from the archived range additivity law alone, so
this module stays valid independently of whether the six segment modules have been
merged into the main branch yet. -/
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1FromSegments
        (h0 : Landau.recursiveCertificateDataRange 1200 300 160 192 32 = ⟨26885694736544, 9997839916149, 5369758437640, 32⟩)
    (h1 : Landau.recursiveCertificateDataRange 1200 300 160 224 32 = ⟨26429002002768, 10531970309699, 6389675278593, 32⟩)
    (h2 : Landau.recursiveCertificateDataRange 1200 300 160 256 32 = ⟨25744261525754, 10875227884174, 7586535178786, 32⟩)
    (h3 : Landau.recursiveCertificateDataRange 1200 300 160 288 32 = ⟨24998657949540, 11202831425778, 8991073711194, 32⟩)
    (h4 : Landau.recursiveCertificateDataRange 1200 300 160 320 32 = ⟨24204885016559, 11536184623440, 10641886510397, 32⟩)
    (h5 : Landau.recursiveCertificateDataRange 1200 300 160 352 32 = ⟨23353331171410, 11873256913919, 12589434725785, 32⟩) :
    Landau.recursiveCertificateDataRange 1200 300 160 192 192 =
      ⟨151615832402575, 66017311073159, 51568363842395, 192⟩ := by
  have split := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.1 1200 300 160 192
  have h64 : Landau.recursiveCertificateDataRange 1200 300 160 192 64 =
      ⟨53314696739312, 20529810225848, 11759433716233, 64⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 192 32)
            (Landau.recursiveCertificateDataRange 1200 300 160 224 32) := split 32 32
      _ = _ := by rw [h0, h1] <;> rfl
  have h96 : Landau.recursiveCertificateDataRange 1200 300 160 192 96 =
      ⟨79058958265066, 31405038110022, 19345968895019, 96⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 192 64)
            (Landau.recursiveCertificateDataRange 1200 300 160 256 32) := split 64 32
      _ = _ := by rw [h64, h2] <;> rfl
  have h128 : Landau.recursiveCertificateDataRange 1200 300 160 192 128 =
      ⟨104057616214606, 42607869535800, 28337042606213, 128⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 192 96)
            (Landau.recursiveCertificateDataRange 1200 300 160 288 32) := split 96 32
      _ = _ := by rw [h96, h3] <;> rfl
  have h160 : Landau.recursiveCertificateDataRange 1200 300 160 192 160 =
      ⟨128262501231165, 54144054159240, 38978929116610, 160⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 192 128)
            (Landau.recursiveCertificateDataRange 1200 300 160 320 32) := split 128 32
      _ = _ := by rw [h128, h4] <;> rfl
  have h192 : Landau.recursiveCertificateDataRange 1200 300 160 192 192 =
      ⟨151615832402575, 66017311073159, 51568363842395, 192⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 192 160)
            (Landau.recursiveCertificateDataRange 1200 300 160 352 32) := split 160 32
      _ = _ := by rw [h160, h5] <;> rfl
  exact h192
