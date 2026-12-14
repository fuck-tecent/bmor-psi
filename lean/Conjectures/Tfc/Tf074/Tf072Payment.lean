import Conjectures.Tfc.Tf074.Tf072AverageRows
import Conjectures.Tfc.Tf074.Tf072RefinementD
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.Payment
section
/- Row estimates on the remaining panels and assembly of the three conclusions. -/

section
namespace Scout072.Cert

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
def contactT : ℕ := 1002750000000000
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
def contactSlope : Net := cutNet curveC 1 55
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
def contactRim : Net := cutNet curveC 0 78

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem contact_payment :
    nearCheck r591 r591 contactT contactSlope.first contactSlope.last contactSlope.inner
      contactRim.first contactRim.last contactRim.inner = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
def bandMiddle (i j : ℕ) : Panel := ⟨cutNet curveC 0 86,cutNet curveD i j⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma bandMiddle_bound (i j : ℕ) : TableBound (bandMiddle i j).nodes :=
  (curveC_bound.cut 0 86).append (curveD_bound.cut i j)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid0 : (bandMiddle 0 11).averaged r591 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid11 : (bandMiddle 11 22).averaged r591 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid22 : (bandMiddle 22 33).averaged r591 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid33 : (bandMiddle 33 44).averaged r591 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid44 : (bandMiddle 44 55).averaged r591 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid55 : (bandMiddle 55 66).averaged r591 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid66 : (bandMiddle 66 77).averaged r591 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem slabPaid77 : (bandMiddle 77 88).averaged r591 = true := by decide +kernel


end Scout072.Cert
end

section
namespace Scout072.Cert

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def matrixRows : List Panel :=
  [bandMiddle 0 11,bandMiddle 11 22,bandMiddle 22 33,bandMiddle 33 44,
   bandMiddle 44 55,bandMiddle 55 66,bandMiddle 66 77,bandMiddle 77 88]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma prepend_paid {B : Box} {T U : ℕ} {p q : Panel} {ps : List Panel}
    (hs : T = p.slabs.first.pos) (hp : p.averaged B = true)
    (hq : averagedPanels B p.slabs.last.pos U (q::ps) = true) :
    averagedPanels B T U (p::q::ps) = true := by
  rw [averagedPanels,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hs,hp⟩,hq⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma close_paid {B : Box} {T U : ℕ} {p : Panel}
    (hs : T = p.slabs.first.pos) (hp : p.averaged B = true)
    (hu : p.slabs.last.pos = U) : averagedPanels B T U [p] = true := by
  rw [averagedPanels,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hs,hp⟩,decide_eq_true hu⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem matrixRows_paid : averagedPanels r591 contactT farT matrixRows = true := by
  unfold matrixRows
  refine prepend_paid rfl slabPaid0 ?_
  refine prepend_paid rfl slabPaid11 ?_
  refine prepend_paid rfl slabPaid22 ?_
  refine prepend_paid rfl slabPaid33 ?_
  refine prepend_paid rfl slabPaid44 ?_
  refine prepend_paid rfl slabPaid55 ?_
  refine prepend_paid rfl slabPaid66 ?_
  exact close_paid rfl slabPaid77 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem matrixRows_bound : TableBound (panelNodes matrixRows) := by
  simp only [matrixRows,panelNodes]
  apply (bandMiddle_bound 0 11).append
  apply (bandMiddle_bound 11 22).append
  apply (bandMiddle_bound 22 33).append
  apply (bandMiddle_bound 33 44).append
  apply (bandMiddle_bound 44 55).append
  apply (bandMiddle_bound 55 66).append
  apply (bandMiddle_bound 66 77).append
  apply (bandMiddle_bound 77 88).append
  simp [TableBound,Fits]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def finalChart : Chart := ⟨contactT,farT,contactSlope,contactRim,matrixRows,farRim⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem finalChart_universal : finalChart.Universal :=
  (curveC_bound.cut 1 55).append ((curveC_bound.cut 0 78).append
    (matrixRows_bound.append (seedKnots_bound.cut 0 73)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem finalChart_paid : finalChart.averaged r591 r591 = true := by
  simp only [Chart.averaged,Bool.and_eq_true]
  exact ⟨⟨contact_payment,matrixRows_paid⟩,far_payment⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem solved_072 : RawTF072 :=
  averaged_raw r591_spec r591_spec finalChart_universal finalChart_paid


end Scout072.Cert
end
end

end TF075Prior
