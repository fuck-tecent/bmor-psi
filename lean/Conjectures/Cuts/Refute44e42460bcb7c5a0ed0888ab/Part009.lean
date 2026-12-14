import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part008

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/
/- Further changes in this part: limit options (maxHeartbeats, maxRecDepth) added; the proof of walk_clean_word
   is split into the lemmas walk_clean_lt, walk_clean_exists and walk_clean_finish (same statement and steps). -/

section

namespace Long713

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem disproof : ¬ Statement := by
  intro h
  obtain ⟨q,G,I,L,M,B,hq,hn,hfree,hcost,hdest,hpos,hfirst,hsecond⟩ := test_steps h
  exact L.force q hq hn hcost hdest hpos hfirst hsecond hfree

end Long713

end
