import Conjectures.Goldbach.Anon13Eventual.ApBlockCPrim

namespace AP.Q

/-- The formula checks the two parts of the arithmetic subsequence and their
agreement with the original power sum at the required initial indices. -/
theorem sat_blockC (e : Env) (k m d r : ℕ) (A Z : Vec) (t : MP) (a w b y : Vec) :
    Sat e (blockC (k,m,d,r) ((A,Z),t,(a,w),(b,y))) ↔
      Block r (arr e k A) (arr e k Z) (ev e t) (arr e m a) (arr e m w) (arr e d b) (arr e d y) := by
  have hm : 1 ≤ m ∨ d ≤ 0 ↔ (m = 0 → d = 0) := by omega
  simp only [blockC, Block, sat_andC, sat_posC, sat_orC, sat_testLE, hm, sat_injC]
  refine and_congr_right fun ht => ?_
  rw [sat_allFin, sat_allFin, sat_allN]
  simp only [sat_andC, sat_notC, sat_same, sat_unitC, sat_anyFin, sat_lessC e _ t ht,
    ce_cc, Int.cast_zero, ce_cmul, ce_co, ce_cpow, ce_cadd, ce_psum, ne_eq]
  rfl

end AP.Q
