import Conjectures.Goldbach.Ogp13DominantTail.OgQExp

namespace OG.Q
open AP.Q

/-- The block test with flattened coefficients, adapting Anon13Eventual.ApBlockC. -/
theorem sat_groupC (e : Env) (K m d r : ℕ) (t : MP) (a w b y : Vec) :
    Sat e (groupC (K,m,d,r) (t,(a,w),(b,y))) ↔ Block K (sub (readSeq e) K r)
      (ev e t) (arr e m a) (arr e m w) (unpack d K (arr e (d*K) b)) (arr e d y) := by
  have hm : 1 ≤ m ∨ d ≤ 0 ↔ (m = 0 → d = 0) := by omega
  simp only [groupC, Block, sat_andC, sat_posC, sat_orC, sat_testLE, hm, sat_injC]
  refine and_congr_right fun ht => ?_
  rw [sat_allFin, sat_lowC e K d t b y ht, sat_allN]
  simp only [sat_andC, sat_notC, sat_same, sat_unitC, ce_cc, Int.cast_zero, ce_cv, ce_cmul,
    ce_co, ce_cpow, ce_cadd, ce_psum, ce_expC, ne_eq]
  rfl

end OG.Q
