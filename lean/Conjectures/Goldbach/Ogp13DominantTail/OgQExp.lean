import Conjectures.Goldbach.Ogp13DominantTail.OgPack
import Conjectures.Goldbach.Anon13Eventual.ApAtoms
import Conjectures.Goldbach.Anon13Eventual.ApRange
import Conjectures.Goldbach.Anon13Eventual.ApVec

namespace OG.Q
open AP.Q Polynomial

/- Read each range sum over its finite index type as in AP.Q.ce_psum. -/
private theorem ce_polyAt (e : Env) (K d n : ℕ) (b : Vec) (i : Fin d) :
    ce e (polyAt (K,i.val,n) b) = (unpack d K (arr e (d*K) b) i).eval (n : ℂ) := by
  simp only [polyAt, ce_csum, List.map_map, Function.comp_def, ce_cmul, ce_cpow,
    ce_cc, Int.cast_natCast]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  simp only [unpack, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rfl

theorem ce_expC (e : Env) (K d n : ℕ) (b y : Vec) : ce e (expC (K,d,n) (b,y)) =
    expSum (arr e d y) (unpack d K (arr e (d*K) b)) n := by
  simp only [expC, ce_csum, List.map_map, Function.comp_def, ce_cmul, ce_cpow]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun x => x * arr e d y i ^ n)
    (ce_polyAt e K d n b i)

theorem sat_lowC (e : Env) (K d : ℕ) (t : MP) (b y : Vec) (ht : 0 < ev e t) :
    Sat e (lowC (K,d) (t,b,y)) ↔
    ∀ i, arr e d y i ≠ 0 ∧ ‖arr e d y i‖ < ev e t ∧
      unpack d K (arr e (d*K) b) i ≠ 0 ∧ (unpack d K (arr e (d*K) b) i).natDegree < K := by
  simp only [lowC, sat_allFin, sat_andC, sat_notC, sat_same, sat_lessC e _ t ht, ce_cc,
    Int.cast_zero, sat_anyFin]
  refine forall_congr' fun i => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [and_iff_left_of_imp (unpack_deg d K (arr e (d*K) b) i)]
  exact (unpack_ne d K (arr e (d*K) b) i).symm

end OG.Q
