import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzField
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzBounds
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzComputable
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzPeriod
import Mathlib
import Conjectures.Erdos.SkolemInputCertificate
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzRadical

/- Integer recurrences. For a residue class with a nonzero summand,
   discard zero terms and take an inclusion-minimal vanishing subsum.
   The resulting tuple satisfies the uniform radical estimate of
   Conjectures.Erdos.SkolemUniformRadical (yiffyi, abc37e5de).
   All constants below are computed from the order. -/

namespace Sz13

set_option maxHeartbeats 1400000 in
theorem active : SkolemPeriod.Active := by
  classical
  obtain ⟨A,B,hA,hB,hrad⟩ := Sz13.uniform
  obtain ⟨C,hC,hinput⟩ := Conjectures.Erdos.SkolemInputCertificate
  obtain ⟨F,hF,hcomp⟩ := computable_bound A B C hA hB hC
  refine ⟨F,hF,?_⟩
  intro k hk L c u hu M hM hc hv r hr s hs hsk α P hrep n hn hactive
  obtain ⟨K,instF,instK,σ,hd,a,Q,ha,hdisc,hcoeff⟩ :=
    hinput k hk c u hu M hM hc hv r hr s hs hsk α P hrep
  let U := (C k : ℝ) * (1 + Real.log (M : ℝ))
  let V := U + (k : ℝ) + k * Real.log ((n : ℝ)+2)
  obtain ⟨m,hm,hms,x,y,hx,hy,hne,hxH,hyH,hsum,hmin⟩ :=
    evaluate (L := L) (r := r) (u := u) hk hrep ha U hcoeff hn hactive
  have hD : 1 ≤ k.factorial := Nat.factorial_pos k
  have ht := hrad m k.factorial hm hD K hd (fun i => y i * x i ^ n)
    (fun i => mul_ne_zero (hy i) (pow_ne_zero _ (hx i))) hsum hmin
  have hU : 0 ≤ U := mul_nonneg (by positivity) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))))
  have hV : 0 ≤ V := by
    have hl : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    unfold V
    positivity
  apply hcomp k M m r n hk hM (hms.trans hsk) hr
  exact bound K k.factorial m n hD hd hm x y hx hy hne
    (A (m,k.factorial)) (B (m,k.factorial)) U V (by positivity) (by positivity)
    hU hV hdisc hxH hyH ht

end Sz13
