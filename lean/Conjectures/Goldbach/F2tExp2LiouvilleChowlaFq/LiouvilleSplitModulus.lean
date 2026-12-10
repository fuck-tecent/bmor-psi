import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29bTDualSubBoxAndCRTFq

namespace LiouvilleSplitModulus
open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2CS Char2Chowla.Part29b

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
private theorem coprime_short {A D : K[X]} {j : ℕ} (hA : A.Monic) (hD : D.Monic)
    (hsmall : D.natDegree ≤ j) (hlarge : ∀ P ∈ irredSuppK A, j < P.natDegree) : IsCoprime A D := by
  conv_lhs => rw [monic_eq_prod_irredSuppK hA]
  apply IsCoprime.prod_left
  intro P hP
  apply IsCoprime.pow_left
  apply (prime_of_mem_irredSuppK hP).irreducible.coprime_iff_not_dvd.mpr
  intro hd
  exact (not_lt_of_ge ((natDegree_le_of_dvd hd hD.ne_zero).trans hsmall)) (hlarge P hP)

/-- Enlarge the periodic modulus by the square of a short CRT modulus. All
pre-existing packing and large-prime hypotheses are preserved. -/
noncomputable def row {L m j : ℕ} {h : Fin L → K[X]} {F D : K[X]} (S : AdmissibleSplitK h F m j)
    (hD : D.Monic) (hsmall : D.natDegree ≤ j)
    (hspace : 2 * (2 * D.natDegree + S.R.natDegree) + 2 ≤ m) : AdmissibleSplitK h F m j :=
  { S with
    R := D^2 * S.R
    hRm := (hD.pow 2).mul S.hRm
    hRdeg := by rwa [natDegree_mul (hD.pow 2).ne_zero S.hRm.ne_zero, natDegree_pow]
    hbadR := dvd_mul_of_dvd_right S.hbadR _
    hsqfR := fun v hv => dvd_mul_of_dvd_right (S.hsqfR v hv) _
    hBsR := fun B hB => ((coprime_short (S.hBs_mon B hB) hD hsmall (S.hB_large B hB)).pow_right).mul_right (S.hBsR B hB)
    hQR := ((coprime_short S.hQmon hD hsmall S.hQ_large).pow_right).mul_right S.hQR
    hcover := fun v hv P hP => (S.hcover v hv P hP).imp (fun hp => dvd_mul_of_dvd_right hp _) id }

/-- The same extension for the column-pair split, including the cross gcd. -/
noncomputable def gram {L m j : ℕ} {h : Fin L → K[X]} {c : K} {F G D : K[X]}
    (S : TDualAdmissibleSplitK h c F G m j) (hD : D.Monic) (hsmall : D.natDegree ≤ j)
    (hspace : 2 * (2 * D.natDegree + S.R.natDegree) + 2 ≤ m) : TDualAdmissibleSplitK h c F G m j :=
  { S with
    R := D^2 * S.R
    hRm := (hD.pow 2).mul S.hRm
    hXR := dvd_mul_of_dvd_right S.hXR _
    hRdeg := by rwa [natDegree_mul (hD.pow 2).ne_zero S.hRm.ne_zero, natDegree_pow]
    hbadR := dvd_mul_of_dvd_right S.hbadR _
    hcrossR := dvd_mul_of_dvd_right S.hcrossR _
    hsqfR0 := fun u hu => dvd_mul_of_dvd_right (S.hsqfR0 u hu) _
    hsqfR1 := fun u hu => dvd_mul_of_dvd_right (S.hsqfR1 u hu) _
    hBsR := fun B hB => ((coprime_short (S.hBs_mon B hB) hD hsmall (S.hB_large B hB)).pow_right).mul_right (S.hBsR B hB)
    hQR := ((coprime_short S.hQmon hD hsmall S.hQ_large).pow_right).mul_right S.hQR
    hcover0 := fun u hu P hP => (S.hcover0 u hu P hP).imp (fun hp => dvd_mul_of_dvd_right hp _) id
    hcover1 := fun u hu P hP => (S.hcover1 u hu P hP).imp (fun hp => dvd_mul_of_dvd_right hp _) id }

end LiouvilleSplitModulus
