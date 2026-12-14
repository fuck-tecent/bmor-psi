import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Connections
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Radii

/-!
An alternating horizontal pairing in the basis 1,U,V,W,UV,UW,VW,R.
The inverse needs just one factor of 1-λ to clear its denominator.
We verify both identities over the polynomial parameters before substituting
the two monomials on the Tate disk.
-/

noncomputable section
namespace Dwork.FKM
open Matrix

section Pairing
variable {K : Type*} [CommRing K]

private def J8 (A B l : K) : Matrix (Fin 8) (Fin 8) K :=
  !![0, 0, 0, 0, 0, 0, 0, 1-l;
     0, 0, 0, 0, 1, -l, -1, 0;
     0, 0, 0, 0, 1, -1, -l, 0;
     0, 0, 0, 0, -1, l, l, 0;
     0, -1, -1, 1, 0, 0, 0, l*(A+B);
     0, l, 1, -l, 0, 0, 0, -(l*(A+l*B));
     0, 1, l, -l, 0, 0, 0, -(l*(l*A+B));
     l-1, 0, 0, 0, -(l*(A+B)), l*(A+l*B), l*(l*A+B), 0]

private def K8 (A B l : K) : Matrix (Fin 8) (Fin 8) K :=
  !![0, -(l*B), -(l*A), 0, 0, 0, 0, -1;
     l*B, 0, 0, 0, l, 0, 1, 0;
     l*A, 0, 0, 0, l, 1, 0, 0;
     0, 0, 0, 0, 1+l, 1, 1, 0;
     0, -l, -l, -(1+l), 0, 0, 0, 0;
     0, 0, -1, -1, 0, 0, 0, 0;
     0, -1, 0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 600000 in
private theorem J8_mul (A B l : K) :
    J8 A B l * K8 A B l = (1-l) • (1 : Matrix (Fin 8) (Fin 8) K) := by
  apply ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec, smul_mulVec, one_mulVec]
  funext i
  fin_cases i <;> simp [J8, K8, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem J8_det [IsDomain K] (A B l : K) (hl : l ≠ 1) : (J8 A B l).det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det (J8_mul A B l)
  rw [det_mul, h, zero_mul, det_smul, det_one, mul_one] at he
  exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hl)) he.symm

set_option maxHeartbeats 600000 in
private theorem J8_horizontal (D : K →+ K) (hD : ∀ x y, D (x*y) = D x * y + x * D y)
    (h1 : D 1 = 0) (A B l : K) (hA : D A = 5 * A) (hB : D B = 3 * B) (hl : D l = 0) :
    (J8 A B l).map D = (G8 A B l)ᵀ * J8 A B l + J8 A B l * G8 A B l := by
  apply ext_iff_mulVec.mpr
  intro v
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  funext i
  fin_cases i <;>
    simp [J8, G8, mulVec, dotProduct, Fin.sum_univ_succ, hD, h1, hA, hB, hl] <;> ring

end Pairing

private lemma D_power {p : ℕ} [Fact p.Prime] {u : PosReal} (a : ℂ_[p]) (n : ℕ) :
    TateDisk.D (a • (TateDisk.T (p:=p) (r:=u)) ^ (n+1)) =
      ((n+1 : ℕ) : TateDisk p u) * (a • TateDisk.T ^ (n+1)) := by
  rw [map_smul, TateDisk.D_pow, TateDisk.D_T, ← pow_succ, smul_comm,
    Algebra.smul_def ((n+1 : ℕ) : ℂ_[p]), map_natCast]

theorem pairing8 {p : ℕ} [Fact p.Prime] (a b l : ℂ_[p]) (hl : l ≠ 1) :
    let r := Birch.rb p
    let G := G8 ((dworkGamma p ^ 2 * a) • (TateDisk.T (p:=p) (r:=r)) ^ 5)
      ((dworkGamma p ^ 2 * b) • TateDisk.T ^ 3) (algebraMap ℂ_[p] _ l)
    ∃ J : Matrix (Fin 8) (Fin 8) (TateDisk p r),
      J.det ≠ 0 ∧ J.map TateDisk.D = G.transpose * J + J * G := by
  intro r G
  let A := (dworkGamma p ^ 2 * a) • (TateDisk.T (p:=p) (r:=r)) ^ 5
  let B := (dworkGamma p ^ 2 * b) • (TateDisk.T (p:=p) (r:=r)) ^ 3
  let L := algebraMap ℂ_[p] (TateDisk p r) l
  have hL : L ≠ 1 := fun he => hl
    ((algebraMap ℂ_[p] (TateDisk p r)).injective (he.trans (map_one _).symm))
  have hA : TateDisk.D A = 5 * A := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using D_power (u:=r) (dworkGamma p ^ 2 * a) 4
  have hB : TateDisk.D B = 3 * B := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using D_power (u:=r) (dworkGamma p ^ 2 * b) 2
  exact ⟨J8 A B L, J8_det _ _ _ hL, J8_horizontal TateDisk.D.toAddMonoidHom
    TateDisk.D_mul TateDisk.D_one _ _ _ hA hB (TateDisk.D_algebraMap _)⟩

end Dwork.FKM
