import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
namespace W2Wronskian
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

private theorem bound (F R T : K[X]) (a b d l : ℕ)
    (hf : F.natDegree = d+1) (ht : T.natDegree ≤ d+l)
    (h : C (a:K)*(F.derivative*R)-C (b:K)*(F*R.derivative)=T)
    (hres : ∀ m, l < m → a*(d+1)=b*m → R.coeff m=0) : R.natDegree ≤ l := by
  apply Nat.le_of_not_gt
  intro hdeg
  obtain ⟨m,hm₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R.natDegree ≠ 0)
  have hm : R.natDegree = m+1 := by omega
  have hF : F ≠ 0 := fun hz => by simp [hz] at hf
  have hR : R ≠ 0 := fun hz => by simp [hz] at hm
  have hfc : F.coeff (d+1) ≠ 0 := by rw [← hf,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hF
  have hrc : R.coeff (m+1) ≠ 0 := by rw [← hm,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hR
  have fd : F.derivative.natDegree ≤ d := (natDegree_derivative_le F).trans (by omega)
  have rd : R.derivative.natDegree ≤ m := (natDegree_derivative_le R).trans (by omega)
  have c1 := coeff_mul_add_eq_of_natDegree_le fd hm.le
  have c2 := coeff_mul_add_eq_of_natDegree_le hf.le rd
  have hh := congrArg (fun p : K[X] => p.coeff (d+(m+1))) h
  simp only [coeff_sub,coeff_C_mul] at hh
  rw [c1, show d+(m+1) = (d+1)+m by omega, c2,
      coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree < d+1+m),
      coeff_derivative,coeff_derivative] at hh
  have hz : (((a:K)*(d+1) - (b:K)*(m+1))*F.coeff (d+1))*R.coeff (m+1)=0 := by
    push_cast at hh
    linear_combination hh
  have eqK := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hrc)).resolve_right hfc)
  have eqN : a*(d+1)=b*(m+1) := by exact_mod_cast eqK
  exact hrc (hres _ (by omega) eqN)

private theorem coeff1 (P Q : K[X]) :
    (P*Q).coeff 1=P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0 := by
  rw [coeff_mul,show Finset.HasAntidiagonal.antidiagonal (1:ℕ)={(0,1),(1,0)} by decide]
  simp

private theorem lowzero (R : K[X]) (hd : R.natDegree ≤ 1) (h0 : R.coeff 0=0)
    (h1 : R.coeff 1=0) : R=0 := by
  ext j
  rcases j with _ | j
  · simpa using h0
  rcases j with _ | j
  · simpa using h1
  simp [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < j+2)]

theorem layer3 (A D B E : K[X]) (ht : 2*A*D.derivative-3*A.derivative*D=X^2)
    (hl : 2*A*E.derivative-2*A.derivative*E+B*D.derivative-3*B.derivative*D=0)
    (ad : A.natDegree=8) (dd : D.natDegree=12) (bd : B.natDegree≤8) (ed : E.natDegree≤10)
    (a0 : A.coeff 0=0) (a1 : A.coeff 1=1) (d0 : D.coeff 0=0) (b0 : B.coeff 0=0)
    (e0 : E.coeff 0=0) (e1 : E.coeff 1=0) : B=0 ∧ E=0 := by
  let Z := C (2:K)*(A*E)-C (3:K)*(D*B)
  let z := Z.coeff 16/(A.coeff 8)^2
  let R := Z-C z*(A^2)
  have hn : A.coeff 8 ≠ 0 := by
    rw [← ad,coeff_natDegree,leadingCoeff_ne_zero]; intro hz; simp [hz] at ad
  have ac : (A^2).coeff 16=(A.coeff 8)^2 := by
    simpa [pow_two] using coeff_mul_add_eq_of_natDegree_le ad.le ad.le
  have r16 : R.coeff 16=0 := by simp [R,z,coeff_C_mul,ac,hn]
  have hb : 4*(A.derivative*R)-2*(A*R.derivative)=4*X^2*B := by
    dsimp only [R,Z]
    simp only [derivative_sub,derivative_mul,derivative_sq,derivative_C,derivative_ofNat,C_ofNat,zero_mul,add_zero,zero_add]
    linear_combination -2*A*hl+4*B*ht
  have he : 4*(D.derivative*R)-3*(D*R.derivative)=4*X^2*E-2*C z*A*X^2 := by
    dsimp only [R,Z]
    simp only [derivative_sub,derivative_mul,derivative_sq,derivative_C,derivative_ofNat,C_ofNat,zero_mul,add_zero,zero_add]
    linear_combination -3*D*hl+(4*E-2*C z*A)*ht
  have dr : R.natDegree≤3 := bound A R (4*X^2*B) 4 2 7 3 ad (by compute_degree <;> omega)
    (by simpa only [Nat.cast_ofNat,C_ofNat] using hb) (by
      intro m _ ec
      have hm : m=16 := by omega
      rw [hm]; exact r16)
  have ds : R.natDegree≤1 := bound D R (4*X^2*E-2*C z*A*X^2) 4 3 11 1 dd (by compute_degree <;> omega)
    (by simpa only [Nat.cast_ofNat,C_ofNat] using he) (by intro m _ ec; exact coeff_eq_zero_of_natDegree_lt (by omega))
  have rr : R=0 := lowzero R ds (by simp [R,Z,pow_two,mul_coeff_zero,a0,d0])
    (by simp [R,Z,pow_two,coeff1,coeff_C_mul,a0,e0,b0,d0])
  rw [rr,derivative_zero] at hb he
  have bx : B=0 := by simpa [mul_eq_zero] using hb.symm
  have ee : 2*E=C z*A := by
    apply mul_left_cancel₀ (show (2:K[X])*X^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ X_ne_zero))
    linear_combination -he
  have hza := congrArg (fun p : K[X] => p.coeff 1) ee
  change (2*E).coeff 1=(C z*A).coeff 1 at hza
  have zz : z=0 := by simpa [two_mul,coeff_add,coeff_C_mul,a1,e1,eq_comm] using hza
  exact ⟨bx,by simpa [zz] using ee⟩


theorem layer2 (A D B E : K[X]) (ht : 2*A*D.derivative-3*A.derivative*D=X^2)
    (hl : 2*A*E.derivative-A.derivative*E-3*B.derivative*D=0)
    (ad : A.natDegree=8) (dd : D.natDegree=12) (bd : B.natDegree≤7) (_ed : E.natDegree≤12)
    (a0 : A.coeff 0=0) (d0 : D.coeff 0=0) (d1 : D.coeff 1=0)
    (b0 : B.coeff 0=0) (e0 : E.coeff 0=0) (e11 : E.coeff 11=0) : B=0 ∧ E=0 := by
  let Z := C (2:K)*(A*E)-C (3:K)*(D*B)
  let z := Z.coeff 12/D.coeff 12
  let R := Z-C z*D
  have hn : D.coeff 12 ≠ 0 := by
    rw [← dd,coeff_natDegree,leadingCoeff_ne_zero]; intro hz; simp [hz] at dd
  have r12 : R.coeff 12=0 := by simp [R,z,coeff_C_mul,hn]
  have hb : 3*(A.derivative*R)-2*(A*R.derivative)=(3*B+C z)*X^2 := by
    dsimp only [R,Z]
    simp only [derivative_sub,derivative_mul,derivative_C,derivative_ofNat,C_ofNat,zero_mul,add_zero,zero_add]
    linear_combination -2*A*hl+(3*B+C z)*ht
  have he : 3*(D.derivative*R)-3*(D*R.derivative)=3*(X^2*E) := by
    dsimp only [R,Z]
    simp only [derivative_sub,derivative_mul,derivative_C,derivative_ofNat,C_ofNat,zero_mul,add_zero,zero_add]
    linear_combination -3*D*hl+3*E*ht
  have dr : R.natDegree≤2 := bound A R ((3*B+C z)*X^2) 3 2 7 2 ad (by compute_degree <;> omega)
    (by simpa only [Nat.cast_ofNat,C_ofNat] using hb) (by
      intro m _ ec
      have hm : m=12 := by omega
      rw [hm]; exact r12)
  have dc := coeff_mul_add_eq_of_natDegree_le
    (show D.derivative.natDegree ≤ 11 from (natDegree_derivative_le D).trans (by omega)) dr
  have rc := coeff_mul_add_eq_of_natDegree_le dd.le
    (show R.derivative.natDegree≤1 from (natDegree_derivative_le R).trans (by omega))
  have cc := congrArg (fun p : K[X] => p.coeff 13) he
  change (3*(D.derivative*R)-3*(D*R.derivative)).coeff 13 = (3*(X^2*E)).coeff 13 at cc
  have f (U : K[X]) : (3*U).coeff 13 = 3*U.coeff 13 := by
    simpa only [C_ofNat] using coeff_C_mul (a := (3:K)) (n := 13) U
  simp only [coeff_sub,f] at cc
  have xp : (((X : K[X])^2 * E) : K[X]).coeff 13 = E.coeff 11 :=
    coeff_X_pow_mul E 2 11
  rw [show (D.derivative*R).coeff 13 = D.derivative.coeff 11*R.coeff 2 from dc,
      show (D*R.derivative).coeff 13 = D.coeff 12*R.derivative.coeff 1 from rc,
      coeff_derivative D 11,coeff_derivative R 1,xp,e11] at cc
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, mul_zero] at cc
  have r2 : R.coeff 2=0 := by
    have h : D.coeff 12*R.coeff 2=0 := by linear_combination (1/30)*cc
    exact (mul_eq_zero.mp h).resolve_left hn
  have ds : R.natDegree≤1 := by
    apply Nat.le_of_not_gt
    intro hh
    have er : R.natDegree=2 := by omega
    have : R.leadingCoeff=0 := by rw [←coeff_natDegree,er,r2]
    rw [leadingCoeff_eq_zero.mp this, natDegree_zero] at er
    omega
  have rr : R=0 := lowzero R ds (by simp [R,Z,pow_two,mul_coeff_zero,a0,d0])
    (by simp [R,Z,coeff1,coeff_C_mul,a0,e0,b0,d0,d1])
  rw [rr,derivative_zero] at hb he
  have ex : E=0 := by simpa [mul_eq_zero] using he.symm
  have bs : 3*B+C z=0 := by simpa [mul_eq_zero] using hb.symm
  have hbz := congrArg (fun p : K[X] => p.coeff 0) bs
  have zz : z=0 := by simpa [coeff_add,mul_coeff_zero,b0] using hbz
  exact ⟨by simpa [zz] using bs,ex⟩

end W2Wronskian

