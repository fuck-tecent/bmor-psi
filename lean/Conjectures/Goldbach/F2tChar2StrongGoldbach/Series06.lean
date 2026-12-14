import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part13StickelbergerMod8Unconditional
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27a2BStickelbergerGlobalFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27a3ALocalPhaseAnd3StepFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

-- Adapted for this bundle from SuperPolyChar2.Part50FiniteBridge. See entry for licenses and changes.
section Part50FiniteBridge
namespace SuperPolyChar2.Part50FiniteBridge

open Polynomial
open scoped Classical
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem pow_two_remainder_congr (N r : K[X]) :
    r^2 ∣ N^2-(N %ₘ r)^2 := by
  refine ⟨(N /ₘ r)^2, ?_⟩
  nth_rw 1 [← modByMonic_add_div N r, CharTwo.add_sq, mul_pow]
  ring

set_option maxHeartbeats 4000000 in
theorem residue_square_zero (N r : K[X]) (hr : r.Monic) :
    resInfK (N^2) (r^2) = 0 := by
  by_cases h : 1 ≤ r.natDegree
  · rw [resInfK_eq_of_dvd_sub (pow_two_remainder_congr N r)]
    rw [resInfK_of_monic _ (hr.pow 2), GoldbachF2tExp2CorrAux.Part11.resInf_eq_coeff (by
      rw [Polynomial.natDegree_pow]; omega)]
    have hN : (N %ₘ r).natDegree < r.natDegree :=
      Polynomial.natDegree_modByMonic_lt N hr
        (GoldbachF2tExp2CorrAux.Part11.ne_one_of_one_le_natDegree h)
    rw [GoldbachF2tExp2CorrAux.Part11.modByMonic_eq_self_of_natDegree_lt (hr.pow 2) (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]; omega)]
    rw [Polynomial.natDegree_pow, show 2*r.natDegree-1 = 2*(r.natDegree-1)+1 by omega]
    exact coeff_sq_odd_K _ _
  · exact resInfK_eq_zero_of_deg_zero _ (by rw [Polynomial.natDegree_pow]; omega)

set_option maxHeartbeats 4000000 in
theorem residue_X_mul_square (N r : K[X]) (hr : r.Monic) :
    resInfK (X*N^2) (r^2) = (resInfK N r)^2 := by
  by_cases h : 1 ≤ r.natDegree
  · have hd : r^2 ∣ X*N^2-X*(N %ₘ r)^2 := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (pow_two_remainder_congr N r) X
    rw [resInfK_eq_of_dvd_sub hd, resInfK_of_monic _ (hr.pow 2),
      resInfK_of_monic _ hr, GoldbachF2tExp2CorrAux.Part11.resInf_eq_coeff (by
        rw [Polynomial.natDegree_pow]; omega), GoldbachF2tExp2CorrAux.Part11.resInf_eq_coeff h]
    have hN : (N %ₘ r).natDegree < r.natDegree :=
      Polynomial.natDegree_modByMonic_lt N hr
        (GoldbachF2tExp2CorrAux.Part11.ne_one_of_one_le_natDegree h)
    rw [GoldbachF2tExp2CorrAux.Part11.modByMonic_eq_self_of_natDegree_lt (hr.pow 2) (by
      have hh := Polynomial.natDegree_mul_le (p := (X:K[X])) (q := (N %ₘ r)^2)
      rw [Polynomial.natDegree_X, Polynomial.natDegree_pow] at hh
      rw [Polynomial.natDegree_pow]; omega)]
    rw [Polynomial.natDegree_pow, show 2*r.natDegree-1 = 2*(r.natDegree-1)+1 by omega,
      Polynomial.coeff_X_mul, coeff_sq_even_K]
  · rw [resInfK_eq_zero_of_deg_zero _ (by rw [Polynomial.natDegree_pow]; omega),
      resInfK_eq_zero_of_deg_zero _ (by omega), zero_pow (by decide)]

set_option maxHeartbeats 4000000 in
noncomputable def finiteZeroCarryResidue (r q E a b : K[X]) : K :=
  let D := r*q
  let y := X*E.derivative*a+X^2*D*D.derivative*a^2
  let U := r*r.derivative+b^2*(E.derivative^2+D*D.derivative+X*D.derivative^2)
  resInfK ((y+y^2)*U) (r^2)

variable [Fintype K]

set_option maxHeartbeats 4000000 in
theorem finiteZeroCarryResidue_artinSchreier (r q E a b : K[X])
    (hr : r.Monic) (hb : r^2 ∣ q*b-1) :
    let D := r*q
    let z := resInfK (X*D.derivative*E.derivative*a*b) r
    finiteZeroCarryResidue r q E a b =
      resInfK (numDF1K D E a * b^2) (r^2) +
        resInfK (numDF2K D E a * b) r + (z^2+z) := by
  intro D
  let y := X*E.derivative*a+X^2*D*D.derivative*a^2
  let H := E.derivative^2+X*D.derivative^2
  let U := r*r.derivative+b^2*(E.derivative^2+D*D.derivative+X*D.derivative^2)
  have heq : finiteZeroCarryResidue r q E a b = resInfK ((y+y^2)*U) (r^2) := rfl
  rw [heq]
  have hdif : r^2 ∣ U-b^2*H := by
    obtain ⟨k,hk⟩ := hb
    have hqb : q*b=1+r^2*k := by linear_combination hk
    have hqb2 : (q*b)^2 = 1+(r^2*k)^2 := by rw [hqb, CharTwo.add_sq, one_pow]
    refine ⟨b^2*q*q.derivative + r^2*k^2*r*r.derivative, ?_⟩
    dsimp only [U,H,D]
    rw [derivative_mul]
    calc _ = r*r.derivative + (q*b)^2*r*r.derivative + r^2*(b^2*q*q.derivative) := by ring
         _ = _ := by rw [hqb2]; linear_combination r*r.derivative * (two_eq_zero_polyK (K := K))
  have hU : resInfK ((y+y^2)*U) (r^2) = resInfK ((y+y^2)*(b^2*H)) (r^2) := by
    apply resInfK_eq_of_dvd_sub
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hdif _
  rw [hU, add_mul, resInfK_add_left]
  have hySq : resInfK (y^2*(b^2*H)) (r^2) = (resInfK (y*b*D.derivative) r)^2 := by
    rw [show y^2*(b^2*H) = (y*b*E.derivative)^2+X*(y*b*D.derivative)^2 by dsimp [H]; ring,
      resInfK_add_left,residue_square_zero _ _ hr,residue_X_mul_square _ _ hr,zero_add]
  rw [hySq]
  have hyResidue : resInfK (y*b*D.derivative) r =
      resInfK (X*D.derivative*E.derivative*a*b) r := by
    apply resInfK_eq_of_dvd_sub
    refine ⟨X^2*q*D.derivative^2*a^2*b, ?_⟩
    dsimp [y,D]
    ring
  rw [hyResidue]
  let L := X^2*D.derivative*H*a^2
  have hlin : resInfK (y*(b^2*H)) (r^2) =
      resInfK (numDF1K D E a * b^2) (r^2)+resInfK (L*b) r := by
    have hnum : numDF1K D E a = X*E.derivative*H*a := by
      simp only [numDF1K,H,derivative_eq_split1K_sq]
      ring
    rw [← show resInfK ((L*b)*r) (r^2)=resInfK (L*b) r by
      rw [pow_two,resInfK_mul_right _ hr.ne_zero hr.ne_zero], ← resInfK_add_left, hnum]
    apply resInfK_eq_of_dvd_sub
    obtain ⟨k,hk⟩ := hb
    refine ⟨L*b*r*k, ?_⟩
    calc _ = L*b*r*(q*b-1) := by
          unfold y L
          have hD : D=r*q := rfl
          rw [hD]
          ring
         _ = _ := by rw [hk]; ring
  rw [hlin]
  have hnum2 : resInfK (numDF2K D E a*b) r =
      resInfK (L*b) r + resInfK (X*D.derivative*E.derivative*a*b) r := by
    rw [← resInfK_add_left]
    congr 1
    simp only [numDF2K,L,H,derivative_eq_split1K_sq]
    ring
  rw [hnum2]
  linear_combination -(resInfK (X*D.derivative*E.derivative*a*b) r) * (two_eq_zero_K (K := K))

set_option maxHeartbeats 4000000 in
theorem finiteZeroCarryResidue_eq_doubleFrobenius (r q E a b : K[X])
    (hr : r.Monic) (hb : r^2 ∣ q*b-1) :
    let D := r*q
    trK (finiteZeroCarryResidue r q E a b) =
      trK (resInfK (numDF1K D E a * b^2) (r^2) +
        resInfK (numDF2K D E a * b) r) := by
  intro D
  have hh := finiteZeroCarryResidue_artinSchreier r q E a b hr hb
  dsimp only at hh
  rw [hh]
  simp only [map_add,trK_sq,CharTwo.add_self_eq_zero,add_zero]
  rfl

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem inverse_congr_of_coprime {r q a b : K[X]}
    (h : IsCoprime r q) (ha : r ∣ q*a-1) (hb : r ∣ q*b-1) : r ∣ a-b := by
  apply h.dvd_of_dvd_mul_left
  rw [show q*(a-b) = (q*a-1)-(q*b-1) by ring]
  exact dvd_sub ha hb

omit [CharP K 2] [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem crtFactor1_eq_sq (D P : K[X]) :
    crtFactor1K D P = (crtFactor2K D P)^2 := by
  unfold crtFactor1K crtFactor2K
  rw [← pow_mul,Nat.mul_comm]

set_option maxHeartbeats 4000000 in
noncomputable def finitePrimePowerCRTBit (D E a P : K[X]) : ZMod 2 :=
  let r := crtFactor2K D P
  let q := ∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q
  trK (finiteZeroCarryResidue r q E a (bezoutCofK q (r^2)))

set_option maxHeartbeats 4000000 in
theorem finitePrimePowerCRTBit_eq_phiPK {D E a P : K[X]} (hD : D.Monic)
    (hP : P ∈ irredSuppK D) :
    finitePrimePowerCRTBit D E a P = trK (phiPK D E a P) := by
  classical
  let r := crtFactor2K D P
  let q := ∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q
  let b := bezoutCofK q (r^2)
  have hDprod : D = ∏ Q ∈ irredSuppK D, crtFactor2K D Q :=
    monic_eq_prod_irredSuppK hD
  have hDfac : r*q=D := by
    unfold r q
    rw [mul_comm,Finset.prod_erase_mul _ _ hP,← hDprod]
  have hr : r.Monic := (monic_of_mem_irredSuppK hP).pow _
  have hpr : IsCoprime r q := by
    apply IsCoprime.prod_right
    intro Q hQ
    have hQD : Q ∈ irredSuppK D := (Finset.mem_erase.mp hQ).2
    have hne : Q ≠ P := (Finset.mem_erase.mp hQ).1
    have hn : ¬ P ∣ Q := fun h =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP)
        (monic_of_mem_irredSuppK hQD)
        (prime_of_mem_irredSuppK hP)
        (prime_of_mem_irredSuppK hQD) h).symm
    exact (((irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr hn).pow_left).pow_right
  have hb : r^2 ∣ q*b-1 :=
    bezoutCofK_spec (hpr.symm.pow_right (n := 2))
  have hcf1 : crtCof1K D P = bezoutCofK (q^2) (r^2) := by
    unfold crtCof1K
    simp_rw [crtFactor1_eq_sq]
    rw [← Finset.prod_pow]
  have hcf2 : crtCof2K D P = bezoutCofK q r := rfl
  have hbc2 : r ∣ q*b-1 :=
    dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hb
  have hbc1 : r^2 ∣ q^2*b^2-1 := by
    convert dvd_mul_of_dvd_left hb (q*b+1) using 1; ring
  have hc2 : r ∣ b-crtCof2K D P := by
    apply inverse_congr_of_coprime hpr hbc2
    rw [hcf2]
    exact bezoutCofK_spec hpr.symm
  have hc1 : r^2 ∣ b^2-crtCof1K D P := by
    have hp : IsCoprime (r^2) (q^2) :=
      (hpr.pow_left (m := 2)).pow_right (n := 2)
    apply inverse_congr_of_coprime hp hbc1
    rw [hcf1]
    exact bezoutCofK_spec hp.symm
  have hres1 : resInfK (numDF1K D E a*b^2) (r^2) =
      resInfK (numDF1K D E a*crtCof1K D P) (r^2) := by
    apply resInfK_eq_of_dvd_sub
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hc1 _
  have hres2 : resInfK (numDF2K D E a*b) r =
      resInfK (numDF2K D E a*crtCof2K D P) r := by
    apply resInfK_eq_of_dvd_sub
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hc2 _
  change trK (finiteZeroCarryResidue r q E a b) = trK (phiPK D E a P)
  have hh := finiteZeroCarryResidue_eq_doubleFrobenius r q E a b hr hb
  dsimp only at hh
  rw [hDfac,hres1,hres2] at hh
  unfold phiPK
  rw [crtFactor1_eq_sq]
  exact hh

omit [CharP K 2] [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem primePower_derivative_factor (P : K[X]) (e : ℕ) (he : 0 < e) :
    (P^e)*(P^e).derivative = (e : K[X])*P^(2*e-1)*P.derivative := by
  rw [Polynomial.derivative_pow, Polynomial.C_eq_natCast]
  calc _ = (e : K[X])*(P^e*P^(e-1))*P.derivative := by ring
       _ = _ := by rw [← pow_add, show e+(e-1)=2*e-1 by omega]

set_option maxHeartbeats 4000000 in
noncomputable def residueReadout {M : K[X]} (hm : M.Monic) : AdjoinRoot M →+ K :=
  ((lcoeff K (M.natDegree-1)).comp (AdjoinRoot.modByMonicHom hm)).toAddMonoidHom

omit [CharP K 2] [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem residueReadout_mk {M : K[X]} (hm : M.Monic) (hdeg : 1 ≤ M.natDegree)
    (N : K[X]) :
    residueReadout hm (AdjoinRoot.mk M N) = resInfK N M := by
  change ((AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk M N)).coeff (M.natDegree-1) = _
  rw [AdjoinRoot.modByMonicHom_mk,resInfK_of_monic _ hm,
    GoldbachF2tExp2CorrAux.Part11.resInf_eq_coeff hdeg]

omit [CharP K 2] [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem residue_inverse_spec {M E a : K[X]} (h : M ∣ E*a-1) :
    AdjoinRoot.mk M E * AdjoinRoot.mk M a = 1 := by
  have hzero : AdjoinRoot.mk M (E*a-1) = 0 := AdjoinRoot.mk_eq_zero.mpr h
  simpa only [map_sub,map_mul,map_one,sub_eq_zero] using hzero

omit [CharP K 2] [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem monic_primePower_pos {P : K[X]} (hP : 1 ≤ P.natDegree)
    {e : ℕ} (he : 0 < e) : 1 ≤ ((P^e)^2).natDegree := by
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos he (by omega)))

omit [CharP K 2] [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem finiteZeroCarryResidue_scale (r q E a b : K[X]) {c : K} (hc : c ≠ 0) :
    finiteZeroCarryResidue r (C c*q) (C c*E) (C c⁻¹*a) (C c⁻¹*b) =
      finiteZeroCarryResidue r q E a b := by
  let D := r*q
  let c₁ : K[X] := C c
  let c₂ : K[X] := C c⁻¹
  have hC : c₁*c₂=1 := by dsimp [c₁,c₂]; rw [← map_mul,mul_inv_cancel₀ hc,map_one]
  have hD : r*(c₁*q)=c₁*D := by dsimp [D]; ring
  have hE' : derivative (c₁*E)=c₁*derivative E := by
    simp [c₁,derivative_mul]
  have hD' : derivative (c₁*D)=c₁*derivative D := by
    simp [c₁,derivative_mul]
  unfold finiteZeroCarryResidue
  change resInfK _ (r^2) = resInfK _ (r^2)
  rw [show C c*q=c₁*q from rfl,hD,show C c*E=c₁*E from rfl,hE',hD']
  have hy : X*(c₁*E.derivative)*(c₂*a)+X^2*(c₁*D)*(c₁*D.derivative)*(c₂*a)^2
      = X*E.derivative*a+X^2*D*D.derivative*a^2 := by
    calc _ = (c₁*c₂)*(X*E.derivative*a)+(c₁*c₂)^2*(X^2*D*D.derivative*a^2) := by ring
         _ = _ := by simp [hC]
  have hU : r*r.derivative+(c₂*b)^2*((c₁*E.derivative)^2+
      (c₁*D)*(c₁*D.derivative)+X*(c₁*D.derivative)^2) =
      r*r.derivative+b^2*(E.derivative^2+D*D.derivative+X*D.derivative^2) := by
    calc _ = r*r.derivative+(c₁*c₂)^2*(b^2*(E.derivative^2+D*D.derivative+
             X*D.derivative^2)) := by ring
         _ = _ := by simp [hC]
  change resInfK ((X*(c₁*E.derivative)*(c₂*a)+X^2*(c₁*D)*(c₁*D.derivative)*(c₂*a)^2+
    (X*(c₁*E.derivative)*(c₂*a)+X^2*(c₁*D)*(c₁*D.derivative)*(c₂*a)^2)^2)*
    (r*r.derivative+(c₂*b)^2*((c₁*E.derivative)^2+(c₁*D)*(c₁*D.derivative)+
      X*(c₁*D.derivative)^2))) (r^2) = _
  rw [hy,hU]

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem finiteZeroCarryResidue_eq_primePowerBit (P Q E₀ a₀ b W a : K[X]) (e v : ℕ)
    (hPm : P.Monic) (hP : 1 ≤ P.natDegree) (he : 0 < e) (hv : 0 < v)
    (ha₀ : (P^e)^2 ∣ E₀*a₀-1) (ha : (P^e)^2 ∣ (E₀+P^v*W)*a-1) :
    let r := P^e
    let M := r^2
    let π := AdjoinRoot.mk M
    trK (finiteZeroCarryResidue r Q (E₀+P^v*W) a b) =
      Part50.primePowerBit π (trK.comp (residueReadout (hPm.pow e |>.pow 2)))
        P Q E₀ e v (π a₀) ((π b)^2) W := by
  intro r M π
  let E := E₀+P^v*W
  have hpos : 1 ≤ M.natDegree := monic_primePower_pos hP he
  have hMdeg : 0 < M.degree := by
    exact (Polynomial.natDegree_pos_iff_degree_pos).mp (by omega)
  let _ : Nontrivial (AdjoinRoot M) :=
    (AdjoinRoot.nontrivial_iff_of_monic (hPm.pow e |>.pow 2)).mpr hMdeg
  let _ : CharP (AdjoinRoot M) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot M)).injective 2
  have hπ : π (P^(2*e))=0 := by
    rw [Nat.mul_comm 2 e,pow_mul]
    exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl M)
  have h₀ : π E₀ * π a₀=1 := residue_inverse_spec ha₀
  have hA : π E * π a=1 := residue_inverse_spec ha
  have hG := Part50.primePower_geometricInverse π P E₀ e v W (π a₀) he hv hπ h₀
  let I := Part50.geometricInverse (π a₀) (fun W : K[X] => π (P^v*W))
    ((2*e-1)/v) W
  have hI : I=π a := by
    calc I = I*(π E*π a) := by rw [hA,mul_one]
         _ = _ := by
           rw [← mul_assoc,mul_comm I (π E), show π E*I=1 from hG, one_mul]
  let d := r*Q
  let L := X*(E.derivative*a)+X^2*d*d.derivative*a^2
  let U := (e:K[X])*P^(2*e-1)*P.derivative +
    b^2*(d*d.derivative+X*d.derivative^2) + b^2*E.derivative^2
  have hmodular :
      Part50.primePowerBit π (trK.comp (residueReadout (hPm.pow e |>.pow 2)))
        P Q E₀ e v (π a₀) ((π b)^2) W =
          (trK.comp (residueReadout (hPm.pow e |>.pow 2))) (π ((L+L^2)*U)) := by
    unfold Part50.primePowerBit Part50.zeroCarryBit
    dsimp only
    rw [show Part50.geometricInverse (π a₀) (fun W : K[X] => π (P^v*W))
      ((2*e-1)/v) W = π a from hI]
    apply congrArg ((trK : K →+ ZMod 2).comp (residueReadout (hPm.pow e |>.pow 2)))
    change (π X*(π E.derivative*π a)+π (X^2*d*d.derivative)*(π a)^2+
      (π X*(π E.derivative*π a)+π (X^2*d*d.derivative)*(π a)^2)^2)*
      (π ((e:K[X])*P^(2*e-1)*P.derivative)+(π b)^2*
        π (d*d.derivative+X*d.derivative^2)+(π b)^2*(π E.derivative)^2) =
      π ((L+L^2)*U)
    dsimp only [L,U]
    simp only [map_mul,map_add,map_pow]
  rw [hmodular,AddMonoidHom.comp_apply,residueReadout_mk _ hpos]
  apply congrArg trK
  unfold finiteZeroCarryResidue
  change resInfK ((X*E.derivative*a+X^2*d*d.derivative*a^2+
    (X*E.derivative*a+X^2*d*d.derivative*a^2)^2)*
    (r*r.derivative+b^2*(E.derivative^2+d*d.derivative+X*d.derivative^2))) M =
      resInfK ((L+L^2)*U) M
  congr 1
  rw [show r*r.derivative=(e:K[X])*P^(2*e-1)*P.derivative from primePower_derivative_factor P e he]
  dsimp only [L,U]
  ring

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem finiteZeroCarryResidue_degree_bounds (P Q E₀ a₀ b : K[X]) (a : K[X] → K[X])
    (e v : ℕ) (hPm : P.Monic) (hP : 1 ≤ P.natDegree) (he : 0 < e) (hv : 0 < v)
    (ha₀ : (P^e)^2 ∣ E₀*a₀-1)
    (ha : ∀ W, (P^e)^2 ∣ (E₀+P^v*W)*a W-1) :
    let f := fun W => trK (finiteZeroCarryResidue (P^e) Q (E₀+P^v*W) (a W) b)
    Part50.DiffDegree f (Nat.log2 ((2*e-1)/v)+3) ∧
      (e ≤ v → Part50.DiffDegree f 2) ∧
      (2*e ≤ v → Part50.DiffDegree f 0) := by
  intro f
  let M := (P^e)^2
  let π := AdjoinRoot.mk M
  let read := (trK : K →+ ZMod 2).comp (residueReadout (hPm.pow e |>.pow 2))
  have hpos : 1 ≤ M.natDegree := monic_primePower_pos hP he
  have hMdeg : 0 < M.degree := by
    exact (Polynomial.natDegree_pos_iff_degree_pos).mp (by omega)
  let _ : Nontrivial (AdjoinRoot M) :=
    (AdjoinRoot.nontrivial_iff_of_monic (hPm.pow e |>.pow 2)).mpr hMdeg
  let _ : CharP (AdjoinRoot M) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot M)).injective 2
  have hπ : π (P^(2*e))=0 := by
    rw [Nat.mul_comm 2 e,pow_mul]
    exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl M)
  have hf : f = Part50.primePowerBit π read P Q E₀ e v (π a₀) ((π b)^2) := by
    funext W
    exact finiteZeroCarryResidue_eq_primePowerBit P Q E₀ a₀ b W (a W) e v
      hPm hP he hv ha₀ (ha W)
  rw [hf]
  exact ⟨Part50.primePowerBit_log_degree π read P Q E₀ e v (π a₀) ((π b)^2),
    fun h => Part50.primePowerBit_quadratic_at_half_depth π read P Q E₀ e v
      (π a₀) ((π b)^2) he h hπ,
    fun h => Part50.primePowerBit_constant_at_depth π read P Q E₀ e v
      (π a₀) ((π b)^2) he h hπ⟩

set_option maxHeartbeats 4000000 in
theorem phiPK_degree_bounds (D E₀ P a₀ : K[X]) (a : K[X] → K[X]) (v : ℕ)
    (hD : D.Monic) (hP : P ∈ irredSuppK D) (hv : 0 < v)
    (ha₀ : D^2 ∣ E₀*a₀-1)
    (ha : ∀ W, D^2 ∣ (E₀+P^v*W)*a W-1) :
    let e := multK D P
    let f := fun W => trK (phiPK D (E₀+P^v*W) (a W) P)
    Part50.DiffDegree f (Nat.log2 ((2*e-1)/v)+3) ∧
      (e ≤ v → Part50.DiffDegree f 2) ∧
      (2*e ≤ v → Part50.DiffDegree f 0) := by
  intro e f
  let Q := ∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q
  let b := bezoutCofK Q ((P^e)^2)
  have hPpos : 1 ≤ P.natDegree :=
    (irreducible_of_mem_irredSuppK hP).natDegree_pos
  have he : 0 < e := multK_pos_of_mem_irredSuppK hP
  have hr : crtFactor2K D P=P^e := rfl
  have hfac : D=P^e*Q := by
    calc D = ∏ x ∈ irredSuppK D, x^multK D x := monic_eq_prod_irredSuppK hD
         _ = Q*P^e := (Finset.prod_erase_mul _ (fun x => x^multK D x) hP).symm
         _ = _ := mul_comm _ _
  have hd : (P^e)^2 ∣ D^2 := by
    rw [hfac,mul_pow]
    exact dvd_mul_right _ _
  have hfun : f = fun W => trK (finiteZeroCarryResidue (P^e) Q
      (E₀+P^v*W) (a W) b) := by
    funext W
    change trK (phiPK D (E₀+P^v*W) (a W) P) = _
    rw [← finitePrimePowerCRTBit_eq_phiPK hD hP]
    unfold finitePrimePowerCRTBit
    rw [hr]
  rw [hfun]
  exact finiteZeroCarryResidue_degree_bounds P Q E₀ a₀ b a e v
    (monic_of_mem_irredSuppK hP) hPpos he hv (dvd_trans hd ha₀)
    (fun W => dvd_trans hd (ha W))

section DividedEulerTrace

variable {A : Type*} [CommRing A]

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem finiteHensel_dividedEulerTrace (ρ : A →+* K) (F P A₁ A₂ t : A[X])
    (e : ℕ) (hF : F.Monic) (hdeg : 1 ≤ F.natDegree)
    (hfac : F=P^(2*e)+C 2*A₁+C 4*A₂) :
    ∃ u : A,
      Matrix.trace (Polynomial.aeval (GoldbachF2tExp2CorrAux.Part11.companionMat F) t) = 2*u ∧
      ρ u = resInfK (t.map ρ *
        (C (e:K)*(P.map ρ)^(2*e-1)*(P.map ρ).derivative+(A₁.map ρ).derivative))
        ((P.map ρ)^(2*e)) := by
  let U := C (e:A)*P^(2*e-1)*P.derivative+A₁.derivative+C 2*A₂.derivative
  have hder : F.derivative=C 2*U := by
    simp only [hfac,derivative_add,derivative_pow,derivative_mul,derivative_C,zero_mul,zero_add]
    have hm : C ((2*e:ℕ):A) = C 2*C (e:A) := by
      rw [Nat.cast_mul,map_mul,Nat.cast_ofNat]
    rw [hm]
    have hfour : (C (4:A) : A[X])=C 2*C 2 := by rw [← map_mul]; norm_num
    rw [hfour]
    dsimp [U]
    ring
  refine ⟨GoldbachF2tExp2CorrAux.Part11.resInf (t*U) F, ?_, ?_⟩
  · rw [GoldbachF2tExp2CorrAux.Part11.euler_trace_formula_companion hF hdeg,
      ← GoldbachF2tExp2CorrAux.Part11.resInf_eq_coeff hdeg,hder]
    rw [show (C 2*U)*t = C 2*(t*U) by ring, ← Polynomial.smul_eq_C_mul,
      GoldbachF2tExp2CorrAux.Part11.resInf_smul]
  have h2 : ρ (2:A)=0 := by rw [map_ofNat]; exact two_eq_zero_K
  have h4 : ρ (4:A)=0 := by
    rw [show (4:A) = (2:A)*2 by norm_num,map_mul,h2,zero_mul]
  have hFmap : F.map ρ=(P.map ρ)^(2*e) := by
    rw [hfac]
    simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,h2,h4]
  have hUmap : U.map ρ =
      C (e:K)*(P.map ρ)^(2*e-1)*(P.map ρ).derivative+(A₁.map ρ).derivative := by
    simp [U,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.derivative_map,h2]
  have hdeg' : 1 ≤ (F.map ρ).natDegree := by rwa [hF.natDegree_map ρ]
  rw [GoldbachF2tExp2CorrAux.Part11.resInf_eq_coeff hdeg, ← Polynomial.coeff_map,
    Polynomial.map_modByMonic ρ hF, Polynomial.map_mul,hUmap,
    ← hFmap,resInfK_of_monic _ (hF.map ρ),
    GoldbachF2tExp2CorrAux.Part11.resInf_eq_coeff hdeg', hF.natDegree_map ρ]

end DividedEulerTrace

end SuperPolyChar2.Part50FiniteBridge

end Part50FiniteBridge

-- Adapted for this bundle from SuperPolyChar2.Part50InfinityBridge. See entry for licenses and changes.
section Part50InfinityBridge
open Polynomial
open scoped PowerSeries

namespace SuperPolyChar2.Part50InfinityBridge

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
private noncomputable def series (f : K[X]) : PowerSeries K :=
  (f : PowerSeries K)

set_option maxHeartbeats 4000000 in
private theorem reflect_add_depth (f : K[X]) (n k : ℕ) (hf : f.natDegree ≤ n) :
    f.reflect (n + k) = X ^ k * f.reflect n := by
  have h := Polynomial.reflect_mul (1 : K[X]) f (F := k) (G := n)
    (by simp) hf
  simpa [Polynomial.reflect_one, Nat.add_comm k n] using h

set_option maxHeartbeats 4000000 in
theorem resInf_of_reciprocal (N A : K[X]) (n k : ℕ) (hA : A.Monic)
    (hd : A.natDegree = n) (hn : 0 < n) (hN : N.natDegree ≤ n + k) :
    GoldbachF2tExp2CorrAux.Part11.resInf N A =
      PowerSeries.coeff (k+1) (series (N.reflect (n+k)) * (series A.reverse)⁻¹) := by
  set R := N %ₘ A
  set Q := N /ₘ A
  have hR : R.natDegree ≤ n-1 := by
    change (N %ₘ A).natDegree ≤ n-1
    have h := Polynomial.natDegree_modByMonic_lt N hA (by
      intro h1
      have he := congrArg Polynomial.natDegree h1
      rw [hd, Polynomial.natDegree_one] at he
      omega)
    omega
  have hQ : Q.natDegree ≤ k := by
    change (N /ₘ A).natDegree ≤ k
    rw [Polynomial.natDegree_divByMonic N hA, hd]
    omega
  have hreflect : A.reflect n = A.reverse := by simp [Polynomial.reverse, hd]
  have hRreflect : R.reflect (n+k) = X^(k+1)*R.reflect (n-1) := by
    rw [show n+k = (n-1)+(k+1) by omega, reflect_add_depth R (n-1) (k+1) hR]
  have heq : N.reflect (n+k) = (R.reflect (n+k)) + A.reverse * Q.reflect k := by
    have hdecomp : R + A * Q = N := Polynomial.modByMonic_add_div _ _
    rw [← hreflect]
    conv_lhs => rw [← hdecomp, Polynomial.reflect_add]
    rw [Polynomial.reflect_mul _ _ (le_of_eq hd) hQ]
  have hconst : PowerSeries.constantCoeff (series A.reverse) = 1 := by
    change A.reverse.coeff 0 = 1
    rw [Polynomial.coeff_zero_reverse, hA.leadingCoeff]
  have hunit : series A.reverse * (series A.reverse)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hconst]; exact one_ne_zero)
  have hmapped : series (N.reflect (n+k)) * (series A.reverse)⁻¹ =
      (PowerSeries.X)^(k+1) * (series (R.reflect (n-1)) * (series A.reverse)⁻¹)
        + series (Q.reflect k) := by
    unfold series at *
    rw [heq, hRreflect]
    push_cast
    rw [add_mul]
    rw [show (A.reverse : PowerSeries K) *
        ((Q.reflect k : K[X]) : PowerSeries K) *
          ((A.reverse : PowerSeries K))⁻¹ =
        ((Q.reflect k : K[X]) : PowerSeries K) by
      rw [mul_right_comm, hunit, one_mul]]
    ring
  have hQ' : (Q.reflect k).natDegree ≤ k :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hQ)
  have hQ0 : PowerSeries.coeff (k+1) (series (Q.reflect k)) = 0 := by
    rw [series, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hR0 : PowerSeries.constantCoeff (series (R.reflect (n-1))) = R.coeff (n-1) := by
    change (R.reflect (n-1)).coeff 0 = _
    rw [Polynomial.coeff_reflect, Polynomial.revAt_zero]
  rw [hmapped, map_add, hQ0, add_zero, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hR0,
    PowerSeries.constantCoeff_inv, hconst, inv_one, mul_one]
  unfold GoldbachF2tExp2CorrAux.Part11.resInf
  rw [hd, ite_eq_right (by omega)]

set_option maxHeartbeats 4000000 in
theorem resInfK_of_reciprocal (N A : K[X]) (n k : ℕ) (hA : A ≠ 0)
    (hd : A.natDegree = n) (hn : 0 < n) (hN : N.natDegree ≤ n + k) :
    GoldbachF2tExp2CorrAux.Part27a2A.resInfK N A =
      PowerSeries.coeff (k+1) (series (N.reflect (n+k)) * (series A.reverse)⁻¹) := by
  let c : K := A.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hA
  let B := C c⁻¹ * A
  have hB : B.Monic := by
    change (C c⁻¹ * A).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  have hdB : B.natDegree = n := by
    change (C c⁻¹*A).natDegree = n
    rw [natDegree_C_mul (inv_ne_zero hc), hd]
  have hrev : B.reverse = C c⁻¹ * A.reverse := by
    unfold Polynomial.reverse
    rw [hdB, hd]
    exact Polynomial.reflect_C_mul A _ n
  have hs : series B.reverse = PowerSeries.C c⁻¹ * series A.reverse := by
    unfold series
    rw [hrev]
    push_cast
    rfl
  unfold GoldbachF2tExp2CorrAux.Part27a2A.resInfK
  rw [ite_eq_right hA]
  change c⁻¹ * GoldbachF2tExp2CorrAux.Part11.resInf N B = _
  rw [resInf_of_reciprocal N B n k hB hdB hn hN, hs, PowerSeries.mul_inv_rev,
    PowerSeries.C_inv, inv_inv, ← mul_assoc, PowerSeries.coeff_mul_C]
  calc
    _ = (c⁻¹ * c) * PowerSeries.coeff (k+1) (series (reflect (n+k) N)*(series A.reverse)⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

set_option maxHeartbeats 4000000 in
theorem reflect_derivative_exact (f : K[X]) (m : ℕ) (hm : f.natDegree ≤ m) :
    f.derivative.reflect (m-1) =
      C (m : K)*f.reflect m - X*(f.reflect m).derivative := by
  ext n
  by_cases hn : n < m
  · have h1 : n ≤ m-1 := by omega
    have h2 : n ≤ m := by omega
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le h1, Polynomial.coeff_derivative,
      coeff_sub, coeff_C_mul, Polynomial.coeff_reflect, Polynomial.revAt_le h2]
    have hmul : (X * (reflect m f).derivative).coeff n =
        (n : K) * f.coeff (m-n) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_reflect,
          Polynomial.revAt_le (by omega), Nat.cast_succ]
        ring
    have hh : (((m-1-n : ℕ) : K) + 1) = (m:K) - (n:K) := by
      rw [← Nat.cast_succ, show (m-1-n).succ = m-n by omega, Nat.cast_sub h2]
    rw [hmul, hh, show m-1-n+1=m-n by omega]
    ring
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hn) with heq | hgt
    · subst n
      have hD : (f.derivative.reflect (m-1)).coeff m = 0 := by
        by_cases hm0 : m=0
        · subst m
          have hfc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hm
          rw [hfc, Polynomial.derivative_C, Polynomial.reflect_zero, coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_reflect_le.trans
            (max_le le_rfl ((Polynomial.natDegree_derivative_le f).trans (by omega)))).trans_lt (by omega))
      rw [hD, coeff_sub, coeff_C_mul, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self]
      cases m with
      | zero => simp
      | succ m =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_reflect,
          Polynomial.revAt_le le_rfl, Nat.sub_self, Nat.cast_succ]
        ring
    · have hD : (f.derivative.reflect (m-1)).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_reflect_le.trans
          (max_le le_rfl ((Polynomial.natDegree_derivative_le f).trans (by omega)))).trans_lt (by omega))
      have hF : (f.reflect m).natDegree ≤ m := Polynomial.natDegree_reflect_le.trans (max_le le_rfl hm)
      have hR : (f.reflect m).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hmul : (X * (reflect m f).derivative).coeff n = 0 := by
        cases n with
        | zero => simp
        | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hR, zero_mul]
      rw [hD, coeff_sub, coeff_C_mul, hR, hmul, mul_zero, sub_zero]

set_option maxHeartbeats 4000000 in
private theorem deg_le_mul {f g : K[X]} {a b : ℕ}
    (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f*g).natDegree ≤ a+b :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg)

set_option maxHeartbeats 4000000 in
private theorem deg_le_pow {f : K[X]} {a : ℕ} (hf : f.natDegree ≤ a) (j : ℕ) :
    (f^j).natDegree ≤ a*j :=
  Polynomial.natDegree_pow_le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right j hf)

set_option maxHeartbeats 4000000 in
private theorem reflect_pow_at (f : K[X]) (a j : ℕ) (hf : f.natDegree ≤ a) :
    (f^j).reflect (a*j) = (f.reflect a)^j := by
  induction j with
  | zero => simp [Polynomial.reflect_one]
  | succ j ih =>
    rw [Nat.mul_succ, pow_succ, Polynomial.reflect_mul _ _ (deg_le_pow hf j) hf, ih,
      pow_succ]

set_option maxHeartbeats 4000000 in
private theorem reflect_X_mul_at (f : K[X]) (a : ℕ) (hf : f.natDegree ≤ a) :
    (X*f).reflect (1+a) = f.reflect a := by
  rw [Polynomial.reflect_mul _ _ (F:=1) (G:=a) (by simp) hf,
    Polynomial.reflect_one_X, one_mul]

set_option maxHeartbeats 4000000 in
theorem reflect_swan_numerator [CharP K 2] (E D : K[X]) (m d e : ℕ)
    (hm : E.natDegree ≤ m) (hd : D.natDegree ≤ d) (hrel : m=d+e+1) :
    let R := E.reflect m
    let Q := D.reflect d
    let A := E.derivative.reflect (m-1)
    let B := D.derivative.reflect (d-1)
    let J : K[X] := X^(2*e+1)
    (GoldbachF2tExp2CorrAux.Part27a2A.numPsiK E D).reflect (4*m-2) =
       R*A^3+J*(R*A*B^2+Q*B*A^2+R*A*Q*B+ J*Q*B^3) := by
  dsimp only
  set R := E.reflect m
  set Q := D.reflect d
  set A := E.derivative.reflect (m-1)
  set B := D.derivative.reflect (d-1)
  set J : K[X] := X^(2*e+1)
  have hE' : E.derivative.natDegree ≤ m-1 :=
    (Polynomial.natDegree_derivative_le E).trans (by omega)
  have hD' : D.derivative.natDegree ≤ d-1 :=
    (Polynomial.natDegree_derivative_le D).trans (by omega)
  have hX : (X : K[X]).natDegree ≤ 1 := by simp
  set U := E.derivative^2 + X*D.derivative^2
  set V := E*E.derivative + X*D*D.derivative
  have hU : U.natDegree ≤ (m-1)*2 := by
    unfold U
    by_cases hdz : d=0
    · have hD0 : D.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_le_zero (show D.natDegree ≤ 0 by omega),
          Polynomial.derivative_C]
      simp only [hD0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact deg_le_pow hE' 2
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (deg_le_pow hE' 2) ((deg_le_mul hX (deg_le_pow hD' 2)).trans (by omega)))
  have hV : V.natDegree ≤ m+(m-1) := by
    unfold V
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (deg_le_mul hm hE') ((deg_le_mul (deg_le_mul hX hd) hD').trans (by omega))
  have hN : GoldbachF2tExp2CorrAux.Part27a2A.numPsiK E D = X*(U*V) + X*((E*E.derivative)*(D*D.derivative)) := by
    unfold GoldbachF2tExp2CorrAux.Part27a2A.numPsiK U V
    dsimp only
    ring
  rw [hN, Polynomial.reflect_add]
  by_cases hdz : d=0
  · have hD0 : D.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_le_zero (show D.natDegree ≤ 0 by omega),
        Polynomial.derivative_C]
    have hB : B=0 := by
      change D.derivative.reflect (d-1) = 0
      rw [hD0, Polynomial.reflect_zero]
    rw [hB, hD0]
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), add_zero, Polynomial.reflect_zero]
    rw [show 4*m-2 = 1+((m-1)*2+(m+(m-1))) by omega,
      reflect_X_mul_at _ _ (deg_le_mul hU hV),
      Polynomial.reflect_mul _ _ hU hV]
    have hUe : U.reflect ((m-1)*2)=A^2 := by
      unfold U A
      simp only [hD0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact reflect_pow_at _ _ _ hE'
    have hVe : V.reflect (m+(m-1))=R*A := by
      unfold V R A
      simp only [hD0, mul_zero, add_zero]
      exact Polynomial.reflect_mul _ _ hm hE'
    rw [hUe, hVe]
    ring
  · have hdpos : 0< d := by omega
    have hUref : U.reflect ((m-1)*2) = A^2+J*B^2 := by
      unfold U
      rw [Polynomial.reflect_add, reflect_pow_at _ _ 2 hE',
        show (m-1)*2 = (1+(d-1)*2)+(2*e+1) by omega,
        reflect_add_depth _ _ _ (deg_le_mul hX (deg_le_pow hD' 2)),
        reflect_X_mul_at _ _ (deg_le_pow hD' 2), reflect_pow_at _ _ 2 hD']
    have hVref : V.reflect (m+(m-1)) = R*A+J*Q*B := by
      unfold V
      rw [Polynomial.reflect_add, Polynomial.reflect_mul _ _ hm hE',
        show m+(m-1) = (1+(d+(d-1)))+(2*e+1) by omega,
        show X*D*D.derivative=X*(D*D.derivative) by ring,
        reflect_add_depth _ _ _ (deg_le_mul hX (deg_le_mul hd hD')),
        reflect_X_mul_at _ _ (deg_le_mul hd hD'),
        Polynomial.reflect_mul _ _ hd hD']
      ring
    have hXV : (X*(U*V)).reflect (4*m-2) = (A^2+J*B^2)*(R*A+J*Q*B) := by
      rw [show 4*m-2 = 1+((m-1)*2+(m+(m-1))) by omega,
        reflect_X_mul_at _ _ (deg_le_mul hU hV),
        Polynomial.reflect_mul _ _ hU hV, hUref, hVref]
    have hXC : (X*((E*E.derivative)*(D*D.derivative))).reflect (4*m-2) = J*R*A*Q*B := by
      have hEF := deg_le_mul hm hE'
      have hDF := deg_le_mul hd hD'
      rw [show 4*m-2 = (1+((m+(m-1))+(d+(d-1)))) + (2*e+1) by omega,
        reflect_add_depth _ _ _ (deg_le_mul hX (deg_le_mul hEF hDF)),
        reflect_X_mul_at _ _ (deg_le_mul hEF hDF), Polynomial.reflect_mul _ _ hEF hDF,
        Polynomial.reflect_mul _ _ hm hE', Polynomial.reflect_mul _ _ hd hD']
      ring
    rw [hXV, hXC]
    ring

set_option maxHeartbeats 4000000 in
theorem reflect_swan_denominator (E D : K[X]) (m d e : ℕ)
    (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m=d+e+1) :
    let F := E^2+X*D^2
    let M := F*D^2
    M.natDegree = 2*m+2*d ∧
    M.reverse = (E.reverse^2 + X^(2*e+1)*D.reverse^2)*D.reverse^2 := by
  dsimp only
  have hE2 : (E^2).natDegree = m*2 := by rw [Polynomial.natDegree_pow, hm, Nat.mul_comm]
  have hD2 : (D^2).natDegree = d*2 := by rw [Polynomial.natDegree_pow, hd, Nat.mul_comm]
  have hXD : (X*D^2).natDegree = 1+d*2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hD),
      Polynomial.natDegree_X, hD2]
  have hF : (E^2+X*D^2).natDegree = m*2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hXD, hE2]; omega),hE2]
  have hF0 : E^2+X*D^2 ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hF
    omega
  have hM : ((E^2+X*D^2)*D^2).natDegree = m*2+d*2 := by
    rw [Polynomial.natDegree_mul hF0 (pow_ne_zero 2 hD), hF, hD2]
  constructor
  · omega
  · unfold Polynomial.reverse
    rw [hM, hm, hd, Polynomial.reflect_mul _ _ hF.le hD2.le, Polynomial.reflect_add,
      reflect_pow_at E m 2 hm.le, reflect_pow_at D d 2 hd.le]
    have hR : (X*D^2).reflect (m*2) = X^(2*e+1)*(D.reflect d)^2 := by
      rw [show m*2=(1+d*2)+(2*e+1) by omega, reflect_add_depth _ _ _ hXD.le,
        reflect_X_mul_at _ _ hD2.le, reflect_pow_at D d 2 hd.le]
    rw [hR]

set_option maxHeartbeats 4000000 in
private theorem natDegree_swan_numerator (E D : K[X]) (m d e : ℕ)
    (hm : E.natDegree ≤ m) (hd : D.natDegree ≤ d) (hrel : m=d+e+1) :
    (GoldbachF2tExp2CorrAux.Part27a2A.numPsiK E D).natDegree ≤ 4*m-2 := by
  have hE' : E.derivative.natDegree ≤ m-1 :=
    (Polynomial.natDegree_derivative_le E).trans (by omega)
  have hD' : D.derivative.natDegree ≤ d-1 :=
    (Polynomial.natDegree_derivative_le D).trans (by omega)
  have hX : (X : K[X]).natDegree ≤ 1 := by simp
  have hU : (E.derivative^2 + X*D.derivative^2).natDegree ≤ (m-1)*2 := by
    by_cases hdz : d=0
    · have hD0 : D.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_le_zero (show D.natDegree ≤ 0 by omega),
          Polynomial.derivative_C]
      simpa [hD0] using deg_le_pow hE' 2
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (deg_le_pow hE' 2) ((deg_le_mul hX (deg_le_pow hD' 2)).trans (by omega)))
  have hV : (E*E.derivative+X*D*D.derivative).natDegree ≤ m+(m-1) :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (deg_le_mul hm hE') ((deg_le_mul (deg_le_mul hX hd) hD').trans (by omega)))
  unfold GoldbachF2tExp2CorrAux.Part27a2A.numPsiK
  dsimp only
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le ((deg_le_mul (deg_le_mul hX hU) hV).trans (by omega))
    ((deg_le_mul (deg_le_mul (deg_le_mul (deg_le_mul hX hm) hE') hd) hD').trans (by omega))

section Series

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem coeff_odd_sq (f : PowerSeries K) (e : ℕ) :
    PowerSeries.coeff (2*e+1) (f^2) = 0 := by
  rw [sq, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc₂
    (a := 2*e+2) (b := 2*e+2) f f (by omega) (by omega), ← sq]
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  exact GoldbachF2tExp2CorrAux.Part27a1.coeff_sq_odd_K (PowerSeries.trunc (2*e+2) f) e

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem constantCoeff_X_pow_pos (l : ℕ) (hl : 0 < l) :
    PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries K)^l) = 0 := by
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X,
    zero_pow (by omega)]

set_option maxHeartbeats 4000000 in
theorem coeff_reciprocal_first_order (N₀ N₁ U V : PowerSeries K) (l : ℕ)
    (hl : 0 < l) (hU : PowerSeries.constantCoeff U ≠ 0) :
    let J : PowerSeries K := PowerSeries.X^l
    let H := U + J*V
    PowerSeries.coeff l ((N₀ + J*N₁)*H⁻¹) =
      PowerSeries.coeff l (N₀*U⁻¹) +
        PowerSeries.constantCoeff (N₁*U⁻¹ + N₀*V*(U⁻¹)^2) := by
  let _ : CharP (PowerSeries K) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  dsimp only
  set J : PowerSeries K := PowerSeries.X^l
  set H := U+J*V
  have hJ : PowerSeries.constantCoeff J = 0 := constantCoeff_X_pow_pos l hl
  have hH0 : PowerSeries.constantCoeff H = PowerSeries.constantCoeff U := by
    simp [H, hJ]
  have hH : PowerSeries.constantCoeff H ≠ 0 := hH0 ▸ hU
  have hu := PowerSeries.mul_inv_cancel U hU
  have hh := PowerSeries.mul_inv_cancel H hH
  have hrec : H⁻¹ = U⁻¹ + J*(V*U⁻¹*H⁻¹) := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one hH).2
    rw [add_mul]
    have hcross : J*(V*U⁻¹*H⁻¹)*H = J*V*U⁻¹ := by
      rw [show J*(V*U⁻¹*H⁻¹)*H = J*V*U⁻¹*(H*H⁻¹) by ring, hh, mul_one]
    rw [hcross]
    have hhom : U⁻¹*H = 1+J*V*U⁻¹ := by
      rw [show U⁻¹*H = U*U⁻¹+ J*V*U⁻¹ by dsimp [H]; ring, hu]
    rw [hhom, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hmul : (N₀+J*N₁)*H⁻¹ =
      N₀*U⁻¹ + J*(N₁*H⁻¹+N₀*V*U⁻¹*H⁻¹) := by
    rw [add_mul]
    nth_rw 1 [hrec]
    ring
  rw [hmul, map_add]
  have hread (p : PowerSeries K) : PowerSeries.coeff l (J*p) =
      PowerSeries.constantCoeff p := by
    change PowerSeries.coeff l (PowerSeries.X^l*p) = _
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hread]
  simp only [map_add, map_mul, PowerSeries.constantCoeff_inv, hH0, pow_two,
    mul_assoc]

set_option maxHeartbeats 4000000 in
theorem reversedInfinityCoefficient (R Q R' B : PowerSeries K) (e : ℕ)
    (m d : K) (hm : m=0 ∨ m=1) (hd : d=0 ∨ d=1)
    (hR : PowerSeries.constantCoeff R ≠ 0)
    (hQ : PowerSeries.constantCoeff Q ≠ 0)
    (hB : PowerSeries.constantCoeff B = d*PowerSeries.constantCoeff Q) :
    let l := 2*e+1
    let J : PowerSeries K := PowerSeries.X^l
    let A := PowerSeries.C m * R + PowerSeries.X * R'
    let N₀ := R*A^3
    let N₁ := R*A*B^2 + Q*B*A^2 + R*A*Q*B +
        PowerSeries.X^l*Q*B^3
    PowerSeries.coeff l ((N₀+J*N₁)*((R^2+J*Q^2)*Q^2)⁻¹) =
      (if e=0 then 0 else PowerSeries.coeff (2*e-2) (R'^3*R⁻¹*(Q⁻¹)^2))
      + m*PowerSeries.coeff (2*e) (R*R'*(Q⁻¹)^2) + m*(1+d) := by
  let _ : CharP (PowerSeries K) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  dsimp only
  set l := 2*e+1
  set J : PowerSeries K := PowerSeries.X^l
  set A := PowerSeries.C m * R + PowerSeries.X * R'
  set N₀ := R*A^3
  set N₁ := R*A*B^2 + Q*B*A^2 + R*A*Q*B + PowerSeries.X^l*Q*B^3
  have hl : 0 < l := by simp [l]
  have hconst : PowerSeries.constantCoeff (R^2*Q^2) ≠ 0 := by
    simp [map_pow, hR, hQ]
  rw [show (R^2+J*Q^2)*Q^2 = R^2*Q^2+J*Q^4 by ring,
    coeff_reciprocal_first_order N₀ N₁ (R^2*Q^2) (Q^4) l hl hconst]
  have hA : PowerSeries.constantCoeff A = m*PowerSeries.constantCoeff R := by
    simp [A]
  have hlast : PowerSeries.constantCoeff (PowerSeries.X^l : PowerSeries K) = 0 :=
    constantCoeff_X_pow_pos _ (by omega)
  have hc : PowerSeries.constantCoeff
      (N₁*(R^2*Q^2)⁻¹+N₀*Q^4*((R^2*Q^2)⁻¹)^2) = m*(1+d) := by
    rw [show (R^2*Q^2)⁻¹ = (R⁻¹)^2*(Q⁻¹)^2 by
      rw [PowerSeries.mul_inv_rev, ← PowerSeries.inv_pow, ← PowerSeries.inv_pow, mul_comm]]
    simp only [N₀, N₁, map_add, map_mul, map_pow, hA, hB,
      PowerSeries.constantCoeff_inv, hlast, zero_mul, add_zero]
    rcases hm with hm | hm <;> rcases hd with hd | hd <;> rw [hm, hd] <;>
      simp only [one_mul, mul_one, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), zero_add, add_zero] <;>
      field_simp; simp_all [CharTwo.add_self_eq_zero]
  rw [hc]
  have hinv : N₀*(R^2*Q^2)⁻¹ = A^3*R⁻¹*(Q⁻¹)^2 := by
    rw [show (R^2*Q^2)⁻¹ = (R⁻¹)^2*(Q⁻¹)^2 by
      rw [PowerSeries.mul_inv_rev, ← PowerSeries.inv_pow, ← PowerSeries.inv_pow, mul_comm]]
    rw [show N₀*((R⁻¹)^2*(Q⁻¹)^2) =
      (R*R⁻¹)*(A^3*R⁻¹*(Q⁻¹)^2) by unfold N₀; ring,
      PowerSeries.mul_inv_cancel R hR, one_mul]
  rw [hinv]
  have hstep (p : PowerSeries K) (k : ℕ) :
      PowerSeries.coeff l (PowerSeries.X^k*p) =
        if k≤ l then PowerSeries.coeff (l-k) p else 0 := PowerSeries.coeff_X_pow_mul' _ _ _
  have hthree : PowerSeries.coeff l
      (PowerSeries.X^3*(R'^3*R⁻¹*(Q⁻¹)^2)) =
      if e=0 then 0 else PowerSeries.coeff (2*e-2) (R'^3*R⁻¹*(Q⁻¹)^2) := by
    rw [hstep]
    by_cases he : e=0
    · simp [he, l]
    · rw [ite_eq_left (by omega), ite_eq_right he, show l-3=2*e-2 by omega]
  rcases hm with hm | hm
  · rw [hm]
    have hA' : A^3*R⁻¹*(Q⁻¹)^2 = PowerSeries.X^3*(R'^3*R⁻¹*(Q⁻¹)^2) := by
      simp [A, hm, mul_pow, mul_assoc]
    rw [hA', hthree]
    simp only [zero_mul, add_zero]
  · rw [hm]
    have hthree_scalar : (3 : PowerSeries K) = 1 := by
      calc
        3 = (2 : PowerSeries K) + 1 := by norm_num
        _ = 1 := by rw [show (2 : PowerSeries K) = 0 from CharP.cast_eq_zero _ 2, zero_add]
    have hA' : A^3*R⁻¹*(Q⁻¹)^2 =
        (R*Q⁻¹)^2 + PowerSeries.X^1*(R*R'*(Q⁻¹)^2) +
        (PowerSeries.X*R'*Q⁻¹)^2 + PowerSeries.X^3*(R'^3*R⁻¹*(Q⁻¹)^2) := by
      simp only [A, hm, map_one, one_mul]
      have hh := PowerSeries.mul_inv_cancel R hR
      linear_combination
        (R^2+PowerSeries.X*R*R'+PowerSeries.X^2*R'^2)*(Q⁻¹)^2*hh +
        (R^2*PowerSeries.X*R'+R*PowerSeries.X^2*R'^2)*R⁻¹*(Q⁻¹)^2*hthree_scalar
    rw [hA', map_add, map_add, map_add, coeff_odd_sq, coeff_odd_sq, zero_add, add_zero,
      hstep, ite_eq_left (by omega), show l-1=2*e by omega, hthree, one_mul]
    simp only [one_mul]
    abel

set_option maxHeartbeats 4000000 in
private theorem natCast_zero_or_one (j : ℕ) : (j:K)=0 ∨ (j:K)=1 := by
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    rw [hi, Nat.cast_add, CharTwo.add_self_eq_zero]
  · right
    rw [hi, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K 2, zero_mul,
      zero_add, Nat.cast_one]

set_option maxHeartbeats 4000000 in
theorem swan_infinity_residue_exact (E D : K[X]) (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m=d+e+1) :
    let R := series E.reverse
    let Q := series D.reverse
    let R' := series E.reverse.derivative
    GoldbachF2tExp2CorrAux.Part27a2A.resInfK (GoldbachF2tExp2CorrAux.Part27a2A.numPsiK E D)
      ((E^2+X*D^2)*D^2) =
      (if e=0 then 0 else PowerSeries.coeff (2*e-2) (R'^3*R⁻¹*(Q⁻¹)^2)) +
      (m:K)*PowerSeries.coeff (2*e) (R*R'*(Q⁻¹)^2) + (m:K)*(1+(d:K)) := by
  dsimp only
  obtain ⟨hM, hMrev⟩ := reflect_swan_denominator E D m d e hD hm hd hrel
  have hM0 : (E^2+X*D^2)*D^2 ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hM
    omega
  have hnum : (GoldbachF2tExp2CorrAux.Part27a2A.numPsiK E D).natDegree ≤
      (2*m+2*d)+(2*e) := (natDegree_swan_numerator E D m d e hm.le hd.le hrel).trans (by omega)
  rw [resInfK_of_reciprocal _ _ (2*m+2*d) (2*e) hM0 hM (by omega) hnum,
    hMrev, show 2*m+2*d+2*e=4*m-2 by omega,
    reflect_swan_numerator E D m d e hm.le hd.le hrel]
  have hRE : E.reflect m = E.reverse := by simp [Polynomial.reverse, hm]
  have hQD : D.reflect d = D.reverse := by simp [Polynomial.reverse, hd]
  have hA : reflect (m-1) E.derivative = C (m:K)*E.reverse + X*E.reverse.derivative := by
    rw [reflect_derivative_exact E m hm.le, hRE, CharTwo.sub_eq_add]
  have hB : reflect (d-1) D.derivative = C (d:K)*D.reverse + X*D.reverse.derivative := by
    rw [reflect_derivative_exact D d hd.le, hQD, CharTwo.sub_eq_add]
  rw [hRE, hQD, hA, hB]
  have hR0 : PowerSeries.constantCoeff (series E.reverse) ≠ 0 := by
    change E.reverse.coeff 0 ≠ 0
    rw [Polynomial.coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hE
  have hQ0 : PowerSeries.constantCoeff (series D.reverse) ≠ 0 := by
    change D.reverse.coeff 0 ≠ 0
    rw [Polynomial.coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hD
  have hB0 : PowerSeries.constantCoeff
      (PowerSeries.C (d:K)*series D.reverse + PowerSeries.X*series D.reverse.derivative) =
        (d:K)*PowerSeries.constantCoeff (series D.reverse) := by simp
  have h := reversedInfinityCoefficient (series E.reverse) (series D.reverse)
    (series E.reverse.derivative)
    (PowerSeries.C (d:K)*series D.reverse + PowerSeries.X*series D.reverse.derivative)
    e (m:K) (d:K) (natCast_zero_or_one m) (natCast_zero_or_one d) hR0 hQ0 hB0
  dsimp [series] at h ⊢
  push_cast
  exact h

set_option maxHeartbeats 4000000 in
noncomputable def evenInfinityResidue (e : ℕ) (R Q : K[X]) : K :=
  if e=0 then 0 else
    PowerSeries.coeff (2*e-2)
      ((series R.derivative)^3*(series R)⁻¹*((series Q)⁻¹)^2)

set_option maxHeartbeats 4000000 in
noncomputable def oddInfinityResidue (e : ℕ) (R Q : K[X]) : K :=
  PowerSeries.coeff (2*e) (series R*series R.derivative*((series Q)⁻¹)^2)

set_option maxHeartbeats 4000000 in
theorem infSignK_eq_explicit [Fintype K] (E D : K[X]) (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m=d+e+1) :
    let F := E^2+X*D^2
    GoldbachF2tExp2CorrAux.Part27a2B.infSignK E D =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        ((F.natDegree : ZMod 2) +
          GoldbachF2tExp2CorrAux.Part27a1.trK (evenInfinityResidue e E.reverse D.reverse +
            (m:K)*oddInfinityResidue e E.reverse D.reverse + (m:K)*(1+(d:K))) +
          (if GoldbachF2tExp2CorrAux.Part27a2A.cnConst F.natDegree = 1
            then GoldbachF2tExp2CorrAux.Part27a1.trK (1:K) else 0)) := by
  dsimp only
  unfold GoldbachF2tExp2CorrAux.Part27a2B.infSignK
  dsimp only
  rw [swan_infinity_residue_exact E D m d e hE hD hm hd hrel]
  rfl

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem coeff_mul_congr_through {f g f' g' : PowerSeries K} (n : ℕ)
    (hf : ∀ j ≤ n, PowerSeries.coeff j f = PowerSeries.coeff j f')
    (hg : ∀ j ≤ n, PowerSeries.coeff j g = PowerSeries.coeff j g') :
    PowerSeries.coeff n (f*g) = PowerSeries.coeff n (f'*g') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  rw [hf _ (by omega), hg _ (by omega)]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem oddInfinityResidue_eq_carry (e : ℕ) (R Q : K[X]) :
    oddInfinityResidue e R Q =
      SuperPolyChar2.Part50.oddInfinityCarry e
        (PowerSeries.trunc (2*e+1) ((series Q)⁻¹)) R := by
  let B := PowerSeries.trunc (2*e+1) ((series Q)⁻¹)
  have hB (i : ℕ) (hi : i ≤ 2*e) :
      PowerSeries.coeff i ((series Q)⁻¹) = PowerSeries.coeff i (series B) := by
    unfold series at ⊢
    rw [Polynomial.coeff_coe]
    unfold B
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega)]
    rfl
  have hB2 (i : ℕ) (hi : i ≤ 2*e) :
      PowerSeries.coeff i (((series Q)⁻¹)^2) = PowerSeries.coeff i ((series B)^2) := by
    rw [sq, sq]
    exact coeff_mul_congr_through i (fun j hj => hB j (by omega))
      (fun j hj => hB j (by omega))
  unfold oddInfinityResidue SuperPolyChar2.Part50.oddInfinityCarry
  rw [coeff_mul_congr_through _ (fun _ _ => rfl) hB2,
    show series R*series R.derivative*(series B)^2 = series (B^2*R*R.derivative) by
      simp only [series, Polynomial.coe_mul, Polynomial.coe_pow]; ring,
    series, Polynomial.coeff_coe]

set_option maxHeartbeats 4000000 in
theorem evenInfinityResidue_eq_zeroCarryBit (e : ℕ) (he : 0< e) (R Q : K[X]) :
    let H := X^e*Q
    let T : PowerSeries K := PowerSeries.X
    let D := series H
    let dD := series H.derivative
    let qinv := ((series Q)⁻¹)^2
    evenInfinityResidue e R Q =
      SuperPolyChar2.Part50.zeroCarryBit
        (PowerSeries.coeff (2*e-1)).toAddMonoidHom T
        (T^2*D*dD) qinv (PowerSeries.C (e:K)*T^(2*e-1) + qinv*(D*dD+T*dD^2))
        (fun _ : Unit => series R.derivative) (fun _ : Unit => (series R)⁻¹) () := by
  let _ : CharP (PowerSeries K) 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  dsimp only
  let T : PowerSeries K := PowerSeries.X
  let H := X^e*Q
  let D := series H
  let dD := series H.derivative
  let Qs := series Q
  let Qd := series Q.derivative
  let a := series R.derivative
  let b := (series R)⁻¹
  let qinv := (Qs⁻¹)^2
  let c := PowerSeries.C (e:K)
  let B := c*Qs+T*Qd
  have hD : D = T^e*Qs := by simp [D, H, series, T, Qs]
  have hdD : dD = T^(e-1)*B := by
    have hP : H.derivative = X^(e-1)*(C (e:K)*Q+X*Q.derivative) := by
      unfold H
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      conv_lhs =>
        rw [show (X^e:K[X])=X^(e-1)*X by rw [← pow_succ, show e-1+1=e by omega]]
      ring
    simp only [dD, B, Qs, Qd, c, T, series, hP, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
  have hc2 : c^2=c := by
    change (PowerSeries.C (e:K))^2=PowerSeries.C (e:K)
    rcases natCast_zero_or_one (K:=K) e with h | h <;> rw [h] <;> simp
  have hmix : Qs*B+B^2 = T*(Qs*Qd+T*Qd^2) := by
    unfold B
    rw [CharTwo.add_sq, mul_pow, mul_pow, hc2]
    have hz : c*Qs^2+c*Qs^2=0 := CharTwo.add_self_eq_zero _
    linear_combination hz
  have hprod : D*dD+T*dD^2 = T^(2*e)*(Qs*Qd+T*Qd^2) := by
    rw [hD, hdD, mul_pow, ← pow_mul]
    have h1 : T^e*T^(e-1)=T^(2*e-1) := by rw [← pow_add]; congr 1; omega
    have h2 : T*T^((e-1)*2)=T^(2*e-1) := by rw [← pow_succ']; congr 1; omega
    have hx : T^e*Qs*(T^(e-1)*B)+T*(T^((e-1)*2)*B^2) =
        (T^e*T^(e-1))*(Qs*B)+(T*T^((e-1)*2))*B^2 := by ring
    rw [hx, h1, h2, ← mul_add, hmix, ← mul_assoc, ← pow_succ,
      show 2*e-1+1=2*e by omega]
  have hy : T*(a*b) + (T^2*D*dD)*b^2 =
      T*(a*b) + T^(2*e)*(T*Qs*B*b^2) := by
    rw [hD, hdD]
    have hT : T^2*(T^e*T^(e-1)) = T^(2*e)*T := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      congr 1
      omega
    calc
      _ = T*(a*b) + (T^2*(T^e*T^(e-1)))*(Qs*B*b^2) := by ring
      _ = _ := by rw [hT]; ring
  let J := T^(2*e)
  let W := a*b
  let P := T*Qs*B*b^2
  let U := qinv*a^2
  let V := c+T*(qinv*(Qs*Qd+T*Qd^2))
  have hu : (c*T^(2*e-1) + qinv*(D*dD+T*dD^2)) + qinv*a^2 =
      U+T^(2*e-1)*V := by
    rw [hprod, show T^(2*e)=T^(2*e-1)*T by rw [← pow_succ]; congr 1; omega]
    unfold U V
    ring
  let y := T*W+J*P
  have hfactor : (y+y^2)*(U+T^(2*e-1)*V) =
      (T*W+(T*W)^2)*U + J*((W+T*W^2)*V +
        (P+J*P^2)*(U+T^(2*e-1)*V)) := by
    unfold y
    rw [CharTwo.add_sq, mul_pow]
    have hT : T*T^(2*e-1)=J := by unfold J; rw [← pow_succ']; congr 1; omega
    linear_combination (W+T*W^2)*V*hT
  have hdrop (Z : PowerSeries K) :
      PowerSeries.coeff (2*e-1) (J*Z) = 0 := by
    unfold J T
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hread : PowerSeries.coeff (2*e-1) ((T*W+(T*W)^2)*U) =
      evenInfinityResidue e R Q := by
    have hex : (T*W+(T*W)^2)*U = T*(a^3*b*(Qs⁻¹)^2)+(T*a^2*b*Qs⁻¹)^2 := by
      unfold W U qinv
      ring
    rw [hex, map_add]
    have heodd : 2*e-1=2*(e-1)+1 := by omega
    rw [show PowerSeries.coeff (2*e-1) ((T*a^2*b*Qs⁻¹)^2)=0 by
      rw [heodd, coeff_odd_sq], add_zero]
    unfold T evenInfinityResidue Qs b a
    rw [ite_eq_right (by omega)]
    nth_rw 1 [← pow_one (PowerSeries.X:PowerSeries K)]
    rw [PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega), show 2*e-1-1=2*e-2 by omega]
  unfold SuperPolyChar2.Part50.zeroCarryBit
  change evenInfinityResidue e R Q = PowerSeries.coeff (2*e-1)
    (((T*(a*b)+(T^2*D*dD)*b^2)+(T*(a*b)+(T^2*D*dD)*b^2)^2)*
      ((c*T^(2*e-1)+qinv*(D*dD+T*dD^2))+qinv*a^2))
  rw [hy, hu]
  change _ = PowerSeries.coeff (2*e-1) ((y+y^2)*(U+T^(2*e-1)*V))
  rw [hfactor, map_add, hdrop, add_zero, hread]

end Series

end SuperPolyChar2.Part50InfinityBridge

end Part50InfinityBridge

-- Adapted for this bundle from SuperPolyChar2.Part50SwanBridge. See entry for licenses and changes.
section Part50SwanBridge
open scoped BigOperators Polynomial
open Polynomial
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A

namespace SuperPolyChar2.Part50SwanBridge

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def infinityTrace (E D : K[X]) : ZMod 2 :=
  let G := E ^ 2 + X * D ^ 2
  trK (resInfK (numPsiK E D) (G * D ^ 2)) +
    (if cnConst G.natDegree = 1 then trK (1 : K) else 0)

set_option maxHeartbeats 4000000 in
theorem trK_eq_of_artinSchreier {a b w : K} (h : a = b + (w ^ 2 + w)) :
    trK a = trK b := by
  rw [h, map_add, map_add, trK_sq, CharTwo.add_self_eq_zero, add_zero]

set_option maxHeartbeats 4000000 in
theorem muK_eq_infinityTrace_mul_primePowerSigns {E D M W : K[X]} {c : K}
    (hc : c ≠ 0) (hM : M.Monic) (hD : D = C c * M)
    (hG : (E ^ 2 + X * D ^ 2).Monic)
    (hcop : IsCoprime E M) (hW : M ^ 2 ∣ (C c⁻¹ * E) * W - 1) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2 (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) +
        infinityTrace E D) *
        ∏ P ∈ irredSuppK M, GoldbachF2tExp2CorrAux.Part1.signZ2
          (trK (phiPK M (C c⁻¹ * E) W P)) := by
  rw [muK_eq_infSignK_mul_phiDFK hc hM hD hG hcop hW, phiDFK_crt_split hM,
    map_sum, prod_signZ2_K]
  simp only [infinityTrace, infSignK, add_assoc]

set_option maxHeartbeats 4000000 in
theorem muK_eq_sign_of_localTraces {E D M W : K[X]} {c : K}
    (hc : c ≠ 0) (hM : M.Monic) (hD : D = C c * M)
    (hG : (E ^ 2 + X * D ^ 2).Monic)
    (hcop : IsCoprime E M) (hW : M ^ 2 ∣ (C c⁻¹ * E) * W - 1)
    (infinity : ZMod 2) (finite : K[X] → ZMod 2)
    (hinfinity : infinityTrace E D = infinity)
    (hfinite : ∀ P ∈ irredSuppK M, trK (phiPK M (C c⁻¹ * E) W P) = finite P) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinity +
          ∑ P ∈ irredSuppK M, finite P) := by
  rw [muK_eq_infinityTrace_mul_primePowerSigns hc hM hD hG hcop hW,
    hinfinity, prod_signZ2_K, ← GoldbachF2tExp2CorrAux.Part1.signZ2_add]
  congr 1
  rw [Finset.sum_congr rfl hfinite]

set_option maxHeartbeats 4000000 in
noncomputable def oddModulus (D : K[X]) : K[X] :=
  C D.leadingCoeff⁻¹ * D

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem oddModulus_monic {D : K[X]} (hD : D ≠ 0) : (oddModulus D).Monic := by
  unfold oddModulus
  exact monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hD))

set_option maxHeartbeats 4000000 in
noncomputable def oddInverse (E D : K[X]) : K[X] :=
  bezoutCofK (C D.leadingCoeff⁻¹ * E) (oddModulus D ^ 2)

set_option maxHeartbeats 4000000 in
theorem muK_eq_canonicalPrimePowerSign {E D : K[X]} (hD : D ≠ 0)
    (hGm : (E ^ 2 + X * D ^ 2).Monic) (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinityTrace E D +
          ∑ P ∈ irredSuppK (oddModulus D),
            trK (phiPK (oddModulus D) (C D.leadingCoeff⁻¹ * E) (oddInverse E D) P)) := by
  have hc : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hD
  have hDscale : D = C D.leadingCoeff * oddModulus D := by
    rw [oddModulus, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hcopED := (frobenius_split_squarefree_iff_isCoprime_K E D).mp hGsf
  have hcopM : IsCoprime E (oddModulus D) := by
    obtain ⟨u, v, h⟩ := hcopED
    refine ⟨u, v * C D.leadingCoeff, ?_⟩
    rw [mul_assoc, ← hDscale]
    exact h
  have hcopUnit : IsCoprime (C D.leadingCoeff⁻¹) ((oddModulus D) ^ 2) := by
    refine ⟨C D.leadingCoeff, 0, ?_⟩
    rw [zero_mul, add_zero, ← map_mul, mul_inv_cancel₀ hc, map_one]
  have hInv : (oddModulus D) ^ 2 ∣ (C D.leadingCoeff⁻¹ * E) * oddInverse E D - 1 :=
    bezoutCofK_spec (hcopUnit.mul_left (hcopM.pow_right))
  exact muK_eq_sign_of_localTraces hc (oddModulus_monic hD) hDscale hGm hcopM hInv
    _ _ rfl (fun _ _ => rfl)

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem scaled_frobCoordinates (c : K) (E D : K[X]) :
    (C c * E) ^ 2 + X * (C c * D) ^ 2 = C (c ^ 2) * (E ^ 2 + X * D ^ 2) := by
  rw [map_pow]
  ring

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem numPsiK_scale (c : K) (E D : K[X]) :
    numPsiK (C c * E) (C c * D) = C (c ^ 4) * numPsiK E D := by
  simp only [numPsiK, derivative_mul, derivative_C, zero_mul, zero_add, map_pow]
  ring

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem infinityTrace_scale {c : K} (hc : c ≠ 0) (E D : K[X]) :
    infinityTrace (C c * E) (C c * D) = infinityTrace E D := by
  have h2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hden :
      (E ^ 2 + X * D ^ 2).natDegree =
        (C (c ^ 2) * (E ^ 2 + X * D ^ 2)).natDegree :=
    (natDegree_C_mul h2).symm
  have hD :
      C (c ^ 2) * (E ^ 2 + X * D ^ 2) * (C c * D) ^ 2 =
        C (c ^ 4) * ((E ^ 2 + X * D ^ 2) * D ^ 2) := by
    simp only [map_pow]
    ring
  dsimp only [infinityTrace]
  rw [numPsiK_scale, scaled_frobCoordinates, ← hden, hD,
    resInfK_C_mul_left, resInfK_C_mul_right h4, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]

set_option maxHeartbeats 4000000 in
theorem exists_monic_frobScaling {E D : K[X]} (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    ∃ c : K, c ≠ 0 ∧ ((C c * E) ^ 2 + X * (C c * D) ^ 2).Monic ∧
        Squarefree ((C c * E) ^ 2 + X * (C c * D) ^ 2) ∧
        muK ((C c * E) ^ 2 + X * (C c * D) ^ 2) = muK (E ^ 2 + X * D ^ 2) := by
  let G := E ^ 2 + X * D ^ 2
  have hG : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hGsf.ne_zero
  let c := sqrtK G.leadingCoeff⁻¹
  have hc : c ≠ 0 := fun h => (inv_ne_zero hG) ((sqrtK_eq_zero_iff _).mp h)
  have h2 : c ^ 2 = G.leadingCoeff⁻¹ := sq_sqrtK _
  refine ⟨c, hc, ?_⟩
  rw [scaled_frobCoordinates, h2]
  refine ⟨monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hG), ?_, ?_⟩
  · have hu : IsUnit (C G.leadingCoeff⁻¹ : K[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hG))
    exact squarefree_mul_of_isCoprime
      ⟨↑hu.unit⁻¹, 0, by simp⟩ hu.squarefree hGsf
  · exact muK_C_mul (inv_ne_zero hG) _

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem monicCoordinates_scale {c : K} (hc : c ≠ 0) (E D : K[X]) :
    C (C c * D).leadingCoeff⁻¹ * (C c * E) = C D.leadingCoeff⁻¹ * E := by
  rw [leadingCoeff_mul, leadingCoeff_C, mul_inv_rev, ← mul_assoc, ← map_mul,
    mul_assoc, inv_mul_cancel₀ hc, mul_one]

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem oddModulus_scale {c : K} (hc : c ≠ 0) (D : K[X]) :
    oddModulus (C c * D) = oddModulus D :=
  monicCoordinates_scale hc D D

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem oddInverse_scale {c : K} (hc : c ≠ 0) (E D : K[X]) :
    oddInverse (C c * E) (C c * D) = oddInverse E D := by
  unfold oddInverse
  rw [monicCoordinates_scale hc, oddModulus_scale hc]

set_option maxHeartbeats 4000000 in
theorem muK_eq_canonicalPrimePowerSign_of_squarefree {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinityTrace E D +
          ∑ P ∈ irredSuppK (oddModulus D),
            trK (phiPK (oddModulus D) (C D.leadingCoeff⁻¹ * E) (oddInverse E D) P)) := by
  obtain ⟨c, hc, hm, hsf, hmu⟩ := exists_monic_frobScaling hGsf
  have hd : C c * D ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hD
  have hdeg :
      ((C c * E) ^ 2 + X * (C c * D) ^ 2).natDegree =
        (E ^ 2 + X * D ^ 2).natDegree := by
    rw [scaled_frobCoordinates, natDegree_C_mul (pow_ne_zero 2 hc)]
  have h := muK_eq_canonicalPrimePowerSign hd hm hsf
  rw [hmu, hdeg, infinityTrace_scale hc, oddModulus_scale hc,
    monicCoordinates_scale hc, oddInverse_scale hc] at h
  exact h

set_option maxHeartbeats 4000000 in
noncomputable def arithmeticPhase (E D : K[X]) : ZMod 2 :=
  infinityTrace E D +
    ∑ P ∈ irredSuppK (oddModulus D),
      trK (phiPK (oddModulus D) (C D.leadingCoeff⁻¹ * E) (oddInverse E D) P)

set_option maxHeartbeats 4000000 in
theorem muK_eq_arithmeticPhaseSign {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + arithmeticPhase E D) := by
  simpa only [arithmeticPhase, add_assoc] using
    muK_eq_canonicalPrimePowerSign_of_squarefree hD hGsf

set_option maxHeartbeats 4000000 in
private theorem degSign (n : ℕ) :
    (-1 : ℤ) ^ n = GoldbachF2tExp2CorrAux.Part1.signZ2 (n : ZMod 2) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : ((k + k : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [h, GoldbachF2tExp2CorrAux.Part1.signZ2_zero, ← two_mul, pow_mul]
    norm_num
  · have h : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
        zero_mul, zero_add, Nat.cast_one]
    rw [h, GoldbachF2tExp2CorrAux.Part1.signZ2_one, pow_succ, pow_mul]
    norm_num

set_option maxHeartbeats 4000000 in
private theorem moebius_eq_muK_of_squarefree {L : Type*} [Field L] {G : L[X]}
    (hsf : Squarefree G) :
    UniqueFactorizationMonoid.moebius G = muK G := by
  classical
  rw [hsf.moebius_eq]
  simp only [muK, hsf, ↓reduceIte]
  congr 1
  have hcard : ∀ {s t : Multiset L[X]}, Multiset.Rel Associated s t →
      s.card = t.card := by
    intro s t h
    induction h with
    | zero => rfl
    | cons _ _ ih => simp [ih]
  exact hcard (UniqueFactorizationMonoid.factors_unique
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_factor p hp)
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
    ((UniqueFactorizationMonoid.factors_prod hsf.ne_zero).trans
      (UniqueFactorizationMonoid.prod_normalizedFactors hsf.ne_zero).symm))

set_option maxHeartbeats 4000000 in
theorem signedDisc_mod8_eq_arithmeticPhase {F : ℤ[X]} (hFm : F.Monic)
    {E D : (ZMod 2)[X]} (hD : D ≠ 0)
    (hsplit : F.map (Int.castRingHom (ZMod 2)) = E ^ 2 + X * D ^ 2)
    (hsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    (Char2Chowla.Part13.signedDisc F : ZMod 8) =
      if arithmeticPhase E D = 0 then 1 else 5 := by
  have hsf' : Squarefree (F.map (Int.castRingHom (ZMod 2))) := hsplit ▸ hsf
  have hmod := Char2Chowla.Part13.stickelberger_swan_mod8_unconditional F hFm hsf'
  have hsign := Char2Chowla.Part13.stickelberger_moebius_from_signedDisc_mod8 F hFm hsf'
  have hdeg : F.natDegree = (E ^ 2 + X * D ^ 2).natDegree := by
    rw [← hsplit]
    exact (hFm.natDegree_map _).symm
  rw [hsplit, hdeg] at hsign
  have hmu := moebius_eq_muK_of_squarefree hsf
  rw [hmu, muK_eq_arithmeticPhaseSign hD hsf, degSign, GoldbachF2tExp2CorrAux.Part1.signZ2_add] at hsign
  have hh (a b : ZMod 2) : (GoldbachF2tExp2CorrAux.Part1.signZ2 a *
      GoldbachF2tExp2CorrAux.Part1.signZ2 b) * GoldbachF2tExp2CorrAux.Part1.signZ2 a =
      GoldbachF2tExp2CorrAux.Part1.signZ2 b := by
    rw [← GoldbachF2tExp2CorrAux.Part1.signZ2_add, ← GoldbachF2tExp2CorrAux.Part1.signZ2_add]
    congr 1
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rw [hh] at hsign
  unfold GoldbachF2tExp2CorrAux.Part1.signZ2 at hsign
  by_cases hbit : arithmeticPhase E D = 0
  · rw [ite_eq_left hbit]
    by_contra h
    simp [h, hbit] at hsign
  · rw [ite_eq_right hbit]
    have hin : (Char2Chowla.Part13.signedDisc F : ZMod 8) ≠ 1 := by
      intro h
      simp [h, hbit] at hsign
    split_ifs at hmod with hp
    · exact (hin hmod).elim
    · exact hmod

open SuperPolyChar2.Part50FiniteBridge in

set_option maxHeartbeats 4000000 in
theorem muK_eq_explicitFiniteSigns {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + infinityTrace E D +
          ∑ P ∈ irredSuppK (oddModulus D),
            finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
              (oddInverse E D) P) := by
  rw [muK_eq_canonicalPrimePowerSign_of_squarefree hD hGsf]
  congr 2
  exact Finset.sum_congr rfl (fun _ hP =>
    (finitePrimePowerCRTBit_eq_phiPK (oddModulus_monic hD) hP).symm)

open SuperPolyChar2.Part50FiniteBridge in

set_option maxHeartbeats 4000000 in
theorem muK_eq_explicitPhase_of_infinityTrace {E D : K[X]} (hD : D ≠ 0)
    (hGsf : Squarefree (E ^ 2 + X * D ^ 2)) {i : ZMod 2}
    (hi : infinityTrace E D = i) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + i +
          ∑ P ∈ irredSuppK (oddModulus D),
            finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
              (oddInverse E D) P) := by
  rw [muK_eq_explicitFiniteSigns hD hGsf, hi]

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem muK_square_of_squarefree {E : K[X]} (h : Squarefree (E ^ 2)) :
    muK (E ^ 2) = 1 := by
  classical
  have hE : IsUnit E := h E (by simp [sq])
  have hfac := UniqueFactorizationMonoid.normalizedFactors_of_isUnit (hE.pow 2)
  simp [muK, h, hfac]

open SuperPolyChar2.Part50InfinityBridge in

set_option maxHeartbeats 4000000 in
noncomputable def wildInfinityTrace (E D : K[X]) (m d e : ℕ) : ZMod 2 :=
  let G := E ^ 2 + X * D ^ 2
  trK (evenInfinityResidue e E.reverse D.reverse +
    (m : K) * oddInfinityResidue e E.reverse D.reverse +
    (m : K) * (1 + (d : K))) +
    (if cnConst G.natDegree = 1 then trK (1 : K) else 0)

omit [Fintype K] in
open SuperPolyChar2.Part50InfinityBridge in

set_option maxHeartbeats 4000000 in
theorem infinityTrace_eq_wildInfinityTrace {E D : K[X]} (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m = d + e + 1) :
    infinityTrace E D = wildInfinityTrace E D m d e := by
  dsimp only [infinityTrace, wildInfinityTrace]
  rw [swan_infinity_residue_exact E D m d e hE hD hm hd hrel]
  rfl

open SuperPolyChar2.Part50FiniteBridge in

set_option maxHeartbeats 4000000 in
theorem muK_eq_explicitSwanPhase {E D : K[X]} (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0)
    (hm : E.natDegree = m) (hd : D.natDegree = d) (hrel : m = d + e + 1)
    (hsf : Squarefree (E ^ 2 + X * D ^ 2)) :
    muK (E ^ 2 + X * D ^ 2) =
      GoldbachF2tExp2CorrAux.Part1.signZ2
        (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + wildInfinityTrace E D m d e +
          ∑ P ∈ irredSuppK (oddModulus D),
            finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
              (oddInverse E D) P) :=
  muK_eq_explicitPhase_of_infinityTrace hD hsf
    (infinityTrace_eq_wildInfinityTrace m d e hE hD hm hd hrel)

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem infinityTrace_eq_oddDegree {E D : K[X]} (hD : D ≠ 0)
    (h : E.natDegree ≤ D.natDegree) :
    infinityTrace E D = trK (D.natDegree : K) +
      (if cnConst (E ^ 2 + X * D ^ 2).natDegree = 1 then trK (1 : K) else 0) := by
  by_cases hzero : D.natDegree = 0
  · have hE : E.natDegree = 0 := by omega
    have hd' : D.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero hzero, derivative_C]
    have he' : E.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero hE, derivative_C]
    simp [infinityTrace, numPsiK, hd', he', hzero]
  · let c := D.leadingCoeff⁻¹
    have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hD)
    have hd' : (C c * D).natDegree = D.natDegree := natDegree_C_mul hc
    have he' : (C c * E).natDegree = E.natDegree := natDegree_C_mul hc
    have hdn : (C c * D).Monic := oddModulus_monic hD
    have ho := oddInfResK_eq (by omega) (show (C c * E).natDegree ≤ D.natDegree by omega)
      hdn hd'
    have hdeg : ((C c * E) ^ 2 + X * (C c * D) ^ 2).natDegree =
        (E ^ 2 + X * D ^ 2).natDegree := by
      rw [scaled_frobCoordinates, natDegree_C_mul (pow_ne_zero 2 hc)]
    rw [← infinityTrace_scale hc E D]
    dsimp only [infinityTrace]
    rw [ho, hdeg]

set_option maxHeartbeats 4000000 in
noncomputable def explicitInfinityTrace (E D : K[X]) : ZMod 2 :=
  if D.natDegree < E.natDegree then
    wildInfinityTrace E D E.natDegree D.natDegree (E.natDegree - D.natDegree - 1)
  else
    trK (D.natDegree : K) +
      (if cnConst (E ^ 2 + X * D ^ 2).natDegree = 1 then trK (1 : K) else 0)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem infinityTrace_eq_explicitInfinityTrace {E D : K[X]} (hD : D ≠ 0) :
    infinityTrace E D = explicitInfinityTrace E D := by
  unfold explicitInfinityTrace
  by_cases h : D.natDegree < E.natDegree
  · rw [ite_eq_left h]
    have hE : E ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at h
      omega
    exact infinityTrace_eq_wildInfinityTrace _ _ _ hE hD rfl rfl (by omega)
  · rw [ite_eq_right h]
    exact infinityTrace_eq_oddDegree (E := E) hD (Nat.le_of_not_gt h)

open scoped Classical in
open SuperPolyChar2.Part50FiniteBridge in

set_option maxHeartbeats 4000000 in
theorem muK_eq_explicitSwanPhase_all (E D : K[X]) :
    muK (E ^ 2 + X * D ^ 2) =
      if Squarefree (E ^ 2 + X * D ^ 2) then
        if D = 0 then 1 else
          GoldbachF2tExp2CorrAux.Part1.signZ2
            (((E ^ 2 + X * D ^ 2).natDegree : ZMod 2) + explicitInfinityTrace E D +
              ∑ P ∈ irredSuppK (oddModulus D),
                finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E)
                  (oddInverse E D) P)
      else 0 := by
  split_ifs with hsf hD
  · subst D
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hsf ⊢
    exact muK_square_of_squarefree hsf
  · exact muK_eq_explicitPhase_of_infinityTrace hD hsf
      (infinityTrace_eq_explicitInfinityTrace hD)
  · exact muK_of_not_squarefree hsf

end SuperPolyChar2.Part50SwanBridge

end Part50SwanBridge

