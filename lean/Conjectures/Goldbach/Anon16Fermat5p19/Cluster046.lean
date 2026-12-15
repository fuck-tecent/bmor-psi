import Mathlib.Tactic
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster028
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster041
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster045

section
namespace F519Half
open Polynomial
noncomputable section
private abbrev F₂ := ZMod 2

private theorem one_of_nz {x : F₂} (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ y : ZMod 2, y ≠ 0 → y = 1) x h

private theorem bound_two {p q M F : F₂[X]} {c : F₂}
    (hq : q.natDegree ≤ 4) (hn : q ≠ 0) (hF : F.natDegree = 9)
    (h : p^2+p*q+(C c+X)*q^2=M^2*F) :
    M = 1 ∧ q.coeff 4 = 1 ∧ p.natDegree ≤ 4 := by
  have hFn : F ≠ 0 := by intro e; rw [e,natDegree_zero] at hF; contradiction
  have hd : (M^2*F).natDegree = 0 ∨ (M^2*F).natDegree = 2*M.natDegree+9 := by
    by_cases hm : M = 0
    · left; simp [hm]
    · right; rw [natDegree_mul (pow_ne_zero _ hm) hFn,natDegree_pow,hF]
  have hl : ((C c+X)*q^2).natDegree = 1 + 2*q.natDegree := by
    rw [add_comm, natDegree_mul (monic_X_add_C c).ne_zero (pow_ne_zero _ hn),
        natDegree_X_add_C,natDegree_pow]
  have hpq : (p*q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
  have hp2 : (p^2).natDegree = 2 * p.natDegree := natDegree_pow _ _
  have hle : p.natDegree ≤ q.natDegree := by
    by_contra! hgt
    have hs : (p^2+p*q).natDegree = (p^2).natDegree :=
      natDegree_add_eq_left_of_natDegree_lt (by omega)
    have ht := congrArg natDegree h
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)] at ht
    omega
  have hs : (p^2+p*q).natDegree ≤ max (p^2).natDegree (p*q).natDegree := natDegree_add_le _ _
  have ht := congrArg natDegree h
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)] at ht
  have hM : M.natDegree = 0 := by omega
  have hMn : M ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul,natDegree_zero] at ht
    omega
  have hq4 : q.natDegree = 4 := by omega
  refine ⟨?_, ?_, hle.trans hq⟩
  · have h0 : M.coeff 0 ≠ 0 := by
      intro he
      exact hMn ((eq_C_of_natDegree_eq_zero hM).trans (by rw [he,map_zero]))
    exact (eq_C_of_natDegree_eq_zero hM).trans (by rw [one_of_nz h0,map_one])
  · apply one_of_nz
    rw [← hq4,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn

private theorem repr_two (p : F₂[X]) (hp : p.natDegree ≤ 4) :
    p = C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2+
      C (p.coeff 3)*X^3+C (p.coeff 4)*X^4 := by
  simpa [Finset.sum_range_succ] using p.as_sum_range_C_mul_X_pow' (n:=5) (by omega)

private theorem shape_two {p q : F₂[X]} (hp : p.natDegree ≤ 4) (hq : q.natDegree ≤ 4)
    (he : q.coeff 4 = 1)
    (hj : X^9 ∣ p-(X+X^2+X^4+X^8)*q) :
    q = X^4 + X^2 + X + 1 := by
  have h5 := X_pow_dvd_iff.mp hj 5 (by decide)
  have h6 := X_pow_dvd_iff.mp hj 6 (by decide)
  have h7 := X_pow_dvd_iff.mp hj 7 (by decide)
  have h8 := X_pow_dvd_iff.mp hj 8 (by decide)
  have hv (i : ℕ) (hi : 4 < i) : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu (i : ℕ) (hi : 4 < i) : q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [add_mul,coeff_X_pow_mul',coeff_X_mul,he,hv 5 (by decide),hv 6 (by decide),
    hv 7 (by decide),hv 8 (by decide),hu 5 (by decide),hu 6 (by decide),hu 7 (by decide)] at h5 h6 h7 h8
  have h2 : (-1:F₂) = 1 := by decide
  rw [repr_two q hq,he]
  rw [h7,zero_add] at h5
  rw [h7,eq_neg_of_add_eq_zero_left h5,eq_neg_of_add_eq_zero_left h6,
      eq_neg_of_add_eq_zero_left h8,h2,map_zero,map_one]
  ring

theorem step_two {p q M : (ZMod 2)[X]} {c : ZMod 2}
    (_hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 4) (_hm : M.natDegree ≤ 1) (hn : q ≠ 0)
    (h : p^2+p*q+(C c+X)*q^2=M^2*X^9)
    (hj : X^9 ∣ p-(X+X^2+X^4+X^8)*q ∨ X^9 ∣ p-(1+X+X^2+X^4+X^8)*q) :
    q = X^4 + X^2 + X + 1 := by
  obtain ⟨_,he,hp⟩ := bound_two hq hn (natDegree_X_pow 9) h
  rcases hj with hj|hj
  · exact shape_two hp hq he hj
  · apply shape_two (p:=p-q) ((natDegree_sub_le _ _).trans (max_le hp hq)) hq he
    rw [show p-q-(X+X^2+X^4+X^8)*q = p-(1+X+X^2+X^4+X^8)*q by ring]
    exact hj


private def terminal_test (p0 p1 p2 p3 p4 q0 q1 q2 q3 c : ZMod 2) : Bool :=
  decide (
    p0 * p0 + p0 * q0 + c * (q0 * q0) = 1 →
    p0 * p1 + p1 * p0 + (p0 * q1 + p1 * q0) + (c * (q0 * q1 + q1 * q0) + q0 * q0) = 1 →
    p0 * p2 + p1 * p1 + p2 * p0 + (p0 * q2 + p1 * q1 + p2 * q0) + (c * (q0 * q2 + q1 * q1 + q2 * q0) + (q0 * q1 + q1 * q0)) = 0 →
    p0 * p3 + p1 * p2 + p2 * p1 + p3 * p0 + (p0 * q3 + p1 * q2 + p2 * q1 + p3 * q0) + (c * (q0 * q3 + q1 * q2 + q2 * q1 + q3 * q0) + (q0 * q2 + q1 * q1 + q2 * q0)) = 1 →
    p0 * p4 + p1 * p3 + p2 * p2 + p3 * p1 + p4 * p0 + (p0 + p1 * q3 + p2 * q2 + p3 * q1 + p4 * q0) + (c * (q0 + q1 * q3 + q2 * q2 + q3 * q1 + q0) + (q0 * q3 + q1 * q2 + q2 * q1 + q3 * q0)) = 1 →
    p1 * p4 + p2 * p3 + p3 * p2 + p4 * p1 + (p1 + p2 * q3 + p3 * q2 + p4 * q1) + (c * (q1 + q2 * q3 + q3 * q2 + q1) + (q0 + q1 * q3 + q2 * q2 + q3 * q1 + q0)) = 1 →
    p2 * p4 + p3 * p3 + p4 * p2 + (p2 + p3 * q3 + p4 * q2) + (c * (q2 + q3 * q3 + q2) + (q1 + q2 * q3 + q3 * q2 + q1)) = 0 →
    p3 * p4 + p4 * p3 + (p3 + p4 * q3) + (c * (q3 + q3) + (q2 + q3 * q3 + q2)) = 0 →
    p4 * p4 + p4 + (c + (q3 + q3)) = 1 →
    q0=0 ∧ q1=1 ∧ q2=1 ∧ q3=1 ∧
    ((p0=1 ∧ p1=0 ∧ p2=1 ∧ p3=1 ∧ p4=0) ∨
     (p0=1 ∧ p1=1 ∧ p2=0 ∧ p3=0 ∧ p4=1)))

set_option maxHeartbeats 2000000 in
private theorem terminal_bits : ∀ p0 p1 p2 p3 p4 q0 q1 q2 q3 c : ZMod 2,
    terminal_test p0 p1 p2 p3 p4 q0 q1 q2 q3 c = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem terminal_two {p q M : (ZMod 2)[X]} {c : ZMod 2}
    (_hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 4) (_hm : M.natDegree ≤ 1) (hn : q ≠ 0)
    (h : p^2+p*q+(C c+X)*q^2=M^2*(X^9+X^8+X^5+X^4+X^3+X+1)) :
    M = 1 ∧ q = X^4+X^3+X^2+X ∧ (p = X^3+X^2+1 ∨ p = X^3+X^2+1+q) := by
  have hF : (X^9+X^8+X^5+X^4+X^3+X+1 : (ZMod 2)[X]).natDegree = 9 := by compute_degree!
  obtain ⟨rfl,he,hp⟩ := bound_two hq hn hF h
  rw [one_pow,one_mul,sq,sq,add_mul] at h
  have hp' (i : ℕ) (hi : 4 < i) : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq' (i : ℕ) (hi : 4 < i) : q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h0 := congrArg (fun t : F₂[X] => t.coeff 0) h
  have h1 := congrArg (fun t : F₂[X] => t.coeff 1) h
  have h2 := congrArg (fun t : F₂[X] => t.coeff 2) h
  have h3 := congrArg (fun t : F₂[X] => t.coeff 3) h
  have h4 := congrArg (fun t : F₂[X] => t.coeff 4) h
  have h5 := congrArg (fun t : F₂[X] => t.coeff 5) h
  have h6 := congrArg (fun t : F₂[X] => t.coeff 6) h
  have h7 := congrArg (fun t : F₂[X] => t.coeff 7) h
  have h8 := congrArg (fun t : F₂[X] => t.coeff 8) h
  simp only [coeff_add,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
        coeff_X_pow,coeff_X,coeff_one,he,hp' 5 (by decide),hp' 6 (by decide),hp' 7 (by decide),
        hp' 8 (by decide),hq' 5 (by decide),hq' 6 (by decide),hq' 7 (by decide),hq' 8 (by decide)] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hb := terminal_bits (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)
    (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) c
  unfold terminal_test at hb
  obtain ⟨e0,e1,e2,e3,es⟩ := of_decide_eq_true hb h0 h1 h2 h3 h4 h5 h6 h7 h8
  have eq : q = X^4+X^3+X^2+X := by
    rw [repr_two q hq,e0,e1,e2,e3,he,map_one,map_zero]
    ring
  refine ⟨rfl,eq,?_⟩
  rcases es with ⟨f0,f1,f2,f3,f4⟩|⟨f0,f1,f2,f3,f4⟩
  · left
    rw [repr_two p hp,f0,f1,f2,f3,f4,map_one,map_zero]
    ring
  · right
    have hz : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2,
        show (2:ZMod 2) = 0 by decide, map_zero]
    rw [repr_two p hp,f0,f1,f2,f3,f4,map_one,map_zero,eq]
    linear_combination -(X^3+X^2)*hz

end
end F519Half
end

section
namespace F519Half
open Polynomial
noncomputable section

private theorem as_residue {E p q : (ZMod 2)[X]} {c : ZMod 2}
    (hE : X^9 ∣ E^2+E-(C c+X)) (hr : X^9 ∣ p-E*q) :
    X^9 ∣ p-(X+X^2+X^4+X^8)*q ∨ X^9 ∣ p-(1+X+X^2+X^4+X^8)*q := by
  have h0 := (evalRingHom (0 : ZMod 2)).map_dvd hE
  change eval 0 (X^9 : (ZMod 2)[X]) ∣ eval 0 (E^2+E-(C c+X)) at h0
  simp only [eval_pow, eval_sub, eval_add, eval_X, eval_C,
    zero_pow (by decide : 9 ≠ 0), zero_dvd_iff, add_zero] at h0
  have hz : c = 0 := by
    have he : (eval 0 E)^2+eval 0 E = 0 :=
      (by decide : ∀ z : ZMod 2, z^2+z = 0) _
    rw [he] at h0
    exact (sub_eq_zero.mp h0).symm
  rw [hz, map_zero, zero_add] at hE
  let R : (ZMod 2)[X] := X+X^2+X^4+X^8
  have hR : X^9 ∣ R^2+R-X := by
    refine ⟨X^7, ?_⟩
    unfold R
    simp only [CharTwo.add_sq]
    rw [show X^2+(X^2)^2+(X^4)^2+(X^8)^2+(X+X^2+X^4+X^8)-X =
        X^9*X^7+2*(X^2+X^4+X^8 : (ZMod 2)[X]) by ring]
    rw [show (2:(ZMod 2)[X])=0 by simpa using (CharP.cast_eq_zero ((ZMod 2)[X]) 2), zero_mul, add_zero]
  have hm : X^9 ∣ (E-R)*(E-(1+R)) := by
    rw [show (E-R)*(E-(1+R)) = (E^2+E-X)-(R^2+R-X)-2*(E-R)*(1+R) by ring,
      show (2:(ZMod 2)[X])=0 by simpa using (CharP.cast_eq_zero ((ZMod 2)[X]) 2), zero_mul, zero_mul, sub_zero]
    exact dvd_sub hE hR
  have aux {U : (ZMod 2)[X]} (hu : X^9 ∣ E-U) : X^9 ∣ p-U*q := by
    rw [show p-U*q = (p-E*q)+(E-U)*q by ring]
    exact dvd_add hr (dvd_mul_of_dvd_left hu _)
  by_cases h : X ∣ E-R
  · have h' : ¬ X ∣ E-(1+R) := by
      intro ha
      have hb := dvd_sub h ha
      rw [show E-R-(E-(1+R)) = 1 by ring] at hb
      exact prime_X.not_isUnit (isUnit_of_dvd_one hb)
    exact .inl (aux (prime_X.pow_dvd_of_dvd_mul_right 9 h' hm))
  · right
    rw [show (1+X+X^2+X^4+X^8 : (ZMod 2)[X])=1+R by unfold R;ring]
    exact aux (prime_X.pow_dvd_of_dvd_mul_left 9 h hm)

private theorem scale_two {N : ℕ} (hN : 0 < N) :
    (fZ.scaleRoots (2^(2*N))).map two = X^9 := by
  have h2 : two (2 ^ (2*N)) = 0 := by
    rw [RingHom.map_pow, show two 2 = 0 by decide, zero_pow (by omega : 2*N ≠ 0)]
  rw [map_scaleRoots _ _ _ (by rw [fZ_monic.leadingCoeff, map_one];exact one_ne_zero),
    h2,scaleRoots_zero,(fZ_monic.map two).leadingCoeff, one_smul, fZ_monic.natDegree_map, fZ_deg]

theorem last_or_step {N:ℕ} {p q M A E:ℤ[X]} {s:ℤ} (hs : Odd s)
    (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 4) (hm : M.natDegree ≤ 1)
    (hn : q.map two ≠ 0) (hA : ∃ c:ZMod 2, A.map two = C c+X)
    (hE : fZ.scaleRoots (2^(2*N)) ∣ E^2+C s*E-A)
    (hr : fZ.scaleRoots (2^(2*N)) ∣ p-E*q)
    (h : p^2+C s*p*q-A*q^2=M^2*(fZ.scaleRoots (2^(2*N)))) :
    (0<N → Odd (q.coeff 0) ∧ Odd (q.coeff 1)) ∧
    (N=0 → Odd (q.coeff 4) ∧ (4:ℤ[X]) ∣ q-C (q.coeff 4)*lastQ) := by
  obtain ⟨c,hc⟩ := hA
  have hu : two s = 1 := ZMod.intCast_eq_one_iff_odd.mpr hs
  have he := congrArg (fun P : ℤ[X] => P.map two) h
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, hc, hu, map_one,one_mul] at he
  rw [CharTwo.sub_eq_add] at he
  constructor
  · intro hN
    have he' := Polynomial.map_dvd two hE
    have hr' := Polynomial.map_dvd two hr
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, hc, hu, map_one,one_mul] at he' hr'
    rw [scale_two hN] at he' hr' he
    have hq' := step_two (natDegree_map_le.trans hp) (natDegree_map_le.trans hq)
      (natDegree_map_le.trans hm) hn he (as_residue he' hr')
    constructor
    · apply ZMod.intCast_eq_one_iff_odd.mp
      change two (q.coeff 0) = 1
      rw [← coeff_map, hq']
      simp only [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_one]; simp
    · apply ZMod.intCast_eq_one_iff_odd.mp
      change two (q.coeff 1) = 1
      rw [← coeff_map, hq']
      simp only [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_one]; simp
  · rintro rfl
    rw [mul_zero, pow_zero, scaleRoots_one, fZ_mod_two] at he
    obtain ⟨hM,hq',hp'⟩ := terminal_two (natDegree_map_le.trans hp) (natDegree_map_le.trans hq)
      (natDegree_map_le.trans hm) hn he
    rw [hq'] at hp'
    rw [mul_zero, pow_zero, scaleRoots_one] at h
    exact terminal_mod_four hq hs hq' hp' hM fZ_mod_four h

end
end F519Half
end

section
noncomputable section
namespace F519Half
open Polynomial

def shift (N:ℕ) : ℚ[X] →+* ℚ[X] := compRingHom (C ((2:ℚ)^(2*N))⁻¹*X)
def stretched (N:ℕ) : ℤ[X] := fZ.scaleRoots (2^(2*N))
def lambda19 (N:ℕ) : ℚ := ((2^N)^9)⁻¹

theorem shift_C (N:ℕ) (t:ℚ) : shift N (C t) = C t := C_comp

theorem shift_back (N:ℕ) (Q:ℚ[X]) :
    (shift N Q).comp (C ((2:ℚ)^(2*N))*X) = Q := by
  rw [shift,coe_compRingHom_apply,comp_assoc,C_mul_comp,X_comp,←mul_assoc,←map_mul,
    inv_mul_cancel₀ (by positivity),map_one,one_mul,comp_X]

theorem shift_deg (N:ℕ) (Q:ℚ[X]) : (shift N Q).natDegree=Q.natDegree := by
  rw [shift,coe_compRingHom_apply,natDegree_comp,natDegree_C_mul (by positivity),
    natDegree_X,mul_one]

theorem shift_zero (Q:ℚ[X]) : shift 0 Q = Q := by
  simp [shift]

theorem stretched_monic (N:ℕ) : (stretched N).Monic :=
  (monic_scaleRoots_iff _).mpr fZ_monic

theorem stretched_deg (N:ℕ) : (stretched N).natDegree=9 := by
  rw [stretched,natDegree_scaleRoots,fZ_deg]

private theorem shift_aux (P:ℚ[X]) (N:ℕ) (hP:P.natDegree=9) :
    shift N P = P.scaleRoots ((2:ℚ)^(2*N)) * C (lambda19 N)^2 := by
  let d := (2:ℚ)^(2*N)
  have hd : d≠0 := by unfold d; positivity
  have he : (P.scaleRoots d).comp (C d*(C d⁻¹*X)) = (C d)^P.natDegree * P.comp (C d⁻¹*X) :=
    scaleRoots_eval₂_mul (p:=P) C (C d⁻¹*X) d
  rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hd,map_one,one_mul,comp_X,hP] at he
  have hnum : d^9 * lambda19 N^2 = 1 := by
    unfold d lambda19
    rw [Nat.mul_comm 2 N,pow_mul,←pow_mul,Nat.mul_comm 2 9,pow_mul,inv_pow,
        mul_inv_cancel₀ (by positivity)]
  change P.comp (C d⁻¹*X) = P.scaleRoots d * C (lambda19 N)^2
  rw [he,mul_right_comm,←map_pow,←map_pow,←map_mul,hnum,map_one,one_mul]

theorem shift_f (N:ℕ) : shift N f = (stretched N).map rat * C (lambda19 N)^2 := by
  rw [stretched,map_scaleRoots _ _ _ (by rw [fZ_monic.leadingCoeff,map_one]; exact one_ne_zero),
      show fZ.map rat=f from fZ_rat,map_pow,map_ofNat]
  exact shift_aux f N f_deg

theorem shift_lift {N:ℕ} {E:ℤ[X]} (h:∀ i, (2:ℤ)^((2*N)*i) ∣ E.coeff i) :
    ∃ e:ℤ[X], shift N (E.map rat) = e.map rat ∧
      ∀ i, E.coeff i=(2:ℤ)^((2*N)*i) * e.coeff i := by
  choose t ht using h
  let e := E.sum (fun i _ => monomial i (t i))
  have he (i:ℕ) : e.coeff i=t i := by
    unfold e
    rw [coeff_sum]
    simp only [coeff_monomial,Finsupp.single_apply,Polynomial.sum_def]
    by_cases hi : i∈E.support
    · simp [hi]
    · have hn : t i=0 := (mul_eq_zero.mp ((ht i).symm.trans (notMem_support_iff.mp hi))).resolve_left
        (by positivity)
      simp [hi,hn]
  refine ⟨e,?_,fun i => by rw [he];exact ht i⟩
  ext i
  rw [shift,coe_compRingHom_apply,comp_C_mul_X_coeff,coeff_map,coeff_map,he,ht,
    map_mul,map_pow,map_ofNat,pow_mul,inv_pow,mul_right_comm,mul_inv_cancel₀ (by positivity),
    one_mul]

theorem shift_gu {N:ℕ} {G g:ℤ[X]}
    (h:∀ i, G.coeff i=(2:ℤ)^((2*N)*i)*g.coeff i)
    (h1:∃ u:ℤ, Odd u ∧ G.coeff 1=2^(2*N)*u)
    (h2:∀ i, 2≤ i → (2:ℤ)^((2*N)*i+1) ∣ G.coeff i) :
    ∃ c:ZMod 2, g.map two = C c+X := by
  obtain ⟨u,hu,he⟩ := h1
  rw [h 1,Nat.mul_one] at he
  have hq : g.coeff 1=u := mul_left_cancel₀ (by positivity) he
  refine ⟨two (g.coeff 0),?_⟩
  ext i
  rw [coeff_map,coeff_add,coeff_C,coeff_X]
  rcases i with _|_|i
  · simp
  · simp [hq, odd_coe hu]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),zero_add]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
    have hi := h2 (i+2) (by omega)
    rw [pow_succ,h] at hi
    exact (mul_dvd_mul_iff_left (by positivity)).mp hi
end F519Half
end
end
