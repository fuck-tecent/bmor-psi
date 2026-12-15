import Conjectures.Goldbach.Anon16Fermat5p19.Cluster037
import Mathlib.RingTheory.Polynomial.Content
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster046
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster043

section
namespace F519Half
open Polynomial
open scoped nonZeroDivisors

theorem lift_m {M : ℚ[X]} {mZ : ℤ[X]} (h : M^2 = mZ.map rat) :
    ∃ MZ : ℤ[X], MZ.map rat = M := by
  let P := IsLocalization.integerNormalization ℤ⁰ M
  obtain ⟨d, hd, hP⟩ := IsLocalization.integerNormalization_spec ℤ⁰ M
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hP
  have hP' : P.map rat = C (rat d) * M := hP
  have hsq : P^2 = C (d^2) * mZ := by
    apply Polynomial.map_injective rat (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ))
    rw [Polynomial.map_pow, Polynomial.map_mul, map_C, map_pow, hP', ← h, mul_pow]
    rw [map_pow]
  have hc : P.content^2 = d^2 * mZ.content := by
    have hh := congrArg Polynomial.content hsq
    simpa only [pow_two, Polynomial.content_mul, Polynomial.content_C, Int.normalize_of_nonneg (mul_self_nonneg d)] using hh
  have hdvd : d ∣ P.content := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp ⟨mZ.content,hc⟩
  obtain ⟨T, hT⟩ := dvd_content_iff_C_dvd.mp hdvd
  refine ⟨T,?_⟩
  have he := congrArg (Polynomial.map rat) hT
  rw [hP', Polynomial.map_mul, map_C] at he
  have hn : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hn' : C (rat d) ≠ 0 := by
    exact C_ne_zero.mpr (by change (d : ℚ) ≠ 0; exact_mod_cast hn)
  exact (mul_left_cancel₀ hn' he).symm

end F519Half
end

section
noncomputable section
namespace F519Half
open Polynomial

private theorem shift_dvd {N:ℕ} {p:ℚ[X]} (h:f ∣ p) :
    (stretched N).map rat ∣ shift N p := by
  have hh : shift N f ∣ shift N p := (shift N).map_dvd h
  rw [shift_f] at hh
  exact (dvd_mul_right _ _).trans hh

private theorem m_lift {R F:ℤ[X]} (hF:F.Monic) {m:ℚ[X]} (hd:m.natDegree≤1)
    (h:R.map rat=F.map rat*m^2) :
    ∃ M:ℤ[X], M.natDegree≤1 ∧ R=M^2*F := by
  have hq : m^2=(R /ₘ F).map rat := by
    rw [map_divByMonic rat hF,h,mul_divByMonic_cancel_left _ (hF.map rat)]
  obtain ⟨M,hM⟩ := lift_m hq
  have hi : Function.Injective rat := Int.cast_injective
  refine ⟨M,?_,?_⟩
  · rw [←natDegree_map_eq_of_injective hi,hM]
    exact hd
  · apply Polynomial.map_injective _ hi
    rw [h,Polynomial.map_mul,Polynomial.map_pow,hM,mul_comm]

private theorem p_lift {F e q:ℤ[X]} (hF:F.Monic) (hdF:F.natDegree=9)
    {p:ℚ[X]} (hd:p.natDegree≤6) (h:F.map rat ∣ p-e.map rat*q.map rat) :
    ∃ P:ℤ[X], P.map rat=p ∧ P.natDegree≤6 ∧ F ∣ P-e*q := by
  let P := (e*q)%ₘF
  have hP : P.map rat=p := by
    rw [show P=(e*q)%ₘF from rfl,map_modByMonic rat hF,Polynomial.map_mul,
      modByMonic_eq_of_dvd_sub (hF.map rat) (dvd_sub_comm.mp h)]
    apply (modByMonic_eq_self_iff (hF.map rat)).mpr
    apply degree_lt_degree
    rw [hF.natDegree_map,hdF]
    omega
  refine ⟨P,hP,?_,dvd_modByMonic_sub _ _⟩
  rw [←natDegree_map_eq_of_injective (show Function.Injective rat from Int.cast_injective),hP]
  exact hd

private theorem clear_shift {N:ℕ} {Q:ℚ[X]} (data:BaseData N Q)
    {q:ℤ[X]} {k:ℚ} (hkq:q.map rat=C k*shift N Q) {e g:ℤ[X]}
    (he:shift N (data.E.map rat)=e.map rat) (hg:shift N (data.G.map rat)=g.map rat) :
    ∃ P M:ℤ[X], P.natDegree≤6 ∧ M.natDegree≤1 ∧ stretched N ∣ P-e*q ∧
    P^2+C data.s*P*q-g*q^2=M^2*stretched N := by
  let p := C k*shift N data.p
  have hr : (stretched N).map rat ∣ p-e.map rat*q.map rat := by
    have hh := shift_dvd (N:=N) data.hr
    rw [map_sub,map_mul,he] at hh
    rw [hkq, show p-e.map rat * (C k*shift N Q) =
      C k*(shift N data.p-e.map rat*shift N Q) by unfold p;ring]
    exact dvd_mul_of_dvd_right hh _
  have hd : p.natDegree≤6 :=
    (natDegree_C_mul_le _ _).trans ((shift_deg _ _).trans_le data.hp)
  obtain ⟨P,hP,hdP,hpe⟩ := p_lift (stretched_monic _) (stretched_deg _) hd hr
  let m := C (lambda19 N)*(C k*shift N data.j)
  have hdm : m.natDegree≤1 :=
    (natDegree_C_mul_le _ _).trans
    ((natDegree_C_mul_le _ _).trans ((shift_deg _ _).trans_le data.hj))
  have hnorm : (P^2+C data.s*P*q-g*q^2).map rat=(stretched N).map rat*m^2 := by
    have hh := congrArg (shift N) data.hn
    simp only [map_sub,map_add,map_mul,map_pow,shift_C,shift_f,hg] at hh
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
      map_C,hP,hkq]
    unfold p m
    linear_combination (C k)^2*hh
  obtain ⟨M,hdM,hM⟩ := m_lift (stretched_monic _) hdm hnorm
  exact ⟨P,M,hdP,hdM,hpe,hM⟩

theorem step_shape {N:ℕ} {Q:ℚ[X]} (data:BaseData N Q)
    (hq:Q≠0) (hdq:Q.natDegree≤4) :
    (0<N → Shape N Q) ∧
    (N=0 → Q.natDegree=4 ∧ ∃ (k:ℚ) (q:ℤ[X]), C k*Q=q.map rat ∧ Odd (q.coeff 4) ∧
      (4:ℤ[X]) ∣ q-C (q.coeff 4)*lastQ) := by
  have hnq : shift N Q ≠ 0 := by
    intro hh
    apply hq
    rw [←shift_back N Q,hh,zero_comp]
  obtain ⟨k,q,hk,hq2,hkq,hd⟩ := clear hnq
  rw [shift_deg] at hd
  obtain ⟨e,he,_⟩ := shift_lift data.e
  obtain ⟨g,hg,hg'⟩ := shift_lift data.g
  have hE : stretched N ∣ e^2+C data.s*e-g := by
    apply (map_dvd_map rat (show Function.Injective rat from Int.cast_injective)
      (stretched_monic N)).mp
    have h := Polynomial.map_dvd rat data.he
    rw [show fZ.map rat=f from fZ_rat,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_pow,Polynomial.map_mul,map_C] at h
    have hh := shift_dvd (N:=N) h
    rw [map_sub,map_add,map_pow,map_mul,shift_C,he,hg] at hh
    simpa only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_mul,map_C] using hh
  obtain ⟨P,M,hP,hM,hr,h⟩ := clear_shift data hkq he hg
  have hs := last_or_step (N:=N) data.hs hP (hd.trans_le hdq) hM hq2
    (shift_gu hg' data.g1 data.g2) hE hr h
  constructor
  · intro hn
    obtain ⟨h0,h1⟩ := hs.1 hn
    exact ⟨k,q,hk,h0,h1,by rw [hkq,C_mul_comp,shift_back]⟩
  · intro hn
    obtain ⟨h4,hc⟩ := hs.2 hn
    rw [hn,shift_zero] at hkq
    have hl : 4≤q.natDegree := le_natDegree_of_ne_zero (by
      intro h0; rw [h0] at h4; simp at h4)
    exact ⟨by omega,k,q,hkq.symm,h4,hc⟩
end F519Half
end
end

section
noncomputable section
namespace F519Half
open Polynomial Fermat519 Fermat519.RealNine

theorem descend {m : ℕ} {A V : ℚ[X]}
    (hm : 1 ≤ m) (hA : A.Monic) (hd : A.natDegree ≤ 4)
    (hp : A ∣ f-V^2) (h : Shape m A) : False := by
  induction m using Nat.strong_induction_on generalizing A V with
  | ind m ih =>
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    have hlo := h.positive
    let w := (-1:ℚ[X])^A.natDegree * A
    have he : w = C ((-1:ℚ)^A.natDegree)*A := by simp [w]
    have hw : Shape (N+1) w := he ▸ h.scale (by positivity : (-1:ℚ)^A.natDegree ≠ 0)
    have hdw : w.natDegree = A.natDegree := by rw [he,natDegree_C_mul (by positivity)]
    have hs : IsSquare (AdjoinRoot.mk f w) := near_of_even even_input hm hA hlo hd hp h
    obtain ⟨P,Q,M,W,hq,hP,hQ,hM,hn,hV⟩ :=
      halve hA hlo hd (show A ∣ w from dvd_mul_left _ _) hdw hp hs
    obtain ⟨data⟩ := make_base hw (hdw.trans_le hd) hP hQ hM hn hs
    have hstep := step_shape data hq hQ
    let z := Q.leadingCoeff⁻¹
    have hz : z ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
    have hmQ : (C z * Q).Monic := by rw [mul_comm]; exact monic_mul_leadingCoeff_inv hq
    have hdQ : (C z * Q).natDegree ≤ 4 := (natDegree_C_mul_le _ _).trans hQ
    have hpQ : C z * Q ∣ f-W^2 := by
      obtain ⟨r,hr⟩ := hV
      refine ⟨C z⁻¹*r,?_⟩
      rw [hr,mul_mul_mul_comm,←map_mul,mul_inv_cancel₀ hz,map_one,one_mul]
    rcases Nat.eq_zero_or_pos N with hN|hN
    · obtain ⟨hdeg,k,q,hk,hu,ht⟩ := hstep.2 hN
      apply terminal_of_even even_input hmQ (by rw [natDegree_C_mul hz,hdeg]) hpQ (c:=k/z) _ hu ht
      rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ hz,hk]
    · exact ih N (Nat.lt_succ_self _) hN hmQ hdQ hpQ ((hstep.1 hN).scale hz)

theorem ramified : Fermat519.NoRamified := by
  apply Fermat519.from_D_integral
  intro u b v w hw
  obtain ⟨m,A,V,hm,hA,hd,hv,hshape⟩ := start hw
  exact descend hm hA hd hv hshape

theorem from_c (hC:Fermat519.C19Affine) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x*y*z ≠ 0 → x^5+y^5 ≠ z^19 :=
  Fermat519.from_C19_and_branch hC ramified

end F519Half
end
end
