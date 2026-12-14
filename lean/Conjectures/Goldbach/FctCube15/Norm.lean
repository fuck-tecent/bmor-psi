import Conjectures.Goldbach.FctCube9.MordellComplete
import Mathlib.NumberTheory.Pell

namespace FctCube15
open Zsqrtd FctCube9.Quad

private def eps : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)

private def Case (a b : ℤ) : Prop :=
  (a=1 ∧ b=0) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b= -1) ∨ (a=7 ∧ b=4) ∨ (a=7 ∧ b= -4)

private theorem fund : Pell.IsFundamental eps := by
  refine ⟨by decide, by decide, ?_⟩
  intro b hb
  change 2 ≤ b.x
  omega

private theorem small_cases {k : ℤ} (hk : -2 ≤ k) (hk' : k ≤ 2) :
    Case (eps^k).x (eps^k).y := by
  interval_cases k <;> unfold Case <;> decide +kernel

private theorem pell_mod_five (u : Pell.Solution₁ 3) :
    ∃ p q : Pell.Solution₁ 3, Case p.x p.y ∧ u=p*q^5 := by
  obtain ⟨n,hn⟩ := fund.eq_zpow_or_neg_zpow u
  let m := (n+2)/5
  let k := n - m*5
  have hk : Case (eps^k).x (eps^k).y := small_cases (by unfold k m; omega) (by unfold k m; omega)
  have split : eps ^ n = eps ^ k * (eps ^ m)^5 := by
    rw [← zpow_ofNat, ← zpow_mul, ← zpow_add]
    congr 1
    unfold k
    omega
  rcases hn with h|h
  · exact ⟨_, _, hk, h.trans split⟩
  · refine ⟨_, -(eps ^ m), hk, ?_⟩
    rw [h,split, (by decide : Odd (5:ℕ)).neg_pow,mul_neg]

private theorem pos_norm (u : R) (hu : IsUnit u) : u.norm=1 := by
  have h := Int.natAbs_eq_iff.mp (norm_eq_one_iff.mpr hu)
  norm_num at h
  refine h.resolve_right ?_
  rw [norm_def, mul_assoc 3, ← sq]
  intro he
  by_cases hz : u.re % 3 = 0
  · have hq : u.re^2 % 3 = 0 := by rw [sq,Int.mul_emod,hz]; decide
    omega
  · have := sq_mod3 _ hz
    omega

private theorem unit_mod_five (u : R) (hu : IsUnit u) :
    ∃ p q : R, Case p.re p.im ∧ u=p*q^5 := by
  let u' : Pell.Solution₁ 3 := ⟨u, norm_eq_one_iff_mem_unitary.mp (pos_norm u hu)⟩
  obtain ⟨p,q,hp,h⟩ := pell_mod_five u'
  refine ⟨(p : R), (q : R), hp, ?_⟩
  exact congrArg (fun r : Pell.Solution₁ 3 => (r : R)) h

private theorem fifth_of_norm {x : R} {Y : ℤ} (hn : x.norm = Y^5) (hp : IsCoprime x (star x)) :
    ∃ p z : R, Case p.re p.im ∧ x=p*z^5 ∧ Y=z.norm := by
  let : IsDomain R := domain
  let : IsPrincipalIdealRing R := principal
  have hc : x * star x = (Y:R)^5 := by rw [← norm_eq_mul_conj,hn,Int.cast_pow]
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hp hc
  obtain ⟨p,q,hp',he⟩ := unit_mod_five _ u.isUnit
  have heq : x=p*(d*q)^5 := by rw [← hu,he,mul_pow]; ring
  refine ⟨p,d*q,hp',heq,?_⟩
  have hpn : p.norm=1 := by
    rw [norm_def]
    rcases hp' with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
  apply (by decide : Odd (5:ℕ)).pow_injective
  change Y^5 = (d*q).norm^5
  rw [← hn,heq,norm_mul,hpn,one_mul]
  simp only [pow_succ,pow_zero,one_mul,norm_mul]

def G (v w : ℤ) := v^4+30*v^2*w^2+45*w^4

def H (v w : ℤ) := 5*v^4+30*v^2*w^2+9*w^4

private theorem coords (z : R) :
    (z^5).re = z.re*G z.re z.im ∧ (z^5).im = z.im*H z.re z.im := by
  have h := coordinates_cube z
  rw [show z^5=z^3*z*z by ring]
  simp only [re_mul,im_mul,h.1,h.2,G,H]
  constructor <;> ring

private theorem good_factors {x p z : R} (hz : x=p*z^5)
    (hc : IsCoprime x.re x.im) (hn : IsCoprime x.norm 12) :
    IsCoprime z.re z.im ∧ z.re % 2 ≠ z.im % 2 ∧ ¬(3:ℤ) ∣ z.re := by
  have hd : z ∣ x := by
    rw [hz]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (5:ℕ) ≠ 0)) _
  have h : IsCoprime z.norm 12 := hn.of_isCoprime_of_dvd_left (by
    rw [hz]
    simp only [pow_succ,pow_zero,one_mul,norm_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  refine ⟨isCoprime_of_dvd_isCoprime hc hd, ?_, ?_⟩
  · have nh : ¬(2:ℤ) ∣ z.norm := Int.prime_two.coprime_iff_not_dvd.mp
      (h.of_isCoprime_of_dvd_right (by decide : (2:ℤ) ∣ 12)).symm
    have no := norm_odd z
    omega
  · have nh : ¬(3:ℤ) ∣ z.norm := Int.prime_three.coprime_iff_not_dvd.mp
      (h.of_isCoprime_of_dvd_right (by decide : (3:ℤ) ∣ 12)).symm
    intro hv
    apply nh
    rw [norm_def]
    exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem norm_fifth (s t σ h Y : ℤ) (hst : IsCoprime s t)
    (hs : ¬(3:ℤ) ∣ s) (hσ : σ=1 ∨ σ= -1)
    (hh : (h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1))
    (hy : s^4+6*σ*s^2*t^2-3*t^4=h^2*Y^5) :
    ∃ v w a b : ℤ, IsCoprime v w ∧ v % 2 ≠ w % 2 ∧ ¬(3:ℤ) ∣ v ∧ Y=v^2-3*w^2 ∧
      ((a=1 ∧ b=0) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b= -1) ∨ (a=7 ∧ b=4) ∨ (a=7 ∧ b= -4)) ∧
      s^2+3*σ*t^2=h*(a*(v*G v w)+3*b*(w*H v w)) ∧ 2*t^2=h*(b*(v*G v w)+a*(w*H v w)) := by
  obtain ⟨x,hx,hi,hc,ho,h3⟩ := make_quad s t σ h hst (by omega) hσ (by omega)
  have he : x.norm=Y^5 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show h ≠ 0 by omega))
    rw [←hy,norm_def]
    have hs' := congrArg (fun a => a^2) hx
    have ht' := congrArg (fun a => a^2) hi
    rcases hσ with rfl|rfl <;> linear_combination hs' - 3*ht'
  have hn := norm_cop x ho h3
  obtain ⟨p,z,hp,hz,hnz⟩ := fifth_of_norm he (coprime_conj hc hn)
  obtain ⟨hc',ho',h3'⟩ := good_factors hz hc hn
  refine ⟨z.re,z.im,p.re,p.im,hc',ho',h3',?_,hp,?_,?_⟩
  · rw [hnz,norm_def]; ring
  · rw [←hx,hz,re_mul,(coords z).1,(coords z).2]
  · rw [←hi,hz,im_mul,(coords z).1,(coords z).2,add_comm]

end FctCube15
