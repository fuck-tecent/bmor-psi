import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

section

open Polynomial

namespace Overnight.FqThreeQuartic

private lemma monic_two_show {K : Type*} [Field K] (f : K[X]) (hf : f.Monic)
    (hd : f.natDegree = 2) : f = X^2+C (f.coeff 1)*X+C (f.coeff 0) := by
  have hc : f.coeff 2 = 1 := hd ▸ hf.coeff_natDegree
  calc
    f = _ := f.as_sum_range_C_mul_X_pow
    _ = _ := by rw [hd]; simp [Finset.sum_range_succ,hc]; ring

private lemma square_discrim {K : Type*} [Field K] {B D x : K}
    (h : x^2+B*x+D=0) : IsSquare (B^2-4*D) := by
  exact ⟨2*x+B, by linear_combination -4*h⟩

/-- Sufficient criterion, in any field, for an even quartic to be irreducible. -/
theorem evenQuartic_irr {K : Type*} [Field K] {B D : K}
    (hD : ¬ IsSquare D) (hΔ : ¬ IsSquare (B^2-4*D)) :
    Irreducible (X^4+C B*X^2+C D : K[X]) := by
  let G : K[X] := X^4+C B*X^2+C D
  have hGm : G.Monic := by dsimp [G]; monicity!
  have hGd : G.natDegree = 4 := by dsimp [G]; compute_degree!
  have hno (x : K) : G.eval x ≠ 0 := by
    intro hz
    apply hΔ
    apply square_discrim (x := x^2)
    simpa [G,←pow_mul] using hz
  have no_one (u v : K[X]) (hu : u.Monic) (hu1 : u.natDegree = 1)
      (h : u*v=G) : False := by
    apply hno (-(u.coeff 0))
    rw [←h,eval_mul,hu.eq_X_add_C hu1]
    simp
  change Irreducible G
  rw [hGm.irreducible_iff_natDegree]
  refine ⟨fun h ↦ by simp [h] at hGd, ?_⟩
  intro u v hum hvm hm
  have hds : u.natDegree+v.natDegree=4 := by
    rw [←hum.natDegree_mul hvm,hm,hGd]
  by_cases hu0 : u.natDegree=0
  · exact Or.inl hu0
  by_cases hv0 : v.natDegree=0
  · exact Or.inr hv0
  by_cases hu1 : u.natDegree=1
  · exact (no_one u v hum hu1 hm).elim
  by_cases hv1 : v.natDegree=1
  · exact (no_one v u hvm hv1 ((mul_comm v u).trans hm)).elim
  have hu2 : u.natDegree=2 := by omega
  have hv2 : v.natDegree=2 := by omega
  let a := u.coeff 1; let b := u.coeff 0; let c := v.coeff 1; let d := v.coeff 0
  have hpoly : X^4 + C (a+c)*X^3 + C (b+d+a*c)*X^2 + C (a*d+c*b)*X + C (b*d) = G := by
    calc
      _ = (X^2+C a*X+C b)*(X^2+C c*X+C d) := by simp only [map_add,map_mul]; ring
      _ = _ := by rw [←monic_two_show u hum hu2,←monic_two_show v hvm hv2]; exact hm
  have h3 : a+c=0 := by simpa [G,Polynomial.coeff_X_pow,-map_add,-map_mul] using congrArg (fun p : K[X] ↦ p.coeff 3) hpoly
  have h2 : b+d+a*c=B := by simpa [G,Polynomial.coeff_X_pow,-map_add,-map_mul] using congrArg (fun p : K[X] ↦ p.coeff 2) hpoly
  have h1 : a*d+c*b=0 := by simpa [G,Polynomial.coeff_X_pow,-map_add,-map_mul] using congrArg (fun p : K[X] ↦ p.coeff 1) hpoly
  have h0 : b*d=D := by simpa [G,Polynomial.coeff_X_pow,-map_add,-map_mul] using congrArg (fun p : K[X] ↦ p.coeff 0) hpoly
  have hprod : a*(d-b)=0 := by linear_combination h1-b*h3
  rcases mul_eq_zero.mp hprod with ha | hab
  · have hc : c=0 := by simpa [ha] using h3
    have hsum : b+d=B := by simpa [ha,hc] using h2
    exact (hΔ ⟨b-d, by rw [←hsum,←h0]; ring⟩).elim
  · have e : d=b := sub_eq_zero.mp hab
    exact (hD ⟨b, by simpa [e] using h0.symm⟩).elim

private lemma nonsquare_times_sq {K : Type*} [Field K] {d u : K}
    (hd : ¬IsSquare d) (hu : u ≠ 0) : ¬ IsSquare (d*u^2) := by
  rintro ⟨v,hv⟩
  apply hd
  exact ⟨v/u, by field_simp; linear_combination hv⟩

/-- For each nonzero coefficient B there is an irreducible even quartic Y⁴+B Y²+C. -/
theorem evenQuartic_prescribed (q : ℕ) [Fact q.Prime] (hq : q ≠ 2)
    (B : ZMod q) (hB : B ≠ 0) : ∃ D : ZMod q, Irreducible (X^4 + C B*X^2 + C D : (ZMod q)[X]) := by
  have hc : ringChar (ZMod q) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hq
  have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero hc
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (F := ZMod q) hc
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ IsSquare.zero)
  obtain ⟨x,y,hxy⟩ := ZMod.sq_add_sq q (B^2/d)
  have he : d*(x^2+y^2)=B^2 := by rw [hxy]; field_simp
  have hnx : x ≠ 0 := by
    intro hx; rw [hx,zero_pow (by decide),zero_add] at he
    have hy : y≠0 := fun hy ↦ hB (sq_eq_zero_iff.mp (by simpa [hy] using he.symm))
    exact nonsquare_times_sq hd hy ⟨B, by simpa [pow_two] using he⟩
  have hny : y ≠ 0 := by
    intro hy; rw [hy,zero_pow (by decide),add_zero] at he
    exact nonsquare_times_sq hd hnx ⟨B, by simpa [pow_two] using he⟩
  refine ⟨d*(x/2)^2, evenQuartic_irr (nonsquare_times_sq hd (div_ne_zero hnx h2)) ?_⟩
  have he' : B^2-4*(d*(x/2)^2)=d*y^2 := by rw [←he]; field_simp; ring
  rw [he']; exact nonsquare_times_sq hd hny

private def pattern {K : Type*} [Field K] (a b c : K) : Prop :=
  ∃ v B x y : K, 4*v=a-1 ∧ B≠0 ∧ x≠y ∧
    (x^3+(b-6*v^2-B)*x^2+(c-4*v^3-2*v*B-1)*x =
     y^3+(b-6*v^2-B)*y^2+(c-4*v^3-2*v*B-1)*y)

private lemma pattern_three : ∀ a b c : ZMod 3, ∃ v B x y : ZMod 3, 4*v=a-1 ∧ B≠0 ∧ x≠y ∧
      (x^3+(b-6*v^2-B)*x^2+(c-4*v^3-2*v*B-1)*x =
       y^3+(b-6*v^2-B)*y^2+(c-4*v^3-2*v*B-1)*y) := by decide

private lemma quartic_pattern (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (a b c : ZMod q) :
    pattern a b c := by
  by_cases h3 : q=3
  · subst q
    exact pattern_three a b c
  have hp : q.Prime := Fact.out
  have hq4 : 4<q := by
    have h4 : q≠4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have := hp.two_le
    omega
  have h4n : (4 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<4) hd
    omega
  let v := (a-1)/4
  let U := b-6*v^2
  let V := c-4*v^3-1
  let L : (ZMod q)[X] := X*(X+C (2*v))*(X^2+C U*X+C V)
  have hd : L.natDegree=4 := by dsimp only [L]; compute_degree!
  have he := L.exists_eval_ne_zero_of_natDegree_lt_card (fun h ↦ by simp [h] at hd)
    (by simpa only [hd,Cardinal.mk_fintype,ZMod.card,Nat.cast_ofNat, Nat.ofNat_lt_cast] using hq4)
  obtain ⟨x,hx⟩ := he
  have hx0 : x ≠ 0 := by intro e; subst x; simp [L] at hx
  have hden : x + 2*v ≠ 0 := by intro e; simp [L,e] at hx
  have hnum : x^2+U*x+V ≠ 0 := by intro e; simp [L,e] at hx
  let B := (x^2+U*x+V)/(x+2*v)
  refine ⟨v,B,x,0,?_,div_ne_zero hnum hden,hx0,?_⟩
  · dsimp [v]; field_simp
  · have hbe : B*(x+2*v)=x^2+U*x+V := div_mul_cancel₀ _ hden
    simp only [zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    dsimp only [U,V] at hbe
    linear_combination -x*hbe

/-- Complete frozen conclusion for every monic quartic over every odd prime field. -/
theorem zmod_degree_four (q : ℕ) [Fact q.Prime] (f : Polynomial (ZMod q))
    (hq : q ≠ 2) (hf : f.Monic) (hdeg : f.natDegree = 4) :
    ∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f = g + h + k := by
  let a := f.coeff 3; let b := f.coeff 2; let c := f.coeff 1; let d := f.coeff 0
  have hc4 : f.coeff 4=1 := hdeg ▸ hf.coeff_natDegree
  have hf0 : f = X^4+C a*X^3+C b*X^2+C c*X+C d := by
    calc
      f = _ := f.as_sum_range_C_mul_X_pow
      _ = _ := by rw [hdeg]; simp [Finset.sum_range_succ,hc4,a,b,c,d]; ring
  obtain ⟨v,B,x,y,hv,hB,hxy,he⟩ := quartic_pattern q hq a b c
  obtain ⟨D,hD⟩ := evenQuartic_prescribed q hq B hB
  let g0 : (ZMod q)[X] := X^4+C B*X^2+C D
  let g := taylor v g0
  have ig : Irreducible g := (MulEquiv.irreducible_iff (f := (taylorEquiv v).toRingEquiv.toMulEquiv)).mpr hD
  have mg : g.Monic := by
    change (taylor v g0).leadingCoeff=1
    rw [leadingCoeff_taylor]
    change g0.Monic
    dsimp [g0]; monicity!
  let U := b-6*v^2-B
  let V := c-4*v^3-2*v*B-1
  let F : ZMod q → ZMod q := fun r ↦ r^3+U*r^2+V*r
  have hni : ¬ Function.Injective F := fun hi ↦ hxy (hi he)
  have hns : ¬ Function.Surjective F := fun hy ↦ hni (Finite.injective_iff_surjective.mpr hy)
  obtain ⟨k,hk⟩ : ∃ k, ∀ r, F r ≠ k := by simpa [Function.Surjective] using hns
  let H : (ZMod q)[X] := X^3+C U*X^2+C V*X-C k
  have im : Irreducible H := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hdd : H.natDegree=3 := by dsimp [H]; compute_degree!
      rw [hdd]; decide
    · intro r hr; apply hk r
      apply sub_eq_zero.mp
      simpa [F,H,IsRoot] using hr
  have hm : H.Monic := by dsimp [H]; monicity!
  let W := d-v^4-B*v^2-D+k
  refine ⟨g,H,X+C W,mg,hm,monic_X_add_C _,ig,im,irreducible_of_degree_eq_one (degree_X_add_C _),?_⟩
  have ha : a=4*v+1 := by linear_combination -hv
  rw [hf0]
  dsimp only [g,g0,H,U,V,W]
  rw [taylor_apply]; simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp,ha,map_add,map_sub,
    map_mul,map_ofNat,map_pow,map_one]
  ring

end Overnight.FqThreeQuartic

end

section

open Polynomial

namespace Overnight.FqThree

/-- The finite-set pigeonhole principle used below. -/
private lemma missing_val {K : Type*} [Finite K] (F : K → K)
    (h : ¬ Function.Injective F) : ∃ c : K, ∀ x, F x ≠ c := by
  have hn : ¬ Function.Surjective F := fun h' ↦ h (Finite.injective_iff_surjective.mpr h')
  simpa [Function.Surjective] using hn

/-- Arbitrary coefficient of X in a monic irreducible quadratic, in odd characteristic. -/
theorem quadratic_prescribed {K : Type*} [Field K] [Finite K] (hp : ringChar K ≠ 2)
    (A : K) : ∃ b : K, Irreducible (X^2+C A*X-C b : K[X]) := by
  have hn : ¬ Function.Injective (fun x : K ↦ x^2 + A*x) := by
    intro hi
    by_cases hA : A = 0
    · subst A
      exact (Ring.neg_one_ne_one_of_char_ne_two hp) (hi (a₁ := -1) (a₂ := 1) (by ring))
    · have h0 : -A = (0 : K) := hi (by ring)
      exact hA (neg_eq_zero.mp h0)
  obtain ⟨b, hb⟩ := missing_val _ hn
  refine ⟨b, irreducible_of_degree_le_three_of_not_isRoot ?_ ?_⟩
  · have hd : (X^2+C A*X-C b : K[X]).natDegree = 2 := by compute_degree!
    rw [hd]; decide
  · intro x hx
    apply hb x
    apply sub_eq_zero.mp
    simpa [IsRoot] using hx

/-- Arbitrary coefficient of X² in a monic irreducible cubic; works in characteristic 3 too. -/
theorem cubic_prescribed {K : Type*} [Field K] [Finite K] (A : K) :
    ∃ b : K, Irreducible (X^3+C A*X^2-C (1+A)*X-C b : K[X]) := by
  have hn : ¬ Function.Injective (fun x : K ↦ x^3 + A*x^2 - (1+A)*x) := by
    intro hi
    exact zero_ne_one (hi (a₁ := 0) (a₂ := 1) (by ring))
  obtain ⟨b, hb⟩ := missing_val _ hn
  refine ⟨b, irreducible_of_degree_le_three_of_not_isRoot ?_ ?_⟩
  · have hd : (X^3+C A*X^2-C (1+A)*X-C b : K[X]).natDegree = 3 := by compute_degree!
    rw [hd]; decide
  · intro x hx
    apply hb x
    apply sub_eq_zero.mp
    simpa [IsRoot] using hx

private lemma binary_quad {K : Type*} [Field K] [Finite K] (hp : ringChar K ≠ 2) (a b : K) :
    ∃ g h : K[X], g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
      X^2+C a*X+C b = g+h := by
  obtain ⟨c, hc⟩ := quadratic_prescribed hp (a-1)
  refine ⟨X^2+C (a-1)*X-C c, X+C (b+c), ?_, monic_X_add_C _, hc,
    irreducible_of_degree_eq_one (degree_X_add_C _), ?_⟩
  · monicity!
  · simp only [map_sub,map_one,map_add]; ring

theorem degree_two_three {K : Type*} [Field K] [Finite K] (hp : ringChar K ≠ 2)
    (f : K[X]) (hf : f.Monic) (hdeg : f.natDegree = 2 ∨ f.natDegree = 3) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f = g + h + k := by
  rcases hdeg with hd | hd
  · have hc : f.coeff 2 = 1 := hd ▸ hf.coeff_natDegree
    have e : f = X^2+C (f.coeff 1)*X+C (f.coeff 0) := by
      calc
        f = _ := f.as_sum_range_C_mul_X_pow
        _ = _ := by rw [hd]; simp [Finset.sum_range_succ,hc]; ring
    obtain ⟨u,v,hu,hv,iu,iv,hev⟩ := binary_quad hp (f.coeff 1 - 1) (f.coeff 0)
    refine ⟨u,v,X,hu,hv,monic_X,iu,iv,irreducible_X,?_⟩
    rw [←hev]
    calc
      f = _ := e
      _ = _ := by simp only [map_sub,map_one]; ring
  · have hc : f.coeff 3 = 1 := hd ▸ hf.coeff_natDegree
    have e : f = X^3+C (f.coeff 2)*X^2+C (f.coeff 1)*X+C (f.coeff 0) := by
      calc
        f = _ := f.as_sum_range_C_mul_X_pow
        _ = _ := by rw [hd]; simp [Finset.sum_range_succ,hc]; ring
    let A := f.coeff 2 - 1
    obtain ⟨b, ib⟩ := cubic_prescribed A
    obtain ⟨u,v,hu,hv,iu,iv,hev⟩ := binary_quad hp (f.coeff 1+(1+A)) (f.coeff 0+b)
    refine ⟨X^3+C A*X^2-C (1+A)*X-C b,u,v,?_,hu,hv,ib,iu,iv,?_⟩
    · monicity!
    · rw [add_assoc,←hev]
      calc
        f = _ := e
        _ = _ := by dsimp [A]; simp only [map_add,map_sub,map_one]; ring

/-- Frozen conclusion, with the degree bound restricted to 2 or 3. -/
theorem zmod_degree_two_three (q : ℕ) [Fact q.Prime] (f : Polynomial (ZMod q))
    (hq : q ≠ 2) (hf : f.Monic) (hlo : 2 ≤ f.natDegree) (hhi : f.natDegree ≤ 3) :
    ∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f = g + h + k := by
  apply degree_two_three (by simpa only [ZMod.ringChar_zmod_n] using hq) f hf
  omega

end Overnight.FqThree

end

section

namespace FqMonicThreeLow

theorem degree_two_to_four (q : ℕ) [Fact q.Prime] (f : Polynomial (ZMod q))
    (hq : q ≠ 2) (hf : f.Monic) (hlo : 2 ≤ f.natDegree) (hhi : f.natDegree ≤ 4) :
    ∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f = g + h + k := by
  by_cases hb : f.natDegree ≤ 3
  · exact Overnight.FqThree.zmod_degree_two_three q f hq hf hlo hb
  · exact Overnight.FqThreeQuartic.zmod_degree_four q f hq hf (by omega)

end FqMonicThreeLow

end
