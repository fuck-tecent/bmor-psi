import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.CubicDescent
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Mathlib.Tactic.LinearCombination
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TierBig

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace OAI.NumberTheory.Beal.QuarticCube.AP
open QuadraticAlgebra Eisenstein

set_option maxHeartbeats 900000 in
set_option maxRecDepth 100000 in
private lemma imcube (a : Eisenstein) :
    (a^3).im = 3*a.re*a.im*(a.re-a.im) := by
  simp [pow_succ];ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 100000 in
private lemma removeUnit {α b : Eisenstein} (h : Associated (b^3) α)
    (h₁ : 3 ∣ α.im) (h₂ : ¬ 3 ∣ α.re) : ∃ c : Eisenstein, α = c^3 := by
  obtain ⟨u,hu⟩ := h.symm
  have h : 3 ∣ (α * (u : Eisenstein)).im := by
    rw [hu, imcube]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  rcases unit_cases u.isUnit with e | e | e | e | e | e <;> rw [e] at h hu
  · exact ⟨b, by simpa using hu⟩
  · exact ⟨-b,by rw [(by decide : Odd 3).neg_pow, ← hu, mul_neg_one, neg_neg]⟩
  all_goals simp [sq] at h
  all_goals omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 100000 in
private lemma transformThree {x y z : ℤ} (hc : IsCoprime x y) (he : x^3+y^3=3*z^3) :
    ∃ r s t u : ℤ, r+s+t=0 ∧ IsCoprime r s ∧ IsCoprime r t ∧ IsCoprime s t ∧
        x+y = 9*(r*s*t) ∧ r*s*t=3*u^3 := by
  have h3 : 3 ∣ x+y := by have := cube3 x; have := cube3 y; omega
  obtain ⟨e,α,_,he2,hα,hcα,hc3⟩ := pair hc
  have hoc := pair_coprime hα hcα
  rw [he2.mpr h3,pow_one] at hα
  obtain ⟨hx,hy⟩ : x = α.re + α.im ∧ y = 2*α.im-α.re := by
    have hr := congrArg re hα
    have hi := congrArg im hα
    simp [sqrtm3,sq] at hr hi
    omega
  have h : 3*α.norm*(x+y) = x^3+y^3 := by rw [norm_def,hx,hy];ring
  have hp : α.norm*(x+y)=z^3 := by linarith only [he,h]
  obtain ⟨⟨n,hn⟩, w, hw⟩ := Int.eq_pow_of_mul_eq_pow_odd hcα (by decide) hp
  have hn' : α * star α = (n : Eisenstein) ^ 3 := by rw [← cast_norm,hn,Int.cast_pow]
  obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow' hoc hn'
  have w3 := cube3 w
  obtain ⟨u,hu⟩ : 3 ∣ w := by omega
  rw [hu,mul_pow] at hw
  have ai : 3 ∣ α.im := by omega
  have ar : ¬3 ∣ α.re := by
    intro bad
    rw [cop3] at hc3
    obtain ⟨a,ha⟩ := bad
    obtain ⟨d,hd⟩ := ai
    have hz : 3 ∣ α.norm := by
      rw [norm_def,ha,hd]
      exact ⟨3*(a^2-a*d+d^2),by ring⟩
    omega
  obtain ⟨c,ec⟩ := removeUnit hb ai ar
  rw [ec,star_pow,IsCoprime.pow_iff (by decide) (by decide)] at hoc
  have cop := coprime_coord hoc
  have ef : x+y=9*(c.re * -c.im * (c.im-c.re)) := by
    rw [hx,hy,ec,imcube];ring
  refine ⟨c.re,-c.im,c.im-c.re,u,by ring,cop.neg_right,?_,?_,ef,by omega⟩
  · simpa [sub_eq_add_neg] using cop.add_mul_left_right (-1)
  · simpa [sub_eq_add_neg,add_comm] using cop.symm.neg_right.neg_left.add_mul_left_right (-1)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 100000 in
private lemma solveThree {r s t x y u : ℤ} (sum : r+s+t=0)
    (rs : IsCoprime r s) (rt : IsCoprime r t) (st : IsCoprime s t)
    (e : x+y=9*(r*s*t)) (f : r*s*t=3*u^3) (nz : x+y ≠ 0) (ht : 3 ∣ t) :
    ∃ a b c : ℤ, IsCoprime a b ∧ a+b ≠ 0 ∧ a^3+b^3=3*c^3 ∧
      (a+b).natAbs < (x+y).natAbs := by
  obtain ⟨d,rfl⟩ := ht
  have h : r*s*d = u^3 := by linarith only [f]
  have hr := rt.of_mul_right_right
  have hs := st.of_mul_right_right
  obtain ⟨⟨w,hw⟩,c,hc⟩ := Int.eq_pow_of_mul_eq_pow_odd (hr.mul_left hs) (by decide) h
  obtain ⟨⟨a,ha⟩,b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd rs (by decide) hw
  rw [ha,hb,IsCoprime.pow_iff (by decide) (by decide)] at rs
  have nn : r*s*(3*d) ≠ 0 := by intro z; rw [z,mul_zero] at e;contradiction
  have dn : d ≠ 0 := by intro z; rw [z,mul_zero,mul_zero] at nn;contradiction
  have nab : a+b ≠ 0 := by
    intro e
    rw [show a = -b by omega,neg_pow] at ha
    norm_num at ha
    omega
  have eq : a^3+b^3=3*(-c)^3 := by rw [neg_pow];norm_num;omega
  have ba : a.natAbs ≤ (r*s*(3*d)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr nn) (Int.natAbs_dvd_natAbs.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by rw [ha]; exact dvd_pow_self a (by decide)) _) _))
  have bb : b.natAbs ≤ (r*s*(3*d)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr nn) (Int.natAbs_dvd_natAbs.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [hb]; exact dvd_pow_self b (by decide)) _) _))
  exact ⟨a,b,-c,rs,nab,eq,by omega⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 100000 in
theorem no_three_multiple {x y z : ℤ} (hc : IsCoprime x y)
    (nz : x+y ≠ 0) (he : x^3+y^3=3*z^3) : False := by
  suffices h : ∀ m : ℕ, ∀ a b c : ℤ, (a+b).natAbs=m → IsCoprime a b → a+b ≠ 0 →
      a^3+b^3=3*c^3 → False from h _ x y z rfl hc nz he
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b c hm co ne eq
    obtain ⟨r,s,t,u,sum,rs,rt,st,e,f⟩ := transformThree co eq
    have ex : ∃ i j k : ℤ, IsCoprime i j ∧ i+j ≠ 0 ∧ i^3+j^3=3*k^3 ∧
        (i+j).natAbs < (a+b).natAbs := by
      have pr : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three
      have hdiv : 3 ∣ r*s*t := by rw [f]; exact dvd_mul_right _ _
      rcases pr.dvd_or_dvd hdiv with h₁|h₁
      · rcases pr.dvd_or_dvd h₁ with hr|hs
        · rw [show r*s*t = s*t*r by ring] at e f
          exact solveThree (by omega) st rs.symm rt.symm e f ne hr
        · rw [show r*s*t = r*t*s by ring] at e f
          exact solveThree (by omega) rt rs st.symm e f ne hs
      · exact solveThree sum rs rt st e f ne h₁
    obtain ⟨i,j,k,c',n',e',l⟩ := ex
    exact ih _ (l.trans_eq hm) i j k rfl c' n' e'

end OAI.NumberTheory.Beal.QuarticCube.AP

end

section

noncomputable section
namespace Next672
open OAI.NumberTheory.Beal.QuarticCube.AP

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
lemma divide_power {g z m q : ℕ} (hg : 0 < g) (hz : 0 < z) (hp : m.Prime)
    (hq : 2 ≤ q) (h : g^q ∣ m*z^q) : g ∣ z := by
  rw [←Nat.factorization_le_iff_dvd hg.ne' hz.ne']
  intro p
  have a := (Nat.factorization_le_iff_dvd (pow_ne_zero q hg.ne')
    (Nat.mul_ne_zero hp.ne_zero (pow_ne_zero q hz.ne'))).mpr h p
  rw [Nat.factorization_pow,Nat.factorization_mul hp.ne_zero (pow_ne_zero q hz.ne'),
    hp.factorization,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,Finsupp.single_apply] at a
  by_contra! e
  have b := Nat.mul_le_mul_left q (show z.factorization p + 1 ≤ g.factorization p by omega)
  rw [Nat.mul_add,Nat.mul_one] at b
  split at a <;> omega

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
lemma primitive_reduction {m q : ℕ} (hp : m.Prime) (hq : 2 ≤ q)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : x^q+y^q=m*z^q) :
    ∃ a b c : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      a^q+b^q=m*c^q ∧ (x ≠ y → a ≠ b) ∧ (x+y ≠ 0 → a+b ≠ 0) := by
  let g := x.gcd y
  have gp : 0 < g := Int.gcd_pos_of_ne_zero_left y hx
  obtain ⟨a,ha⟩ : (g:ℤ) ∣ x := Int.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ : (g:ℤ) ∣ y := Int.gcd_dvd_right _ _
  have gd : (g:ℤ)^q ∣ (m:ℤ)*z^q := by
    rw [←he,ha,hb,mul_pow,mul_pow,←mul_add]
    exact dvd_mul_right _ _
  have ge := Int.natAbs_dvd_natAbs.mpr gd
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at ge
  obtain ⟨c,hc⟩ := Int.natCast_dvd.mpr (divide_power gp (Int.natAbs_pos.mpr hz) hp hq ge)
  have cop : IsCoprime a b := by
    have eg : g = x.natAbs.gcd y.natAbs := rfl
    rw [ha,hb,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left] at eg
    rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one]
    apply Nat.mul_left_cancel gp
    rw [←eg,Nat.mul_one]
  have eq : a^q+b^q=(m:ℤ)*c^q := by
    rw [ha,hb,hc,mul_pow,mul_pow,mul_pow,←mul_add,mul_left_comm (m:ℤ)] at he
    exact mul_left_cancel₀ (pow_ne_zero q (by exact_mod_cast gp.ne' : (g:ℤ)≠0)) he
  refine ⟨a,b,c,cop,?_,?_,?_,eq,?_,?_⟩
  · intro e;rw [e,mul_zero] at ha;contradiction
  · intro e;rw [e,mul_zero] at hb;contradiction
  · intro e;rw [e,mul_zero] at hc;contradiction
  · intro h e;apply h;rw [ha,hb,e]
  · intro h e;apply h;rw [ha,hb,←mul_add,e,mul_zero]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
def NoTriple (q : ℕ) : Prop :=
  ∀ x y z : ℤ, x≠0 → y≠0 → z≠0 → x^q ≠ y^q → x^q+y^q = 2*z^q → False

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem no_cube_ap : NoTriple 3 := by
  intro x y z hx hy hz hn he
  obtain ⟨a,b,c,co,_,_,_,eq,ne,nz⟩ :=
    primitive_reduction Nat.prime_two (by decide : 2 ≤ 3) hx hy hz (by norm_num;exact he)
  norm_num at eq
  apply no_three_cubes (ne (by intro h;apply hn;rw [h])) co (nz _) eq
  intro h
  rw [show x = -y by omega] at he
  have t : z^3 = 0 := by linarith only [he]
  exact pow_ne_zero 3 hz t

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem no_triple_cube {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (he : x^3+y^3=3*z^3) : False := by
  obtain ⟨a,b,c,co,_,_,_,eq,_,nz⟩ :=
    primitive_reduction Nat.prime_three (by decide : 2 ≤ 3) hx hy hz (by norm_num;exact he)
  norm_num at eq
  apply no_three_multiple co (nz _) eq
  intro h
  rw [show x = -y by omega] at he
  have t : z^3 = 0 := by linarith only [he]
  exact pow_ne_zero 3 hz t
end Next672
end

end
