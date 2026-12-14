import Conjectures.Goldbach.FctCube9.Cube9Assembly
import Mathlib.Tactic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic

namespace FctCube9.Mordell

theorem square_of_product {A B Z : ℤ} (hc : IsCoprime A B)
    (hA : 0 ≤ A) (he : A*B=Z^2) : ∃ u : ℤ, 0 ≤ u ∧ A=u^2 := by
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  have hu' : A = u^2 := by
    rcases Int.associated_iff.mp hu.symm with e|e
    · exact e
    · nlinarith [sq_nonneg u]
  exact ⟨|u|,abs_nonneg _,by rw [sq_abs,hu']⟩

theorem power_of_product {A B Z : ℤ} (k : ℕ) (hc : IsCoprime A B)
    (hA : 0 ≤ A) (he : A*B=Z^(2*k)) : ∃ u : ℤ, 0 ≤ u ∧ A=u^(2*k) := by
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  have hu' : A = u^(2*k) := by
    rcases Int.associated_iff.mp hu.symm with e|e
    · exact e
    · have hh : 0 ≤ u^(2*k) := by rw [mul_comm, pow_mul]; positivity
      omega
  exact ⟨|u|,abs_nonneg _,by rw [hu', pow_mul, pow_mul, sq_abs]⟩

theorem split_weight_left {A B p Z : ℤ} {k : ℕ} (hk : 0<k)
    (hc : IsCoprime A B) (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0<p)
    (he : A*B=p*Z^(2*k)) (hd : p ∣ B) :
    ∃ s t : ℤ, IsCoprime s t ∧ 0 ≤ s ∧ 0 ≤ t ∧ A=s^(2*k) ∧ B=p*t^(2*k) := by
  obtain ⟨C,rfl⟩ := hd
  have c0 : 0 ≤ C := nonneg_of_mul_nonneg_right hb hp
  have cc : IsCoprime A C := hc.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have h : A*C = Z^(2*k) := by
    apply mul_left_cancel₀ hp.ne'
    convert he using 1; ring
  obtain ⟨s,hs,rfl⟩ := power_of_product k cc ha h
  obtain ⟨t,ht,rfl⟩ := power_of_product k cc.symm c0 ((mul_comm _ _).trans h)
  exact ⟨s,t,(IsCoprime.pow_left_iff (by omega : 0<2*k)).mp
    ((IsCoprime.pow_right_iff (by omega : 0<2*k)).mp cc),hs,ht,rfl,rfl⟩

theorem split_weight {A B p Z : ℤ} {k : ℕ} (hk : 0<k)
    (hc : IsCoprime A B) (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0<p)
    (hp' : Prime p) (he : A*B=p*Z^(2*k)) :
    ∃ s t : ℤ, IsCoprime s t ∧ 0 ≤ s ∧ 0 ≤ t ∧
      ((A=s^(2*k) ∧ B=p*t^(2*k)) ∨ (B=s^(2*k) ∧ A=p*t^(2*k))) := by
  rcases hp'.dvd_or_dvd (show p ∣ A*B from ⟨_,he⟩) with h|h
  · obtain ⟨s,t,c,l,m,n,o⟩ := split_weight_left hk hc.symm hb ha hp ((mul_comm B A).trans he) h
    exact ⟨s,t,c,l,m,.inr ⟨n,o⟩⟩
  · obtain ⟨s,t,c,l,m,n,o⟩ := split_weight_left hk hc ha hb hp he h
    exact ⟨s,t,c,l,m,.inl ⟨n,o⟩⟩

theorem cop_sum_mul {x v : ℤ} (h : IsCoprime x v) : IsCoprime (x+v) (x*v) := by
  have hx : IsCoprime (x+v) x := by simpa [add_comm] using h.symm.add_mul_right_left 1
  have hv : IsCoprime (x+v) v := by simpa using h.add_mul_right_left 1
  exact hx.mul_right hv

theorem no_common {x v p : ℤ} (h : IsCoprime x v) (hp : Prime p)
    (hx : p ∣ x) (hv : p ∣ v) : False :=
  hp.not_isUnit ((h.of_isCoprime_of_dvd_left hx).isUnit_of_dvd hv)

theorem no_sum_diff {x v p : ℤ} (h : IsCoprime x v) (hp : Prime p)
    (h2 : ¬ p ∣ 2) (hs : p ∣ x+v) (hd : p ∣ x-v) : False := by
  have hx : p ∣ 2*x := by convert dvd_add hs hd using 1; ring
  have hv : p ∣ 2*v := by convert dvd_sub hs hd using 1; ring
  exact no_common h hp ((hp.dvd_or_dvd hx).resolve_left h2)
    ((hp.dvd_or_dvd hv).resolve_left h2)

theorem cancel2 {p X : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (h : p ∣ 2*X) : p ∣ X :=
  (hp.dvd_or_dvd h).resolve_left h2

theorem not_dvd_two {p n : ℤ} (hp : Prime p) (hpn : p ∣ n) (hn : n % 2 ≠ 0) : ¬p ∣ 2 := by
  intro he
  have hd : (2:ℤ) ∣ n := (hp.irreducible.dvd_symm Int.prime_two.irreducible he).trans hpn
  exact hn (Int.emod_eq_zero_of_dvd hd)

theorem case_split {x v z : ℤ} (hc : IsCoprime x v) (hz : z ≠ 0)
    (he : x^3+v^3=z^2) :
    (∃ a b : ℤ, 0 < b ∧ x+v=3*a^2 ∧ 4*b^2=3*a^4+(x-v)^2) ∨
    (∃ a b : ℤ, 0 < b ∧ ¬ (3:ℤ) ∣ x+v ∧ x+v=a^2 ∧ 4*b^2=a^4+3*(x-v)^2) := by
  let B := x^2-x*v+v^2
  have e : (x+v)*B=z^2 := by dsimp [B]; linear_combination he
  have e0 : 0 < (x+v)*B := e ▸ sq_pos_of_ne_zero hz
  have be : 4*B=(x+v)^2+3*(x-v)^2 := by dsimp [B]; ring
  have b0 : 0 < B := by
    have : 0 ≤ B := by nlinarith [sq_nonneg (x+v),sq_nonneg (x-v)]
    exact lt_of_le_of_ne this (fun h => by rw [←h,mul_zero] at e0; omega)
  have a0 : 0 < x+v := pos_of_mul_pos_left e0 b0.le
  have H := cop_sum_mul hc
  by_cases ht : (3:ℤ) ∣ x+v
  · left
    obtain ⟨u,hu⟩ := ht
    let w := 3*u^2-x*v
    have hw : B = 3*w := by dsimp [B,w]; linear_combination (x+v+3*u)*hu
    have hco : IsCoprime u w := by
      have hh := H.of_isCoprime_of_dvd_left (show u ∣ x+v by rw [hu]; exact dvd_mul_left _ _)
      convert hh.neg_right.add_mul_left_right (3*u) using 1
      dsimp [w]; ring
    have hdz : (3:ℤ) ∣ z := Int.prime_three.dvd_of_dvd_pow
      (show (3:ℤ) ∣ z^2 by rw [←e,hu]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨t,rfl⟩ := hdz
    have he' : u*w=t^2 := by rw [hu,hw] at e; nlinarith
    obtain ⟨a,_,ha⟩ := square_of_product hco (by omega) he'
    obtain ⟨b,hb,hb'⟩ := square_of_product hco.symm (by omega) ((mul_comm _ _).trans he')
    have bpos : 0<b := by
      by_contra! hn
      have h : b=0 := by omega
      rw [h] at hb'
      norm_num at hb'
      omega
    refine ⟨a,b,bpos,by omega,?_⟩
    rw [hu,ha,hw,hb'] at be
    nlinarith
  · right
    have h3 := (Int.prime_three.coprime_iff_not_dvd.mpr ht).symm
    have hco : IsCoprime (x+v) B := by
      convert (h3.mul_right H).neg_right.add_mul_left_right (x+v) using 1
      dsimp [B]; ring
    obtain ⟨a,_,ha⟩ := square_of_product hco a0.le e
    obtain ⟨b,hb,hb'⟩ := square_of_product hco.symm b0.le ((mul_comm _ _).trans e)
    have bpos : 0<b := by
      by_contra! hn
      have h : b=0 := by omega
      rw [h] at hb'
      norm_num at hb'
      omega
    refine ⟨a,b,bpos,ht,ha,?_⟩
    rw [ha,hb'] at be
    nlinarith

theorem sq_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [pow_two,Int.mul_emod]
  have H : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases H with h|h <;> rw [h] <;> decide

theorem fourth_mod_two (a : ℤ) : a^4 % 2 = a % 2 := by
  rw [show a^4 = (a^2)^2 by ring, sq_mod_two, sq_mod_two]


theorem ab_split {x v a b : ℤ} (hc : IsCoprime x v)
    (ha : x+v=3*a^2) (hb : 4*b^2=3*a^4+(x-v)^2) :
    ∃ U V c h : ℤ, U * V = 3*c^4 ∧
      h^2 * (x+v) = 12*c^2 ∧ h^2 * (x-v) = 2*(U-V) ∧
      h^2*b=U+V ∧
      ((h=1 ∧ (U+V) % 2 = 1) ∨ (h=2 ∧ U % 2=1 ∧ V % 2=1)) := by
  by_cases ha2 : (2:ℤ) ∣ a
  · obtain ⟨c,rfl⟩ := ha2
    have hac : x+v=12*c^2 := by linear_combination ha
    have hx : ¬ (2:ℤ) ∣ x := by
      intro h
      have hv : (2:ℤ) ∣ v := by omega
      exact no_common hc Int.prime_two h hv
    have hd : (2:ℤ) ∣ x-v := by omega
    obtain ⟨d,hd⟩ := hd
    have hd' : d % 2=1 := by omega
    have hb' : b^2 = 12*c^4 + d^2 := by rw [hd] at hb; nlinarith
    have hbo : b % 2=1 := by
      have h1 := sq_mod_two b
      have h2 := sq_mod_two d
      omega
    obtain ⟨U,hU⟩ := (show (2:ℤ) ∣ b+d by omega)
    obtain ⟨V,hV⟩ := (show (2:ℤ) ∣ b-d by omega)
    refine ⟨U,V,c,1,?_,?_,?_,?_,.inl ⟨rfl,?_⟩⟩
    · have he : (2*U)*(2*V) = 12*c^4 := by rw [←hU,←hV]; nlinarith
      nlinarith
    · simpa using hac
    · norm_num; omega
    · norm_num; omega
    · omega
  · have h := sq_mod_two a
    refine ⟨2*b+(x-v),2*b-(x-v),a,2,?_,?_,?_,?_,.inr ⟨rfl,by omega,by omega⟩⟩
    · linear_combination hb
    · linear_combination 4*ha
    · ring
    · ring

theorem ab_coprime {x v U V c h : ℤ} (hc : IsCoprime x v)
    (he : U*V=3*c^4) (hs : h^2*(x+v)=12*c^2)
    (hd : h^2*(x-v)=2*(U-V))
    (hp : (h=1 ∧ (U+V) % 2 = 1) ∨ (h=2 ∧ U % 2=1 ∧ V % 2=1)) :
    IsCoprime U V := by
  apply isCoprime_of_irreducible_dvd (by omega)
  intro p hpr hu hv
  have p0 := hpr.prime
  have p2 : ¬p ∣ 2 := by
    rcases hp with ⟨_,h⟩|⟨_,h,_⟩
    · exact not_dvd_two p0 (dvd_add hu hv) (by omega)
    · exact not_dvd_two p0 hu (by omega)
  have ph : ¬p ∣ h^2 := by
    intro H
    have h' := p0.dvd_of_dvd_pow H
    rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact p0.not_isUnit (isUnit_of_dvd_one h')
    · exact p2 h'
  have hv₁ : p ∣ h^2*(x+v) := by
    apply p0.dvd_of_dvd_pow (n:=2)
    rw [hs, show (12*c^2)^2=48*(U*V) by rw [he]; ring]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu _) _
  have hv₂ : p ∣ h^2*(x-v) := by
    rw [hd]; exact dvd_mul_of_dvd_right (dvd_sub hu hv) _
  exact no_sum_diff hc p0 p2 ((p0.dvd_or_dvd hv₁).resolve_left ph)
    ((p0.dvd_or_dvd hv₂).resolve_left ph)

theorem parts_nonneg {U V : ℤ} (h : 0 ≤ U*V) (hs : 0 < U+V) :
    0 ≤ U ∧ 0 ≤ V := by
  constructor
  · by_contra! hn
    exact (mul_neg_of_neg_of_pos hn (show 0<V by omega)).not_ge h
  · by_contra! hn
    exact (mul_neg_of_pos_of_neg (show 0<U by omega) hn).not_ge h

def A (s t : ℤ) := s^4+6*s^2*t^2-3*t^4
def B (s t : ℤ) := -s^4+6*s^2*t^2+3*t^4
def C (s t : ℤ) := s*(s^3+8*t^3)
def D (s t : ℤ) := 4*t*(t^3-s^3)

def ShapeAB (x v : ℤ) : Prop :=
  ∃ s t h : ℤ, IsCoprime s t ∧
    ((h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ s % 2=1 ∧ t % 2=1)) ∧
    ((h^2*x=A s t ∧ h^2*v=B s t) ∨ (h^2*v=A s t ∧ h^2*x=B s t))

def ShapeCD (x v : ℤ) : Prop :=
  ∃ s t : ℤ, IsCoprime s t ∧ s % 2=1 ∧
    ((x=C s t ∧ v=D s t) ∨ (v=C s t ∧ x=D s t))

theorem ab_case {x v a b : ℤ} (hc : IsCoprime x v) (b0 : 0<b)
    (ha : x+v=3*a^2) (hb : 4*b^2=3*a^4+(x-v)^2) : ShapeAB x v := by
  obtain ⟨U,V,c,h,he,hs,hd,hs',hp⟩ := ab_split hc ha hb
  have hco := ab_coprime hc he hs hd hp
  obtain ⟨hu,hv⟩ := parts_nonneg (by rw [he]; positivity : 0 ≤ U*V)
    (by rw [←hs']; have hn : 0 < h := by omega
        positivity)
  obtain ⟨s,t,hst,h₀,h₁,e⟩ := split_weight (k:=2) (by decide) hco hu hv
    (by decide : (0:ℤ)<3) Int.prime_three he
  change (U=s^4 ∧ V=3*t^4) ∨ (V=s^4 ∧ U=3*t^4) at e
  have hc2 : c^2=s^2*t^2 := by
    have e4 : (c^2)^2 = (s^2*t^2)^2 := by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp e4
  rw [hc2] at hs
  refine ⟨s,t,h,hst,?_,?_⟩
  · have h₂ := fourth_mod_two s
    have h₃ := fourth_mod_two t
    omega
  · unfold A B
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith

theorem modsq8 (n : ℤ) :
    (n % 2 = 1 ∧ n^2 % 8 = 1) ∨ (n % 2 = 0 ∧ (n^2 % 8 = 0 ∨ n^2 % 8 = 4)) := by
  rw [show n % 2 = (n % 8) % 2 by omega, pow_two,Int.mul_emod]
  have h : 0 ≤ n % 8 := by omega
  have j : n % 8 < 8 := by omega
  generalize n % 8 = a at *
  interval_cases a <;> decide

theorem modsq3 (n : ℤ) :
    (n % 3 = 0 ∧ n^2 % 3 = 0) ∨ (n % 3 ≠ 0 ∧ n^2 % 3 = 1) := by
  rw [pow_two,Int.mul_emod]
  have h : 0 ≤ n % 3 := by omega
  have j : n % 3 < 3 := by omega
  generalize n % 3 = a at *
  interval_cases a <;> decide

theorem cd_odd {x v a b : ℤ} (hc : IsCoprime x v)
    (ha : x+v=a^2) (hb : 4*b^2=a^4+3*(x-v)^2) : a % 2=1 := by
  by_contra h
  obtain ⟨c,rfl⟩ := (show (2:ℤ) ∣ a by omega)
  have hac : x+v=4*c^2 := by linear_combination ha
  have hx : ¬ (2:ℤ) ∣ x := by
    intro q
    have hv : (2:ℤ) ∣ v := by omega
    exact no_common hc Int.prime_two q hv
  obtain ⟨d,hd⟩ := (show (2:ℤ) ∣ x-v by omega)
  have hd' : d % 2=1 := by omega
  have hb' : b^2 = 4*c^4 + 3*d^2 := by rw [hd] at hb; nlinarith
  have h1 := modsq8 b
  have h2 := modsq8 d
  omega

theorem cd_pq {x v a b : ℤ} (hc : IsCoprime x v) (b0 : 0<b)
    (ht : ¬ (3:ℤ) ∣ x+v)
    (ha : x+v=a^2) (hb : 4*b^2=a^4+3*(x-v)^2) :
    ∃ p q : ℤ, IsCoprime p q ∧ 0 ≤ q ∧ p % 2=1 ∧ q % 2=1 ∧
      p^2 + 2*a^2 = 3*q^2 ∧ (x-v)^2=(p*q)^2 := by
  have hodd := cd_odd hc ha hb
  have hao := sq_mod_two a
  let U := 2*b-(x+v)
  let V := 2*b+(x+v)
  have hU : U % 2=1 := by dsimp [U]; omega
  have hV : V % 2=1 := by dsimp [V]; omega
  have e : U*V=3*(x-v)^2 := by
    dsimp [U,V]
    linear_combination hb - (x+v+a^2)*ha
  have hco : IsCoprime U V := by
    apply isCoprime_of_irreducible_dvd (by omega)
    intro p hp hu hv
    have p0 := hp.prime
    have p2 := not_dvd_two p0 hu (by omega)
    have hpA : p ∣ x+v := by
      apply cancel2 p0 p2
      convert dvd_sub hv hu using 1; dsimp [U,V]; ring
    have h3 : ¬ p ∣ 3 := by
      intro hd
      exact ht ((hp.dvd_symm Int.prime_three.irreducible hd).trans hpA)
    have hpD : p ∣ x-v := by
      apply p0.dvd_of_dvd_pow (n:=2)
      apply Or.resolve_left _ h3
      apply p0.dvd_or_dvd
      rw [←e]; exact dvd_mul_of_dvd_left hu _
    exact no_sum_diff hc p0 p2 hpA hpD
  have hs : 0 < U+V := by dsimp [U,V]; omega
  obtain ⟨u0,v0⟩ := parts_nonneg (by rw [e]; positivity : 0 ≤ U*V) hs
  obtain ⟨p,q,cp,_,hq,f⟩ := split_weight (k:=1) (by decide) hco u0 v0
    (by decide : (0:ℤ)<3) Int.prime_three e
  change (U=p^2 ∧ V=3*q^2) ∨ (V=p^2 ∧ U=3*q^2) at f
  have hp2 := modsq8 p
  have hq2 := modsq8 q
  have ha2 := modsq8 a
  have hvu : V-U=2*a^2 := by dsimp [U,V]; omega
  rcases f with ⟨f,g⟩|⟨f,g⟩
  · refine ⟨p,q,cp,hq,by omega,by omega,by omega,?_⟩
    rw [f,g] at e
    nlinarith
  · omega

theorem conic_factor {p q a : ℤ} (cp : IsCoprime p q) (hq : 0 ≤ q)
    (hp2 : p % 2=1) (hq2 : q % 2=1) (ha2 : a % 2=1)
    (e : p^2+2*a^2=3*q^2) :
    ∃ U V N : ℤ, IsCoprime U V ∧ 0 ≤ U ∧ 0 ≤ V ∧
      U*V=2*N^2 ∧ p=U-V+4*N ∧ a^2=(U-V-2*N)^2 ∧ q=U+V := by
  obtain ⟨a',he,ha,ha'⟩ : ∃ a' : ℤ, (6:ℤ) ∣ p-a' ∧ a'^2=a^2 ∧ a' % 2=1 := by
    have h1 := modsq3 p
    have h2 := modsq3 a
    have h6 : ∀ t : ℤ, (2:ℤ) ∣ t → (3:ℤ) ∣ t → (6:ℤ) ∣ t := by
      rintro t ⟨s,hs⟩ ⟨u,hu⟩
      exact ⟨s-u,by omega⟩
    have h3 : (3:ℤ) ∣ p-a ∨ (3:ℤ) ∣ p- -a := by
      have ht : p % 3 = a % 3 ∨ p % 3+a % 3=3 := by omega
      rcases ht with h|h
      · exact .inl ⟨p/3-a/3,by omega⟩
      · exact .inr ⟨p/3+a/3+1,by omega⟩
    rcases h3 with h|h
    · exact ⟨a,h6 _ (by omega) h,rfl,ha2⟩
    · exact ⟨-a,h6 _ (by omega) h,by ring,by omega⟩
  obtain ⟨N,hN⟩ := he
  let M := a'+2*N
  have hm : p=M+4*N := by dsimp [M]; omega
  have hmm : a^2=(M-2*N)^2 := by dsimp [M]; simpa using ha.symm
  have eq : q^2=M^2+8*N^2 := by
    rw [hm,hmm] at e
    nlinarith
  obtain ⟨U,hU⟩ := (show (2:ℤ) ∣ q+M by omega)
  obtain ⟨V,hV⟩ := (show (2:ℤ) ∣ q-M by omega)
  have hM : M=U-V := by omega
  have hQ : q=U+V := by omega
  have he : U*V=2*N^2 := by
    rw [hM,hQ] at eq
    nlinarith
  have hco : IsCoprime U V := by
    apply isCoprime_of_irreducible_dvd (by omega)
    intro l hl hu hv
    have h0 := hl.prime
    have hq' : l ∣ q := hQ ▸ dvd_add hu hv
    have lh2 := not_dvd_two h0 hq' (by omega)
    have hN' : l ∣ N := by
      apply h0.dvd_of_dvd_pow (n:=2)
      apply cancel2 h0 lh2
      rw [←he]; exact dvd_mul_of_dvd_left hu _
    have hp' : l ∣ p := by
      rw [hm,hM]; exact dvd_add (dvd_sub hu hv) (dvd_mul_of_dvd_right hN' _)
    exact no_common cp h0 hp' hq'
  obtain ⟨u0,v0⟩ := parts_nonneg (by rw [he]; positivity : 0 ≤ U*V) (by omega)
  exact ⟨U,V,N,hco,u0,v0,he,by omega,by rwa [hM] at hmm,hQ⟩

theorem cd_reconstruct {x v s t N : ℤ} (hst : IsCoprime s t)
    (ho : s % 2 = 1) (he : s^2*(2*t^2)=2*N^2)
    (ha : x+v=(s^2-2*t^2-2*N)^2)
    (hd : (x-v)^2=((s^2-2*t^2+4*N)*(s^2+2*t^2))^2) :
    ShapeCD x v := by
  have hN : (s*t)^2=N^2 := by nlinarith
  obtain ⟨t',hc,ht,ht'⟩ : ∃ t' : ℤ, IsCoprime s t' ∧ t^2=t'^2 ∧ N=s*t' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN with h|h
    · exact ⟨t,hst,rfl,h.symm⟩
    · exact ⟨-t,hst.neg_right,by ring,by nlinarith⟩
  rw [ht,ht'] at ha hd
  refine ⟨s,t',hc,ho,?_⟩
  unfold C D
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h|h
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

theorem cd_case {x v a b : ℤ} (hc : IsCoprime x v) (b0 : 0<b)
    (ht : ¬ (3:ℤ) ∣ x+v)
    (ha : x+v=a^2) (hb : 4*b^2=a^4+3*(x-v)^2) : ShapeCD x v := by
  obtain ⟨p,q,cp,hq,hp2,hq2,e,hd⟩ := cd_pq hc b0 ht ha hb
  obtain ⟨U,V,N,hco,u0,v0,he,hp,ha',hq'⟩ :=
    conic_factor cp hq hp2 hq2 (cd_odd hc ha hb) e
  obtain ⟨s,t,hst,_,_,h⟩ := split_weight (k:=1) (by decide) hco u0 v0
    (by decide : (0:ℤ)<2) Int.prime_two he
  change (U=s^2 ∧ V=2*t^2) ∨ (V=s^2 ∧ U=2*t^2) at h
  have ho : s % 2=1 := by have h₂ := sq_mod_two s; omega
  rw [hp,hq'] at hd
  rw [ha'] at ha
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cd_reconstruct hst ho he ha hd
  · refine cd_reconstruct (N:=-N) hst ho ?_ ?_ ?_
    · convert he using 1 <;> ring
    · convert ha using 1; ring
    · convert hd using 1; ring

theorem parametrize {x v z : ℤ} (hc : IsCoprime x v) (hz : z ≠ 0)
    (he : x^3+v^3=z^2) : ShapeAB x v ∨ ShapeCD x v := by
  rcases case_split hc hz he with ⟨a,b,b0,ha,hb⟩|⟨a,b,b0,ht,ha,hb⟩
  · exact .inl (ab_case hc b0 ha hb)
  · exact .inr (cd_case hc b0 ht ha hb)

theorem parametrize_ninth {x y z : ℤ} (hc : IsCoprime x y) (hz : z ≠ 0)
    (he : x^3+y^9=z^2) : ShapeAB x (y^3) ∨ ShapeCD x (y^3) :=
  parametrize hc.pow_right hz (by rw [← pow_mul]; exact he)


theorem three_not_s {s t h x v : ℤ} (hc : IsCoprime x v)
    (hh : (h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ s % 2=1 ∧ t % 2=1))
    (a : h^2*x=A s t) (b : h^2*v=B s t) : ¬ (3:ℤ) ∣ s := by
  rintro ⟨w,rfl⟩
  have hn : ¬ (3:ℤ) ∣ h^2 := by
    intro H
    have he := Int.prime_three.dvd_of_dvd_pow H
    omega
  have h₁ : (3:ℤ) ∣ h^2*x := by
    rw [a]; unfold A; exact ⟨27*w^4+18*w^2*t^2-t^4,by ring⟩
  have h₂ : (3:ℤ) ∣ h^2*v := by
    rw [b]; unfold B; exact ⟨-27*w^4+18*w^2*t^2+t^4,by ring⟩
  exact no_common hc Int.prime_three ((Int.prime_three.dvd_or_dvd h₁).resolve_left hn)
    ((Int.prime_three.dvd_or_dvd h₂).resolve_left hn)


theorem proved_shapes : FctCube9.Shapes := by
  intro x v z _ _ hz hc _ _ he
  rcases parametrize hc hz he with h|h
  · left
    obtain ⟨s,t,k,hst,hh,⟨ha,hb⟩|⟨ha,hb⟩⟩ := h
    · exact ⟨s,t,k,hst,three_not_s hc hh ha hb,hh,Or.inr hb.symm⟩
    · exact ⟨s,t,k,hst,three_not_s hc.symm hh ha hb,hh,Or.inl ha.symm⟩
  · exact Or.inr h

end FctCube9.Mordell
