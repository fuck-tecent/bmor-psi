import Conjectures.Goldbach.FctCube8.P15
import Conjectures.Goldbach.FctCube8.P09
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs

/- FctThreePlace -/
section Bundled_FctThreePlace

namespace FctCube8.Tower.Three
open QuadraticAlgebra K12
noncomputable section

def size12 (x : O12) := size6 x.norm
theorem size12_mul (x y : O12) : size12 (x*y) = size12 x * size12 y := by
  rw [size12,map_mul,size6_mul]; rfl

theorem size12_pos {x : O12} (hx : x ≠ 0) : 0 < size12 x := by
  apply size6_pos
  intro hn
  have he := QuadraticAlgebra.algebraMap_norm_eq_mul_star x
  rw [hn,map_zero] at he
  rcases mul_eq_zero.mp he.symm with h|h
  · contradiction
  · exact hx (by simpa using congrArg star h)

structure Place (R : Type) [Field R] where
  ρ : O12 →+* R
  π : O12
  e : O12
  hz : ρ π=0
  he : ρ e≠0
  hπ : size12 π ≠ 0
  hπ3 : 3 ∣ size12 π
  he3 : Nat.Coprime 3 (size12 e)
  div : ∀ x : O12, ρ x=0 → π ∣ e*x

namespace Place
variable {R : Type} [Field R] (v : Place R)

theorem pi_ne : v.π ≠ 0 := by
  intro h
  have h0 := v.hπ
  rw [h] at h0
  exact h0 (by decide +kernel)

theorem e_ne : v.e ≠ 0 := by intro h; exact v.he (by rw [h,map_zero])

theorem primitive (x : K12F) :
    ∃ M N : O12, N≠0 ∧ emb12 M=x*emb12 N ∧ ¬(v.ρ M=0 ∧ v.ρ N=0) := by
  have aux (n : ℕ) : ∀ a b : O12, b≠0 → emb12 a=x*emb12 b → ¬3^n ∣ size12 b →
      ∃ M N : O12, N≠0 ∧ emb12 M=x*emb12 N ∧ ¬(v.ρ M=0 ∧ v.ρ N=0) := by
    induction n with
    | zero =>
      intro a b _ _ hn
      exact (hn (by rw [pow_zero]; exact one_dvd _)).elim
    | succ n ih =>
      intro a b hb ha hn
      by_cases hz : v.ρ a=0 ∧ v.ρ b=0
      · obtain ⟨m,hm⟩ := v.div a hz.1
        obtain ⟨r,hr⟩ := v.div b hz.2
        have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ mul_ne_zero v.e_ne hb)
        refine ih m r hr0 ?_ ?_
        · have hp := (map_ne_zero_iff emb12 emb12_inj).mpr v.pi_ne
          apply mul_left_cancel₀ hp
          rw [←map_mul,←hm,map_mul,ha,mul_left_comm,←map_mul,hr,map_mul]; ring
        · intro ht
          apply hn
          have hdiv : 3^(n+1) ∣ size12 (v.π*r) := by
            rw [size12_mul,pow_succ']
            exact mul_dvd_mul v.hπ3 ht
          rw [←hr,size12_mul] at hdiv
          exact (v.he3.pow_left (n+1)).dvd_of_dvd_mul_left hdiv
      · exact ⟨a,b,hb,ha,hz⟩
  obtain ⟨a,b,hb,ha⟩ := emb12_frac x
  refine aux (size12 b) a b hb ha ?_
  intro hdiv
  have hh := Nat.le_of_dvd (size12_pos hb) hdiv
  have ht := Nat.lt_two_pow_self (n:= size12 b)
  exact ht.not_ge ((Nat.pow_le_pow_left (by decide : 2≤3) (size12 b)).trans hh)

theorem square_unit {d : O12} (hs : IsSquare (emb12 d)) :
    IsSquare (v.ρ d) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨M,N,_,hm,hp⟩ := v.primitive x
  have he : M^2=d*N^2 := by
    apply emb12_inj
    rw [map_pow,map_mul,map_pow,hm,hx]
    ring
  have hr := congrArg v.ρ he
  rw [map_pow,map_mul,map_pow] at hr
  have hn : v.ρ N ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hr
    exact hp ⟨sq_eq_zero_iff.mp hr,h⟩
  refine ⟨v.ρ M/v.ρ N,?_⟩
  rw [←sq,div_pow,hr,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

theorem odd_nonsquare {d : O12} (hd : v.ρ d≠0) :
    ¬ IsSquare (emb12 (v.π*d)) := by
  rintro ⟨x,hx⟩
  obtain ⟨M,N,_,hm,hp⟩ := v.primitive x
  have he : M^2=v.π*d*N^2 := by
    apply emb12_inj
    rw [map_pow,map_mul,map_pow,hm,hx]
    ring
  have hr := congrArg v.ρ he
  rw [map_pow,map_mul,map_mul,v.hz,zero_mul,zero_mul] at hr
  have hm0 := sq_eq_zero_iff.mp hr
  obtain ⟨m,h⟩ := v.div M hm0
  have he' : v.π*m^2=v.e^2*d*N^2 := by
    apply mul_left_cancel₀ v.pi_ne
    calc
      _ = (v.π*m)^2 := by ring
      _ = _ := by rw [←h,mul_pow,he]; ring
  have hr' := congrArg v.ρ he'
  rw [map_mul,v.hz,zero_mul,map_mul,map_mul,map_pow,map_pow] at hr'
  have hn := (mul_eq_zero.mp hr'.symm).resolve_left (mul_ne_zero (pow_ne_zero _ v.he) hd)
  exact hp ⟨hm0,sq_eq_zero_iff.mp hn⟩

end Place

theorem w_sq : w12^2=k d6 := by rw [sq]; apply QuadraticAlgebra.ext <;> simp [k,w12]
theorem re_im12 (x : O12) : x=k x.re+k x.im*w12 := by
  apply QuadraticAlgebra.ext <;> simp [k,w12]

def rp12 : O12 →+* ZMod 3 := qmap rp 0 (by rw [d6_eq,map_mul,rp_p,zero_mul];decide)
theorem rp12_apply (x : O12) : rp12 x=rp x.re := by
  change rp x.re+rp x.im*0=_
  ring
@[simp] theorem rp12_base (x : O6) : rp12 (k x)=rp x := rp12_apply _

theorem rp12_dvd (x : O12) (hx : rp12 x=0) : w12 ∣ k e6*x := by
  rw [rp12_apply] at hx
  obtain ⟨r,hr⟩ := rp_dvd hx
  refine ⟨k r*w12+k e6*k x.im,?_⟩
  calc
    _ = k e6*(k x.re+k x.im*w12) := by rw [←re_im12]
    _ = k r*(k d6)+w12*(k e6*k x.im) := by rw [hr,congrArg k d6_eq,map_mul,map_mul];ring
    _ = _ := by rw [←w_sq];ring

def placeP : Place (ZMod 3) where
  ρ := rp12
  π := w12
  e := k e6
  hz := by decide +kernel
  he := by decide +kernel
  hπ := by decide +kernel
  hπ3 := by decide +kernel
  he3 := by decide +kernel
  div := rp12_dvd

instance nonsquare_F3 : Fact (¬ IsSquare (-1:ZMod 3)) := by
  constructor
  rintro ⟨a,h⟩
  exact (by decide +kernel : ∀ a : ZMod 3, -1≠a*a) a h

abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0
def base9 : ZMod 3 →+* F9 := algebraMap _ _
def i9 : F9 := ⟨0,1⟩
def rq12 : O12 →+* F9 := qembed rq rq_d

@[simp] theorem rq12_base (x : O6) : rq12 (k x)=base9 (rq x) := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_zero rq

theorem rq12_dvd (x : O12) (hx : rq12 x=0) : k q6 ∣ 1*x := by
  have hr : rq x.re=0 := congrArg QuadraticAlgebra.re hx
  have hi : rq x.im=0 := congrArg QuadraticAlgebra.im hx
  obtain ⟨a,ha⟩ := rq_dvd hr
  obtain ⟨b,hb⟩ := rq_dvd hi
  refine ⟨k a+k b*w12,?_⟩
  rw [one_mul]
  calc
    _ = k x.re+k x.im*w12 := re_im12 x
    _ = _ := by rw [ha,hb,map_mul,map_mul]; ring

def placeQ : Place F9 where
  ρ := rq12
  π := k q6
  e := 1
  hz := by rw [rq12_base,rq_q,map_zero]
  he := by rw [map_one];exact one_ne_zero
  hπ := by decide +kernel
  hπ3 := by decide +kernel
  he3 := by decide +kernel
  div := rq12_dvd

end
end FctCube8.Tower.Three

end Bundled_FctThreePlace

/- FctThreeMasks -/
section Bundled_FctThreeMasks

namespace FctCube8.Tower.Three
open QuadraticAlgebra K12
noncomputable section

def wp12 := WP b12 t12 w12
def wpAux : O12 :=
  k (-4+2*b6+4*b6^2+(4-2*b6+2*b6^2)*t6)*w12 +
  k e6*k (2*(2*b6+(b6+b6^2)*t6))

theorem wp_relation : k e6*wp12=w12*wpAux := by decide +kernel
theorem wp_unit : rp12 wpAux≠0 := by decide +kernel

def h7 : O12 :=
  2*(k (-b6+b6^2+(b6+b6^2)*t6)+k (-b6^2-(b6+b6^2)*t6)*w12)
def h9 : O12 :=
  2*(k (-b6+2*b6^2-(2+b6)*t6)+k (-2+(b6+b6^2)*t6)*w12)

theorem h7_relation : k q6*h7=2*gamma7Num b12 t12 w12 := by decide +kernel
theorem h9_relation : k q6*h9=2*gamma9Num b12 t12 w12 := by decide +kernel

structure Twist (γ : K12F) (H : O12) : Prop where
  value : emb12 (k q6*H)=4*γ
  p_unit : rp12 (k q6*H)≠0
  q_char : (rq12 H).norm= -1

theorem twist7 : Twist (gamma7 (g (f b)) (g t) w0) h7 := by
  constructor
  · rw [h7_relation]
    simp only [gamma7,gamma7Num,map_mul,map_add,map_sub,map_pow,map_ofNat,
      emb12_b,emb12_t,emb12_w]
    ring
  · decide +kernel
  · decide +kernel

theorem twist9 : Twist (gamma9 (g (f b)) (g t) w0) h9 := by
  constructor
  · rw [h9_relation]
    simp only [gamma9,gamma9Num,map_mul,map_add,map_sub,map_pow,map_ofNat,
      emb12_b,emb12_t,emb12_w]
    ring
  · decide +kernel
  · decide +kernel

abbrev mask := class12 b12 t12 w12

theorem emb_mask (e i p q u v a c d l : Bool) :
    emb12 (mask e i p q u v a c d l)=class12 (g (f b)) (g t) w0 e i p q u v a c d l := by
  simp only [mask,class12,P,Q,m,B,WP,Wh,Wm,WB,map_mul,map_add,map_sub,map_pow,map_neg,
    map_one,map_ofNat,emb12_b,emb12_t,emb12_w]

theorem p_mask (e i q u v c d l : Bool) :
    rp12 (mask e i false q u v false c d l)≠0 := by
  simp only [mask,class12,Bool.toNat_false,pow_zero,map_mul,map_pow,map_one,mul_ne_zero_iff]
  repeat' first | apply And.intro | apply pow_ne_zero | decide +kernel

def char9 : O12 →* ZMod 3 := QuadraticAlgebra.norm.comp rq12.toMonoidHom

theorem q_mask (e i p u v c d l : Bool) :
    char9 (mask e i p false u v false c d l)=(-1:ZMod 3)^d.toNat*(-1:ZMod 3)^l.toNat := by
  have hz : char9 (-1)=1 := by decide +kernel
  have hb : char9 b12=1 := by decide +kernel
  have hp : char9 (P b12 t12)=1 := by decide +kernel
  have hm : char9 (m b12 t12)=1 := by decide +kernel
  have hv : char9 (B b12 t12)=1 := by decide +kernel
  have hh : char9 (Wh b12 t12 w12)=1 := by decide +kernel
  have hd : char9 (Wm b12 t12 w12)= -1 := by decide +kernel
  have hl : char9 (WB b12 t12 w12)= -1 := by decide +kernel
  simp only [mask,class12,Bool.toNat_false,pow_zero,map_mul,map_pow,map_one,hz,hb,hp,hm,
    hv,hh,hd,hl,one_pow,one_mul]

set_option maxHeartbeats 550000 in
theorem pow_p_mask (e i p q u v c d l : Bool) :
    mask e i p q u v true c d l=(k p6)^p.toNat*wp12*mask e i false q u v false c d l := by
  have hk : k p6=P b12 t12 := by decide +kernel
  rw [hk]
  simp only [mask,class12,wp12,Bool.toNat_true,Bool.toNat_false,pow_one,pow_zero]
  ring

set_option maxHeartbeats 550000 in
theorem pow_q_mask (e i p q u v c d l : Bool) :
    mask e i p q u v false c d l=(k q6)^q.toNat*mask e i p false u v false c d l := by
  have hk : k q6=Q b12 t12 := by decide +kernel
  rw [hk]
  simp only [mask,class12,Bool.toNat_false,pow_zero]
  ring

end
end FctCube8.Tower.Three

end Bundled_FctThreeMasks

/- FctThreeCurve -/
section Bundled_FctThreeCurve

namespace FctCube8.Tower.Three
open QuadraticAlgebra K12
noncomputable section

def quadForm {R : Type} [CommRing R] (A M N : R) := M^2+A*M*N+A*N^2

private theorem square_pair {K : Type} [Field K] {γ C G A M N x y z : K}
    (hγ : γ≠0) (hz : z≠0) (hG : G=4*γ) (hx : x=C*z^2)
    (he : y^2=x*(x^2+A*γ*x+A*γ^2)) (hm : M=x/γ*N) :
    IsSquare (C*G*M*N) ∧ IsSquare (C*quadForm A M N) := by
  constructor
  · refine ⟨2*C*z*N,?_⟩
    rw [hm,hG,hx]
    field_simp
    ring
  · refine ⟨N*y/(γ*z),?_⟩
    unfold quadForm
    rw [←sq,div_pow,mul_pow,he,hm,hx]
    field_simp

set_option maxHeartbeats 900000 in
theorem curve_conditions {R : Type} [Field R] (v : Place R)
    {G C A : O12} {x y z γ : K12F} (hG : emb12 G=4*γ) (hu : rp12 G≠0)
    (hx0 : x ≠ 0) (hx : x=emb12 C*z^2)
    (he : y^2=x*(x^2+emb12 A*γ*x+emb12 A*γ^2)) :
    ∃ M N : O12, ¬(v.ρ M=0 ∧ v.ρ N=0) ∧
      IsSquare (emb12 (C*G*M*N)) ∧ IsSquare (emb12 (C*quadForm A M N)) := by
  have hγ : γ≠0 := by
    intro h
    rw [h,mul_zero] at hG
    have hz := (map_eq_zero_iff emb12 emb12_inj).mp hG
    exact hu (by rw [hz,map_zero])
  have hz : z≠0 := by intro h; rw [h,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hx; exact hx0 hx
  obtain ⟨M,N,_,hm,hprim⟩ := v.primitive (x/γ)
  refine ⟨M,N,hprim,?_⟩
  simpa only [quadForm,map_mul,map_pow,map_add] using square_pair hγ hz hG hx he hm

theorem quadForm_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (A M N : R) :
    f (quadForm A M N) = quadForm (f A) (f M) (f N) := by
  simp only [quadForm,map_add,map_mul,map_pow]

theorem norm9_sq {a : F9} (ha : a≠0) : (a^2).norm=1 := by
  have hz : a.norm ≠ 0 := by
    intro hn
    have h := algebraMap_norm_eq_mul_star a
    rw [hn,map_zero] at h
    rcases mul_eq_zero.mp h.symm with h|h
    · contradiction
    · exact ha (by simpa using congrArg star h)
  rw [map_pow]
  exact (by decide +kernel : ∀ x : ZMod 3, x≠0 → x^2=1) _ hz

theorem norm9_zero (x : F9) (hx : x=0) : x.norm=0 := by rw [hx];decide +kernel

theorem norm9_quad_zero {M N : F9} (hN : N≠0) (h : quadForm (-1) M N=0) :
    (M*N).norm= -1 := by
  have root : ∀ a b : ZMod 3, quadForm (-1) (⟨a,b⟩:F9) 1=0 →
      (⟨a,b⟩:F9).norm= -1 := by decide +kernel
  have hq : quadForm (-1) (M/N) 1=0 := by
    unfold quadForm at *
    field_simp
    linear_combination h
  have hr : (M/N).norm= -1 := root _ _ hq
  have he : M*N=(M/N)*(N^2) := by rw [sq,←mul_assoc,div_mul_cancel₀ _ hN]
  rw [he,map_mul,hr,norm9_sq hN,mul_one]

theorem norm9_quad_axis {M N : F9} (hprim : ¬ (M=0 ∧ N=0)) (h : M*N=0) :
    (quadForm (-1) M N).norm=1 := by
  rcases mul_eq_zero.mp h with h|h
  · have hn : N≠0 := fun hn => hprim ⟨h,hn⟩
    rw [h,quadForm,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,zero_add,zero_add,
      map_mul,norm9_sq hn,mul_one]
    decide +kernel
  · have hm : M≠0 := fun hm => hprim ⟨hm,h⟩
    rw [h,quadForm,zero_pow (by decide : (2:ℕ)≠0),mul_zero,mul_zero,add_zero,add_zero,norm9_sq hm]

theorem oddQ {d : O12} (hd : rq12 d ≠ 0) : ¬ IsSquare (emb12 (k q6*d)) :=
  placeQ.odd_nonsquare hd

theorem nonsquareQ {d : O12} (hd : (rq12 d).norm= -1) : ¬ IsSquare (emb12 d) := by
  intro hs
  obtain ⟨a,ha⟩ : IsSquare (rq12 d) := placeQ.square_unit hs
  rw [ha,map_mul] at hd
  exact (by decide +kernel : ∀ x : ZMod 3, x*x≠ -1) _ hd

end
end FctCube8.Tower.Three

end Bundled_FctThreeCurve

/- FctThreeFilter -/
section Bundled_FctThreeFilter

namespace FctCube8.Tower.Three
open QuadraticAlgebra K12
noncomputable section

set_option maxHeartbeats 750000 in
private theorem oddP (p : Bool) {D : O12} (hd : rp12 D≠0) :
    ¬ IsSquare (emb12 ((k p6)^p.toNat*wp12*D)) := by
  intro hs
  have hE : rp12 (k e6)≠0 := placeP.he
  have hh := hs.mul (IsSquare.sq (emb12 (k e6)))
  rw [←map_pow emb12 (k e6) 2,←map_mul] at hh
  cases p
  · have hbad : ¬IsSquare (emb12 (w12*(wpAux*k e6*D))) := by
      apply placeP.odd_nonsquare
      change rp12 (wpAux*k e6*D)≠0
      rw [map_mul,map_mul]
      exact mul_ne_zero (mul_ne_zero wp_unit hE) hd
    apply hbad
    rwa [show w12*(wpAux*k e6*D)=(k p6)^false.toNat*wp12*D*(k e6)^2 by
      simp only [Bool.toNat_false,pow_zero];linear_combination -(k e6*D)*wp_relation]
  · have hw : emb12 w12 ≠ 0 := (map_ne_zero_iff emb12 emb12_inj).mpr placeP.pi_ne
    have hbad : ¬IsSquare (emb12 (w12*(wpAux*D))) := by
      apply placeP.odd_nonsquare
      change rp12 (wpAux*D)≠0
      rw [map_mul]
      exact mul_ne_zero wp_unit hd
    apply hbad
    have hpow : w12^2=k p6*k e6 := by rw [w_sq,congrArg k d6_eq,map_mul]
    have he : (k p6)^true.toNat*wp12*D*(k e6)^2=w12*(wpAux*D)*w12^2 := by
      calc
        _ = (k e6*wp12)*D*(k p6*k e6) := by simp only [Bool.toNat_true,pow_one];ring
        _ = _ := by rw [wp_relation,←hpow];ring
    rw [he,map_mul,map_pow] at hh
    have hdiv := hh.div (IsSquare.sq (emb12 w12))
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)] at hdiv

set_option maxHeartbeats 750000 in
private theorem filterP {p : Bool} {A G D M N : O12}
    (hA : rp12 A= -1) (hG : rp12 G≠0) (hD : rp12 D≠0)
    (hp : ¬(rp12 M=0 ∧ rp12 N=0))
    (h1 : IsSquare (emb12 ((k p6)^p.toNat*wp12*D*G*M*N)))
    (h2 : IsSquare (emb12 ((k p6)^p.toNat*wp12*D*quadForm A M N))) : False := by
  by_cases hm : rp12 M*rp12 N=0
  · have hq : rp12 (quadForm A M N)≠0 := by
      rw [quadForm_map,hA]
      exact (by decide +kernel : ∀ x y : ZMod 3, ¬ (x=0 ∧ y=0) → x*y=0 →
        quadForm (-1) x y ≠ 0) _ _ hp hm
    rw [mul_assoc ((k p6)^p.toNat*wp12) D] at h2
    exact oddP p (by rw [map_mul]; exact mul_ne_zero hD hq) h2
  · rw [show (k p6)^p.toNat*wp12*D*G*M*N=(k p6)^p.toNat*wp12*(D*G*(M*N)) by ring] at h1
    apply oddP p (D:=D*G*(M*N)) _ h1
    rw [map_mul,map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero hD hG) hm

set_option maxHeartbeats 750000 in
private theorem filterQ {q : Bool} {A H D M N : O12}
    (hA : rq12 A= -1) (hH : (rq12 H).norm= -1) (hD : (rq12 D).norm= -1)
    (hp : ¬(rq12 M=0 ∧ rq12 N=0))
    (h1 : IsSquare (emb12 ((k q6)^q.toNat*D*(k q6*H)*M*N)))
    (h2 : IsSquare (emb12 ((k q6)^q.toNat*D*quadForm A M N))) : False := by
  have hd : rq12 D≠0 := by
    intro h
    rw [norm9_zero _ h] at hD
    exact (by decide : (0:ZMod 3) ≠ -1) hD
  have hh : rq12 H≠0 := by
    intro h
    rw [norm9_zero _ h] at hH
    exact (by decide : (0:ZMod 3) ≠ -1) hH
  by_cases hm : rq12 M*rq12 N=0
  · have hq : (rq12 (D*quadForm A M N)).norm= -1 := by
      rw [map_mul,quadForm_map,hA,map_mul,hD,norm9_quad_axis hp hm,mul_one]
    rw [mul_assoc] at h2
    cases q
    · rw [Bool.toNat_false,pow_zero,one_mul] at h2
      exact nonsquareQ hq h2
    · rw [Bool.toNat_true,pow_one] at h2
      apply oddQ _ h2
      intro h
      rw [norm9_zero _ h] at hq
      exact (by decide : (0:ZMod 3) ≠ -1) hq
  · cases q
    · rw [Bool.toNat_false,pow_zero,one_mul,show D*(k q6*H)*M*N=k q6*(D*H*(M*N)) by ring] at h1
      apply oddQ _ h1
      rw [map_mul,map_mul,map_mul]
      exact mul_ne_zero (mul_ne_zero hd hh) hm
    · rw [Bool.toNat_true,pow_one,mul_assoc] at h2
      have hzero : rq12 (quadForm A M N)=0 := by
        by_contra hn
        apply oddQ _ h2
        rw [map_mul]
        exact mul_ne_zero hd hn
      rw [quadForm_map,hA] at hzero
      have hn := right_ne_zero_of_mul hm
      have hnorm : (rq12 (D*H*(M*N))).norm= -1 := by
        rw [map_mul,map_mul,map_mul,map_mul,map_mul,hD,hH,norm9_quad_zero hn hzero]
        decide
      rw [Bool.toNat_true,pow_one,
        show k q6*D*(k q6*H)*M*N=D*H*(M*N)*(k q6)^2 by ring,map_mul,map_pow] at h1
      have hq : emb12 (k q6)≠0 := (map_ne_zero_iff emb12 emb12_inj).mpr placeQ.pi_ne
      have hdiv := h1.div (IsSquare.sq (emb12 (k q6)))
      rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hq)] at hdiv
      exact nonsquareQ hnorm hdiv

set_option maxHeartbeats 750000 in
theorem elliptic_filter_core {e i p q u v a c d l : Bool} {γ x y z : K12F} {H A : O12}
    (hγ : Twist γ H) (hAP : rp12 A= -1) (hAQ : rq12 A= -1)
    (hx0 : x≠0)
    (hx : x=class12 (g (f b)) (g t) w0 e i p q u v a c d l*z^2)
    (he : y^2=x*(x^2+emb12 A*γ*x+emb12 A*γ^2)) : a=false ∧ d=l := by
  rw [←emb_mask] at hx
  have ha : a=false := by
    cases a
    · rfl
    obtain ⟨M,N,hprim,h1,h2⟩ := curve_conditions placeP hγ.value hγ.p_unit hx0 hx he
    rw [pow_p_mask] at h1 h2
    exact (filterP hAP hγ.p_unit (p_mask e i q u v c d l) hprim h1 h2).elim
  subst a
  refine ⟨rfl,?_⟩
  by_contra hdl
  have hD : (rq12 (mask e i p false u v false c d l)).norm= -1 := by
    change char9 _ = _
    rw [q_mask]
    cases d <;> cases l <;> first | contradiction | decide
  obtain ⟨M,N,hprim,h1,h2⟩ := curve_conditions placeQ hγ.value hγ.p_unit hx0 hx he
  rw [pow_q_mask] at h1 h2
  exact filterQ hAQ hγ.q_char hD hprim h1 h2

set_option maxHeartbeats 750000 in
theorem elliptic_filter {e i p q u v a c d l : Bool} {γ x y z A : K12F}
    (hγ : γ=gamma7 (g (f b)) (g t) w0 ∨ γ=gamma9 (g (f b)) (g t) w0)
    (hA : A=2 ∨ A= -4) (hx0 : x≠0)
    (hx : x=class12 (g (f b)) (g t) w0 e i p q u v a c d l*z^2)
    (he : y^2=x*(x^2+A*γ*x+A*γ^2)) : a=false ∧ d=l := by
  have hH : ∃ H : O12, Twist γ H := by
    rcases hγ with rfl|rfl
    · exact ⟨h7,twist7⟩
    · exact ⟨h9,twist9⟩
  have hB : ∃ B : O12, emb12 B=A ∧ rp12 B= -1 ∧ rq12 B= -1 := by
    rcases hA with rfl|rfl
    · exact ⟨2,map_ofNat _ _,by decide +kernel,by decide +kernel⟩
    · exact ⟨-4,by rw [map_neg,map_ofNat],by decide +kernel,by decide +kernel⟩
  obtain ⟨H,hh⟩ := hH
  obtain ⟨B,hb,hp,hq⟩ := hB
  rw [←hb] at he
  exact elliptic_filter_core hh hp hq hx0 hx he

end
end FctCube8.Tower.Three

end Bundled_FctThreeFilter

/- C31ThreeOps -/
section Bundled_C31ThreeOps

namespace FctCube8.C31.ThreeOps
open FctCube8.K12 FctCube8.Tower
variable {K : Type} [Field K]

def F2 (L : Type) [Field L] : L := 2
def F4 (L : Type) [Field L] : L := -4
def F0 (L : Type) [Field L] : L := 0
def FM (x y : K) := x*y
def FA (x y : K) := x+y
def fieldSquare (x : K) := x^2
def FC (B T W : K) := class12 B T W

theorem convert_mask (B T W δ : K)
    (h : ∀ {e i p q u v a c j k : Bool} {x y z A : K},
      (A=F2 K ∨ A=F4 K) → x≠F0 K →
      x=FM (FC B T W e i p q u v a c j k) (fieldSquare z) →
      fieldSquare y=FM x (FA (FA (fieldSquare x) (FM (FM A δ) x)) (FM A (fieldSquare δ))) →
      a=false ∧ j=k) : ThreeMask B T W δ := by
  intro e i p q u v a c j k x y z A hA hx hz he
  exact @h e i p q u v a c j k x y z A hA hx hz he

set_option maxHeartbeats 60000 in
theorem m2 : F2 K12F=(2:K12F) := rfl
set_option maxHeartbeats 60000 in
theorem m4 : F4 K12F=(-4:K12F) := rfl
set_option maxHeartbeats 60000 in
theorem m0 : F0 K12F=(0:K12F) := rfl
set_option maxHeartbeats 60000 in
theorem mm (x y : K12F) : FM x y=x*y := rfl
set_option maxHeartbeats 60000 in
theorem ma (x y : K12F) : FA x y=x+y := rfl
set_option maxHeartbeats 60000 in
theorem ms (x : K12F) : fieldSquare x=x^2 := rfl
set_option maxHeartbeats 60000 in
theorem mc (x y z : K12F) : FC x y z=class12 x y z := rfl

set_option maxHeartbeats 60000 in
theorem via_ops {δ : K12F} (hδ : δ=gamma7 (g (f b)) (g t) w0 ∨
    δ=gamma9 (g (f b)) (g t) w0) : ThreeMask (g (f b)) (g t) w0 δ := by
  apply convert_mask
  intro e i p q u v a c j k x y z A hA hx hz he
  simp only [m2,m4] at hA
  simp only [m0] at hx
  simp only [mm,mc,ms] at hz
  simp only [mm,ma,ms] at he
  exact @Three.elliptic_filter e i p q u v a c j k δ x y z A hδ hA hx hz he

end FctCube8.C31.ThreeOps

end Bundled_C31ThreeOps

/- DyPack -/
section Bundled_DyPack

namespace FctCube8.Tower.Dy
open Polynomial

def base : ℕ := 4294967296
def digits {R : Type} [CommSemiring R] (r : R) : ℕ → ℕ → R
  | 0,_ => 0
  | k+1,n => if n=0 then 0 else (↑(n % base) : R) + r*digits r k (n/base)

def pack {R : Type} [CommSemiring R] (r : R) (n : ℕ) := digits r 64 n
def wt (n : ℕ) := pack (1:ℕ) n
def enc (n : ℕ) := n % (base^64)

theorem digits_zero {R : Type} [CommSemiring R] (r : R) (k : ℕ) : digits r k 0 = 0 := by
  cases k <;> simp [digits]

theorem digits_step {R : Type} [CommSemiring R] (r : R) (k n : ℕ) :
    digits r (k+1) n = (↑(n % base):R) + r*digits r k (n/base) := by
  by_cases hn : n=0
  · subst n; simp [digits_zero]
  · simp [digits,hn]

theorem digits_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (r : R) (k n : ℕ) : f (digits r k n) = digits (f r) k n := by
  induction k generalizing n with
  | zero => simp [digits]
  | succ k ih => rw [digits_step,digits_step,map_add,map_natCast,map_mul,ih]

theorem pack_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (r : R) (n : ℕ) : f (pack r n) = pack (f r) n := digits_map f r 64 n

theorem digits_base (k n : ℕ) : digits base k n = n % (base^k) := by
  induction k generalizing n with
  | zero => simp [digits,Nat.mod_one]
  | succ k ih => rw [digits_step,Nat.cast_id,ih,pow_succ',Nat.mod_mul]

theorem eval_pack (r n : ℕ) : eval r (pack (X:ℕ[X]) n) = pack r n := by
  change (evalRingHom r) _ = _
  rw [pack_map]
  simp

theorem eval_base (n : ℕ) : eval base (pack (X:ℕ[X]) n) = enc n := by
  rw [eval_pack]
  exact digits_base 64 n

theorem eval_one (n : ℕ) : eval 1 (pack (X:ℕ[X]) n) = wt n := eval_pack 1 n

theorem eval_horner (x : ℕ) (p : ℕ[X]) : p.eval x=p.coeff 0+x*p.divX.eval x := by
  calc
    _ = eval x (X * p.divX+C (p.coeff 0)) := congrArg (eval x) (X_mul_divX_add p).symm
    _ = _ := by simp [add_comm]

theorem carry_free {p q : ℕ[X]} (h : p.eval base=q.eval base)
    (hp : p.eval 1<base) (hq : q.eval 1<base) : p=q := by
  have H (n : ℕ) (f g : ℕ[X]) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
      (hu : f.eval base=g.eval base) (hx : f.eval 1<base) (hy : g.eval 1<base) : f=g := by
    induction n generalizing f g with
    | zero =>
      have ef := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
      have eg := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hg)
      rw [ef,eg,eval_C,eval_C] at hu
      rw [ef,eg,hu]
    | succ n ih =>
      rw [eval_horner base f,eval_horner base g] at hu
      rw [eval_horner 1 f,one_mul] at hx
      rw [eval_horner 1 g,one_mul] at hy
      have hc := congrArg (fun t => t % base) hu
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (show f.coeff 0 < base by omega),
          Nat.mod_eq_of_lt (show g.coeff 0 < base by omega)] at hc
      rw [hc,add_right_inj] at hu
      have ht := Nat.mul_left_cancel (by decide : 0<base) hu
      have hd := ih f.divX g.divX
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) ht (by omega) (by omega)
      calc
        f = f.divX*X + C (f.coeff 0) := (divX_mul_X_add f).symm
        _ = g := by rw [hd,hc,divX_mul_X_add]
  exact H (max p.natDegree q.natDegree) p q (le_max_left _ _) (le_max_right _ _) h hp hq

def ep {R : Type} [CommSemiring R] (l : R) : R :=
  l^12+2+84*l^2+24*l^4+752*l^6+552*l^8+72*l^10
def em {R : Type} [CommSemiring R] (l : R) : R :=
  24*l+44*l^3+348*l^5+804*l^7+252*l^9+12*l^11

theorem map_ep {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (l : R) : f (ep l) = ep (f l) := by simp only [ep,map_add,map_mul,map_pow,map_ofNat]
theorem map_em {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (l : R) : f (em l) = em (f l) := by simp only [em,map_add,map_mul,map_pow,map_ofNat]
theorem eval_ep (x : ℕ) : eval x (ep (X:ℕ[X])) = ep x := by
  simpa using map_ep (evalRingHom x) X
theorem eval_em (x : ℕ) : eval x (em (X:ℕ[X])) = em x := by
  simpa using map_em (evalRingHom x) X
end FctCube8.Tower.Dy

end Bundled_DyPack

/- DyMul -/
section Bundled_DyMul

namespace FctCube8.Tower.Dy
open Polynomial
variable {K : Type} [Field K] {A : ValuationSubring K} {l : K}

structure Row (A : ValuationSubring K) (l c a γ : K) (n D B C : ℕ) : Prop where
  hd : A.valuation (c/l^(2*n) - pack l D) ≤ A.valuation l^48
  hb : A.valuation (a*γ - pack l B) ≤ A.valuation l^48
  hc : A.valuation (a*γ^2/(c/l^(2*n)) - pack l C) ≤ A.valuation l^48

abbrev MulCert (p q r t u v : ℕ) : Prop :=
  enc p * enc q + em base * enc t + 16 * enc u = enc r + ep base * enc t + 16 * enc v ∧
  wt p * wt q + em 1 * wt t + 16*wt u < base ∧
  wt r + ep 1 * wt t + 16*wt v < base

theorem digits_mem (hl : A.valuation l < 1) (k n : ℕ) : digits l k n ∈ A := by
  induction k generalizing n with
  | zero => rw [digits]; exact zero_mem _
  | succ k ih =>
    rw [digits_step]
    exact add_mem (natCast_mem A _) (mul_mem ((A.valuation_le_one_iff l).mp hl.le) (ih _))

theorem pack_mem (hl : A.valuation l < 1) (n : ℕ) : pack l n ∈ A :=
  digits_mem hl 64 n

theorem sixteen_bound (hl : A.valuation l < 1) (hv : A.valuation l^12=A.valuation 2)
    (u v : ℕ) : A.valuation (16*(pack l v - pack l u)) ≤ A.valuation l^48 := by
  have h : A.valuation (pack l v - pack l u) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (sub_mem (pack_mem hl v) (pack_mem hl u))
  rw [show (16:K)=2^4 by ring,map_mul,map_pow,←hv,←pow_mul]
  exact mul_le_of_le_one_right zero_le h

theorem pack_mul_eq (he : ep l=em l) {p q r t u v : ℕ} (h : MulCert p q r t u v) :
    pack l p*pack l q-pack l r = 16*(pack l v-pack l u) := by
  let F : ℕ[X] := pack X p*pack X q + em X * pack X t + 16*pack X u
  let G : ℕ[X] := pack X r + ep X * pack X t + 16*pack X v
  have h0 : F=G := by
    apply carry_free
    · simp only [F,G,eval_add,eval_mul,eval_ofNat,eval_base,eval_ep,eval_em]
      exact h.1
    · simp only [F,eval_add,eval_mul,eval_ofNat,eval_one,eval_em]
      exact h.2.1
    · simp only [G,eval_add,eval_mul,eval_ofNat,eval_one,eval_ep]
      exact h.2.2
  let φ : ℕ[X] →+* K := eval₂RingHom (Nat.castRingHom K) l
  have hX : φ X=l := eval₂_X _ _
  have h1 := congrArg φ h0
  simp only [F,G,map_mul,map_add,map_ofNat,pack_map,map_ep,map_em,hX,he] at h1
  linear_combination h1

theorem pack_mul_congr (hl : A.valuation l < 1) (hv : A.valuation l^12=A.valuation 2)
    (he : ep l=em l) {p q r t u v : ℕ} (h : MulCert p q r t u v) :
    A.valuation (pack l p * pack l q - pack l r) ≤ A.valuation l^48 := by
  rw [pack_mul_eq he h]
  exact sixteen_bound hl hv u v

end FctCube8.Tower.Dy

end Bundled_DyMul

/- DyCheck -/
section Bundled_DyCheck

namespace FctCube8.Tower.Dy

abbrev Gap (a n r k : ℕ) : Prop :=
  k<24+3*r+n ∧ k<12+a+r+n ∧ k<12+2*r+2*n ∧ k<a+2*n ∧ k<24+r+3*n ∧ k<4*n

abbrev IdCert (D B C q k j R U t u v : ℕ) : Prop :=
  enc D * (enc q)^4 + enc B * (enc q)^2 + enc C + em base * enc t + 16*enc u =
    base^(2*j)*(enc R)^2 + base^k * enc U + ep base * enc t + 16*enc v ∧
  wt D*(wt q)^4 + wt B*(wt q)^2 + wt C + em 1 * wt t + 16*wt u < base ∧
  (wt R)^2 + wt U + ep 1 * wt t + 16*wt v < base

abbrev LeafCert (D B C a q n r k j R U t u v : ℕ) : Prop :=
  k % 2=1 ∧ k<24+2*j ∧ k<48 ∧ r≤64 ∧ q % base^r=0 ∧ U % 2=1 ∧ Gap a n r k ∧
    IdCert D B C q k j R U t u v

inductive Tree where
  | tip (r k j R U t u v : ℕ)
  | fork (x y : Tree)

def Tree.check (D B C a : ℕ) : Tree → ℕ → ℕ → Bool
  | .tip r k j R U t u v,q,n => decide (LeafCert D B C a q n r k j R U t u v)
  | .fork x y,q,n =>
    decide (n<64 ∧ q<base^n) && x.check D B C a q (n+1) && y.check D B C a (q+base^n) (n+1)

end FctCube8.Tower.Dy

end Bundled_DyCheck

/- FctDyPlace -/
section Bundled_FctDyPlace

namespace FctCube8.Tower.Dy

variable {K : Type} [Field K]

structure Place (A : ValuationSubring K) (l : K) : Prop where
  hpos : 0 < A.valuation l
  hlt : A.valuation l < 1
  htwo : A.valuation l ^ 12 = A.valuation 2
  hexp : ∀ x : K, x≠0 → ∃ n : ℤ, A.valuation (x-l^n) < A.valuation l ^ n

end FctCube8.Tower.Dy

end Bundled_FctDyPlace

/- FctDyVariation -/
section Bundled_FctDyVariation

namespace FctCube8.Tower.Dy
variable {K : Type} [Field K] {A : ValuationSubring K} {l : K}

def quart (d b c x : K) := d*x^4+b*x^2+c

private theorem vmul {x y : K} {m n : ℕ}
    (h : A.valuation x ≤ A.valuation l^m) (h' : A.valuation y ≤ A.valuation l^n) :
    A.valuation (x*y) ≤ A.valuation l^(m+n) := by
  rw [map_mul,pow_add]
  exact mul_le_mul h h' zero_le zero_le

private theorem vpow {x : K} {m : ℕ}
    (h : A.valuation x ≤ A.valuation l^m) (j : ℕ) :
    A.valuation (x^j) ≤ A.valuation l^(j*m) := by
  rw [map_pow,Nat.mul_comm j,pow_mul]
  exact pow_le_pow_left₀ zero_le h j

private theorem vunit {x y : K} {m : ℕ}
    (h : A.valuation x ≤ 1) (h' : A.valuation y ≤ A.valuation l^m) :
    A.valuation (x*y) ≤ A.valuation l^m := by
  rw [map_mul]
  exact (mul_le_mul h h' zero_le zero_le).trans_eq (one_mul _)

theorem variation {d b c x q : K} {n r k a : ℕ} (place : Place A l)
    (hd : A.valuation d ≤ 1) (hb : A.valuation b ≤ A.valuation l^a)
    (hx : A.valuation (x-q) ≤ A.valuation l^n) (hq : A.valuation q ≤ A.valuation l^r)
    (hm : k<24+3*r+n ∧ k<12+a+r+n ∧ k<12+2*r+2*n ∧ k<a+2*n ∧
      k<24+r+3*n ∧ k<4*n) :
    A.valuation (quart d b c x - quart d b c q) < A.valuation l^k := by
  have h2 : A.valuation 2 ≤ A.valuation l^12 := place.htwo.ge
  have h4 : A.valuation 4 ≤ A.valuation l^24 := by
    rw [show (4:K)=2*2 by ring]
    exact vmul h2 h2
  have h6 : A.valuation 6 ≤ A.valuation l^12 := by
    rw [show (6:K)=2+2+2 by ring]
    exact A.valuation.map_add_le (A.valuation.map_add_le h2 h2) h2
  rw [show quart d b c x - quart d b c q =
    d*(4*q^3*(x-q)) + 2*b*q*(x-q) + d*(6*q^2*(x-q)^2) +
    b*(x-q)^2 + d*(4*q*(x-q)^3) + d*(x-q)^4 by unfold quart; ring]
  obtain ⟨h1,h2',h3,h4',h5,h6'⟩ := hm
  repeat' apply A.valuation.map_add_lt
  · exact (vunit hd (vmul (vmul h4 (vpow hq 3)) hx)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ place.hpos place.hlt h1)
  · exact (vmul (vmul (vmul h2 hb) hq) hx).trans_lt
      (pow_lt_pow_right_of_lt_one₀ place.hpos place.hlt h2')
  · exact (vunit hd (vmul (vmul h6 (vpow hq 2)) (vpow hx 2))).trans_lt
      (pow_lt_pow_right_of_lt_one₀ place.hpos place.hlt h3)
  · exact (vmul hb (vpow hx 2)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ place.hpos place.hlt h4')
  · exact (vunit hd (vmul (vmul h4 hq) (vpow hx 3))).trans_lt
      (pow_lt_pow_right_of_lt_one₀ place.hpos place.hlt h5)
  · exact (vunit hd (vpow hx 4)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ place.hpos place.hlt h6')

theorem approx_quart {d b c d' b' c' x : K} (_place : Place A l)
    (hd : A.valuation (d-d') ≤ A.valuation l^48)
    (hb : A.valuation (b-b') ≤ A.valuation l^48)
    (hc : A.valuation (c-c') ≤ A.valuation l^48)
    (hx : A.valuation x ≤ 1) :
    A.valuation (quart d b c x - quart d' b' c' x) ≤ A.valuation l^48 := by
  rw [show quart d b c x - quart d' b' c' x =
    x^4*(d-d')+x^2*(b-b')+(c-c') by unfold quart; ring]
  have hu (j : ℕ) : A.valuation (x^j) ≤ 1 := by
    rw [map_pow]
    exact (pow_le_pow_left₀ zero_le hx _).trans_eq (one_pow _)
  exact A.valuation.map_add_le (A.valuation.map_add_le (vunit (hu 4) hd) (vunit (hu 2) hb)) hc

end FctCube8.Tower.Dy

end Bundled_FctDyVariation

/- FctDyPack -/
section Bundled_FctDyPack

namespace FctCube8.Tower.Dy

private theorem digits_succ {R : Type} [CommSemiring R] {l : R} {k n q : ℕ}
    (hn : n<k) (hq : q<base^n) :
    digits l k (q+base^n)=digits l k q+l^n := by
  induction n generalizing k q with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_zero] at hq
      have hq0 : q=0 := by omega
      rw [hq0,pow_zero,zero_add,digits_zero,digits_step,pow_zero,
        Nat.mod_eq_of_lt (by decide : 1<base),Nat.div_eq_of_lt (by decide : 1<base),
        digits_zero,Nat.cast_one,mul_zero,add_zero,zero_add]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ'] at hq
      rw [digits_step,digits_step,pow_succ',Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide : 0<base),
        ih (by omega : n<k) (Nat.div_lt_of_lt_mul hq),pow_succ',mul_add,add_assoc]

theorem pack_succ {R : Type} [CommSemiring R] {l : R} {n q : ℕ}
    (hn : n<64) (hq : q<base^n) : pack l (q+base^n)=pack l q+l^n :=
  digits_succ hn hq

variable {K : Type} [Field K] {A : ValuationSubring K} {l : K}

private theorem nat_bound (A : ValuationSubring K) (n : ℕ) :
    A.valuation (n:K) ≤ 1 :=
  by
    induction n with
    | zero => rw [Nat.cast_zero,map_zero]; exact zero_le
    | succ n ih =>
      rw [Nat.cast_succ]
      exact A.valuation.map_add_le ih (map_one A.valuation).le

private theorem digits_bound_zero (pl : Place A l) (k q : ℕ) :
    A.valuation (digits l k q) ≤ 1 := by
  induction k generalizing q with
  | zero => rw [digits,map_zero]; exact zero_le
  | succ k ih =>
    rw [digits_step]
    apply A.valuation.map_add_le (nat_bound A _)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (ih _)).trans pl.hlt.le

private theorem digits_bound (pl : Place A l) {r k q : ℕ} (hr : r≤k) :
    A.valuation (digits l k (base^r*q)) ≤ A.valuation l^r := by
  induction r generalizing k with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact digits_bound_zero pl _ _
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [digits_step,pow_succ',mul_assoc,Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (by decide : 0<base),
        Nat.cast_zero,zero_add,map_mul,pow_succ']
      exact mul_le_mul_of_nonneg_left (ih (by omega : r≤k)) zero_le

theorem pack_bound (pl : Place A l) {r q : ℕ} (hr : r≤64) (hq : q % base^r=0) :
    A.valuation (pack l q)≤A.valuation l^r := by
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero hq
  exact digits_bound pl hr

theorem pack_unit (pl : Place A l) {q : ℕ} (hq : q % 2=1) :
    A.valuation (pack l q)=1 := by
  have hodd : q % base % 2=1 := (Nat.mod_mod_of_dvd q (by decide : 2 ∣ base)).trans hq
  have he : ((q % base:ℕ):K)=1+2*((q % base/2:ℕ):K) := by
    have h := Nat.mod_add_div (q % base) 2
    rw [hodd] at h
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:K)) h.symm
  have ht : A.valuation (2*((q % base/2:ℕ):K)) < A.valuation 1 := by
    rw [map_mul,map_one,←pl.htwo]
    exact (mul_le_of_le_one_right zero_le (nat_bound A _)).trans_lt
      (pow_lt_one₀ zero_le pl.hlt (by decide))
  have hunit : A.valuation ((q % base:ℕ):K)=1 := by
    rw [he,A.valuation.map_add_eq_of_lt_left ht,map_one]
  have hlt : A.valuation (l*digits l 63 (q/base)) < A.valuation ((q % base:ℕ):K) := by
    rw [hunit,map_mul]
    exact (mul_le_of_le_one_right zero_le (digits_bound_zero pl _ _)).trans_lt pl.hlt
  change A.valuation (digits l (63+1) q)=1
  rw [digits_step,A.valuation.map_add_eq_of_lt_left hlt,hunit]

end FctCube8.Tower.Dy

end Bundled_FctDyPack

/- DyIdentity -/
section Bundled_DyIdentity

namespace FctCube8.Tower.Dy
open Polynomial
variable {K : Type} [Field K] {A : ValuationSubring K} {l : K}

theorem leaf_eq (he : ep l=em l) {D B C q k j R U t u v : ℕ}
    (h : IdCert D B C q k j R U t u v) :
    quart (pack l D) (pack l B) (pack l C) (pack l q) - (l^j * pack l R)^2 =
      16*(pack l v-pack l u) + l^k * pack l U := by
  let F : ℕ[X] := pack X D * (pack X q)^4 + pack X B * (pack X q)^2 + pack X C +
    em X * pack X t + 16*pack X u
  let G : ℕ[X] := X^(2*j)*(pack X R)^2 + X^k * pack X U + ep X * pack X t + 16*pack X v
  have h0 : F=G := by
    apply carry_free
    · simp only [F,G,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_base,eval_ep,eval_em]
      exact h.1
    · simp only [F,eval_add,eval_mul,eval_ofNat,eval_pow,eval_one,eval_em]
      exact h.2.1
    · simp only [G,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one,eval_ep,one_pow,one_mul]
      exact h.2.2
  let φ : ℕ[X] →+* K := eval₂RingHom (Nat.castRingHom K) l
  have hX : φ X=l := eval₂_X _ _
  have h1 := congrArg φ h0
  simp only [F,G,map_mul,map_add,map_ofNat,map_pow,pack_map,map_ep,map_em,hX,he] at h1
  rw [Nat.mul_comm 2 j,pow_mul] at h1
  unfold quart
  linear_combination h1

theorem leaf_value (pl : Place A l) (he : ep l=em l) {D B C q k j R U t u v : ℕ}
    (h : IdCert D B C q k j R U t u v) (hk : k<48) (hU : U % 2=1) :
    A.valuation (quart (pack l D) (pack l B) (pack l C) (pack l q) - (l^j * pack l R)^2) =
      A.valuation l^k := by
  rw [leaf_eq he h]
  have heq : A.valuation (l^k * pack l U)=A.valuation l^k := by
    rw [map_mul,map_pow,pack_unit pl hU,mul_one]
  have hlt : A.valuation (16*(pack l v-pack l u)) < A.valuation (l^k * pack l U) := by
    rw [heq]
    exact (sixteen_bound pl.hlt pl.htwo u v).trans_lt
      ((pow_right_strictAnti₀ pl.hpos pl.hlt) hk)
  exact (A.valuation.map_add_eq_of_lt_right hlt).trans heq

end FctCube8.Tower.Dy

end Bundled_DyIdentity
