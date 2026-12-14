import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

noncomputable section
namespace Cube10Local
open Polynomial
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation E Γ)

def squareValue (t : E) : Prop := ∃ z : E, v t = v z ^ 2

def Good (a b g e l : E) : Prop :=
  v a = 1 ∧ v b ≤ 1 ∧ v g ≤ 1 ∧ v e ≤ 1 ∧ v l = 1

def Shape {R : Type*} [CommRing R] (a b g e l t : R) : R :=
  t * (a + t * (b + t * (g + t * (e + t * l))))

lemma times_le_one {x y : E} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v (x * y) ≤ 1 := by
  rw [v.map_mul]
  exact (mul_le_of_le_one_right zero_le hy).trans hx

lemma times_lt_one {x y : E} (hx : v x < 1) (hy : v y ≤ 1) :
    v (x * y) < 1 := by
  rw [v.map_mul]
  exact (mul_le_of_le_one_right zero_le hy).trans_lt hx

lemma small_val {a b g e l t : E} (H : Good v a b g e l) (ht : v t < 1) :
    v (Shape a b g e l t) = v t := by
  obtain ⟨ha,hb,hg,he,hl⟩ := H
  have m := v.map_add_le he (times_le_one v ht.le hl.le)
  have n := v.map_add_le hg (times_le_one v ht.le m)
  have p := v.map_add_le hb (times_le_one v ht.le n)
  have h : v (t * (b + t * (g + t * (e + t * l)))) < v a := by
    rw [ha]
    exact times_lt_one v ht p
  unfold Shape
  rw [v.map_mul, v.map_add_eq_of_lt_left h, ha, mul_one]

lemma large_val {a b g e l t : E} (H : Good v a b g e l) (ht : 1 < v t) :
    v (Shape a b g e l t) = v t ^ 5 := by
  obtain ⟨ha,hb,hg,he,hl⟩ := H
  have h0 : t ≠ 0 := v.pos_iff.mp (zero_lt_one.trans ht)
  have hi : v (t⁻¹) < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ht
  have hs := small_val v (a:=l) (b:=e) (g:=g) (e:=b) (l:=a) ⟨hl,he,hg,hb,ha⟩ hi
  have ht' : Shape a b g e l t = t ^ 6 * Shape l e g b a (t⁻¹) := by
    unfold Shape
    field_simp; ring
  rw [ht', v.map_mul, hs, map_inv₀, v.map_pow, show 6=5+1 by rfl, pow_succ, mul_assoc,
    mul_inv_cancel₀ (v.pos_iff.mpr h0).ne', mul_one]

lemma linear_square {a b g e l t y : E} (H : Good v a b g e l)
    (hy : y ^ 2 = Shape a b g e l t) : squareValue v t := by
  rcases lt_trichotomy (v t) 1 with h|h|h
  · exact ⟨y, by rw [← v.map_pow, hy, small_val v H h]⟩
  · exact ⟨1, by rw [h,v.map_one,one_pow]⟩
  · have hp := zero_lt_one.trans h
    refine ⟨y / t ^ 2, ?_⟩
    rw [v.map_div,div_pow, ←v.map_pow y,hy, large_val v H h,v.map_pow, ←pow_mul,
      show 5=1+2*2 by rfl, pow_add,pow_one, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]

def Near (c d : E) (r : Γ) : Prop :=
  ∀ ε : Γ, 0 < ε → ∃ t : E, v t = r ∧ v (t^2+c*t+d) < ε

lemma pow_lt [MulArchimedean Γ] {x y : Γ}
    (h₀ : 0 < x) (h₁ : x < 1) (hy : 0 < y) : ∃ n : ℕ, x^n < y := by
  obtain ⟨n,hn⟩ := exists_pow_lt (show Units.mk0 x h₀.ne' < 1 from h₁) (Units.mk0 y hy.ne')
  refine ⟨n, ?_⟩
  have hn' := Units.val_lt_val.mpr hn
  rw [Units.val_pow_eq_pow_val] at hn'
  exact hn'

lemma near_small [MulArchimedean Γ] {c d : E}
    (hc : 0 < v c) (hd : 0 < v d)
    (hsep : v d / v c < v c) :
    Near v c d (v d/v c) := by
  let r := v d / v c
  let ρ := r / v c
  have hr : 0 < r := div_pos hd hc
  have hp : 0 < ρ := div_pos hr hc
  have hl : ρ < 1 := (div_lt_one₀ hc).mpr hsep
  have hc0 : c ≠ 0 := v.pos_iff.mp hc
  have hr' : r ^ 2 < v d := by
    rw [sq]
    calc
      r * r < r * v c := mul_lt_mul_of_pos_left hsep hr
      _ = v d := div_mul_cancel₀ _ hc.ne'
  have hh (n : ℕ) : ∃ x : E, v x = r ∧ v (x^2+c*x+d) < v d ∧
      v (x^2+c*x+d) ≤ ρ^n * v d := by
    induction n with
    | zero =>
      refine ⟨-d/c, ?_, ?_⟩
      · rw [v.map_div,v.map_neg]
      · have he : (-d/c)^2+c*(-d/c)+d=(-d/c)^2 := by field_simp; ring
        rw [he,v.map_pow,v.map_div,v.map_neg,pow_zero,one_mul]
        exact ⟨hr', hr'.le⟩
    | succ n ih =>
      obtain ⟨x,hx,hb,hq⟩ := ih
      let e := (x^2+c*x+d)/c
      have he : v e < r := by
        dsimp only [e,r]
        rw [v.map_div]
        exact (div_lt_div_iff_of_pos_right hc).mpr hb
      have hnew : v (x-e) = r := (v.map_sub_eq_of_lt_left (he.trans_eq hx.symm)).trans hx
      have hident : (x-e)^2+c*(x-e)+d = -e * (x+(x-e)) := by
        dsimp only [e]; field_simp; ring
      have hcontract : v ((x-e)^2+c*(x-e)+d) ≤ v (x^2+c*x+d)*ρ := by
        rw [hident, v.map_mul, v.map_neg]
        calc
          _ ≤ v e * r := mul_le_mul_of_nonneg_left (v.map_add_le hx.le hnew.le) zero_le
          _ = _ := by dsimp only [e,ρ]; rw [v.map_div, div_mul_eq_mul_div, mul_div_assoc]
      refine ⟨x-e,hnew, ?_,?_⟩
      · exact hcontract.trans_lt ((mul_le_of_le_one_right zero_le hl.le).trans_lt hb)
      · rw [pow_succ ρ,mul_right_comm]
        exact hcontract.trans (mul_le_mul_of_nonneg_right hq zero_le)
  intro ε hε
  obtain ⟨n,hn⟩ := pow_lt hp hl (div_pos hε hd)
  obtain ⟨x,hx,_,hx'⟩ := hh n
  exact ⟨x,hx,hx'.trans_lt ((lt_div_iff₀ hd).mp hn)⟩

lemma near_large {c d : E} {r : Γ} (h : Near v c d r) (hr : r < v c) : Near v c d (v c) := by
  intro ε hε
  obtain ⟨x,hx,hb⟩ := h ε hε
  refine ⟨-(x+c),?_,?_⟩
  · rw [v.map_neg]
    exact v.map_add_eq_of_lt_right (hx.trans_lt hr)
  · rwa [show (-(x+c))^2+c*(-(x+c))+d=x^2+c*x+d by ring]

def Quad (c d : E) : E[X] := X ^ 2 + C c * X + C d

def Quint (a b g e l : E) : E[X] := Shape (C a) (C b) (C g) (C e) (C l) X

lemma eval_bound (P : E[X]) (r : Γ) :
    ∃ M : Γ, 0 < M ∧ ∀ t : E, v t = r → v (P.eval t) ≤ M := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,_,hq⟩ := hq
    refine ⟨max A B, lt_max_of_lt_left hA, fun t ht => ?_⟩
    rw [eval_add]
    exact v.map_add_le ((hp t ht).trans (le_max_left _ _)) ((hq t ht).trans (le_max_right _ _))
  | monomial n u =>
    refine ⟨max 1 (v u * r ^ n), lt_max_of_lt_left zero_lt_one, fun t ht => ?_⟩
    rw [eval_monomial, v.map_mul,v.map_pow, ht]
    exact le_max_right _ _

lemma near_value {c d a b g e l : E} {r W : Γ} {B : E[X]}
    (H : Near v c d r) (hW : 0 < W)
    (hval : ∀ t : E, v t = r → v (Shape a b g e l t) = W)
    (h : Quad c d ∣ B ^ 2 - Quint a b g e l) : ∃ z : E, W = v z ^ 2 := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨M,hM,hb⟩ := eval_bound v P r
  obtain ⟨t,ht,hlt⟩ := H _ (div_pos hW hM)
  have he := congrArg (eval t) hP
  simp only [Quad, Quint, Shape, eval_sub,eval_C,eval_pow,eval_X,eval_mul,eval_add] at he
  have hf := hval t ht
  have hs : v ((B.eval t)^2-Shape a b g e l t) < v (Shape a b g e l t) := by
    rw [hf]
    unfold Shape
    rw [he, v.map_mul]
    exact (mul_le_mul_of_nonneg_left (hb t ht) zero_le).trans_lt ((lt_div_iff₀ hM).mp hlt)
  have hh := v.map_add_eq_of_lt_right hs
  rw [sub_add_cancel, hf, v.map_pow] at hh
  exact ⟨_,hh.symm⟩

lemma mixed [MulArchimedean Γ] {c d a b g e l : E} {B : E[X]}
    (H : Good v a b g e l) (hc : 1 ≤ v c) (hd : 0 < v d)
    (hdc : v d ≤ v c) (hsep : v d / v c < v c)
    (h : Quad c d ∣ B ^ 2 - Quint a b g e l) : squareValue v d := by
  have hc' := zero_lt_one.trans_le hc
  have hs := near_small v hc' hd hsep
  have hb := near_large v hs hsep
  have hsquare : ∃ z : E, v d / v c = v z ^ 2 := by
    rcases ((div_le_one₀ hc').mpr hdc).eq_or_lt with he | hlt
    · exact ⟨1, by rw [he,v.map_one,one_pow]⟩
    exact near_value v hs (div_pos hd hc') (fun t ht =>
      (small_val v H (ht.trans_lt hlt)).trans ht) h
  have hlarge : ∃ z : E, v c = v z ^ 2 := by
    rcases hc.eq_or_lt with he|hlt
    · exact ⟨1, by rw [←he,v.map_one,one_pow]⟩
    obtain ⟨y,hy⟩ := near_value v hb (pow_pos hc' 5) (fun t ht =>
      (large_val v H (hlt.trans_eq ht.symm)).trans (congrArg (· ^ 5) ht)) h
    refine ⟨y / c ^ 2, ?_⟩
    rw [v.map_div,div_pow,←hy,v.map_pow, ←pow_mul,
      show 5=1+2*2 by rfl, pow_add,pow_one, mul_div_cancel_right₀ _ (pow_ne_zero _ hc'.ne')]
  obtain ⟨x,hx⟩ := hsquare
  obtain ⟨y,hy⟩ := hlarge
  exact ⟨x*y, by rw [v.map_mul,mul_pow,←hx,←hy,div_mul_cancel₀ _ hc'.ne']⟩

abbrev QAlg (c d : E) := QuadraticAlgebra E (-d) (-c)
abbrev emb (c d : E) : E →+* QAlg c d := algebraMap E _
abbrev rt (c d : E) : QAlg c d := QuadraticAlgebra.omega

lemma rt_quad (c d : E) : (rt c d)^2 + emb c d c * rt c d + emb c d d = 0 := by
  unfold rt emb QAlg
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg, map_neg]
  ring

lemma lift_root {A : Type*} [CommRing A] {c d a b g e l : E}
    {B : E[X]} (φ : E →+* A) (x : A) (hx : x^2 + φ c * x + φ d = 0)
    (h : Quad c d ∣ B ^ 2 - Quint a b g e l) :
    (B.eval₂ φ x)^2 = Shape (φ a) (φ b) (φ g) (φ e) (φ l) x := by
  obtain ⟨p,hp⟩ := h
  have hh := congrArg (eval₂ φ x) hp
  simp only [Quad,Quint,Shape,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_add,eval₂_X,eval₂_C,
             hx,zero_mul] at hh
  exact sub_eq_zero.mp hh

def qInt {c d : E} (u : QAlg c d) : Prop := v u.re ≤ 1 ∧ v u.im ≤ 1

lemma qint_emb {c d a : E} (ha : v a ≤ 1) : qInt v (emb c d a) := by
  unfold qInt emb QAlg
  simp only [QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,v.map_zero]
  exact ⟨ha,zero_le⟩

lemma q_step {c d a : E} {w : QAlg c d} (hc : v c < 1) (hd : v d < 1)
    (ha : v a ≤ 1) (hw : qInt v w) :
    qInt v (emb c d a + rt c d * w) := by
  have h1 := times_le_one v (show v (-d) ≤ 1 by rw [v.map_neg]; exact hd.le) hw.2
  have h2 := times_le_one v (show v (-c) ≤ 1 by rw [v.map_neg]; exact hc.le) hw.2
  unfold qInt emb rt QAlg
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.re_omega,QuadraticAlgebra.im_omega,
    QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,zero_mul,zero_add,one_mul,mul_one]
  exact ⟨v.map_add_le ha h1, v.map_add_le hw.1 h2⟩

lemma q_unit {c d a : E} {w : QAlg c d} (hc : v c < 1) (hd : v d < 1)
    (ha : v a = 1) (hw : qInt v w) :
    v (QuadraticAlgebra.norm (emb c d a + rt c d * w)) = 1 := by
  let u := emb c d a + rt c d * w
  have hu := q_step v hc hd ha.le hw
  have hnd : v (-d) < 1 := by rwa [v.map_neg]
  have hnc : v (-c) < 1 := by rwa [v.map_neg]
  have hru : v u.re = 1 := by
    dsimp only [u,emb,rt,QAlg]
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_omega,QuadraticAlgebra.im_omega,
      QuadraticAlgebra.algebraMap_re,zero_mul,zero_add,mul_one]
    exact (v.map_add_eq_of_lt_left ((times_lt_one v hnd hw.2).trans_eq ha.symm)).trans ha
  have hr2 : v (u.re*u.re) = 1 := by rw [v.map_mul,hru,one_mul]
  have hi1 := times_lt_one v (times_lt_one v hnc hu.1) hu.2
  have hi2 := times_lt_one v (times_lt_one v hnd hu.2) hu.2
  have hs : v (u.re*u.re + -c*u.re*u.im)=1 :=
    (v.map_add_eq_of_lt_left (hi1.trans_eq hr2.symm)).trans hr2
  rw [QuadraticAlgebra.norm_def]
  exact (v.map_sub_eq_of_lt_left (hi2.trans_eq hs.symm)).trans hs

lemma q_square {c d a b g e l : E} (H : Good v a b g e l) (hc : v c < 1)
    (hd : v d < 1) {y : QAlg c d}
    (hy : y ^ 2 = Shape (emb c d a) (emb c d b) (emb c d g) (emb c d e)
      (emb c d l) (rt c d)) : squareValue v d := by
  obtain ⟨ha,hb,hg,he,hl⟩ := H
  have hu := q_unit v hc hd ha (q_step v hc hd hb (q_step v hc hd hg
    (q_step v hc hd he (qint_emb v hl.le))))
  have hn : QuadraticAlgebra.norm (rt c d) = d := by
    simp [rt,QuadraticAlgebra.norm_def]
  refine ⟨QuadraticAlgebra.norm y, ?_⟩
  rw [← v.map_pow, ← map_pow, hy,Shape, map_mul, hn, v.map_mul,hu,mul_one]

lemma shape_rev {A : Type*} [CommRing A] (a b g e l x y : A) (h : y*x=1) :
    y^6 * Shape a b g e l x = Shape l e g b a y := by
  calc
    _ = a*y^5*(y*x) + b*y^4*(y*x)^2 + g*y^3*(y*x)^3 +
        e*y^2*(y*x)^4 + l*y*(y*x)^5 := by unfold Shape; ring
    _ = _ := by rw [h]; unfold Shape; ring

lemma rev_quad {A : Type*} [CommRing A] (φ : E →+* A) (c d : E)
    (hd : d ≠ 0) (z : A) (hz : z^2+φ (c/d)*z+φ (d⁻¹)=0) :
    ∃ x : A, z*x=1 ∧ x^2+φ c*x+φ d=0 := by
  have h0 : φ d * φ (d⁻¹) = 1 := by rw [←map_mul, mul_inv_cancel₀ hd, map_one]
  have h1 : φ d * φ (c/d) = φ c := by rw [←map_mul, mul_div_cancel₀ _ hd]
  let x := -(φ d*z+φ c)
  have hx : z*x=1 := by
    dsimp only [x]
    linear_combination -(φ d)*hz + z*h1 + h0
  refine ⟨x,hx,?_⟩
  dsimp only [x] at hx ⊢
  linear_combination -φ d * hx

lemma q_large {c d a b g e l : E} {B : E[X]} (H : Good v a b g e l) (hc : v c < v d)
    (hd : 1 < v d) (h : Quad c d ∣ B^2-Quint a b g e l) : squareValue v d := by
  have hp : 0 < v d := zero_lt_one.trans hd
  have hr : v (c/d) < 1 := by rw [v.map_div]; exact (div_lt_one₀ hp).mpr hc
  have hi : v (d⁻¹) < 1 := by rw [v.map_inv]; exact inv_lt_one_of_one_lt₀ hd
  let φ := emb (c/d) (d⁻¹)
  let z := rt (c/d) (d⁻¹)
  obtain ⟨x,hx,hz⟩ := rev_quad φ c d (v.pos_iff.mp hp) z (rt_quad _ _)
  have he : (z^3*B.eval₂ φ x)^2 = Shape (φ l) (φ e) (φ g) (φ b) (φ a) z := by
    rw [mul_pow, ←pow_mul, lift_root φ x hz h, show 3*2 = 6 by rfl, shape_rev _ _ _ _ _ _ _ hx]
  obtain ⟨ha,hb,hg,he',hl⟩ := H
  obtain ⟨w,hw⟩ := q_square v (a:=l) (b:=e) (g:=g) (e:=b) (l:=a)
    ⟨hl,he',hg,hb,ha⟩ hr hi he
  exact ⟨w⁻¹, by rw [v.map_inv,inv_pow,←hw,v.map_inv,inv_inv]⟩

theorem quadratic_good [MulArchimedean Γ] {c d a b g e l : E} {B : E[X]}
    (H : Good v a b g e l) (h : Quad c d ∣ B ^ 2 - Quint a b g e l) :
    squareValue v d := by
  by_cases hz : v d = 0
  · exact ⟨0,by rw [hz,v.map_zero,zero_pow (by decide : 2 ≠ 0)]⟩
  have hd : 0 < v d := lt_of_le_of_ne zero_le (Ne.symm hz)
  rcases lt_trichotomy (v d) 1 with ht|ht|ht
  · rcases lt_or_ge (v c) 1 with hc|hc
    · exact q_square v H hc ht (lift_root (emb c d) (rt c d) (rt_quad c d) h)
    · have hsep := (div_lt_one₀ (zero_lt_one.trans_le hc)).mpr (ht.trans_le hc)
      exact mixed v H hc hd (ht.le.trans hc) (hsep.trans_le hc) h
  · exact ⟨1, by rw [ht,v.map_one,one_pow]⟩
  · rcases lt_or_ge (v c) (v d) with hc|hc
    · exact q_large v H hc ht h
    · have hsep := (div_le_one₀ (hd.trans_le hc)).mpr hc
      exact mixed v H (ht.le.trans hc) hd hc (hsep.trans_lt (ht.trans_le hc)) h

end Cube10Local

