import Mathlib
open MeasureTheory
open scoped Classical ComplexConjugate
namespace LocalFactor47
noncomputable section
open Complex (I)

def Z (x u v : ℂ) := (1-x*v)*(1-x*(conj u * conj v))
def F (x u v : ℂ) := (conj (Z x u v)/Z x u v)^2
def P (u v : ℂ) := v + conj u * conj v
def Q (s r : ℂ) := 3*s^2+(conj s)^2-4*s*conj s+2*conj r-2*r

private lemma ne {x v : ℂ} (hx : ‖x‖ ≤ 4/5) (hv : ‖v‖ ≤ 1) : 1-x*v ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have he := congrArg norm h
  rw [norm_one,norm_mul] at he
  linarith [mul_le_of_le_one_right (norm_nonneg x) hv]

private lemma zn {x u v : ℂ} (hx : ‖x‖ ≤ 4/5) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Z x u v ≠ 0 := by
  apply mul_ne_zero (ne hx hv) (ne hx _)
  rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg u) hv).trans hu

private lemma pair (x u v : ℂ) (hx : conj x=x) (hv : v*conj v = 1)
    (h1 : Z x u v ≠ 0) (h2 : Z x u (-v) ≠ 0) :
    let s := P u v
    let r := conj u
    let t := x^2
    let a := r+conj r-s*conj s + t*(r*conj r)
    let b := s-conj s+t*(s*conj r-conj s*r)
    let d := 2*r-s^2+t*r^2
    (F x u v+F x u (-v))/2 = ((1+t*a)^2+t*b^2)/(1+t*d)^2 ∧
    1+t*d=Z x u v * Z x u (-v) := by
  intro s r t a b d
  have hz : Z x u v = 1-x*s+t*r := by
    unfold Z s P t r
    linear_combination x^2*conj u * hv
  have hw : Z x u (-v) = 1+x*s+t*r := by
    unfold Z s P t r
    rw [map_neg]
    linear_combination x^2*conj u * hv
  have ht : conj t = t := by simp [t,hx]
  have hD : 1+t*d=Z x u v * Z x u (-v) := by
    rw [hz,hw]
    unfold d t
    ring
  have hA : conj (Z x u v) * Z x u (-v) = 1+t*a+x*b := by
    rw [hz,hw,map_add,map_sub,map_one,map_mul,map_mul,hx,ht]
    unfold a b t
    ring
  have hB : conj (Z x u (-v)) * Z x u v = 1+t*a-x*b := by
    rw [hz,hw,map_add,map_add,map_one,map_mul,map_mul,hx,ht]
    unfold a b t
    ring
  refine ⟨?_,hD⟩
  unfold F
  rw [← mul_div_mul_right (conj (Z x u v)) _ h2, ← mul_div_mul_right (conj (Z x u (-v))) _ h1,
    mul_comm (Z x u (-v)) (Z x u v),hA,hB,← hD]
  rw [div_pow, div_pow, ← add_div]
  unfold t
  ring

def E (t s r : ℂ) :=
  let a := r+conj r-s*conj s+t*(r*conj r)
  let d := 2*r-s^2+t*r^2
  let b := s-conj s
  let c := s*conj r-conj s*r
  2*(r*conj r-r^2)+a^2-d^2+(2*b+t*c)*c-Q s r*d*(2+t*d)

private lemma algebra (t s r : ℂ) :
    let a := r+conj r-s*conj s + t*(r*conj r)
    let b := s-conj s+t*(s*conj r-conj s*r)
    let d := 2*r-s^2+t*r^2
    (1+t*a)^2+t*b^2-(1+t*Q s r)*(1+t*d)^2=t^2*E t s r := by
  intro a b d
  let c := s*conj r-conj s*r
  let f := s-conj s
  have hQ : 2*(a-d) + f^2 - Q s r = 2*t*(r*conj r-r^2) := by
    unfold a d f Q; ring
  change (1+t*a)^2+t*(f+t*c)^2-(1+t*Q s r)*(1+t*d)^2 =
      t^2*(2*(r*conj r-r^2)+a^2-d^2+(2*f+t*c)*c-Q s r*d*(2+t*d))
  linear_combination t*hQ

def err (x u v : ℂ) := E (x^2) (P u v) (conj u) / (Z x u v * Z x u (-v))^2

private lemma cont_E : Continuous (fun p : ℂ × ℂ × ℂ => E p.1 p.2.1 p.2.2) := by
  unfold E Q
  dsimp only
  fun_prop

lemma err_bound : ∃ C : ℝ, 0 < C ∧ ∀ (x u v : ℂ),
    ‖x‖ ≤ 4/5 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖err x u v‖ ≤ C := by
  let S := Metric.closedBall (0:ℂ) (4/5) ×ˢ
    (Metric.closedBall (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) 1)
  have hs : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hc : ContinuousOn (fun p : ℂ × ℂ × ℂ => err p.1 p.2.1 p.2.2) S := by
    have h₁ : Continuous (fun p : ℂ × ℂ × ℂ => E (p.1^2) (P p.2.1 p.2.2) (conj p.2.1)) :=
      cont_E.comp (f:=fun p : ℂ × ℂ × ℂ =>
        (p.1^2, P p.2.1 p.2.2, conj p.2.1)) (by unfold P; fun_prop)
    have h₂ : Continuous (fun p : ℂ × ℂ × ℂ => (Z p.1 p.2.1 p.2.2 * Z p.1 p.2.1 (-p.2.2))^2) := by
      unfold Z; fun_prop
    refine h₁.continuousOn.div h₂.continuousOn ?_
    · intro p hp
      simp only [S, Set.mem_prod, Metric.mem_closedBall, dist_zero_right] at hp
      exact pow_ne_zero _ (mul_ne_zero (zn hp.1 hp.2.1 hp.2.2) (zn hp.1 hp.2.1 (by
        rw [norm_neg]; exact hp.2.2)))
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,fun x u v hx hu hv => ?_⟩
  apply (hC (x,u,v) (by simp [S,hx,hu,hv])).trans
  linarith [le_abs_self C]

lemma expansion {x u v : ℂ} (hx : ‖x‖ ≤ 4/5) (hx' : conj x=x)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h1 : v*conj v = 1) :
    (F x u v + F x u (-v))/2 - (1 + x^2*Q (P u v) (conj u)) =
      x^4*err x u v := by
  have hh := zn hx hu hv
  have hm := zn hx hu (v:=-v) (by simpa only [norm_neg] using hv)
  obtain ⟨hp,hq⟩ := pair x u v hx' h1 hh hm
  have hne := pow_ne_zero 2 (mul_ne_zero hh hm)
  rw [← hq] at hne
  rw [hp, err, ← hq, ← mul_div_assoc, div_sub' hne, mul_comm (_ ^ 2) (1+x^2*Q _ _),
      algebra (x^2) (P u v) (conj u), ← pow_mul]

def e (t : ℝ) := Complex.exp (I * (t:ℂ))
lemma e_norm (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]
lemma e_conj (t : ℝ) : e t * conj (e t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e_norm]
  norm_num
lemma e_add (t d : ℝ) : e (t+d) = e t * e d := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]
lemma e_neg (t : ℝ) : e (-t) = conj (e t) := by
  simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
    Complex.ofReal_neg,mul_neg]
lemma e_pi : e Real.pi = -1 := by
  rw [e, mul_comm, Complex.exp_pi_mul_I]

private lemma decompose (u v : ℂ) (hu : u * conj u=1) (hv : v * conj v=1) :
    Q (P u v) (conj u) = 4*(u+conj u-2)+(3+u^2-4*u)*v^2+(3*(conj u)^2+1-4*conj u)*(conj v)^2 := by
  simp only [Q,P,map_add,map_mul,starRingEnd_self_apply]
  linear_combination (6*conj u+2*u-8)*hv - 4*v*conj v*hu

private lemma half (f : ℝ → ℂ) (hf : Continuous f) (a : ℝ) :
    (∫ t in (0:ℝ)..2*a, f t) = (∫ t in (0:ℝ)..a, f t + f (t+a)) := by
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (show Continuous (fun t => f (t+a)) by fun_prop) _ _),
      intervalIntegral.integral_comp_add_right,zero_add,
      intervalIntegral.integral_add_adjacent_intervals
       (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), two_mul]

private lemma anti (f : ℝ → ℂ) (hf : Continuous f)
    (hs : ∀ t, f (t+Real.pi/2) = -f t) :
    (∫ t in (0:ℝ)..Real.pi, f t) = 0 := by
  have e1 := half f hf (Real.pi/2)
  rw [show 2*(Real.pi/2)=Real.pi by ring] at e1
  rw [e1]
  simp [hs]

private lemma meanQ (d : ℝ) : (∫ t in (0:ℝ)..Real.pi, Q (P (e d) (e (-t))) (conj (e d))) =
    (Real.pi:ℂ) * (-8*(1-(Real.cos d:ℂ))) := by
  have hc : Continuous (fun t : ℝ => e (-t)) := by unfold e; fun_prop
  have hs (t : ℝ) : e (-(t+Real.pi/2))^2 = -e (-t)^2 := by
    rw [neg_add,e_add,mul_pow,sq (e (-(Real.pi/2))),← e_add,show -(Real.pi/2) + -(Real.pi/2)= -Real.pi by ring,
      e_neg Real.pi,e_pi,map_neg,map_one,mul_neg_one]
  have ha := anti (fun t => e (-t)^2) (hc.pow 2) hs
  have hb := anti (fun t => (conj (e (-t)))^2) (by unfold e; fun_prop) (fun t => by
    rw [← map_pow,hs,map_neg,map_pow])
  have eu : e d + conj (e d) = 2*(Real.cos d:ℂ) := by
    rw [Complex.add_conj,e,mul_comm I,Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  simp_rw [fun t => decompose _ _ (e_conj d) (e_conj (-t)), eu]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by unfold e; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold e; fun_prop) _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by unfold e; fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ha,hb,
    intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  ring

def g (x d t : ℝ) := F x (e d) (e (-t))

lemma g_eq (x d t : ℝ) (_hx : ‖(x:ℂ)‖ ≤ 4/5) :
    let A := (1-(x:ℂ)*e (-t))/(1-(x:ℂ)*e (d-t))
    (star A / A)^2 = g x d t := by
  intro A
  have hm : Z x (e d) (e (-t)) = (1-x*e (-t)) * conj (1-x*e (d-t)) := by
    rw [Z,sub_eq_add_neg d t,e_add,map_sub,map_mul,map_mul,map_one,Complex.conj_ofReal]
  unfold A g F
  rw [hm,Complex.star_def,map_div₀,map_mul,starRingEnd_self_apply]
  simp only [div_eq_mul_inv,mul_inv_rev, inv_inv]
  ring
  
lemma g_cont (x d : ℝ) (hx : ‖(x:ℂ)‖ ≤ 4/5) : Continuous (g x d) := by
  have h : Continuous (fun t => Z x (e d) (e (-t))) := by unfold Z e; fun_prop
  exact (h.star.div h (fun t => zn hx (e_norm _).le (e_norm _).le)).pow 2

lemma avg_est (C : ℝ) (hC : ∀ (x u v : ℂ),
    ‖x‖ ≤ 4/5 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖err x u v‖ ≤ C)
    (x d : ℝ) (hx : ‖(x:ℂ)‖ ≤ 4/5) :
    ‖(∫ t in Set.Icc (0:ℝ) (2*Real.pi), g x d t)/(2*Real.pi:ℂ) -
       (1 + (x:ℂ)^2*(-8*(1-(Real.cos d:ℂ))))‖ ≤ x^4*C := by
  let H := fun t => (g x d t + g x d (t+Real.pi))/2
  let B := fun t => 1+(x:ℂ)^2*Q (P (e d) (e (-t))) (conj (e d))
  have hb (t : ℝ) : ‖H t - B t‖ ≤ x^4*C := by
    have he : e (-(t+Real.pi)) = -e (-t) := by
      rw [neg_add,e_add,e_neg Real.pi,e_pi,map_neg,map_one,mul_neg_one]
    unfold H B g
    rw [he,expansion hx (Complex.conj_ofReal _) (e_norm d).le (e_norm _).le
      (e_conj (-t)),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Even.pow_abs (by norm_num : Even 4)]
    exact mul_le_mul_of_nonneg_left (hC _ _ _ hx (e_norm _).le (e_norm _).le) (by positivity)
  have hg := g_cont x d hx
  have hH : Continuous H := by unfold H; fun_prop
  have hB : Continuous B := by unfold B Q P e; fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=Real.pi)
    (f:=fun t => H t - B t) (fun t _ => hb t)
  rw [intervalIntegral.integral_sub (hH.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    sub_zero,abs_of_pos Real.pi_pos] at h
  have h₁ : (∫ t in (0:ℝ)..Real.pi, H t) =
      (∫ t in Set.Icc (0:ℝ) (2*Real.pi), g x d t)/2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
      half _ hg]
    exact intervalIntegral.integral_div _ _
  have h₂ : (∫ t in (0:ℝ)..Real.pi, B t) =
      (1 + (x:ℂ)^2*(-8*(1-(Real.cos d:ℂ)))) * Real.pi := by
    unfold B
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by unfold Q P e; fun_prop) _ _),
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, intervalIntegral.integral_const_mul,
      meanQ]
    ring
  rw [h₁,h₂] at h
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← div_div, div_sub' hp, mul_comm (Real.pi:ℂ), norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le, div_le_iff₀ Real.pi_pos]
  exact h

private lemma finish {p c C : ℝ} {U : ℂ} (hp : 1 ≤ p) (hc : |c| ≤ 1) (hC : 0 < C)
    (h : ‖U - ((1-8*(1-c)/p:ℝ):ℂ)‖ ≤ C/p^2) :
    |1 - ‖U‖^2-16*(1-c)/p| ≤ ((34+C)*C+256)/p^2 := by
  let w := 1-8*(1-c)/p
  have hp' : 0 < p := by linarith
  have hw : |w| ≤ 17 := by
    have hl : 0 ≤ 8*(1-c)/p := by
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (abs_le.mp hc).2)) hp'.le
    have hu : 8*(1-c)/p ≤ 16 := by rw [div_le_iff₀ hp']; linarith [(abs_le.mp hc).1]
    unfold w
    rw [abs_le]
    constructor <;> linarith
  have he : |‖U‖ - abs w| ≤ C/p^2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (abs_norm_sub_norm_le U (w:ℂ)).trans h
  have hsp : 1 ≤ p^2 := one_le_pow₀ hp
  have hs : |‖U‖ + abs w| ≤ 34+C := by
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖U‖+|w|)]
    linarith [(abs_le.mp he).2, div_le_self hC.le hsp]
  have hsq : |w^2-‖U‖^2| ≤ (34+C)*C/p^2 := by
    rw [abs_sub_comm,← sq_abs w, sq_sub_sq, abs_mul, mul_div_assoc]
    exact mul_le_mul hs he (abs_nonneg _) (by positivity)
  have hs2 : |1-w^2-16*(1-c)/p| ≤ 256/p^2 := by
    rw [show 1-w^2-16*(1-c)/p = -(8*(1-c))^2/p^2 by unfold w; ring, abs_div,
      abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg p)]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hc).2) (sub_nonneg.mpr (abs_le.mp hc).1), (abs_le.mp hc).1]) (sq_nonneg _)
  rw [add_div, show 1-‖U‖^2-16*(1-c)/p = (w^2-‖U‖^2)+(1-w^2-16*(1-c)/p) by ring]
  exact (abs_add_le _ _).trans (add_le_add hsq hs2)

theorem result : ∃ D : ℝ, 0 < D ∧ ∀ p : ℕ, Nat.Prime p → ∀ d : ℝ,
    let x := (Real.sqrt p : ℂ)⁻¹
    let A := fun t => (1-x*e (-t))/(1-x*e (d-t))
    let f := fun t => (star (A t)/A t)^2
    let U := (∫ t in Set.Icc (0:ℝ) (2*Real.pi), f t)/(2*Real.pi:ℂ)
    IntegrableOn f (Set.Icc 0 (2*Real.pi)) ∧
    |1-‖U‖^2-16*(1-Real.cos d)/p| ≤ D/(p:ℝ)^2 := by
  obtain ⟨C,hC,he⟩ := err_bound
  refine ⟨(34+C)*C+256,by positivity,?_⟩
  intro p hp d x A f U
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  let y := (Real.sqrt p)⁻¹
  have hy : ‖(y:ℂ)‖ ≤ 4/5 := by
    have ha : 5/4 ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold y; positivity)]
    unfold y
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hx : x = (y:ℂ) := by simp [x,y]
  have hf : f = g y d := by
    funext t
    unfold f A
    rw [hx]
    exact g_eq y d t hy
  constructor
  · rw [hf]
    exact (g_cont y d hy).continuousOn.integrableOn_compact isCompact_Icc
  apply finish (by linarith : 1 ≤ (p:ℝ)) (Real.abs_cos_le_one d) hC
  have hsq : y^2 = (p:ℝ)⁻¹ := by
    rw [show y = (Real.sqrt p)⁻¹ from rfl, inv_pow, Real.sq_sqrt (by positivity)]
  have hy4 : y^4*C = C/(p:ℝ)^2 := by
    rw [show y^4 = (y^2)^2 by ring, hsq, inv_pow, div_eq_mul_inv,mul_comm]
  have heq : ((1-8*(1-Real.cos d)/(p:ℝ):ℝ):ℂ) =
      1 + (y:ℂ)^2*(-8*(1-(Real.cos d:ℂ))) := by
    rw [← Complex.ofReal_pow, hsq]
    push_cast
    ring
  unfold U
  rw [hf, heq, ←hy4]
  exact avg_est C he y d hy
end
 
end LocalFactor47

theorem Conjectures.TriangleLogSaving.Am47 : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, Nat.Prime p → ∀ d : ℝ,
let x := (Real.sqrt p : ℂ)⁻¹
let A := fun t => (1-x*e (-t))/(1-x*e (d-t))
let f := fun t => (star (A t)/A t)^2
let U := (∫ t in Set.Icc (0:ℝ) (2*Real.pi), f t)/(2*Real.pi:ℂ)
IntegrableOn f (Set.Icc 0 (2*Real.pi)) ∧
|1-‖U‖^2-16*(1-Real.cos d)/p| ≤ C/(p:ℝ)^2) := by
  exact LocalFactor47.result
