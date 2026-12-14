import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNRecip
open Set MeasureTheory
noncomputable section
namespace MarkerConst.Numeric

def model (p : List ℤ) (w : ℕ) (t : ℝ) := 100000*ev p (100000*t)/w
def G (k : ℕ) := model (P k) (W k)
def span (p : List ℤ) (w : ℕ) (l h : ℝ) :=
  (ev (prim p) (100000*h) - ev (prim p) (100000*l)) / (den p*w:ℕ)

lemma model_cont (p : List ℤ) (w : ℕ) : Continuous (model p w) := by
  have h := ev_cont p
  unfold model
  fun_prop

lemma Wpos (k : ℕ) : 0 < W k := by
  induction k using W.induct with
  | case1 => norm_num [W]
  | case2 => exact Nat.cast_pos.mp Epos
  | case3 k ih =>
    rw [W]
    exact Nat.mul_pos (Nat.cast_pos.mp Epos) (Nat.mul_pos (Nat.factorial_pos _) ih)

lemma model_integral (p : List ℤ) (w : ℕ) (l h : ℝ) (hl : l ≤ h) :
    (∫ s in Icc l h, model p w s) = span p w l h := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => ev (prim p) (100000*t) / (den p*w:ℕ))
      (model p w x) x := by
    have ha := (hasDerivAt_id' x).const_mul (100000:ℝ)
    have hb := ((ev_deriv p (100000*x)).comp x ha).div_const ((den p*w:ℕ):ℝ)
    change HasDerivAt (fun t : ℝ => ev (prim p) (100000*t) / (den p*w:ℕ))
      ((den p*ev p (100000*x)*(100000*1))/(den p*w:ℕ)) x at hb
    convert hb using 1
    rw [model,Nat.cast_mul,div_mul_eq_div_div]
    have hp := den_pos p
    congr 1
    field_simp
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((model_cont p w).intervalIntegrable _ _),span,sub_div]

lemma span_int (p : List ℤ) (w : ℕ) (l h : ℝ) (a b : ℤ)
    (ha : 100000*l = a) (hb : 100000*h = b) :
    span p w l h = (area p a b:ℝ)/(den p*w:ℕ) := by
  rw [span,ha,hb,area,Int.cast_sub,ev_value,ev_value]

lemma G_one : G 1 = q := by
  funext t
  rw [G,model,W,P,q]

lemma G_succ (k : ℕ) (t : ℝ) (h : ((k+1:ℕ):ℝ)*ν ≤ t-ν) :
    G (k+2) t = q t * (∫ s in Icc (((k+1:ℕ):ℝ)*ν) (t-ν), G (k+1) s) := by
  rw [G,model,P,W,G,model_integral _ _ _ _ h,span,ev_times,ev_plus,ev_shift,q]
  rw [ev,ev,Int.cast_neg,ev_value]
  push_cast
  rw [show -16630+(1:ℝ)*(100000*t)=100000*(t-ν) by unfold ν;ring,
    show ((k:ℝ)+1)*16630 = 100000*(((k:ℝ)+1)*ν) by unfold ν;ring]
  ring

lemma mixed_eq (i j : ℕ) (s : ℝ) :
    G i s * G j (1-s) = 100000 * model (mixed i j) (W i*W j) s := by
  rw [G,G,model,model,model,mixed,ev_times,ev_shift]
  push_cast
  rw [show (100000:ℝ)+ -1*(100000*s) = 100000*(1-s) by ring]
  ring
end MarkerConst.Numeric
