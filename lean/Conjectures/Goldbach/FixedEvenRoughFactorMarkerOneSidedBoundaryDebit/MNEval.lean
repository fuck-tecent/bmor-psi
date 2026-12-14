import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNData
open MeasureTheory Set
noncomputable section
namespace MarkerConst.Numeric

def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a+x*ev p x

lemma ev_value (p : List ℤ) (x : ℤ) : (value x p : ℝ) = ev p x := by
  induction p with
  | nil => simp [value, ev]
  | cons a p ih => simp [value,ev,ih]

lemma ev_cont (p : List ℤ) : Continuous (ev p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    change Continuous (fun x : ℝ => (a:ℝ)+x*ev p x)
    fun_prop

lemma ev_plus (p q : List ℤ) (x : ℝ) : ev (plus p q) x = ev p x+ev q x := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,ev]
    | cons b q => rw [plus,ev,ev,ev,ih,Int.cast_add];ring

lemma ev_smul (a : ℤ) (p : List ℤ) (x : ℝ) : ev (smul a p) x = a*ev p x := by
  induction p with
  | nil => simp [smul,ev]
  | cons b p ih => rw [smul,ev,ev,ih,Int.cast_mul];ring

lemma ev_times (p q : List ℤ) (x : ℝ) : ev (times p q) x = ev p x*ev q x := by
  induction p with
  | nil => simp [times,ev]
  | cons a p ih => rw [times,ev_plus,ev_smul,ev,ih,ev,Int.cast_zero];ring

lemma ev_shift (v w : ℤ) (p : List ℤ) (x : ℝ) :
    ev (shift v w p) x = ev p (v+w*x) := by
  induction p with
  | nil => simp [shift,ev]
  | cons a p ih =>
    rw [shift,ev_plus,ev,ev_smul,ev_smul,ev,ih]
    ring

lemma den_pos (p : List ℤ) : 0 < (den p:ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos _)

lemma coef_deriv (x : ℝ) (n : ℕ) (p : List ℤ) (i : ℕ) (hi : i+p.length ≤ n) :
    HasDerivAt (fun t : ℝ => t^(i+1)*ev (coef n.factorial i p) t)
      (x^i * (n.factorial:ℝ)*ev p x) x := by
  induction p generalizing i with
  | nil => simp [ev,coef];exact hasDerivAt_const _ _
  | cons a p ih =>
    rw [List.length_cons] at hi
    have hq := Nat.dvd_factorial (show 0 < i+1 by omega) (show i+1 ≤ n by omega)
    have he : ((n.factorial/(i+1):ℕ):ℝ)*((i:ℝ)+1) = n.factorial := by
      exact_mod_cast Nat.div_mul_cancel hq
    have ha := (hasDerivAt_pow (i+1) x).mul_const ((a:ℝ)*(↑(n.factorial/(i+1):ℕ):ℝ))
    have hb := ih (i+1) (by omega)
    convert ha.add hb using 1
    · ext t
      simp only [Pi.add_apply,coef,ev,Int.cast_mul,Int.cast_natCast,pow_succ]
      ring
    simp only [ev,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    linear_combination -(a:ℝ)*x^i*he

lemma ev_deriv (p : List ℤ) (x : ℝ) :
    HasDerivAt (ev (prim p)) ((den p:ℝ)*ev p x) x := by
  have h := coef_deriv x p.length p 0 (by simp)
  change HasDerivAt (fun t : ℝ => ((0:ℤ):ℝ)+t*ev (coef (den p) 0 p) t) _ _
  simpa only [den,pow_zero,one_mul,Nat.zero_add,pow_one,Int.cast_zero,zero_add] using h
end MarkerConst.Numeric
