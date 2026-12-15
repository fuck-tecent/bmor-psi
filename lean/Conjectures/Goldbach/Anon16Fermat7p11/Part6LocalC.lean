import Conjectures.Goldbach.Anon16Fermat7p11.Part2Curves

/-!
For two dependent points in the branch disc we prove the comparison for
all finite truncations. First move the signs to the points and multiply
the relation by four. If the resulting multiplicities are a and b with
a+b = 2d, a generator A+B y of the principal ideal has norm of degree 2d.
The odd degree of the curve forces deg B < d-2.

Set H(T) = (1+uT)^a (1+vT)^b, with u,v the signed ordinates. Multiplication
by the reflected polynomial evaluated at y gives an identity modulo the
norm. We lift divisibility of B and H(T)-H(-T) together. At each step a
differential identity and the factorial bound leave only the linear and
cubic coefficients. Their pole orders at X=1 force both to vanish. This
yields equality of the squared ordinates and hence the integral identity.

Independently, the determinant of the two normalized integrals factors as
the three known roots times a nonzero constant and a local unit.
-/

noncomputable section
namespace F711

/-- Antiderivative through degree 2N-1 of (1-Y²)^(j/11-1), at the branch point. -/
def integralSum (j N : ℕ) (Y : K) : K :=
  ∑ k ∈ Finset.range N,
    ((∏ i ∈ Finset.range k, (1 - (j : K)/11 + i)) / (k.factorial : K)) *
      Y^(2*k+1) / (2*(k : K)+1)

def detSum (N : ℕ) (Y : K) : K :=
  integralSum 1 N Y * integralSum 2 N (2*t+3) -
  integralSum 2 N Y * integralSum 1 N (2*t+3)

/-- Vanishing to every precision in the local ring at 2-t. -/
def Vanishes (Y : K) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ N : ℕ, n ≤ N → Disc (detSum N Y / (2-t)^m)

namespace LocalC

def piC : K := 2-t

theorem pi_ne : piC ≠ 0 := by
  intro he
  have h := cubic
  rw [← sub_eq_zero.mp he] at h
  norm_num at h

def O : Subring K :=
  { carrier := {x | ∃ a b c : ℤ, x = (a : K) + b*t + c*t^2}
    one_mem' := ⟨1,0,0, by simp⟩
    neg_mem' := by
      rintro _ ⟨a,b,c,rfl⟩
      exact ⟨-a,-b,-c, by push_cast; ring⟩
    zero_mem' := ⟨0,0,0, by simp⟩, add_mem' := by
      rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
      exact ⟨a+d,b+e,c+f, by push_cast; ring⟩
    mul_mem' := by
      rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
      refine ⟨a*d + (b*f + c*e) - c*f, a*e+b*d+2*(b*f+c*e)-c*f,
        a*f+b*e+c*d-(b*f+c*e)+3*c*f, ?_⟩
      push_cast
      linear_combination ((b:K)*f+c*e+c*f*(t-1))*cubic }

def R : Subring K :=
  { carrier := {x | ∃ d : ℤ, ¬ (7 : ℤ) ∣ d ∧ (d : K)*x ∈ O}
    one_mem' := ⟨1, by decide, by simp⟩
    neg_mem' := by
      rintro x ⟨a,ha,hx⟩
      exact ⟨a,ha,by rw [mul_neg]; exact O.neg_mem hx⟩
    zero_mem' := ⟨1, by decide, by simp⟩, add_mem' := by
      rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
      refine ⟨a*b, fun h => (prime_seven.dvd_or_dvd h).elim ha hb, ?_⟩
      rw [Int.cast_mul, mul_add, mul_assoc _ _ y, mul_comm (a:K) (b:K), mul_assoc]
      exact O.add_mem (O.mul_mem (intCast_mem O _) hx) (O.mul_mem (intCast_mem O _) hy)
    mul_mem' := by
      rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
      refine ⟨a*b, fun h => (prime_seven.dvd_or_dvd h).elim ha hb, ?_⟩
      rw [Int.cast_mul, mul_mul_mul_comm]
      exact O.mul_mem hx hy }

theorem t_mem : t ∈ R :=
  ⟨1, by decide, 0, 1, 0, by simp⟩

theorem pi_mem : piC ∈ R := R.sub_mem (ofNat_mem R 2) t_mem

theorem inv_mem {d : ℕ} (h : ¬ 7 ∣ d) : (d : K)⁻¹ ∈ R := by
  have hn : d ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
  refine ⟨d, by exact_mod_cast h, ?_⟩
  rw [Int.cast_natCast, mul_inv_cancel₀ (by exact_mod_cast hn)]
  exact O.one_mem

theorem ram : piC^3 / 7 ∈ R := by
  have he : piC^3 / 7 = (t-1)^2 := by
    unfold piC
    linear_combination -cubic/7
  rw [he]
  exact R.pow_mem (R.sub_mem t_mem R.one_mem) _

theorem clear_nat (n : ℕ) (hn : n ≠ 0) :
    piC^(3*multiplicity 7 n) / (n:K) ∈ R := by
  obtain ⟨c,hc,hd⟩ := (Nat.finiteMultiplicity_iff.mpr
    (show (7:ℕ) ≠ 1 ∧ 0 < n from ⟨by decide, Nat.pos_of_ne_zero hn⟩)).exists_eq_pow_mul_and_not_dvd
  have he := R.mul_mem (R.pow_mem ram (multiplicity 7 n)) (inv_mem hd)
  rw [div_pow, ← pow_mul, ← div_eq_mul_inv, div_div] at he
  have hc' : (n : K) = 7^multiplicity 7 n * (c:K) := by exact_mod_cast hc
  rwa [← hc'] at he

open Polynomial in
theorem clear (x : K) : ∃ m : ℕ, piC^m*x ∈ R := by
  induction x using AdjoinRoot.induction_on f with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨m,hm⟩ := hp
      obtain ⟨n,hn⟩ := hq
      refine ⟨m+n, ?_⟩
      rw [map_add, mul_add, pow_add, mul_assoc _ _ ((AdjoinRoot.mk f) q),
        mul_comm (piC^m), mul_assoc]
      exact R.add_mem (R.mul_mem (R.pow_mem pi_mem _) hm) (R.mul_mem (R.pow_mem pi_mem _) hn)
    | monomial n a =>
      refine ⟨3*multiplicity 7 a.den, ?_⟩
      have h : AdjoinRoot.root f ∈ R := by
        simpa [piC,t] using pi_mem
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X,
        AdjoinRoot.mk_C, eq_ratCast (AdjoinRoot.of f) a, Rat.cast_def]
      rw [← mul_assoc, ← mul_div_assoc, mul_comm _ (a.num:K), mul_div_assoc]
      exact R.mul_mem (R.mul_mem (intCast_mem R _) (clear_nat _ a.den_ne_zero)) (R.pow_mem h n)

theorem disc_iff {x : K} : Disc x ↔ ∃ y ∈ R, x = piC*y := by
  constructor
  · rintro ⟨d,hd,a,b,c,h⟩
    have h0 : d ≠ 0 := fun he => hd (he ▸ dvd_zero _)
    have hd0 : (d:K) ≠ 0 := by exact_mod_cast h0
    refine ⟨((a:K)+b*t+c*t^2)/d, ⟨d,hd,a,b,c,?_⟩, ?_⟩
    · rw [mul_div_cancel₀ _ hd0]
    · rw [← mul_div_assoc, eq_div_iff hd0, mul_comm]
      exact h
  · rintro ⟨y,⟨d,hd,a,b,c,h⟩,rfl⟩
    exact ⟨d,hd,a,b,c,by rw [mul_left_comm, h]; rfl⟩

theorem one_not_disc : ¬ Disc 1 := by
  rintro ⟨d,hd,a,b,c,h⟩
  have hz : ((2*a-c-d:ℤ):K) + ((2*b-a-2*c:ℤ):K)*t + ((3*c-b:ℤ):K)*t^2 = 0 := by
    push_cast
    linear_combination -h + (c:K)*cubic
  obtain ⟨h1,h2,h3⟩ := linInd _ _ _ hz
  exact hd ⟨c, by omega⟩

theorem known_disc : Disc (2*t+3) := by
  refine ⟨1,by decide,2,3,1,?_⟩
  push_cast
  linear_combination cubic

theorem known_ne : 2*t+3 ≠ 0 := by
  intro h
  have hz : ((3:ℤ):K) + ((2:ℤ):K)*t + ((0:ℤ):K)*t^2 = 0 := by
    push_cast
    linear_combination h
  exact (by decide : (3:ℤ) ≠ 0) (linInd _ _ _ hz).1

def cf (j k : ℕ) : K :=
  (∏ i ∈ Finset.range k, (1 - (j : K)/11 + i)) /
    (k.factorial : K) / (2*(k : K)+1)

theorem denominator (k : ℕ) (hk : 2 ≤ k) :
    piC^(2*k-3) / ((k.factorial:K)*(2*(k:K)+1)) ∈ R := by
  let n := (2*k+1).factorial
  have hn : n ≠ 0 := Nat.factorial_ne_zero _
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hb := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 7
    (show 2*k+1 ≠ 0 by omega)
  have hle : 3*multiplicity 7 n ≤ 2*k-3 := by
    unfold n
    norm_num at hb
    omega
  have hd : k.factorial * (2*k+1) ∣ n := by
    unfold n
    rw [Nat.factorial_succ, mul_comm]
    exact mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))
  obtain ⟨c,hc⟩ := hd
  have h := R.mul_mem (R.pow_mem pi_mem (2*k-3-3*multiplicity 7 n))
    (R.mul_mem (clear_nat n hn) (natCast_mem R c))
  rw [← mul_div_right_comm, ← mul_div_assoc, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle] at h
  have hc' : (n:K) = (k.factorial:K)*(2*(k:K)+1)*c := by exact_mod_cast hc
  have hcn : c ≠ 0 := fun he => hn (by rw [hc,he,mul_zero])
  rwa [hc', mul_div_mul_right _ _ (by exact_mod_cast hcn : (c:K) ≠ 0)] at h

theorem cf_mem (j k : ℕ) (hk : 2 ≤ k) : piC^(2*k-3) * cf j k ∈ R := by
  unfold cf
  rw [div_div, ← mul_div_assoc, mul_comm (piC^_), mul_div_assoc]
  refine R.mul_mem (R.prod_mem ?_) (denominator k hk)
  intro i _
  have h : (11:K)⁻¹ ∈ R := by exact_mod_cast inv_mem (d := 11) (by decide)
  rw [div_eq_mul_inv]
  exact R.add_mem (R.sub_mem R.one_mem (R.mul_mem (natCast_mem R j) h)) (natCast_mem R i)

theorem cf_one (j : ℕ) : cf j 1 = (11-(j:K))/33 := by
  norm_num [cf]
  ring

theorem cf_one_mem (j : ℕ) : cf j 1 ∈ R := by
  have h : (33:K)⁻¹ ∈ R := by exact_mod_cast inv_mem (d := 33) (by decide)
  rw [cf_one,div_eq_mul_inv]
  exact R.mul_mem (R.sub_mem (ofNat_mem R 11) (natCast_mem R _)) h

def series (j n : ℕ) (u : K) : K :=
  ∑ k ∈ Finset.range n, cf j k * piC^(2*k) * u^k

theorem eval_series (j n : ℕ) (u : K) :
    integralSum j n (piC*u) = piC*u * series j n (u^2) := by
  unfold integralSum series
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold cf
  rw [pow_succ, mul_pow, pow_mul u]
  ring

theorem comparison (j : ℕ) {n : ℕ} (hn : 2 ≤ n) {u v : K} (hu : u ∈ R) (hv : v ∈ R) :
    ∃ a ∈ R, ∃ b ∈ R, series j n v = 1+piC*a ∧
      series j n u - series j n v = (u-v)*piC^2*(cf j 1+piC*b) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨cf j 1*piC*v, R.mul_mem (R.mul_mem (cf_one_mem j) pi_mem) hv,
      0, R.zero_mem, ?_, ?_⟩ <;>
      norm_num [series, Finset.sum_range_succ, show cf j 0 = 1 by simp [cf]] <;> ring
  | succ n hn ih =>
    obtain ⟨a,ha,b,hb,he,he'⟩ := ih
    let s := ∑ i ∈ Finset.range n, u^i*v^(n-1-i)
    have hs : s ∈ R := R.sum_mem fun _ _ => R.mul_mem (R.pow_mem hu _) (R.pow_mem hv _)
    have hs' : s * (u-v) = u^n-v^n := geom_sum₂_mul u v n
    let d := piC^(2*n-3)*cf j n
    have hd : d ∈ R := cf_mem j n hn
    have hd' : cf j n*piC^(2*n) = piC^3*d := by
      unfold d
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ 2*n), mul_comm]
    refine ⟨a+piC^2*d*v^n, R.add_mem ha (R.mul_mem
      (R.mul_mem (R.pow_mem pi_mem 2) hd) (R.pow_mem hv n)),
      b+d*s, R.add_mem hb (R.mul_mem hd hs), ?_, ?_⟩
    · unfold series at *
      rw [Finset.sum_range_succ,he,hd']
      ring
    · unfold series at *
      rw [Finset.sum_range_succ,Finset.sum_range_succ,hd']
      linear_combination he' - piC^3*d*hs'

theorem unit_det {u v : K} (hu : u ∈ R) (hv : v ∈ R) {n : ℕ} (hn : 2 ≤ n) :
    ∃ w ∈ R, 33 * (series 1 n u * series 2 n v - series 2 n u * series 1 n v) =
      (u-v)*piC^2*(1+piC*w) := by
  obtain ⟨a,ha,b,hb,h1,h1'⟩ := comparison 1 hn hu hv
  obtain ⟨c,hc,d,hd,h2,h2'⟩ := comparison 2 hn hu hv
  refine ⟨10*c-9*a+33*(b*(1+piC*c)-d*(1+piC*a)), ?_, ?_⟩
  · exact R.add_mem (R.sub_mem (R.mul_mem (ofNat_mem R 10) hc)
      (R.mul_mem (ofNat_mem R 9) ha)) (R.mul_mem (ofNat_mem R 33)
      (R.sub_mem (R.mul_mem hb (R.add_mem R.one_mem (R.mul_mem pi_mem hc)))
        (R.mul_mem hd (R.add_mem R.one_mem (R.mul_mem pi_mem ha)))))
  · rw [sub_eq_iff_eq_add.mp h1', sub_eq_iff_eq_add.mp h2', h1, h2, cf_one, cf_one]
    push_cast
    ring

theorem det_factor {y : K} (hy : Disc y) {n : ℕ} (hn : 2 ≤ n) :
    ∃ w ∈ R, 33 * detSum n y =
      y*(2*t+3)*(y^2-(2*t+3)^2)*(1+piC*w) := by
  obtain ⟨u,hu,rfl⟩ := disc_iff.mp hy
  obtain ⟨v,hv,he⟩ := disc_iff.mp known_disc
  obtain ⟨w,hw,hw'⟩ := unit_det (R.pow_mem hu 2) (R.pow_mem hv 2) hn
  refine ⟨w,hw,?_⟩
  unfold detSum
  rw [he,eval_series,eval_series,eval_series,eval_series]
  linear_combination piC^2*u*v*hw'

theorem obstruction {z : K} (hz : z ≠ 0) :
    ∃ m : ℕ, ∀ w ∈ R, ∀ x : K, 33*x = z*(1+piC*w) → ¬ Disc (x/piC^m) := by
  obtain ⟨m,hm⟩ := clear z⁻¹
  refine ⟨m,?_⟩
  intro w hw x h hx
  obtain ⟨a,ha,he⟩ := disc_iff.mp hx
  apply one_not_disc
  apply disc_iff.mpr
  refine ⟨33*(piC^m*z⁻¹)*a-w, R.sub_mem
    (R.mul_mem (R.mul_mem (ofNat_mem R 33) hm) ha) hw, ?_⟩
  rw [div_eq_iff (pow_ne_zero _ pi_ne)] at he
  rw [he] at h
  field_simp
  linear_combination -h

end LocalC

open LocalC in
theorem strassmannC {Y : K} (hd : Disc Y) (hv : Vanishes Y) :
    Y = 0 ∨ Y = 2*t+3 ∨ Y = -(2*t+3) := by
  by_contra h
  push Not at h
  obtain ⟨h0,hp,hm⟩ := h
  have hn : Y^2 ≠ (2*t+3)^2 := fun he => (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim hp hm
  obtain ⟨m,hm'⟩ := obstruction (mul_ne_zero (mul_ne_zero h0 known_ne) (sub_ne_zero.mpr hn))
  obtain ⟨n,hv'⟩ := hv m
  obtain ⟨w,hw,he⟩ := det_factor hd (by omega : 2 ≤ n+2)
  exact hm' w hw _ he (hv' _ (by omega))

end F711
end

noncomputable section
namespace F711.LocalC
open Polynomial

section
variable {A : Type} [CommRing A]

/-- Differentiate the equation after clearing powers of the denominator D. -/
theorem jet_dvd {p D L : A[X]} {d : A} (hp : p.coeff 0 = 0)
    (hD : D.coeff 0 = 1) (h : C d ∣ D*derivative p - L*p) (n : ℕ) :
    d ∣ (n.factorial : A) * p.coeff n := by
  have aux : ∀ k : ℕ, ∃ M : A[X], C d ∣ D^k * derivative^[k] p - M*p := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨M,q,hq⟩ := ih
      have e := congrArg derivative hq
      rw [map_sub,derivative_mul,derivative_mul,derivative_mul,derivative_C,
        zero_mul,zero_add] at e
      obtain ⟨z,hz⟩ := h
      refine ⟨D*derivative M + M*L - (k:A[X])*derivative D*M, D*derivative q + M*z -
        (k:A[X])*derivative D*q, ?_⟩
      rw [Function.iterate_succ_apply']
      cases k with
      | zero =>
        simp only [Nat.cast_zero,zero_mul,pow_zero,derivative_one] at *
        linear_combination D*e + M*hz
      | succ k =>
        rw [derivative_pow] at e
        simp only [map_natCast,Nat.succ_sub_one] at e
        rw [pow_succ D (k+1),pow_succ D k] at *
        linear_combination D*e + M*hz - ((k.succ:A[X])*derivative D)*hq
  obtain ⟨M,q,hq⟩ := aux n
  have he := congrArg (fun f : A[X] => f.coeff 0) hq
  have hpow : (D^n).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hD,one_pow]
  simp only [coeff_sub,mul_coeff_zero,hpow,one_mul,hp,mul_zero,
    sub_zero,coeff_C_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
    nsmul_eq_mul] at he
  exact ⟨q.coeff 0,he⟩

def bin (a b : ℕ) (u v : A) : A[X] :=
  (1+C u*X)^a*(1+C v*X)^b

theorem bin_zero (a b : ℕ) (u v : A) : (bin a b u v).coeff 0 = 1 := by
  simp [bin,coeff_zero_eq_eval_zero]

theorem bin_deriv (a b : ℕ) (u v : A) :
    ((1+C u*X)*(1+C v*X))*derivative (bin a b u v) =
      ((a:A[X])*C u*(1+C v*X)+(b:A[X])*C v*(1+C u*X))*bin a b u v := by
  have aux (x : A) (k : ℕ) :
      (1+C x*X)*derivative ((1+C x*X)^k) = (k:A[X])*C x*(1+C x*X)^k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_pow]
      simp only [map_natCast,Nat.succ_sub_one,derivative_add,derivative_one,derivative_C_mul,
        derivative_X,zero_add,mul_one,pow_succ]
      ring
  unfold bin
  rw [derivative_mul]
  linear_combination (1+C v*X)*(1+C v*X)^b*aux u a +
    (1+C u*X)*(1+C u*X)^a*aux v b

def diff (a b : ℕ) (u v : A) := bin a b u v - bin a b (-u) (-v)

set_option maxHeartbeats 800000 in
theorem diff_deriv (a b : ℕ) (u v : A) :
    ∃ D L : A[X], D.coeff 0 = 1 ∧
      D*derivative (diff a b u v) - L*diff a b u v =
        (C (2*((a:A)*u+(b:A)*v)) + C (-(2*((a:A)*u*v^2+(b:A)*v*u^2)))*X^2) * bin a b (-u) (-v) := by
  let T (x y : A) := (1+C x*X)*(1+C y*X)
  let W (x y : A) := (a:A[X])*C x*(1+C y*X)+(b:A[X])*C y*(1+C x*X)
  refine ⟨T u v*T (-u) (-v), W u v*T (-u) (-v), by simp [T,mul_coeff_zero], ?_⟩
  have he : W u v*T (-u) (-v) - W (-u) (-v)*T u v =
      C (2*((a:A)*u+(b:A)*v)) + C (-(2*((a:A)*u*v^2+(b:A)*v*u^2)))*X^2 := by
    unfold W T
    simp only [map_add,map_neg,map_mul,map_ofNat,map_natCast,map_pow]
    ring
  rw [← he]
  unfold diff
  rw [map_sub]
  unfold W T
  linear_combination T (-u) (-v)*bin_deriv a b u v - T u v*bin_deriv a b (-u) (-v)

theorem coeff_small {p : A[X]} {r d : A} (h : ∀ i ≤ 3, d ∣ r * p.coeff i)
    (D L : A[X]) {n : ℕ} (hn : n ≤ 2) :
    d ∣ r * (D*derivative p - L*p).coeff n := by
  rw [coeff_sub,mul_sub,coeff_mul,coeff_mul,Finset.mul_sum,Finset.mul_sum]
  apply dvd_sub
  · refine Finset.dvd_sum fun ⟨i,j⟩ he => ?_
    have hh : i+j = n := by simpa using he
    rw [coeff_derivative,mul_left_comm,← mul_assoc r]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (h j.succ (by omega)) _) _
  · refine Finset.dvd_sum fun ⟨i,j⟩ he => ?_
    have hh : i+j = n := by simpa using he
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (h j (by omega)) _

theorem moments {a b : ℕ} {u v r d : A}
    (h : ∀ i ≤ 3, d ∣ r * (diff a b u v).coeff i) :
    (d ∣ r * (2*((a:A)*u+(b:A)*v))) ∧
    (d ∣ r * (-(2*((a:A)*u*v^2+(b:A)*v*u^2)))) := by
  obtain ⟨D,L,_,he⟩ := diff_deriv a b u v
  have h0 := coeff_small h D L (n := 0) (by decide)
  rw [he,mul_coeff_zero,bin_zero,mul_one,coeff_add,coeff_C_zero,mul_coeff_zero] at h0
  simp at h0
  refine ⟨h0,?_⟩
  have h2 := coeff_small h D L (n := 2) le_rfl
  rw [he,add_mul,coeff_add,coeff_C_mul,mul_right_comm (C _) (X^2),coeff_mul_X_pow',
    ite_eq_left le_rfl,Nat.sub_self,mul_coeff_zero,bin_zero,coeff_C_zero,mul_one,mul_add] at h2
  exact (dvd_add_right (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left h0 _)).mp h2

theorem factorial_bound {a b : ℕ} {u v r d : A}
    (h : ∀ i ≤ 3, d ∣ r * (diff a b u v).coeff i) (n : ℕ) :
    d ∣ (n.factorial:A) * (r*(diff a b u v).coeff n) := by
  obtain ⟨D,L,hD,he⟩ := diff_deriv a b u v
  obtain ⟨hx,hy⟩ := moments h
  rw [← coeff_C_mul]
  apply jet_dvd _ hD (L := L)
  · rw [derivative_C_mul, mul_left_comm D, mul_left_comm L, ← mul_sub, he,
      ← mul_assoc,mul_add,← mul_assoc,← map_mul,← map_mul]
    exact dvd_mul_of_dvd_left (dvd_add (map_dvd C hx) (dvd_mul_of_dvd_left (map_dvd C hy) _)) _
  · rw [coeff_C_mul,diff,coeff_sub,bin_zero,bin_zero,sub_self,mul_zero]

end

def rho : R := ⟨piC,pi_mem⟩

theorem rho_ne : rho ≠ 0 := fun he => pi_ne (congrArg Subtype.val he)

theorem factorial_dvd (n : ℕ) (hn : 5 ≤ n) :
    (n.factorial : R) ∣ rho^(n-4) := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hb := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 7 (by omega : n ≠ 0)
  have hle : 3*multiplicity 7 n.factorial ≤ n-4 := by
    norm_num at hb
    omega
  apply dvd_trans _ (pow_dvd_pow rho hle)
  refine ⟨⟨_,clear_nat _ (Nat.factorial_ne_zero n)⟩,Subtype.ext ?_⟩
  change piC^_ = ((n.factorial : R):K) * (piC^_ / (n.factorial:K))
  rw [Subring.coe_natCast,mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem diff_scale {A : Type} [CommRing A] (a b : ℕ) (u v r : A) (i : ℕ) :
    (diff a b (r*u) (r*v)).coeff i = (diff a b u v).coeff i * r^i := by
  rw [← comp_C_mul_X_coeff]
  congr 2
  simp only [diff,bin,neg_comp,sub_comp,add_comp,mul_comp,pow_comp,C_comp,X_comp,one_comp,
    map_mul,map_neg]
  ring

theorem diff_even {A : Type} [CommRing A] (a b : ℕ) (u v : A) {i : ℕ} (hi : Even i) :
    (diff a b u v).coeff i = 0 := by
  have h : bin a b (-u) (-v) = (bin a b u v).comp (C (-1)*X) := by
    simp only [bin,add_comp,mul_comp,pow_comp,C_comp,X_comp,one_comp,map_neg,map_one]
    ring
  rw [diff,h,coeff_sub,comp_C_mul_X_coeff,hi.neg_one_pow,mul_one,sub_self]

/-- After scaling by the uniformizer, all terms of degree at least five gain a digit. -/
theorem diff_high (a b : ℕ) (u v d : R)
    (h : ∀ i, d ∣ (diff a b (rho*u) (rho*v)).coeff i)
    {n : ℕ} (hn : 5 ≤ n) :
    d*rho ∣ (diff a b (rho*u) (rho*v)).coeff n := by
  have hh : ∀ i ≤ 3, d ∣ rho^3 * (diff a b u v).coeff i := by
    intro i hi
    specialize h i
    rw [diff_scale,mul_comm] at h
    exact h.trans (mul_dvd_mul_right (pow_dvd_pow rho hi) _)
  have he := factorial_bound hh n
  obtain ⟨c,hc⟩ := factorial_dvd n hn
  rw [diff_scale]
  have hpow : rho^n = (n.factorial:R)*c*rho^3*rho := by
    rw [← hc,← pow_add,← pow_succ,show n-4+3+1 = n by omega]
  rw [hpow,show (diff a b u v).coeff n * ((n.factorial:R)*c*rho^3*rho) =
    ((n.factorial:R)*(rho^3*(diff a b u v).coeff n))*c*rho by ring]
  exact mul_dvd_mul_right (dvd_mul_of_dvd_left he c) rho

end F711.LocalC
end

noncomputable section
namespace F711.LocalC
open Polynomial

abbrev inc : R →+* K := R.subtype
abbrev tr : R := ⟨t,t_mem⟩

theorem rho_eq : rho = 2 - tr := rfl

theorem red_exists : ∃ g : R →+* ZMod 7, ∀ x : R, g x = 0 ↔ rho ∣ x := by
  let I := Ideal.span ({rho} : Set R)
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let S := R ⧸ I
  let q := Ideal.Quotient.mk I
  have hq (x : R) : q x = 0 ↔ rho ∣ x :=
    (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton
  have ht : q tr = 2 := by
    have h := (hq rho).mpr dvd_rfl
    rw [rho_eq,map_sub,map_ofNat,sub_eq_zero] at h
    exact h.symm
  have h1 : q 1 ≠ 0 := by
    intro he
    obtain ⟨z,hz⟩ := (hq _).mp he
    exact one_not_disc (disc_iff.mpr ⟨z,z.prop,congrArg inc hz⟩)
  let : Nontrivial S := ⟨⟨q 1,0,h1⟩⟩
  have he : tr^3+tr^2-2*tr-1 = 0 := Subtype.ext cubic
  have h7 := congrArg q he
  rw [map_sub,map_sub,map_add,map_mul,map_ofNat,map_one,map_pow,map_pow,ht,map_zero] at h7
  let : CharP S 7 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr
    (by push_cast; linear_combination h7)
  let g := ZMod.castHom (dvd_refl 7) S
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d,hd,a,b,c,h⟩ := y.prop
    have h' : (d:R)*y = a+b*tr+c*tr^2 := by
      apply Subtype.ext
      push_cast
      exact h
    have hz := congrArg q h'
    rw [map_mul,map_intCast,map_add,map_add,map_mul,map_mul,map_pow,map_intCast,map_intCast,
      map_intCast,ht] at hz
    have hd' : g (d:ZMod 7) ≠ 0 := (map_ne_zero_iff g g.injective).mpr
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd)
    refine ⟨(d:ZMod 7)⁻¹ * (a+b*2+c*2^2), ?_⟩
    change g _ = q y
    have hh : g (d:ZMod 7) * q y = g (a+b*2+c*2^2) := by
      simp only [map_add,map_mul,map_intCast,map_ofNat,map_pow]
      exact hz
    rw [map_mul,← hh,← mul_assoc,← map_mul,inv_mul_cancel₀ (by
      exact mt (fun h => by rw [h,map_zero]) hd'),map_one,one_mul]
  let e := RingEquiv.ofBijective g ⟨g.injective,hs⟩
  refine ⟨e.symm.toRingHom.comp q,fun x => ?_⟩
  exact (map_eq_zero_iff e.symm e.symm.injective).trans (hq x)

def red := red_exists.choose
theorem red_zero (x : R) : red x = 0 ↔ rho ∣ x := red_exists.choose_spec x
theorem red_rho : red rho = 0 := (red_zero _).mpr dvd_rfl
theorem red_tr : red tr = 2 := by
  have h := red_rho
  rw [rho_eq,map_sub,map_ofNat,sub_eq_zero] at h
  exact h.symm

theorem separated {x : R} (h : ∀ m : ℕ, rho^m ∣ x) : x = 0 := by
  by_contra hn
  have hx : (x:K) ≠ 0 := fun he => hn (Subtype.ext he)
  obtain ⟨m,hm⟩ := clear (x:K)⁻¹
  obtain ⟨z,hz⟩ := h (m+1)
  have he : (x:K) = piC^(m+1)*(z:K) := congrArg inc hz
  apply one_not_disc
  refine disc_iff.mpr ⟨piC^m*(x:K)⁻¹*z,R.mul_mem hm z.prop,?_⟩
  field_simp
  rw [pow_succ] at he
  linear_combination he

theorem poly_red_zero (P : R[X]) : P.map red = 0 ↔ C rho ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro he i
    rw [← red_zero,← coeff_map,he,coeff_zero]
  · intro h
    ext i
    rw [coeff_map,coeff_zero,red_zero]
    exact h i

theorem poly_lift (P : K[X]) : ∃ m : ℕ, ∃ Q : R[X], Q.map inc = C piC^m * P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m,M,hM⟩ := hp
    obtain ⟨n,N,hN⟩ := hq
    refine ⟨m+n,C rho^n*M+C rho^m*N,?_⟩
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,
      show inc rho = piC from rfl,hM,hN]
    ring
  | monomial n a =>
    obtain ⟨m,h⟩ := clear a
    refine ⟨m,C (⟨piC^m*a,h⟩ : R)*X^n,?_⟩
    rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,← C_mul_X_pow_eq_monomial]
    change C (piC^m*a)*X^n = _
    rw [map_mul,map_pow,mul_assoc]

def lambdaC : R := 4*(tr^2+3*tr+2)

theorem red_lam : red lambdaC = -1 := by
  simp only [lambdaC,map_mul,map_add,map_ofNat,map_pow,red_tr]
  decide

theorem x_lift {x : K} {y : R} (h : OnC x (inc (rho*y))) :
    ∃ z : R, inc z = x ∧ red z = 1 := by
  obtain ⟨m,hm⟩ := clear x
  have he (n : ℕ) (z : R) (hz : inc z = piC^n*x) :
      lambdaC*z^11 = ((rho*y)^2-1)*(rho^n)^11 := by
    apply (show Function.Injective inc from fun _ _ he => Subtype.ext he)
    simp only [map_mul,map_pow,map_sub,map_one,hz,show inc rho = piC from rfl]
    unfold OnC at h
    rw [map_mul,show inc rho = piC from rfl] at h
    have hlam : inc lambdaC = 4*(t^2+3*t+2) := by
      simp only [lambdaC,map_mul,map_add,map_ofNat,map_pow,show inc tr = t from rfl]
    rw [hlam]
    linear_combination -(piC^n)^11*h
  suffices ∀ n : ℕ, ∀ z : R, inc z = piC^n*x → ∃ z : R, inc z = x ∧ red z = 1 from
    this m ⟨_,hm⟩ rfl
  intro n
  induction n with
  | zero =>
    intro z hz
    refine ⟨z,by simpa using hz,?_⟩
    have e := congrArg red (he 0 z hz)
    simp only [map_mul,map_pow,map_sub,map_one,red_lam,red_rho,zero_mul,pow_zero,one_pow] at e
    exact (by decide : ∀ z : ZMod 7, -1*z^11 = (0^2-1)*1 → z = 1) _ e
  | succ n ih =>
    intro z hz
    have e := congrArg red (he (n+1) z hz)
    simp [red_rho,red_lam] at e
    obtain ⟨w,hw⟩ := (red_zero z).mp (by let : Fact (Nat.Prime 7) := ⟨by decide⟩; exact eq_zero_of_pow_eq_zero e)
    apply ih w
    rw [hw,map_mul,show inc rho = piC from rfl,pow_succ',mul_assoc] at hz
    exact mul_left_cancel₀ pi_ne hz

theorem inc_inj : Function.Injective inc := fun _ _ he => Subtype.ext he

def pr : R[X] := 1+C lambdaC*X^11

theorem pr_inc : pr.map inc = c3 := by
  have hl : inc lambdaC = 4*(t^2+3*t+2) := by
    simp only [lambdaC,map_mul,map_add,map_ofNat,map_pow,show inc tr = t from rfl]
  rw [pr, Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,
    Polynomial.map_one,map_C,hl,c3]
theorem pr_red : pr.map red = 1-X^11 := by
  simp [pr,red_lam,sub_eq_add_neg]

theorem sq_zero {A : Type} [CommRing A] [IsDomain A] {a b p : A[X]}
    (hp : p.natDegree = 11) (he : a^2-p*b^2 = 0) : a = 0 ∧ b = 0 := by
  rw [sub_eq_zero] at he
  by_cases hb : b = 0
  · simp [hb] at he
    exact ⟨he,hb⟩
  have hn : p ≠ 0 := fun h => by simp [h] at hp
  have hm := congrArg natDegree he
  rw [natDegree_mul hn (pow_ne_zero _ hb),natDegree_pow,natDegree_pow,hp] at hm
  omega

theorem integral_AB {A B : K[X]} {D : R[X]}
    (he : A^2-c3*B^2 = D.map inc) :
    ∃ a b : R[X], a.map inc = A ∧ b.map inc = B ∧ a^2-pr*b^2 = D := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have aux (n : ℕ) (a b : R[X]) (ha : a.map inc = C piC^n*A)
      (hb : b.map inc = C piC^n*B) :
      a^2-pr*b^2 = (C rho^n)^2*D := by
    apply Polynomial.map_injective inc inc_inj
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      pr_inc,map_C,show inc rho = piC from rfl,ha,hb,← he]
    ring
  suffices ∀ n : ℕ, ∀ a b : R[X], a.map inc = C piC^n*A → b.map inc = C piC^n*B →
      ∃ a b : R[X], a.map inc = A ∧ b.map inc = B ∧ a^2-pr*b^2 = D by
    obtain ⟨m,a,ha⟩ := poly_lift A
    obtain ⟨n,b,hb⟩ := poly_lift B
    refine this (m+n) (C rho^n*a) (C rho^m*b) ?_ ?_ <;>
      simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,show inc rho = piC from rfl,ha,hb] <;>
      ring
  intro n
  induction n with
  | zero =>
    intro a b ha hb
    exact ⟨a,b,by simpa using ha,by simpa using hb,by simpa using aux 0 a b ha hb⟩
  | succ n ih =>
    intro a b ha hb
    have h := congrArg (Polynomial.map red) (aux _ a b ha hb)
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,pr_red,map_C,
      red_rho,map_zero,zero_pow (Nat.succ_ne_zero _),zero_mul] at h
    have hp : (1-X^11 : (ZMod 7)[X]).natDegree = 11 := by
      rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X_pow]
    obtain ⟨h1,h2⟩ := sq_zero hp h
    obtain ⟨a',ha'⟩ := (poly_red_zero _).mp h1
    obtain ⟨b',hb'⟩ := (poly_red_zero _).mp h2
    rw [ha',Polynomial.map_mul,map_C,show inc rho = piC from rfl,pow_succ',mul_assoc] at ha
    rw [hb',Polynomial.map_mul,map_C,show inc rho = piC from rfl,pow_succ',mul_assoc] at hb
    exact ih a' b' (mul_left_cancel₀ (C_ne_zero.mpr pi_ne) ha)
      (mul_left_cancel₀ (C_ne_zero.mpr pi_ne) hb)

end F711.LocalC
end

noncomputable section
namespace F711.LocalC
open Polynomial

section
variable {A B : Type} [CommRing A] [CommRing B]

abbrev Ext (p : A[X]) := QuadraticAlgebra A[X] p 0
abbrev alg (p : A[X]) := algebraMap A[X] (Ext p)
abbrev om (p : A[X]) : Ext p := QuadraticAlgebra.omega

def ev (p : A[X]) : A[X] →+* Ext p :=
  eval₂RingHom ((alg p).comp C) (om p)

theorem evX (p : A[X]) : ev p X = om p := by simp [ev]
theorem evC (p : A[X]) (x : A) : ev p (C x) = alg p (C x) := by simp [ev]

theorem ev_map (p q : A[X]) (g : A →+* B) :
    (ev p q).re.map g = (ev (p.map g) (q.map g)).re ∧
    (ev p q).im.map g = (ev (p.map g) (q.map g)).im := by
  induction q using Polynomial.induction_on with
  | C x => simp [evC,alg]
  | add q r hq hr => simp [hq,hr]
  | monomial n a h =>
    rw [pow_succ,← mul_assoc]
    generalize C a * X ^ n = q at h ⊢
    simp only [map_mul,evX,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      Polynomial.map_mul,map_X,QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega,mul_one,mul_zero,zero_mul,add_zero,zero_add,h.1,h.2,om]
    exact ⟨trivial,trivial⟩

def rev (p : A[X]) (n : ℕ) (q : A[X]) := ev p (reflect n q)

theorem rev_map (p q : A[X]) (n : ℕ) (g : A →+* B) :
    (rev p n q).re.map g = (rev (p.map g) n (q.map g)).re ∧
    (rev p n q).im.map g = (rev (p.map g) n (q.map g)).im := by
  unfold rev
  rw [reflect_map]
  exact ev_map p _ g

theorem rev_scale (p q : A[X]) (n : ℕ) (r : A) :
    (rev p n (C r*q)).im = C r*(rev p n q).im := by
  simp [rev,reflect_C_mul,evC,alg]

theorem rev_add (p q z : A[X]) (n : ℕ) :
    rev p n (q+z) = rev p n q + rev p n z := by
  simp [rev,reflect_add]

theorem rev_sub (p q z : A[X]) (n : ℕ) :
    rev p n (q-z) = rev p n q - rev p n z := by
  rw [eq_sub_iff_add_eq,← rev_add,sub_add_cancel]

theorem bin_rev (p : A[X]) (a b : ℕ) (u v : A) :
    rev p (a+b) (bin a b u v) =
      (om p+alg p (C u))^a*(om p+alg p (C v))^b := by
  have h (n : ℕ) (x : A) : ((1+C x*X)^n).natDegree ≤ n := by
    have hh : (1+C x*X).natDegree ≤ 1 := by compute_degree!
    exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left n hh)
  have h1 (x : A) : reflect 1 (1+C x*X) = X+C x := by
    rw [reflect_add,reflect_one,reflect_C_mul,show reflect 1 (X : A[X]) = 1 from by
      simpa only [pow_one,revAt_le le_rfl,Nat.sub_self,pow_zero] using (reflect_monomial (R := A) 1 1)]
    simp
  have hr (n : ℕ) (x : A) : reflect n ((1+C x*X)^n) = (X+C x)^n := by
    induction n with
    | zero => simp [reflect_one]
    | succ n ih =>
      rw [pow_succ,pow_succ,reflect_mul _ _ (h n x) (by compute_degree! : (1+C x*X).natDegree ≤ 1),ih,h1]
  unfold rev bin
  rw [reflect_mul _ _ (h a u) (h b v),hr,hr]
  simp only [map_mul,map_pow,map_add,evX,evC]

theorem om_even (p : A[X]) (d : ℕ) : om p^(2*d) = alg p (p^d) := by
  rw [pow_mul,map_pow]
  have h : om p^2 = alg p p := by rw [sq]; exact QuadraticAlgebra.omega_mul_omega_eq_mk
  rw [h]

theorem rev_odd (p : A[X]) {d : ℕ} (hd : 2 ≤ d) (l m : A) :
    (rev p (2*d) (C l*X+C m*X^3)).im = C l*p^(d-1)+C m*p^(d-2) := by
  have aux (n k : ℕ) (a : A) (he : 2*d = n+(2*k+1)) :
      (rev p (2*d) (C a*X^n)).im = C a*p^k := by
    unfold rev
    rw [reflect_C_mul_X_pow,revAt_le (by omega),show 2*d-n = 2*k+1 by omega,
      map_mul,evC,map_pow,evX,pow_succ,om_even]
    simp only [QuadraticAlgebra.im_mul,alg,om]; simp [-map_pow]
  rw [rev_add,QuadraticAlgebra.im_add,← aux 1 (d-1) l (by omega),pow_one,
    aux 3 (d-2) m (by omega)]

def both (a b : ℕ) (u v : A) := bin a b u v + bin a b (-u) (-v)

theorem rev_both (p : A[X]) {a b d : ℕ} (h : a+b = 2*d) :
    (rev p (a+b) (both a b 0 0)).re = 2*p^d := by
  unfold both
  rw [neg_zero,rev_add,bin_rev]
  rw [map_zero, map_zero, add_zero, ← pow_add,h,om_even,QuadraticAlgebra.re_add, two_mul]
  rfl

theorem bin_map (g : A →+* B) (a b : ℕ) (u v : A) :
    (bin a b u v).map g = bin a b (g u) (g v) := by simp [bin]

end

theorem reduced_diff (a b : ℕ) (u v : R) (d : R) (hd : d ≠ 0) (Q : R[X])
    (h : diff a b (rho*u) (rho*v) = C d*Q) :
    ∃ l m : ZMod 7, Q.map red = C l*X + C m*X^3 := by
  have he (i : ℕ) : (diff a b (rho*u) (rho*v)).coeff i = d * Q.coeff i := by rw [h,coeff_C_mul]
  refine ⟨red (Q.coeff 1),red (Q.coeff 3),?_⟩
  ext i
  rw [coeff_map,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X]
  by_cases h1 : i = 1
  · simp [h1]
  by_cases h3 : i = 3
  · simp [h3]
  simp only [h3,Ne.symm h1,ite_false,mul_zero,add_zero]
  by_cases hi : Even i
  · have hz := he i
    rw [diff_even _ _ _ _ hi] at hz
    rw [(mul_eq_zero.mp hz.symm).resolve_left hd,map_zero]
  have hi' : 5 ≤ i := by rw [Nat.even_iff] at hi; omega
  have hu := diff_high a b u v d (fun j => ⟨_,he j⟩) hi'
  rw [he,mul_dvd_mul_iff_left hd] at hu
  exact (red_zero _).mpr hu

end F711.LocalC
end

noncomputable section
namespace F711.LocalC
open Polynomial

abbrev F := ZMod 7
local instance primeFact : Fact (Nat.Prime 7) := ⟨by decide⟩

def Z : F[X] := X-1
def P : F[X] := 1-X^11

theorem zprime : Prime Z := by simpa [Z] using prime_X_sub_C (1:F)

theorem zroot (f : F[X]) : Z ∣ f ↔ eval 1 f = 0 := by
  simpa [Z,IsRoot] using (dvd_iff_isRoot (p := f) (a := (1:F)))

theorem factorP : ∃ U : F[X], P = Z*U ∧ ¬ Z ∣ U := by
  obtain ⟨U,hU⟩ := (zroot P).mpr (by simp [P])
  refine ⟨U,hU,?_⟩
  intro hd
  have he := congrArg (fun p : F[X] => eval 1 (derivative p)) hU
  simp [P,Z,derivative_pow,(zroot U).mp hd] at he
  revert he
  decide

theorem low_deg {d : ℕ} {B : F[X]} (hb : B = 0 ∨ B.natDegree < d)
    (h : Z^d ∣ B) : B = 0 := by
  by_contra hn
  have he := natDegree_le_of_dvd h hn
  rw [natDegree_pow,show Z.natDegree = 1 from by simpa [Z] using natDegree_X_sub_C (1:F),mul_one] at he
  exact (not_lt.mpr he) (hb.resolve_left hn)

theorem short_zero {d : ℕ} (hd : 2 ≤ d) {l m : F}
    (h : Z^d ∣ C l*P^(d-1) + C m*P^(d-2)) : l = 0 ∧ m = 0 := by
  obtain ⟨U,hu,hnu⟩ := factorP
  have hp : Z^2 ∣ C l*P+C m := by
    rw [show d-1 = d-2+1 by omega,pow_succ',← mul_assoc,← add_mul,hu,mul_pow,
      mul_comm _ (Z^_*_),mul_assoc] at h
    have hp := (pow_dvd_pow Z (by omega : d-2+2 ≤ d)).trans h
    rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ zprime.ne_zero)] at hp
    rw [hu]
    exact zprime.pow_dvd_of_dvd_mul_left 2 (fun hv => hnu (zprime.dvd_of_dvd_pow hv)) hp
  have hm := (zroot _).mp ((dvd_pow_self Z (by decide : 2 ≠ 0)).trans hp)
  simp [P] at hm
  rw [hm,map_zero,add_zero,hu,mul_left_comm,sq,mul_dvd_mul_iff_left zprime.ne_zero] at hp
  have hl := (zroot _).mp ((zprime.dvd_or_dvd hp).resolve_right hnu)
  exact ⟨by simpa using hl,hm⟩

/-- The degree bound eliminates B first. The two remaining terms have distinct orders at Z. -/
theorem short_obstruction {d : ℕ} (hd : 2 ≤ d) {A B : F[X]} {l m : F}
    (ha : A^2 = (Z^d)^2)
    (hb : B = 0 ∨ B.natDegree < d-2)
    (h : Z^(2*d) ∣ A * (C l*P^(d-1)+C m*P^(d-2)) + B*(2*P^d)) :
    B = 0 ∧ l = 0 ∧ m = 0 := by
  have ha' := sq_eq_sq_iff_eq_or_eq_neg.mp ha
  obtain ⟨U,hu,hnu⟩ := factorP
  have hd1 : Z^d ∣ A := by rcases ha' with e|e <;> simp [e]
  have hd2 : Z^(d-2) ∣ C l*P^(d-1)+C m*P^(d-2) := by
    have hz : Z ∣ P := ⟨U,hu⟩
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow Z (by omega : d-2 ≤ d-1)).trans
      (pow_dvd_pow_of_dvd hz _)) _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz _) _)
  have he := (pow_dvd_pow Z (by omega : d+(d-2) ≤ 2*d)).trans h
  rw [pow_add,dvd_add_right (mul_dvd_mul hd1 hd2),hu,mul_pow,
    mul_left_comm (2:F[X]),mul_left_comm B,mul_dvd_mul_iff_left (pow_ne_zero _ zprime.ne_zero)] at he
  have h2 : ¬ Z ∣ (2:F[X]) := by
    rw [zroot,eval_ofNat]
    decide
  have hb' : B = 0 := low_deg hb (zprime.pow_dvd_of_dvd_mul_right _
    (fun hv => (zprime.dvd_or_dvd hv).elim h2 (fun hv' => hnu (zprime.dvd_of_dvd_pow hv'))) he)
  refine ⟨hb',short_zero hd ?_⟩
  rw [hb',zero_mul,add_zero,two_mul,pow_add] at h
  rcases ha' with e|e
  · rwa [e,mul_dvd_mul_iff_left (pow_ne_zero _ zprime.ne_zero)] at h
  · rwa [e,neg_mul,dvd_neg,mul_dvd_mul_iff_left (pow_ne_zero _ zprime.ne_zero)] at h

theorem first_step {d : ℕ} (hd : 2 ≤ d) {B : F[X]}
    (hb : B = 0 ∨ B.natDegree < d-2)
    (h : Z^(2*d) ∣ B*(2*P^d)) : B = 0 := by
  refine (short_obstruction (A := Z^d) (l := 0) (m := 0) hd rfl hb ?_).1
  simpa using h

theorem lower (x : R[X]) {k : ℕ} (hx : x.natDegree < k) :
    (x.map red).natDegree < k := lt_of_le_of_lt natDegree_map_le hx

theorem both_red {a b d : ℕ} (he : a+b = 2*d) (u v : R) :
    (rev pr (a+b) (both a b (rho*u) (rho*v))).re.map red = 2*P^d := by
  rw [(rev_map _ _ _ _).1,pr_red]
  simp only [both,Polynomial.map_add,bin_map,map_neg,map_mul,red_rho,zero_mul]
  exact rev_both P he

/-- Induct on the common precision of B and the odd polynomial. -/
theorem difference_zero {a b d : ℕ} (hd : 2 ≤ d) (he : a+b = 2*d) (u v : R)
    {A B D : R[X]} (hmon : D.Monic) (hD : D.map red = Z^(2*d))
    (hA : A^2-pr*B^2 = D) (hB : B = 0 ∨ B.natDegree < d-2)
    (h : D ∣ A*(rev pr (a+b) (diff a b (rho*u) (rho*v))).im +
      B*(rev pr (a+b) (both a b (rho*u) (rho*v))).re) :
    diff a b (rho*u) (rho*v) = 0 := by
  have hB0 : B.map red = 0 := by
    apply first_step hd (by
      rcases hB with hB|hB
      · exact Or.inl (by rw [hB,Polynomial.map_zero])
      · exact Or.inr (lower B hB))
    have hm := Polynomial.map_dvd red h
    have hq : (diff a b (rho*u) (rho*v)).map red = 0 := by
      simp [diff,bin_map,red_rho]
    rw [hD,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,(rev_map _ _ _ _).2,
      hq,both_red he] at hm
    simpa [rev] using hm
  have hA0 : (A.map red)^2 = (Z^d)^2 := by
    have hm := congrArg (Polynomial.map red) hA
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      hB0,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,hD,Nat.mul_comm 2 d,pow_mul] at hm
    exact hm
  have all (n : ℕ) : C (rho^n) ∣ B ∧ C (rho^n) ∣ diff a b (rho*u) (rho*v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨T,hT⟩,⟨Q,hQ⟩⟩ := ih
      have hn := pow_ne_zero n rho_ne
      have ht : T.map red = 0 ∨ (T.map red).natDegree < d-2 := by
        rw [hT,natDegree_C_mul hn] at hB
        rcases hB with h0|hdeg
        · rw [(mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr hn),Polynomial.map_zero]
          exact Or.inl rfl
        exact Or.inr (lower T hdeg)
      have ht' : D ∣ A*(rev pr (a+b) Q).im + T*(rev pr (a+b) (both a b (rho*u) (rho*v))).re := by
        rw [hT,hQ,rev_scale,mul_left_comm A, mul_assoc (C _) T,← mul_add] at h
        apply (Polynomial.map_dvd_map inc inc_inj hmon).mp
        have h' := Polynomial.map_dvd inc h
        rw [Polynomial.map_mul,map_C] at h'
        exact (isUnit_iff_ne_zero.mpr (mt (map_eq_zero_iff inc inc_inj).mp hn) |>.map C
          |>.dvd_mul_left).mp h'
      obtain ⟨l,m,hl⟩ := reduced_diff a b u v _ hn Q hQ
      have hm := Polynomial.map_dvd red ht'
      rw [hD,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,(rev_map _ _ _ _).2,
        hl,he,rev_odd _ hd] at hm
      rw [← he,both_red he,pr_red,he] at hm
      obtain ⟨hT0,hl0,hm0⟩ := short_obstruction hd hA0 ht hm
      have hQ0 : Q.map red = 0 := by rw [hl,hl0,hm0]; simp
      rw [pow_succ,map_mul,hT,hQ]
      exact ⟨mul_dvd_mul_left _ ((poly_red_zero T).mp hT0),
        mul_dvd_mul_left _ ((poly_red_zero Q).mp hQ0)⟩
  ext i
  have hz : (diff a b (rho*u) (rho*v)).coeff i = 0 := by
    apply separated
    intro m
    have hq := (all m).2
    rw [C_dvd_iff_dvd_coeff] at hq
    exact hq i
  rw [hz,coeff_zero]

theorem diff_unique {a b : ℕ} (hab : 0 < a+b) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : diff a b u v = 0) : u^2 = v^2 := by
  have he := moments (a := a) (b := b) (u := u) (v := v) (d := 0) (r := 1)
    (by simp [h])
  simp only [zero_dvd_iff,one_mul,neg_eq_zero,mul_eq_zero,show (2:K) ≠ 0 by norm_num,
    false_or] at he
  by_contra hn
  have h1 : (a:K)*u*(u^2-v^2) = 0 := by linear_combination u^2*he.1 - he.2
  have h2 : (b:K)*v*(u^2-v^2) = 0 := by linear_combination he.2 - v^2*he.1
  have ha := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
    (sub_ne_zero.mpr hn))).resolve_right hu
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right
    (sub_ne_zero.mpr hn))).resolve_right hv
  norm_cast at ha hb
  omega

theorem polynomial_result {a b d : ℕ} (hd : 2 ≤ d) (he : a+b = 2*d) {x z u v : K}
    (hx : OnC x u) (hz : OnC z v) (hu : u ≠ 0) (hv : v ≠ 0)
    (hd1 : Disc u) (hd2 : Disc v) {A B : K[X]}
    (hA : A^2-c3*B^2 = (X-C x)^a*(X-C z)^b)
    (hB : B = 0 ∨ B.natDegree < d-2)
    (h : (X-C x)^a*(X-C z)^b ∣ A*(rev c3 (a+b) (diff a b u v)).im +
      B*(rev c3 (a+b) (both a b u v)).re) : u^2 = v^2 := by
  obtain ⟨s,hs,rfl⟩ := disc_iff.mp hd1
  obtain ⟨t',ht,rfl⟩ := disc_iff.mp hd2
  let U : R := ⟨s,hs⟩
  let V : R := ⟨t',ht⟩
  obtain ⟨x',hxx,hrx⟩ := x_lift (y := U) hx
  obtain ⟨z',hzz,hrz⟩ := x_lift (y := V) hz
  let D := (X-C x')^a*(X-C z')^b
  have hmon : D.Monic := ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)
  have hred : D.map red = Z^(2*d) := by simp [D,Z,hrx,hrz,← pow_add,he]
  have hinc : D.map inc = (X-C x)^a*(X-C z)^b := by simp [D,hxx,hzz]
  obtain ⟨A',B',ha,hb,hD⟩ := integral_AB (hA.trans hinc.symm)
  have hb' : B' = 0 ∨ B'.natDegree < d-2 := by
    rw [← hb,natDegree_map_eq_of_injective inc_inj] at hB
    exact hB.imp_left fun h0 => Polynomial.map_injective inc inc_inj
      (h0.trans (Polynomial.map_zero inc).symm)
  have hmap : (diff a b (rho*U) (rho*V)).map inc = diff a b (piC*s) (piC*t') := by
    simp only [diff,Polynomial.map_sub,bin_map,map_neg,map_mul]; rfl
  have hm := difference_zero hd he U V hmon hred hD hb' (by
    apply (Polynomial.map_dvd_map inc inc_inj hmon).mp
    rw [hinc,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,ha,hb,
      (rev_map _ _ _ _).2,(rev_map _ _ _ _).1,pr_inc,hmap]
    simp only [both,Polynomial.map_add,bin_map,map_neg,map_mul]
    exact h)
  apply diff_unique (by omega : 0 < a+b) hu hv
  rw [← hmap,hm,Polynomial.map_zero]

end F711.LocalC
end

/- Ideal arithmetic adapted from the team's Part5Ideals and Part5Presentation.
Only squarefreeness and odd degree are needed for this class group argument. -/
noncomputable section
namespace F711.LocalC.Classes
open Polynomial Submodule.IsPrincipal
open scoped nonZeroDivisors

variable {p : K[X]}

theorem norm_formula (x : Coord p) :
    x.norm = x.re^2 - p*x.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem norm_ne (ho : Odd p.natDegree) {x : Coord p} (hx : x ≠ 0) :
    x.norm ≠ 0 := by
  intro h
  rw [norm_formula, sub_eq_zero] at h
  have hi : x.im ≠ 0 := by
    intro e
    have hr : x.re = 0 := by simpa [e] using h
    exact hx (QuadraticAlgebra.ext hr e)
  have hp : p ≠ 0 := by rintro rfl; simp at ho
  have hh := congrArg natDegree h
  rw [natDegree_mul hp (pow_ne_zero _ hi), natDegree_pow, natDegree_pow] at hh
  obtain ⟨n,hn⟩ := ho
  omega

theorem coord_domain (ho : Odd p.natDegree) : IsDomain (Coord p) := by
  let : NoZeroDivisors (Coord p) := by
    constructor
    intro x y e
    by_contra! hn
    apply mul_ne_zero (norm_ne ho hn.1) (norm_ne ho hn.2)
    rw [← map_mul, e, QuadraticAlgebra.norm_zero]
  exact NoZeroDivisors.to_isDomain _

theorem cancel_squarefree {R : Type*} [CommRing R] [IsDomain R] [GCDMonoid R]
    {d a b : R} (ha : Squarefree a) (h : d^2 ∣ a*b^2) : d ∣ b := by
  obtain ⟨m,n,hm,hn,hu⟩ := extract_gcd d b
  generalize gcd d b = g at hm hn
  by_cases hg : g = 0
  · rw [hn, hg, zero_mul]
    exact dvd_zero _
  have hr : IsRelPrime m n := fun _ hx hy => isUnit_of_dvd_unit (dvd_gcd hx hy) hu
  rw [hm, hn, mul_pow, mul_pow, mul_left_comm a,
    mul_dvd_mul_iff_left (pow_ne_zero _ hg)] at h
  have ht : m^2 ∣ a := hr.pow.dvd_of_dvd_mul_right h
  have hmu : IsUnit m := ha m (by simpa only [sq] using ht)
  rw [hm,hn]
  exact mul_dvd_mul_left _ hmu.dvd

abbrev base (p : K[X]) := algebraMap K[X] (Coord p)

def conjIdeal (I : Ideal (Coord p)) : Ideal (Coord p) :=
  I.comap (QuadraticAlgebra.starAlgEquiv : Coord p ≃ₐ[K[X]] Coord p).toRingEquiv.toRingHom

theorem conj_mem {I : Ideal (Coord p)} {x : Coord p} :
    x ∈ conjIdeal I ↔ star x ∈ I := Iff.rfl

theorem norm_product (I : Ideal (Coord p)) {x : Coord p} (hx : x ∈ I) :
    base p x.norm ∈ I * conjIdeal I := by
  rw [base, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact Ideal.mul_mem_mul hx (conj_mem.mpr (by rw [star_star]; exact hx))

/-- For the odd degree models in characteristic zero the product with the conjugate
is generated by a polynomial, even at a branch prime. -/
theorem conjugate_principal (hs : Squarefree p) (I : Ideal (Coord p)) :
    ∃ d : K[X], I * conjIdeal I = Ideal.span {base p d} := by
  let P := I * conjIdeal I
  let d := generator (P.comap (base p))
  have hd (a : K[X]) : base p a ∈ P ↔ d ∣ a := mem_iff_generator_dvd (P.comap (base p))
  refine ⟨d, le_antisymm (Ideal.mul_le.mpr ?_)
    (by rw [Ideal.span_singleton_le_iff_mem]; exact (hd d).mpr dvd_rfl)⟩
  intro x hx y hy
  let z := x*y
  have hy' := conj_mem.mp hy
  have hsx : star x ∈ conjIdeal I := conj_mem.mpr (by rw [star_star]; exact hx)
  have ht : d ∣ z.trace := by
    apply (hd _).mp
    rw [base, QuadraticAlgebra.algebraMap_trace_eq_add_star]
    apply P.add_mem (Ideal.mul_mem_mul hx hy)
    rw [show star z = star y * star x from star_mul x y]
    exact Ideal.mul_mem_mul hy' hsx
  rw [QuadraticAlgebra.trace_def, zero_mul, add_zero] at ht
  have h2 : IsUnit (2 : K[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0)).map C
  have hr : d ∣ z.re := by
    exact ht.trans (by simpa only [one_mul] using mul_dvd_mul (h2.dvd : (2:K[X]) ∣ 1) (dvd_refl z.re))
  have hn : d^2 ∣ z.norm := by
    have hx' := (hd _).mp (norm_product I hx)
    have hy'' := (hd _).mp (norm_product I hy')
    rw [QuadraticAlgebra.norm_star] at hy''
    rw [sq, show z = x*y from rfl, map_mul]
    exact mul_dvd_mul hx' hy''
  rw [norm_formula] at hn
  have hi : d ∣ z.im := cancel_squarefree hs ((dvd_sub_right (pow_dvd_pow_of_dvd hr 2)).mp hn)
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hi
  rw [Ideal.mem_span_singleton]
  refine ⟨⟨a,b⟩, QuadraticAlgebra.ext ?_ ?_⟩
  · change z.re = d*a+p*0*b
    rw [ha]; ring
  · change z.im = d*b+0*a+0*0*b
    rw [hb]; ring

open FractionalIdeal in
theorem coord_dedekind (ho : Odd p.natDegree) (hs : Squarefree p) :
    IsDedekindDomain (Coord p) := by
  let : IsDomain (Coord p) := coord_domain ho
  let F := FractionRing (Coord p)
  apply (isDedekindDomain_iff_mul_inv_cancel (K := F)).mpr
  intro I hi
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit F).mpr
  obtain ⟨a,J,ha,hJ⟩ := exists_eq_spanSingleton_mul I
  have hj : J ≠ ⊥ := by
    intro h
    apply hi
    rw [hJ,h,coeIdeal_bot,mul_zero]
    rfl
  obtain ⟨d,he⟩ := conjugate_principal hs J
  have hd : base p d ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at he
    apply hj
    apply le_antisymm _ bot_le
    intro x hx
    have hh := norm_product J hx
    rw [he, Submodule.mem_bot] at hh
    exact by_contra fun h => norm_ne ho h (congrArg QuadraticAlgebra.re hh)
  have hu (r : Coord p) (hr : r ≠ 0) : IsUnit (algebraMap (Coord p) F r) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hr)
  rw [hJ]
  refine IsUnit.mul (((hu a ha).inv).map (spanSingleton (Coord p)⁰)) ?_
  apply isUnit_of_mul_isUnit_left (y := (conjIdeal J : FractionalIdeal (Coord p)⁰ F))
  rw [← coeIdeal_mul, he, coeIdeal_span_singleton]
  exact (hu _ hd).map (spanSingleton (Coord p)⁰)

theorem c3_degree : c3.natDegree = 11 := by
  have h : inc lambdaC ≠ 0 := by
    intro he
    have h0 := (map_eq_zero_iff inc inc_inj).mp he
    have hh := red_lam
    rw [h0,map_zero] at hh
    revert hh
    decide
  rw [← pr_inc,pr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
    map_C,Polynomial.map_pow,map_X]
  have hn : (C (inc lambdaC)*X^11).natDegree = 11 := by
    rw [natDegree_C_mul h,natDegree_X_pow]
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hn]; simp),hn]

theorem c3_ne : c3 ≠ 0 := by
  intro h
  have hd := c3_degree
  simp [h] at hd

theorem c3_dedekind : IsDedekindDomain (Coord c3) := by
  apply coord_dedekind (by rw [c3_degree]; decide)
  apply Polynomial.Separable.squarefree
  refine ⟨1,C (-(11:K)⁻¹)*X,?_⟩
  have hu : C (-(11:K)⁻¹) * 11 = (-1:K[X]) := by
    rw [← map_ofNat (C : K →+* K[X]) 11,← map_mul]
    norm_num
  simp only [c3,derivative_add,derivative_one,derivative_C_mul,derivative_pow,
    derivative_X,mul_one,zero_add,show 11-1 = (10:ℕ) from rfl]
  push_cast
  rw [map_ofNat]
  linear_combination C (4*(t^2+3*t+2))*X^11*hu

def cls (I : Ideal (Coord p)) : Jac p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of I)

theorem cls_principal (x : Coord p) : cls (Ideal.span {x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr ⟨x,rfl⟩))

theorem cls_mul {I J : Ideal (Coord p)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    cls (I*J) = cls I + cls J := by
  apply sub_eq_iff_eq_add.mp
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk
    (FreeAbelianGroup.of (I*J) - FreeAbelianGroup.of J - FreeAbelianGroup.of I) = (0 : Jac p)
  rw [mul_comm I J]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (Or.inl ⟨J,I,hj,hi,rfl⟩))

variable [IsDedekindDomain (Coord p)]

open Classical in
def idealClass (I : Ideal (Coord p)) : Additive (ClassGroup (Coord p)) :=
  if h : I ≠ 0 then Additive.ofMul (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩)
  else 0

theorem idealClass_nz (I : (Ideal (Coord p))⁰) :
    idealClass I.val = Additive.ofMul (ClassGroup.mk0 I) := by
  rw [idealClass, dite_eq_left (mem_nonZeroDivisors_iff_ne_zero.mp I.prop)]

theorem idealClass_mul {I J : Ideal (Coord p)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    idealClass (I*J) = idealClass I + idealClass J := by
  let A : (Ideal (Coord p))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  let B : (Ideal (Coord p))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩
  change idealClass (A*B).val = idealClass A.val + idealClass B.val
  rw [idealClass_nz (A*B),idealClass_nz A,idealClass_nz B,map_mul,ofMul_mul]

theorem idealClass_principal (x : Coord p) : idealClass (Ideal.span {x}) = 0 := by
  by_cases h : Ideal.span {x} = (0 : Ideal (Coord p))
  · rw [idealClass,dite_eq_right (not_not.mpr h)]
  rw [idealClass,dite_eq_left h,ofMul_eq_zero,ClassGroup.mk0_eq_one_iff]
  exact ⟨x,rfl⟩

def toClass : Jac p →+ Additive (ClassGroup (Coord p)) :=
  QuotientAddGroup.lift (relations p) (FreeAbelianGroup.lift idealClass) (by
    rw [relations, AddSubgroup.closure_le]
    rintro D (⟨I,J,hi,hj,rfl⟩ | ⟨a,rfl⟩)
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,map_sub,map_sub]
      simp only [FreeAbelianGroup.lift_apply_of,idealClass_mul hi hj]
      abel
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,FreeAbelianGroup.lift_apply_of,idealClass_principal])

theorem toClass_cls (I : (Ideal (Coord p))⁰) :
    toClass (cls I.val) = Additive.ofMul (ClassGroup.mk0 I) := by
  rw [cls,toClass,QuotientAddGroup.lift_mk',FreeAbelianGroup.lift_apply_of,idealClass_nz]

end F711.LocalC.Classes
end

noncomputable section
namespace F711.LocalC
open Polynomial Classes
open scoped nonZeroDivisors

local instance curveDD : IsDedekindDomain (Coord c3) := c3_dedekind

abbrev A3 := Coord c3
abbrev bc := alg c3
def lin (x : K) := bc (X-C x)
def vert (y : K) := om c3-bc (C y)
def pt (x y : K) : Ideal A3 := Ideal.span {lin x,vert y}

theorem pt_cls (x y : K) : cls (pt x y) = abel c3 x y := by
  have he : vert y = (⟨-C y,1⟩ : A3) := by
    apply QuadraticAlgebra.ext <;> simp [vert,om,bc,alg]
  rw [pt,he]
  rfl

theorem lin_mem (x y : K) : lin x ∈ pt x y := Ideal.subset_span (by simp)
theorem vert_mem (x y : K) : vert y ∈ pt x y := Ideal.subset_span (by simp)

theorem pt_ne (x y : K) : pt x y ≠ 0 := by
  intro h0
  have h := lin_mem x y
  rw [h0] at h
  exact X_sub_C_ne_zero x (congrArg QuadraticAlgebra.re (show lin x = 0 from h))

theorem pt_prod {x y : K} (h : OnC x y) (hy : y ≠ 0) :
    pt x y * pt x (-y) = Ideal.span {lin x} := by
  have hprod : vert y * vert (-y) = bc (c3-C (y^2)) := by
    have hsq : om c3 * om c3 = bc c3 := QuadraticAlgebra.omega_mul_omega_eq_mk
    unfold vert
    rw [map_neg,map_neg,map_sub,map_pow,map_pow]
    linear_combination hsq
  have hd : X-C x ∣ c3-C (y^2) := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,c3,eval_add,eval_one,eval_mul,
      eval_C,eval_pow,eval_X,sub_eq_zero]
    exact h.symm
  apply le_antisymm
  · rw [pt,pt,Ideal.span_pair_mul_span_pair,Ideal.span_le]
    rintro z (rfl|rfl|rfl|hz)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · rw [Set.mem_singleton_iff] at hz
      rw [hz,hprod,SetLike.mem_coe,Ideal.mem_span_singleton]
      exact map_dvd bc hd
  rw [Ideal.span_singleton_le_iff_mem]
  let I := pt x y * pt x (-y)
  have hm : lin x * vert (-y) - vert y * lin x ∈ I :=
    I.sub_mem (Ideal.mul_mem_mul (lin_mem x y) (vert_mem x (-y)))
      (Ideal.mul_mem_mul (vert_mem x y) (lin_mem x (-y)))
  have e : lin x * vert (-y) - vert y * lin x = bc (C (2*y))*lin x := by
    unfold vert
    rw [map_neg,map_neg,map_mul,map_mul,map_ofNat,map_ofNat]
    ring
  rw [e] at hm
  have hu : IsUnit (bc (C (2*y))) :=
    ((isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hy)).map C).map bc
  exact (I.unit_mul_mem_iff_mem hu).mp hm

theorem pt_bar (x y : K) : (pt x y).map starRingAut = pt x (-y) := by
  have he : starRingAut (vert y) = -vert (-y) := by
    change star (vert y) = _
    apply QuadraticAlgebra.ext <;> simp [vert,om,bc,alg]
  have hl : starRingAut (lin x) = lin x := by
    change star (lin x) = _
    apply QuadraticAlgebra.ext <;> simp [lin,bc,alg]
  rw [pt,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,he,hl,Ideal.span_pair_neg]
  rfl

theorem negate {x y : K} (h : OnC x y) (hy : y ≠ 0) :
    abel c3 x (-y) = -abel c3 x y := by
  rw [← pt_cls,← pt_cls,eq_neg_iff_add_eq_zero,add_comm,
    ← cls_mul (pt_ne x y) (pt_ne x (-y)),pt_prod h hy,cls_principal]

theorem select_sign (a : ℤ) {x y : K} (h : OnC x y) (hy : y ≠ 0) :
    ∃ u : K, (u = y ∨ u = -y) ∧ a.natAbs • abel c3 x u = a • abel c3 x y := by
  rcases le_total 0 a with ha|ha
  · exact ⟨y,Or.inl rfl,by rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg ha]⟩
  · refine ⟨-y,Or.inr rfl,?_⟩
    rw [negate h hy,← natCast_zsmul,Int.natCast_natAbs,abs_of_nonpos ha,neg_smul,smul_neg,neg_neg]

theorem pt_pow (a : ℕ) (x y : K) : cls (pt x y ^ a) = a • abel c3 x y := by
  induction a with
  | zero => simpa using cls_principal (1:A3)
  | succ n ih =>
    rw [pow_succ,cls_mul (pow_ne_zero _ (pt_ne x y)) (pt_ne x y),ih,pt_cls,succ_nsmul]

theorem principal {x y z w : K} {a b : ℕ}
    (h : a • abel c3 x y + b • abel c3 z w = 0) :
    ∃ f : A3, pt x y^a * pt z w^b = Ideal.span {f} := by
  let I : (Ideal A3)⁰ := ⟨_,mem_nonZeroDivisors_of_ne_zero
    (mul_ne_zero (pow_ne_zero a (pt_ne x y)) (pow_ne_zero b (pt_ne z w)))⟩
  have hI : cls I.val = 0 := by
    change cls (pt x y^a * pt z w^b) = 0
    rw [cls_mul (pow_ne_zero _ (pt_ne x y)) (pow_ne_zero _ (pt_ne z w)),
      pt_pow,pt_pow,h]
  have hc := congrArg toClass hI
  rw [toClass_cls,map_zero,ofMul_eq_zero,ClassGroup.mk0_eq_one_iff] at hc
  exact hc.principal

def normP (a b : ℕ) (x z : K) := (X-C x)^a*(X-C z)^b

theorem normP_mon (a b : ℕ) (x z : K) : (normP a b x z).Monic :=
  ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)

theorem normP_deg (a b : ℕ) (x z : K) : (normP a b x z).natDegree = a+b := by
  rw [normP,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
    (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_pow,natDegree_pow,
    natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one]

theorem pt_pair {x y z w : K} (hx : OnC x y) (hz : OnC z w) (hy : y ≠ 0) (hw : w ≠ 0)
    (a b : ℕ) :
    pt x y^a * pt z w^b * (pt x (-y)^a * pt z (-w)^b) =
      Ideal.span {bc (normP a b x z)} := by
  rw [mul_mul_mul_comm,← mul_pow,← mul_pow,pt_prod hx hy,pt_prod hz hw,
    Ideal.span_singleton_pow,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
    normP,map_mul,map_pow,map_pow]
  rfl

theorem star_pt {x y z w : K} {a b : ℕ} {f : A3}
    (hf : pt x y^a * pt z w^b = Ideal.span {f}) :
    pt x (-y)^a * pt z (-w)^b = Ideal.span {star f} := by
  have hm := congrArg (Ideal.map starRingAut) hf
  rw [Ideal.map_mul,Ideal.map_pow,Ideal.map_pow,pt_bar,pt_bar,Ideal.map_span,
    Set.image_singleton] at hm
  exact hm

theorem extract_re {p q : K[X]} (h : bc p ∣ bc q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  have he := congrArg QuadraticAlgebra.re hz
  exact ⟨z.re,by simpa [bc,alg] using he⟩

theorem norm_associated {x y z w : K} (hx : OnC x y) (hz : OnC z w)
    (hy : y ≠ 0) (hw : w ≠ 0) {a b : ℕ} {f : A3}
    (hf : pt x y^a * pt z w^b = Ideal.span {f}) :
    Associated f.norm (normP a b x z) := by
  have e := pt_pair hx hz hy hw a b
  rw [hf,star_pt hf,Ideal.span_singleton_mul_span_singleton,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at e
  exact associated_of_dvd_dvd
    (extract_re (Ideal.span_singleton_le_span_singleton.mp e.ge))
    (extract_re (Ideal.span_singleton_le_span_singleton.mp e.le))

theorem im_dvd {D : K[X]} {q : A3} (h : q ∈ Ideal.span {bc D}) : D ∣ q.im := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
  exact ⟨z.im,by rw [hz]; simp [bc,alg]⟩

theorem bin_mem (x y z w : K) (a b : ℕ) :
    rev c3 (a+b) (bin a b y w) ∈ pt x (-y)^a * pt z (-w)^b := by
  rw [bin_rev]
  have hv (r : K) : om c3 + alg c3 (C r) = vert (-r) := by
    rw [vert,map_neg,map_neg,sub_neg_eq_add]
  rw [hv,hv]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (vert_mem x (-y)) a)
    (Ideal.pow_mem_pow (vert_mem z (-w)) b)

/-- Subtract the conjugate identity to isolate the odd part. -/
theorem anti_dvd {x y z w : K} (hx : OnC x y) (hz : OnC z w)
    (hy : y ≠ 0) (hw : w ≠ 0) {a b : ℕ} {f : A3}
    (hf : pt x y^a * pt z w^b = Ideal.span {f}) :
    normP a b x z ∣ f.re*(rev c3 (a+b) (diff a b y w)).im +
      f.im*(rev c3 (a+b) (both a b y w)).re := by
  have hm : f ∈ pt x y^a * pt z w^b := by rw [hf]; exact Ideal.subset_span (by simp)
  have hn : star f ∈ pt x (-y)^a * pt z (-w)^b := by
    rw [star_pt hf]; exact Ideal.subset_span (by simp)
  have he := bin_mem x (-y) z (-w) a b
  rw [neg_neg,neg_neg] at he
  have h1 := Ideal.mul_mem_mul hm (bin_mem x y z w a b)
  have h2 := Ideal.mul_mem_mul he hn
  rw [pt_pair hx hz hy hw] at h1 h2
  have h := dvd_sub (im_dvd h1) (im_dvd h2)
  rw [diff,both,rev_sub,rev_add]
  simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,
    QuadraticAlgebra.im_sub,QuadraticAlgebra.re_add] at h ⊢
  convert h using 1
  ring

end F711.LocalC
end

noncomputable section
namespace F711
open LocalC

namespace LocalC
open Classes Polynomial

theorem norm_even (f : A3) {d : ℕ} (h : f.norm.natDegree = 2*d) :
    f.norm.leadingCoeff = f.re.leadingCoeff^2 ∧
      (f.im = 0 ∨ f.im.natDegree < d-2) := by
  rw [norm_formula] at h ⊢
  by_cases hi : f.im = 0
  · simp [hi,leadingCoeff_pow]
  have hm : (c3*f.im^2).natDegree = 11+2*f.im.natDegree := by
    rw [natDegree_mul c3_ne (pow_ne_zero _ hi),c3_degree,natDegree_pow]
  have hr := natDegree_pow f.re 2
  have hl : (c3*f.im^2).natDegree < (f.re^2).natDegree := by
    by_contra hn
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)] at h
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hl] at h
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hl),leadingCoeff_pow]
  exact ⟨rfl,Or.inr (by omega)⟩

theorem signed_result {x y z w : K} (hx : OnC x y) (hz : OnC z w)
    (hy : y ≠ 0) (hw : w ≠ 0) (dy : Disc y) (dw : Disc w)
    {a b d : ℕ} (hd : 2 ≤ d) (he : a+b = 2*d)
    (hr : a • abel c3 x y + b • abel c3 z w = 0) : y^2 = w^2 := by
  classical
  obtain ⟨f,hf⟩ := principal hr
  have hnorm := normalize_eq_normalize_iff_associated.mpr (norm_associated hx hz hy hw hf)
  rw [(normP_mon _ _ _ _).normalize_eq_self] at hnorm
  have hdeg := congrArg natDegree hnorm
  rw [natDegree_normalize,normP_deg,he] at hdeg
  obtain ⟨hl,hb⟩ := norm_even f hdeg
  have hne : f.norm ≠ 0 := by
    intro h0
    rw [h0,natDegree_zero] at hdeg
    omega
  have hlne := leadingCoeff_ne_zero.mpr hne
  let c := f.re.leadingCoeff⁻¹
  have hc : C c ^ 2 * f.norm = normP a b x z := by
    calc
      _ = C c ^ 2 * (C f.norm.leadingCoeff * normalize f.norm) := by rw [leadingCoeff_mul_normalize]
      _ = _ := by
        rw [← mul_assoc,← map_pow,← map_mul,show c^2 = f.norm.leadingCoeff⁻¹ by
          rw [hl,← inv_pow],inv_mul_cancel₀ hlne,map_one,one_mul,hnorm]
  apply polynomial_result hd he hx hz hy hw dy dw (A := C c*f.re) (B := C c*f.im)
  · rw [norm_formula] at hc
    unfold normP at hc
    linear_combination hc
  · rcases hb with hb|hb
    · exact Or.inl (by rw [hb,mul_zero])
    · exact Or.inr (lt_of_le_of_lt (natDegree_C_mul_le _ _) hb)
  · rw [mul_assoc,mul_assoc (C c) f.im,← mul_add]
    exact dvd_mul_of_dvd_right (anti_dvd hx hz hy hw hf) _

theorem transfer_sign {x y u : K} (h : OnC x y) (hy : y ≠ 0) (hd : Disc y)
    (hu : u = y ∨ u = -y) : OnC x u ∧ u ≠ 0 ∧ Disc u ∧ u^2 = y^2 := by
  rcases hu with rfl|rfl
  · exact ⟨h,hy,hd,rfl⟩
  obtain ⟨v,hv,he⟩ := disc_iff.mp hd
  exact ⟨by unfold OnC; rw [neg_sq]; exact h,neg_ne_zero.mpr hy,
    disc_iff.mpr ⟨-v,R.neg_mem hv,by rw [mul_neg,← he]⟩,neg_sq _⟩

theorem dependent_sq {x y z w : K} (hx : OnC x y) (hz : OnC z w)
    (hy : y ≠ 0) (hw : w ≠ 0) (dy : Disc y) (dw : Disc w)
    (hr : Dependent (abel c3 x y) (abel c3 z w)) : y^2 = w^2 := by
  obtain ⟨a,b,hab,h⟩ := hr
  obtain ⟨u,hu,ha⟩ := select_sign a hx hy
  obtain ⟨v,hv,hb⟩ := select_sign b hz hw
  obtain ⟨hu1,hu2,hu3,hu4⟩ := transfer_sign hx hy dy hu
  obtain ⟨hv1,hv2,hv3,hv4⟩ := transfer_sign hz hw dw hv
  rw [← hu4,← hv4]
  apply signed_result hu1 hv1 hu2 hv2 hu3 hv3 (a := 4*a.natAbs) (b := 4*b.natAbs)
    (d := 2*(a.natAbs+b.natAbs)) (by omega) (by omega)
  rw [mul_smul,mul_smul,ha,hb,← smul_add,h,smul_zero]

/-- The principal relation gives the comparison at every finite order.
The cross product is used so that the first point may be the branch point. -/
theorem integral_comparison {x y z w : K} (hx : OnC x y) (hz : OnC z w)
    (hw : w ≠ 0) (dy : Disc y) (dw : Disc w)
    (hr : Dependent (abel c3 x y) (abel c3 z w)) (j n : ℕ) :
    w*integralSum j n y = y*integralSum j n w := by
  by_cases hy : y = 0
  · simp [hy,integralSum]
  have he := dependent_sq hx hz hy hw dy dw hr
  unfold integralSum
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ,pow_succ,pow_mul y,pow_mul w,he]
  ring

end LocalC

theorem colemanC {X Y : K} (h : OnC X Y) (hd : Disc Y)
    (hr : Dependent (abel c3 X Y) (abel c3 1 (2*t+3))) : Vanishes Y := by
  have hc := integral_comparison h knownC known_ne hd known_disc hr
  intro m
  refine ⟨0,fun n _ => ?_⟩
  have hz : detSum n Y = 0 := by
    apply mul_left_cancel₀ known_ne
    unfold detSum
    linear_combination integralSum 2 n (2*t+3)*hc 1 n - integralSum 1 n (2*t+3)*hc 2 n
  rw [hz,zero_div]
  exact disc_iff.mpr ⟨0,R.zero_mem,by simp⟩

end F711
end
