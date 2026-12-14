import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part008SecondDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.RiemannZeta.AsymptoticsAndMeansPart1
import Mathlib.Analysis.SumIntegralComparisons
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part001SymmetricContour
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Module

-- BandPowers
section
open Complex MeasureTheory Finset
open scoped Classical

namespace YoungWu.Band

variable {κ p q : ℕ} [Fact p.Prime] [NeZero q] {a T T₀ T₁ σ ρ : ℝ}

noncomputable def mass (q : ℕ) (σ a : ℝ) (v : Pair) : ℝ :=
  (q:ℝ)^σ * ((v.1:ℝ)^(-(1/2)-σ-a) * (v.2:ℝ)^(-(1/2)-σ+a))

theorem mass_nonneg (q : ℕ) (σ a : ℝ) (v : Pair) : 0 ≤ mass q σ a v := by
  unfold mass;positivity

theorem mass_eq (q : ℕ) [NeZero q] (σ a : ℝ) (v : Pair) (l : v.1 ≠ 0) (r : v.2 ≠ 0) :
    mass q σ a v = ((v.1:ℝ)*v.2)^(-(1/2):ℝ) * ((v.1:ℝ)/v.2)^(-a) *
      (((v.1*v.2:ℕ):ℝ)/q)^(-σ) := by
  have h : 0 < (v.1:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero l)
  have k : 0 < (v.2:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero r)
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [mass,Nat.cast_mul,Real.mul_rpow h.le k.le,Real.div_rpow h.le k.le,
    Real.div_rpow (mul_nonneg h.le k.le) qp.le,Real.mul_rpow h.le k.le,
    Real.rpow_sub h,Real.rpow_sub h,Real.rpow_add k,Real.rpow_sub k,
    Real.rpow_neg h.le σ,Real.rpow_neg k.le σ,Real.rpow_neg qp.le σ,
    Real.rpow_neg h.le a,Real.rpow_neg k.le a]
  simp only [div_eq_mul_inv,inv_inv]
  ring

theorem mass_sum (q : ℕ) (ha : |a| ≤ 1/2) : Summable (mass q 2 a) := by
  obtain ⟨l,r⟩ := abs_le.mp ha
  have h : Summable (fun n : ℕ => (n:ℝ)^(-(1/2)-2-a)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have k : Summable (fun n : ℕ => (n:ℝ)^(-(1/2)-2+a)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_mul_of_summable_norm h.norm k.norm).mul_left ((q:ℝ)^(2:ℝ))

theorem physical_bound (hk : κ ≤ 1) (sp : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (v : Pair) {a : ℝ}, |a| ≤ 1/2 →
      ∀ t : ℝ, ‖physical q κ v (vertical a t)‖ ≤ C * mass q σ a v * Real.exp (-t^2) := by
  obtain ⟨C,c,b⟩ := tilt_bound hk sp
  refine ⟨2*C,by positivity,?_⟩
  intro q _ v a ha t
  have m := mass_nonneg q σ a v
  by_cases e : v.1 = 0 ∨ v.2 = 0
  · have f : physical q κ v (vertical a t) = 0 := by
      rcases e with e|e <;> simp [physical,secondTerm,e]
    rw [f,norm_zero]; positivity
  obtain ⟨l,r⟩ := not_or.mp e
  have prod : 0 < ((v.1:ℝ)*v.2) := by positivity
  have ratio : 0 < ((v.1:ℝ)/v.2) := by positivity
  have xp : 0 < (((v.1*v.2:ℕ):ℝ)/q) :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero l) (Nat.pos_of_ne_zero r)))
      (Nat.cast_pos.mpr (NeZero.pos q))
  have bound := b (z:=vertical a t) (by simpa using ha) xp
  rw [vertical_im] at bound
  have cast : ((v.1:ℂ)*v.2) = (((v.1:ℝ)*v.2:ℝ):ℂ) := by simp
  rw [physical_eq,norm_mul,norm_mul,norm_mul,norm_ofNat,cast,
    Complex.norm_cpow_eq_rpow_re_of_pos prod,
    Complex.norm_cpow_eq_rpow_re_of_pos ratio]
  simp only [ofReal_neg,ofReal_one,neg_one_mul,neg_re,vertical_re]
  rw [show (1/2:ℂ).re = 1/2 by simp,mass_eq q _ _ v l r]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (Real.rpow_pos_of_pos ratio (-a)).le)
      (show 0 ≤ 2*((v.1:ℝ)*v.2)^(-(1/2:ℝ)) by positivity)).trans_eq
  ring

noncomputable def edge (T a : ℝ) (F : ℂ → ℂ) : ℂ :=
  avg a (fun z => (T:ℂ)^(2*z) * F z / z)

theorem edge_bound_box (hk : κ ≤ 1) (ha : |a| ≤ 1/2) (an : a ≠ 0)
    (sp : 0 < σ) (rp : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {T : ℝ}, 0 < T → ∀ v : Quad,
      ‖edge T a (box q κ v)‖ ≤
        C*T^(2*a) * (mass q σ a v.1 * mass q ρ a v.2) := by
  obtain ⟨B,b,f⟩ := physical_bound hk sp
  obtain ⟨D,d,g⟩ := physical_bound hk rp
  let G := ∫ t : ℝ, Real.exp (-t^2)
  have gn : 0 ≤ G := integral_nonneg fun _ => (Real.exp_pos _).le
  have ap := abs_pos.mpr an
  refine ⟨‖(2*(Real.pi:ℂ))⁻¹‖*G*B*D/|a|,by positivity,?_⟩
  intro q _ T tp v
  let A := T^(2*a)*((B * mass q σ a v.1)*(D * mass q ρ a v.2))/|a|
  have m := mass_nonneg q σ a v.1
  have n := mass_nonneg q ρ a v.2
  have h (t : ℝ) : ‖(T:ℂ)^(2*vertical a t)*box q κ v (vertical a t)/vertical a t‖ ≤
      A*Real.exp (-t^2) := by
    have t0 : (2*vertical a t).re = 2*a := by rw [two_mul,add_re,vertical_re,two_mul]
    have l : |a| ≤ ‖vertical a t‖ := by simpa using abs_re_le_norm (vertical a t)
    have k := (g q v.2 ha t).trans (mul_le_of_le_one_right (mul_nonneg d n)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
    rw [box,norm_div,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos tp,t0]
    calc
      _ ≤ T^(2*a)*((B*mass q σ a v.1*Real.exp (-t^2))*(D*mass q ρ a v.2))/|a| := by
        have j := f q v.1 ha t
        gcongr
      _ = _ := by unfold A;ring
  have gi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
    simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
  have hb := norm_integral_le_of_norm_le (gi.const_mul A) (Filter.Eventually.of_forall h)
  rw [integral_const_mul] at hb
  rw [edge,avg,norm_mul]
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq
  dsimp only [A,G];ring

theorem edge_summable (hk : κ ≤ 1) (ha : |a| ≤ 1/2) (an : a ≠ 0) (tp : 0 < T) :
    Summable (fun v : Quad => edge T a (box q κ v)) := by
  obtain ⟨C,_,h⟩ := edge_bound_box hk ha an (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<2)
  have s := mass_sum q ha
  have b := summable_mul_of_summable_norm s.norm s.norm
  exact (b.mul_left (C*T^(2*a))).of_norm_bounded (h q tp)

theorem side_summable (hk : κ ≤ 1) (tp : 0 < T) : Summable (side q T κ) :=
  (edge_summable (q:=q) hk (by norm_num : |-(1/2:ℝ)| ≤ 1/2) (by norm_num) tp).neg

theorem center_summable (p : ℕ) [Fact p.Prime] (f : ℕ → Quad → ℂ)
    (h : ∀ κ : ℕ, κ ≤ 1 → Summable (f κ)) :
    Summable (fun v : Quad => pairKernel p v (fun κ => f κ v)) := by
  simp_rw [pairKernel,← sum_prime_parity]
  refine Summable.mul_left _ (summable_sum ?_)
  intro χ _
  have hk : parity χ ≤ 1 := by unfold parity;split <;> decide
  refine (h _ hk).norm.of_norm_bounded ?_
  intro v
  have t := mul_le_mul (χ.norm_le_one (top p v)) (χ⁻¹.norm_le_one (bottom p v))
    (norm_nonneg _) zero_le_one
  rw [one_mul] at t
  rw [norm_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) t

theorem center_difference (p : ℕ) [Fact p.Prime] (v : Quad) (f g : ℕ → ℂ) :
    pairKernel p v (fun κ => f κ - g κ) = pairKernel p v f - pairKernel p v g := by
  simp only [pairKernel,←sum_prime_parity,mul_sub,sum_sub_distrib]

noncomputable def sideTerm (p : ℕ) [Fact p.Prime] (T : ℝ) (v : Quad) : ℂ :=
  pairKernel p v (fun κ => side p T κ v)

noncomputable def sideTotal (p : ℕ) [Fact p.Prime] (T : ℝ) : ℂ :=
  ∑' v, sideTerm p T v

theorem sideTerm_sum (p : ℕ) [Fact p.Prime] (tp : 0 < T) : Summable (sideTerm p T) :=
  center_summable p (side p T) (fun _ hk => side_summable hk tp)

theorem average_split (p : ℕ) [Fact p.Prime] (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    average T₀ T₁ p = sideTotal p T₀ - sideTotal p T₁ := by
  apply (average_projection p h₀ h₁).unique
  apply ((sideTerm_sum p h₀).hasSum.sub (sideTerm_sum p h₁).hasSum).congr_fun
  intro v
  exact center_difference p v (fun κ => side p T₀ κ v) (fun κ => side p T₁ κ v)

end YoungWu.Band

open Complex MeasureTheory

namespace YoungWu.Band

variable {κ q d : ℕ} [NeZero q] {H K x y a t σ : ℝ} {z w : ℂ}

def stretch (d : ℕ) (v : Pair) : Pair := (d*v.1,d*v.2)

noncomputable def axis (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(-s)

noncomputable def profile (H K : ℝ) (v : Pair) (z w : ℂ) : ℂ :=
  axis (1/2+w+z) ((v.1:ℝ)/H) * axis (1/2+w-z) ((v.2:ℝ)/K)

noncomputable def prefactor (κ q d : ℕ) (H K : ℝ) (z w : ℂ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * 2 * smooth κ z w *
    axis (1/2) ((d:ℝ)^2*H*K) * axis z (H/K) * axis w ((d:ℝ)^2*H*K/q)

noncomputable def charge (q d : ℕ) (H K a σ : ℝ) : ℝ :=
  ((d:ℝ)^2*H*K)^(-(1/2:ℝ)) * (H/K)^(-a) * ((d:ℝ)^2*H*K/q)^(-σ)

theorem charge_nonneg (q d : ℕ) (hp : 0 < H) (kp : 0 < K) (a σ : ℝ) :
    0 ≤ charge q d H K a σ := by unfold charge;positivity

theorem axis_mul (xp : 0 < x) (yp : 0 < y) (s : ℂ) :
    axis s (x*y) = axis s x * axis s y := by
  simp only [axis,ofReal_mul,Complex.mul_cpow_ofReal_nonneg xp.le yp.le]

theorem axis_eq (xp : 0 < x) (s : ℂ) :
    axis s x = exp ((Real.log x:ℂ)*(-s)) := by
  rw [axis,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr xp.ne'),
    ← ofReal_log xp.le]

theorem axis_norm (xp : 0 < x) (s : ℂ) : ‖axis s x‖ = x^(-s.re) := by
  rw [axis,Complex.norm_cpow_eq_rpow_re_of_pos xp,neg_re]

theorem axes (xp : 0 < x) (yp : 0 < y) (z w : ℂ) :
    axis (1/2) (x*y) * axis z (x/y) * axis w (x*y) =
    axis (1/2+w+z) x * axis (1/2+w-z) y := by
  rw [axis_eq (mul_pos xp yp),axis_eq (div_pos xp yp),axis_eq (mul_pos xp yp),
    axis_eq xp,axis_eq yp,Real.log_mul xp.ne' yp.ne',Real.log_div xp.ne' yp.ne',
    ofReal_add,ofReal_sub,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1;ring

theorem separated (κ q d : ℕ) [NeZero q] (dp : 0 < d) (hp : 0 < H) (kp : 0 < K)
    (v : Pair) (l : 0 < v.1) (r : 0 < v.2) (z w : ℂ) :
    let A := stretch d v
    2 * axis (1/2) ((A.1:ℝ)*A.2) * (axis z ((A.1:ℝ)/A.2) *
      ((2*(Real.pi:ℂ))⁻¹ * radial κ z (((A.1*A.2:ℕ):ℝ)/q) w)) =
    prefactor κ q d H K z w * profile H K v z w := by
  intro A
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let x := (v.1:ℝ)/H
  let y := (v.2:ℝ)/K
  let X := (d:ℝ)^2*H*K
  have xp : 0 < x := by unfold x;positivity
  have yp : 0 < y := by unfold y;positivity
  have Xp : 0 < X := by unfold X;positivity
  have prod : (A.1:ℝ)*A.2 = X*(x*y) := by
    dsimp only [A,stretch,X,x,y];push_cast;field_simp
  have ratio : (A.1:ℝ)/A.2 = (H/K)*(x/y) := by
    dsimp only [A,stretch,x,y];push_cast;field_simp
  have scale : (((A.1*A.2:ℕ):ℝ)/q) = (X/q)*(x*y) := by rw [Nat.cast_mul,prod];ring
  have profile_eq : profile H K v z w = axis (1/2) (x*y) * axis z (x/y) * axis w (x*y) :=
    (axes xp yp z w).symm
  rw [profile_eq,scale,prod,ratio]
  change 2 * _ * (_ * ((2*(Real.pi:ℂ))⁻¹ * (smooth κ z w * axis w (X/q*(x*y))))) = _
  rw [axis_mul Xp (mul_pos xp yp),axis_mul (div_pos hp kp) (div_pos xp yp),
    axis_mul (by positivity : 0 < X/q) (mul_pos xp yp)]
  dsimp only [prefactor,X]
  ring

theorem physical_radial (hk : κ ≤ 1) (dp : 0 < d) (hp : 0 < H) (kp : 0 < K)
    (v : Pair) (l : 0 < v.1) (r : 0 < v.2) (hz : |z.re| ≤ 1/2) (sp : 0 < σ) :
    physical q κ (stretch d v) z =
      ∫ t : ℝ, prefactor κ q d H K z (vertical σ t) * profile H K v z (vertical σ t) := by
  let A := stretch d v
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have xp : 0 < (((A.1*A.2:ℕ):ℝ)/q) := by dsimp [A,stretch];positivity
  rw [physical_eq,show ((-1:ℝ):ℂ)*z = -z by simp,radial_eq hk hz xp sp]
  change 2 * (((A.1:ℂ)*A.2)^(-(1/2:ℂ))) * (axis z ((A.1:ℝ)/A.2) * _) = _
  rw [show ((A.1:ℂ)*A.2)^(-(1/2:ℂ)) = axis (1/2) ((A.1:ℝ)*A.2) by simp [axis]]
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => separated κ q d dp hp kp v l r z (vertical σ t))

theorem prefactor_bound (hk : κ ≤ 1) (sp : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {d : ℕ}, 0 < d →
      ∀ {H K : ℝ}, 0 < H → 0 < K → ∀ {z : ℂ}, |z.re| ≤ 1/2 → ∀ t : ℝ,
      ‖prefactor κ q d H K z (vertical σ t)‖ ≤
      C * charge q d H K z.re σ * Real.exp (-z.im^2) * Real.exp (-t^2) := by
  obtain ⟨B,b,h⟩ := smooth_bound hk sp le_rfl
  refine ⟨‖(2*(Real.pi:ℂ))⁻¹‖ * 2 * B,by positivity,?_⟩
  intro q _ d dp H K hp kp z hz t
  have u := h (w:=vertical σ t) hz (by simp) (by simp)
  rw [vertical_im] at u
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have Xp : 0 < (d:ℝ)^2*H*K := by positivity
  have Yp : 0 < (d:ℝ)^2*H*K/q := by positivity
  simp only [prefactor,norm_mul,norm_ofNat,axis_norm Xp,axis_norm (div_pos hp kp),axis_norm Yp,
    vertical_re,show (1/2:ℂ).re=1/2 by simp]
  calc
    _ ≤ ‖(2*(Real.pi:ℂ))⁻¹‖*2*(B*Real.exp (-z.im^2)*Real.exp (-t^2)) *
        ((d:ℝ)^2*H*K)^(-(1/2:ℝ)) * (H/K)^(-z.re) * ((d:ℝ)^2*H*K/q)^(-σ) := by gcongr
    _ = _ := by unfold charge;ring

theorem weighted_int (hk : κ ≤ 1) (q : ℕ) [NeZero q] (dp : 0 < d) (hp : 0 < H)
    (kp : 0 < K) (v : Pair) (l : 0 < v.1) (r : 0 < v.2)
    (hz : |z.re| ≤ 1/2) (sp : 0 < σ) :
    Integrable fun t : ℝ => prefactor κ q d H K z (vertical σ t) *
      profile H K v z (vertical σ t) := by
  let A := stretch d v
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have xp : 0 < (((A.1*A.2:ℕ):ℝ)/q) := by dsimp [A,stretch];positivity
  have b := (((radial_integrable hk hz xp sp).const_mul (2*(Real.pi:ℂ))⁻¹).const_mul
    (axis z ((A.1:ℝ)/A.2))).const_mul (2 * axis (1/2) ((A.1:ℝ)*A.2))
  exact b.congr (.of_forall fun t => separated κ q d dp hp kp v l r z (vertical σ t))

variable {ι : Type*}

theorem radial_test (hk : κ ≤ 1) (q : ℕ) [NeZero q] (dp : 0 < d)
    (hp : 0 < H) (kp : 0 < K) (S : Finset ι) (v : ι → Pair) (c : ι → ℂ)
    (pos : ∀ i∈S, 0 < (v i).1 ∧ 0 < (v i).2) (hz : |z.re| ≤ 1/2) (sp : 0 < σ) :
    (∑ i∈S, c i * physical q κ (stretch d (v i)) z) =
      ∫ t : ℝ, prefactor κ q d H K z (vertical σ t) *
        ∑ i∈S, c i * profile H K (v i) z (vertical σ t) := by
  let g (i : ι) (t : ℝ) := c i * (prefactor κ q d H K z (vertical σ t) *
    profile H K (v i) z (vertical σ t))
  have hi (i : ι) (mem : i∈S) : Integrable (g i) :=
    (weighted_int hk q dp hp kp (v i) (pos i mem).1 (pos i mem).2 hz sp).const_mul _
  calc
    _ = ∑ i∈S, ∫ t : ℝ, g i t := by
      apply Finset.sum_congr rfl
      intro i mem
      rw [physical_radial hk dp hp kp (v i) (pos i mem).1 (pos i mem).2 hz sp]
      unfold g;rw [integral_const_mul]
    _ = _ := by
      rw [← integral_finsetSum S hi]
      refine integral_congr_ae (.of_forall fun t => ?_)
      dsimp only [g]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end YoungWu.Band
end

-- GlobalHurwitzCorrelation
section
open Complex Finset
open scoped ComplexConjugate
namespace YoungWu
open private unit_parseval char_residue_series from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part008SecondDecay

noncomputable def rawHurwitzCorrelation {p : ℕ} [NeZero p] (a : ZMod p) : ℂ :=
  ∑ u∈(univ : Finset (ZMod p)).erase 0,
    residueL u (1/2)*conj (residueL (a*u) (1/2))

noncomputable def hurwitzCorrelation {p : ℕ} [NeZero p] (a : ZMod p) : ℂ :=
  rawHurwitzCorrelation a -
    (‖(1:DirichletCharacter ℂ p).LFunction (1/2)‖^2:ℝ)/((p-1:ℕ):ℂ)

private theorem char_unit_table {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (w : ZMod p→ℂ) :
    (∑ a∈(univ : Finset (ZMod p)).erase 0,χ a*w a)=∑ a,χ a*w a := by
  have h := sum_erase_add univ (fun a => χ a*w a) (mem_univ (0:ZMod p))
  simpa only [MulChar.map_zero,zero_mul,add_zero] using h

theorem hurwitzCorrelation_transform {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) :
    (∑ a∈(univ : Finset (ZMod p)).erase 0,χ⁻¹ a*rawHurwitzCorrelation a)=
      (‖χ.LFunction (1/2)‖^2:ℝ) := by
  classical
  let S := (univ : Finset (ZMod p)).erase 0
  let R (u : ZMod p) := residueL u (1/2)
  have hc (u : ZMod p) : conj (χ u)=χ⁻¹ u := MulChar.star_apply' χ _
  have L : (∑ u∈S,χ u*R u)=χ.LFunction (1/2) :=
    (char_unit_table χ R).trans (char_residue_series χ (1/2)).symm
  have Lc : (∑ u : ZMod p,χ⁻¹ u*conj (R u))=conj (χ.LFunction (1/2)) := by
    rw [char_residue_series];simp only [map_sum,map_mul,hc,R]
  have row (u : ZMod p) (hu : u∈S) : (∑ a : ZMod p,χ⁻¹ a*(R u*conj (R (a*u))))=
      χ u*R u*conj (χ.LFunction (1/2)) := by
    have nz := (mem_erase.mp hu).1
    have inv : χ⁻¹ u*χ u=1 := by
      rw [←MulChar.mul_apply,inv_mul_cancel,MulChar.one_apply (isUnit_iff_ne_zero.mpr nz)]
    have term (a : ZMod p) : χ⁻¹ a*(R u*conj (R (a*u)))=
        χ u*R u*(χ⁻¹ (a*u)*conj (R (a*u))) := by
      rw [map_mul];linear_combination -(χ⁻¹ a*R u*conj (R (a*u)))*(inv)
    have perm : (∑ a : ZMod p,χ⁻¹ (a*u)*conj (R (a*u)))=∑ a:ZMod p,χ⁻¹ a*conj (R a) := by
      exact Equiv.sum_comp (Equiv.mulRight₀ u nz) (fun a => χ⁻¹ a*conj (R a))
    simp_rw [term];rw [←mul_sum,perm,Lc]
  rw [char_unit_table];unfold rawHurwitzCorrelation
  simp only [mul_sum];rw [sum_comm]
  change (∑ u∈S,∑ a : ZMod p,χ⁻¹ a*(R u*conj (R (a*u))))=_
  rw [sum_congr rfl row,←sum_mul,L,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem centralMoment_eq_hurwitz_correlation {p : ℕ} [Fact p.Prime] (hp : 3≤p) :
    centralMoment p=((p-1:ℕ):ℝ)/(p-2:ℕ)*
      ∑ a∈(univ : Finset (ZMod p)).erase 0,‖hurwitzCorrelation a‖^2 := by
  classical
  let S := (univ : Finset (ZMod p)).erase 0
  let T := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  let F (χ : DirichletCharacter ℂ p) := ∑ a∈S,χ⁻¹ a*hurwitzCorrelation a
  have card : S.card=p-1 := by simp [S,ZMod.card]
  have nz : ((p-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have charSum (χ : DirichletCharacter ℂ p) : (∑ a∈S,χ⁻¹ a)=if χ=1 then ((p-1:ℕ):ℂ) else 0 := by
    by_cases e : χ=1
    · subst χ;rw [ite_eq_left rfl]
      have one (a : ZMod p) (ha : a∈S) : (1:DirichletCharacter ℂ p)⁻¹ a=1 := by
        simp [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp ha).1)]
      rw [sum_congr rfl one,sum_const,card];simp
    · rw [ite_eq_right e];simpa only [mul_one] using (char_unit_table χ⁻¹ (fun _ => 1)).trans
        (by simpa using (χ⁻¹.sum_eq_zero_of_ne_one (inv_ne_one.mpr e)))
  have ch (χ : DirichletCharacter ℂ p) :
      F χ=(‖χ.LFunction (1/2)‖^2:ℝ)-(if χ=1 then ((p-1:ℕ):ℂ) else 0)*
        ((‖(1:DirichletCharacter ℂ p).LFunction (1/2)‖^2:ℝ)/((p-1:ℕ):ℂ)) := by
    dsimp only [F,hurwitzCorrelation]
    simp only [mul_sub,sum_sub_distrib,←sum_mul,charSum]
    rw [show (∑ a∈S,χ⁻¹ a*rawHurwitzCorrelation a)=_ from hurwitzCorrelation_transform χ]
  have zero : F 1=0 := by rw [ch,ite_eq_left rfl];field_simp;simp
  have non (χ : DirichletCharacter ℂ p) (hχ : χ∈T) : ‖F χ‖^2=‖χ.LFunction (1/2)‖^4 := by
    rw [ch,ite_eq_right (mem_erase.mp hχ).1,zero_mul,sub_zero,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    ring
  have pl := unit_parseval (p:=p) (fun a => hurwitzCorrelation a)
  change (∑ χ,‖F χ‖^2)=_ at pl
  rw [←sum_erase_add univ (fun χ => ‖F χ‖^2) (mem_univ (1:DirichletCharacter ℂ p)),zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at pl
  rw [sum_congr rfl non] at pl
  unfold centralMoment
  rw [pl];ring

end YoungWu
end

-- FareyCrossMass
section
open Finset Real
namespace YoungWu

def hurwitzCrossProducts (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (z.1.1*z.2.2,z.2.1*z.1.2)

private theorem fiber_card (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) {a : ℕ×ℕ} (up : 0<a.1) (vp : 0<a.2) :
    (S.filter (fun z => hurwitzCrossProducts z=a)).card≤a.1.divisors.card*a.2.divisors.card := by
  classical
  let T := S.filter (fun z => hurwitzCrossProducts z=a)
  let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := (z.1.1,z.2.1)
  have facts (z : _) (hz : z∈T) : z.1.1*z.2.2=a.1 ∧ z.2.1*z.1.2=a.2 := by
    have e := (mem_filter.mp hz).2
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have into : Set.MapsTo f T (↑(a.1.divisors ×ˢ a.2.divisors) : Set (ℕ × ℕ)) := by
    intro z hz
    obtain ⟨h,r⟩ := facts z hz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨z.2.2,h.symm⟩,up.ne'⟩,
      Nat.mem_divisors.mpr ⟨⟨z.1.2,r.symm⟩,vp.ne'⟩⟩
  have inj : Set.InjOn f T := by
    rintro ⟨⟨u,v⟩,⟨w,x⟩⟩ hx ⟨⟨u',v'⟩,⟨w',x'⟩⟩ hy eq
    obtain ⟨hl,hr⟩ := facts _ hx
    obtain ⟨gl,gr⟩ := facts _ hy
    change (u,w)=(u',w') at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    change u*x=a.1 at hl; change u*x'=a.1 at gl
    change w*v=a.2 at hr; change w*v'=a.2 at gr
    have u0 : 0<u := by by_contra! z;simp [show u=0 by omega] at hl;omega
    have w0 : 0<w := by by_contra! z;simp [show w=0 by omega] at hr;omega
    rw [Nat.eq_of_mul_eq_mul_left u0 (hl.trans gl.symm),Nat.eq_of_mul_eq_mul_left w0 (hr.trans gr.symm)]
  exact (card_le_card_of_injOn f into inj).trans_eq (card_product ..)

theorem hurwitz_farey_cross_mass {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [NeZero p] (s : Bool) {δ : ℝ},0≤δ →
    ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))), (∀ z∈S,let a := hurwitzCrossProducts z
      0<a.1 ∧ 0<a.2 ∧ a.1≠a.2 ∧ (a.2:ZMod p)=(if s then -(a.1:ZMod p) else a.1) ∧
      (a.1:ℝ)*a.2≤(p:ℝ)^(2-2*δ)) →
    (∑ z∈S,1/sqrt (((z.1.1*z.1.2:ℕ):ℝ)*(z.2.1*z.2.2:ℕ)))≤C*(p:ℝ)^(-δ+ε) := by
  classical
  let t := ε/3
  have tp : 0<t := by dsimp [t];linarith
  obtain ⟨D,dp,divs⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow tp
  obtain ⟨B,bp,per⟩ := hurwitz_sparse_double_power tp
  refine ⟨D^2*B,by positivity,fun p _ s δ δp S ok => ?_⟩
  let P := S.image hurwitzCrossProducts
  let V (a : ℕ×ℕ) := (a.1:ℝ)*a.2
  let W (a : ℕ×ℕ) := (a.1:ℝ)^(-(1+t))*(a.2:ℝ)^(-(1+t))
  let Z := (p:ℝ)^((2-2*δ)*(1/2+2*t))
  have pp := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos p)
  have pr : (1:ℝ)≤p := by exact_mod_cast NeZero.pos p
  have props (a : ℕ×ℕ) (ha : a∈P) : 0<a.1 ∧ 0<a.2 ∧ a.1≠a.2 ∧
      (a.2:ZMod p)=(if s then -(a.1:ZMod p) else a.1) ∧ V a≤(p:ℝ)^(2-2*δ) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha;exact ok _ hz
  have sparse := per p s P (fun a ha => ⟨(props a ha).1,(props a ha).2.1,(props a ha).2.2.1⟩)
  have eqsum : (∑ a∈P,W a)≤B*(p:ℝ)^(-(1+t)) := by
    apply le_trans _ sparse
    apply sum_le_sum;intro a ha;rw [ite_eq_left (props a ha).2.2.2.1]
  have each (a : ℕ×ℕ) (ha : a∈P) :
      (∑ z∈S.filter (fun z => hurwitzCrossProducts z=a),1/sqrt (V (hurwitzCrossProducts z))) ≤
      D^2*Z*W a := by
    obtain ⟨ap,aq,_,_,cap⟩ := props a ha
    have vp : 0<V a := mul_pos (by exact_mod_cast ap) (by exact_mod_cast aq)
    have eq := sum_congr (s₁:=S.filter (fun z => hurwitzCrossProducts z=a)) rfl
      (fun z hz => congrArg (fun u => 1/sqrt (V u)) (mem_filter.mp hz).2)
    rw [eq,sum_const,nsmul_eq_mul]
    have dcap : ((S.filter (fun z => hurwitzCrossProducts z=a)).card:ℝ)≤D^2*(V a)^t := by
      apply (show ((S.filter (fun z => hurwitzCrossProducts z=a)).card:ℝ)≤(a.1.divisors.card:ℝ)*a.2.divisors.card by exact_mod_cast fiber_card S ap aq).trans
      apply (mul_le_mul (divs _ ap.ne') (divs _ aq.ne') (Nat.cast_nonneg _) (by positivity)).trans_eq
      rw [show V a=(a.1:ℝ)*a.2 from rfl,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)];ring
    have w : W a=(V a)^(-(1+t)) := (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
    have major : (V a)^(1/2+2*t)≤Z := by
      apply (Real.rpow_le_rpow vp.le cap (by linarith : 0≤1/2+2*t)).trans_eq
      exact (Real.rpow_mul pp.le _ _).symm
    apply (mul_le_mul_of_nonneg_right dcap (by positivity : 0≤1/sqrt (V a))).trans
    calc
      _ = D^2*(V a)^(1/2+2*t)*W a := by
        rw [w,Real.sqrt_eq_rpow,one_div,←Real.rpow_neg vp.le,mul_assoc,mul_assoc,←Real.rpow_add vp,←Real.rpow_add vp]
        congr 2;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left major (sq_nonneg D)) (by dsimp [W];positivity)
  have m (z : (ℕ×ℕ)×(ℕ×ℕ)) : (V (hurwitzCrossProducts z))=(((z.1.1*z.1.2:ℕ):ℝ)*(z.2.1*z.2.2:ℕ)) := by
    simp only [V,hurwitzCrossProducts,Nat.cast_mul];ring
  simp_rw [←m]
  rw [←sum_fiberwise_of_maps_to (t:=P) (fun z hz => mem_image_of_mem hurwitzCrossProducts hz) (fun z => 1/sqrt (V (hurwitzCrossProducts z)))]
  apply (sum_le_sum each).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left eqsum (by dsimp [Z];positivity : 0≤D^2*Z)).trans
  dsimp only [Z]
  rw [show D^2*(p:ℝ)^((2-2*δ)*(1/2+2*t))*(B*(p:ℝ)^(-(1+t)))=
    (D^2*B)*((p:ℝ)^((2-2*δ)*(1/2+2*t))*(p:ℝ)^(-(1+t))) by ring,←Real.rpow_add pp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le pr
  dsimp [t];nlinarith [mul_nonneg δp he.le]

end YoungWu
end

-- CellBaseline
section
open Complex Finset Set
open scoped ComplexConjugate
namespace YoungWu

private theorem range_residue_sum {q : ℕ} [NeZero q] (f : ZMod q→ℂ) :
    (∑ j∈range q,f (j:ZMod q))=∑ j : ZMod q,f j := by
  have hf (i : Fin q) : (ZMod.finEquiv q) i=(i.val:ZMod q) := by
    cases q with
    | zero => exact Fin.elim0 i
    | succ n => exact (Fin.cast_val_eq_self i).symm
  rw [←(ZMod.finEquiv q).toEquiv.sum_comp f]
  change _=∑ j : Fin q,f ((ZMod.finEquiv q) j)
  simp_rw [hf]
  exact (Fin.sum_univ_eq_sum_range (fun n : ℕ => f (n:ZMod q)) q).symm

end YoungWu
end

-- SampleEnvelope
section
open Finset Set
namespace YoungWu

abbrev unitSampleInterval := Set.Ioc (0:ℝ) 1

def SampleEnvelope (f w : ℝ→ℝ) : Prop :=
  ∃ g b : ℝ→ℝ, AntitoneOn g unitSampleInterval ∧ AntitoneOn b unitSampleInterval ∧
    ∀ x∈unitSampleInterval,0≤g x ∧ g x≤w x ∧ 0≤b x ∧ b x≤w x ∧ f x=g x-b x

theorem SampleEnvelope.of_anti {f w : ℝ→ℝ} (hm : AntitoneOn f unitSampleInterval)
    (hb : ∀ x∈unitSampleInterval, 0≤f x ∧ f x≤w x) : SampleEnvelope f w := by
  exact ⟨f,fun _ => 0,hm,fun _ _ _ _ _ => le_rfl,fun x hx =>
    ⟨(hb x hx).1,(hb x hx).2,le_rfl,(hb x hx).1.trans (hb x hx).2,(sub_zero _).symm⟩⟩

theorem SampleEnvelope.mono {f w W : ℝ→ℝ} (h : SampleEnvelope f w) (b : ∀ x∈unitSampleInterval,w x≤W x) :
    SampleEnvelope f W := by
  obtain ⟨g,b',gm,bm,Q⟩ := h
  refine ⟨g,b',gm,bm,fun x hx => ?_⟩
  obtain ⟨a,c,d,e,eq⟩ := Q x hx
  exact ⟨a,c.trans (b x hx),d,e.trans (b x hx),eq⟩

theorem SampleEnvelope.congr {f F w : ℝ→ℝ} (h : SampleEnvelope f w) (e : ∀ x∈unitSampleInterval,F x=f x) :
    SampleEnvelope F w := by
  obtain ⟨g,b,gm,bm,Q⟩ := h
  exact ⟨g,b,gm,bm,fun x hx => e x hx ▸ Q x hx⟩

theorem SampleEnvelope.add {f F w W : ℝ→ℝ} (h : SampleEnvelope f w) (h' : SampleEnvelope F W) :
    SampleEnvelope (fun x => f x+F x) (fun x => w x+W x) := by
  obtain ⟨a,b,am,bm,Q⟩ := h;obtain ⟨c,d,cm,dm,H⟩ := h'
  refine ⟨fun x => a x+c x,fun x => b x+d x,fun _ hx _ hy e => add_le_add (am hx hy e) (cm hx hy e),
    fun _ hx _ hy e => add_le_add (bm hx hy e) (dm hx hy e),fun x hx => ?_⟩
  obtain ⟨a0,ab,b0,bb,e⟩ := Q x hx;obtain ⟨c0,cb,d0,db,e'⟩ := H x hx
  exact ⟨add_nonneg a0 c0,add_le_add ab cb,add_nonneg b0 d0,add_le_add bb db,by dsimp only;rw [e,e'];ring⟩

theorem SampleEnvelope.sub {f F w W : ℝ→ℝ} (h : SampleEnvelope f w) (h' : SampleEnvelope F W) :
    SampleEnvelope (fun x => f x-F x) (fun x => w x+W x) := by
  obtain ⟨c,d,cm,dm,H⟩ := h'
  have neg : SampleEnvelope (fun x => -F x) W := by
    refine ⟨d,c,dm,cm,fun x hx => ?_⟩
    obtain ⟨c0,cb,d0,db,e⟩ := H x hx
    exact ⟨d0,db,c0,cb,by dsimp only;rw [e];ring⟩
  exact (h.add neg).congr (fun x _ => sub_eq_add_neg _ _)

theorem SampleEnvelope.mul {f F w W : ℝ→ℝ} (h : SampleEnvelope f w) (h' : SampleEnvelope F W) :
    SampleEnvelope (fun x => f x*F x) (fun x => 2*w x*W x) := by
  obtain ⟨a,b,am,bm,Q⟩ := h;obtain ⟨c,d,cm,dm,H⟩ := h'
  refine ⟨fun x => a x*c x+b x*d x,fun x => a x*d x+b x*c x,?_,?_,fun x hx => ?_⟩
  · intro x hx y hy e;exact add_le_add (mul_le_mul (am hx hy e) (cm hx hy e) (H y hy).1 (Q x hx).1)
      (mul_le_mul (bm hx hy e) (dm hx hy e) (H y hy).2.2.1 (Q x hx).2.2.1)
  · intro x hx y hy e;exact add_le_add (mul_le_mul (am hx hy e) (dm hx hy e) (H y hy).2.2.1 (Q x hx).1)
      (mul_le_mul (bm hx hy e) (cm hx hy e) (H y hy).1 (Q x hx).2.2.1)
  · obtain ⟨a0,ab,b0,bb,e⟩ := Q x hx;obtain ⟨c0,cb,d0,db,e'⟩ := H x hx
    have w0 := a0.trans ab
    refine ⟨by positivity,?_,by positivity,?_,by dsimp only;rw [e,e'];ring⟩ <;>
      (dsimp only;rw [two_mul,add_mul])
    · exact add_le_add (mul_le_mul ab cb c0 w0) (mul_le_mul bb db d0 w0)
    · exact add_le_add (mul_le_mul ab db d0 w0) (mul_le_mul bb cb c0 w0)

theorem SampleEnvelope.constant (c : ℝ) (hc : 0≤c) : SampleEnvelope (fun _ => c) (fun _ => c) :=
  SampleEnvelope.of_anti (fun _ _ _ _ _ => le_rfl) (fun _ _ => ⟨hc,le_rfl⟩)

end YoungWu
end

-- MatchHyperbola
section
open Finset Real
namespace YoungWu

private theorem harmonic_sum_bound (X : ℕ) :
    (∑ n∈Icc 1 X,(n:ℝ)⁻¹)≤1+Real.log X := by
  convert harmonic_le_one_add_log X using 1
  rw [harmonic_eq_sum_Icc];push_cast;rfl

end YoungWu
end

-- SecondTransform
section
open Complex Finset
namespace YoungWu

theorem hurwitz_twisted_second_moment {p : ℕ} [Fact p.Prime] (a : ZMod p) (an : a≠0) :
    (∑ χ∈(univ : Finset (DirichletCharacter ℂ p)).erase 1,
      χ a*((‖χ.LFunction (1/2)‖^2:ℝ):ℂ)) =
    ((p-1:ℕ):ℂ)*hurwitzCorrelation a := by
  classical
  let T := (univ : Finset (ZMod p)).erase 0
  let F (χ : DirichletCharacter ℂ p) := χ a*((‖χ.LFunction (1/2)‖^2:ℝ):ℂ)
  have total : (∑ χ,F χ)=((p-1:ℕ):ℂ)*rawHurwitzCorrelation a := by
    have expand (χ : DirichletCharacter ℂ p) : F χ=∑ b∈T,χ⁻¹ b*χ a*rawHurwitzCorrelation b := by
      dsimp only [F];rw [←hurwitzCorrelation_transform χ,mul_sum]
      apply sum_congr rfl;intro b _;ring
    simp_rw [expand];rw [sum_comm]
    have each (b : ZMod p) (hb : b∈T) :
        (∑ χ : DirichletCharacter ℂ p,χ⁻¹ b*χ a*rawHurwitzCorrelation b)=
        if b=a then ((p-1:ℕ):ℂ)*rawHurwitzCorrelation b else 0 := by
      rw [←sum_mul]
      simp_rw [MulChar.inv_apply']
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr (mem_erase.mp hb).1),
        Nat.totient_prime (Fact.out : p.Prime)]
      split_ifs <;> simp
    rw [sum_congr rfl each]
    simp [T,an]
  have remove := sum_erase_add univ F (mem_univ (1:DirichletCharacter ℂ p))
  have pn : ((p-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (by have := (Fact.out : p.Prime).two_le;omega)
  rw [total] at remove
  have one : F 1=((‖(1:DirichletCharacter ℂ p).LFunction (1/2)‖^2:ℝ):ℂ) := by
    simp [F,MulChar.one_apply (isUnit_iff_ne_zero.mpr an)]
  rw [one] at remove
  change (∑ χ∈(univ : Finset (DirichletCharacter ℂ p)).erase 1,F χ)=_
  rw [eq_sub_of_add_eq remove,hurwitzCorrelation];field_simp

end YoungWu
end

-- SecondSlopes
section
open Complex Finset
namespace YoungWu

noncomputable def hurwitzTwistedSecondTerm {p : ℕ} [Fact p.Prime] (a : ZMod p) (v : ℕ×ℕ) : ℂ :=
  ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel (a*(v.1:ZMod p)) (v.2:ZMod p)
    (fun κ => hurwitzSecondCoefficient p κ v.1 v.2)

theorem hurwitz_centered_second_afe {p : ℕ} [Fact p.Prime] (a : ZMod p) (an : a≠0) :
    HasSum (hurwitzTwistedSecondTerm a) (hurwitzCorrelation a) := by
  classical
  let T := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  have row (χ : DirichletCharacter ℂ p) (hχ : χ∈T) :=
    (hurwitz_second_moment_afe (((Nat.dvd_prime (Fact.out : p.Prime)).mp χ.conductor_dvd_level).resolve_left
      (fun e => (mem_erase.mp hχ).1 (χ.eq_one_iff_conductor_eq_one.mpr e))) (mem_erase.mp hχ).1).mul_left (χ a)
  have all := (hasSum_sum row).mul_left (((p-1:ℕ):ℂ)⁻¹)
  have pn : ((p-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (by have := (Fact.out : p.Prime).two_le;omega)
  rw [show (∑ χ∈T,χ a*((‖χ.LFunction (1/2)‖^2 : ℝ):ℂ))=_ from hurwitz_twisted_second_moment a an,
    inv_mul_cancel_left₀ pn] at all
  apply all.congr_fun
  intro v
  unfold hurwitzTwistedSecondTerm
  rw [←sum_prime_parity];congr 1
  apply sum_congr rfl;intro χ _
  rw [map_mul];ring

abbrev HurwitzSecondIndex := {i : ℕ×ℕ×ℕ // 0 < i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2 ∧ i.2.1.Coprime i.2.2}

def hurwitzSecondExpand (i : HurwitzSecondIndex) : ℕ×ℕ := (i.1.1*i.1.2.1,i.1.1*i.1.2.2)

private theorem expand_gcd (i : HurwitzSecondIndex) :
    (hurwitzSecondExpand i).1.gcd (hurwitzSecondExpand i).2=i.1.1 := by
  dsimp only [hurwitzSecondExpand];rw [Nat.gcd_mul_left,i.2.2.2.2.gcd_eq_one,mul_one]

private theorem expand_inj : Function.Injective hurwitzSecondExpand := by
  intro i j e
  have d := congrArg (fun x : ℕ×ℕ => x.1.gcd x.2) e
  change (hurwitzSecondExpand i).1.gcd (hurwitzSecondExpand i).2=(hurwitzSecondExpand j).1.gcd (hurwitzSecondExpand j).2 at d
  rw [expand_gcd,expand_gcd] at d
  have h := congrArg Prod.fst e
  have k := congrArg Prod.snd e
  change i.1.1*i.1.2.1=j.1.1*j.1.2.1 at h
  change i.1.1*i.1.2.2=j.1.1*j.1.2.2 at k
  rw [d] at h k
  exact Subtype.ext (Prod.ext d (Prod.ext (Nat.eq_of_mul_eq_mul_left j.2.1 h) (Nat.eq_of_mul_eq_mul_left j.2.1 k)))

private theorem expand_range {m n : ℕ} (mp : 0 < m) (np : 0 < n) :
    (m,n)∈Set.range hurwitzSecondExpand := by
  let d := m.gcd n
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ mp
  have md : d∣m := Nat.gcd_dvd_left _ _
  have nd : d∣n := Nat.gcd_dvd_right _ _
  have um : 0 < m/d := Nat.div_pos (Nat.le_of_dvd mp md) dp
  have vn : 0 < n/d := Nat.div_pos (Nat.le_of_dvd np nd) dp
  refine ⟨⟨(d,m/d,n/d),dp,um,vn,Nat.coprime_div_gcd_div_gcd dp⟩,?_⟩
  exact Prod.ext (Nat.mul_div_cancel' md) (Nat.mul_div_cancel' nd)

end YoungWu
end

-- SecondReduced
section
open Complex
namespace YoungWu

theorem hurwitz_second_reduced_coefficient (q κ d h k : ℕ) :
    hurwitzSecondCoefficient q κ (d*h) (d*k)=
      (((2:ℝ)/(d*Real.sqrt ((h:ℝ)*k)):ℝ):ℂ) * hurwitzSecondWeight κ (((d^2*h*k:ℕ):ℝ)/q) := by
  unfold hurwitzSecondCoefficient
  have prod : d*h*(d*k)=d^2*h*k := by ring
  rw [prod]
  congr 1
  let X := ((d*h:ℕ):ℝ)*(d*k:ℕ)
  have xp : 0≤X := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have sc : (((d*h:ℕ):ℂ)*(d*k:ℕ))^(-(1/2:ℂ))=((Real.sqrt X)⁻¹:ℝ) := by
    calc
      _ = (X:ℂ)^((-(1/2:ℝ):ℝ):ℂ) := by simp [X]
      _ = ((X^(-(1/2:ℝ)):ℝ):ℂ) := (Complex.ofReal_cpow xp _).symm
      _ = _ := by rw [Real.rpow_neg xp,←Real.sqrt_eq_rpow]
  rw [sc]
  have root : Real.sqrt X=(d:ℝ)*Real.sqrt ((h:ℝ)*k) := by
    have e : X=(d:ℝ)^2*((h:ℝ)*k) := by dsimp [X];push_cast;ring
    rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [root];push_cast;ring

private theorem scale_parity {p : ℕ} [Fact p.Prime] (a x y d : ZMod p) (dn : d≠0) (W : ℕ→ℂ) :
    primeParityKernel (a*(d*x)) (d*y) W=primeParityKernel (a*x) y W := by
  have scale (u v : ZMod p) : d*u=d*v ↔ u=v := mul_right_inj' dn
  have eq : a*(d*x)=d*(a*x) := by ring
  simp only [primeParityKernel,eq,mul_eq_zero,or_iff_right dn,←mul_neg,scale]

theorem hurwitz_reduced_second_term {p : ℕ} [Fact p.Prime] (a : ZMod p) (i : HurwitzSecondIndex) :
    hurwitzTwistedSecondTerm a (hurwitzSecondExpand i) =
    let d := i.1.1
    let h := i.1.2.1
    let k := i.1.2.2
    if (d:ZMod p)=0 then 0 else
      ((p-1:ℕ):ℂ)⁻¹*primeParityKernel (a*(h:ZMod p)) (k:ZMod p)
        (fun κ => (((2:ℝ)/(d*Real.sqrt ((h:ℝ)*k)):ℝ):ℂ) *
          hurwitzSecondWeight κ (((d^2*h*k:ℕ):ℝ)/p)) := by
  dsimp only [hurwitzTwistedSecondTerm,hurwitzSecondExpand]
  simp only [Nat.cast_mul,hurwitz_second_reduced_coefficient]
  split_ifs with dz
  · simp [dz,primeParityKernel]
  · rw [scale_parity _ _ _ _ dz]

end YoungWu
end

-- SecondTruncation
section
open Complex Finset
namespace YoungWu

private theorem hz_normalized_kernel {p : ℕ} [Fact p.Prime] (x y : ZMod p) (W : ℕ→ℂ) :
    ‖((p-1:ℕ):ℂ)⁻¹*primeParityKernel x y W‖≤‖W 0‖+‖W 1‖ := by
  classical
  let T := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  let B := ‖W 0‖+‖W 1‖
  have bz : 0≤B := by dsimp [B];positivity
  have h (χ : DirichletCharacter ℂ p) (_ : χ∈T) :
      ‖χ x*χ⁻¹ y*W (parity χ)‖≤B := by
    have ru := mul_le_mul (χ.norm_le_one x) (χ⁻¹.norm_le_one y) (norm_nonneg _) zero_le_one
    have f : ‖χ x‖*‖χ⁻¹ y‖≤1 := by simpa using ru
    simp only [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) f).trans
    dsimp [parity,B];split <;> linarith [norm_nonneg (W 0),norm_nonneg (W 1)]
  have card : T.card≤p-1 := by
    apply (card_le_card (erase_subset ..)).trans_eq
    rw [card_univ,←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_prime (Fact.out : p.Prime)]
  have pp : 0<((p-1:ℕ):ℝ) := Nat.cast_pos.mpr (by have := (Fact.out : p.Prime).two_le;omega)
  rw [norm_mul,norm_inv,Complex.norm_natCast,←sum_prime_parity]
  change _ * ‖∑ χ∈T,_‖≤B
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum h)) (inv_nonneg.mpr pp.le)).trans
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_of_le_one_left bz ((inv_mul_le_one₀ pp).mpr (Nat.cast_le.mpr card))

private theorem hz_coefficient_tail (κ : ℕ) {δ B : ℝ} (dp : 0<δ) (bp : 0≤B) :
    ∃ D : ℝ,0≤D ∧ ∀ (p m n : ℕ) [Fact p.Prime],(p:ℝ)^(1+δ)≤(m:ℝ)*n →
    ‖hurwitzSecondCoefficient p κ m n‖≤D*(p:ℝ)^(-B)*((m:ℝ)^(-(2:ℝ))*(n:ℝ)^(-(2:ℝ))) := by
  let r := (2+B)/δ
  have rp : 0≤r := by dsimp [r];positivity
  obtain ⟨C,cz,dec⟩ := hurwitz_second_weight_decay κ (A:=2+r) (by linarith)
  refine ⟨2*C,by positivity,fun p m n _ hmn => ?_⟩
  let X := (m:ℝ)*n
  let y := X/(p:ℝ)
  have pp : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp0 := zero_lt_one.trans_le pp
  have hy : (p:ℝ)^δ≤y := by
    apply (le_div_iff₀ pp0).mpr
    rw [Real.rpow_add pp0,Real.rpow_one,mul_comm] at hmn
    exact hmn
  have y1 := (Real.one_le_rpow pp dp.le).trans hy
  have yp := zero_lt_one.trans_le y1
  have x1 : 1≤X := (Real.one_le_rpow pp (show 0≤1+δ by linarith)).trans hmn
  have xp := zero_lt_one.trans_le x1
  have save := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos pp0 δ) hy (neg_nonpos.mpr rp)
  rw [←Real.rpow_mul pp0.le,show δ*(-r)= -(2+B) by dsimp [r];field_simp] at save
  have Xmul : y^(-(2:ℝ))*(p:ℝ)^(-(2+B))=(p:ℝ)^(-B)*X^(-(2:ℝ)) := by
    rw [show -(2+B)= -2+-B by ring,Real.rpow_add pp0]
    dsimp [y];rw [Real.rpow_neg (div_nonneg xp.le pp0.le),Real.rpow_neg pp0.le,Real.rpow_neg xp.le]
    norm_num only [Real.rpow_ofNat];field_simp
  have mag : ‖((m:ℂ)*n)^(-(1/2:ℂ))‖≤1 := by
    rw [show (m:ℂ)*n=(X:ℂ) by simp [X],Complex.norm_cpow_eq_rpow_re_of_pos xp]
    exact Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num)
  have hw := dec y1
  rw [show -(2+r)= -(2:ℝ)+ -r by ring,Real.rpow_add yp] at hw
  simp only [hurwitzSecondCoefficient,norm_mul,Complex.norm_ofNat,Nat.cast_mul]
  calc
    _ ≤ 2*1*(C*(y^(-(2:ℝ))*(p:ℝ)^(-(2+B)))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left mag (by norm_num)) _ (norm_nonneg _) (by norm_num)
      exact hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left save (by positivity)) cz)
    _ = _ := by rw [Xmul];dsimp only [X];rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)];ring

def hurwitzSecondCut (N : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 N)×ˢ(Icc 1 N)).filter (fun v => v.1*v.2≤N)

theorem hurwitz_centered_second_truncation {δ B : ℝ} (dp : 0<δ) (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime],∀ a : ZMod p,a≠0 →
    ‖hurwitzCorrelation a-∑v∈hurwitzSecondCut ⌊(p:ℝ)^(1+δ)⌋₊,hurwitzTwistedSecondTerm a v‖≤C*(p:ℝ)^(-B) := by
  classical
  obtain ⟨D,dz,even⟩ := hz_coefficient_tail 0 dp bp
  obtain ⟨E,ez,odd⟩ := hz_coefficient_tail 1 dp bp
  let w (n : ℕ) := (n:ℝ)^(-(2:ℝ))
  let W (z : ℕ×ℕ) := w z.1*w z.2
  have wn (n : ℕ) : 0≤w n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ws : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have sw : Summable W := ws.mul_of_nonneg ws wn wn
  have wz (z : ℕ×ℕ) : 0≤W z := mul_nonneg (wn _) (wn _)
  refine ⟨(D+E)*(∑' z,W z),mul_nonneg (add_nonneg dz ez) (tsum_nonneg wz),fun p _ a an => ?_⟩
  let P := hurwitzSecondCut ⌊(p:ℝ)^(1+δ)⌋₊
  let small (v : ℕ×ℕ) := if v∈P then hurwitzTwistedSecondTerm a v else 0
  let big := hurwitzTwistedSecondTerm a-small
  let A := (D+E)*(p:ℝ)^(-B)
  have az : 0≤A := by dsimp [A];positivity
  have s0 : HasSum small (∑ v∈P,hurwitzTwistedSecondTerm a v) := by
    have z : HasSum small (∑ v∈P,small v) := hasSum_sum_of_ne_finset_zero (s:=P) (fun v hv => by simp [small,hv])
    rwa [sum_congr rfl (fun v hv => show small v=hurwitzTwistedSecondTerm a v by simp [small,hv])] at z
  have hbig (v : ℕ×ℕ) : ‖big v‖≤A*W v := by
    have non := mul_nonneg az (wz v)
    rcases v with ⟨m,n⟩
    by_cases incl : (m,n)∈P
    · simpa [big,small,incl] using non
    by_cases mz : m=0
    · subst m;simpa [big,small,incl,hurwitzTwistedSecondTerm,primeParityKernel] using non
    by_cases nz : n=0
    · subst n;simpa [big,small,incl,hurwitzTwistedSecondTerm,primeParityKernel] using non
    have mp := Nat.pos_of_ne_zero mz
    have np := Nat.pos_of_ne_zero nz
    have out : ⌊(p:ℝ)^(1+δ)⌋₊ < m*n := by
      by_contra! h
      exact incl (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨mp,(Nat.le_mul_of_pos_right _ np).trans h⟩,
        mem_Icc.mpr ⟨np,(Nat.le_mul_of_pos_left _ mp).trans h⟩⟩,h⟩)
    have rate : (p:ℝ)^(1+δ)≤(m:ℝ)*n := by exact_mod_cast ((Nat.floor_lt' (mul_ne_zero mz nz)).mp out).le
    simp only [big,Pi.sub_apply,small,ite_eq_right incl,sub_zero]
    apply (hz_normalized_kernel ..).trans
    exact (add_le_add (even p m n rate) (odd p m n rate)).trans_eq (by dsimp only [A,W,w];ring)
  have sb := (hurwitz_centered_second_afe a an).sub s0
  have hm := sw.mul_left A
  have sn := Summable.of_nonneg_of_le (fun v => norm_nonneg (big v)) hbig hm
  change HasSum big _ at sb
  rw [←sb.tsum_eq]
  apply (norm_tsum_le_tsum_norm sn).trans
  exact (sn.tsum_le_tsum hbig hm).trans_eq (by rw [tsum_mul_left];dsimp [A];ring)

end YoungWu
end

-- SecondRays
section
open Complex Finset

namespace YoungWu

noncomputable def hurwitzSecondIndices (N : ℕ) : Finset HurwitzSecondIndex :=
  (hurwitzSecondCut N).preimage hurwitzSecondExpand YoungWu.expand_inj.injOn

def hurwitzSecondRay (i : HurwitzSecondIndex) : ℕ×ℕ := i.1.2

noncomputable def hurwitzSecondRays (N : ℕ) : Finset (ℕ×ℕ) :=
  (hurwitzSecondIndices N).image hurwitzSecondRay

noncomputable def hurwitzSecondGcds (N : ℕ) (v : ℕ×ℕ) : Finset ℕ :=
  ((hurwitzSecondIndices N).filter (fun i => hurwitzSecondRay i=v)).image (fun i => i.1.1)

noncomputable def hurwitzSecondRadialWeight (p N : ℕ) (v : ℕ×ℕ) (κ : ℕ) : ℂ :=
  ∑ d∈hurwitzSecondGcds N v,if (d:ZMod p)=0 then 0 else
    (((2:ℝ)/(d*Real.sqrt ((v.1:ℝ)*v.2)):ℝ):ℂ)*hurwitzSecondWeight κ (((d^2*v.1*v.2:ℕ):ℝ)/p)

private theorem mem_second_cut (N m n : ℕ) :
    (m,n)∈hurwitzSecondCut N ↔ 0 < m ∧ 0 < n ∧ m*n≤N := by
  simp only [hurwitzSecondCut,mem_filter,mem_product,mem_Icc]
  exact ⟨fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩,fun ⟨mp,np,b⟩ =>
    ⟨⟨⟨mp,(Nat.le_mul_of_pos_right _ np).trans b⟩,⟨np,(Nat.le_mul_of_pos_left _ mp).trans b⟩⟩,b⟩⟩

theorem hurwitz_second_gcds_iff {N d : ℕ} {v : ℕ×ℕ} (hv : v∈hurwitzSecondRays N) :
    d∈hurwitzSecondGcds N v ↔ 0 < d ∧ d^2*v.1*v.2≤N := by
  obtain ⟨j,_,hj⟩ := mem_image.mp hv
  constructor
  · intro hd
    obtain ⟨i,hi,dv⟩ := mem_image.mp hd
    obtain ⟨cut,eq⟩ := mem_filter.mp hi
    have entry : hurwitzSecondExpand i∈hurwitzSecondCut N := mem_preimage.mp cut
    have h := (mem_second_cut N (hurwitzSecondExpand i).1 (hurwitzSecondExpand i).2).mp entry
    change i.1.2=v at eq
    rw [←dv,←eq]
    exact ⟨i.2.1,(show i.1.1^2*i.1.2.1*i.1.2.2=i.1.1*i.1.2.1*(i.1.1*i.1.2.2) by ring).le.trans h.2.2⟩
  · rintro ⟨dp,cap⟩
    subst v
    let i : HurwitzSecondIndex := ⟨(d,j.1.2),dp,j.2.2⟩
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_preimage.mpr ?_,rfl⟩,rfl⟩
    apply (mem_second_cut N _ _).mpr
    refine ⟨Nat.mul_pos dp j.2.2.1,Nat.mul_pos dp j.2.2.2.1,?_⟩
    change d*j.1.2.1*(d*j.1.2.2)≤N
    dsimp only [hurwitzSecondRay] at cap
    exact (show d*j.1.2.1*(d*j.1.2.2)=d^2*j.1.2.1*j.1.2.2 by ring).le.trans cap

private theorem second_kernel_sum {p : ℕ} [Fact p.Prime] {β : Type*} (S : Finset β)
    (x y : ZMod p) (W : β→ℕ→ℂ) :
    primeParityKernel x y (fun κ => ∑ i∈S,W i κ) = ∑ i∈S,primeParityKernel x y (W i) := by
  rw [←sum_prime_parity];simp_rw [Finset.mul_sum];rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_prime_parity x y (W i))

theorem hurwitz_second_finite_rays {p : ℕ} [Fact p.Prime] (a : ZMod p) (N : ℕ) :
    (∑ i∈hurwitzSecondCut N,hurwitzTwistedSecondTerm a i)=
    ∑ v∈hurwitzSecondRays N,((p-1:ℕ):ℂ)⁻¹*primeParityKernel (a*(v.1:ZMod p)) (v.2:ZMod p)
      (hurwitzSecondRadialWeight p N v) := by
  classical
  let I := hurwitzSecondIndices N
  let S := hurwitzSecondRays N
  let E (i : HurwitzSecondIndex) := hurwitzTwistedSecondTerm a (hurwitzSecondExpand i)
  have im : I.image hurwitzSecondExpand=hurwitzSecondCut N := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_preimage.mp hi
    · intro h
      obtain ⟨hp,kp,_⟩ := (mem_second_cut N v.1 v.2).mp h
      obtain ⟨i,hi⟩ := YoungWu.expand_range hp kp
      exact mem_image.mpr ⟨i,mem_preimage.mpr (hi.symm ▸ h),hi⟩
  rw [←im,sum_image YoungWu.expand_inj.injOn]
  have sub (i : HurwitzSecondIndex) (hi : i∈I) : hurwitzSecondRay i∈S := mem_image_of_mem hurwitzSecondRay hi
  change (∑ i∈I,E i)=_
  rw [←sum_fiberwise_of_maps_to sub]
  apply sum_congr rfl
  intro v _
  let F := I.filter (fun i => hurwitzSecondRay i=v)
  let U (d κ : ℕ) := if (d:ZMod p)=0 then (0:ℂ) else
    (((2:ℝ)/(d*Real.sqrt ((v.1:ℝ)*v.2)):ℝ):ℂ)*hurwitzSecondWeight κ (((d^2*v.1*v.2:ℕ):ℝ)/p)
  have rad : hurwitzSecondRadialWeight p N v=fun κ => ∑ d∈F.image (fun i => i.1.1),U d κ := rfl
  rw [rad,second_kernel_sum,Finset.mul_sum]
  have inj : Set.InjOn (fun i : HurwitzSecondIndex => i.1.1) (↑F : Set HurwitzSecondIndex) := by
    intro i hi j hj d
    exact Subtype.ext (Prod.ext d ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  rw [sum_image inj]
  apply sum_congr rfl;intro i hi
  change hurwitzTwistedSecondTerm a (hurwitzSecondExpand i)=_
  rw [hurwitz_reduced_second_term]
  have ray := (mem_filter.mp hi).2
  change i.1.2=v at ray
  subst v
  dsimp only [U]
  split_ifs with dz
  · simp [primeParityKernel]
  · rfl

theorem hurwitz_centered_primitive_ray_truncation {δ B : ℝ} (dp : 0<δ) (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime],∀ a : ZMod p,a≠0 →
    let N := ⌊(p:ℝ)^(1+δ)⌋₊
    ‖hurwitzCorrelation a-∑ v∈hurwitzSecondRays N,((p-1:ℕ):ℂ)⁻¹*primeParityKernel
      (a*(v.1:ZMod p)) (v.2:ZMod p) (hurwitzSecondRadialWeight p N v)‖≤C*(p:ℝ)^(-B) := by
  obtain ⟨C,cz,h⟩ := hurwitz_centered_second_truncation dp bp
  refine ⟨C,cz,fun p _ a an => ?_⟩
  simpa only [hurwitz_second_finite_rays] using h p a an

end YoungWu
end

-- RayEnergy
section
open Complex Finset
open scoped ComplexConjugate Classical
namespace YoungWu

abbrev HurwitzSignedRay := (ℕ×ℕ)×Bool

noncomputable def hurwitzSignedRays (p N : ℕ) : Finset HurwitzSignedRay :=
  ((hurwitzSecondRays N).filter (fun v => (v.1:ZMod p)≠0 ∧ (v.2:ZMod p)≠0))×ˢuniv

noncomputable def hurwitzSignedRayResidue (p : ℕ) [Fact p.Prime] (i : HurwitzSignedRay) : ZMod p :=
  (if i.2 then -(i.1.2:ZMod p) else i.1.2)/(i.1.1:ZMod p)

noncomputable def hurwitzSignedRayWeight (p N : ℕ) (i : HurwitzSignedRay) : ℂ :=
  let W := hurwitzSecondRadialWeight p N i.1
  if i.2 then (W 0-W 1)/2 else (W 0+W 1)/2

noncomputable def hurwitzRayFunction {p : ℕ} [Fact p.Prime] (N : ℕ) (a : ZMod p) : ℂ :=
  ∑ i∈hurwitzSignedRays p N,if a=hurwitzSignedRayResidue p i then hurwitzSignedRayWeight p N i else 0

noncomputable def hurwitzRayTotal (p N : ℕ) : ℂ :=
  ∑ i∈hurwitzSignedRays p N,hurwitzSignedRayWeight p N i

private theorem parity_two (c x y : ℂ) (cn : c≠0) (P Q : Prop) [Decidable P] [Decidable Q] :
    c⁻¹*((if P then c else 0)*((x+y)/2)+(if Q then c else 0)*((x-y)/2)-x)=
    ((if Q then (x-y)/2 else 0)+(if P then (x+y)/2 else 0))-((x-y)/2+(x+y)/2)/c := by
  split_ifs <;> field_simp <;> ring

theorem hurwitz_ray_centered (p : ℕ) [Fact p.Prime] (N : ℕ) (a : ZMod p) (an : a≠0) :
    (∑ v∈hurwitzSecondRays N,((p-1:ℕ):ℂ)⁻¹*primeParityKernel (a*(v.1:ZMod p)) (v.2:ZMod p)
      (hurwitzSecondRadialWeight p N v)) =
      hurwitzRayFunction N a-hurwitzRayTotal p N/((p-1:ℕ):ℂ) := by
  classical
  let R := hurwitzSecondRays N
  let Q (v : ℕ×ℕ) := (v.1:ZMod p)≠0 ∧ (v.2:ZMod p)≠0
  let c := ((p-1:ℕ):ℂ)
  have cn : c≠0 := Nat.cast_ne_zero.mpr (by have := (Fact.out : p.Prime).two_le;omega)
  have kernel (v : ℕ×ℕ) :
      c⁻¹*primeParityKernel (a*(v.1:ZMod p)) (v.2:ZMod p) (hurwitzSecondRadialWeight p N v)=
      if Q v then
        (∑ s : Bool,if a=hurwitzSignedRayResidue p (v,s) then hurwitzSignedRayWeight p N (v,s) else 0)-
        (∑ s : Bool,hurwitzSignedRayWeight p N (v,s))/c else 0 := by
    by_cases q : Q v
    · rw [ite_eq_left q]
      obtain ⟨hn,kn⟩ := q
      have u : ¬(a*(v.1:ZMod p)=0 ∨ (v.2:ZMod p)=0) := not_or_intro (mul_ne_zero an hn) kn
      have plus : a=(v.2:ZMod p)/(v.1:ZMod p) ↔ (v.2:ZMod p)=a*v.1 := by rw [eq_div_iff hn,eq_comm]
      have minus : a= -(v.2:ZMod p)/(v.1:ZMod p) ↔ (v.2:ZMod p)= -(a*v.1) := by rw [eq_div_iff hn];constructor <;> intro e <;> linear_combination e
      simp only [primeParityKernel,ite_eq_right u,Fintype.sum_bool,hurwitzSignedRayResidue,hurwitzSignedRayWeight,
        Bool.false_eq_true,ite_true,ite_false,plus,minus]
      exact parity_two c (hurwitzSecondRadialWeight p N v 0) (hurwitzSecondRadialWeight p N v 1) cn
        ((v.2:ZMod p)=a*v.1) ((v.2:ZMod p)= -(a*v.1))
    · rw [ite_eq_right q]
      have nz : a*(v.1:ZMod p)=0 ∨ (v.2:ZMod p)=0 := by
        dsimp [Q] at q
        by_cases h : (v.1:ZMod p)=0
        · exact Or.inl (by rw [h,mul_zero])
        · exact Or.inr (by by_contra w;exact q ⟨h,w⟩)
      simp only [primeParityKernel,ite_eq_left nz,mul_zero]
  change (∑ v∈R,c⁻¹*_)=_
  simp_rw [kernel]
  rw [←sum_filter,sum_sub_distrib,←sum_div]
  simp only [hurwitzRayFunction,hurwitzRayTotal,hurwitzSignedRays,sum_product,R,Q,c]

private theorem signed_residue_ne_zero {p N : ℕ} [Fact p.Prime]
    {i : HurwitzSignedRay} (hi : i∈hurwitzSignedRays p N) : hurwitzSignedRayResidue p i≠0 := by
  obtain ⟨hn,kn⟩ := (mem_filter.mp (mem_product.mp hi).1).2
  unfold hurwitzSignedRayResidue
  exact div_ne_zero (by split <;> simpa using kn) hn

theorem hurwitz_signed_ray_energy (p : ℕ) [Fact p.Prime] (N : ℕ) :
    (∑ a∈(univ : Finset (ZMod p)).erase 0,hurwitzRayFunction N a*conj (hurwitzRayFunction N a))=
    ∑ i∈hurwitzSignedRays p N,∑ j∈hurwitzSignedRays p N,
      if hurwitzSignedRayResidue p i=hurwitzSignedRayResidue p j then
        hurwitzSignedRayWeight p N i*conj (hurwitzSignedRayWeight p N j) else 0 := by
  classical
  let P := (univ : Finset (ZMod p)).erase 0
  let S := hurwitzSignedRays p N
  let w := hurwitzSignedRayWeight p N
  let r := hurwitzSignedRayResidue p
  let F := hurwitzRayFunction (p:=p) N
  have row (a : ZMod p) :
      F a*conj (F a)=∑ i∈S,if a=r i then w i*conj (F a) else 0 := by
    change (∑ i∈S,if a=r i then w i else 0)*_=_
    rw [sum_mul];apply sum_congr rfl;intro i _;split_ifs <;> simp
  change (∑ a∈P,F a*conj (F a))=_
  simp_rw [row];rw [sum_comm]
  apply sum_congr rfl;intro i hi
  have ri : r i∈P := mem_erase.mpr ⟨signed_residue_ne_zero hi,mem_univ _⟩
  rw [sum_ite_eq',ite_eq_left ri]
  change w i*conj (∑ j∈S,if r i=r j then w j else 0)=_
  rw [map_sum,Finset.mul_sum]
  apply sum_congr rfl;intro j _;split_ifs <;> simp [w]

theorem hurwitz_centered_ray_energy (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ((∑ a∈(univ : Finset (ZMod p)).erase 0,
      ‖hurwitzRayFunction N a-hurwitzRayTotal p N/((p-1:ℕ):ℂ)‖^2 : ℝ):ℂ)=
    (∑ i∈hurwitzSignedRays p N,∑ j∈hurwitzSignedRays p N,
      if hurwitzSignedRayResidue p i=hurwitzSignedRayResidue p j then
        hurwitzSignedRayWeight p N i*conj (hurwitzSignedRayWeight p N j) else 0)-
      hurwitzRayTotal p N*conj (hurwitzRayTotal p N)/((p-1:ℕ):ℂ) := by
  classical
  let P := (univ : Finset (ZMod p)).erase 0
  let F := hurwitzRayFunction (p:=p) N
  let W := hurwitzRayTotal p N
  let n := ((p-1:ℕ):ℂ)
  have pn : n≠0 := Nat.cast_ne_zero.mpr (by have := (Fact.out : p.Prime).two_le;omega)
  have nc : (P.card:ℂ)=n := by simp [P,n,ZMod.card]
  have sum : (∑ a∈P,F a)=W := by
    dsimp [F,hurwitzRayFunction,W,hurwitzRayTotal]
    rw [sum_comm]
    apply sum_congr rfl;intro i hi
    rw [sum_ite_eq',ite_eq_left (mem_erase.mpr ⟨signed_residue_ne_zero hi,mem_univ _⟩)]
  have norm (w : ℂ) : ((‖w‖^2:ℝ):ℂ)=w*conj w := by rw [←Complex.normSq_eq_norm_sq,Complex.mul_conj]
  have each (a : ZMod p) :
      ((‖F a-W/n‖^2:ℝ):ℂ)=F a*conj (F a)-F a*conj W/n-(W/n)*conj (F a)+(W*conj W)/(n*n) := by
    rw [norm,map_sub,map_div₀,show conj n=n by simp [n]];ring
  change ((∑ a∈P,‖F a-W/n‖^2:ℝ):ℂ)=_
  rw [Complex.ofReal_sum]
  simp_rw [each]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_div,←sum_mul,←Finset.mul_sum,
    ←map_sum,sum,sum_const,nsmul_eq_mul,nc]
  change (∑ a∈P,F a*conj (F a)) - _ - _ + _ = _
  rw [show (∑ a∈P,F a*conj (F a))=_ from hurwitz_signed_ray_energy p N]
  change _-W*conj W/n-W/n*conj W+n*(W*conj W/(n*n))=_-W*conj W/n
  field_simp;ring

end YoungWu
end

-- RayCross
section
open Complex Finset
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzUnitRays (p N : ℕ) : Finset (ℕ×ℕ) :=
  (hurwitzSecondRays N).filter (fun v => (v.1:ZMod p)≠0 ∧ (v.2:ZMod p)≠0)

noncomputable def hurwitzRayBucket (p N : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) : ℂ :=
  ∑ s : Bool,∑ t : Bool,∑ z∈S.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),
    hurwitzSignedRayWeight p N (z.1,s)*conj (hurwitzSignedRayWeight p N (z.2,t))

def hurwitzRayArea (v : ℕ×ℕ) : ℝ := (v.1*v.2:ℕ)

def hurwitzSmallRay (p : ℕ) (v : ℕ×ℕ) : Prop := hurwitzRayArea v≤(p:ℝ)^(6/7:ℝ)

theorem hurwitz_second_ray_facts {N : ℕ} {v : ℕ×ℕ} (hv : v∈hurwitzSecondRays N) :
    0<v.1 ∧ 0<v.2 ∧ v.1.Coprime v.2 ∧ v.1*v.2≤N := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  have cut : hurwitzSecondExpand i∈hurwitzSecondCut N := mem_preimage.mp hi
  have cap := (mem_filter.mp cut).2
  exact ⟨i.2.2.1,i.2.2.2.1,i.2.2.2.2,(Nat.mul_le_mul (Nat.le_mul_of_pos_left _ i.2.1)
    (Nat.le_mul_of_pos_left _ i.2.1)).trans cap⟩

private theorem reduced_ne {x y : ℕ×ℕ} {N : ℕ} (hx : x∈hurwitzSecondRays N)
    (hy : y∈hurwitzSecondRays N) (hn : x≠y) : x.1*y.2≠y.1*x.2 := by
  obtain ⟨xp,_,xc,_⟩ := hurwitz_second_ray_facts hx
  obtain ⟨_,_,yc,_⟩ := hurwitz_second_ray_facts hy
  intro e
  have d1 : x.1∣y.1 := xc.dvd_of_dvd_mul_right (e ▸ dvd_mul_right x.1 y.2)
  have d2 : y.1∣x.1 := yc.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right y.1 x.2)
  have f := Nat.dvd_antisymm d1 d2
  rw [←f] at e
  exact hn (Prod.ext f (Nat.eq_of_mul_eq_mul_left xp e.symm))

private theorem ray_congruence {p N : ℕ} [Fact p.Prime] {x y : ℕ×ℕ}
    (hx : x∈hurwitzUnitRays p N) (hy : y∈hurwitzUnitRays p N)
    (s t : Bool) (e : hurwitzSignedRayResidue p (x,s)=hurwitzSignedRayResidue p (y,t)) :
    ((y.1*x.2:ℕ):ZMod p)=(if s.xor t then -((x.1*y.2:ℕ):ZMod p) else ((x.1*y.2:ℕ):ZMod p)) := by
  have hn := (mem_filter.mp hx).2.1
  have kn := (mem_filter.mp hy).2.1
  cases s <;> cases t <;> unfold hurwitzSignedRayResidue at e <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] at e <;>
    replace e := (div_eq_div_iff hn kn).mp e <;> simp <;> first | linear_combination e | linear_combination -e

theorem hurwitz_full_ray_bucket (p N : ℕ) [Fact p.Prime] :
    (∑ i∈hurwitzSignedRays p N,∑ j∈hurwitzSignedRays p N,
      if hurwitzSignedRayResidue p i=hurwitzSignedRayResidue p j then
        hurwitzSignedRayWeight p N i*conj (hurwitzSignedRayWeight p N j) else 0)=
    hurwitzRayBucket p N (hurwitzUnitRays p N ×ˢ hurwitzUnitRays p N) := by
  classical
  let G := hurwitzUnitRays p N
  let f (x : ℕ×ℕ) (s : Bool) (y : ℕ×ℕ) (t : Bool) := if hurwitzSignedRayResidue p (x,s)=hurwitzSignedRayResidue p (y,t) then
    hurwitzSignedRayWeight p N (x,s)*conj (hurwitzSignedRayWeight p N (y,t)) else 0
  rw [show hurwitzSignedRays p N = G×ˢ(univ : Finset Bool) from rfl]
  simp only [hurwitzRayBucket,sum_filter,sum_product]
  change (∑ x∈G,∑ s : Bool,∑ y∈G,∑ t : Bool,f x s y t)=∑ s : Bool,∑ t : Bool,∑ x∈G,∑ y∈G,f x s y t
  rw [sum_comm]
  apply sum_congr rfl;intro s _
  calc
    _ = ∑ x∈G,∑ t : Bool,∑ y∈G,f x s y t := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

end YoungWu
end

-- SlopeMoebius
section
open Finset Real

namespace YoungWu

private theorem slope_moebius_one (n : ℕ) :
    (∑ d∈n.divisors,(ArithmeticFunction.moebius d:ℝ))=if n=1 then 1 else 0 := by
  have H := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℝ)) n
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] using H

noncomputable def hurwitzLocalModel (l c : ℝ) (x : ℕ×ℕ) : ℝ :=
  ((l-log x.1-log x.2)^2+c^2)/((x.1:ℝ)*x.2)

theorem hurwitz_slope_model_scale {d : ℕ} (hd : 0<d) {x : ℕ×ℕ} (hh : 0<x.1)
    (hk : 0<x.2) (l c : ℝ) :
    hurwitzLocalModel l c (d*x.1,d*x.2) =
      ((d:ℝ)^2)⁻¹*hurwitzLocalModel (l-2*log d) c x := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have hp : (0:ℝ)<x.1 := by exact_mod_cast hh
  have kp : (0:ℝ)<x.2 := by exact_mod_cast hk
  simp only [hurwitzLocalModel,Nat.cast_mul,Real.log_mul dp.ne' hp.ne',Real.log_mul dp.ne' kp.ne']
  field_simp;ring

end YoungWu
end

-- SectorMoment
section
open Finset Real

namespace YoungWu

noncomputable def hurwitzPolynomial (a : Fin 5→ℝ) (p : ℕ) : ℝ :=
  ∑ j : Fin 5,a j*(log p)^j.val

theorem hurwitz_log_six {ε : ℝ} (ep : 0<ε) {p : ℝ} (hp : 1≤p) :
    (1+log p)^6≤(1+6/ε)^6*p^ε := by
  let t := ε/6
  have tp : 0<t := by dsimp [t];linarith
  have a := log_le_rpow_div (zero_le_one.trans hp) tp
  have b := one_le_rpow hp tp.le
  have c : 1+log p≤(1+6/ε)*p^t := by
    rw [add_mul,one_mul];apply add_le_add b
    exact a.trans_eq (by dsimp [t];ring)
  apply (pow_le_pow_left₀ (by linarith [log_nonneg hp]) c 6).trans_eq
  rw [mul_pow,←rpow_mul_natCast (zero_le_one.trans hp)];dsimp [t];norm_num

end YoungWu
end

-- SecondRadialBound
section
open Finset Real
namespace YoungWu

theorem hurwitz_second_radial_bound (κ : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {p N : ℕ} {v : ℕ×ℕ},0<p → v∈hurwitzSecondRays N →
      ‖hurwitzSecondRadialWeight p N v κ‖ ≤ C*(1+log (N:ℝ))/sqrt ((v.1:ℝ)*v.2) := by
  obtain ⟨C,c0,H⟩ := hurwitz_second_weight_bounded κ
  refine ⟨2*C,by positivity,?_⟩
  intro p N v pp hv
  have vr : 0<v.1 ∧ 0<v.2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i.2.2.1,i.2.2.2.1⟩
  let w := sqrt ((v.1:ℝ)*v.2)
  have w0 : 0≤w := sqrt_nonneg _
  let S := hurwitzSecondGcds N v
  have sub : S⊆Icc 1 N := by
    intro d hd
    obtain ⟨dp,cap⟩ := (hurwitz_second_gcds_iff hv).mp hd
    refine mem_Icc.mpr ⟨dp,?_⟩
    calc
      d ≤ d^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right d dp
      _ ≤ d^2*v.1 := Nat.le_mul_of_pos_right _ vr.1
      _ ≤ d^2*v.1*v.2 := Nat.le_mul_of_pos_right _ vr.2
      _ ≤ N := cap
  let f (d : ℕ) : ℂ := if (d:ZMod p)=0 then 0 else
    (((2:ℝ)/(d*w):ℝ):ℂ)*hurwitzSecondWeight κ (((d^2*v.1*v.2:ℕ):ℝ)/p)
  have bound (d : ℕ) (hd : d∈S) : ‖f d‖ ≤ (2*C/w)*(d:ℝ)⁻¹ := by
    have dp := (mem_Icc.mp (sub hd)).1
    have y : 0<((d^2*v.1*v.2:ℕ):ℝ)/p := div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (pow_pos dp 2) vr.1) vr.2)) (Nat.cast_pos.mpr pp)
    dsimp only [f]
    split
    · rw [norm_zero];positivity
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (H y) (by positivity)).trans_eq (by ring)
  change ‖∑ d∈S,f d‖≤_
  apply (norm_sum_le ..).trans ((sum_le_sum bound).trans ?_)
  rw [←mul_sum]
  have harmonic : (∑ d∈S,(d:ℝ)⁻¹)≤1+log (N:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => by positivity)).trans
    have e := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at e
    push_cast at e
    exact e
  exact (mul_le_mul_of_nonneg_left harmonic (by positivity : 0≤2*C/w)).trans_eq (by dsimp only [w];ring)

end YoungWu
end

-- SparseMean
section
open Finset Real

namespace YoungWu

theorem hurwitz_finite_sparse_bound {σ : ℝ} (hs : 0<σ) (hc : σ≤1) :
    ∃ A : ℝ,0≤A ∧ ∀ (p N : ℕ) [Fact p.Prime],3≤p → N≤p^3 →
    |finiteSparse p N|≤A*(p:ℝ)^(8*σ)*(sqrt N/p)*(1+log (N+1:ℕ))^2 := by
  classical
  obtain ⟨C,cp,H⟩ := hurwitz_congruence_size hs hc
  refine ⟨12*C,by positivity,fun p N _ hp ncap => ?_⟩
  let a := C*(p:ℝ)^(8*σ)
  let M := a*sqrt N
  let F (s : Bool) (z : ℕ×ℕ) : ℝ := if (z.2:ZMod p)=(if s then -(z.1:ZMod p) else z.1) then
      ((z.1:ℝ)*z.2)⁻¹ else 0
  have Hm : 0≤M := by dsimp [M,a];positivity
  have small (z : ℕ×ℕ) (hz : z∈productPairs N) :
      ‖congruenceTerm p z‖≤M*(F false z+F true z) := by
    obtain ⟨hm,hn,_,prod⟩ := mem_productPairs.mp hz
    have mz : z.1≤p^3 := ((Nat.le_mul_of_pos_right z.1 hn).trans prod).trans ncap
    have nz : z.2≤p^3 := ((Nat.le_mul_of_pos_left z.2 hm).trans prod).trans ncap
    let x := (z.1:ℝ)*z.2
    have xp : 0<x := mul_pos (by exact_mod_cast hm) (by exact_mod_cast hn)
    have root := sqrt_le_sqrt (by dsimp [x];exact_mod_cast prod : x≤(N:ℝ))
    have w : a/sqrt x≤M*x⁻¹ := by
      rw [←div_eq_mul_inv,div_le_div_iff₀ (sqrt_pos.mpr xp) xp]
      have r := mul_le_mul_of_nonneg_right root (sqrt_nonneg x)
      rw [mul_self_sqrt xp.le] at r
      exact (mul_le_mul_of_nonneg_left r (by dsimp [a];positivity)).trans_eq (by dsimp [M];ring)
    apply (H p z.1 z.2 hp hm hn mz nz).trans
    change a/sqrt x*((if (z.2:ZMod p)=z.1 then 1 else 0)+(if (z.2:ZMod p)= -z.1 then 1 else 0)) ≤ M*((if (z.2:ZMod p)=z.1 then x⁻¹ else 0)+(if (z.2:ZMod p)= -z.1 then x⁻¹ else 0))
    split_ifs <;> nlinarith only [w]
  change |(∑ z∈productPairs N,congruenceTerm p z).re|≤_
  apply (Complex.abs_re_le_norm _).trans ((norm_sum_le ..).trans ((sum_le_sum small).trans ?_))
  rw [←Finset.mul_sum,sum_add_distrib]
  have u := hurwitz_sparse_harmonic p N false
  have v := hurwitz_sparse_harmonic p N true
  apply (mul_le_mul_of_nonneg_left (add_le_add u v) Hm).trans_eq
  dsimp [M,a];ring

theorem hurwitz_finite_sparse_subpower {ε : ℝ} (he : 0<ε) :
    ∃ δ A : ℝ,0<δ ∧ 0≤A ∧ ∀ (p : ℕ) [Fact p.Prime],3≤p →
    |finiteSparse p ⌊(p:ℝ)^(2+δ)⌋₊|≤A*(p:ℝ)^ε := by
  let t := min (ε/12) (1/4:ℝ)
  have tp : 0<t := lt_min (by positivity) (by norm_num)
  have tc : t≤1 := (min_le_right ..).trans (by norm_num)
  have ex : 8*t+t/2+t≤ε := by dsimp [t];linarith [min_le_left (ε/12) (1/4:ℝ)]
  obtain ⟨A,ap,H⟩ := hurwitz_finite_sparse_bound tp tc
  let B := (4:ℝ)^2*(1+6/t)^6
  have bp : 0≤B := by dsimp [B];positivity
  refine ⟨t,A*B,tp,mul_nonneg ap bp,fun p _ hp => ?_⟩
  have pp : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have p0 := zero_lt_one.trans_le pp
  let N := ⌊(p:ℝ)^(2+t)⌋₊
  have cap : (N:ℝ)≤(p:ℝ)^(2+t) := Nat.floor_le (rpow_nonneg p0.le _)
  have nc : N≤p^3 := by
    exact_mod_cast (cap.trans ((rpow_le_rpow_of_exponent_le pp (show 2+t≤(3:ℝ) by linarith)).trans_eq (rpow_natCast (p:ℝ) 3)))
  have sqrtB : sqrt (N:ℝ)/(p:ℝ)≤(p:ℝ)^(t/2) := by
    apply (div_le_div_of_nonneg_right (sqrt_le_sqrt cap) p0.le).trans_eq
    rw [sqrt_eq_rpow,←rpow_mul p0.le,←rpow_sub_one p0.ne'];congr 1;ring
  have Np : (1:ℝ)≤((N+1:ℕ):ℝ) := by exact_mod_cast (show 1≤N+1 by omega)
  have sz : N+1≤p^4 := by nlinarith [Nat.mul_le_mul_right (p^3) (show 2≤p by omega),Nat.one_le_pow 3 p (by omega)]
  have l := log_le_log (zero_lt_one.trans_le Np) (by exact_mod_cast sz : ((N+1:ℕ):ℝ)≤(p:ℝ)^4)
  rw [log_pow] at l
  have lp := log_nonneg pp
  have w : (1+log (N+1:ℕ))^2≤B*(p:ℝ)^t := by
    have b := pow_le_pow_left₀ (by linarith [log_nonneg Np] : 0≤1+log (N+1:ℕ))
      (by norm_num only [Nat.cast_ofNat] at l;linarith : 1+log (N+1:ℕ)≤4*(1+log (p:ℝ))) 2
    rw [mul_pow] at b
    have h := (pow_le_pow_right₀ (by linarith : 1≤1+log (p:ℝ)) (by decide : 2≤6)).trans (hurwitz_log_six tp pp)
    exact b.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4^2)).trans_eq (by dsimp [B];ring))
  apply (H p N hp nc).trans
  calc
    _ ≤ A*(p:ℝ)^(8*t)*(p:ℝ)^(t/2)*(B*(p:ℝ)^t) := by gcongr
    _ = (A*B)*(p:ℝ)^(8*t+t/2+t) := by rw [rpow_add p0,rpow_add p0];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le pp ex) (mul_nonneg ap bp)

end YoungWu
end

-- ComplementCriterion
section
open Finset Real

namespace YoungWu

def HurwitzPrimeError (F : (p : ℕ) → [Fact p.Prime] → ℝ) : Prop :=
  ∀ ε : ℝ,0<ε → ∃ C : ℝ,0<C ∧ ∀ (p : ℕ) [Fact p.Prime],3≤p →
    |F p|≤C*(p:ℝ)^(-(1/14:ℝ)+ε)

private theorem hz_prime_sub {F G : (p : ℕ) → [Fact p.Prime] → ℝ}
    (hf : HurwitzPrimeError F) (hg : HurwitzPrimeError G) :
    HurwitzPrimeError (fun p _ => F p-G p) := by
  intro ε he
  obtain ⟨A,ap,a⟩ := hf ε he
  obtain ⟨B,bp,b⟩ := hg ε he
  refine ⟨A+B,by positivity,fun p _ hp => ?_⟩
  exact (abs_sub _ _).trans ((add_le_add (a p hp) (b p hp)).trans_eq (add_mul ..).symm)

private theorem hz_prime_add {F G : (p : ℕ) → [Fact p.Prime] → ℝ}
    (hf : HurwitzPrimeError F) (hg : HurwitzPrimeError G) :
    HurwitzPrimeError (fun p _ => F p+G p) := by
  intro ε he
  obtain ⟨A,ap,a⟩ := hf ε he
  obtain ⟨B,bp,b⟩ := hg ε he
  refine ⟨A+B,by positivity,fun p _ hp => ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (a p hp) (b p hp)).trans_eq (add_mul ..).symm)

set_option maxRecDepth 8192 in
private theorem hz_large_primes {F : (p : ℕ) → [Fact p.Prime] → ℝ}
    (h : ∀ ε : ℝ,0<ε → ∃ C : ℝ,0<C ∧ ∀ (p : ℕ) [Fact p.Prime],128<p →
      |F p|≤C*(p:ℝ)^(-(1/14:ℝ)+ε)) : HurwitzPrimeError F := by
  classical
  intro ε he
  obtain ⟨C,cp,H⟩ := h ε he
  let w (p : ℕ) := (p:ℝ)^(-(1/14:ℝ)+ε)
  let g (p : ℕ) := if t : p.Prime then |@F p ⟨t⟩|/w p else 0
  have g0 (i : ℕ) : 0≤g i := by
    dsimp [g];split
    · exact div_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  let D := ∑ i∈range 129,g i
  have d0 : 0≤D := Finset.sum_nonneg (fun i _ => g0 i)
  refine ⟨C+D,by linarith,fun p hp hp3 => ?_⟩
  have wp : 0<w p := rpow_pos_of_pos (by exact_mod_cast (show 0<p by omega)) _
  by_cases large : 128<p
  · exact (H p large).trans (mul_le_mul_of_nonneg_right (by linarith) wp.le)
  · have bound : g p≤D := single_le_sum (fun i _ => g0 i) (mem_range.mpr (by omega))
    dsimp only [g] at bound
    rw [dite_eq_left hp.out] at bound
    exact ((div_le_iff₀ wp).mp bound).trans (mul_le_mul_of_nonneg_right (by linarith) wp.le)

private theorem hz_poly_bound (a : Fin 5→ℝ) {p : ℕ} (hp : (1:ℝ)≤p) :
    |hurwitzPolynomial a p|≤(∑ i : Fin 5,|a i|)*(1+log p)^6 := by
  rw [hurwitzPolynomial,Finset.sum_mul]
  apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  have lp := log_nonneg hp
  rw [abs_mul,abs_of_nonneg (pow_nonneg lp _)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ lp (by linarith : log (p:ℝ)≤1+log p) _).trans
    (pow_le_pow_right₀ (by linarith) (by omega : i.val≤6))) (abs_nonneg _)

end YoungWu
end

-- PrimeSubpower
section
open Finset Real

namespace YoungWu



theorem hurwitz_prime_moment_subpower {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime],3≤p → centralMoment p≤C*(p:ℝ)^ε := by
  obtain ⟨δ,A,dp,ap,F⟩ := hurwitz_finite_sparse_subpower he
  obtain ⟨D,d0,T⟩ := finite_sparse_error dp (B:=0) le_rfl
  obtain ⟨v3,v2,v1,v0,E,e0,V⟩ := sparse_correction
  obtain ⟨u3,u2,u1,u0,B,b0,U⟩ := diagonal_asymptotic
  let a : Fin 5→ℝ := ![u0-v0,u1-v1,u2-v2,u3-v3,1/(2*π^2)]
  let M := (∑ j : Fin 5,|a j|)*(1+6/ε)^6
  have mp : 0≤M := by dsimp [M];positivity
  refine ⟨A+M+(D+E+B),by positivity,fun p _ hp => ?_⟩
  have pp : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have pos := zero_lt_one.trans_le pp
  have pe := one_le_rpow pp he.le
  let N := ⌊(p:ℝ)^(2+δ)⌋₊
  let diag := (∑' n,diagonalTerm p n).re
  have id : centralMoment p=diag+unequalPairs p := by
    simpa only [Complex.ofReal_re,Complex.add_re,unequalPairs,diag] using
      congrArg Complex.re (central_diagonal_offDiagonal hp)
  have eqp : mainTerm u3 u2 u1 u0 p-lowerTerms v3 v2 v1 v0 p=hurwitzPolynomial a p := by
    simp [a,mainTerm,lowerTerms,hurwitzPolynomial,Fin.sum_univ_succ];ring
  have polynomial : hurwitzPolynomial a p≤M*(p:ℝ)^ε := by
    apply (le_abs_self _).trans ((hz_poly_bound a pp).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hurwitz_log_six he pp) (sum_nonneg (fun _ _ => abs_nonneg _))).trans_eq (by dsimp [M];ring)
  have diagB := (le_abs_self _).trans (U p hp)
  change diag-mainTerm u3 u2 u1 u0 p≤_ at diagB
  have negB := (neg_le_abs _).trans (V p hp)
  have trunc := (le_abs_self _).trans (T p hp)
  simp only [neg_zero,rpow_zero,mul_one] at trunc
  change sparsePairs p-finiteSparse p N≤D at trunc
  have absF := (le_abs_self _).trans (F p hp)
  change finiteSparse p N≤_ at absF
  have a1 := mul_le_of_le_one_right e0 (rpow_le_one_of_one_le_of_nonpos pp (by norm_num : -(1/2:ℝ)≤0))
  have a2 := mul_le_of_le_one_right b0 (rpow_le_one_of_one_le_of_nonpos pp (by norm_num : -(1/4:ℝ)≤0))
  have big := le_mul_of_one_le_right (by positivity : 0≤D+E+B) pe
  rw [id];linarith

end YoungWu
end

-- RayExtraction
section
open Complex Finset
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzRayPairs (p N : ℕ) := hurwitzUnitRays p N ×ˢ hurwitzUnitRays p N
private theorem ray_ratio {p : ℕ} (hp : 3≤p) :
    1≤((p-1:ℕ):ℝ)/(p-2:ℕ) ∧ ((p-1:ℕ):ℝ)/(p-2:ℕ)≤2 := by
  have pr : 0<((p-2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · apply (le_div_iff₀ pr).mpr;rw [one_mul];exact_mod_cast (by omega : p-2≤p-1)
  · apply (div_le_iff₀ pr).mpr;exact_mod_cast (by omega : p-1≤2*(p-2))

theorem hurwitz_central_ray_approximation {η : ℝ} (ep : 0<η) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime],3≤p →
    let N := ⌊(p:ℝ)^(1+η)⌋₊
    |centralMoment p-((p-1:ℕ):ℝ)/(p-2:ℕ)*(∑ a∈(univ : Finset (ZMod p)).erase 0,
      ‖hurwitzRayFunction N a-hurwitzRayTotal p N/((p-1:ℕ):ℂ)‖^2)|≤C/(p:ℝ)^2 := by
  obtain ⟨A,az,a⟩ := hurwitz_centered_primitive_ray_truncation ep (by norm_num : 0≤(4:ℝ))
  obtain ⟨D,dz,d⟩ := hurwitz_prime_moment_subpower (by norm_num : 0<(1:ℝ))
  let K := A*(2*(D+1)+A)
  have kz : 0≤K := by dsimp [K];positivity
  refine ⟨2*K,by positivity,?_⟩
  intro p _ hp N
  have pr : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have pp := zero_lt_one.trans_le pr
  let S := (univ : Finset (ZMod p)).erase 0
  let R := ((p-1:ℕ):ℝ)/(p-2:ℕ)
  let H := hurwitzCorrelation (p:=p)
  let F (b : ZMod p) := hurwitzRayFunction N b-hurwitzRayTotal p N/((p-1:ℕ):ℂ)
  have mom := centralMoment_eq_hurwitz_correlation hp
  change centralMoment p=R*(∑ b∈S,‖H b‖^2) at mom
  have rr := ray_ratio hp
  have sub : (∑ b∈S,‖H b‖^2)≤D*p := by
    apply (le_mul_of_one_le_left (sum_nonneg (fun _ _ => sq_nonneg _)) rr.1).trans
    rw [←mom];simpa using d p hp
  have each (b : ZMod p) (hb : b∈S) : |‖H b‖^2-‖F b‖^2|≤K/(p:ℝ)^3 := by
    have bn := (mem_erase.mp hb).1
    have tr := a p b bn
    dsimp only at tr
    rw [hurwitz_ray_centered p _ b bn,Real.rpow_neg pp.le,Real.rpow_ofNat] at tr
    change ‖H b-F b‖≤A*(_^4)⁻¹ at tr
    rw [←div_eq_mul_inv] at tr
    have h1 := (single_le_sum (fun (i : ZMod p) (_ : i∈S) => sq_nonneg ‖H i‖) hb).trans sub
    have h2 : ‖H b‖≤(D+1)*p := by nlinarith [sq_nonneg (‖H b‖-1/2)]
    have are : A/(p:ℝ)^4≤A*(p:ℝ) := (div_le_self az (one_le_pow₀ pr)).trans (le_mul_of_one_le_right az pr)
    have f1 := norm_sub_norm_le (F b) (H b)
    rw [norm_sub_rev (F b) (H b)] at f1
    have f2 : ‖F b‖+‖H b‖≤(2*(D+1)+A)*p := by linarith [tr.trans are]
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [mul_comm]
    apply (mul_le_mul ((abs_norm_sub_norm_le ..).trans tr) (by linarith : ‖H b‖+‖F b‖≤(2*(D+1)+A)*p)
      (by positivity) (by positivity)).trans_eq
    dsimp [K];field_simp
  have card : (S.card:ℝ)≤p := by
    exact_mod_cast (by simp [S,ZMod.card] : S.card≤p)
  have sum : |(∑ b∈S,‖H b‖^2)-(∑ b∈S,‖F b‖^2)|≤K/(p:ℝ)^2 := by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum each).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq
    field_simp
  change |centralMoment p-R*(∑ b∈S,‖F b‖^2)|≤_
  rw [mom,←mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans rr.1)]
  exact (mul_le_mul rr.2 sum (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end YoungWu
end

-- RayMoment
section
open Complex Finset
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzRayParitySquare (p N : ℕ) (v : ℕ×ℕ) : ℝ :=
  (‖hurwitzSecondRadialWeight p N v 0‖^2+‖hurwitzSecondRadialWeight p N v 1‖^2)/2

noncomputable def hurwitzRayPrincipalMass (p N : ℕ) : ℝ :=
  ‖hurwitzRayTotal p N‖^2/(p-1:ℕ)

private theorem signed_diag (p N : ℕ) [Fact p.Prime] (hp : 3≤p) {v : ℕ×ℕ}
    (hv : v∈hurwitzUnitRays p N) (s t : Bool) :
    hurwitzSignedRayResidue p (v,s)=hurwitzSignedRayResidue p (v,t) ↔ s=t := by
  obtain ⟨hn,kn⟩ := (mem_filter.mp hv).2
  have two : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    exact fun e => Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff ..).mp e)
  have n : -(v.2:ZMod p)≠v.2 := by
    intro e
    exact mul_ne_zero two kn (by linear_combination -e)
  cases s <;> cases t <;> simp [hurwitzSignedRayResidue,div_left_inj₀ hn,n,n.symm]

private theorem signed_square (p N : ℕ) (v : ℕ×ℕ) :
    (∑ s : Bool,hurwitzSignedRayWeight p N (v,s)*conj (hurwitzSignedRayWeight p N (v,s)))=
    ((hurwitzRayParitySquare p N v:ℝ):ℂ) := by
  let a := hurwitzSecondRadialWeight p N v 0
  let b := hurwitzSecondRadialWeight p N v 1
  rw [Fintype.sum_bool]
  change (a-b)/2*conj ((a-b)/2)+(a+b)/2*conj ((a+b)/2)=(((‖a‖^2+‖b‖^2)/2:ℝ):ℂ)
  simp only [map_div₀,map_add,map_sub,map_ofNat,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,
    ←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  ring

theorem hurwitz_second_rays_iff {N : ℕ} {v : ℕ×ℕ} :
    v∈hurwitzSecondRays N ↔ 0<v.1 ∧ 0<v.2 ∧ v.1.Coprime v.2 ∧ v.1*v.2≤N := by
  refine ⟨hurwitz_second_ray_facts,?_⟩
  rintro ⟨hp,kp,c,cap⟩
  let i : HurwitzSecondIndex := ⟨(1,v),Nat.zero_lt_one,hp,kp,c⟩
  refine mem_image.mpr ⟨i,mem_preimage.mpr ?_,rfl⟩
  have e : hurwitzSecondExpand i=v := Prod.ext (one_mul _) (one_mul _)
  rw [e]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_mul_of_pos_right _ kp).trans cap⟩,
    mem_Icc.mpr ⟨kp,(Nat.le_mul_of_pos_left _ hp).trans cap⟩⟩,cap⟩

end YoungWu
end

-- RadialZetaSeries
section
open Complex MeasureTheory
namespace YoungWu

noncomputable def hurwitzRadialKernel (κ : ℕ) (y : ℝ) (z : ℂ) :=
  (2*riemannZeta (1+2*z))*hurwitzSecondIntegrand κ y z

noncomputable def hurwitzRadialIntegral (κ : ℕ) (y : ℝ) :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ,hurwitzRadialKernel κ y (vertical 1 t)

theorem hurwitz_radial_zeta_series (κ : ℕ) {y : ℝ} (hy : 0<y) :
    HasSum (fun d : ℕ => (2/(d:ℂ))*hurwitzSecondWeight κ ((d:ℝ)^2*y)) (hurwitzRadialIntegral κ y) := by
  let K (t : ℝ) := 2*hurwitzSecondIntegrand κ y (vertical 1 t)
  let s (t : ℝ) := 1+2*vertical 1 t
  let D (n : ℕ) (t : ℝ) := LSeries.term 1 (s t) n
  let b (n : ℕ) := ‖D n 0‖
  have sre (t : ℝ) : (s t).re=3 := by simp [s];norm_num
  have Z (t : ℝ) : HasSum (fun n => D n t) (riemannZeta (s t)) := LSeriesHasSum_one (by rw [sre];norm_num)
  have Ki : Integrable K := (hurwitz_second_line_integrable κ hy (by norm_num : -(1/2:ℝ)<1) one_ne_zero).const_mul 2
  have hb : Summable b := (Z 0).summable.norm
  have cont (n : ℕ) : Continuous (D n) := by
    by_cases n0 : n=0
    · subst n;simp [D,continuous_const]
    simp only [D,LSeries.term_of_ne_zero n0,Pi.one_apply,one_div,←Complex.cpow_neg]
    exact continuous_const.cpow (by dsimp [s,vertical];fun_prop) (fun _ => .inl (by simp;exact_mod_cast Nat.pos_of_ne_zero n0))
  have hn (n : ℕ) (t : ℝ) : ‖D n t‖=b n := by simp only [D,b,LSeries.norm_term_eq,sre]
  have sum : HasSum (fun n => ∫ t : ℝ,K t*D n t) (∫ t : ℝ,K t*riemannZeta (s t)) := by
    apply hasSum_integral_of_dominated_convergence (fun n t => ‖K t‖*b n)
    · exact fun n => Ki.aestronglyMeasurable.mul (cont n).aestronglyMeasurable
    · exact fun n => .of_forall (fun t => (norm_mul ..).trans_le ((congrArg (‖K t‖*·) (hn n t))).le)
    · exact .of_forall fun t => hb.mul_left _
    · simpa only [tsum_mul_left] using Ki.norm.mul_const (∑' n,b n)
    · exact .of_forall fun t => (Z t).mul_left _
  have radial (t : ℝ) : K t*riemannZeta (s t)=hurwitzRadialKernel κ y (vertical 1 t) := by dsimp [K,s,hurwitzRadialKernel];ring
  simp_rw [radial] at sum
  apply (sum.mul_left (2*(Real.pi:ℂ))⁻¹).congr_fun
  intro d
  by_cases dz : d=0
  · subst d;simp [D]
  have dc : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr dz
  have point (t : ℝ) : K t*D d t=(2/(d:ℂ))*(hurwitzSecondGammaKernel κ t*((((d:ℝ)^2*y:ℝ):ℂ)^(-line t))) := by
    simp only [K,D,s,LSeries.term_of_ne_zero dz,Pi.one_apply,←hurwitz_second_on_line]
    change _*((1:ℂ)/(d:ℂ)^(1+2*line t))=_
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (sq_nonneg (d:ℝ)) hy.le,Complex.ofReal_pow,Complex.ofReal_natCast,
      Complex.cpow_add _ _ dc,Complex.cpow_one]
    have eq (z : ℂ) : ((d:ℂ)^2)^(-z) = ((d:ℂ)^(2*z))⁻¹ := by
      rw [Complex.cpow_neg];congr 1;exact (Complex.natCast_cpow_natCast_mul d 2 z).symm
    rw [eq];ring
  simp_rw [point]
  rw [integral_const_mul,hurwitzSecondWeight]
  ring

end YoungWu
end

-- RadialPole
section
open Complex MeasureTheory Conjectures.Goldbach.GmDirichletZeroCountAux
namespace YoungWu

noncomputable def hurwitzRadialNumerator (κ : ℕ) (y : ℝ) (z : ℂ) :=
  riemannZeta₁ (1+2*z)*hurwitzSecondNumerator κ y z

theorem hurwitz_radial_kernel_regular {κ : ℕ} {y : ℝ} {z : ℂ} (hz : z≠0) :
    hurwitzRadialNumerator κ y z/z^2=hurwitzRadialKernel κ y z := by
  have w : 1+2*z≠1 := by intro e;apply hz;linear_combination e/2
  rw [hurwitzRadialKernel,riemannZeta_eq_inv_sub_mul w,add_sub_cancel_left]
  dsimp only [hurwitzRadialNumerator,hurwitzSecondIntegrand]
  field_simp [hz]

theorem hurwitz_radial_numerator_analytic {κ : ℕ} {y : ℝ} (hy : 0<y) {z : ℂ} (hz : -(1/2)<z.re) :
    AnalyticAt ℂ (hurwitzRadialNumerator κ y) z :=
  ((differentiable_riemannZeta₁.analyticAt _).comp (show AnalyticAt ℂ (fun w : ℂ => 1+2*w) z by fun_prop)).mul
    (hurwitzSecondNumerator_analytic hy hz)

theorem hurwitz_radial_residue (κ : ℕ) {y : ℝ} (hy : 0<y) :
    deriv (hurwitzRadialNumerator κ y) 0 =
      2*(Real.eulerMascheroniConstant:ℂ)+deriv (hurwitzSecondNumerator κ 1) 0-(Real.log y:ℂ) := by
  let G := hurwitzSecondNumerator κ 1
  have gamma : Gammaℝ (1/2+(κ:ℂ))≠0 := Gammaℝ_ne_zero_of_re_pos (by simp;positivity)
  have g1 : G 0=1 := by
    simp only [G,hurwitzSecondNumerator,zero_pow (by decide : 2≠0),Complex.exp_zero,add_zero,div_self gamma,one_pow,one_mul,neg_zero,Complex.cpow_zero]
  have g := (hurwitzSecondNumerator_analytic (κ:=κ) (y:=1) (by norm_num) (z:=0) (by norm_num)).differentiableAt.hasDerivAt
  change HasDerivAt G (deriv G 0) 0 at g
  have zd : HasDerivAt (fun z : ℂ => 1+2*z) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (2:ℂ)).const_add 1
  have zeta := (differentiable_riemannZeta₁ 1).hasDerivAt.comp_of_eq 0 zd (by norm_num)
  change HasDerivAt (fun z : ℂ => riemannZeta₁ (1+2*z)) _ _ at zeta
  have powy := (hasDerivAt_id (0:ℂ)).neg.const_cpow (c:=(y:ℂ)) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  have aux := (zeta.fun_mul g).fun_mul powy
  have id : (fun z => riemannZeta₁ (1+2*z)*G z*(y:ℂ)^(-z))=hurwitzRadialNumerator κ y := by
    funext z;simp only [hurwitzRadialNumerator,G,hurwitzSecondNumerator,Complex.ofReal_one,Complex.one_cpow,mul_one,mul_assoc]
  change HasDerivAt (fun z : ℂ => riemannZeta₁ (1+2*z)*G z*(y:ℂ)^(-z)) _ 0 at aux
  rw [id] at aux
  rw [aux.deriv]
  change _=2*(Real.eulerMascheroniConstant:ℂ)+deriv G 0-(Real.log y:ℂ)
  simp only [id_eq,Pi.neg_apply,neg_zero,Complex.cpow_zero,mul_zero,add_zero,riemannZeta₁_one,g1,
    deriv_riemannZeta₁_one,one_mul,mul_one,Complex.ofReal_log hy.le]
  ring

private theorem general_zeta_bound {w : ℂ} {a r : ℝ} (ap : 0<a) (rp : 0<r) (wa : a≤w.re) (wr : r≤‖w-1‖) :
    ‖riemannZeta w‖≤‖w‖*(1/r+1/a) := by
  have wp := ap.trans_le wa
  have wd := rp.trans_le wr
  have wn : w≠1 := by intro eq;simp [eq] at wd
  have z := TernaryGoldbach.Explicit.norm_zetaF_le wp
  rw [TernaryGoldbach.Explicit.zetaF_of_ne wn,norm_mul] at z
  have h : ‖riemannZeta w‖≤‖w‖/‖w-1‖+‖w‖/w.re := by
    calc
      _ ≤ (‖w‖+‖w‖*‖w-1‖/w.re)/‖w-1‖ := (le_div_iff₀ wd).mpr (by simpa only [mul_comm ‖riemannZeta w‖] using z)
      _ = _ := by field_simp
  have x := div_le_div_of_nonneg_left (norm_nonneg w) rp wr
  have y := div_le_div_of_nonneg_left (norm_nonneg w) ap wa
  exact h.trans ((add_le_add x y).trans_eq (by ring))

theorem hurwitz_radial_strip_bound (κ : ℕ) {δ : ℝ} (hd : 0<δ) (dl : δ<1/2) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y → ∀ x t : ℝ,-δ≤x → x≤1 → δ≤‖vertical x t‖ →
    ‖hurwitzRadialKernel κ y (vertical x t)‖ ≤ C*y^(-x)*Real.exp (-(1/2)*t^2) := by
  have left : -(1/2:ℝ)< -δ := by linarith
  obtain ⟨C,cp,E⟩ := hurwitz_second_strip_bound κ left (by linarith : -δ≤1) hd
  let a := 1-2*δ
  have ap : 0<a := by dsimp [a];linarith
  let B := 1/(2*δ)+1/a
  have bp : 0≤B := by dsimp [B];positivity
  refine ⟨6*B*C*729,by positivity,?_⟩
  intro y hy x t xl xu dist
  let z := vertical x t
  let w := 1+2*z
  have re_ : w.re=1+2*x := by simp [w,z]
  have im_ : w.im=2*t := by simp [w,z]
  have wa : a≤w.re := by dsimp [a];rw [re_];linarith
  have wr : 2*δ≤‖w-1‖ := by simp only [w,add_sub_cancel_left,norm_mul];norm_num;linarith
  have zb := general_zeta_bound ap (by positivity : 0<2*δ) wa wr
  have wn := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos (ap.trans_le wa),re_,im_] at wn
  have wN : ‖w‖≤3*(1+|2*t|) := by linarith [abs_nonneg (2*t)]
  have H := (E hy x t xl xu dist)
  have zB : ‖riemannZeta w‖≤3*(1+|2*t|)*B := zb.trans (mul_le_mul_of_nonneg_right wN bp)
  have L : 1+|2*t|≤(1+|2*t|)^4 := by
    simpa using pow_le_pow_right₀ (by linarith [abs_nonneg (2*t)] : 1≤1+|2*t|) (by decide : 1≤4)
  rw [hurwitzRadialKernel,norm_mul,norm_mul];norm_num
  calc
    _ ≤ (2*(3*(1+|2*t|)*B))*(C*y^(-x)*Real.exp (-t^2)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left zB (by norm_num)) H (norm_nonneg _) (by positivity)
    _ = (6*B*C*y^(-x))*(Real.exp (-t^2)*(1+|2*t|)) := by ring
    _ ≤ (6*B*C*y^(-x))*(729*Real.exp (-(1/2)*t^2)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left L (Real.exp_pos _).le).trans (gaussian_quartic t)) (by positivity)
    _ = _ := by ring

end YoungWu
end

-- FixedCollision
section
open Complex Finset
open scoped Classical ComplexConjugate

namespace YoungWu

private theorem ray_pair_card (p M : ℕ) : (hurwitzRayPairs p M).card≤M^4 := by
  have sub : hurwitzUnitRays p M⊆(Icc 1 M)×ˢ(Icc 1 M) := by
    intro v hv
    obtain ⟨ap,bp,_,cap⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ap,(Nat.le_mul_of_pos_right _ bp).trans cap⟩,
      mem_Icc.mpr ⟨bp,(Nat.le_mul_of_pos_left _ ap).trans cap⟩⟩
  have c := card_le_card sub
  simp only [card_product,Nat.card_Icc,Nat.add_one_sub_one] at c
  rw [hurwitzRayPairs,card_product]
  exact (Nat.mul_le_mul c c).trans_eq (by ring)

end YoungWu
end

-- FixedRayMoment
section
open Complex Real Finset
open scoped ComplexConjugate Classical

namespace YoungWu

private theorem ray_floor_two (p : ℕ) : ⌊(p:ℝ)^(1+(1:ℝ))⌋₊=p^2 := by
  rw [show 1+(1:ℝ)=2 by norm_num,Real.rpow_two,←Nat.cast_pow,Nat.floor_natCast]

end YoungWu
end

-- FiniteRadialTail
section
open Complex Finset
namespace YoungWu


theorem hurwitz_finite_radial_tail (κ : ℕ) {τ B : ℝ} (tp : 0<τ) (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {v : ℕ×ℕ}, let N := ⌊(p:ℝ)^(1+τ)⌋₊
      v∈hurwitzSecondRays N →
      ‖hurwitzSecondRadialWeight p N v κ-
        hurwitzRadialIntegral κ (((v.1:ℝ)*v.2)/p)/(Real.sqrt ((v.1:ℝ)*v.2):ℂ)‖≤
        C*(p:ℝ)^(-B)*(((v.1:ℝ)*v.2)^2)⁻¹ := by
  let η := min τ 1
  have ep : 0<η := lt_min tp zero_lt_one
  obtain ⟨C,cp,tail⟩ := hz_coefficient_tail κ ep bp
  let b (n : ℕ) := ((n:ℝ)^4)⁻¹
  have bs : Summable b := Real.summable_nat_pow_inv.mpr (by decide)
  have b0 (n : ℕ) : 0≤b n := by dsimp [b];positivity
  refine ⟨C*∑' n,b n,mul_nonneg cp (tsum_nonneg b0),?_⟩
  intro p _ v N hv
  have ⟨h0,k0⟩ : 0<v.1 ∧ 0<v.2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i.2.2.1,i.2.2.2.1⟩
  let q := (v.1:ℝ)*v.2
  let y := q/(p:ℝ)
  let w := (Real.sqrt q:ℂ)
  let F (d : ℕ) := hurwitzSecondCoefficient p κ (d*v.1) (d*v.2)
  let S := (hurwitzSecondGcds N v).filter (fun d : ℕ => (d:ZMod p)≠0)
  let G (d : ℕ) := if d∈S then F d else 0
  have pp := (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have qp : 0<q := mul_pos (Nat.cast_pos.mpr h0) (Nat.cast_pos.mpr k0)
  have yp : 0<y := div_pos qp (Nat.cast_pos.mpr pp)
  have scaled (d : ℕ) : ((2/(d:ℂ))*hurwitzSecondWeight κ ((d:ℝ)^2*y))/w=F d := by
    dsimp only [w,F];rw [hurwitz_second_reduced_coefficient]
    have id : (d:ℝ)^2*y=((d^2*v.1*v.2:ℕ):ℝ)/p := by dsimp [y,q];push_cast;ring
    rw [id];push_cast;dsimp only [q];ring
  have fsum : HasSum F (hurwitzRadialIntegral κ y/w) :=
    ((hurwitz_radial_zeta_series κ yp).div_const w).congr_fun (fun d => (scaled d).symm)
  have gsum : HasSum G (hurwitzSecondRadialWeight p N v κ) := by
    have supp : ∀d,d∉S → G d=0 := fun d hd => by simp [G,hd]
    have f : HasSum G (∑ d∈S,G d) := hasSum_sum_of_ne_finset_zero supp
    have eq : (∑ d∈S,G d)=hurwitzSecondRadialWeight p N v κ := by
      rw [sum_congr rfl (fun d hd => show G d=F d by simp [G,hd])]
      dsimp only [S,F,hurwitzSecondRadialWeight]
      rw [sum_filter];apply sum_congr rfl;intro d _
      by_cases dz : (d:ZMod p)=0 <;> simp [dz,hurwitz_second_reduced_coefficient]
    exact eq ▸ f
  let K := C*(p:ℝ)^(-B)*(q^2)⁻¹
  have K0 : 0≤K := by dsimp [K];positivity
  have diff (d : ℕ) : ‖G d-F d‖≤K*b d := by
    by_cases inS : d∈S
    · simp only [G,ite_eq_left inS,sub_self,norm_zero];exact mul_nonneg K0 (b0 _)
    dsimp only [G];rw [ite_eq_right inS,zero_sub,norm_neg]
    by_cases dz : d=0
    · subst d;simp [F,hurwitz_second_reduced_coefficient,b]
    have dp := Nat.pos_of_ne_zero dz
    have mulId : (d*v.1)*(d*v.2)=d^2*v.1*v.2 := by ring
    have cut : (p:ℝ)^(1+η)≤((d*v.1:ℕ):ℝ)*(d*v.2:ℕ) := by
      rw [←Nat.cast_mul,mulId]
      by_cases big : N<d^2*v.1*v.2
      · apply (Real.rpow_le_rpow_of_exponent_le p1 (add_le_add_right (min_le_left τ 1) 1)).trans
        exact (Nat.lt_of_floor_lt big).le
      have ing := (hurwitz_second_gcds_iff hv).mpr ⟨dp,le_of_not_gt big⟩
      have zero : (d:ZMod p)=0 := by by_contra nw;exact inS (mem_filter.mpr ⟨ing,nw⟩)
      have pd := Nat.le_of_dvd dp ((ZMod.natCast_eq_zero_iff d p).mp zero)
      have e : 1+η≤(2:ℝ) := by have := min_le_right τ (1:ℝ);dsimp only [η];linarith
      apply (Real.rpow_le_rpow_of_exponent_le p1 e).trans
      rw [Real.rpow_two]
      exact_mod_cast (show p^2≤d^2*v.1*v.2 from (Nat.pow_le_pow_left pd 2).trans
        ((Nat.le_mul_of_pos_right _ h0).trans (Nat.le_mul_of_pos_right _ k0)))
    have est := tail p (d*v.1) (d*v.2) cut
    change ‖F d‖≤_ at est
    apply est.trans_eq
    simp only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,K,b,q]
    ring
  have s := gsum.sub fsum
  rw [←s.tsum_eq]
  have bn := (bs.mul_left K)
  exact (norm_tsum_le_tsum_norm s.summable.norm).trans ((s.summable.norm.tsum_le_tsum diff bn).trans_eq
    (by rw [tsum_mul_left];dsimp only [K,q];ring))

end YoungWu
end

-- RadialAsymptotic
section
open Complex MeasureTheory
namespace YoungWu

theorem hurwitz_radial_integral_split (κ : ℕ) {δ : ℝ} (hd : 0<δ) (dl : δ<1/2) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y →
    (hurwitzRadialIntegral κ y-(2*(Real.eulerMascheroniConstant:ℂ)+
      deriv (hurwitzSecondNumerator κ 1) 0-(Real.log y:ℂ))=
      (2*(Real.pi:ℂ))⁻¹*∫ t : ℝ,hurwitzRadialKernel κ y (vertical (-δ) t)) ∧
    ‖hurwitzRadialIntegral κ y-(2*(Real.eulerMascheroniConstant:ℂ)+
      deriv (hurwitzSecondNumerator κ 1) 0-(Real.log y:ℂ))‖≤C*y^δ := by
  obtain ⟨C,cp,E⟩ := hurwitz_radial_strip_bound κ hd dl
  let G := ∫ t : ℝ,Real.exp (-(1/2)*t^2)
  have g0 : 0≤G := integral_nonneg (fun t => (Real.exp_pos _).le)
  have gi : Integrable (fun t : ℝ => Real.exp (-(1/2)*t^2)) := integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)
  let c := (2*(Real.pi:ℂ))⁻¹
  have c0 : 0≤‖c‖ := norm_nonneg _
  refine ⟨‖c‖*C*G,by positivity,fun {y} hy => ?_⟩
  let A := hurwitzRadialNumerator κ y
  let J (z : ℂ) := A z/z^2
  have band : -δ≤(1:ℝ) := by linarith
  have left : -(1/2:ℝ)< -δ := by linarith
  have ana {z : ℂ} (hz : -δ≤z.re) : AnalyticAt ℂ A z := hurwitz_radial_numerator_analytic hy (left.trans_le hz)
  have est (x t : ℝ) (xl : -δ≤x) (xu : x≤1) (dst : δ≤‖vertical x t‖) :
      ‖J (vertical x t)‖≤C*y^(-x)*Real.exp (-(1/2)*t^2) := by
    change ‖hurwitzRadialNumerator κ y _/_^2‖≤_
    rw [hurwitz_radial_kernel_regular (norm_pos_iff.mp (hd.trans_le dst))]
    exact E hy x t xl xu dst
  have leftd (t : ℝ) : δ≤‖vertical (-δ) t‖ := by simpa only [vertical_re,abs_neg,abs_of_pos hd] using abs_re_le_norm (vertical (-δ) t)
  have rightd (t : ℝ) : δ≤‖vertical 1 t‖ := (show δ≤(1:ℝ) by linarith).trans (by simpa using re_le_norm (vertical 1 t))
  have uniform := fun x (xl : -δ≤x) (xu : x≤1) => show y^(-x) ≤ max (y^δ) (y^(-(1:ℝ))) from by
    by_cases yp : 1≤y
    · exact (Real.rpow_le_rpow_of_exponent_le yp (by linarith : -x≤δ)).trans (le_max_left ..)
    · exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge yp) (by linarith : -(1:ℝ)≤ -x)).trans (le_max_right ..)
  have I (x : ℝ) (xl : -δ≤x) (xu : x≤1) (dst : ∀t,δ≤‖vertical x t‖) :
      Integrable (fun t : ℝ => J (vertical x t)) := by
    have cont : Continuous (fun t : ℝ => J (vertical x t)) := by
      apply continuous_iff_continuousAt.mpr;intro t
      have hn := norm_pos_iff.mp (hd.trans_le (dst t))
      have comp := (ana (z:=vertical x t) (by simpa using xl)).continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ hn)
      have v : Continuous (vertical x) := by unfold vertical;fun_prop
      exact comp.comp v.continuousAt
    exact (gi.const_mul (C*y^(-x))).mono' cont.aestronglyMeasurable (.of_forall (fun t => est x t xl xu (dst t)))
  have shift := mellin_strip_shift (a:= -δ) (b:=1) (by linarith) (by norm_num) 1 A
    (fun z hz _ => ana hz) (I (-δ) le_rfl band leftd) (I 1 band le_rfl rightd)
    (C*max (y^δ) (y^(-(1:ℝ)))) (by
      intro x t xl xu ht
      have dst : δ≤‖vertical x t‖ := by
        exact (show δ≤(1:ℝ) by linarith).trans (ht.trans (by simpa using abs_im_le_norm (vertical x t)))
      exact (est x t xl xu dst).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (uniform x xl xu) cp) (Real.exp_pos _).le))
  simp only [Nat.factorial_one,Nat.cast_one,div_one,iteratedDeriv_one] at shift
  have r (t : ℝ) : hurwitzRadialKernel κ y (vertical 1 t)=J (vertical 1 t) :=
    (hurwitz_radial_kernel_regular (norm_pos_iff.mp (hd.trans_le (rightd t)))).symm
  have eq : hurwitzRadialIntegral κ y-deriv A 0=c*(∫ t : ℝ,J (vertical (-δ) t)) := by
    unfold hurwitzRadialIntegral
    simp_rw [r]
    change c*(∫ t : ℝ,A (vertical 1 t)/(vertical 1 t)^2)-deriv A 0=_
    rw [shift,mul_add]
    have c1 : c*(2*(Real.pi:ℂ))=1 := inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [←mul_assoc,c1,one_mul,add_sub_cancel_left]
  constructor
  · rw [←hurwitz_radial_residue κ hy,eq]
    have rhs (t : ℝ) : J (vertical (-δ) t)=hurwitzRadialKernel κ y (vertical (-δ) t) :=
      hurwitz_radial_kernel_regular (norm_pos_iff.mp (hd.trans_le (leftd t)))
    simp_rw [rhs]
    rfl
  · have b := norm_integral_le_of_norm_le (gi.const_mul (C*y^δ)) (.of_forall fun t => by simpa only [neg_neg] using est (-δ) t le_rfl band (leftd t))
    rw [integral_const_mul] at b
    rw [←hurwitz_radial_residue κ hy,eq,norm_mul]
    exact (mul_le_mul_of_nonneg_left b c0).trans_eq (by dsimp only [G];ring)

end YoungWu
end

-- PhysicalProduct
section
open Finset Real
namespace YoungWu

def hurwitzProductRegion (N M : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 N)×ˢ(Icc 1 N)).filter (fun z => z.1.Coprime z.2 ∧ z.1*z.2≤M)

theorem hurwitz_product_harmonic {N M : ℕ} {S : Finset (ℕ×ℕ)} (sub : S⊆hurwitzProductRegion N M) :
    (∑ z∈S,((z.1:ℝ)*z.2)⁻¹)≤(1+log N)^2 := by
  let I := Icc 1 N
  have incl : S⊆I×ˢI := sub.trans (filter_subset ..)
  have h : (∑ n∈I,(n:ℝ)⁻¹)=(harmonic N:ℝ) := by rw [harmonic_eq_sum_Icc];push_cast;rfl
  calc
    _ ≤ ∑ x∈I ×ˢ I,((x.1:ℝ)*x.2)⁻¹ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
    _ = (harmonic N:ℝ)^2 := by rw [←h,pow_two,sum_mul_sum];simp only [sum_product,mul_inv_rev,mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by rw [←h];exact sum_nonneg (fun _ _ => by positivity)) (harmonic_le_one_add_log N) 2

end YoungWu
end

-- ProductMoebius
section
open Finset Real
namespace YoungWu


def hurwitzProductAll (B L : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 B)×ˢ(Icc 1 B)).filter (fun z => z.1*z.2≤L)

theorem hurwitz_product_moebius_open (B L : ℕ) (F : ℕ×ℕ → ℝ) :
    (∑ x∈hurwitzProductRegion B L,F x)=
      ∑ d∈Icc 1 B,(ArithmeticFunction.moebius d:ℝ)*
        ∑ x∈(hurwitzProductAll B L).filter (fun x => d∣x.1 ∧ d∣x.2),F x := by
  classical
  let A := hurwitzProductAll B L
  have reg : hurwitzProductRegion B L=A.filter (fun x => x.1.Coprime x.2) := by
    ext x;simp only [hurwitzProductRegion,A,hurwitzProductAll,mem_filter];tauto
  have fiber (x : ℕ×ℕ) (hx : x∈A) :
      (Icc 1 B).filter (fun d => d∣x.1 ∧ d∣x.2)=(x.1.gcd x.2).divisors := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hx).1
    have m := mem_Icc.mp a
    have g0 : x.1.gcd x.2 ≠ 0 := Nat.gcd_ne_zero_left (by omega)
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · intro h;exact ⟨h.2,g0⟩
    · intro h
      exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.1 m.1,(Nat.le_of_dvd m.1 h.1.1).trans m.2⟩,h.1⟩
  rw [reg,sum_filter]
  simp_rw [mul_sum,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl;intro x hx
  have fold' : (∑ d∈Icc 1 B,if d∣x.1 ∧ d∣x.2 then (ArithmeticFunction.moebius d:ℝ)*F x else 0)=
      (∑ d∈(Icc 1 B).filter (fun d => d∣x.1 ∧ d∣x.2),(ArithmeticFunction.moebius d:ℝ))*F x := by
    rw [sum_mul,sum_filter]
  rw [fold',fiber x hx,slope_moebius_one]
  change (if x.1.gcd x.2=1 then F x else 0)=_
  split <;> simp_all

theorem hurwitz_product_divisor_rescale {B L d : ℕ} (hd : 0<d) (F : ℕ×ℕ → ℝ) :
    (∑ x∈(hurwitzProductAll B L).filter (fun x => d∣x.1 ∧ d∣x.2),F x)=
      ∑ y∈hurwitzProductAll (B/d) (L/d^2),F (d*y.1,d*y.2) := by
  classical
  let f (x : ℕ×ℕ) : ℕ×ℕ := (d*x.1,d*x.2)
  have char (x : ℕ×ℕ) : f x∈hurwitzProductAll B L ↔ x∈hurwitzProductAll (B/d) (L/d^2) := by
    rcases x with ⟨h,k⟩
    have order (x : ℕ) : (1≤d*x ∧ d*x≤B) ↔ (1≤x ∧ x≤B/d) := by
      rw [Nat.le_div_iff_mul_le hd,mul_comm x d]
      constructor
      · intro e;rcases Nat.eq_zero_or_pos x with h|h
        · simp [h] at e
        · exact ⟨h,e.2⟩
      · intro e;exact ⟨Nat.mul_pos hd e.1,e.2⟩
    simp only [f,hurwitzProductAll,mem_filter,mem_product,mem_Icc,order,
      Nat.le_div_iff_mul_le (pow_pos hd 2)]
    rw [show d*h*(d*k)=h*k*d^2 by ring]
  symm
  apply sum_bij (fun y _ => f y)
  · intro y hy
    exact mem_filter.mpr ⟨(char y).2 hy,dvd_mul_right ..,dvd_mul_right ..⟩
  · intro x _ y _ eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst eq))
      (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd eq))
  · rintro ⟨h,k⟩ hx
    obtain ⟨hr,⟨t,ht⟩,⟨s,hs⟩⟩ := mem_filter.mp hx
    exact ⟨(t,s),(char _).1 (by simpa only [f,←ht,←hs] using hr),
      by simp only [f,←ht,←hs]⟩
  · intro x _;rfl

theorem hurwitz_product_primitive_sum (B L : ℕ) (l c : ℝ) :
    (∑ x∈hurwitzProductRegion B L,hurwitzLocalModel l c x)=
      ∑ d∈Icc 1 B,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2*
        ∑ x∈hurwitzProductAll (B/d) (L/d^2),hurwitzLocalModel (l-2*log d) c x := by
  rw [hurwitz_product_moebius_open]
  apply sum_congr rfl;intro d hd
  have dp := (mem_Icc.mp hd).1
  rw [hurwitz_product_divisor_rescale dp,div_eq_mul_inv,mul_assoc]
  apply congrArg ((ArithmeticFunction.moebius d:ℝ)*·)
  rw [mul_sum]
  apply sum_congr rfl;intro x hx
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hx).1
  exact hurwitz_slope_model_scale dp (mem_Icc.mp a).1 (mem_Icc.mp b).1 _ _

end YoungWu
end

-- RayHyperbola
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzRayHalfRow (L c Y : ℝ) (h : ℕ) : ℝ :=
  ∑ k∈Icc 1 ⌊Y/h⌋₊, ((L-log h-log k)^2+c^2)/k

noncomputable def hurwitzRayHalfSum (L c Y : ℝ) : ℝ :=
  ∑ h∈Icc 1 ⌊sqrt Y⌋₊,hurwitzRayHalfRow L c Y h/h

theorem hurwitz_ray_hyperbola_split {Y : ℝ} (y1 : 1≤Y) (L c : ℝ) :
    (∑ z∈hurwitzProductAll ⌊Y⌋₊ ⌊Y⌋₊,hurwitzLocalModel L c z) =
    2*hurwitzRayHalfSum L c Y-(∑ z∈Icc 1 ⌊sqrt Y⌋₊×ˢIcc 1 ⌊sqrt Y⌋₊,hurwitzLocalModel L c z) := by
  classical
  let A := hurwitzProductAll ⌊Y⌋₊ ⌊Y⌋₊
  let H := ⌊sqrt Y⌋₊
  let I := Icc 1 H
  let S := A.filter (fun z => z.1≤H)
  let T := A.filter (fun z => z.2≤H)
  let F := hurwitzLocalModel L c
  have y0 := zero_lt_one.trans_le y1
  have sqf : (H:ℝ)≤ sqrt Y := Nat.floor_le (sqrt_nonneg _)
  have source (z : ℕ×ℕ) : z∈A ↔ 1≤z.1 ∧ 1≤z.2 ∧ z.1*z.2≤⌊Y⌋₊ := by
    constructor
    · intro hz;obtain ⟨i,sm⟩:=mem_filter.mp hz
      obtain ⟨h,k⟩:=mem_product.mp i
      exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp k).1,sm⟩
    · rintro ⟨h,k,sm⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h,(Nat.le_mul_of_pos_right _ k).trans sm⟩,
        mem_Icc.mpr ⟨k,(Nat.le_mul_of_pos_left _ h).trans sm⟩⟩,sm⟩
  have un : S∪T=A := by
    ext z
    simp only [S,T,mem_union,mem_filter]
    constructor
    · tauto
    · intro hz
      by_cases u : z.1≤H
      · exact Or.inl ⟨hz,u⟩
      refine Or.inr ⟨hz,?_⟩
      by_contra! v
      have up : sqrt Y<(z.1:ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show H+1≤z.1 by omega))
      have vp : sqrt Y<(z.2:ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show H+1≤z.2 by omega))
      have gt := mul_lt_mul up vp.le (sqrt_pos.mpr y0) (Nat.cast_nonneg _)
      have small := (Nat.le_floor_iff y0.le).mp ((source z).mp hz).2.2
      rw [←sq,Real.sq_sqrt y0.le] at gt
      rw [Nat.cast_mul] at small;linarith
  have inter : S∩T=I×ˢI := by
    ext z;simp only [S,T,mem_inter,mem_filter,source,mem_product,I,mem_Icc]
    constructor
    · tauto
    · rintro ⟨⟨h,a⟩,⟨k,b⟩⟩
      have cap : z.1*z.2 ≤ ⌊Y⌋₊ := by
        apply Nat.le_floor
        have ha : (z.1:ℝ)≤ sqrt Y := (Nat.cast_le.mpr a).trans sqf
        have hb : (z.2:ℝ)≤ sqrt Y := (Nat.cast_le.mpr b).trans sqf
        rw [Nat.cast_mul,←Real.sq_sqrt y0.le,pow_two]
        exact mul_le_mul ha hb (Nat.cast_nonneg _) (sqrt_nonneg _)
      tauto
  have swap (z : ℕ×ℕ) : z.swap∈T ↔ z∈S := by
    simp only [T,S,mem_filter,source,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm z.2 z.1];tauto
  have symm : (∑ z∈T,F z)=∑ z∈S,F z := by
    symm
    apply sum_bij (fun z _ => z.swap)
    · intro z hz;exact (swap z).2 hz
    · intro z _ w _ e;exact Prod.swap_injective e
    · intro z hz;exact ⟨z.swap,(swap z.swap).1 (by simpa using hz),Prod.swap_swap z⟩
    · intro z _;dsimp [F,hurwitzLocalModel];ring
  have rows : (∑ z∈S,F z)=hurwitzRayHalfSum L c Y := by
    have eq : S=(I×ˢIcc 1 ⌊Y⌋₊).filter (fun z => z.1*z.2≤⌊Y⌋₊) := by
      ext z;simp only [S,mem_filter,source,mem_product,mem_Icc,I]
      constructor
      · rintro ⟨⟨h,k,small⟩,a⟩;exact ⟨⟨⟨h,a⟩,k,(Nat.le_mul_of_pos_left _ h).trans small⟩,small⟩
      · tauto
    rw [eq,sum_filter,sum_product]
    unfold hurwitzRayHalfSum
    apply sum_congr rfl;intro h hh
    have h1 := (mem_Icc.mp hh).1
    have hp := Nat.cast_pos (α:=ℝ).mpr h1
    have set : (Icc 1 ⌊Y⌋₊).filter (fun k => h*k≤⌊Y⌋₊)=Icc 1 ⌊Y/h⌋₊ := by
      ext k;simp only [mem_filter,mem_Icc]
      have e : h*k≤⌊Y⌋₊ ↔ k≤⌊Y/h⌋₊ := by
        rw [Nat.le_floor_iff y0.le,Nat.le_floor_iff (div_nonneg y0.le hp.le),le_div_iff₀ hp,Nat.cast_mul,mul_comm]
      have kn : k≤h*k := Nat.le_mul_of_pos_left _ h1
      omega
    rw [←sum_filter,set,hurwitzRayHalfRow,sum_div]
    apply sum_congr rfl;intro k _;dsimp [F,hurwitzLocalModel];ring
  have w := sum_union_inter (s₁:=S) (s₂:=T) (f:=F)
  rw [un,inter,symm,rows] at w
  linarith only [w]

noncomputable def hurwitzRayRowCoeff (L c b : ℝ) : Fin 4→ℝ :=
  ![(L^3-(L-b)^3)/3+c^2*b+(L^2+c^2)*hurwitzStieltjes 0-2*L*hurwitzStieltjes 1+hurwitzStieltjes 2,
     -L^2-c^2-2*L*hurwitzStieltjes 0+2*hurwitzStieltjes 1,L+hurwitzStieltjes 0,-1/3]

noncomputable def hurwitzRayHyperbolicPolynomial (L c b : ℝ) : ℝ :=
  let A (j : ℕ) := hurwitzLogMomentAt j (b/2)+hurwitzStieltjes j
  2*(∑ j : Fin 4,hurwitzRayRowCoeff L c b j*A j)-hurwitzSquareValue L c (A 0) (A 1) (A 2)

noncomputable def hurwitzRayHyperbolicLeading (b : ℝ) := b^2/2-2*b^3/3+b^4/4

end YoungWu
end

-- RayCoefficients
section
open Finset Real
namespace YoungWu
open private quarticInterpolationError hz_interpolation_sub hz_interpolation_add from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
open private hzQuarticGrowth hz_growth_const hz_growth_add hz_growth_sub hz_growth_div hz_growth_smul from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual

private noncomputable def rayTop (s v : ℝ) : ℝ :=
  s^2*v^2/2-2*s*v^3/3+v^4/4

private noncomputable def reconstruct (f : ℝ→ℝ) (g : ℝ) : Fin 5 → ℝ :=
  let d := (f 2-f (-2)-2*(f 1-f (-1)))/12
  ![f 0,(f 1-f (-1))/2-d,(f 1+f (-1))/2-f 0-g,d,g]

set_option maxHeartbeats 2200000 in
private theorem rayAffine (l s b v c x : ℝ) :
    let f t := hurwitzRayHyperbolicPolynomial (l+s*t) c (b+v*t)
    f x=∑ j : Fin 5,reconstruct f (rayTop s v) j*x^j.val := by
  intro f
  let k (j : Fin 4) (t : ℝ) := hurwitzRayRowCoeff (l+s*t) c (b+v*t) j*
    (hurwitzLogMomentAt j ((b+v*t)/2)+hurwitzStieltjes j)
  let g : Fin 4 → ℝ := ![((s^3-(s-v)^3)/3)*(v/2),(-s^2)*(v/2)^2/2,s*(v/2)^3/3,-(v/2)^4/12]
  let sq (t : ℝ) :=
    let A (j : ℕ) := hurwitzLogMomentAt j ((b+v*t)/2)+hurwitzStieltjes j
    hurwitzSquareValue (l+s*t) c (A 0) (A 1) (A 2)
  have q : quarticInterpolationError sq (s^2*(v/2)^2-2*s*(v/2)^3+(7/6)*(v/2)^4) x=0 := by
    simp [sq,quarticInterpolationError,hurwitzSquareValue,hurwitzLogMomentAt];ring
  have each (j : Fin 4) : quarticInterpolationError (k j) (g j) x=0 := by
    fin_cases j <;> simp [k,g,quarticInterpolationError,hurwitzRayRowCoeff,hurwitzLogMomentAt] <;> ring
  have combo (I : Finset (Fin 4)) : quarticInterpolationError (fun t=>∑ j∈I,k j t) (∑j∈I,g j) x=0 := by
    induction I using Finset.induction_on with
    | empty => simp [quarticInterpolationError]
    | @insert j I hj ih => simp only [sum_insert hj];rw [hz_interpolation_add,each,ih,add_zero]
  have tot : rayTop s v=((∑j,g j)+(∑j,g j))-(s^2*(v/2)^2-2*s*(v/2)^3+(7/6)*(v/2)^4) := by
    simp [g,rayTop,Fin.sum_univ_succ];ring
  have eq : quarticInterpolationError f (rayTop s v) x=0 := by
    change quarticInterpolationError (fun t => 2*(∑ j,k j t)-sq t) _ x=0
    simp_rw [two_mul (∑ _,_)]
    rw [tot,hz_interpolation_sub,hz_interpolation_add,combo,zero_add,q,sub_zero]
  simp [quarticInterpolationError] at eq
  simp [reconstruct,Fin.sum_univ_succ];linear_combination eq

noncomputable def hurwitzRayCoeff (u β c z : ℝ) : Fin 5 → ℝ :=
  reconstruct (fun t => hurwitzRayHyperbolicPolynomial (u-2*z+t) c (β*t-2*z)) (hurwitzRayHyperbolicLeading β)

private theorem top_one (β : ℝ) : rayTop 1 β=hurwitzRayHyperbolicLeading β := by
  simp [rayTop,hurwitzRayHyperbolicLeading]

theorem hurwitz_ray_coeff_four (u β c z : ℝ) : hurwitzRayCoeff u β c z 4=hurwitzRayHyperbolicLeading β := rfl

theorem hurwitz_ray_coeff_expand (u β c z t : ℝ) :
    hurwitzRayHyperbolicPolynomial (u-2*z+t) c (β*t-2*z)=
      ∑ j : Fin 5,hurwitzRayCoeff u β c z j*t^j.val := by
  have e := rayAffine (u-2*z) 1 (-(2*z)) β c t
  simpa only [hurwitzRayCoeff,top_one,one_mul,sub_eq_add_neg,add_comm (-(2*z)),add_comm (-z)] using e

private theorem sample (u β c t : ℝ) : hzQuarticGrowth (fun z => hurwitzRayHyperbolicPolynomial (u-2*z+t) c (β*t-2*z)) := by
  let f (z : ℝ) := hurwitzRayHyperbolicPolynomial ((u+t)+(-2)*z) c (β*t+(-2)*z)
  let a := reconstruct f (rayTop (-2) (-2))
  refine ⟨∑ i : Fin 5,|a i|,sum_nonneg (fun i _ => abs_nonneg _),fun z zp => ?_⟩
  have e : hurwitzRayHyperbolicPolynomial (u-2*z+t) c (β*t-2*z)=∑ j : Fin 5,a j*z^j.val := by
    convert rayAffine (u+t) (-2) (β*t) (-2) c z using 2 <;> ring
  change |hurwitzRayHyperbolicPolynomial (u-2*z+t) c (β*t-2*z)|≤_
  rw [e,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _;rw [abs_mul,abs_of_nonneg (pow_nonneg zp _)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ zp (by linarith : z≤1+z) _).trans (pow_le_pow_right₀ (by linarith) (by omega : j.val≤4))) (abs_nonneg _)

theorem hurwitz_ray_coeff_growth (u β c : ℝ) (j : Fin 5) :
    ∃ D : ℝ,0≤D ∧ ∀ z : ℝ,0≤z → |hurwitzRayCoeff u β c z j|≤D*(1+z)^4 := by
  let f (t z : ℝ) := hurwitzRayHyperbolicPolynomial (u-2*z+t) c (β*t-2*z)
  have H (t : ℝ) : hzQuarticGrowth (f t) := sample u β c t
  have q3 := hz_growth_div 12 (hz_growth_sub (hz_growth_sub (H 2) (H (-2))) (hz_growth_smul 2 (hz_growth_sub (H 1) (H (-1)))))
  have q2 := hz_growth_sub (hz_growth_sub (hz_growth_div 2 (hz_growth_add (H 1) (H (-1)))) (H 0)) (hz_growth_const (hurwitzRayHyperbolicLeading β))
  have q1 := hz_growth_sub (hz_growth_div 2 (hz_growth_sub (H 1) (H (-1)))) q3
  fin_cases j
  · exact H 0
  · exact q1
  · exact q2
  · exact q3
  · exact hz_growth_const _

end YoungWu
end

-- OrdinarySignedSampling
section
open Finset Real
namespace YoungWu

def hurwitzSignedResidue {d : ℕ} (b : Bool) (z : ZMod d) : ZMod d := if b then -1-z else z

private theorem oriented_sum {d : ℕ} [NeZero d] (m : Bool) (F : ZMod d→ℝ) :
    (∑ z : ZMod d,F (hurwitzSignedResidue m z))=∑ z : ZMod d,F z := by
  cases m
  · rfl
  · simpa only [hurwitzSignedResidue,ite_true,Equiv.trans_apply,Equiv.neg_apply,
      show ∀ z : ZMod d,(Equiv.addLeft (-1)) z=(-1:ZMod d)+z from fun _ => rfl,sub_eq_add_neg] using
      Equiv.sum_comp ((Equiv.neg (ZMod d)).trans (Equiv.addLeft (-1))) F

end YoungWu
end

-- FiniteRadialAsymptotic
section
open Complex Real
namespace YoungWu

noncomputable def hurwitzRadialConstant (κ : ℕ) : ℂ :=
  2*(Real.eulerMascheroniConstant:ℂ)+deriv (hurwitzSecondNumerator κ 1) 0

end YoungWu
end
