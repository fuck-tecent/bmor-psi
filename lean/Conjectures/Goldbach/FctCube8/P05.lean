import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Conjectures.Goldbach.FctCube8.P04
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain

/- FctCubic -/
section Bundled_FctCubic

namespace FctCube8

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

theorem Cubic.ext {x y : Cubic} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
  cases x; cases y; simp_all

namespace Cubic
instance : Zero Cubic := ⟨⟨0,0,0⟩⟩
instance : One Cubic := ⟨⟨1,0,0⟩⟩
instance : Add Cubic := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Neg Cubic := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Mul Cubic := ⟨fun x y =>
  ⟨x.a*y.a + 2*x.b*y.c + 2*x.c*y.b,
   x.a*y.b + x.b*y.a + 2*x.c*y.c,
   x.a*y.c + x.b*y.b + x.c*y.a⟩⟩

@[simp] theorem zero_a : (0:Cubic).a = 0 := rfl
@[simp] theorem zero_b : (0:Cubic).b = 0 := rfl
@[simp] theorem zero_c : (0:Cubic).c = 0 := rfl
@[simp] theorem one_a : (1:Cubic).a = 1 := rfl
@[simp] theorem one_b : (1:Cubic).b = 0 := rfl
@[simp] theorem one_c : (1:Cubic).c = 0 := rfl
@[simp] theorem add_a (x y : Cubic) : (x+y).a = x.a+y.a := rfl
@[simp] theorem add_b (x y : Cubic) : (x+y).b = x.b+y.b := rfl
@[simp] theorem add_c (x y : Cubic) : (x+y).c = x.c+y.c := rfl
@[simp] theorem neg_a (x : Cubic) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Cubic) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : Cubic) : (-x).c = -x.c := rfl
@[simp] theorem mul_a (x y : Cubic) :
    (x*y).a = x.a*y.a + 2*x.b*y.c + 2*x.c*y.b := rfl
@[simp] theorem mul_b (x y : Cubic) :
    (x*y).b = x.a*y.b + x.b*y.a + 2*x.c*y.c := rfl
@[simp] theorem mul_c (x y : Cubic) :
    (x*y).c = x.a*y.c + x.b*y.b + x.c*y.a := rfl

instance : CommRing Cubic :=
  { add_assoc _ _ _ := by apply Cubic.ext <;> simp <;> ring
    zero_add _ := by apply Cubic.ext <;> simp, add_zero _ := by apply Cubic.ext <;> simp, add_comm _ _ := by apply Cubic.ext <;> simp <;> ring
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel _ := by apply Cubic.ext <;> simp
    mul_assoc _ _ _ := by apply Cubic.ext <;> simp <;> ring
    one_mul _ := by apply Cubic.ext <;> simp
    mul_one _ := by apply Cubic.ext <;> simp
    zero_mul _ := by apply Cubic.ext <;> simp
    mul_zero _ := by apply Cubic.ext <;> simp
    left_distrib _ _ _ := by apply Cubic.ext <;> simp <;> ring
    right_distrib _ _ _ := by apply Cubic.ext <;> simp <;> ring
    mul_comm _ _ := by apply Cubic.ext <;> simp <;> ring }

@[simp] theorem sub_a (x y : Cubic) : (x-y).a = x.a-y.a := by simp [sub_eq_add_neg]
@[simp] theorem sub_b (x y : Cubic) : (x-y).b = x.b-y.b := by simp [sub_eq_add_neg]
@[simp] theorem sub_c (x y : Cubic) : (x-y).c = x.c-y.c := by simp [sub_eq_add_neg]

def norm (x : Cubic) : ℤ := x.a^3 + 2*x.b^3 + 4*x.c^3 - 6*x.a*x.b*x.c
def adj (x : Cubic) : Cubic :=
  ⟨x.a^2-2*x.b*x.c, 2*x.c^2-x.a*x.b, x.b^2-x.a*x.c⟩
def scalar (d : ℤ) : Cubic := ⟨d,0,0⟩
def eta : Cubic := ⟨-1,1,0⟩
def eps : Cubic := ⟨1,1,1⟩

@[simp] theorem norm_zero : norm 0 = 0 := by norm_num [norm]
@[simp] theorem norm_one : norm 1 = 1 := by norm_num [norm]
@[simp] theorem norm_eta : norm eta = 1 := by norm_num [norm,eta]
@[simp] theorem norm_eps : norm eps = 1 := by norm_num [norm,eps]
@[simp] theorem eta_eps : eta * eps = 1 := by apply Cubic.ext <;> norm_num [eta,eps]
@[simp] theorem eps_eta : eps * eta = 1 := by rw [mul_comm,eta_eps]
@[simp] theorem norm_neg (x : Cubic) : norm (-x) = -norm x := by simp [norm]; ring
@[simp] theorem norm_scalar (d : ℤ) : norm (scalar d) = d^3 := by simp [norm,scalar]
@[simp] theorem mul_adj (x : Cubic) : x * adj x = scalar (norm x) := by
  apply Cubic.ext <;> simp [adj,norm,scalar] <;> ring
@[simp] theorem adj_mul (x : Cubic) : adj x * x = scalar (norm x) := by rw [mul_comm,mul_adj]
@[simp] theorem norm_mul (x y : Cubic) : norm (x*y) = norm x * norm y := by simp [norm]; ring
@[simp] theorem norm_sq (x : Cubic) : norm (x^2) = norm x ^ 2 := by rw [sq,norm_mul,sq]

end Cubic
end FctCube8

end Bundled_FctCubic

/- FctCubicEval -/
section Bundled_FctCubicEval

namespace FctCube8.Cubic

def CubeEuclidean : Prop :=
  ∀ x t : Cubic, 0 < norm t → ∃ q : Cubic, |norm (x-t*q)| < norm t

def eval (r : ℤ) (x : Cubic) : ℤ := x.a + x.b*r + x.c*r^2
@[simp] theorem eval_add (r : ℤ) (x y : Cubic) :
    eval r (x+y) = eval r x + eval r y := by simp [eval]; ring
@[simp] theorem eval_sub (r : ℤ) (x y : Cubic) :
    eval r (x-y) = eval r x - eval r y := by simp [eval]; ring
@[simp] theorem eval_neg (r : ℤ) (x : Cubic) :
    eval r (-x) = -eval r x := by simp [eval]; ring
@[simp] theorem eval_scalar (r d : ℤ) : eval r (scalar d) = d := by simp [eval,scalar]
theorem eval_mul_dvd {d r : ℤ} (h : d ∣ r^3-2) (x y : Cubic) :
    d ∣ eval r x * eval r y - eval r (x*y) := by
  apply dvd_trans h
  refine ⟨x.b*y.c+x.c*y.b+x.c*y.c*r,?_⟩
  simp [eval]
  ring
theorem eval_mul_left {d r : ℤ} (h : d ∣ r^3-2) {x : Cubic} (hx : d ∣ eval r x)
    (y : Cubic) : d ∣ eval r (x*y) := by
  have h1 := eval_mul_dvd h x y
  exact (dvd_sub_right (dvd_mul_of_dvd_left hx _)).mp h1
theorem eval_norm_dvd {d r : ℤ} (h : d ∣ r^3-2) {x : Cubic} (hx : d ∣ eval r x) :
    d ∣ norm x := by
  simpa only [mul_adj,eval_scalar] using eval_mul_left h hx (adj x)

end FctCube8.Cubic

end Bundled_FctCubicEval

/- FctCubicEuclidean -/
section Bundled_FctCubicEuclidean

namespace FctCube8.Cubic

private def Near (m : ℤ) (x : Cubic) : Prop :=
  ∃ q : Cubic, |norm (x - scalar m*q)| < m^3

private theorem near_zero {m : ℤ} {x : Cubic} (h : |norm x| < m^3) : Near m x :=
  ⟨0,by simpa only [mul_zero,sub_zero] using h⟩

private theorem near_neg {m : ℤ} {x : Cubic} (h : Near m x) : Near m (-x) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨-q,by rw [show -x-scalar m*(-q) = -(x-scalar m*q) by ring,norm_neg,abs_neg]; exact hq⟩

private theorem cube_le {a m : ℤ} (ha : 0 ≤ a) (ha' : 2*a ≤ m) : 8*a^3 ≤ m^3 := by
  have hh : 0 ≤ 2*a := by omega
  linarith only [pow_le_pow_left₀ hh ha' 3]

private theorem pair_le {b c m : ℤ} (hb : 0 ≤ b) (hb' : 2*b ≤ m)
    (hc : 0 ≤ c) (hc' : 2*c ≤ m) : 4*b*c ≤ m^2 := by
  have hh : 0 ≤ 2*c := by omega
  have hm : 0 ≤ m := by omega
  linarith only [mul_le_mul hb' hc' hh hm]

private theorem triple_le {a b c m : ℤ} (ha : 0 ≤ a) (ha' : 2*a ≤ m)
    (hb : 0 ≤ b) (hb' : 2*b ≤ m) (hc : 0 ≤ c) (hc' : 2*c ≤ m) :
    8*a*b*c ≤ m^3 := by
  have h : 0 ≤ 4*b*c := mul_nonneg (by omega) hc
  have hm : 0 ≤ m := by omega
  linarith only [mul_le_mul ha' (pair_le hb hb' hc hc') h hm]

private theorem triple_pos {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a*b*c := mul_nonneg (mul_nonneg ha hb) hc

private theorem near_pos {a b c m : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (ha' : 2*a ≤ m)
    (hb : 0 ≤ b) (hb' : 2*b ≤ m) (hc : 0 ≤ c) (hc' : 2*c ≤ m) :
    Near m ⟨a,b,c⟩ := by
  apply near_zero
  rw [abs_lt]
  simp only [norm]
  constructor
  · linarith only [pow_pos hm 3,pow_nonneg ha 3,pow_nonneg hb 3,pow_nonneg hc 3,
      triple_le ha ha' hb hb' hc hc']
  · linarith only [pow_pos hm 3,cube_le ha ha',cube_le hb hb',cube_le hc hc',triple_pos ha hb hc]

private theorem near_c {a b c m : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (ha' : 2*a ≤ m)
    (hb : 0 ≤ b) (hb' : 2*b ≤ m) (hc : 0 ≤ c) (hc' : 2*c ≤ m) :
    Near m ⟨a,b,-c⟩ := by
  apply near_zero
  rw [abs_lt]
  simp only [norm]
  constructor
  · linarith only [pow_pos hm 3,pow_nonneg ha 3,pow_nonneg hb 3,cube_le hc hc',triple_pos ha hb hc]
  · have h := mul_nonneg (sq_nonneg (2*c-m)) (show 0 ≤ c+m by omega)
    linarith only [pow_pos hm 3,cube_le ha ha',cube_le hb hb',pow_nonneg hc 3,h,
      mul_le_mul_of_nonneg_right (pair_le ha ha' hb hb') hc]

private theorem tail_lower {m t b c : ℤ} (hm : 0 < m) (ht : 0 ≤ t) (ht' : t < m)
    (hb : 0 ≤ b) (hb' : 2*b ≤ m) (hc : 0 ≤ c) (hc' : 2*c ≤ m) :
    -(m^3) < t^3 - 6*t*b*c := by
  have h := mul_nonneg (sq_nonneg (2*t-m)) (show 0 ≤ t+m by omega)
  have h' := mul_pos (sub_pos.mpr ht') (pow_pos hm 2)
  linarith only [h,h',mul_le_mul_of_nonneg_right (pair_le hb hb' hc hc') ht]

private theorem near_a {a b c m : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (ha' : 2*a ≤ m)
    (hb : 0 ≤ b) (hb' : 2*b ≤ m) (hc : 0 ≤ c) (hc' : 2*c ≤ m) :
    Near m ⟨-a,b,c⟩ := by
  by_cases hn : (-a)^3+2*b^3+4*c^3-6*(-a)*b*c < m^3
  · apply near_zero
    rw [abs_lt]
    simp only [norm]
    exact ⟨by linarith only [pow_pos hm 3,cube_le ha ha',pow_nonneg hb 3,pow_nonneg hc 3,
      triple_pos ha hb hc],hn⟩
  have hl : m^3 ≤ 24*a*b*c := by
    linarith only [hn,pow_nonneg ha 3,cube_le hb hb',cube_le hc hc']
  have h1 : m ≤ 6*a := by
    apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    linarith only [hl,mul_le_mul_of_nonneg_left (pair_le hb hb' hc hc') ha]
  have h2 : m^2 ≤ 12*b*c := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hl,mul_le_mul_of_nonneg_right ha' (mul_nonneg hb hc)]
  let t := m-a
  have ht : 0 ≤ t := by dsimp [t]; omega
  have ht' : t < m := by dsimp [t]; omega
  have h6 : 6*t ≤ 5*m := by dsimp [t]; omega
  have ht3 : 36*t^3 ≤ 25*t*m^2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 6*t by omega) h6 2
    linarith only [mul_le_mul_of_nonneg_right hsq ht]
  refine ⟨⟨-1,0,0⟩,?_⟩
  rw [show (⟨-a,b,c⟩:Cubic)-scalar m*⟨-1,0,0⟩ = ⟨t,b,c⟩ by
    apply Cubic.ext <;> simp [scalar,t]; ring,abs_lt]
  simp only [norm]
  constructor
  · linarith only [tail_lower hm ht ht' hb hb' hc hc',pow_nonneg hb 3,pow_nonneg hc 3]
  · linarith only [pow_pos hm 3,ht3,cube_le hb hb',cube_le hc hc',
      mul_le_mul_of_nonneg_left h2 ht,mul_le_mul_of_nonneg_right ht'.le (sq_nonneg m)]

private theorem near_b {a b c m : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (ha' : 2*a ≤ m)
    (hb : 0 ≤ b) (hb' : 2*b ≤ m) (hc : 0 ≤ c) (hc' : 2*c ≤ m) :
    Near m ⟨a,-b,c⟩ := by
  by_cases hn : a^3+2*(-b)^3+4*c^3-6*a*(-b)*c < m^3
  · apply near_zero
    rw [abs_lt]
    simp only [norm]
    exact ⟨by linarith only [pow_pos hm 3,cube_le hb hb',pow_nonneg ha 3,pow_nonneg hc 3,
      triple_pos ha hb hc],hn⟩
  have hl : m^3 ≤ 16*a*b*c := by
    linarith only [hn,pow_nonneg hb 3,cube_le ha ha',cube_le hc hc']
  have h1 : m ≤ 4*b := by
    apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    linarith only [hl,mul_le_mul_of_nonneg_left (pair_le ha ha' hc hc') hb]
  have h2 : m^2 ≤ 8*a*c := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hl,mul_le_mul_of_nonneg_right hb' (mul_nonneg ha hc)]
  let t := m-b
  have ht : 0 ≤ t := by dsimp [t]; omega
  have ht' : t < m := by dsimp [t]; omega
  have h4 : 4*t ≤ 3*m := by dsimp [t]; omega
  have ht3 : 16*t^3 ≤ 9*t*m^2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 4*t by omega) h4 2
    linarith only [mul_le_mul_of_nonneg_right hsq ht]
  refine ⟨⟨0,-1,0⟩,?_⟩
  rw [show (⟨a,-b,c⟩:Cubic)-scalar m*⟨0,-1,0⟩ = ⟨a,t,c⟩ by
    apply Cubic.ext <;> simp [scalar,t]; ring,abs_lt]
  simp only [norm]
  constructor
  · linarith only [tail_lower hm ht ht' ha ha' hc hc',pow_nonneg ha 3,pow_nonneg ht 3,
      pow_nonneg hc 3]
  · linarith only [ht3,cube_le ha ha',cube_le hc hc',
      mul_le_mul_of_nonneg_left h2 ht,mul_lt_mul_of_pos_right ht' (pow_pos hm 2)]

private theorem near_flip {a b c m : ℤ} (h : Near m ⟨-a,-b,-c⟩) :
    Near m ⟨a,b,c⟩ := by
  change Near m (-(⟨a,b,c⟩:Cubic)) at h
  simpa only [neg_neg] using near_neg h

private theorem near_box {m a b c : ℤ} (hm : 0 < m)
    (ha : -m ≤ 2*a ∧ 2*a ≤ m) (hb : -m ≤ 2*b ∧ 2*b ≤ m)
    (hc : -m ≤ 2*c ∧ 2*c ≤ m) : Near m ⟨a,b,c⟩ := by
  rcases le_total 0 a with h1|h1 <;> rcases le_total 0 b with h2|h2 <;>
    rcases le_total 0 c with h3|h3
  · exact near_pos hm h1 ha.2 h2 hb.2 h3 hc.2
  · simpa only [neg_neg] using near_c hm h1 ha.2 h2 hb.2 (neg_nonneg.mpr h3) (by omega)
  · simpa only [neg_neg] using near_b hm h1 ha.2 (neg_nonneg.mpr h2) (by omega) h3 hc.2
  · exact near_flip (near_a hm h1 ha.2 (by omega) (by omega) (by omega) (by omega))
  · simpa only [neg_neg] using near_a hm (neg_nonneg.mpr h1) (by omega) h2 hb.2 h3 hc.2
  · exact near_flip (near_b hm (by omega) (by omega) h2 hb.2 (by omega) (by omega))
  · exact near_flip (near_c hm (by omega) (by omega) (by omega) (by omega) h3 hc.2)
  · exact near_flip (near_pos hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

private theorem rounded {m : ℤ} (hm : 0 < m) (a : ℤ) :
    ∃ q : ℤ, -m ≤ 2*(a-m*q) ∧ 2*(a-m*q) ≤ m := by
  have h := Int.emod_nonneg (a+m/2) hm.ne'
  have h' := Int.emod_lt_of_pos (a+m/2) hm
  rw [Int.emod_def] at h h'
  exact ⟨(a+m/2)/m,by omega⟩

theorem norm_approx {m : ℤ} (hm : 0 < m) (x : Cubic) :
    ∃ q : Cubic, |norm (x - scalar m*q)| < m^3 := by
  obtain ⟨a,ha⟩ := rounded hm x.a
  obtain ⟨b,hb⟩ := rounded hm x.b
  obtain ⟨c,hc⟩ := rounded hm x.c
  have h : Near m (x-scalar m*⟨a,b,c⟩) := by
    rw [show x-scalar m*⟨a,b,c⟩ = ⟨x.a-m*a,x.b-m*b,x.c-m*c⟩ by apply Cubic.ext <;> simp [scalar]]
    exact near_box hm ha hb hc
  obtain ⟨q,hq⟩ := h
  refine ⟨⟨a,b,c⟩+q,?_⟩
  rw [mul_add,← sub_sub]
  exact hq

theorem cube_euclidean : CubeEuclidean := by
  intro x t ht
  have hadj : norm (adj t) = norm t ^ 2 := by
    apply mul_left_cancel₀ ht.ne'
    rw [← norm_mul,mul_adj,norm_scalar]
    ring
  obtain ⟨q,hq⟩ := norm_approx ht (x*adj t)
  rw [show x*adj t - scalar (norm t)*q = (x-t*q)*adj t by
      rw [← mul_adj]; ring, norm_mul, hadj, abs_mul, abs_of_nonneg (sq_nonneg (norm t))] at hq
  refine ⟨q, ?_⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (norm t))
  linarith only [hq]

end FctCube8.Cubic

end Bundled_FctCubicEuclidean

/- FctCubicNormZero -/
section Bundled_FctCubicNormZero

namespace FctCube8.Cubic

private theorem even_of_even_cube (a : ℤ) (h : 2 ∣ a^3) : 2 ∣ a := by
  by_contra hn
  have he : a=2*(a/2)+1 := by omega
  have h' : a^3 = 2*(4*(a/2)^3+6*(a/2)^2+3*(a/2))+1 := by
    nth_rw 1 [he]
    ring
  omega

private theorem half_of_norm_zero (a b c : ℤ) (h : a^3+2*b^3+4*c^3-6*a*b*c=0) :
    ∃ A B C : ℤ, a=2*A ∧ b=2*B ∧ c=2*C ∧ A^3+2*B^3+4*C^3-6*A*B*C=0 := by
  have ha : 2 ∣ a^3 := ⟨-(b^3+2*c^3-3*a*b*c), by linarith only [h]⟩
  obtain ⟨A,rfl⟩ := even_of_even_cube a ha
  have hb : 2 ∣ b^3 := ⟨-(2*A^3+c^3-3*A*b*c), by linarith only [h]⟩
  obtain ⟨B,rfl⟩ := even_of_even_cube b hb
  have hc : 2 ∣ c^3 := ⟨-(A^3+2*B^3-3*A*B*c), by linarith only [h]⟩
  obtain ⟨C,rfl⟩ := even_of_even_cube c hc
  refine ⟨A,B,C,rfl,rfl,rfl,?_⟩
  linarith only [h]

theorem norm_eq_zero_iff (x : Cubic) : norm x = 0 ↔ x = 0 := by
  constructor
  · have aux (n : ℕ) :
        ∀ a b c : ℤ, a.natAbs+b.natAbs+c.natAbs ≤ n →
          a^3+2*b^3+4*c^3-6*a*b*c=0 → a=0 ∧ b=0 ∧ c=0 := by
      induction n with
      | zero =>
        intro a b c hn _
        simp only [Nat.le_zero] at hn
        refine ⟨Int.natAbs_eq_zero.mp ?_, Int.natAbs_eq_zero.mp ?_, Int.natAbs_eq_zero.mp ?_⟩ <;> omega
      | succ n ih =>
        intro a b c hn he
        obtain ⟨A,B,C,rfl,rfl,rfl,h⟩ := half_of_norm_zero a b c he
        have hsm : A.natAbs+B.natAbs+C.natAbs ≤ n := by
          norm_num [Int.natAbs_mul] at hn
          omega
        obtain ⟨rfl,rfl,rfl⟩ := ih A B C hsm h
        simp
    obtain ⟨a,b,c⟩ := x
    intro hx
    change a^3+2*b^3+4*c^3-6*a*b*c=0 at hx
    obtain ⟨rfl,rfl,rfl⟩ := aux (a.natAbs+b.natAbs+c.natAbs) a b c le_rfl hx
    rfl
  · rintro rfl; exact norm_zero

end FctCube8.Cubic

end Bundled_FctCubicNormZero

/- FctCubicPrincipal -/
section Bundled_FctCubicPrincipal

namespace FctCube8.Cubic

theorem principal_of (eu : CubeEuclidean) {z r : ℤ} (hz : 0 < z) (hr : z^4 ∣ r^3-2) :
    ∃ t : Cubic, 0 < norm t ∧ z^2 ∣ eval r t ∧
      ∀ x : Cubic, z^2 ∣ eval r x → ∃ q : Cubic, x=t*q := by
  let P : ℕ → Prop := fun n => ∃ t : Cubic, 0 < norm t ∧ z^2 ∣ eval r t ∧ (norm t).natAbs=n
  have hP : ∃ n, P n := by
    use (norm (scalar (z^2))).natAbs
    exact ⟨scalar (z^2), by rw [norm_scalar]; exact pow_pos (pow_pos hz _) _,
      by rw [eval_scalar], rfl⟩
  classical
  obtain ⟨t,ht,hd,hn⟩ := Nat.find_spec hP
  refine ⟨t,ht,hd,?_⟩
  have hr2 : z^2 ∣ r^3-2 := by
    apply dvd_trans _ hr
    use z^2
    ring
  intro x hx
  obtain ⟨q,hq⟩ := eu x t ht
  refine ⟨q,sub_eq_zero.mp ?_⟩
  let u := x-t*q
  change u=0
  have hdu : z^2 ∣ eval r u := by
    dsimp [u]; rw [eval_sub]
    exact dvd_sub hx (eval_mul_left hr2 hd q)
  by_contra hu
  have hnu : norm u ≠ 0 := fun h => hu (norm_eq_zero_iff u |>.mp h)
  have hh : P (norm u).natAbs := by
    rcases lt_or_gt_of_ne hnu with h | h
    · refine ⟨-u, ?_,?_,?_⟩
      · rw [norm_neg]; omega
      · rw [eval_neg]; exact dvd_neg.mpr hdu
      · simp [norm_neg]
    · exact ⟨u,h,hdu,rfl⟩
  have hmin := Nat.find_min' hP hh
  rw [← hn] at hmin
  change |norm u| < norm t at hq
  have hq' : (norm u).natAbs < (norm t).natAbs := by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos ht]
    exact hq
  omega

end FctCube8.Cubic

end Bundled_FctCubicPrincipal

/- FctCubicUnitBound -/
section Bundled_FctCubicUnitBound

namespace FctCube8.CubicUnit

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem bit_of_scaled_int {a : ℤ} {s L : K}
    (hs : 1 ≤ s) (hL1 : 1 ≤ L) (hL4 : L < 4)
    (hd : (3*(a:K)*s - L)^2 ≤ 4) : a = 0 ∨ a = 1 := by
  have hlo : -2 ≤ 3*(a:K)*s - L := by
    by_contra! h
    nlinarith [sq_nonneg (3*(a:K)*s - L + 2)]
  have hhi : 3*(a:K)*s - L ≤ 2 := by
    by_contra! h
    nlinarith [sq_nonneg (3*(a:K)*s - L - 2)]
  have h0 : 0 ≤ a := by
    by_contra! ha
    have h1 : (a:K) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have h2 : (a:K)*s ≤ -1 := by
      have hh := mul_le_mul_of_nonneg_right h1 (show 0 ≤ s by linarith)
      linarith
    linarith
  have h2 : a < 2 := by
    by_contra! ha
    have h1 : (2:K) ≤ (a:K) := by exact_mod_cast ha
    have h2 : 2 ≤ (a:K)*s := by
      have hh := mul_le_mul_of_nonneg_right h1 (show 0 ≤ s by linarith)
      linarith
    linarith
  omega

theorem small_norm_one_unit (a b c : ℤ) (ρ : K)
    (hρ : 1 ≤ ρ) (hε : 1+ρ+ρ^2 < 4) (hcube : ρ^3 = 2)
    (h1 : 1 ≤ (a:K)+(b:K)*ρ+(c:K)*ρ^2)
    (hε' : (a:K)+(b:K)*ρ+(c:K)*ρ^2 < 1+ρ+ρ^2)
    (hn : a^3 + 2*b^3 + 4*c^3 - 6*a*b*c = 1) :
    a = 1 ∧ b = 0 ∧ c = 0 := by
  let A : K := a
  let B : K := (b:K)*ρ
  let C : K := (c:K)*ρ^2
  let L : K := A+B+C
  let Q : K := A^2+B^2+C^2-A*B-A*C-B*C
  have hqeq : L*Q = 1 := by
    have hn' : (a:K)^3 + 2*(b:K)^3 + 4*(c:K)^3 - 6*(a:K)*(b:K)*(c:K) = 1 := by
      exact_mod_cast hn
    calc
      L*Q = A^3+B^3+C^3-3*A*B*C := by dsimp [L,Q]; ring
      _ = 1 := by
        have hR6 : (ρ^2)^3 = 4 := by rw [← pow_mul, show 2*3=3*2 by decide, pow_mul, hcube]; norm_num
        dsimp [A,B,C]
        rw [mul_pow, mul_pow, hcube, hR6]
        have hf : 3*(a:K)*((b:K)*ρ)*((c:K)*ρ^2) = 6*(a:K)*(b:K)*(c:K) := by
          calc
            _ = 3*(a:K)*(b:K)*(c:K)*ρ^3 := by ring
            _ = _ := by rw [hcube]; ring
        rw [hf]
        linarith only [hn']
  have hL1 : 1 ≤ L := h1
  have hL4 : L < 4 := hε'.trans hε
  have hQ : Q ≤ 1 := by
    by_contra! h
    have hnQ : 0 ≤ Q := by linarith
    have := mul_le_mul_of_nonneg_right hL1 hnQ
    linarith
  have hA : (3*A - L)^2 ≤ 4 := by dsimp only [L,Q] at *; nlinarith [sq_nonneg (B-C)]
  have hB : (3*B - L)^2 ≤ 4 := by dsimp only [L,Q] at *; nlinarith [sq_nonneg (A-C)]
  have hC : (3*C - L)^2 ≤ 4 := by dsimp only [L,Q] at *; nlinarith [sq_nonneg (A-B)]
  have hρ2 : 1 ≤ ρ^2 := by nlinarith [sq_nonneg (ρ-1)]
  have a01 := bit_of_scaled_int (a:=a) (s:=1) (L:=L) le_rfl hL1 hL4 (by simpa [A] using hA)
  have b01 := bit_of_scaled_int (a:=b) (s:=ρ) (L:=L) hρ hL1 hL4 (by simpa [B,mul_assoc] using hB)
  have c01 := bit_of_scaled_int (a:=c) (s:=ρ^2) (L:=L) hρ2 hL1 hL4 (by simpa [C,mul_assoc] using hC)
  rcases a01 with rfl|rfl <;> rcases b01 with rfl|rfl <;> rcases c01 with rfl|rfl
  all_goals try norm_num at hn
  all_goals try norm_num
  norm_num at hε'

end FctCube8.CubicUnit

end Bundled_FctCubicUnitBound

/- FctCubicUnits -/
section Bundled_FctCubicUnits

noncomputable section
namespace FctCube8.Cubic

private def rho : ℝ := (2:ℝ)^((3:ℝ)⁻¹)
private theorem rho_cubed : rho^3 = 2 := by
  unfold rho
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
private theorem rho_pos : 0 < rho := Real.rpow_pos_of_pos (by norm_num) _
private theorem rho_ge : 1 ≤ rho := by
  by_contra! h
  have hh := pow_lt_pow_left₀ h rho_pos.le (by decide : 3 ≠ 0)
  rw [rho_cubed] at hh
  norm_num at hh
private theorem rho_lt : rho < 13/10 := by
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/10) h 3
  rw [rho_cubed] at hh
  norm_num at hh

private def unitRealEval : Cubic →+* ℝ where
  toFun x := (x.a:ℝ)+(x.b:ℝ)*rho+(x.c:ℝ)*rho^2
  map_one' := by norm_num
  map_zero' := by norm_num
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp
    have h4 : rho^4 = 2*rho := by rw [show 4=3+1 by decide,pow_add,rho_cubed,pow_one]
    linear_combination (-(x.a:ℝ)*0-(x.b:ℝ)*(y.c:ℝ)-(x.c:ℝ)*(y.b:ℝ))*rho_cubed -
      (x.c:ℝ)*(y.c:ℝ)*h4

private def N : Cubic →* ℤ where
  toFun := norm
  map_one' := norm_one
  map_mul' := norm_mul
private def U : Cubicˣ := ⟨eps,eta,eps_eta,eta_eps⟩
private theorem norm_U (k : ℤ) : norm (↑(U^k) : Cubic) = 1 := by
  have hn : Units.map N U = 1 := by ext; change norm eps = 1; exact norm_eps
  change (↑(Units.map N (U^k)) : ℤ) = 1
  rw [map_zpow,hn,one_zpow]
  rfl

private theorem eval_pos {x : Cubic} (hx : norm x = 1) : 0 < unitRealEval x := by
  let A : ℝ := x.a
  let B : ℝ := (x.b:ℝ)*rho
  let C : ℝ := (x.c:ℝ)*rho^2
  let Q : ℝ := A^2+B^2+C^2-A*B-A*C-B*C
  have hq : 0 ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg (A-B),sq_nonneg (A-C),sq_nonneg (B-C)]
  have hN : (x.a:ℝ)^3 + 2*(x.b:ℝ)^3 + 4*(x.c:ℝ)^3 - 6*(x.a:ℝ)*(x.b:ℝ)*(x.c:ℝ) = 1 := by
    exact_mod_cast hx
  have hh : unitRealEval x * Q = 1 := by
    have h6 : rho^6 = 4 := by rw [show 6=3*2 by decide,pow_mul,rho_cubed]; norm_num
    change (A+B+C)*Q = 1
    dsimp only [Q,A,B,C]
    linear_combination hN +
      ((x.b:ℝ)^3 - 3*(x.a:ℝ)*(x.b:ℝ)*(x.c:ℝ))*rho_cubed + (x.c:ℝ)^3*h6
  by_contra! he
  linarith [mul_nonpos_of_nonpos_of_nonneg he hq]

theorem unit_square {x : Cubic} (hx : norm x = 1) :
    ∃ y : Cubic, norm y = 1 ∧ (x = y^2 ∨ x = eta*y^2) := by
  have heps : unitRealEval eps = 1+rho+rho^2 := by simp [unitRealEval,eps]
  have he : 1 < unitRealEval eps := by rw [heps]; nlinarith [rho_pos, sq_nonneg rho]
  obtain ⟨k,hk⟩ := exists_mem_Ico_zpow (eval_pos hx) he
  have hk0 : 0 < (unitRealEval eps)^k := zpow_pos (by linarith) _
  let y : Cubic := x * ↑(U^(-k))
  have hyN : norm y = 1 := by dsimp only [y]; rw [norm_mul,hx,norm_U,mul_one]
  have hyEv : unitRealEval y = unitRealEval x / (unitRealEval eps)^k := by
    have hmap : unitRealEval (↑(U^(-k)) : Cubic) = (unitRealEval eps)^(-k) := by
      change (↑(Units.map unitRealEval.toMonoidHom (U^(-k))) : ℝ) = _
      rw [map_zpow,Units.val_zpow_eq_zpow_val]
      rfl
    dsimp only [y]
    rw [map_mul, hmap, zpow_neg, div_eq_mul_inv]
  have h1 : 1 ≤ unitRealEval y := by rw [hyEv,le_div_iff₀ hk0,one_mul]; exact hk.1
  have h2 : unitRealEval y < unitRealEval eps := by
    have hstep : (unitRealEval eps)^(k+1) = unitRealEval eps*(unitRealEval eps)^k := by
      rw [zpow_add₀ (show unitRealEval eps ≠ 0 by linarith), zpow_one, mul_comm]
    rw [hyEv, div_lt_iff₀ hk0, ← hstep]
    exact hk.2
  have hc : 1+rho+rho^2 < 4 := by nlinarith [rho_lt, rho_pos, mul_pos (sub_pos.mpr rho_lt) (add_pos rho_pos (by norm_num : (0:ℝ)<13/10))]
  have hbits := CubicUnit.small_norm_one_unit y.a y.b y.c rho rho_ge hc rho_cubed h1 (by rw [← heps]; exact h2) hyN
  have hOne : y = 1 := by apply Cubic.ext <;> simp [hbits.1,hbits.2.1,hbits.2.2]
  have hGen : x = (↑(U^k) : Cubic) := by
    have hh := congrArg (fun z : Cubic => z * (↑(U^k) : Cubic)) hOne
    simpa [y,mul_assoc,← Units.val_mul,← zpow_add,neg_add_cancel] using hh
  by_cases hk2 : 2 ∣ k
  · obtain ⟨j,rfl⟩ := hk2
    refine ⟨↑(U^j),norm_U _,Or.inl ?_⟩
    rw [hGen, mul_comm, zpow_mul]
    simp
  · let j := (k+1)/2
    have hj : k = -1 + j*2 := by dsimp [j]; omega
    refine ⟨↑(U^j),norm_U _,Or.inr ?_⟩
    rw [hGen,hj,zpow_add,zpow_mul]
    simp only [zpow_neg, zpow_one, Units.val_mul]
    rfl

end FctCube8.Cubic

end
end Bundled_FctCubicUnits

/- FctCubicExtract -/
section Bundled_FctCubicExtract

namespace FctCube8.Cubic

private theorem generator_norm {x t : Cubic} {z r : ℤ} (ht : 0 < norm t)
    (hr : z^4 ∣ r^3-2) (hreg : IsCoprime z (3*r^2)) (htd : z^2 ∣ eval r t)
    (hgen : ∀ u : Cubic, z^2 ∣ eval r u → ∃ q : Cubic, u=t*q)
    (hx : norm x = z^4) (hxd : z^4 ∣ eval r x) : norm t = z^2 := by
  have h24 : z^2 ∣ z^4 := ⟨z^2,by ring⟩
  have hlo : z^2 ∣ norm t := eval_norm_dvd (h24.trans hr) htd
  obtain ⟨q,hq⟩ := hgen x (h24.trans hxd)
  have ht4 : norm t ∣ z^4 := ⟨norm q,by rw [←hx,hq,norm_mul]⟩
  let f : Cubic := ⟨z^2-r,1,0⟩
  have hf : eval r f = z^2 := by simp [eval,f]
  obtain ⟨y,hy⟩ := hgen f (by rw [hf])
  have hy' : (z^2-r)^3 + 2 = norm t * norm y := by
    rw [←norm_mul,←hy]
    simp [f,norm]
  have hder : norm t ∣ z^2 * (3*r^2) := by
    obtain ⟨v,hv⟩ := hr
    obtain ⟨w,hw⟩ := ht4
    refine ⟨norm y + w*(v+3*r-z^2),?_⟩
    calc
      z^2*(3*r^2) = ((z^2-r)^3+2)+z^4*(v+3*r-z^2) := by linarith only [hv]
      _ = _ := by rw [hy',hw]; ring
  have hc : IsCoprime (norm t) (3*r^2) :=
    (show IsCoprime (z^4) (3*r^2) from hreg.pow_left).of_isCoprime_of_dvd_left ht4
  exact Int.dvd_antisymm ht.le (sq_nonneg z) (hc.dvd_of_dvd_mul_right hder) hlo

private theorem second_division {t w : Cubic} {z r : ℤ} (hz : 0 < z)
    (hr : z^4 ∣ r^3-2) (hnt : norm t = z^2) (h : z^4 ∣ eval r (t*w)) :
    z^2 ∣ eval r w := by
  have h1 := eval_mul_dvd hr t (adj t)
  rw [mul_adj,eval_scalar,hnt] at h1
  have h2 : z^4 ∣ eval r t * eval r w := (dvd_sub_left h).mp (eval_mul_dvd hr t w)
  have h3 : z^4 ∣ z^2*eval r w := by
    rw [show z^2*eval r w = eval r (adj t)*(eval r t*eval r w) -
        (eval r t*eval r (adj t)-z^2)*eval r w by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)
  obtain ⟨k,hk⟩ := h3
  refine ⟨k,mul_left_cancel₀ (pow_pos hz 2).ne' ?_⟩
  rw [hk]
  ring

theorem primitive_square {x : Cubic} {z r : ℤ} (hz : 0 < z)
    (hr : z^4 ∣ r^3-2) (hreg : IsCoprime z (3*r^2)) (hx : norm x = z^4)
    (hxd : z^4 ∣ eval r x) :
    ∃ p : Cubic, norm p = z^2 ∧ (x = p^2 ∨ x = eta*p^2) := by
  obtain ⟨t,ht,htd,hgen⟩ := principal_of cube_euclidean hz hr
  have hnt := generator_norm ht hr hreg htd hgen hx hxd
  have h24 : z^2 ∣ z^4 := ⟨z^2,by ring⟩
  obtain ⟨w,hw⟩ := hgen x (h24.trans hxd)
  rw [hw] at hxd
  obtain ⟨q,hq⟩ := hgen w (second_division hz hr hnt hxd)
  have hqn : norm q = 1 := by
    rw [hw,hq,norm_mul,norm_mul,hnt] at hx
    apply mul_left_cancel₀ (pow_pos hz 4).ne'
    linarith only [hx]
  obtain ⟨y,hy,h|h⟩ := unit_square hqn
  · refine ⟨t*y,by rw [norm_mul,hnt,hy,mul_one],Or.inl ?_⟩
    rw [hw,hq,h]
    ring
  · refine ⟨t*y,by rw [norm_mul,hnt,hy,mul_one],Or.inr ?_⟩
    rw [hw,hq,h]
    ring

end FctCube8.Cubic

namespace FctCube8.Cert
open FctCube8.Cubic

theorem cubic_split_complete : CubicSplitComplete := by
  intro a b z hz hc ha he
  obtain ⟨r,hr,hb,hreg,_⟩ := regular_root hc ha he
  let x : Cubic := ⟨a,b,0⟩
  have hx : Cubic.norm x = z^4 := by simpa [x,Cubic.norm] using he
  have hxd : z^4 ∣ eval r x := by simpa [x,eval] using hb
  obtain ⟨p,hp,hm⟩ := primitive_square hz hr hreg hx hxd
  refine ⟨p.a,p.b,p.c,hp,?_⟩
  rcases hm with h | h
  · left
    have h1 := congrArg Cubic.a h
    have h2 := congrArg Cubic.b h
    have h3 := congrArg Cubic.c h
    simp only [x,sq,mul_a,mul_b,mul_c] at h1 h2 h3
    exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3]⟩
  · right
    have h1 := congrArg Cubic.a h
    have h2 := congrArg Cubic.b h
    have h3 := congrArg Cubic.c h
    simp only [x,eta,sq,mul_a,mul_b,mul_c] at h1 h2 h3
    exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3]⟩

end FctCube8.Cert

end Bundled_FctCubicExtract

/- Bruin03Three -/
section Bundled_Bruin03Three

namespace FctCube8.Bruin03

theorem even_table {x z : ℕ} {v : ℤ}
    (hx : 1<x) (hz : 1<z) (hc : x.Coprime z)
    (he : (z:ℤ)^8 + v^3 = (x:ℤ)^2) : EvenTable (v : ℚ) (z : ℚ) :=
  even_table_of_cubic_split Cert.cubic_split_complete hx hz hc he

theorem classification_three (pts : EvenPointBounds) : FctCube8.Class2003 :=
  classification_even Cert.cubic_split_complete pts

end FctCube8.Bruin03

end Bundled_Bruin03Three

/- Bruin03Primitive -/
section Bundled_Bruin03Primitive

namespace FctCube8.Bruin03
open FctCube8.Cert

def Primitive5 : Prop :=
  ∀ s t : ℤ, IsCoprime s t → IsCoprime s 2 → ¬(3:ℤ) ∣ s-t →
    s≠0 → t≠0 → ¬IsSquare (C5.ev s t)

def Rational7 : Prop := ∀ X : ℚ, IsSquare (C7.ev X 1) → X=1/2
def Rational9 : Prop := ∀ X : ℚ, IsSquare (C9.ev X 1) → X=9/2

theorem primitive5_conditions {a b s t : ℤ} (hab : IsCoprime a b)
    (ha2 : IsCoprime a 2) (hv : -2*(a*b) ≠ 0)
    (ha : a=s*(s^3-16*t^3)) (hb : b=4*t*(s^3+2*t^3)) :
    IsCoprime s t ∧ IsCoprime s 2 ∧ ¬(3:ℤ) ∣ s-t ∧ s≠0 ∧ t≠0 := by
  have hsa : s ∣ a := by rw [ha]; exact dvd_mul_right _ _
  have htb : t ∣ b := by rw [hb]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨(hab.of_isCoprime_of_dvd_left hsa).of_isCoprime_of_dvd_right htb,
    ha2.of_isCoprime_of_dvd_left hsa,?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    have hs : s = t+3*k := by omega
    have hd : (3:ℤ) ∣ a := by
      rw [ha,hs]
      apply dvd_mul_of_dvd_right
      exact ⟨-5*t^3+3*k*t^2+9*k^2*t+9*k^3,by ring⟩
    have he : (3:ℤ) ∣ b := by
      rw [hb,hs]
      apply dvd_mul_of_dvd_right
      exact ⟨t^3+3*k*t^2+9*k^2*t+9*k^3,by ring⟩
    have hu := Int.isUnit_iff.mp (hab.isUnit_of_dvd' hd he)
    omega
  · intro h0
    exact hv (by rw [ha,h0]; ring)
  · intro h0
    exact hv (by rw [hb,h0]; ring)

theorem primitive5_empty (e5 : Primitive5) {a b A B C z : ℤ}
    (hab : IsCoprime a b) (ha2 : IsCoprime a 2) (hv : -2*(a*b) ≠ 0) (hz : z≠0)
    (ha : a=A^2+4*B*C) (hb : b=2*A*B+2*C^2)
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone A B C) : False := by
  obtain ⟨s,t,⟨hA,hB,hC⟩|⟨hA,hB,hC⟩⟩ := cone
  · have ha' : a=s*(s^3-16*t^3) := by rw [ha,hA,hB,hC]; ring
    have hb' : b=4*t*(s^3+2*t^3) := by rw [hb,hA,hB,hC]; ring
    obtain ⟨hcp,ho,h3,hs,ht⟩ := primitive5_conditions hab ha2 hv ha' hb'
    apply e5 s t hcp ho h3 hs ht
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨z,?_⟩
    rw [←hn,hA,hB,hC]
    norm_num [C5,Sextic.ev]
    ring
  · have hz' : (z:ℚ) ≠ 0 := by exact_mod_cast hz
    apply exclude_C6.not_rat (s:=(s:ℚ)) (t:=(t:ℚ)) hz'
    have hn' : (z : ℚ)^2 = ((A^3+2*B^3+4*C^3-6*A*B*C : ℤ) : ℚ) := by exact_mod_cast hn.symm
    rw [hn',hA,hB,hC]
    norm_num [C6,Sextic.ev]
    ring

def TwistedTable (v z : ℚ) : Prop :=
  ∃ s t : ℚ, (EitherSign z (C7.ev s t) ∧ v = G7 s t) ∨
    (EitherSign z (A9 s t) ∧ v = G9 s t)

theorem twisted7 {a b A B C z : ℤ}
    (ha : a= -(A^2+4*B*C)+2*(B^2+2*A*C))
    (hb : b=A^2+4*B*C-(2*A*B+2*C^2))
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone (A-B-C) B (B-C)) : TwistedTable ((-2*(a*b) : ℤ) : ℚ) (z : ℚ) := by
  have hz : (z : ℚ)^2 = ((A^3+2*B^3+4*C^3-6*A*B*C : ℤ) : ℚ) := by exact_mod_cast hn.symm
  obtain ⟨s,t,⟨hW,hB,hU⟩|⟨hW,hB,hU⟩⟩ := cone
  · have hA : A=s^2+4*s*t+2*t^2 := by linarith only [hW,hB,hU]
    have hC : C=2*s*t+2*t^2 := by linarith only [hB,hU]
    refine ⟨s+t,t,Or.inl ⟨Or.inl ?_,?_⟩⟩
    · rw [hz,hA,hB,hC]; norm_num [C7,Sextic.ev]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G7]; ring
  · have hA : A= -(s^2+4*s*t+2*t^2) := by linarith only [hW,hB,hU]
    have hC : C= -(2*s*t+2*t^2) := by linarith only [hB,hU]
    refine ⟨s+t,t,Or.inl ⟨Or.inr ?_,?_⟩⟩
    · rw [hz,hA,hB,hC]; norm_num [C7,Sextic.ev]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G7]; ring

theorem twisted9 {a b A B C z : ℤ}
    (ha : a= -(A^2+4*B*C)+2*(B^2+2*A*C))
    (hb : b=A^2+4*B*C-(2*A*B+2*C^2))
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone (B-C) B (A-B-C)) : TwistedTable ((-2*(a*b) : ℤ) : ℚ) (z : ℚ) := by
  have hz : (z : ℚ)^2 = ((A^3+2*B^3+4*C^3-6*A*B*C : ℤ) : ℚ) := by exact_mod_cast hn.symm
  obtain ⟨s,t,⟨hU,hB,hW⟩|⟨hU,hB,hW⟩⟩ := cone
  · have hA : A= -s^2+4*s*t-2*t^2 := by linarith only [hW,hB,hU]
    have hC : C= -s^2+2*s*t := by linarith only [hB,hU]
    refine ⟨-t,s-t,Or.inr ⟨Or.inl ?_,?_⟩⟩
    · rw [hz,hA,hB,hC]; norm_num [A9]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G9]; ring
  · have hA : A= -(-s^2+4*s*t-2*t^2) := by linarith only [hW,hB,hU]
    have hC : C= -(-s^2+2*s*t) := by linarith only [hB,hU]
    refine ⟨-t,s-t,Or.inr ⟨Or.inr ?_,?_⟩⟩
    · rw [hz,hA,hB,hC]; norm_num [A9]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G9]; ring

theorem twisted_table (e5 : Primitive5) {x z : ℕ} {v : ℤ}
    (hx : 1<x) (hv : 1<v.natAbs) (hz : 1<z) (hc : x.Coprime z)
    (he : (z:ℤ)^8 + v^3 = (x:ℤ)^2) : TwistedTable (v : ℚ) (z : ℚ) := by
  obtain ⟨a,b,hab,ha2,-,hv',A,B,C,hn,h⟩ := cubic_param_of cubic_split_complete hx hz hc he
  rw [hv']
  rcases h with ⟨ha,hb,he⟩ | ⟨ha,hb,he⟩
  · have hv'' : -2*(a*b) ≠ 0 := by rw [←hv']; omega
    exact (primitive5_empty e5 hab ha2 hv'' (by omega) ha hb hn
      (untwisted_conic hab ha2 ha hb he)).elim
  · rcases twisted_conic hab ha hb he with h7 | h9
    · simpa only [Int.cast_natCast] using twisted7 ha hb hn h7
    · simpa only [Int.cast_natCast] using twisted9 ha hb hn h9

theorem twisted_ratios (x7 : Rational7) (x9 : Rational9) {v z : ℚ} (hz : z ≠ 0)
    (h : TwistedTable v z) : Ratios v z := by
  obtain ⟨s,t,h⟩ := h
  have hz8 : z^8 = (z^2)^4 := by ring
  rcases h with ⟨h,he⟩ | ⟨h,he⟩
  · have h7 := untwist hz exclude_C8
      (show C8.ev s t = -C7.ev s t by norm_num [C8,C7,Sextic.ev]; ring) h
    by_cases ht : t = 0
    · right; right; left
      rw [he,hz8,h7,ht]
      norm_num [G7,C7,Sextic.ev]
      ring
    · have hs := (div_eq_iff ht).mp (x7 _ (Sextic.affine_of_sq ht h7))
      right; right; right; left
      rw [he,hz8,h7,hs]
      norm_num [G7,C7,Sextic.ev]
      ring
  · have h9 : z^2 = A9 s t := by
      rcases h with h | h
      · exact h
      · have hn : 9*z ≠ 0 := mul_ne_zero (by decide) hz
        apply (exclude_C10.not_rat (s := 3*s) (t := t) hn _).elim
        have he' : C10.ev (3*s) t = -C9.ev (3*s) t := by
          norm_num [C10,C9,Sextic.ev]; ring
        rw [he',c9_map]
        linarith only [h]
    by_cases ht : t = 0
    · right; right; right; right; left
      rw [he,hz8,h9,ht]
      norm_num [G9,A9]
      ring
    · have h9' : (9*z)^2 = C9.ev (3*s) t := by rw [c9_map]; linarith only [h9]
      have hs : s = 3/2*t := by
        have hs' := (div_eq_iff ht).mp (x9 _ (Sextic.affine_of_sq ht h9'))
        linarith only [hs']
      right; right; right; right; right
      rw [he,hz8,h9,hs]
      norm_num [G9,A9]
      ring

theorem classification_primitive5 (e5 : Primitive5) (x7 : Rational7)
    (x9 : Rational9) : FctCube8.Class2003 := by
  intro x v z hx hv hz hxv hxz hvz he
  have ht := twisted_table e5 hx hv hz hxz he
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  obtain ⟨rfl,rfl⟩ := primitive_recovery hz hvz (twisted_ratios x7 x9 hz' ht)
  refine ⟨Nat.pow_left_injective (n:=2) (by decide) ?_, rfl, rfl⟩
  have hx2 : (x : ℤ)^2 = 30042907^2 := by norm_num at he ⊢; exact he.symm
  exact_mod_cast hx2

end FctCube8.Bruin03

end Bundled_Bruin03Primitive

/- Bruin03Sharp -/
section Bundled_Bruin03Sharp

namespace FctCube8.Bruin03
open FctCube8.Cert

def H9 (s t : ℤ) : ℤ :=
  9*s^6 - 18*t*s^5 + 45*t^2*s^4 - 60*t^3*s^3 + 15*t^4*s^2 + 6*t^5*s - 5*t^6

def A7z {R : Type} [CommRing R] (s t : R) : R :=
  -(s^4-4*t*s^3-6*t^2*s^2+4*t^3*s-7*t^4)
def B7z {R : Type} [CommRing R] (s t : R) : R :=
  s^4+6*t^2*s^2-8*t^3*s-3*t^4
def A9z {R : Type} [CommRing R] (s t : R) : R :=
  3*s^4-12*t*s^3+6*t^2*s^2-4*t^3*s+3*t^4
def B9z {R : Type} [CommRing R] (s t : R) : R :=
  3*s^4-6*t^2*s^2+8*t^3*s-t^4

def Primitive7 : Prop :=
  ∀ s t : ℤ, IsCoprime s t → IsCoprime (s-t) 2 → ¬(3:ℤ) ∣ s+t →
    t≠0 → ¬IsSquare (C7.ev s t)
def Primitive9 : Prop :=
  ∀ s t : ℤ, IsCoprime s t → IsCoprime (s-t) 2 → ¬(3:ℤ) ∣ t →
    IsSquare (H9 s t) → 2*s=3*t

theorem coprime_args {s t : ℤ} (A B : ℤ → ℤ → ℤ)
    (hA : ∀ p x y, A (p*x) (p*y) = p^4*A x y)
    (hB : ∀ p x y, B (p*x) (p*y) = p^4*B x y)
    (hab : IsCoprime (A s t) (B s t)) : IsCoprime s t := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp hs ht
  obtain ⟨u,rfl⟩ := Int.natCast_dvd.mpr hs
  obtain ⟨v,rfl⟩ := Int.natCast_dvd.mpr ht
  rw [hA,hB] at hab
  have h : (p:ℤ) ∣ (p:ℤ)^4 := dvd_pow_self _ (by decide)
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
    (hab.isUnit_of_dvd' (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h _))

theorem primitive7_conditions {s t : ℤ} (hab : IsCoprime (A7z s t) (B7z s t))
    (ha2 : IsCoprime (A7z s t) 2) :
    IsCoprime s t ∧ IsCoprime (s-t) 2 ∧ ¬(3:ℤ) ∣ s+t := by
  refine ⟨coprime_args A7z B7z (by intros; unfold A7z; ring) (by intros; unfold B7z; ring) hab,?_,?_⟩
  · rw [Int.isCoprime_two_right, Int.odd_iff]
    by_contra h
    have hm : (s:ZMod 2) - (t:ZMod 2) = 0 := by
      rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      omega
    have h2 : ∀ x y : ZMod 2, x-y=0 → A7z x y=0 := by decide +kernel
    have h2' : (2:ℤ) ∣ A7z s t := by
      change (↑(2:ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [A7z,Int.cast_neg,Int.cast_sub,Int.cast_add,Int.cast_mul,
        Int.cast_pow,Int.cast_ofNat] using h2 _ _ hm
    have hu := Int.isUnit_iff.mp (ha2.isUnit_of_dvd' h2' (dvd_refl _))
    omega
  · intro h
    have hm : (s:ZMod 3) + (t:ZMod 3) = 0 := by
      rw [←Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h
    have h3 : ∀ x y : ZMod 3, x+y=0 → A7z x y=0 ∧ B7z x y=0 := by decide +kernel
    have h3' : (3:ℤ) ∣ A7z s t ∧ (3:ℤ) ∣ B7z s t := by
      change (↑(3:ℕ) : ℤ) ∣ _ ∧ (↑(3:ℕ) : ℤ) ∣ _
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [A7z,B7z,Int.cast_neg,Int.cast_sub,Int.cast_add,Int.cast_mul,
        Int.cast_pow,Int.cast_ofNat] using h3 _ _ hm
    have hu := Int.isUnit_iff.mp (hab.isUnit_of_dvd' h3'.1 h3'.2)
    omega

theorem primitive9_conditions {s t : ℤ} (hab : IsCoprime (A9z s t) (B9z s t))
    (ha2 : IsCoprime (A9z s t) 2) :
    IsCoprime s t ∧ IsCoprime (s-t) 2 ∧ ¬(3:ℤ) ∣ t := by
  refine ⟨coprime_args A9z B9z (by intros; unfold A9z; ring) (by intros; unfold B9z; ring) hab,?_,?_⟩
  · rw [Int.isCoprime_two_right, Int.odd_iff]
    by_contra h
    have hm : (s:ZMod 2) - (t:ZMod 2) = 0 := by
      rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      omega
    have h2 : ∀ x y : ZMod 2, x-y=0 → A9z x y=0 := by decide +kernel
    have h2' : (2:ℤ) ∣ A9z s t := by
      change (↑(2:ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [A9z,Int.cast_neg,Int.cast_sub,Int.cast_add,Int.cast_mul,
        Int.cast_pow,Int.cast_ofNat] using h2 _ _ hm
    have hu := Int.isUnit_iff.mp (ha2.isUnit_of_dvd' h2' (dvd_refl _))
    omega
  · intro h
    have hm : (t:ZMod 3) = 0 := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h
    have h3 : ∀ x y : ZMod 3, y=0 → A9z x y=0 ∧ B9z x y=0 := by decide +kernel
    have h3' : (3:ℤ) ∣ A9z s t ∧ (3:ℤ) ∣ B9z s t := by
      change (↑(3:ℕ) : ℤ) ∣ _ ∧ (↑(3:ℕ) : ℤ) ∣ _
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [A9z,B9z,Int.cast_neg,Int.cast_sub,Int.cast_add,Int.cast_mul,
        Int.cast_pow,Int.cast_ofNat] using h3 (s:ZMod 3) _ hm
    have hu := Int.isUnit_iff.mp (hab.isUnit_of_dvd' h3'.1 h3'.2)
    omega

theorem signed7 {s t z : ℤ} (hz : z ≠ 0)
    (h : z^2=C7.ev s t ∨ z^2= -C7.ev s t) : z^2=C7.ev s t := by
  rcases h with h|h
  · exact h
  · have hz' : (z:ℚ) ≠ 0 := by exact_mod_cast hz
    apply (exclude_C8.not_rat (s:=(s:ℚ)) (t:=(t:ℚ)) hz' _).elim
    have h1 := congrArg (Int.cast : ℤ → ℚ) h
    rw [Int.cast_pow,Int.cast_neg,C7.intCast] at h1
    rw [h1]
    norm_num [C7,C8,Sextic.ev];ring

theorem signed9 {s t z : ℤ} (hz : z ≠ 0)
    (h : z^2=H9 s t ∨ z^2= -H9 s t) : z^2=H9 s t := by
  rcases h with h|h
  · exact h
  · have hz' : 9*(z:ℚ) ≠ 0 := mul_ne_zero (by decide) (by exact_mod_cast hz)
    apply (exclude_C10.not_rat (s:=3*(s:ℚ)) (t:=(t:ℚ)) hz' _).elim
    have h1 := congrArg (Int.cast : ℤ → ℚ) h
    unfold H9 at h1
    push_cast at h1
    norm_num [C10,Sextic.ev]
    linarith only [h1]

end FctCube8.Bruin03

end Bundled_Bruin03Sharp

/- Bruin03Exact -/
section Bundled_Bruin03Exact

namespace FctCube8.Bruin03
open FctCube8.Cert

def Branch7 (a b z : ℤ) : Prop :=
  ∃ s t : ℤ, a=A7z s t ∧ b=B7z s t ∧ z^2=C7.ev s t
def Branch9 (a b z : ℤ) : Prop :=
  ∃ s t : ℤ, a=A9z s t ∧ b=B9z s t ∧ z^2=H9 s t

theorem branch7 {a b A B C z : ℤ} (hz : z ≠ 0)
    (ha : a= -(A^2+4*B*C)+2*(B^2+2*A*C))
    (hb : b=A^2+4*B*C-(2*A*B+2*C^2))
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone (A-B-C) B (B-C)) : Branch7 a b z := by
  obtain ⟨s,t,⟨hW,hB,hU⟩|⟨hW,hB,hU⟩⟩ := cone
  · have hA : A=s^2+4*s*t+2*t^2 := by linarith only [hW,hB,hU]
    have hC : C=2*s*t+2*t^2 := by linarith only [hB,hU]
    refine ⟨s+t,t,?_,?_,signed7 hz (Or.inl ?_)⟩
    · rw [ha,hA,hB,hC]; unfold A7z; ring
    · rw [hb,hA,hB,hC]; unfold B7z; ring
    · rw [←hn,hA,hB,hC]; norm_num [C7,Sextic.ev]; ring
  · have hA : A= -(s^2+4*s*t+2*t^2) := by linarith only [hW,hB,hU]
    have hC : C= -(2*s*t+2*t^2) := by linarith only [hB,hU]
    refine ⟨s+t,t,?_,?_,signed7 hz (Or.inr ?_)⟩
    · rw [ha,hA,hB,hC]; unfold A7z; ring
    · rw [hb,hA,hB,hC]; unfold B7z; ring
    · rw [←hn,hA,hB,hC]; norm_num [C7,Sextic.ev]; ring

theorem branch9 {a b A B C z : ℤ} (hz : z ≠ 0)
    (ha : a= -(A^2+4*B*C)+2*(B^2+2*A*C))
    (hb : b=A^2+4*B*C-(2*A*B+2*C^2))
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone (B-C) B (A-B-C)) : Branch9 a b z := by
  obtain ⟨s,t,⟨hU,hB,hW⟩|⟨hU,hB,hW⟩⟩ := cone
  · have hA : A= -s^2+4*s*t-2*t^2 := by linarith only [hW,hB,hU]
    have hC : C= -s^2+2*s*t := by linarith only [hB,hU]
    refine ⟨-t,s-t,?_,?_,signed9 hz (Or.inl ?_)⟩
    · rw [ha,hA,hB,hC]; unfold A9z; ring
    · rw [hb,hA,hB,hC]; unfold B9z; ring
    · rw [←hn,hA,hB,hC]; unfold H9; ring
  · have hA : A= -(-s^2+4*s*t-2*t^2) := by linarith only [hW,hB,hU]
    have hC : C= -(-s^2+2*s*t) := by linarith only [hB,hU]
    refine ⟨-t,s-t,?_,?_,signed9 hz (Or.inr ?_)⟩
    · rw [ha,hA,hB,hC]; unfold A9z; ring
    · rw [hb,hA,hB,hC]; unfold B9z; ring
    · rw [←hn,hA,hB,hC]; unfold H9; ring

theorem empty7 (e7 : Primitive7) {a b z : ℤ}
    (hab : IsCoprime a b) (ha2 : IsCoprime a 2) (hz : 1<z)
    (h : Branch7 a b z) : False := by
  obtain ⟨s,t,rfl,rfl,he⟩ := h
  obtain ⟨hcp,h2,h3⟩ := primitive7_conditions hab ha2
  by_cases ht : t=0
  · subst t
    have hu := Int.isUnit_iff.mp (hcp.isUnit_of_dvd' (dvd_refl _) (dvd_zero _))
    rcases hu with rfl|rfl <;> norm_num [C7,Sextic.ev] at he <;> omega
  · exact e7 s t hcp h2 h3 ht ((isSquare_iff_exists_sq _).mpr ⟨z,he.symm⟩)

theorem fixed9 (e9 : Primitive9) {a b z : ℤ}
    (hab : IsCoprime a b) (ha2 : IsCoprime a 2) (hz : 1<z)
    (h : Branch9 a b z) : a= -237 ∧ b=203 ∧ z=43 := by
  obtain ⟨s,t,rfl,rfl,he⟩ := h
  obtain ⟨hcp,h2,h3⟩ := primitive9_conditions hab ha2
  have hs := e9 s t hcp h2 h3 ((isSquare_iff_exists_sq _).mpr ⟨z,he.symm⟩)
  have hu := Int.isUnit_iff.mp (hcp.isUnit_of_dvd' (show s-t ∣ s from ⟨3,by omega⟩)
    (show s-t ∣ t from ⟨2,by omega⟩))
  rcases (show (s=3 ∧ t=2) ∨ (s= -3 ∧ t= -2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [A9z,B9z,H9] at he ⊢ <;>
    nlinarith only [he,hz]

theorem cube_pair_sharp (e5 : Primitive5) (e7 : Primitive7) (e9 : Primitive9)
    {a b z : ℤ} (hab : IsCoprime a b) (ha2 : IsCoprime a 2)
    (hz : 1<z) (hv : -2*(a*b) ≠ 0) (he : a^3+2*b^3=z^4) :
    a= -237 ∧ b=203 ∧ z=43 := by
  obtain ⟨A,B,C,hn,h⟩ := cubic_split_complete (by omega) hab ha2 he
  rcases h with ⟨ha,hb,he⟩ | ⟨ha,hb,he⟩
  · exact (primitive5_empty e5 hab ha2 hv (by omega) ha hb hn
      (untwisted_conic hab ha2 ha hb he)).elim
  · rcases twisted_conic hab ha hb he with h7 | h9
    · exact (empty7 e7 hab ha2 hz (branch7 (by omega) ha hb hn h7)).elim
    · exact fixed9 e9 hab ha2 hz (branch9 (by omega) ha hb hn h9)

theorem classification_sharp (e5 : Primitive5) (e7 : Primitive7)
    (e9 : Primitive9) : FctCube8.Class2003 := by
  intro x v z hx hv hz hxv hxz hvz he
  obtain ⟨a,b,hab,ha,hm,_,hv'⟩ := even_param hx hz hxz he
  obtain ⟨rfl,rfl,hz'⟩ := cube_pair_sharp e5 e7 e9 hab ha (by omega) (by rw [←hv']; omega) hm
  have hez : z=43 := by omega
  have hev : v=96222 := by norm_num at hv'; exact hv'
  subst z v
  refine ⟨Nat.pow_left_injective (n:=2) (by decide) ?_, rfl, rfl⟩
  have hx2 : (x : ℤ)^2 = 30042907^2 := by norm_num at he ⊢; exact he.symm
  exact_mod_cast hx2

end FctCube8.Bruin03

end Bundled_Bruin03Exact

/- C1Class -/
section Bundled_C1Class

namespace FctCube8.C1Descent

def F (A B u v : ℤ) := u^2 + A*u*v + B*v^2

def Good (A B : ℤ) : Prop := (A = 24 ∧ B = 72) ∨ (A = -48 ∧ B = 288)

structure Pt (A B u v : ℤ) : Prop where
  hv : 0 < v
  hu : u ≠ 0
  cp : IsCoprime u v
  hs : IsSquare (u*v*F A B u v)

variable {A B u v : ℤ}

theorem Pt.den (p : Pt A B u v) : IsSquare v := by
  have hf : IsCoprime v (F A B u v) := by
    rw [show F A B u v = u^2 + v*(A*u+B*v) by unfold F; ring]
    exact p.cp.symm.pow_right.add_mul_left_right _
  have hs : IsSquare (v*(u*F A B u v)) := by rw [← mul_assoc, mul_comm v]; exact p.hs
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨w, hw | hw⟩ := Int.sq_of_isCoprime (p.cp.symm.mul_right hf) hz
  · exact (isSquare_iff_exists_sq _).mpr ⟨w,hw⟩
  · nlinarith [p.hv, sq_nonneg w]

theorem Pt.split (p : Pt A B u v) :
    ∃ (d r w : ℤ), Squarefree d ∧ d ∣ B ∧ u = d*r^2 ∧ F A B u v = d*w^2 := by
  obtain ⟨r,d,hr,hd⟩ := exists_sq_mul_squarefree u
  have hr0 : r ≠ 0 := by intro e; rw [e, zero_pow (by decide : 2 ≠ 0), zero_mul] at hr; exact p.hu hr.symm
  have hdF : IsSquare (d * F A B u v) := by
    apply IsSquare.of_mul_right (show r^2 * v ≠ 0 from mul_ne_zero (pow_ne_zero _ hr0) p.hv.ne') _ ((IsSquare.sq r).mul p.den)
    rw [show d * F A B u v * (r^2 * v) = (r^2*d)*v*F A B u v by ring, hr]
    exact p.hs
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hdF
  obtain ⟨w,hw⟩ := hd.isRadical 2 z ⟨_,hz.symm⟩
  have hfw : F A B u v = d*w^2 := by
    apply mul_left_cancel₀ hd.ne_zero
    rw [hz, hw]; ring
  have hu : u = d*r^2 := by rw [mul_comm]; exact hr.symm
  have hdb : d ∣ B := by
    apply (p.cp.of_isCoprime_of_dvd_left (show d ∣ u from ⟨_, hu⟩)).pow_right.dvd_of_dvd_mul_right (z := v^2)
    refine ⟨w^2 - d*r^4 - A*r^2*v, ?_⟩
    unfold F at hfw
    rw [hu] at hfw
    linear_combination hfw
  exact ⟨d,r,w,hd,hdb,hu,hfw⟩

theorem Pt.noThree (p : Pt A B u v) (hg : Good A B)
    {d r w : ℤ} (hd : d ∣ 6) (hu : u = d*r^2) (hf : F A B u v = d*w^2) : ¬ 3 ∣ d := by
  intro h3
  have h3u : (3:ℤ) ∣ u := h3.trans ⟨_,hu⟩
  have h3v : ¬ (3:ℤ) ∣ v := by
    intro h
    have hc := (p.cp.of_isCoprime_of_dvd_left h3u).isUnit_of_dvd h
    norm_num [Int.isUnit_iff] at hc
  obtain ⟨s,hs⟩ := h3u
  have h9 : (9:ℤ) ∣ d*w^2 := by
    rw [← hf, hs]
    unfold F
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨s^2 + 8*s*v + 8*v^2, by ring⟩
    · exact ⟨s^2 - 16*s*v + 32*v^2, by ring⟩
  have h96 : (9:ℤ) ∣ 6*w^2 := h9.trans (mul_dvd_mul_right hd _)
  have h3w : (3:ℤ) ∣ w := Int.Prime.dvd_pow' Nat.prime_three (show (3:ℤ) ∣ w^2 by omega)
  have hv : (v : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h3v
  obtain ⟨k,hk⟩ := h3
  obtain ⟨l,hl⟩ := h3w
  unfold F at hf
  rw [hs, hk, hl] at hf
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hz : s^2+8*s*v+8*v^2 = 3*k*l^2 := by nlinarith only [hf]
    have he := congrArg (Int.cast : ℤ → ZMod 3) hz
    push_cast at he
    exact (show ∀ a b : ZMod 3, b ≠ 0 → a^2+8*a*b+8*b^2 ≠ 0 by decide +kernel) _ _ hv
      (by simpa only [show (3:ZMod 3) = 0 by decide, zero_mul] using he)
  · have hz : s^2-16*s*v+32*v^2 = 3*k*l^2 := by nlinarith only [hf]
    have he := congrArg (Int.cast : ℤ → ZMod 3) hz
    push_cast at he
    exact (show ∀ a b : ZMod 3, b ≠ 0 → a^2-16*a*b+32*b^2 ≠ 0 by decide +kernel) _ _ hv
      (by simpa only [show (3:ZMod 3) = 0 by decide, zero_mul] using he)

theorem Pt.oddDen (p : Pt A B u v) (h : (2:ℤ) ∣ u) : (v : ZMod 16).val % 2 = 1 := by
  have hv : ¬ (2:ℤ) ∣ v := by
    intro hv'
    have hc := (p.cp.of_isCoprime_of_dvd_left h).isUnit_of_dvd hv'
    norm_num [Int.isUnit_iff] at hc
  have hh := ZMod.val_intCast (n := 16) v
  change _ = _ % (16:ℤ) at hh
  omega

set_option maxHeartbeats 1500000 in
theorem Pt.noNegative (p : Pt A B u v) (hg : Good A B)
    {d r w : ℤ} (hd : d = -1 ∨ d = -2) (hu : u = d*r^2) (hf : F A B u v = d*w^2) : False := by
  unfold F at hf
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hd with rfl | rfl
    · have hpar : (r:ZMod 16).val % 2 = 1 ∨ (v:ZMod 16).val % 2 = 1 := by
        by_cases h : (2:ℤ) ∣ r
        · exact Or.inr (p.oddDen (by rw [hu]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _))
        · have hh := ZMod.val_intCast (n := 16) r
          change _ = _ % (16:ℤ) at hh
          omega
      rw [hu] at hf
      have hz : w^2 = -r^4+24*r^2*v-72*v^2 := by linear_combination hf
      have he := congrArg (Int.cast : ℤ → ZMod 16) hz
      push_cast at he
      have hb : ∀ a b : ZMod 16, (a.val % 2 = 1 ∨ b.val % 2 = 1) →
          let q := -a^4+24*a^2*b-72*b^2; q = 8 ∨ q = 15 := by decide +kernel
      have hbad := hb _ _ hpar
      dsimp only at hbad
      rw [← he] at hbad
      exact (show ∀ y : ZMod 16, ¬(y^2=8 ∨ y^2=15) by decide +kernel) _ hbad
    · have hpar := p.oddDen (by rw [hu]; exact dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ -2) _)
      rw [hu] at hf
      have hz : w^2 = -2*r^4+24*r^2*v-36*v^2 := by nlinarith only [hf]
      have he := congrArg (Int.cast : ℤ → ZMod 16) hz
      push_cast at he
      have hb : ∀ a b : ZMod 16, b.val % 2 = 1 →
          let q := -2*a^4+24*a^2*b-36*b^2; q = 2 ∨ q = 12 := by decide +kernel
      have hbad := hb (r : ZMod 16) _ hpar
      dsimp only at hbad
      rw [← he] at hbad
      exact (show ∀ y : ZMod 16, ¬(y^2=2 ∨ y^2=12) by decide +kernel) _ hbad
  · have hn : u < 0 := by
      have h0 := p.hu
      apply lt_of_le_of_ne _ h0
      rcases hd with rfl | rfl <;> nlinarith [sq_nonneg r]
    have hpos : 0 < u^2 + -48*u*v + 288*v^2 := by
      have h := mul_pos_of_neg_of_neg (by decide : (-48:ℤ) < 0) hn
      nlinarith [mul_pos h p.hv, sq_nonneg v, sq_nonneg u]
    rcases hd with rfl | rfl <;> nlinarith [sq_nonneg w]

theorem Pt.classify (p : Pt A B u v) (hg : Good A B) :
    IsSquare u ∨ ∃ r : ℤ, u = 2*r^2 := by
  obtain ⟨d,r,w,hsf,hdb,hu,hf⟩ := p.split
  have hd : d ∣ (6 : ℤ) := hsf.isRadical 5 _ (hdb.trans (by
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide))
  have h3 := p.noThree hg hd hu hf
  have hd2 : d ∣ (2:ℤ) := by
    apply (show IsCoprime d 3 by
      rw [isCoprime_comm, Int.isCoprime_iff_nat_coprime]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => h3 (Int.natCast_dvd.mpr h))).dvd_of_dvd_mul_left
    exact hd
  have he : d = 1 ∨ d = 2 ∨ d = -1 ∨ d = -2 := by
    have hh := Int.le_of_dvd (by decide : (0:ℤ)<2) hd2
    have hh' := Int.le_of_dvd (by decide : (0:ℤ)<2) (neg_dvd.mpr hd2)
    omega
  rcases he with rfl | rfl | h
  · exact Or.inl ((isSquare_iff_exists_sq _).mpr ⟨r, by simpa using hu⟩)
  · exact Or.inr ⟨r,hu⟩
  · exact (p.noNegative hg h hu hf).elim

theorem Pt.pos (p : Pt A B u v) (hg : Good A B) : 0 < u := by
  have h0 := p.hu
  apply lt_of_le_of_ne _ h0.symm
  rcases p.classify hg with hs | ⟨r,hr⟩
  · obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
    nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg r]

end FctCube8.C1Descent

end Bundled_C1Class

/- C1Next -/
section Bundled_C1Next

namespace FctCube8.C1Descent

variable {A B u v : ℤ}

theorem Pt.tail (p : Pt A B u v) (hu : IsSquare u) : ∃ w : ℤ, F A B u v = w^2 := by
  apply (isSquare_iff_exists_sq _).mp
  apply IsSquare.of_mul_right (mul_ne_zero p.hu p.hv.ne') _ (hu.mul p.den)
  rw [mul_comm]
  exact p.hs

theorem scaled (A B u v k : ℤ) :
    (u*k)*(v*k)*F A B (u*k) (v*k) = (u*v*F A B u v)*(k^2)^2 := by
  unfold F
  ring

theorem reduce (hv : 0 < v) (hu : u ≠ 0) (hs : IsSquare (u*v*F A B u v)) :
    ∃ s t : ℤ, Pt A B s t ∧ t ∣ v ∧ s*v=u*t := by
  let r := (u:ℚ) / v
  have ht : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have hst : IsCoprime r.num (r.den:ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using r.reduced
  have he : r.num*v = u*(r.den:ℤ) := by
    have h := (div_eq_div_iff (show (r.den : ℚ) ≠ 0 by positivity)
      (show (v : ℚ) ≠ 0 by positivity)).mp r.num_div_den
    exact_mod_cast h
  have hd : (r.den:ℤ) ∣ v := hst.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  refine ⟨r.num,r.den,⟨ht,?_,hst,?_⟩,hd,he⟩
  · intro hz
    rw [hz,zero_mul] at he
    exact (mul_ne_zero hu ht.ne') he.symm
  · apply IsSquare.of_mul_right (show (v^2)^2 ≠ 0 by positivity) _ (IsSquare.sq _)
    rw [← scaled, he, mul_comm (r.den:ℤ) v, scaled]
    exact hs.mul (IsSquare.sq _)

theorem Good.notSq (hg : Good A B) : ¬ IsSquare B := by
  intro h
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp (h.map (Int.castRingHom (ZMod 5)))
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (show ∀ z : ZMod 5, (72:ZMod 5) ≠ z^2 by decide +kernel) w (by simpa using hw)
  · exact (show ∀ z : ZMod 5, (288:ZMod 5) ≠ z^2 by decide +kernel) w (by simpa using hw)

theorem choosePair {a b : ℤ} (hg : Good A B) (hv : 0 < v)
    (hab : a*b = B*v^2)
    (ha : IsSquare (a*v*F A B a v))
    (hb : IsSquare (b*v*F A B b v)) :
    ∃ s t : ℤ, Pt A B s t ∧ IsSquare s ∧ t ∣ v ∧ (s*v=a*t ∨ s*v=b*t) := by
  have hB : B ≠ 0 := by rcases hg with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have hn : a*b ≠ 0 := hab ▸ (mul_ne_zero hB (pow_ne_zero _ hv.ne'))
  obtain ⟨s,t,p,hdt,hst⟩ := reduce hv (left_ne_zero_of_mul hn) ha
  obtain ⟨x,y,q,hdy,hxy⟩ := reduce hv (right_ne_zero_of_mul hn) hb
  rcases p.classify hg with h | ⟨r,hr⟩
  · exact ⟨s,t,p,h,hdt,Or.inl hst⟩
  rcases q.classify hg with h | ⟨w,hw⟩
  · exact ⟨x,y,q,h,hdy,Or.inr hxy⟩
  exfalso
  apply hg.notSq
  apply IsSquare.of_mul_right (mul_ne_zero p.hv.ne' q.hv.ne') _ (p.den.mul q.den)
  have he : B*(t*y) = s*x := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hv.ne')
    calc
      B*(t*y)*v^2 = a*t*(b*y) := by rw [show B*(t*y)*v^2 = B*v^2*(t*y) by ring, ← hab]; ring
      _ = s*x*v^2 := by rw [← hst, ← hxy]; ring
  rw [he, hr, hw]
  exact (isSquare_iff_exists_sq _).mpr ⟨2*r*w, by ring⟩

theorem up (p : Pt 24 72 u v) (hu : IsSquare u) :
    ∃ s t : ℤ, Pt (-48) 288 s t ∧ IsSquare s ∧ t ∣ v ∧
      v*(s^2 - 48*s*t + 288*t^2) = 4*u*s*t := by
  obtain ⟨w, hw⟩ := p.tail hu
  unfold F at hw
  let a := 2*u + 24*v + 2*w
  let b := 2*u + 24*v - 2*w
  have hab : a*b = 288*v^2 := by dsimp [a,b]; linear_combination 4*hw
  have ha : F (-48) 288 a v = 4*u*a := by unfold F a; linear_combination -4*hw
  have hb : F (-48) 288 b v = 4*u*b := by unfold F b; linear_combination -4*hw
  have square (x : ℤ) (hx : F (-48) 288 x v = 4*u*x) : IsSquare (x*v*F (-48) 288 x v) := by
    rw [hx, show x*v*(4*u*x) = (u*v)*(2*x)^2 by ring]
    exact (hu.mul p.den).mul (IsSquare.sq _)
  obtain ⟨s,t,q,hs,ht,he⟩ := choosePair (Or.inr ⟨rfl,rfl⟩ : Good (-48) 288) p.hv hab (square a ha) (square b hb)
  refine ⟨s,t,q,hs,ht,?_⟩
  have aux (x : ℤ) (hx : F (-48) 288 x v = 4*u*x) (hh : s*v=x*t) :
      v*(s^2-48*s*t+288*t^2) = 4*u*s*t := by
    unfold F at hx
    apply mul_left_cancel₀ p.hv.ne'
    linear_combination t^2*hx + (s*v+x*t-48*v*t-4*u*t)*hh
  rcases he with h | h
  · exact aux a ha h
  · exact aux b hb h

theorem down (p : Pt (-48) 288 u v) (hu : IsSquare u) :
    36*v < u ∧ ∃ s t : ℤ, Pt 24 72 s t ∧ IsSquare s ∧ t ∣ v := by
  obtain ⟨w, hw⟩ := p.tail hu
  unfold F at hw
  have he : (2:ℤ) ∣ u+w := by
    apply Int.Prime.dvd_pow' Nat.prime_two (k := 2)
    exact ⟨u^2+u*w-24*u*v+144*v^2,by linear_combination -hw⟩
  obtain ⟨a,ha⟩ := he
  let x := a-12*v
  let y := u-a-12*v
  have hsum : x+y=u-24*v := by unfold x y; ring
  have hxy : x*y=72*v^2 := by
    unfold x y
    have hw' : w=2*a-u := by omega
    rw [hw'] at hw
    nlinarith only [hw]
  have sq (s t : ℤ) (hs : s+t=u-24*v) (ht : s*t=72*v^2) :
      IsSquare (s*v*F 24 72 s v) := by
    have hF : F 24 72 s v = s*u := by unfold F; linear_combination s*hs - ht
    rw [hF, show s*v*(s*u)=(u*v)*s^2 by ring]
    exact (hu.mul p.den).mul (IsSquare.sq _)
  obtain ⟨s,t,q,hs,ht,hst⟩ := choosePair (Or.inl ⟨rfl,rfl⟩ : Good 24 72) p.hv hxy
    (sq x y hsum hxy) (sq y x (by rw [add_comm,hsum]) (by rw [mul_comm,hxy]))
  refine ⟨?_, s,t,q,hs,ht⟩
  have hpos := mul_pos (q.pos (Or.inl ⟨rfl,rfl⟩)) p.hv
  have hp : 0 < x+y := by
    have hxy' : 0 < x*y := hxy ▸ (by have := p.hv; positivity : (0:ℤ) < 72*v^2)
    rcases hst with h | h
    · rw [h] at hpos
      have hx := pos_of_mul_pos_left hpos q.hv.le
      exact add_pos hx (pos_of_mul_pos_right hxy' hx.le)
    · rw [h] at hpos
      have hy := pos_of_mul_pos_left hpos q.hv.le
      exact add_pos (pos_of_mul_pos_left hxy' hy.le) hy
  by_contra! hn
  have h12 : x+y ≤ 12*v := by omega
  have h2 := mul_self_le_mul_self hp.le h12
  nlinarith only [h2, hxy, sq_nonneg (x-y), sq_pos_of_pos p.hv]

end FctCube8.C1Descent

end Bundled_C1Next

/- E216Class -/
section Bundled_E216Class

namespace FctCube8.E216
open FctCube8.C1Descent

def Pair (A B : ℤ) : Prop := (A = -18 ∧ B = 108) ∨ (A = 36 ∧ B = -108)

def H (A d c : ℤ) (r k : ZMod 64) : ZMod 64 :=
  d*r^4 + A*r^2*k^2 + c*k^4

def bad (x : ZMod 64) : Prop :=
  x.val % 4=2 ∨ x.val % 4=3 ∨ x.val % 16=8 ∨ x.val % 16=12 ∨ x.val=48

instance (x : ZMod 64) : Decidable (bad x) := by unfold bad; infer_instance

theorem bad_sq (y : ZMod 64) : ¬bad (y^2) := by
  exact (show ∀ z : ZMod 64, ¬bad (z^2) by decide +kernel) y

def obstruction (A d c : ℤ) : Prop :=
  ∀ x : ZMod 64, bad (H A d c x 1) ∧ bad (H A d c 1 x)

theorem exclude {A d c r k w : ℤ}
    (cop : IsCoprime r k) (hobs : obstruction A d c)
    (he : w^2 = d*r^4 + A*r^2*k^2 + c*k^4) : False := by
  have hc := congrArg (Int.cast : ℤ → ZMod 64) he
  push_cast at hc
  change (w:ZMod 64)^2 = H A d c r k at hc
  have rescale (z : ZMod 64) : ¬bad (H A d c ((r:ZMod 64)*z) ((k:ZMod 64)*z)) := by
    rw [show H A d c ((r:ZMod 64)*z) ((k:ZMod 64)*z) = H A d c r k*z^4 by unfold H; ring,← hc]
    rw [show (w:ZMod 64)^2*z^4 = (w*z^2)^2 by ring]
    exact bad_sq _
  rcases Bruin03.unit_or_unit 2 6 Nat.prime_two cop with h|h
  · change IsUnit (r:ZMod 64) at h
    obtain ⟨a,ha⟩ := h.exists_right_inv
    have hno := rescale a
    rw [ha] at hno
    exact hno (hobs _).2
  · change IsUnit (k:ZMod 64) at h
    obtain ⟨a,ha⟩ := h.exists_right_inv
    have hno := rescale a
    rw [ha] at hno
    exact hno (hobs _).1

theorem list6 {d : ℤ} (h : d ∣ 6) (hn : d ≠ 0) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = -1 ∨ d = -2 ∨ d = -3 ∨ d = -6 := by
  have hm := Int.le_of_dvd (by decide : (0:ℤ)<6) h
  have hm' := Int.le_of_dvd (by decide : (0:ℤ)<6) (neg_dvd.mpr h)
  have h4 : d ≠ 4 := fun e => (by decide : ¬(4:ℤ) ∣ 6) (e ▸ h)
  have hn4 : d ≠ -4 := fun e => (by decide : ¬(-4:ℤ) ∣ 6) (e ▸ h)
  have h5 : d ≠ 5 := fun e => (by decide : ¬(5:ℤ) ∣ 6) (e ▸ h)
  have hn5 : d ≠ -5 := fun e => (by decide : ¬(-5:ℤ) ∣ 6) (e ▸ h)
  omega

variable {A B u v : ℤ}

set_option maxHeartbeats 1900000 in
theorem classes (p : Pt A B u v) (hg : Pair A B) :
    IsSquare u ∨ ∃ r : ℤ, u = (B/36)*r^2 := by
  obtain ⟨d,r,w,hsf,hdb,hu,hf⟩ := p.split
  obtain ⟨k,hk⟩ := (isSquare_iff_exists_sq _).mp p.den
  have hr : r ∣ u := ⟨d*r,by rw [hu];ring⟩
  have hkv : k ∣ v := ⟨k,by rw [hk,sq]⟩
  have cp := (p.cp.of_isCoprime_of_dvd_left hr).of_isCoprime_of_dvd_right hkv
  have hd : d ∣ (6:ℤ) := hsf.isRadical 3 _ (hdb.trans (by
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide))
  have aux (c : ℤ) (hc : B = d*c) (hbad : obstruction A d c) : False := by
    apply exclude (w := w) cp hbad
    apply mul_left_cancel₀ hsf.ne_zero
    rw [← hf]
    unfold F
    rw [hu, hk, hc]
    ring
  have hd1 := list6 hd hsf.ne_zero
  rcases hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hp : 0 < F (-18) 108 u v := by
      unfold F
      nlinarith [sq_nonneg (u-9*v), sq_pos_of_pos p.hv]
    have hdpos : 0 < d := pos_of_mul_pos_left (hf ▸ hp) (sq_nonneg _)
    rcases hd1 with rfl | rfl | rfl | rfl | hh
    · exact Or.inl ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using hu⟩)
    · exact (aux 54 (by decide) (by unfold obstruction; decide +kernel)).elim
    · exact Or.inr ⟨r,hu⟩
    · exact (aux 18 (by decide) (by unfold obstruction; decide +kernel)).elim
    · omega
  · rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using hu⟩)
    · exact (aux (-54) (by decide) (by unfold obstruction; decide +kernel)).elim
    · exact (aux (-36) (by decide) (by unfold obstruction; decide +kernel)).elim
    · exact (aux (-18) (by decide) (by unfold obstruction; decide +kernel)).elim
    · exact (aux 108 (by decide) (by unfold obstruction; decide +kernel)).elim
    · exact (aux 54 (by decide) (by unfold obstruction; decide +kernel)).elim
    · exact Or.inr ⟨r,hu⟩
    · exact (aux 18 (by decide) (by unfold obstruction; decide +kernel)).elim

theorem pos (p : Pt (-18) 108 u v) : 0 < u := by
  apply lt_of_le_of_ne _ p.hu.symm
  rcases classes p (Or.inl ⟨rfl,rfl⟩) with hs | ⟨r,hr⟩
  · obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
    rw [hr]
    exact sq_nonneg _
  · change u = 3*r^2 at hr
    rw [hr]
    positivity

end FctCube8.E216

end Bundled_E216Class

/- E216Next -/
section Bundled_E216Next

namespace FctCube8.E216
open FctCube8.C1Descent

variable {A B u v : ℤ}

theorem Pair.notSq (hg : Pair A B) : ¬ IsSquare B := by
  intro h
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp (h.map (Int.castRingHom (ZMod 5)))
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (show ∀ z : ZMod 5, (108:ZMod 5) ≠ z^2 by decide +kernel) w (by simpa using hw)
  · exact (show ∀ z : ZMod 5, (-108:ZMod 5) ≠ z^2 by decide +kernel) w (by simpa using hw)

theorem choose216 {a b : ℤ} (hg : Pair A B) (hv : 0 < v)
    (hab : a*b = B*v^2)
    (ha : IsSquare (a*v*F A B a v))
    (hb : IsSquare (b*v*F A B b v)) :
    ∃ s t : ℤ, Pt A B s t ∧ IsSquare s ∧ t ∣ v ∧ (s*v=a*t ∨ s*v=b*t) := by
  have hB : B ≠ 0 := by rcases hg with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have hn : a*b ≠ 0 := hab ▸ (mul_ne_zero hB (pow_ne_zero _ hv.ne'))
  obtain ⟨s,t,p,hdt,hst⟩ := reduce hv (left_ne_zero_of_mul hn) ha
  obtain ⟨x,y,q,hdy,hxy⟩ := reduce hv (right_ne_zero_of_mul hn) hb
  rcases classes p hg with h | ⟨r,hr⟩
  · exact ⟨s,t,p,h,hdt,Or.inl hst⟩
  rcases classes q hg with h | ⟨w,hw⟩
  · exact ⟨x,y,q,h,hdy,Or.inr hxy⟩
  exfalso
  apply hg.notSq
  apply IsSquare.of_mul_right (mul_ne_zero p.hv.ne' q.hv.ne') _ (p.den.mul q.den)
  have he : B*(t*y) = s*x := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hv.ne')
    calc
      B*(t*y)*v^2 = a*t*(b*y) := by rw [show B*(t*y)*v^2 = B*v^2*(t*y) by ring, ← hab]; ring
      _ = s*x*v^2 := by rw [← hst, ← hxy]; ring
  rw [he, hr, hw]
  exact (isSquare_iff_exists_sq _).mpr ⟨(B/36)*r*w, by ring⟩

theorem up216 (p : Pt (-18) 108 u v) (hu : IsSquare u) :
    ∃ s t : ℤ, Pt 36 (-108) s t ∧ IsSquare s ∧ t ∣ v ∧
      v*(s^2 + 36*s*t - 108*t^2) = 4*u*s*t := by
  obtain ⟨w, hw⟩ := p.tail hu
  unfold F at hw
  let a := 2*u - 18*v + 2*w
  let b := 2*u - 18*v - 2*w
  have hab : a*b = -108*v^2 := by dsimp [a,b]; linear_combination 4*hw
  have ha : F 36 (-108) a v = 4*u*a := by unfold F a; linear_combination -4*hw
  have hb : F 36 (-108) b v = 4*u*b := by unfold F b; linear_combination -4*hw
  have square (x : ℤ) (hx : F 36 (-108) x v = 4*u*x) : IsSquare (x*v*F 36 (-108) x v) := by
    rw [hx, show x*v*(4*u*x) = (u*v)*(2*x)^2 by ring]
    exact (hu.mul p.den).mul (IsSquare.sq _)
  obtain ⟨s,t,q,hs,ht,he⟩ := choose216 (Or.inr ⟨rfl,rfl⟩ : Pair 36 (-108)) p.hv hab (square a ha) (square b hb)
  refine ⟨s,t,q,hs,ht,?_⟩
  have aux (x : ℤ) (hx : F 36 (-108) x v = 4*u*x) (hh : s*v=x*t) :
      v*(s^2+36*s*t-108*t^2) = 4*u*s*t := by
    unfold F at hx
    apply mul_left_cancel₀ p.hv.ne'
    linear_combination t^2*hx + (s*v+x*t+36*v*t-4*u*t)*hh
  rcases he with h | h
  · exact aux a ha h
  · exact aux b hb h

theorem down216 (p : Pt 36 (-108) u v) (hu : IsSquare u) :
    ∃ s t : ℤ, Pt (-18) 108 s t ∧ IsSquare s ∧ t ∣ v := by
  obtain ⟨w, hw⟩ := p.tail hu
  unfold F at hw
  have he : (2:ℤ) ∣ u+w := by
    apply Int.Prime.dvd_pow' Nat.prime_two (k := 2)
    exact ⟨u^2+u*w+18*u*v-54*v^2,by linear_combination -hw⟩
  obtain ⟨a,ha⟩ := he
  let x := a+9*v
  let y := u-a+9*v
  have hsum : x+y=u+18*v := by unfold x y; ring
  have hxy : x*y=108*v^2 := by
    unfold x y
    have hw' : w=2*a-u := by omega
    rw [hw'] at hw
    nlinarith only [hw]
  have sq (s t : ℤ) (hs : s+t=u+18*v) (ht : s*t=108*v^2) :
      IsSquare (s*v*F (-18) 108 s v) := by
    have hF : F (-18) 108 s v = s*u := by unfold F; linear_combination s*hs - ht
    rw [hF, show s*v*(s*u)=(u*v)*s^2 by ring]
    exact (hu.mul p.den).mul (IsSquare.sq _)
  obtain ⟨s,t,q,hs,ht,hst⟩ := choose216 (Or.inl ⟨rfl,rfl⟩ : Pair (-18) 108) p.hv hxy
    (sq x y hsum hxy) (sq y x (by rw [add_comm,hsum]) (by rw [mul_comm,hxy]))
  exact ⟨s,t,q,hs,ht⟩

theorem strict216 {s t : ℤ} (p : Pt (-18) 108 u v) (q : Pt 36 (-108) s t)
    (hs : IsSquare s) (ht : t ∣ v)
    (he : v*(s^2 + 36*s*t - 108*t^2) = 4*u*s*t) : t < v := by
  apply lt_of_le_of_ne (Int.le_of_dvd p.hv ht)
  intro heq
  subst t
  have h : s^2 + 36*s*v - 108*v^2 = 4*u*s := by
    apply mul_left_cancel₀ p.hv.ne'
    rw [he]; ring
  have hd2 : (2:ℤ) ∣ s := by
    apply Int.Prime.dvd_pow' Nat.prime_two (k := 2)
    exact ⟨2*u*s-18*s*v+54*v^2, by linear_combination h⟩
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨a,ha⟩ := Int.Prime.dvd_pow' Nat.prime_two (show (2:ℤ) ∣ r^2 by rw [←hr];exact hd2)
  have h4 : s=4*a^2 := by rw [hr,ha];ring
  rw [h4] at h
  have hdv : (2:ℤ) ∣ v := by
    apply Int.Prime.dvd_pow' Nat.prime_two (k := 2)
    have hx : 27*v^2 = 4*a^4+36*a^2*v-4*u*a^2 := by nlinarith only [h]
    rw [mul_assoc 36, mul_assoc 4 u] at hx
    omega
  have hu' := Int.isUnit_iff.mp (q.cp.isUnit_of_dvd' hd2 hdv)
  omega

theorem no_sq216 (u v : ℤ) (p : Pt (-18) 108 u v) (hu : IsSquare u) : False := by
  obtain ⟨s,t,q,hs,ht,he⟩ := up216 p hu
  obtain ⟨a,b,r,ha,hb⟩ := down216 q hs
  have hlt := strict216 p q hs ht he
  exact no_sq216 a b r ha
termination_by v.natAbs
decreasing_by
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt r.hv.le
    (lt_of_le_of_lt (Int.le_of_dvd q.hv hb) hlt)

theorem no_point216 (p : Pt (-18) 108 u v) : False := by
  rcases classes p (Or.inl ⟨rfl,rfl⟩) with hs | ⟨r,hr⟩
  · exact no_sq216 u v p hs
  change u=3*r^2 at hr
  have h := pos p
  have hv := p.hv
  have hflip : IsSquare ((108*v)*u*F (-18) 108 (108*v) u) := by
    rw [show (108*v)*u*F (-18) 108 (108*v) u = u*v*F (-18) 108 u v * (108:ℤ)^2 by unfold F; ring]
    exact p.hs.mul (IsSquare.sq _)
  obtain ⟨s,t,q,_,he⟩ := reduce h (by positivity) hflip
  apply no_sq216 s t q
  have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr; norm_num at hr; omega
  apply IsSquare.of_mul_right (pow_ne_zero 2 hr0) _ (IsSquare.sq _)
  have he' : s*r^2 = 6^2*(v*t) := by rw [hr] at he; nlinarith only [he]
  rw [he']
  exact (IsSquare.sq _).mul (p.den.mul q.den)

theorem affine216 (q : ℚ) (hq : q ≠ 0) : ¬ IsSquare (q*(q^2-18*q+108)) := by
  intro hs
  have hv : 0 < (q.den:ℤ) := by exact_mod_cast q.den_pos
  have hcp : IsCoprime q.num (q.den:ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using q.reduced
  have hn : q.num ≠ 0 := by
    intro hz
    apply hq
    rw [← q.num_div_den, hz]
    simp
  apply no_point216 (u := q.num) (v := q.den)
  refine ⟨hv,hn,hcp,?_⟩
  apply Rat.isSquare_intCast_iff.mp
  unfold F
  push_cast
  rw [← Rat.mul_den_eq_num]
  convert hs.mul (IsSquare.sq ((q.den:ℚ)^2)) using 1
  ring

theorem only216 (X Y : ℚ) (he : Y^2 = X^3+216) : X = -6 ∧ Y = 0 := by
  have hx : X+6=0 := by
    by_contra hn
    apply affine216 (X+6) hn
    exact (isSquare_iff_exists_sq _).mpr ⟨Y, by rw [he]; ring⟩
  have he' : X = -6 := by linarith
  rw [he'] at he
  exact ⟨he', by nlinarith⟩

theorem cubic216 (a b w : ℤ) (hw : w ≠ 0)
    (he : 2*w^3=3*a^2*b-2*b^3) : a = 0 := by
  have hb : b ≠ 0 := by
    intro h
    rw [h] at he
    apply hw
    apply eq_zero_of_pow_eq_zero (n := 3)
    nlinarith
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have he' : 2*(w:ℚ)^3=3*(a:ℚ)^2*b-2*(b:ℚ)^3 := by exact_mod_cast he
  have h := only216 (6*w/b) (18*a/b) (by field_simp; linear_combination -108 * he')
  have hh := (div_eq_zero_iff.mp h.2).resolve_right hb'
  exact_mod_cast (mul_eq_zero.mp hh).resolve_left (by norm_num : (18:ℚ) ≠ 0)

end FctCube8.E216

end Bundled_E216Next

/- C5Factor -/
section Bundled_C5Factor

namespace FctCube8.C5

variable {s t A B : ℤ}

theorem halves (hc : IsCoprime s t) (ho : IsCoprime s 2)
    (h3 : ¬(3:ℤ) ∣ s-t) {y : ℤ}
    (h : s^6+40*s^3*t^3-32*t^6=y^2) :
    ∃ A B : ℤ, A+B=s^3+20*t^3 ∧ A*B=108*t^6 ∧ IsCoprime A B := by
  have hc2 : IsCoprime (s^3+20*t^3) 2 := by
    rw [show s^3+20*t^3 = s^3+2*(10*t^3) by ring]
    exact ho.pow_left.add_mul_left_left _
  have hc3 : IsCoprime (s^3+20*t^3) 3 := by
    rw [isCoprime_comm]
    apply (show Prime (3:ℤ) from Nat.prime_iff_prime_int.mp Nat.prime_three).coprime_iff_not_dvd.mpr
    intro hd
    have hd' : (3:ℤ) ∣ (s-t)^3 := by
      rw [show (s-t)^3=s^3+20*t^3+3*(-s^2*t+s*t^2-7*t^3) by ring]
      exact dvd_add hd (dvd_mul_right _ _)
    exact h3 (Int.Prime.dvd_pow' Nat.prime_three hd')
  have hct : IsCoprime (s^3+20*t^3) t := by
    rw [show s^3+20*t^3 = s^3+t*(20*t^2) by ring]
    exact hc.pow_left.add_mul_left_left _
  have hcp : IsCoprime (s^3+20*t^3) (108*t^6) := by
    rw [show (108:ℤ)=2^2*3^3 by decide]
    exact (hc2.pow_right.mul_right hc3.pow_right).mul_right hct.pow_right
  let q := s^3 + 20*t^3
  have he : q^2-y^2 = 432*t^6 := by dsimp [q]; linear_combination h
  have h2 : (2:ℤ) ∣ q+y := by
    apply Int.Prime.dvd_pow' Nat.prime_two (k:=2)
    exact ⟨q^2+q*y-216*t^6,by linear_combination -he⟩
  obtain ⟨A,hA⟩ := h2
  let B := q-A
  have hab : A+B=q := by unfold B;ring
  have hp : A*B=108*t^6 := by
    have hyy : y=2*A-q := by omega
    rw [hyy] at he
    unfold B
    nlinarith only [he]
  refine ⟨A,B,hab,hp,?_⟩
  change IsCoprime q _ at hcp
  rw [← hp,←hab] at hcp
  have hAB := hcp.of_mul_right_right
  simpa using hAB.add_mul_left_left (-1)

theorem sixth {a b : ℤ} (ha : 0 < a) (hc : IsCoprime a b) (h : a*b=t^6) :
    ∃ m : ℤ, a=m^6 := by
  obtain ⟨m,hm⟩ := exists_associated_pow_of_mul_eq_pow' hc h
  rcases Int.associated_iff.mp hm with he | he
  · exact ⟨m,he.symm⟩
  · have hn : 0 ≤ m^6 := by positivity
    omega

theorem separate {d e : ℤ} (hp : A*B=108*t^6) (hcp : IsCoprime A B)
    (ha : 0 < A) (hb : 0 < B) (hd : 0 < d) (he : 0 < e)
    (hde : d*e=108) (hA : d ∣ A) (hB : e ∣ B) :
    ∃ m n : ℤ, A=d*m^6 ∧ B=e*n^6 ∧ t^3=m^3*n^3 := by
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  have hcp' := hcp.of_mul_left_right.of_mul_right_right
  have h : a*b=t^6 := by
    apply mul_left_cancel₀ (show d*e ≠ 0 by positivity)
    rw [show d*e*(a*b) = d*a*(e*b) by ring,hp,hde]
  obtain ⟨m,hm⟩ := sixth (pos_of_mul_pos_right ha hd.le) hcp' h
  obtain ⟨n,hn⟩ := sixth (pos_of_mul_pos_right hb he.le) hcp'.symm (by rw [mul_comm]; exact h)
  rw [hm,hn] at h
  have heq : (t^3)^2=(m^3*n^3)^2 := by rw [show (t^3)^2=t^6 by ring, ← h]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hx|hx
  · exact ⟨m,n,by rw [hm],by rw [hn],hx⟩
  · exact ⟨-m,n,by rw [hm];ring,by rw [hn],by rw [hx];ring⟩

theorem allocate {p : ℤ} (hp : Prime p) (k : ℕ) (h : p^k ∣ A*B)
    (hcp : IsCoprime A B) : p^k ∣ A ∨ p^k ∣ B := by
  by_cases ha : p ∣ A
  · exact Or.inl ((hcp.of_isCoprime_of_dvd_left ha).pow_left.dvd_of_dvd_mul_right h)
  · exact Or.inr ((hp.coprime_iff_not_dvd.mpr ha).pow_left.dvd_of_dvd_mul_left h)

theorem norm_case (hcp : IsCoprime A B) (hp : A*B=108*t^6)
    (ha : 0 < A) (hb : 0 < B) (h : A+B=s^3+20*t^3)
    (hB : 108 ∣ B) :
    ∃ m n : ℤ, IsCoprime m n ∧ IsCoprime m 2 ∧ t^3=m^3*n^3 ∧
      s^3=(m^3-10*n^3)^2+2*(2*n^3)^2 := by
  obtain ⟨m,n,hA,hB',ht⟩ := separate hp hcp ha hb
    (by decide : (0:ℤ)<1) (by decide : (0:ℤ)<108) (by decide) (one_dvd _) hB
  have hm : m ∣ A := by rw [hA,one_mul];exact dvd_pow_self _ (by decide)
  have hn : n ∣ B := by rw [hB'];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have h2 : (2:ℤ) ∣ B := dvd_trans (by decide : (2:ℤ) ∣ 108) hB
  have hmc := hcp.of_isCoprime_of_dvd_left hm
  refine ⟨m,n,hmc.of_isCoprime_of_dvd_right hn,hmc.of_isCoprime_of_dvd_right h2,ht,?_⟩
  rw [hA,hB',ht] at h
  linear_combination -h

theorem other_case (hcp : IsCoprime A B) (hp : A*B=108*t^6)
    (ha : 0 < A) (hb : 0 < B) (h : A+B=s^3+20*t^3)
    (hA : 4 ∣ A) (hB : 27 ∣ B) : False := by
  obtain ⟨m,n,hA',hB',ht⟩ := separate hp hcp ha hb
    (by decide : (0:ℤ)<4) (by decide : (0:ℤ)<27) (by decide) hA hB
  have hm : ¬(3:ℤ) ∣ m := by
    intro hd
    have hdA : (3:ℤ) ∣ A := by rw [hA'];exact dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _
    have hdB : (3:ℤ) ∣ B := dvd_trans (by decide : (3:ℤ) ∣ 27) hB
    have hh := Int.isUnit_iff.mp (hcp.isUnit_of_dvd' hdA hdB)
    omega
  have hm' : (m:ZMod 9).val % 3 ≠ 0 := by
    have hh := ZMod.val_intCast (n := 9) m
    change _ = m % (9:ℤ) at hh
    omega
  rw [hA',hB',ht] at h
  have he := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at he
  have hh : ∀ a b c : ZMod 9, a.val % 3 ≠ 0 →
      4*a^6+27*b^6 ≠ c^3+20*(a^3*b^3) := by decide +kernel
  exact hh _ _ _ hm' he

theorem positive_case (hcp : IsCoprime A B) (hp : A*B=108*t^6)
    (ha : 0 < A) (hb : 0 < B) (h : A+B=s^3+20*t^3) :
    ∃ m n : ℤ, IsCoprime m n ∧ IsCoprime m 2 ∧ t^3=m^3*n^3 ∧
      s^3=(m^3-10*n^3)^2+2*(2*n^3)^2 := by
  have h4 : (4:ℤ) ∣ A ∨ (4:ℤ) ∣ B := allocate (Nat.prime_iff_prime_int.mp Nat.prime_two) 2
    (by rw [hp];exact dvd_mul_of_dvd_left (by decide) _) hcp
  have h27 : (27:ℤ) ∣ A ∨ (27:ℤ) ∣ B := allocate (Nat.prime_iff_prime_int.mp Nat.prime_three) 3
    (by rw [hp];exact dvd_mul_of_dvd_left (by decide) _) hcp
  have h427 : IsCoprime (4:ℤ) 27 := by rw [Int.isCoprime_iff_gcd_eq_one];decide
  rcases h4 with hx|hx <;> rcases h27 with hy|hy
  · exact norm_case hcp.symm (by rw [mul_comm,hp]) hb ha (by rw [add_comm,h]) (h427.mul_dvd hx hy)
  · exact (other_case hcp hp ha hb h hx hy).elim
  · exact (other_case hcp.symm (by rw [mul_comm,hp]) hb ha (by rw [add_comm,h]) hx hy).elim
  · exact norm_case hcp hp ha hb h (h427.mul_dvd hx hy)

end FctCube8.C5

end Bundled_C5Factor

/- FctMinusTwo -/
section Bundled_FctMinusTwo

namespace FctCube8.Cert
namespace MinusTwo

abbrev D := Zsqrtd (-2)
open Zsqrtd

private theorem approx {m : ℤ} (hm : 0 < m) (a : ℤ) :
    4*(a - m*((a + m/2)/m))^2 ≤ m^2 := by
  have h := Int.emod_nonneg (a+m/2) hm.ne'
  have h' := Int.emod_lt_of_pos (a+m/2) hm
  rw [Int.emod_def] at h h'
  let u := a-m*((a+m/2)/m)
  have hl : 0 ≤ m-2*u := by dsimp [u]; omega
  have hr : 0 ≤ m+2*u := by dsimp [u]; omega
  change 4*u^2 ≤ m^2
  linarith only [mul_nonneg hl hr]

private def quot (x y : D) : D :=
  ⟨((x*star y).re+y.norm/2)/y.norm, ((x*star y).im+y.norm/2)/y.norm⟩

private theorem pos {y : D} (hy : y ≠ 0) : 0 < y.norm :=
  lt_of_le_of_ne (norm_nonneg (by decide) _) (Ne.symm (mt (norm_eq_zero_iff (by decide) y).mp hy))

private theorem lt_norm (x y : D) (hy : y ≠ 0) : (x - y*quot x y).norm < y.norm := by
  have hp := pos hy
  have h : ((x - y*quot x y)*star y).norm < y.norm^2 := by
    rw [show (x - y*quot x y)*star y = x*star y-(y.norm:D)*quot x y by
          rw [norm_eq_mul_conj]; ring]
    rw [norm_def,re_sub,im_sub,re_mul (y.norm:D) _,im_mul (y.norm:D) _,re_intCast,im_intCast]
    simp only [quot, mul_zero, zero_mul, add_zero]
    linarith only [approx hp (x*star y).re,approx hp (x*star y).im,pow_pos hp 2]
  rw [norm_mul,norm_conj,sq] at h
  exact lt_of_mul_lt_mul_right h hp.le

private theorem lt_measure (x : D) {y : D} (hy : y ≠ 0) :
    (x-y*quot x y).norm.natAbs < y.norm.natAbs := by
  apply Int.ofNat_lt.mp
  rw [Int.natAbs_of_nonneg (norm_nonneg (by decide) _),
      Int.natAbs_of_nonneg (norm_nonneg (by decide) _)]
  exact lt_norm x y hy

private theorem le_measure (x : D) {y : D} (hy : y ≠ 0) :
    x.norm.natAbs ≤ (x*y).norm.natAbs := by
  rw [norm_mul,Int.natAbs_mul]
  have hp := pos hy
  exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)

local instance : EuclideanDomain D :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := quot
    remainder := fun x y => x-y*quot x y
    quotient_zero := by intro x; ext <;> simp [quot]
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := lt_measure
    mul_left_not_lt := fun a _ hb => not_lt_of_ge (le_measure a hb) }

private theorem unit_sign (e : Dˣ) : (e:D) = 1 ∨ (e:D) = -1 := by
  let z : D := e
  have hn : z.norm = 1 := (norm_eq_one_iff' (by decide) z).mpr e.isUnit
  rw [norm_def] at hn
  have hn' : z.re^2 + 2*z.im^2 = 1 := by linarith only [hn]
  have hi : z.im = 0 := by
    by_contra h
    have h1 := sq_pos_of_ne_zero h
    have h2 := sq_nonneg z.re
    omega
  have hr : z.re^2 = 1 := by simpa [hi] using hn'
  change z = 1 ∨ z = -1
  rcases sq_eq_one_iff.mp hr with h|h
  · exact Or.inl (by ext <;> simp [h,hi])
  · exact Or.inr (by ext <;> simp [h,hi])

private theorem primitive {X Y : ℤ} (hc : IsCoprime X Y) (ho : Odd X) :
    IsCoprime (⟨X,Y⟩ : D) (star (⟨X,Y⟩ : D)) := by
  let p : D := ⟨X,Y⟩
  let q : D := star p
  obtain ⟨u,v,huv⟩ := hc
  let A : D := ⟨2*u,-v⟩
  let B : D := ⟨2*u,v⟩
  have h4 : A*p+B*q = ((4 : ℤ) : D) := by
    ext <;> simp [A,B,p,q] <;> linarith only [huv]
  obtain ⟨k,hk⟩ := ho
  let t := 2*k^2+2*k+Y^2
  have hpq : p*q = ((2*t+1 : ℤ) : D) := by
    rw [show p*q = p * star p from rfl, ← norm_eq_mul_conj]
    congr 1
    simp only [norm_def,p,t,hk]
    ring
  change IsCoprime p q
  refine ⟨((1-2*t : ℤ) : D)*q + ((t^2:ℤ):D)*A, ((t^2:ℤ):D)*B, ?_⟩
  calc
    _ = ((1-2*t : ℤ) : D)*(p*q) + ((t^2:ℤ):D)*(A*p+B*q) := by ring
    _ = 1 := by rw [hpq,h4]; push_cast; ring

theorem root (X Y S : ℤ) (hc : IsCoprime X Y) (ho : Odd X)
    (he : X^2+2*Y^2 = S^3) : ∃ z : D, (⟨X,Y⟩:D) = z^3 := by
  let _ := EuclideanDomain.gcdMonoid D
  let p : D := ⟨X,Y⟩
  have hg : IsUnit (GCDMonoid.gcd p (star p)) := (gcd_isUnit_iff _ _).mpr (primitive hc ho)
  have hm : p * star p = (S:D)^3 := by
    rw [←norm_eq_mul_conj, ←Int.cast_pow, ← he]
    congr 1
    simp only [p,norm_def]
    ring
  obtain ⟨d,e,hde⟩ := exists_associated_pow_of_mul_eq_pow hg hm
  change ∃ z : D, p = z^3
  rcases unit_sign e with h|h
  · exact ⟨d,by rw [←hde,h,mul_one]⟩
  · exact ⟨-d,by rw [←hde,h]; ring⟩
end MinusTwo

theorem minus_two_cube : ∀ X Y S : ℤ, IsCoprime X Y → Odd X → X^2+2*Y^2=S^3 →
    ∃ a b : ℤ, X = a^3-6*a*b^2 ∧ Y=3*a^2*b-2*b^3 := by
  intro X Y S hc ho he
  obtain ⟨z,hz⟩ := MinusTwo.root X Y S hc ho he
  have h1 := congrArg Zsqrtd.re hz
  have h2 := congrArg Zsqrtd.im hz
  simp only [show (3:ℕ) = 2+1 by rfl,pow_succ,pow_zero,one_mul,Zsqrtd.re_mul,Zsqrtd.im_mul] at h1 h2
  exact ⟨z.re,z.im,by linarith only [h1],by linarith only [h2]⟩
end FctCube8.Cert

end Bundled_FctMinusTwo

/- PrimitiveC5Descent -/
section Bundled_PrimitiveC5Descent

namespace FctCube8.C5

theorem positive_impossible {A B s t : ℤ} (hcp : IsCoprime A B) (hp : A*B=108*t^6)
    (ha : 0 < A) (hb : 0 < B) (h : A+B=s^3+20*t^3) (ht : t ≠ 0) : False := by
  obtain ⟨m,n,hmn,hm2,ht3,hs3⟩ := positive_case hcp hp ha hb h
  have hn : n ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : 3 ≠ 0),mul_zero] at ht3
    exact pow_ne_zero 3 ht ht3
  have ho : Odd (m^3-10*n^3) :=
    (Int.isCoprime_two_right.mp hm2).pow.sub_even
      ((by exact ⟨5,by norm_num⟩ : Even (10:ℤ)).mul_right _)
  have hc : IsCoprime (m^3-10*n^3) (2*n^3) := by
    apply (Int.isCoprime_two_right.mpr ho).mul_right
    rw [show m^3-10*n^3=m^3+n^3*(-10) by ring]
    exact hmn.pow_left.pow_right.add_mul_left_left _
  obtain ⟨a,b,ha',hb'⟩ := Cert.minus_two_cube _ _ s hc ho hs3.symm
  have hz := E216.cubic216 a b n hn hb'
  rw [hz] at ha'
  norm_num at ha'
  rw [ha'] at ho
  exact (by decide : ¬Odd (0:ℤ)) ho

end FctCube8.C5

namespace FctCube8.Bruin03

theorem exclude_C5 (s t : ℤ) (hcp : IsCoprime s t) (ho : IsCoprime s 2)
    (h3 : ¬(3:ℤ) ∣ s-t) (_hs : s≠0) (ht : t≠0) : ¬ IsSquare (C5.ev s t) := by
  intro hsq
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hsq
  have h : s^6+40*s^3*t^3-32*t^6=y^2 := by
    rw [← hy]
    norm_num [C5,Sextic.ev]
    ring
  obtain ⟨A,B,hsum,hp,hAB⟩ := FctCube8.C5.halves hcp ho h3 h
  have hp0 : 0 < A*B := by rw [hp]; positivity
  rcases (mul_pos_iff.mp hp0) with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact FctCube8.C5.positive_impossible hAB hp ha hb hsum ht
  · exact FctCube8.C5.positive_impossible (s := -s) (t := -t) hAB.neg_left.neg_right
      (by rw [neg_mul_neg,hp]; ring) (neg_pos.mpr ha) (neg_pos.mpr hb)
      (by linear_combination -hsum) (neg_ne_zero.mpr ht)

end FctCube8.Bruin03

end Bundled_PrimitiveC5Descent

/- Bruin03Two -/
section Bundled_Bruin03Two

namespace FctCube8.Bruin03

theorem classification_two (e7 : Primitive7) (e9 : Primitive9) : FctCube8.Class2003 :=
  classification_sharp exclude_C5 e7 e9

theorem classification_two_rational (x7 : Rational7) (x9 : Rational9) : FctCube8.Class2003 :=
  classification_primitive5 exclude_C5 x7 x9

theorem pair_two (e7 : Primitive7) (e9 : Primitive9)
    {a b z : ℤ} (hab : IsCoprime a b) (ha2 : IsCoprime a 2)
    (hz : 1<z) (hv : -2*(a*b) ≠ 0) (he : a^3+2*b^3=z^4) :
    a= -237 ∧ b=203 ∧ z=43 :=
  cube_pair_sharp exclude_C5 e7 e9 hab ha2 hz hv he

end FctCube8.Bruin03

end Bundled_Bruin03Two

/- Bruin03Cross -/
section Bundled_Bruin03Cross

namespace FctCube8.Bruin03.Cross
variable {R : Type} [CommRing R]

def Q7 (b x y : R) : R :=
  x^2 + x*y*(2*b^2 + 2*b + 2) + y^2*(-2*b - 1)

def R7 (b x y : R) : R :=
  x^4 + x^3*y*(-2*b^2 - 2*b + 4) + x^2*y^2*(6*b - 6) + x*y^3*(-6*b^2 + 6*b + 4) + y^4*(4*b^2 - 2*b + 1)

def U7 (b t x y : R) : R :=
  x^2 + x*y*(-b^2 - b + 2) + y^2*(3*b^2*t + b - 1)

def V7 (b t x y : R) : R :=
  x*y*(-b^2 - b + t*(b^2 + b + 2) - 1) + y^2

def D7 (b t : R) : R :=
  15*b^2 - 18*b + t*(12 - 6*b^2)

def F7 (x y : R) : R :=
  x^6 + 6*x^5*y - 15*x^4*y^2 + 20*x^3*y^3 + 15*x^2*y^4 + 30*x*y^5 - 17*y^6

theorem natural7 (b x y : R) (hb : b^3=2) :
    F7 x y = Q7 b x y * R7 b x y := by
  unfold F7 Q7 R7
  linear_combination (12*b*x^2*y^4 + x^4*(4*b*y^2 + 8*y^2) - 16*x^3*y^3 + x*(-8*b*y^5 - 16*y^5) + 8*y^6)*hb

theorem split7 (b t x y : R) (hb : b^3=2) (ht : t^2=b-1) :
    R7 b x y = U7 b t x y ^ 2 - D7 b t * V7 b t x y ^ 2 := by
  unfold R7 U7 V7 D7
  linear_combination (-9*b^4*y^4 + x^2*(-6*b^6*t*y^2 + 27*b^6*y^2 - 12*b^5*t*y^2 + 36*b^5*y^2 - 18*b^4*t*y^2 + 63*b^4*y^2 - 42*b^3*y^2 + 36*b^2*t*y^2 - 84*b^2*y^2 + 48*b*t*y^2 - 144*b*y^2 + 48*t*y^2 - 48*y^2) + x*(-12*b^4*y^3 - 12*b^3*y^3 + 24*b*y^3 + 48*y^3))*ht +
    (x^2*(-6*b^4*t*y^2 + 27*b^4*y^2 - 42*b^3*t*y^2 + 24*b^3*y^2 - 42*b^2*t*y^2 + 39*b^2*y^2 - 48*b*t*y^2 - 43*b*y^2 + 18*t*y^2 - 20*y^2) + x*(-12*b^2*y^3 + 48*b*t*y^3 - 30*b*y^3 + 12*t*y^3 + 20*y^3) + y^4*(-9*b^2 + 9*b - 6*t))*hb

def L7 (b t w x y : R) : R := U7 b t x y + w * V7 b t x y
def Cover7 (b t w x y : R) : R := Q7 b x y * L7 b t w x y

theorem factor7 (b t w x y : R) (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D7 b t) :
    F7 x y = Cover7 b t w x y * L7 b t (-w) x y := by
  rw [natural7 b x y hb, split7 b t x y hb ht, ←hw]
  unfold Cover7 L7
  ring

theorem int_factor7 (b t w : R) (s u z : ℤ) (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D7 b t) (hz : z^2=C7.ev s u) :
    (z:R)^2 = Cover7 b t w (s:R) (u:R) *
      L7 b t (-w) (s:R) (u:R) := by
  rw [←factor7 b t w _ _ hb ht hw]
  have he := congrArg (Int.cast : ℤ → R) hz
  rw [Int.cast_pow,C7.intCast] at he
  rw [he]
  norm_num [C7,Sextic.ev,F7]; ring

def Q9 (b x y : R) : R :=
  x^2 + x*y*(-2*b^2 + 2*b - 2) + y^2*(3 - 6*b)

def R9 (b x y : R) : R :=
  x^4 + x^3*y*(2*b^2 - 2*b - 4) + x^2*y^2*(18*b + 18) + x*y^3*(-18*b^2 - 18*b - 36) + y^4*(36*b^2 + 18*b + 9)

def U9 (b t x y : R) : R :=
  x^2 + x*y*(b^2 - b - 2) + y^2*(3*b + t*(3*b^2 + 6*b + 12) + 3)

def V9 (b t x y : R) : R :=
  x*y + y^2*(3*b^2 + 3*b + t*(5*b^2 + 7*b + 8) + 3)

def D9 (b t : R) : R :=
  -3*b^2 - 6*b + t*(6*b^2 + 12*b + 24) - 12

def F9 (x y : R) : R :=
  x^6 - 6*x^5*y + 45*x^4*y^2 - 180*x^3*y^3 + 135*x^2*y^4 + 162*x*y^5 - 405*y^6

theorem natural9 (b x y : R) (hb : b^3=2) :
    F9 x y = Q9 b x y * R9 b x y := by
  unfold F9 Q9 R9
  linear_combination (-36*b*x^2*y^4 + x^4*(4*b*y^2 - 8*y^2) + 48*x^3*y^3 + x*(72*b*y^5 - 144*y^5) + 216*y^6)*hb

theorem split9 (b t x y : R) (hb : b^3=2) (ht : t^2=b-1) :
    R9 b x y = U9 b t x y ^ 2 - D9 b t * V9 b t x y ^ 2 := by
  unfold R9 U9 V9 D9
  linear_combination (x*(60*b^4*y^3 + 204*b^3*y^3 + 504*b^2*y^3 + 528*b*y^3 + 384*y^3) + y^4*(150*b^6*t + 105*b^6 + 720*b^5*t + 432*b^5 + 2214*b^4*t + 1188*b^4 + 3900*b^3*t + 1722*b^3 + 4824*b^2*t + 1728*b^2 + 3456*b*t + 864*b + 1536*t + 240))*ht +
    (x^2*(-b*y^2 + 2*y^2) + x*(60*b^2*y^3 + 126*b*y^3 + 240*y^3) + y^4*(150*b^4*t + 105*b^4 + 534*b^3*t + 300*b^3 + 1314*b^2*t + 648*b^2 + 1428*b*t + 447*b + 984*t + 174))*hb

def L9 (b t w x y : R) : R := U9 b t x y + w * V9 b t x y
def Cover9 (b t w x y : R) : R := Q9 b x y * L9 b t w x y

theorem factor9 (b t w x y : R) (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D9 b t) :
    F9 x y = Cover9 b t w x y * L9 b t (-w) x y := by
  rw [natural9 b x y hb, split9 b t x y hb ht, ←hw]
  unfold Cover9 L9
  ring

theorem int_factor9 (b t w : R) (s u z : ℤ) (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D9 b t) (hz : z^2=H9 s u) :
    (9*(z:R))^2 = Cover9 b t w (3*(s:R)) (u:R) *
      L9 b t (-w) (3*(s:R)) (u:R) := by
  rw [←factor9 b t w _ _ hb ht hw]
  have he := congrArg (Int.cast : ℤ → R) hz
  unfold H9 at he
  push_cast at he
  unfold F9; linear_combination (81:R)*he

theorem common_twist (x y : R) :
    F7 (x+3*y) (3*y-x) = -72 * F9 x y := by
  unfold F7 F9
  ring

end FctCube8.Bruin03.Cross

end Bundled_Bruin03Cross

/- FctCubicFourth -/
section Bundled_FctCubicFourth

namespace FctCube8.Cubic

private theorem principal_first {z r : ℤ} (hz : 0 < z) (hr : z ∣ r^3-2) :
    ∃ t : Cubic, 0 < norm t ∧ z ∣ eval r t ∧
      ∀ x : Cubic, z ∣ eval r x → ∃ q : Cubic, x=t*q := by
  let P : ℕ → Prop := fun n => ∃ t : Cubic, 0 < norm t ∧ z ∣ eval r t ∧ (norm t).natAbs=n
  have hP : ∃ n, P n := by
    use (norm (scalar (z))).natAbs
    exact ⟨scalar (z), by rw [norm_scalar]; exact pow_pos hz _,
      by rw [eval_scalar], rfl⟩
  classical
  obtain ⟨t,ht,hd,hn⟩ := Nat.find_spec hP
  refine ⟨t,ht,hd,?_⟩
  intro x hx
  obtain ⟨q,hq⟩ := cube_euclidean x t ht
  refine ⟨q,sub_eq_zero.mp ?_⟩
  let u := x-t*q
  change u=0
  have hdu : z ∣ eval r u := by
    dsimp [u]; rw [eval_sub]
    exact dvd_sub hx (eval_mul_left hr hd q)
  by_contra hu
  have hnu : norm u ≠ 0 := fun h => hu (norm_eq_zero_iff u |>.mp h)
  have hh : P (norm u).natAbs := by
    rcases lt_or_gt_of_ne hnu with h | h
    · refine ⟨-u, ?_,?_,?_⟩
      · rw [norm_neg]; omega
      · rw [eval_neg]; exact dvd_neg.mpr hdu
      · simp [norm_neg]
    · exact ⟨u,h,hdu,rfl⟩
  have hmin := Nat.find_min' hP hh
  rw [← hn] at hmin
  change |norm u| < norm t at hq
  have hq' : (norm u).natAbs < (norm t).natAbs := by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos ht]
    exact hq
  omega

private theorem first_norm {x t : Cubic} {z r : ℤ} (hz : 0 < z) (ht : 0 < norm t)
    (hr : z^2 ∣ r^3-2) (hreg : IsCoprime z (3*r^2)) (htd : z ∣ eval r t)
    (hgen : ∀ u : Cubic, z ∣ eval r u → ∃ q : Cubic, u=t*q)
    (hx : norm x = z^2) (hxd : z^2 ∣ eval r x) : norm t = z := by
  have h12 : z ∣ z^2 := dvd_pow_self _ (by decide)
  have hlo : z ∣ norm t := eval_norm_dvd (h12.trans hr) htd
  obtain ⟨q,hq⟩ := hgen x (h12.trans hxd)
  have ht2 : norm t ∣ z^2 := ⟨norm q,by rw [←hx,hq,norm_mul]⟩
  let f : Cubic := ⟨z-r,1,0⟩
  have hf : eval r f = z := by simp [eval,f]
  obtain ⟨y,hy⟩ := hgen f (by rw [hf])
  have hy' : (z-r)^3 + 2 = norm t * norm y := by
    rw [←norm_mul,←hy]
    simp [f,norm]
  have hder : norm t ∣ z * (3*r^2) := by
    obtain ⟨v,hv⟩ := hr
    obtain ⟨w,hw⟩ := ht2
    refine ⟨norm y + w*(v+3*r-z),?_⟩
    calc
      z*(3*r^2) = ((z-r)^3+2)+z^2*(v+3*r-z) := by linarith only [hv]
      _ = _ := by rw [hy',hw]; ring
  have hc : IsCoprime (norm t) (3*r^2) :=
    (show IsCoprime (z^2) (3*r^2) from hreg.pow_left).of_isCoprime_of_dvd_left ht2
  exact Int.dvd_antisymm ht.le hz.le (hc.dvd_of_dvd_mul_right hder) hlo

private theorem first_division {t w : Cubic} {z r : ℤ} (hz : 0 < z)
    (hr : z^2 ∣ r^3-2) (hnt : norm t = z) (h : z^2 ∣ eval r (t*w)) :
    z ∣ eval r w := by
  have h1 := eval_mul_dvd hr t (adj t)
  rw [mul_adj,eval_scalar,hnt] at h1
  have h2 : z^2 ∣ eval r t * eval r w := (dvd_sub_left h).mp (eval_mul_dvd hr t w)
  have h3 : z^2 ∣ z*eval r w := by
    rw [show z*eval r w = eval r (adj t)*(eval r t*eval r w) -
        (eval r t*eval r (adj t)-z)*eval r w by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)
  obtain ⟨k,hk⟩ := h3
  refine ⟨k,mul_left_cancel₀ hz.ne' ?_⟩
  rw [hk]
  ring

theorem first_square {x : Cubic} {z r : ℤ} (hz : 0 < z)
    (hr : z^2 ∣ r^3-2) (hreg : IsCoprime z (3*r^2)) (hx : norm x = z^2)
    (hxd : z^2 ∣ eval r x) :
    ∃ p : Cubic, norm p = z ∧ (x = p^2 ∨ x = eta*p^2) := by
  have h12 : z ∣ z^2 := dvd_pow_self _ (by decide)
  obtain ⟨t,ht,htd,hgen⟩ := principal_first hz (h12.trans hr)
  have hnt := first_norm hz ht hr hreg htd hgen hx hxd
  obtain ⟨w,hw⟩ := hgen x (h12.trans hxd)
  rw [hw] at hxd
  obtain ⟨q,hq⟩ := hgen w (first_division hz hr hnt hxd)
  have hqn : norm q = 1 := by
    rw [hw,hq,norm_mul,norm_mul,hnt] at hx
    apply mul_left_cancel₀ (pow_pos hz 2).ne'
    linarith only [hx]
  obtain ⟨y,hy,h|h⟩ := unit_square hqn
  · refine ⟨t*y,by rw [norm_mul,hnt,hy,mul_one],Or.inl ?_⟩
    rw [hw,hq,h]
    ring
  · refine ⟨t*y,by rw [norm_mul,hnt,hy,mul_one],Or.inr ?_⟩
    rw [hw,hq,h]
    ring

private theorem square_coeff_even {x p : Cubic} (hxc : x.c=0)
    (hxp : x=p^2 ∨ x=eta*p^2) : 2 ∣ p.b := by
  apply Int.prime_two.dvd_of_dvd_pow (n:=2)
  rcases hxp with h|h
  · rw [h,sq,mul_c] at hxc
    exact ⟨-p.a*p.c,by linarith only [hxc]⟩
  · rw [h] at hxc
    simp only [eta,sq,mul_a,mul_b,mul_c] at hxc
    exact ⟨p.a*p.b+p.c^2-p.a*p.c,by linarith only [hxc]⟩

private theorem square_eval {x p : Cubic} {z r : ℤ} (hr : z^4 ∣ r^3-2)
    (hxd : z^4 ∣ eval r x) (hxp : x=p^2 ∨ x=eta*p^2) : z^2 ∣ eval r p := by
  have hd : z^4 ∣ eval r (p*p) := by
    rcases hxp with h|h
    · rwa [←sq,←h]
    · have h1 := eval_mul_left hr hxd eps
      rw [h,mul_right_comm,eta_eps,one_mul,sq] at h1
      exact h1
  have hd' : z^4 ∣ eval r p*eval r p := (dvd_sub_left hd).mp (eval_mul_dvd hr p p)
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp
  rw [show (z^2)^2=z^4 by ring,sq (eval r p)]
  exact hd'

private theorem no_eta_second {p q : Cubic} {z : ℤ} (hn : norm p = z^2)
    (h2 : IsCoprime z 2) (hb : 2 ∣ p.b) (he : p=eta*q^2) : False := by
  have hsum : p.a+p.b = 2*((q^2).c-q.a*q.b-q.c^2) := by
    rw [he]
    simp only [eta,sq,mul_a,mul_b,mul_c]
    ring
  have ha : 2 ∣ p.a := by omega
  obtain ⟨k,hk⟩ := ha
  have hdiv : 2 ∣ z^2 := by
    rw [←hn,norm,hk]
    exact ⟨4*k^3+p.b^3+2*p.c^3-6*k*p.b*p.c,by ring⟩
  exact Int.prime_two.not_isUnit (h2.symm.isUnit_of_dvd (Int.prime_two.dvd_of_dvd_pow hdiv))

theorem primitive_fourth {x : Cubic} {z r : ℤ} (hz : 0 < z) (hz2 : IsCoprime z 2)
    (hr : z^4 ∣ r^3-2) (hreg : IsCoprime z (3*r^2)) (hx : norm x = z^4)
    (hxd : z^4 ∣ eval r x) (hxc : x.c = 0) :
    ∃ p : Cubic, norm p = z ∧ (x = p^4 ∨ x = eta*p^4) := by
  obtain ⟨p,hp,hxp⟩ := primitive_square hz hr hreg hx hxd
  have h24 : z^2 ∣ z^4 := ⟨z^2,by ring⟩
  obtain ⟨q,hq,h|h⟩ := first_square hz (h24.trans hr) hreg hp (square_eval hr hxd hxp)
  · refine ⟨q,hq,?_⟩
    rwa [h,show (q^2)^2=q^4 by ring] at hxp
  · exact (no_eta_second hp hz2 (square_coeff_even hxc hxp) h).elim

end FctCube8.Cubic
namespace FctCube8.Cert

theorem cubic_fourth {a b z : ℤ} (hz : 0 < z) (hc : IsCoprime a b) (ha : IsCoprime a 2)
    (he : a^3+2*b^3=z^4) :
    ∃ p : Cubic, p.norm = z ∧ ((⟨a,b,0⟩:Cubic) = p^4 ∨ (⟨a,b,0⟩:Cubic) = Cubic.eta*p^4) := by
  obtain ⟨r,hr,hb,hreg,h2⟩ := regular_root hc ha he
  refine Cubic.primitive_fourth hz h2 hr hreg ?_ ?_ rfl
  · simpa [Cubic.norm] using he
  · simpa [Cubic.eval] using hb

end FctCube8.Cert

end Bundled_FctCubicFourth

/- Bruin03Natural -/
section Bundled_Bruin03Natural

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic FctCube8.Cert

def T7 (s t : ℤ) : Cubic := ⟨s^2+2*s*t-t^2, 2*s*t-2*t^2, 2*s*t⟩
def T9 (s t : ℤ) : Cubic := ⟨s^2-2*s*t-t^2, 2*s^2-2*s*t, s^2-t^2⟩

theorem id7 (s t : ℤ) : (⟨A7z s t,B7z s t,0⟩ : Cubic) = eta*(T7 s t)^2 := by
  apply FctCube8.Cubic.ext <;> simp only [sq,mul_a,mul_b,mul_c,eta,T7,A7z,B7z] <;> ring

theorem id9 (s t : ℤ) : (⟨A9z s t,B9z s t,0⟩ : Cubic) = eta*(T9 s t)^2 := by
  apply FctCube8.Cubic.ext <;> simp only [sq,mul_a,mul_b,mul_c,eta,T9,A9z,B9z] <;> ring

theorem norm7 (s t : ℤ) : norm (T7 s t) = C7.ev s t := by
  norm_num [Cubic.norm,T7,C7,Sextic.ev]; ring

theorem norm9 (s t : ℤ) : norm (T9 s t) = H9 s t := by
  unfold H9
  simp only [Cubic.norm,T9]
  ring

theorem square_norm_sign {T p : Cubic} {z : ℤ} (hz : 0 < z)
    (hT : norm T=z^2) (hp : norm p=z) (he : T^2=p^4) : T=p^2 := by
  have hd : (T-p^2)*(T+p^2)=0 := by
    calc
      _ = T^2-p^4 := by ring
      _ = 0 := sub_eq_zero.mpr he
  have h0 := congrArg norm hd
  rw [norm_mul,norm_zero] at h0
  rcases mul_eq_zero.mp h0 with h|h
  · exact sub_eq_zero.mp ((norm_eq_zero_iff _).mp h)
  · have hn : T= -(p^2) := eq_neg_of_add_eq_zero_left ((norm_eq_zero_iff _).mp h)
    rw [hn,norm_neg,norm_sq,hp] at hT
    nlinarith only [hz,hT]

theorem square_cubic {a b z : ℤ} {T : Cubic} (hz : 0 < z)
    (hc : IsCoprime a b) (ha : IsCoprime a 2)
    (hT : norm T=z^2) (he : (⟨a,b,0⟩:Cubic)=eta*T^2) :
    ∃ p : Cubic, norm p=z ∧ T=p^2 := by
  have hab : a^3+2*b^3=z^4 := by
    have hn := congrArg norm he
    rw [norm_mul,norm_eta,norm_sq,hT,one_mul] at hn
    simpa [Cubic.norm,←pow_mul] using hn
  obtain ⟨p,hp,h|h⟩ := cubic_fourth hz hc ha hab
  · have hb : (2:ℤ) ∣ b := by
      have h' := congrArg Cubic.b h
      rw [show p^4=(p^2)^2 by ring] at h'
      simp only [sq,mul_b] at h'
      refine ⟨(p*p).a*(p*p).b + (p*p).c^2,?_⟩
      rw [h']
      simp only [mul_b]
      ring
    have he' : (2:ℤ) ∣ a+b := by
      have h' := congrArg (fun r : Cubic => r.a+r.b) he
      refine ⟨(T^2).c-T.a*T.b-T.c^2,?_⟩
      rw [h']
      simp only [sq,eta,mul_a,mul_b,mul_c]
      ring
    have hd : (2:ℤ) ∣ a := by omega
    exact (Int.prime_two.not_isUnit (ha.isUnit_of_dvd' hd (dvd_refl _))).elim
  · refine ⟨p,hp,square_norm_sign hz hT hp ?_⟩
    have h' := congrArg (fun x : Cubic => eps*x) (he.symm.trans h)
    simpa only [←mul_assoc,eps_eta,one_mul] using h'

theorem square7 {a b z : ℤ} (hz : 0 < z)
    (hc : IsCoprime a b) (ha : IsCoprime a 2) (h : Branch7 a b z) :
    ∃ (s t : ℤ) (p : Cubic), a=A7z s t ∧ b=B7z s t ∧ z^2=C7.ev s t ∧
      norm p=z ∧ T7 s t=p^2 := by
  obtain ⟨s,t,rfl,rfl,hz'⟩ := h
  obtain ⟨p,hp,he⟩ := square_cubic hz hc ha ((norm7 s t).trans hz'.symm) (id7 s t)
  exact ⟨s,t,p,rfl,rfl,hz',hp,he⟩

theorem square9 {a b z : ℤ} (hz : 0 < z)
    (hc : IsCoprime a b) (ha : IsCoprime a 2) (h : Branch9 a b z) :
    ∃ (s t : ℤ) (p : Cubic), a=A9z s t ∧ b=B9z s t ∧ z^2=H9 s t ∧
      norm p=z ∧ T9 s t=p^2 := by
  obtain ⟨s,t,rfl,rfl,hz'⟩ := h
  obtain ⟨p,hp,he⟩ := square_cubic hz hc ha ((norm9 s t).trans hz'.symm) (id9 s t)
  exact ⟨s,t,p,rfl,rfl,hz',hp,he⟩

section evaluation
variable {R : Type} [CommRing R]

def atRoot (r : R) (p : Cubic) : R := (p.a:R)+(p.b:R)*r+(p.c:R)*r^2

theorem atRoot_sq (r : R) (hr : r^3=2) (p : Cubic) :
    atRoot r (p^2) = (atRoot r p)^2 := by
  simp only [atRoot,sq,mul_a,mul_b,mul_c,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination (-(2*(p.b:R)*p.c + (p.c:R)^2*r))*hr

theorem naturalSquare7 (r : R) (hr : r^3=2) {s u : ℤ} {p : Cubic} (h : T7 s u=p^2) :
    Q7 r (s:R) (u:R) = (atRoot r p)^2 := by
  rw [←atRoot_sq r hr,←h]
  unfold Q7
  simp only [atRoot,T7,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  ring

theorem naturalSquare9 (r : R) (hr : r^3=2) {s u : ℤ} {p : Cubic} (h : T9 s u=p^2) :
    Q9 r (3*(s:R)) (u:R) = ((1-r+r^2)*atRoot r p)^2 := by
  rw [mul_pow,←atRoot_sq r hr,←h]
  unfold Q9
  simp only [atRoot,T9,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  linear_combination (((-r^3-4)*(s:R)^2+(2*r^2-2*r+2)*(s:R)*(u:R)+
    (r^3-2*r^2+4*r-2)*(u:R)^2))*hr

end evaluation
end FctCube8.Bruin03.Cross

end Bundled_Bruin03Natural
