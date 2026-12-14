import Conjectures.Erdos.P838.TreeMid

/- For a monotone bit, the variation is a covariance with twice the
centered midpoint of the observed interval. A quadratic inequality then
charges its contribution to an increment of the second moment. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

variable {X : State} {b : Pt → ℝ} {u : ℝ}

lemma State.avg_neg (X : State) (b : Pt → ℝ) :
    X.avg (fun i => - b i) = -X.avg b := by simp only [avg,mul_neg,sum_neg_distrib]

lemma State.avg_le (X : State) {f g : Pt → ℝ} (h : ∀ i ∈ X.s, f i ≤ g i) :
    X.avg f ≤ X.avg g := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (X.law.pos i hi).le

lemma State.avg_const (X : State) (u : ℝ) : X.avg (fun _ => u) = u := by
  rw [avg,←sum_mul,X.law.total,one_mul]

lemma State.avg_bounds (X : State) (h : ∀ i ∈ X.s, b i = 0 ∨ b i = 1) :
    0 ≤ X.avg b ∧ X.avg b ≤ 1 := by
  constructor
  · rw [←X.avg_const 0]
    exact X.avg_le fun i hi => (h i hi).elim (fun he => he.ge) (fun he => le_of_lt (he.symm ▸
      (zero_lt_one : (0:ℝ) < 1)))
  · rw [←X.avg_const 1]
    apply X.avg_le
    intro i hi
    rcases h i hi with h|h <;> simp [h]

namespace Sensor
variable (Z : Sensor X)

def E (f : Event → ℝ) := ∑ o ∈ Z.obs, Z.pr o * f o

lemma E_mon {f g : Event → ℝ} (h : ∀ o ∈ Z.obs, f o ≤ g o) : Z.E f ≤ Z.E g :=
  sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (h o ho) (Z.law.pos o ho).le

lemma E_const (r : ℝ) : Z.E (fun _ => r) = r := by
  rw [E,←sum_mul,Z.law.total,one_mul]

lemma E_avg (b : Pt → ℝ) : Z.E (fun o => (Z.step o).avg b) = X.avg b := Z.mean b

lemma E_add (f g : Event → ℝ) : Z.E (fun o => f o + g o) = Z.E f + Z.E g := by
  simp only [E,mul_add,sum_add_distrib]

lemma E_sub (f g : Event → ℝ) : Z.E (fun o => f o - g o) = Z.E f - Z.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

lemma E_mul (f : Event → ℝ) (a : ℝ) : Z.E (fun o => f o * a) = Z.E f * a := by
  simp only [E,←mul_assoc,←sum_mul]

lemma E_div (f : Event → ℝ) (a : ℝ) : Z.E (fun o => f o / a) = Z.E f / a := by
  simp only [div_eq_mul_inv,Z.E_mul]

lemma E_scale (f : Event → ℝ) (a : ℝ) : Z.E (fun o => a * f o) = a * Z.E f := by
  simp_rw [mul_comm a,Z.E_mul]

lemma E_sum {ι : Type} (I : Finset ι) (f : ι → Event → ℝ) :
    Z.E (fun o => ∑ i ∈ I, f i o) = ∑ i ∈ I, Z.E (f i) := by
  simp only [E,mul_sum]
  rw [sum_comm]

def delta (b : Pt → ℝ) := Z.E (fun o => ((Z.step o).avg b)^2) - (X.avg b)^2

lemma delta_sq (b : Pt → ℝ) :
    Z.delta b = Z.E (fun o => ((Z.step o).avg b - X.avg b)^2) := by
  simp_rw [delta,sub_sq,Z.E_add,Z.E_sub,Z.E_mul,Z.E_scale,Z.E_avg,Z.E_const]
  ring

lemma delta_nonneg (b : Pt → ℝ) : 0 ≤ Z.delta b := by
  rw [Z.delta_sq,←Z.E_const 0]
  exact Z.E_mon fun _ _ => sq_nonneg _

lemma delta_neg (b : Pt → ℝ) : Z.delta (fun i => - b i) = Z.delta b := by
  simp only [delta,State.avg_neg,neg_sq]

end Sensor

namespace Plan

variable (P : Plan X) {Z : Sensor X}

structure Calibrated (Z : Sensor X) : Prop where
  unit : ∀ o ∈ Z.obs, 0 ≤ o.1 ∧ o.1 ≤ 1
  mean : Z.E Prod.fst = 1/2
  moment : ∀ f : Pt → ℝ, Z.E (fun o => (Z.step o).avg f * o.1) =
    X.avg (fun i => f i * (P.lo (P.f i) + P.a (P.f i)/2))

lemma calibrate (hz : P.Calibrated Z) (b : Pt → ℝ) :
    X.avg (fun i => b i * P.center (P.f i)) =
      Z.E (fun o => ((Z.step o).avg b - X.avg b) * (2 * o.1 - 1)) := by
  have h : X.avg (fun i => b i * P.center (P.f i)) =
      2 * X.avg (fun i => b i * (P.lo (P.f i) + P.a (P.f i)/2)) - X.avg b := by
    rw [State.avg,State.avg,State.avg,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold center
    ring
  have he (o : Event) : ((Z.step o).avg b - X.avg b) * (2 * o.1 - 1) =
      2 * ((Z.step o).avg b * o.1) - (Z.step o).avg b - (2 * X.avg b * o.1 - X.avg b) := by
    ring
  simp_rw [h,he,Z.E_sub,Z.E_scale,Z.E_avg,Z.E_const,hz.mean,hz.moment]
  ring

lemma directed_bound (hz : P.Calibrated Z) (hb : P.directed b) (hu : 0 < u) :
    P.bitCost b ≤ u + Z.delta b / u := by
  rw [P.directed_cost hb,P.calibrate hz b,←Z.E_scale,Z.delta_sq,←Z.E_div]
  refine le_trans ?_ (le_of_eq (Z.E_add (fun _ => u)
    (fun o => ((Z.step o).avg b - X.avg b)^2 / u) |>.trans (by rw [Z.E_const])))
  apply Z.E_mon
  intro o ho
  let a := (Z.step o).avg b - X.avg b
  let y := 2*o.1 - 1
  have hy : y^2 ≤ 1 := by
    unfold y
    nlinarith [(hz.unit o ho).1,(hz.unit o ho).2]
  change 2*(a*y) ≤ u + a^2/u
  rw [←sub_le_iff_le_add',le_div_iff₀ hu]
  nlinarith only [sq_nonneg (a-u*y),mul_le_mul_of_nonneg_left hy (sq_nonneg u)]

lemma av_neg (c : Cell) (b : Pt → ℝ) :
    P.av c (fun i => -b i) = -P.av c b := by simp only [av,mul_neg,sum_neg_distrib,neg_div]

lemma bit_neg (b : Pt → ℝ) : P.bitCost (fun i => -b i) = P.bitCost b := by
  simp only [bitCost,error,variation,P.av_neg,neg_sub_neg,abs_sub_comm]

lemma bit_bound (hz : P.Calibrated Z) (hb : P.polarized b) (hu : 0 < u) :
    P.bitCost b ≤ u + Z.delta b / u := by
  rcases hb with h|h
  · exact P.directed_bound hz h hu
  · simpa only [P.bit_neg,Z.delta_neg] using P.directed_bound hz h hu

lemma spread_bound {ι : Type} {J : Finset ι} {b : ι → Pt → ℝ} {W : Pt → Record}
    (hz : P.Calibrated Z) (h : P.Covers W J b)
    (hb : ∀ t ∈ J, P.polarized (b t)) (hu : 0 < u) :
    P.spread W ≤ 2 * ∑ t ∈ J, (u + Z.delta (b t) / u) :=
  (P.spread_le h hb).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ ht => P.bit_bound hz (hb _ ht) hu) (by norm_num))

end Plan
end Erdos838.Tree
