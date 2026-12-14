import Conjectures.Goldbach.BwSphereMeanSquare.Observe
import Conjectures.Goldbach.BwSphereMeanSquare.Remove
namespace Sphere
open Finset Real GoldbachDensity
noncomputable section

variable {b m n t N : ℕ} {C X H o a d K c : ℝ}
def step (C H : ℝ) (N : ℕ) := 4*C*H / N
def node (C H o : ℝ) (N i : ℕ) := o+i*step C H N
def keys (N : ℕ) := range (N+1) ×ˢ range (N+1)
def refBox (C X H o : ℝ) := clip C X o (o+4*C*H)
def subBox (C X H o : ℝ) (N : ℕ) (p : ℕ × ℕ) :=
  clip C X (node C H o N p.1) (node C H o N p.2)
def energy (C X H o : ℝ) (N m : ℕ) :=
  ∑ i ∈ keys N, (obs H m (subBox C X H o N i) (refBox C X H o))^2
def delta (H : ℝ) (m : ℕ) := |S m - truncatedSingular m (SpBWA.Q H)|

lemma step_pos (v : Scale b C X H) (hN : 0 < N) : 0 < step C H N := by
  have := v.cp
  have := v.hp
  unfold step; positivity
lemma step_eq (C H : ℝ) (hN : 0 < N) :
    (N:ℝ)*step C H N = 4*C*H := by
  unfold step
  field_simp
lemma node_range (v : Scale b C X H) (hN : 0 < N) {i : ℕ} (hi : i ∈ range (N+1)) (o : ℝ) :
    o ≤ node C H o N i ∧ node C H o N i ≤ o+4*C*H := by
  have hs := step_pos v hN
  unfold node
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  apply add_le_add_right
  rw [← step_eq C H hN]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hs.le
lemma node_round (v : Scale b C X H) (hN : 0 < N) {x : ℝ}
    (hx : o ≤ x) (hx' : x ≤ o+4*C*H) :
    (∃ i ∈ range (N+1), node C H o N i ≤ x ∧ x-step C H N ≤ node C H o N i) ∧
    (∃ j ∈ range (N+1), x ≤ node C H o N j ∧ node C H o N j ≤ x+step C H N) := by
  let y := (x-o)/step C H N
  have hp := step_pos v hN
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx) hp.le
  have hy' : y ≤ N := (div_le_iff₀ hp).mpr (by rw [step_eq _ _ hN];linarith)
  have he : y*step C H N = x-o := div_mul_cancel₀ _ hp.ne'
  have h1 := Nat.floor_le hy
  refine ⟨⟨⌊y⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (h1.trans hy'))),?_⟩,
    ⟨⌈y⌉₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr hy')),?_⟩⟩
  · unfold node
    constructor <;> nlinarith [Nat.lt_floor_add_one y]
  · unfold node
    constructor <;> nlinarith [Nat.le_ceil y,Nat.ceil_lt_add_one hy]

lemma sub_small (v : Scale b C X H) (hN : 0 < N) {i : ℕ × ℕ} (hi : i ∈ keys N) :
    Small C X H (subBox C X H o N i) := by
  apply small_clip v
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  linarith [(node_range v hN h1 o).1,(node_range v hN h2 o).2]

lemma sub_size (v : Scale b C X H) (hN : 0 < N) {i : ℕ × ℕ} (hi : i ∈ keys N) :
    ((subBox C X H o N i).card:ℝ) ≤ 8*C*H := by
  rcases sub_small (o:=o) v hN hi with h|⟨_,_,_,_,_,_,h⟩
  · rw [h,card_empty,Nat.cast_zero]
    have := v.cp
    have := v.hp
    positivity
  exact h

lemma energy_nn (C X H o : ℝ) (N m : ℕ) : 0 ≤ energy C X H o N m := by
  unfold energy; positivity

lemma energy_bound (v : Scale b C X H) (hN : 0 < N) (o : ℝ)
    {m₀ : ℤ} {u : ℕ → ℤ} (hf : Fixed b C K c X H n t m₀ u) :
    ∑ A ∈ layer n t, energy C X H o N (target b m₀ u A).natAbs ≤
      ((layer n t).card:ℝ)*(((N:ℝ)+1)^2 * (K * exp (-c*(radius n t:ℝ)*om X H))) := by
  have hj : Small C X H (refBox C X H o) := small_clip v _ _ (by linarith)
  unfold energy
  rw [sum_comm]
  apply (sum_le_sum (s:=keys N) fun i hi => hf _ _ (sub_small v hN hi) hj).trans_eq
  rw [sum_const,nsmul_eq_mul,keys,card_product,card_range]
  push_cast
  ring

lemma obs_est (v : Scale b C X H) (hN : 0 < N) {i : ℕ × ℕ} (hi : i ∈ keys N) :
    let T := matchP m (subBox C X H o N i) (refBox C X H o)
    |mass m T - (T.card:ℝ)*S m| ≤
      H*√(energy C X H o N m) + 8*C*H*delta H m := by
  intro T
  let q := obs H m (subBox C X H o N i) (refBox C X H o)
  have hq : q ≤ √(energy C X H o N m) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs q).symm.le.trans (sqrt_le_sqrt
      (single_le_sum (f:=fun j => obs H m (subBox C X H o N j) (refBox C X H o)^2)
        (fun _ _ => sq_nonneg _) hi)))
  have ht : (T.card:ℝ) ≤ 8*C*H := (Nat.cast_le.mpr (card_filter_le ..)).trans (sub_size v hN hi)
  let s := truncatedSingular m (SpBWA.Q H)
  have he : |mass m T - (T.card:ℝ)*s| ≤ H * √(energy C X H o N m) := by
    change |H⁻¹ * (mass m T - (T.card:ℝ)*s)| ≤ _ at hq
    rw [abs_mul,abs_inv,abs_of_pos v.hp] at hq
    exact (inv_mul_le_iff₀ v.hp).mp hq
  have h' := abs_sub_le (mass m T) (T.card*s) (T.card*S m)
  apply h'.trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) T.card),abs_sub_comm s]
  exact add_le_add he (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
end
end Sphere
