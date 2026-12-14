import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ResidueGrid

open Finset

namespace BilateralAnchor

/-- Finite weighted Schur test, allowing zero weights and a signed kernel. -/
theorem tail_schur {U V : Type*} [Fintype U] [Fintype V]
    (a : U → ℝ) (b : V → ℝ) (K : U → V → ℝ) (δ : ℝ)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v) (hd : 0 ≤ δ)
    (hr : ∀ u, ∑ v, b v * |K u v| ≤ δ)
    (hc : ∀ v, ∑ u, a u * |K u v| ≤ δ) (f : V → ℝ) :
    ∑ u, a u * (∑ v, b v * K u v * f v)^2 ≤ δ^2 * ∑ v, b v * (f v)^2 := by
  have hrow (u : U) :
      (∑ v, b v * K u v * f v)^2 ≤ δ * ∑ v, b v * |K u v| * (f v)^2 := by
    have hw (v : V) : 0 ≤ b v * |K u v| := mul_nonneg (hb v) (abs_nonneg _)
    have hwf (v : V) : 0 ≤ b v * |K u v| * (f v)^2 := mul_nonneg (hw v) (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr u) (sum_nonneg fun v _ => hwf v))
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun v _ => hw v) (fun v _ => hwf v) (fun v _ => le_of_eq ?_)
    rw [← mul_assoc (b v * |K u v|), ← sq, mul_pow (b v) |K u v|, sq_abs, mul_pow, mul_pow]
  calc
    _ ≤ ∑ u, a u * (δ * ∑ v, b v * |K u v| * (f v)^2) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrow u) (ha u)
    _ = ∑ v, (δ * (b v * (f v)^2)) * ∑ u, a u * |K u v| := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
    _ ≤ ∑ v, (δ * (b v * (f v)^2)) * δ :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hc v)
        (mul_nonneg hd (mul_nonneg (hb v) (sq_nonneg _)))
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- A finite Markov kernel carrying the input probability to the output one. -/
structure finiteKernel (U V : Type*) [Fintype U] [Fintype V] where
  a : U → ℝ
  b : V → ℝ
  T : U → V → ℝ
  a_nonneg : ∀ u, 0 ≤ a u
  b_nonneg : ∀ v, 0 ≤ b v
  T_nonneg : ∀ u v, 0 ≤ T u v
  a_sum : ∑ u, a u = 1
  b_sum : ∑ v, b v = 1
  T_sum : ∀ u, ∑ v, T u v = 1
  marginal : ∀ v, ∑ u, a u * T u v = b v

namespace finiteKernel

variable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]

noncomputable def op (K : finiteKernel U V) (f : V → ℝ) (u : U) : ℝ :=
  ∑ v, K.T u v * f v

def Contracts (K : finiteKernel U V) (δ : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ v, K.b v * f v = 0 →
    ∑ u, K.a u * (K.op f u)^2 ≤ δ^2 * ∑ v, K.b v * f v^2

noncomputable def prod (K : finiteKernel U V) (L : finiteKernel X Y) :
    finiteKernel (U × X) (V × Y) where
  a p := K.a p.1 * L.a p.2
  b p := K.b p.1 * L.b p.2
  T p q := K.T p.1 q.1 * L.T p.2 q.2
  a_nonneg p := mul_nonneg (K.a_nonneg p.1) (L.a_nonneg p.2)
  b_nonneg p := mul_nonneg (K.b_nonneg p.1) (L.b_nonneg p.2)
  T_nonneg p q := mul_nonneg (K.T_nonneg p.1 q.1) (L.T_nonneg p.2 q.2)
  a_sum := by rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, K.a_sum, L.a_sum, one_mul]
  b_sum := by rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, K.b_sum, L.b_sum, one_mul]
  T_sum p := by rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, K.T_sum, L.T_sum, one_mul]
  marginal q := by
    rw [Fintype.sum_prod_type, ← K.marginal, ← L.marginal, Fintype.sum_mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring

theorem mean_op (K : finiteKernel U V) (f : V → ℝ) :
    ∑ u, K.a u * K.op f u = ∑ v, K.b v * f v := by
  simp only [op, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, K.marginal]

theorem op_sub (K : finiteKernel U V) (f g : V → ℝ) (u : U) :
    K.op (fun v => f v - g v) u = K.op f u - K.op g u := by
  simp only [op, mul_sub, sum_sub_distrib]

theorem op_sub_const (K : finiteKernel U V) (f : V → ℝ) (c : ℝ) (u : U) :
    K.op (fun v => f v - c) u = K.op f u - c := by
  simp only [op, mul_sub, sum_sub_distrib, ← sum_mul, K.T_sum, one_mul]

theorem op_prod (K : finiteKernel U V) (L : finiteKernel X Y)
    (f : V × Y → ℝ) (u : U) (x : X) :
    (K.prod L).op f (u,x) = K.op (fun v => L.op (fun y => f (v,y)) x) u := by
  simp only [op, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem op_mean (K : finiteKernel U V) (b : X → ℝ) (F : V → X → ℝ) (u : U) :
    ∑ x, b x * K.op (fun v => F v x) u = K.op (fun v => ∑ x, b x * F v x) u := by
  simp only [op, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

private theorem square_split (b f : V → ℝ) (c : ℝ) (hb : ∑ v, b v = 1)
    (hc : ∑ v, b v * f v = c) :
    ∑ v, b v * f v^2 = c^2 + ∑ v, b v * (f v - c)^2 := by
  calc
    _ = ∑ v, (2*c*(b v*f v) - b v*c^2 + b v*(f v-c)^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hc, hb]
      ring

theorem op_sq_le (K : finiteKernel U V) (f : V → ℝ) (u : U) :
    (K.op f u)^2 ≤ K.op (fun v => f v^2) u := by
  change _ ≤ ∑ v, K.T u v * f v^2
  rw [square_split (K.T u) f (K.op f u) (K.T_sum u) rfl]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ =>
    mul_nonneg (K.T_nonneg u v) (sq_nonneg _))

private theorem prod_row_bound (K : finiteKernel U V) (L : finiteKernel X Y)
    {δ : ℝ} (hL : L.Contracts δ) (F : V → Y → ℝ) (g : V → ℝ)
    (hg : ∀ v, ∑ y, L.b y * F v y = g v) (u : U) :
    ∑ x, L.a x * (K.op (fun v => L.op (F v) x) u)^2 ≤
      (K.op g u)^2 + K.op (fun v => δ^2 * ∑ y, L.b y * (F v y - g v)^2) u := by
  let R (v : V) := L.op (F v)
  have hmean : ∑ x, L.a x * K.op (fun v => R v x) u = K.op g u := by
    rw [op_mean K L.a R u]
    simp only [R, L.mean_op, hg]
  have hrow (v : V) : ∑ x, L.a x * (R v x - g v)^2 ≤
      δ^2 * ∑ y, L.b y * (F v y - g v)^2 := by
    have hz : ∑ y, L.b y * (F v y - g v) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, L.b_sum, hg, one_mul, sub_self]
    simpa only [R, op_sub_const] using hL (fun y => F v y - g v) hz
  rw [square_split L.a _ (K.op g u) L.a_sum hmean]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ x, L.a x * K.op (fun v => (R v x - g v)^2) u := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (L.a_nonneg x)
      simpa only [op_sub, R] using K.op_sq_le (fun v => R v x - g v) u
    _ = K.op (fun v => ∑ x, L.a x * (R v x - g v)^2) u :=
      op_mean K L.a (fun v x => (R v x - g v)^2) u
    _ ≤ _ := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hrow v) (K.T_nonneg u v)

/-- The common contraction constant on mean-zero functions is preserved by
independent products. Split off the conditional mean in the second coordinate
and apply Jensen's inequality in the first coordinate to the remaining part. -/
theorem Contracts.prod {K : finiteKernel U V} {L : finiteKernel X Y} {δ : ℝ}
    (hK : K.Contracts δ) (hL : L.Contracts δ) : (K.prod L).Contracts δ := by
  intro f hf
  let F (v : V) (y : Y) := f (v,y)
  let g (v : V) := ∑ y, L.b y * F v y
  let e (v : V) := ∑ y, L.b y * (F v y - g v)^2
  have hg : ∑ v, K.b v * g v = 0 := by
    simpa only [Fintype.sum_prod_type, finiteKernel.prod, F, g, mul_sum, mul_assoc] using hf
  have hsplit (v : V) : ∑ y, L.b y * F v y^2 = (g v)^2 + e v :=
    square_split L.b (F v) (g v) L.b_sum rfl
  simp only [Fintype.sum_prod_type, op_prod]
  simp only [finiteKernel.prod, mul_assoc, ← mul_sum]
  change ∑ u, K.a u * (∑ x, L.a x * (K.op (fun v => L.op (F v) x) u)^2) ≤
    δ^2 * ∑ v, K.b v * ∑ y, L.b y * (F v y)^2
  calc
    _ ≤ ∑ u, K.a u * ((K.op g u)^2 + K.op (fun v => δ^2 * e v) u) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (prod_row_bound K L hL F g (fun _ => rfl) u) (K.a_nonneg u)
    _ = (∑ u, K.a u * (K.op g u)^2) + ∑ v, K.b v * (δ^2 * e v) := by
      simp only [mul_add, sum_add_distrib, K.mean_op]
    _ ≤ δ^2 * (∑ v, K.b v * (g v)^2) + ∑ v, K.b v * (δ^2 * e v) :=
      by exact add_le_add (hK g hg) le_rfl
    _ = _ := by
      simp only [hsplit, mul_add, sum_add_distrib, mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun v _ => mul_left_comm _ _ _)

end finiteKernel

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- A centered L² contraction bounds the discrepancy of any pair of events.
Only the row sums of the kernel are needed in addition to the contraction. -/
theorem tail_events {U V : Type*} [Fintype U] [Fintype V]
    (a : U → ℝ) (b : V → ℝ) (T : U → V → ℝ) (δ : ℝ)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v)
    (ha1 : ∑ u, a u = 1) (hb1 : ∑ v, b v = 1) (hT : ∀ u, ∑ v, T u v = 1)
    (hd : 0 ≤ δ)
    (h : ∀ f : V → ℝ, ∑ v, b v * f v = 0 →
      ∑ u, a u * (∑ v, T u v * f v)^2 ≤ δ^2 * ∑ v, b v * f v^2)
    (S : Finset U) (F : Finset V) :
    |(∑ u ∈ S, a u * (∑ v ∈ F, T u v)) - (∑ u ∈ S, a u) * (∑ v ∈ F, b v)| ≤ δ := by
  classical
  let p := ∑ v ∈ F, b v
  let f := fun v => (if v ∈ F then (1 : ℝ) else 0) - p
  let g := fun u => ∑ v, T u v * f v
  have hp0 : 0 ≤ p := sum_nonneg fun v _ => hb v
  have hp1 : p ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun v _ _ => hb v)).trans_eq hb1
  have hf (w : V → ℝ) (hw : ∑ v, w v = 1) :
      ∑ v, w v * f v = (∑ v ∈ F, w v) - p := by
    simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul, mul_ite, mul_one,
      mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hmean : ∑ v, b v * f v = 0 := (hf b hb1).trans (sub_self p)
  have hf2 : ∑ v, b v * f v^2 ≤ 1 := by
    refine le_trans (sum_le_sum fun v _ => ?_) hb1.le
    have hfv : |f v| ≤ 1 := by
      unfold f
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hs : (f v)^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hfv
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (hb v)
  have he : (∑ u ∈ S, a u * (∑ v ∈ F, T u v)) - (∑ u ∈ S, a u) * p =
      ∑ u ∈ S, a u * g u := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sub, show g u = _ from hf (T u) (hT u)]
  rw [he, ← sq_le_sq₀ (abs_nonneg _) hd, sq_abs]
  have hag (u : U) : 0 ≤ a u * g u^2 := mul_nonneg (ha u) (sq_nonneg _)
  calc
    _ ≤ (∑ u ∈ S, a u) * (∑ u ∈ S, a u * g u^2) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun u _ => ha u) (fun u _ => hag u) ?_
      intro u _
      exact le_of_eq (by ring)
    _ ≤ 1 * (∑ u, a u * g u^2) := mul_le_mul
      ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun u _ _ => ha u)).trans_eq ha1)
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun u _ _ => hag u))
      (sum_nonneg fun u _ => hag u) zero_le_one
    _ ≤ _ := by
      rw [one_mul]
      refine (h f hmean).trans ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf2 (sq_nonneg δ)

end BilateralAnchor

open Finset
namespace BilateralAnchor
namespace finiteKernel

variable {U V : Type*} [Fintype U] [Fintype V]

private theorem centred_row (a r : U → ℝ) (ha : ∀ u, 0 ≤ a u)
    (hs : ∑ u, a u = 1) (hm : ∑ u, a u * r u = 1)
    (h : ∀ u, r u ≤ 1 + 1/1000) : ∑ u, a u * |r u - 1| ≤ 2/1000 := by
  calc
    _ ≤ ∑ u, (a u * (1 + 2/1000) - a u * r u) := by
      refine sum_le_sum fun u _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h u], by linarith [h u]⟩) (ha u)
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, hs, hm]; norm_num

/-- An upper bound for the density suffices, including when some
pairs have zero joint probability. -/
theorem contracts_of_domination (K : finiteKernel U V)
    (hb : ∀ v, 0 < K.b v) (h : ∀ u v, K.T u v ≤ (1 + 1/1000) * K.b v) :
    K.Contracts (2/1000) := by
  let r (u : U) (v : V) := K.T u v / K.b v
  have hr (u : U) (v : V) : r u v ≤ 1 + 1/1000 :=
    (div_le_iff₀ (hb v)).mpr (h u v)
  have he (u : U) (v : V) : K.b v * r u v = K.T u v := mul_div_cancel₀ _ (hb v).ne'
  have hx (u : U) : ∑ v, K.b v * |r u v - 1| ≤ 2/1000 := by
    apply centred_row K.b (r u) K.b_nonneg K.b_sum _ (hr u)
    simp_rw [he]
    exact K.T_sum u
  have hy (v : V) : ∑ u, K.a u * |r u v - 1| ≤ 2/1000 := by
    apply centred_row K.a (fun u => r u v) K.a_nonneg K.a_sum _ (fun u => hr u v)
    simp only [r, ← mul_div_assoc, ← sum_div, K.marginal, div_self (hb v).ne']
  intro f hf
  have heq (u : U) : (∑ v, K.b v * (r u v - 1) * f v) = K.op f u := by
    simp only [mul_sub, mul_one, he, sub_mul, sum_sub_distrib, hf, sub_zero, op]
  have hs := tail_schur K.a K.b (fun u v => r u v - 1) (2/1000)
    K.a_nonneg K.b_nonneg (by norm_num) hx hy f
  simp_rw [heq] at hs
  exact hs

end finiteKernel
end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {U : Type*} [Fintype U]

private theorem local_tail_total (p : ℕ) (hp : 10000 < p)
    (hU : Fintype.card U = p - 1) (n : U → ℝ)
    (hn : ∀ u, (p : ℝ) - 3 ≤ n u ∧ n u ≤ (p : ℝ) - 1) :
    ((p : ℝ) - 1) * (p - 3) ≤ ∑ u, n u ∧
      (∑ u, n u) ≤ ((p : ℝ) - 1) ^ 2 := by
  have hcard : (Fintype.card U : ℝ) = p - 1 := by
    rw [hU, Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · calc
      _ = ∑ _u : U, ((p : ℝ) - 3) := by rw [sum_const, nsmul_eq_mul, card_univ, hcard]
      _ ≤ _ := sum_le_sum fun u _ => (hn u).1
  · calc
      _ ≤ ∑ _u : U, ((p : ℝ) - 1) := sum_le_sum fun u _ => (hn u).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, hcard, sq]

/-- A single-coordinate marginal with at most three exceptional completion counts. -/
theorem local_tail_tv (p : ℕ) (hp : 10000 < p)
    (hU : Fintype.card U = p - 1) (n : U → ℝ)
    (hn : ∀ u, (p : ℝ) - 3 ≤ n u ∧ n u ≤ (p : ℝ) - 1)
    (hex : (univ.filter (fun u => n u ≠ (p : ℝ) - 3)).card ≤ 3)
    (S : Finset U) :
    |(∑ u ∈ S, n u) / (∑ u, n u) - (S.card : ℝ) / (p - 1)| ≤ 12 / (p : ℝ)^2 := by
  have hp' : 10000 < (p : ℝ) := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hp3 : 0 < (p : ℝ) - 3 := by linarith
  have hcard : (Fintype.card U : ℝ) = p - 1 := by
    rw [hU, Nat.cast_sub (by omega), Nat.cast_one]
  have hs : (S.card : ℝ) ≤ p - 1 := by
    rw [← hcard]
    exact_mod_cast card_le_univ S
  have hsum (s : Finset U) :
      0 ≤ (∑ u ∈ s, n u) - (s.card : ℝ) * (p - 3) ∧
      (∑ u ∈ s, n u) - (s.card : ℝ) * (p - 3) ≤ 6 := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine ⟨sum_nonneg fun u _ => sub_nonneg.mpr (hn u).1, ?_⟩
    calc
      _ ≤ ∑ u : U, (n u - ((p : ℝ) - 3)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun u _ _ => sub_nonneg.mpr (hn u).1
      _ = ∑ u ∈ univ.filter (fun u => n u ≠ (p : ℝ) - 3), (n u - ((p : ℝ) - 3)) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro u hu hu'
        simp only [mem_filter, hu, true_and, not_not] at hu'
        exact sub_eq_zero.mpr hu'
      _ ≤ ∑ _u ∈ univ.filter (fun u => n u ≠ (p : ℝ) - 3), (2 : ℝ) :=
        sum_le_sum fun u _ => by linarith [(hn u).2]
      _ ≤ 6 := by
        rw [sum_const, nsmul_eq_mul]
        have h : ((univ.filter (fun u => n u ≠ (p : ℝ) - 3)).card : ℝ) ≤ 3 :=
          by exact_mod_cast hex
        linarith
  obtain ⟨hl, hu⟩ := hsum univ
  rw [card_univ, hcard] at hl hu
  have htot := (local_tail_total p hp hU n hn).1
  have ht : 0 < ∑ u, n u := (mul_pos hp1 hp3).trans_le htot
  have hnum : |(∑ u ∈ S, n u) * ((p : ℝ) - 1) - S.card * (∑ u, n u)| ≤
      6 * ((p : ℝ) - 1) := by
    have hsc : 0 ≤ (S.card : ℝ) := by positivity
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_right (hsum S).1 hp1.le,
        mul_le_mul_of_nonneg_left hu hsc]
    · linarith [mul_le_mul_of_nonneg_right (hsum S).2 hp1.le,
        mul_le_mul_of_nonneg_left hl hsc]
  have hh : 6 * (p : ℝ)^2 ≤ 12 * (∑ u, n u) := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 8 by linarith) (show 0 ≤ (p : ℝ) by positivity)]
  rw [div_sub_div _ _ ht.ne' hp1.ne', abs_div, abs_of_pos (mul_pos ht hp1)]
  rw [mul_comm (∑ u, n u) (S.card : ℝ)]
  apply (div_le_div_iff₀ (mul_pos ht hp1) (by positivity : 0 < (p : ℝ)^2)).mpr
  linarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg (p : ℝ)),
    mul_le_mul_of_nonneg_right hh hp1.le]

/-- The pair-density bound also applies if the two marginals count
completions at different nodes. -/
theorem local_tail_ratio_bounds (p : ℕ) (hp : 10000 < p) (T x y : ℝ)
    (hT : ((p : ℝ) - 1) * (p - 3) ≤ T ∧ T ≤ ((p : ℝ) - 1)^2)
    (hx : (p : ℝ) - 3 ≤ x ∧ x ≤ (p : ℝ) - 1)
    (hy : (p : ℝ) - 3 ≤ y ∧ y ≤ (p : ℝ) - 1) :
    |T / (x*y) - 1| ≤ 6 / (p : ℝ) := by
  have hp' : 10000 < (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp3 : 0 < (p : ℝ) - 3 := by linarith
  have hxy := mul_pos (hp3.trans_le hx.1) (hp3.trans_le hy.1)
  have hl := mul_le_mul hx.1 hy.1 hp3.le (hp3.trans_le hx.1).le
  have hu := mul_le_mul hx.2 hy.2 (hp3.trans_le hy.1).le (by linarith)
  have hnum : |T - x*y| ≤ 4 * (p : ℝ) - 8 := by
    rw [abs_le]
    constructor <;> linarith [hT.1, hT.2]
  rw [div_sub_one hxy.ne', abs_div, abs_of_pos hxy, div_le_div_iff₀ hxy hp0]
  nlinarith [mul_le_mul_of_nonneg_right hnum hp0.le,
    mul_nonneg (show 0 ≤ (p : ℝ) - 14 by linarith) hp0.le]

theorem local_tail_ratio (p : ℕ) (hp : 10000 < p)
    (hU : Fintype.card U = p - 1) (n : U → ℝ)
    (hn : ∀ u, (p : ℝ) - 3 ≤ n u ∧ n u ≤ (p : ℝ) - 1)
    (u v : U) : |(∑ w, n w) / (n u * n v) - 1| ≤ 6 / (p : ℝ) :=
  local_tail_ratio_bounds p hp _ _ _ (local_tail_total p hp hU n hn) (hn u) (hn v)

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → Prop) [∀ u v, Decidable (R u v)]

def tailRows (u : U) : ℝ := ((univ.filter fun v => R u v).card : ℝ)
def tailCols (v : V) : ℝ := ((univ.filter fun u => R u v).card : ℝ)

omit [Fintype U] in
theorem tailRows_sum (u : U) : tailRows R u = ∑ v, if R u v then (1 : ℝ) else 0 := by
  simp [tailRows]

omit [Fintype V] in
theorem tailCols_sum (v : V) : tailCols R v = ∑ u, if R u v then (1 : ℝ) else 0 := by
  simp [tailCols]

theorem tailCols_total : ∑ v, tailCols R v = ∑ u, tailRows R u := by
  simp only [tailRows_sum, tailCols_sum]
  exact sum_comm

variable (p : ℕ) (hp : 10000 < p) (hU : Fintype.card U = p - 1)
    (hn : ∀ u, (p : ℝ) - 3 ≤ tailRows R u ∧ tailRows R u ≤ (p : ℝ) - 1)
    (hm : ∀ v, (p : ℝ) - 3 ≤ tailCols R v ∧ tailCols R v ≤ (p : ℝ) - 1)

include hp hU hn in
theorem tailRows_total_bounds :
    ((p : ℝ) - 1) * (p - 3) ≤ ∑ u, tailRows R u ∧
      (∑ u, tailRows R u) ≤ ((p : ℝ) - 1)^2 := by
  have he : (Fintype.card U : ℝ) = p - 1 := by
    rw [hU, Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · calc
      _ = ∑ _ : U, ((p : ℝ) - 3) := by rw [sum_const, nsmul_eq_mul, card_univ, he]
      _ ≤ _ := sum_le_sum fun u _ => (hn u).1
  · calc
      _ ≤ ∑ _ : U, ((p : ℝ) - 1) := sum_le_sum fun u _ => (hn u).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, he, sq]

include hp hU hn in
theorem tailRows_total_pos : 0 < ∑ u, tailRows R u := by
  have hp' : 10000 < (p : ℝ) := by exact_mod_cast hp
  exact lt_of_lt_of_le (mul_pos (by linarith) (by linarith))
    (tailRows_total_bounds R p hp hU hn).1

include hp hn in
omit [Fintype U] in
theorem tailRows_pos (u : U) : 0 < tailRows R u := by
  have hp' : 10000 < (p : ℝ) := by exact_mod_cast hp
  linarith [(hn u).1]

include hp hm in
omit [Fintype V] in
theorem tailCols_pos (v : V) : 0 < tailCols R v := by
  have hp' : 10000 < (p : ℝ) := by exact_mod_cast hp
  linarith [(hm v).1]

/-- The uniform joint distribution on admissible pairs, written as the
conditional kernel given the first coordinate and its two marginals. -/
noncomputable def tailKernel (p : ℕ) (hp : 10000 < p) (hU : Fintype.card U = p - 1)
    (hn : ∀ u, (p : ℝ) - 3 ≤ tailRows R u ∧ tailRows R u ≤ (p : ℝ) - 1)
    (hm : ∀ v, (p : ℝ) - 3 ≤ tailCols R v ∧ tailCols R v ≤ (p : ℝ) - 1) :
    finiteKernel U V where
  a u := tailRows R u / ∑ x, tailRows R x
  b v := tailCols R v / ∑ x, tailRows R x
  T u v := if R u v then 1 / tailRows R u else 0
  a_nonneg u := (div_pos (tailRows_pos R p hp hn u) (tailRows_total_pos R p hp hU hn)).le
  b_nonneg v := (div_pos (tailCols_pos R p hp hm v) (tailRows_total_pos R p hp hU hn)).le
  T_nonneg u v := by
    split
    · exact (one_div_pos.mpr (tailRows_pos R p hp hn u)).le
    · exact le_rfl
  a_sum := by rw [← sum_div, div_self (tailRows_total_pos R p hp hU hn).ne']
  b_sum := by rw [← sum_div, tailCols_total, div_self (tailRows_total_pos R p hp hU hn).ne']
  T_sum u := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change tailRows R u * (1 / tailRows R u) = 1
    rw [mul_one_div, div_self (tailRows_pos R p hp hn u).ne']
  marginal v := by
    rw [tailCols_sum, sum_div]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : R u v
    · rw [ite_eq_left h, ite_eq_left h]
      have hn' := tailRows_pos R p hp hn u
      have ht := tailRows_total_pos R p hp hU hn
      field_simp
    · simp [h]

theorem tailKernel_a_pos (u : U) : 0 < (tailKernel R p hp hU hn hm).a u :=
  div_pos (tailRows_pos R p hp hn u) (tailRows_total_pos R p hp hU hn)

theorem tailKernel_b_pos (v : V) : 0 < (tailKernel R p hp hU hn hm).b v :=
  div_pos (tailCols_pos R p hp hm v) (tailRows_total_pos R p hp hU hn)

theorem tailKernel_le (u : U) (v : V) :
    (tailKernel R p hp hU hn hm).T u v ≤
      (1 + 1/1000) * (tailKernel R p hp hU hn hm).b v := by
  have hp' : 10000 < (p : ℝ) := by exact_mod_cast hp
  have hn' := tailRows_pos R p hp hn u
  have hm' := tailCols_pos R p hp hm v
  have ht := tailRows_total_pos R p hp hU hn
  change (if R u v then 1 / tailRows R u else 0) ≤
    (1 + 1/1000) * (tailCols R v / ∑ x, tailRows R x)
  split
  · have hratio := local_tail_ratio_bounds p hp _ _ _ (tailRows_total_bounds R p hp hU hn)
      (hn u) (hm v)
    have hsmall : 6 / (p : ℝ) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by linarith : 0 < (p : ℝ))]
      linarith
    calc
      _ = ((∑ x, tailRows R x) / (tailRows R u * tailCols R v)) *
          (tailCols R v / ∑ x, tailRows R x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hratio).2])
        (div_pos hm' ht).le
  · exact mul_nonneg (by norm_num) (div_pos hm' ht).le

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem tail_tv_weighted {U : Type*} [Fintype U] (a f g : U → ℝ)
    (ha : ∀ u, 0 ≤ a u) (ha' : ∑ u, a u = 1)
    (ε : ℝ) (h : ∀ u, |f u - g u| ≤ ε) :
    |(∑ u, a u * f u) - (∑ u, a u * g u)| ≤ ε := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u, a u * ε := sum_le_sum fun u _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (ha u)]
      exact mul_le_mul_of_nonneg_left (h u) (ha u)
    _ = _ := by rw [← sum_mul, ha', one_mul]

/-- Total variation is subadditive on products. Only the intermediate
product `b ⊗ c` needs nonnegative normalized weights. -/
theorem tail_tv_prod {U V : Type*} [Fintype U] [Fintype V]
    (a b : U → ℝ) (c d : V → ℝ) (ε δ : ℝ)
    (hb : ∀ u, 0 ≤ b u) (hb' : ∑ u, b u = 1)
    (hc : ∀ v, 0 ≤ c v) (hc' : ∑ v, c v = 1)
    (hab : ∀ S : Finset U, |(∑ u ∈ S, a u) - (∑ u ∈ S, b u)| ≤ ε)
    (hcd : ∀ T : Finset V, |(∑ v ∈ T, c v) - (∑ v ∈ T, d v)| ≤ δ)
    (F : Finset (U × V)) :
    |(∑ p ∈ F, a p.1 * c p.2) - (∑ p ∈ F, b p.1 * d p.2)| ≤ ε + δ := by
  classical
  have cols (f : U → ℝ) :
      (∑ p ∈ F, f p.1 * c p.2) =
        ∑ v, c v * ∑ u ∈ univ.filter (fun u => (u, v) ∈ F), f u := by
    rw [← sum_ite_mem_eq F (fun p => f p.1 * c p.2), Fintype.sum_prod_type, sum_comm]
    simp only [sum_filter, mul_sum, mul_ite, mul_zero, mul_comm]
  have rows' (g : V → ℝ) :
      (∑ p ∈ F, b p.1 * g p.2) =
        ∑ u, b u * ∑ v ∈ univ.filter (fun v => (u, v) ∈ F), g v := by
    rw [← sum_ite_mem_eq F (fun p => b p.1 * g p.2), Fintype.sum_prod_type]
    simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  refine (abs_sub_le _ (∑ p ∈ F, b p.1 * c p.2) _).trans (add_le_add ?_ ?_)
  · rw [cols a, cols b]
    exact tail_tv_weighted c _ _ hc hc' ε (fun v => hab _)
  · rw [rows' c, rows' d]
    exact tail_tv_weighted b _ _ hb hb' δ (fun u => hcd _)

/-- Summing over all integers above the cutoff suffices for any finite
set of primes in the tail. -/
theorem tail_tv_sum (S : Finset ℕ) (hS : ∀ p ∈ S, 10000 < p) :
    (∑ p ∈ S, (12 : ℝ) / (p : ℝ)^2) ≤ 2 / 1000 := by
  let N := 10001 + S.sup id
  have hN : 10001 ≤ N := Nat.le_add_right _ _
  have hs : S ⊆ Ico 10001 N := by
    intro p hp
    have hi : p ≤ S.sup id := le_sup (f := id) hp
    have hl := hS p hp
    unfold N
    rw [mem_Ico]
    omega
  let f (p : ℕ) := (12 : ℝ) / ((p : ℝ) - 1)
  have hf : 0 ≤ f N := by
    have hn : 10001 ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg (by norm_num) (by linarith)
  calc
    _ ≤ ∑ p ∈ Ico 10001 N, (12 : ℝ) / (p : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico 10001 N, (f p - f (p+1)) := by
      refine sum_le_sum fun p hp => ?_
      have hp' : 10001 ≤ (p : ℝ) := by exact_mod_cast (mem_Ico.mp hp).1
      have h : 0 < (p : ℝ) - 1 := by linarith
      have h' : 0 < (p : ℝ) := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f 10001 - f N := by
      rw [sum_Ico_eq_sub _ hN, sum_range_sub', sum_range_sub']
      ring
    _ ≤ f 10001 := sub_le_self _ hf
    _ ≤ _ := by norm_num [f]

end BilateralAnchor

open Finset MeasureTheory
namespace BilateralAnchor

variable {U V : Type*} [Fintype U] [Fintype V]

theorem tailKernel_contracts (P : U → V → Prop) [∀ u v, Decidable (P u v)]
    (p : ℕ) (hp : 10000 < p) (hU : Fintype.card U = p-1)
    (hn : ∀ u, (p:ℝ)-3 ≤ tailRows P u ∧ tailRows P u ≤ (p:ℝ)-1)
    (hm : ∀ v, (p:ℝ)-3 ≤ tailCols P v ∧ tailCols P v ≤ (p:ℝ)-1) :
    (tailKernel P p hp hU hn hm).Contracts (2/1000) :=
  finiteKernel.contracts_of_domination _ (tailKernel_b_pos P p hp hU hn hm)
    (tailKernel_le P p hp hU hn hm)

variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]

omit [MeasurableSpace α] in
private theorem label_preimage (R : α → α → Prop) (p : α → U)
    (hp : ∀ s t, p s = p t → R s t) (A : Set α)
    (ha : ∀ s t, R s t → (s ∈ A ↔ t ∈ A)) :
    ∃ F : Finset U, A = {s | p s ∈ F} := by
  classical
  refine ⟨(p '' A).toFinset,?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_toFinset, Set.mem_image]
  exact ⟨fun h => ⟨s,h,rfl⟩, fun ⟨t,ht,he⟩ => (ha t s (hp _ _ he)).mp ht⟩

/-- It suffices to know the law on finite rectangles. Measurability of the
factor maps is not needed for this implication. -/
theorem finiteKernel.labelMix_of_contracts (K : finiteKernel U V) (hk : K.Contracts (2/1000))
    (ρ : Measure Ω) (R : α → α → Prop) (x y : Ω → α) (p : α → U) (q : α → V)
    (hp : ∀ s t, p s = p t → R s t) (hq : ∀ s t, q s = q t → R s t)
    (hl : ∀ (S : Finset U) (F : Finset V),
      ρ.real {w | p (x w) ∈ S ∧ q (y w) ∈ F} = ∑ u ∈ S, K.a u * ∑ v ∈ F, K.T u v) :
    labelMix ρ R x y := by
  intro A B _ _ hA hB
  obtain ⟨S,rfl⟩ := label_preimage R p hp A hA
  obtain ⟨F,rfl⟩ := label_preimage R q hq B hB
  have h₁ : ρ.real {w | p (x w) ∈ S} = ∑ u ∈ S, K.a u := by
    simpa only [mem_univ,and_true,K.T_sum,mul_one] using hl S univ
  have h₂ : ρ.real {w | q (y w) ∈ F} = ∑ v ∈ F, K.b v := by
    have hh := hl univ F
    simp only [mem_univ,true_and,mul_sum] at hh
    rw [sum_comm] at hh
    simpa only [K.marginal] using hh
  change ρ.real {w | p (x w) ∈ S ∧ q (y w) ∈ F} ≤
    ρ.real {w | p (x w) ∈ S} * ρ.real {w | q (y w) ∈ F} + 2/1000
  rw [h₁,h₂,hl]
  have h := tail_events K.a K.b K.T (2/1000) K.a_nonneg K.b_nonneg K.a_sum K.b_sum
    K.T_sum (by norm_num) hk S F
  linarith only [(abs_le.mp h).2]

end BilateralAnchor

open MeasureTheory Filter
open scoped symmDiff

namespace BilateralAnchor

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]

def labelApprox (ρ : Measure Ω) (R : α → α → Prop) (S : ℕ → α → α → Prop)
    (x : Ω → α) : Prop :=
  ∀ A : Set α, MeasurableSet A → (∀ s t, R s t → (s ∈ A ↔ t ∈ A)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ B : Set α, MeasurableSet B ∧
      (∀ s t, S k s t → (s ∈ B ↔ t ∈ B)) ∧ ρ.real (x ⁻¹' (A ∆ B)) < ε

variable {ρ : Measure Ω} [IsProbabilityMeasure ρ] {R : α → α → Prop}
  {S : ℕ → α → α → Prop} {x y : Ω → α}

omit [MeasurableSpace α] in
private theorem label_marginal_error {A B : Set α} {ε : ℝ}
    (h : ρ.real (x ⁻¹' (A ∆ B)) < ε) (D : Set Ω) :
    ρ.real (x ⁻¹' B) * ρ.real D ≤ ρ.real (x ⁻¹' A) * ρ.real D + ε := by
  have hs : x ⁻¹' B ⊆ x ⁻¹' A ∪ x ⁻¹' (A ∆ B) := by
    intro w hw
    by_cases ha : x w ∈ A
    · exact Or.inl ha
    · exact Or.inr (Or.inr ⟨hw, ha⟩)
  have hm := (measureReal_mono (μ := ρ) hs).trans (measureReal_union_le _ _)
  refine (mul_le_mul_of_nonneg_right hm measureReal_nonneg).trans ?_
  rw [add_mul]
  exact add_le_add_right ((mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
    h.le) _

/-- The discrepancy bound for approximating events passes to the limit with
the same constant, using only control of the two marginal symmetric differences. -/
theorem labelMix_limit (h : ∀ k, labelMix ρ (S k) x y)
    (hx : labelApprox ρ R S x) (hy : labelApprox ρ R S y) : labelMix ρ R x y := by
  intro A B ha hb hA hB
  by_contra! hbad
  let ε := (ρ.real (x ⁻¹' A ∩ y ⁻¹' B) -
    (ρ.real (x ⁻¹' A) * ρ.real (y ⁻¹' B) + 2/1000)) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  obtain ⟨k, ⟨U, hu, hU, hxu⟩, ⟨V, hv, hV, hyv⟩⟩ :=
    ((hx A ha hA ε he).and (hy B hb hB ε he)).exists
  have hs : x ⁻¹' A ∩ y ⁻¹' B ⊆ (x ⁻¹' U ∩ y ⁻¹' V) ∪
      (x ⁻¹' (A ∆ U) ∪ y ⁻¹' (B ∆ V)) := by
    rintro w ⟨h1, h2⟩
    by_cases h3 : x w ∈ U
    · by_cases h4 : y w ∈ V
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h4⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨h1, h3⟩))
  have hmass := (measureReal_mono (μ := ρ) hs).trans (measureReal_union_le _ _)
  have herr := (measureReal_union_le _ _).trans_lt (add_lt_add hxu hyv)
  have hmix := h k U V hu hv hU hV
  have h₁ := label_marginal_error hxu (y ⁻¹' V)
  have h₂ := label_marginal_error hyv (x ⁻¹' A)
  have htotal : ρ.real (x ⁻¹' A ∩ y ⁻¹' B) <
      ρ.real (x ⁻¹' A) * ρ.real (y ⁻¹' B) + 2/1000 + 4 * ε := by
    linarith only [hmass, herr, hmix, h₁, h₂]
  unfold ε at htotal
  linarith

end BilateralAnchor

open MeasureTheory Filter
open scoped symmDiff
namespace BilateralAnchor

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω] [TopologicalSpace α]
  [CompactSpace α] [T2Space α] [BorelSpace α] [SecondCountableTopology α]

theorem labelApprox_of_closed (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (R : α → α → Prop) (S : ℕ → α → α → Prop) (he : ∀ k, Equivalence (S k))
    (hm : ∀ i j, i ≤ j → ∀ s t, S j s t → S i s t)
    (hc : ∀ k, IsClosed {p : α × α | S k p.1 p.2})
    (hs : ∀ s t, (∀ k, S k s t) → R s t) (x : Ω → α) (hx : Measurable x) :
    labelApprox ρ R S x := by
  classical
  intro A ha hA ε hε
  let a := A.indicator (fun _ => (1 : ℤ))
  have hma : Measurable a := measurable_const.indicator ha
  have hi (s t : α) (h : ∀ k, S k s t) : a s = a t := by
    simp only [a, Set.indicator, hA s t (hs s t h)]
  let _ : IsProbabilityMeasure (ρ.map x) := 
    ⟨by rw [Measure.map_apply hx MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  filter_upwards [layer_approx_of_invariant (ρ.map x) S he hm hc a hi hma hε] with k hk
  obtain ⟨b,hb,hb',hsmall⟩ := hk
  let B := {s | b s = 1}
  have hB : MeasurableSet B := measurableSet_eq_fun hb measurable_const
  refine ⟨B,hB,fun s t hst => ?_,?_⟩
  · simp only [B, Set.mem_ofPred_eq, hb' s t hst]
  have hsub : A ∆ B ⊆ {s | b s ≠ a s} := by
    intro s hs
    change b s ≠ a s
    rcases hs with h|h
    · simpa only [a, Set.indicator_of_mem h.1] using (show b s ≠ 1 from h.2)
    · simp only [a, Set.indicator_of_notMem h.2, show b s = 1 from h.1, ne_eq, one_ne_zero,
        not_false_eq_true]
  refine lt_of_eq_of_lt ?_ ((measureReal_mono (μ := ρ.map x) hsub).trans_lt hsmall)
  rw [measureReal_def,measureReal_def,Measure.map_apply hx (ha.symmDiff hB)]

end BilateralAnchor
