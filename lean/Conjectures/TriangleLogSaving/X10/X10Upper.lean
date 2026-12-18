import Conjectures.TriangleLogSaving.X10.X10Part
import Conjectures.TriangleLogSaving.X10.X10Mass

namespace X10
namespace Upper
open Finset Polynomial

lemma cum_est (a M b s : ℕ) (hb : 0 < b) (hM : M = 2^a * b)
    (hs : 8 * 2^a < s) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 2/(M:ℝ))
    (hm : ∀ j ≤ s, (∑ i ∈ range (2*M), u i * (i:ℝ)^j) = 0) :
    |cum u M| ≤ 256 * (b:ℝ) / M := by
  have hM' : 0 < M := by rw [hM]; positivity
  have hz : (∑ i ∈ range (2*M), cum u i * (kern a M).eval (i:ℝ)) = 0 := by
    refine pol_zero _ (8*2^a) _ (fun j hj => cum_zero _ _ _ hm j (hj.trans_lt hs))
      _ (deg_kern _ _)
  have hW := weight a M b hb hM
  have hW' : 0 ≤ ∑ i ∈ range (2*M), (kern a M).eval (i:ℝ) :=
    le_trans (by positivity) hW
  have hmain : |cum u M| * ((b:ℝ)/8) ≤ 16*(b:ℝ)^2 * (2/M) := by
    calc
      _ ≤ |cum u M| * (∑ i ∈ range (2*M), (kern a M).eval (i:ℝ)) :=
        mul_le_mul_of_nonneg_left hW (abs_nonneg _)
      _ = |∑ i ∈ range (2*M), (cum u M - cum u i) * (kern a M).eval (i:ℝ)| := by
        simp_rw [sub_mul,sum_sub_distrib,hz,sub_zero,← mul_sum,abs_mul,abs_of_nonneg hW']
      _ ≤ ∑ i ∈ range (2*M), |(i:ℝ)-M| * (kern a M).eval (i:ℝ) * (2/M) := by
        apply (abs_sum_le_sum_abs _ _).trans
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (kern_nn _ _ _), abs_sub_comm,
          mul_right_comm |(i:ℝ)-M|]
        exact mul_le_mul_of_nonneg_right (cum_lip _ hu M i) (kern_nn _ _ _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (width a M b hb hM) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (b:ℝ)/8)
  exact hmain.trans_eq (by ring)

lemma all_sum {M : ℕ} (f : Fin M → Fin M → ℝ) :
    (∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), ∑ x : Fin M, ∑ y : Fin M,
      if (x.val:ℤ)-y.val = k then f x y else 0) = ∑ x, ∑ y, f x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hm : (x.val:ℤ) - y.val ∈ Icc (-(M:ℤ)) (M:ℤ) := mem_Icc.mpr (by omega)
  simp [sum_ite_eq,hm]

lemma raw_moment {M : ℕ} (P Q : Fin M → Fin M → ℝ) (j : ℕ) (v : ℝ) (hv : v ≠ 0)
    (h : ∀ k : ℤ,
      (∑ x, ∑ y, if (x.val:ℤ) - y.val = k then P x y *
        (((x.val:ℝ) + y.val)/v)^j else 0) =
      ∑ x, ∑ y, if (x.val:ℤ) - y.val = k then Q x y *
        (((x.val:ℝ) + y.val)/v)^j else 0) :
    (∑ i ∈ range (2*M), atom (fun x y => P x y - Q x y) i * (i:ℝ)^j) = 0 := by
  have hs := sum_congr (s₁ := Icc (-(M:ℤ)) (M:ℤ)) rfl (fun k _ => h k)
  rw [all_sum,all_sum] at hs
  simp_rw [div_pow,← mul_div_assoc,← sum_div] at hs
  have he := (div_left_inj₀ (pow_ne_zero j hv)).mp hs
  rw [atom_eval _ (fun i => (i:ℝ)^j)]
  simp_rw [Nat.cast_add,sub_mul,sum_sub_distrib,he,sub_self]

lemma c_diff {M : ℕ} (P Q : Fin M → Fin M → ℝ) :
    (∑ x, ∑ y, if x.val + y.val < M then P x y else 0) -
      (∑ x, ∑ y, if x.val + y.val < M then Q x y else 0) =
      cum (atom (fun x y => P x y - Q x y)) M := by
  rw [atom_cum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp

lemma integer_est (a M b s : ℕ) (hb : 0 < b) (hM : M = 2^a * b)
    (hs : 8 * 2^a < s)
    (P Q : Fin M → Fin M → ℝ)
    (hp : ∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/(M:ℝ)^2)
    (hq : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 2/(M:ℝ)^2)
    (hm : ∀ k : ℤ, ∀ j ≤ s,
      (∑ x, ∑ y, if (x.val:ℤ) - y.val = k then P x y *
        (((x.val:ℝ) + y.val)/(2*M))^j else 0) =
      ∑ x, ∑ y, if (x.val:ℤ) - y.val = k then Q x y *
        (((x.val:ℝ) + y.val)/(2*M))^j else 0) :
    |(∑ x, ∑ y, if x.val + y.val < M then P x y else 0) -
      (∑ x, ∑ y, if x.val + y.val < M then Q x y else 0)| ≤ 256 * (b:ℝ) / M := by
  have hM' : 0 < M := by rw [hM]; positivity
  rw [c_diff]
  apply cum_est a M b s hb hM hs
  · refine atom_bound hM' _ (fun x y => ?_)
    apply abs_le.mpr
    constructor <;> linarith only [(hp x y).1,(hp x y).2,(hq x y).1,(hq x y).2]
  · intro j hj
    exact raw_moment P Q j (2*M) (by positivity) (fun k => hm k j hj)

end Upper

open Finset

theorem upper (r : ℕ) (hr : 40 ≤ r) :
    let M := (2:ℕ)^(10*r)
    let moment := fun (P : Fin M → Fin M → ℝ) (k : ℤ) (j : ℕ) =>
      ∑ x, ∑ y, if (x.val:ℤ) - y.val = k then P x y *
        (((x.val:ℝ) + y.val)/(2*(2:ℝ)^(10*r)))^j else 0
    let F := fun (P : Fin M → Fin M → ℝ) =>
      ∑ x, ∑ y, if x.val + y.val < M then P x y else 0
    ∀ P Q : Fin M → Fin M → ℝ,
      (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^(10*r))^2) →
      (∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 2/((2:ℝ)^(10*r))^2) →
      (∀ k, ∀ j ≤ 2049*2^(2*r), moment P k j = moment Q k j) →
      |F P - F Q| ≤ 1/(2:ℝ)^(2*r) := by
  intro M moment F P Q hp hq hm
  let a := 2*r + 8
  let b := (2:ℕ)^(10*r-a)
  have hb : 0 < b := by unfold b; positivity
  have hM : M = 2^a * b := by
    unfold M b
    rw [← pow_add, Nat.add_sub_of_le (show a ≤ 10*r by unfold a; omega)]
  have hc : (M:ℝ) = (2:ℝ)^(10*r) := by unfold M; push_cast; rfl
  have hs : 8 * 2^a < 2049*2^(2*r) := by
    unfold a
    rw [pow_add]
    have : 0 < 2^(2*r) := by positivity
    omega
  have hrhs : 256*(b:ℝ)/M = 1/(2:ℝ)^(2*r) := by
    have hm' : (M:ℝ) = (2:ℝ)^(2*r) * 256 * b := by
      rw [hM,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      unfold a
      rw [pow_add]
      norm_num
    rw [hm']
    field_simp
  apply le_trans _ hrhs.le
  refine Upper.integer_est _ _ _ _ hb hM hs P Q ?_ ?_ ?_
  · rwa [hc]
  · rwa [hc]
  · rw [hc]
    exact hm

end X10
