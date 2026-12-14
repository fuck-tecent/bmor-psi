import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTreeCore
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPeel

/-!
SPDX-License-Identifier: Apache-2.0

At a fixed mesh there are finitely many outgoing edges at every node.
One may therefore take large enough even targets separately at every
leaf, with no uniformity in the mesh or in the length of a path.
-/

noncomputable section
namespace WuChen.Leaf
open Finset Filter Mesh WuChen.Tree Peel WangSieve

def Major (f : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → f N ≤ (C + ε) * base N

theorem Major.zero : Major (fun _ => 0) 0 := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 1] with N hN _
  exact mul_nonneg (by simpa using hε.le) (base_pos universal_half hN).le

theorem Major.add {f g : ℕ → ℝ} {C D : ℝ} (hf : Major f C) (hg : Major g D) :
    Major (fun N => f N + g N) (C + D) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with N h₁ h₂ he
  exact (add_le_add (h₁ he) (h₂ he)).trans_eq (by ring)

theorem Major.scale {f : ℕ → ℝ} {C r : ℝ} (hf : Major f C) (hr : 0 < r) :
    Major (fun N => r * f N) (r * C) := by
  intro ε hε
  filter_upwards [hf _ (div_pos hε hr)] with N h he
  refine (mul_le_mul_of_nonneg_left (h he) hr.le).trans_eq ?_
  rw [← mul_assoc, mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']

theorem Major.sum (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ i ∈ S, Major (f i) (g i)) :
    Major (fun N => ∑ i ∈ S, f i N) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Major.zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i S)).add
      (ih fun j hj => hf j (mem_insert_of_mem hj))

def test (n N : ℕ) (xs : List ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Ico 1 N with Odd k, ArithmeticFunction.vonMangoldt k *
    ((xs.map (X n N (N-k))).prod * f (N-k))

theorem test_zero (n N : ℕ) (xs : List ℕ) : test n N xs (fun _ => 0) = 0 := by
  simp [test]

theorem test_sum (n N : ℕ) (xs : List ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    test n N xs (fun m => ∑ i ∈ S, f i m) = ∑ i ∈ S, test n N xs (f i) := by
  unfold test
  simp only [mul_sum]
  exact sum_comm

theorem test_add (n N : ℕ) (xs : List ℕ) (f g : ℕ → ℝ) :
    test n N xs (fun m => f m + g m) = test n N xs f + test n N xs g := by
  simp only [test,mul_add,sum_add_distrib]

theorem test_snoc (n N : ℕ) (xs : List ℕ) (i : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    test n N xs (fun m => X n N m i * r * f m) = r * test n N (xs ++ [i]) f := by
  unfold test
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton]
  ring

theorem children (n : ℕ) (xs : List ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (g : ℕ → ℝ)
    (hf : ∀ i ∈ S, Major (fun N => test n N (xs ++ [i]) (f N i))
      (g i * ((xs ++ [i]).map (wt n)).prod)) :
    Major (fun N => test n N xs (fun m =>
      ∑ i ∈ S, X n N m i * rate n xs i * f N i m))
      ((∑ i ∈ S, wt n i * rate n xs i * g i) * (xs.map (wt n)).prod) := by
  simp only [test_sum,test_snoc,sum_mul]
  apply Major.sum
  intro i hi
  have h := (hf i hi).scale (rate_pos n i xs)
  simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton] at h
  convert h using 1
  ring

theorem layers (n j : ℕ) (f : ℕ → ℕ → List ℕ → ℝ) (g : List ℕ → ℝ)
    (hf : ∀ xs, xs.length = j → Active n xs →
      Major (fun N => test n N xs (fun m => f N m xs)) (g xs * (xs.map (wt n)).prod)) :
    Major (fun N => ∑ k ∈ Ico 1 N with Odd k, ArithmeticFunction.vonMangoldt k *
      layer n (X n N (N-k)) j (f N (N-k))) (layer n (wt n) j g) := by
  induction j generalizing f g with
  | zero =>
    simpa only [layer,test,List.map_nil,List.prod_nil,one_mul,mul_one] using hf [] rfl (root n)
  | succ j ih =>
    simp only [layer]
    refine ih (fun N m xs => ∑ i ∈ live n xs, X n N m i * rate n xs i * f N m (xs ++ [i]))
      (fun xs => ∑ i ∈ live n xs, wt n i * rate n xs i * g (xs ++ [i])) ?_
    intro xs hlen s
    exact children n xs (live n xs) (fun N i m => f N m (xs ++ [i]))
      (fun i => g (xs ++ [i])) (fun i hi => hf _ (by simp [hlen]) (s.live hi))

end WuChen.Leaf
end
