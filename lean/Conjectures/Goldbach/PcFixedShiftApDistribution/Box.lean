import Conjectures.Goldbach.PcFixedShiftApDistribution.Shift

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b h H u X : ℕ}

def value (b : ℕ) {h : ℕ} (x : Fin h → ℕ) := ∑ j : Fin h, x j * b ^ (j:ℕ)

theorem value_step (b : ℕ) (x : Fin (H+1) → ℕ) :
    value b x = x 0 + b * value b (fun i : Fin H => x i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ,pow_succ]
  ring

theorem value_lt (b : ℕ) (x : Fin h → ℕ) (hx : ∀ i, x i < b) : value b x < b^h := by
  induction h with
  | zero => simp [value]
  | succ H ih =>
    have h := ih (fun i : Fin H => x i.succ) (fun i => hx i.succ)
    have h' := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ] at h'
    rw [value_step,pow_succ']
    linarith [hx 0]

def box (u : ℕ) (lo hi : Fin (H+1) → ℕ) :=
  Fintype.piFinset (fun i => if i = 0 then {u} else Icc (lo i) (hi i))

def lengths (lo hi : Fin (H+1) → ℕ) (i : ℕ) :=
  if h : i < H then (Icc (lo (Fin.succ ⟨i,h⟩)) (hi (Fin.succ ⟨i,h⟩))).card else 0

theorem length_succ (lo hi : Fin (H+1) → ℕ) (i : Fin H) :
    lengths lo hi i = (Icc (lo i.succ) (hi i.succ)).card := by
  rw [lengths,dite_eq_left i.isLt]

theorem box_spec (lo hi : Fin (H+1) → ℕ) (hh : ∀ i, hi i < b) (hu : u ≤ hi 0)
    (x : Fin (H+1) → ℕ) (hx : x ∈ box u lo hi) :
    value b x < b*b^H ∧ Nat.ModEq b (value b x) u := by
  have h := Fintype.mem_piFinset.mp hx
  have hx0 : x 0 = u := by simpa using h 0
  constructor
  · rw [← pow_succ']
    apply value_lt
    intro i
    by_cases hi0 : i = 0
    · rw [hi0,hx0]; exact hu.trans_lt (hh 0)
    have h1 := h i
    rw [ite_eq_right hi0,mem_Icc] at h1
    exact h1.2.trans_lt (hh i)
  · rw [value_step,hx0]
    exact Nat.add_modulus_mul_modEq_iff.mpr .rfl

theorem ee_sum {α : Type} (s : Finset α) (f : α → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,ee_zero,prod_empty]
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,ee_add,ih]

theorem ee_digit (lo hi : ℕ) (x : ℝ) :
    ‖∑ j ∈ Icc lo hi, ee ((j:ℝ)*x)‖ =
      ((Icc lo hi).card:ℝ) * PCMom.G (Icc lo hi).card x := by
  let s := Icc lo hi
  by_cases h : s.card = 0
  · have he : Icc lo hi = ∅ := card_eq_zero.mp h
    rw [he,sum_empty,norm_zero,card_empty,Nat.cast_zero,zero_mul]
  have hn : (s.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have he : ∑ j ∈ s, ee ((j:ℝ)*x) =
      ee ((lo:ℝ)*x) * ∑ j ∈ range s.card, PCMom.e ((j:ℝ)*x) := by
    rw [mul_sum]
    symm
    refine sum_bij (fun i _ => lo+i) ?_ ?_ ?_ ?_
    · intro i hi'
      unfold s at *
      rw [mem_range,Nat.card_Icc] at hi'
      rw [mem_Icc]
      omega
    · intro i _ j _ hij
      omega
    · intro i hi'
      unfold s at *
      rw [mem_Icc] at hi'
      exact ⟨i-lo,mem_range.mpr (by rw [Nat.card_Icc]; omega),by omega⟩
    · intro i _
      rw [Nat.cast_add,add_mul,ee_add,PCMom.e,ee_spec]
  change ‖∑ j ∈ s, ee ((j:ℝ)*x)‖ = (s.card:ℝ) * PCMom.G s.card x
  rw [he,norm_mul,norm_ee,one_mul,PCMom.Geq,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem signal_prod (t : Fin h → Finset ℕ) (b X j : ℕ) :
    ‖signal (Fintype.piFinset t) (value b) X j‖ =
      ∏ i : Fin h, ‖∑ n ∈ t i, ee ((n:ℝ)*((b:ℝ)^(i:ℕ)*((j:ℝ)/X)))‖ := by
  let f := fun (i : Fin h) (n : ℕ) => ee ((n:ℝ)*((b:ℝ)^(i:ℕ)*((j:ℝ)/X)))
  have he : signal (Fintype.piFinset t) (value b) X j = conj (∏ i, ∑ n ∈ t i, f i n) := by
    rw [prod_univ_sum t f,map_sum,signal]
    refine sum_congr rfl fun x _ => ?_
    apply congrArg (conj : ℂ → ℂ)
    rw [value,Nat.cast_sum,mul_sum,ee_sum]
    refine prod_congr rfl fun i _ => ?_
    unfold f
    rw [Nat.cast_mul,Nat.cast_pow]
    congr 1
    ring
  rw [he,RCLike.norm_conj,norm_prod]

theorem box_signal (lo hi : Fin (H+1) → ℕ) (u : ℕ) (hb : 0 < b) (he : X = b*b^H) (j : ℕ) :
    ‖signal (box u lo hi) (value b) X j‖ =
      ((box u lo hi).card:ℝ) * A b (lengths lo hi) H (grid (b^H) j) := by
  unfold box
  rw [signal_prod,Fintype.card_piFinset,Nat.cast_prod,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [ite_true,sum_singleton,norm_ee,one_mul,card_singleton,Nat.cast_one,Fin.succ_ne_zero,
    ite_false]
  unfold A grid
  rw [← Fin.prod_univ_eq_prod_range,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [length_succ,ee_digit,Fin.val_succ,pow_succ,mul_assoc,← grid_eq hb he]

end PCDist
