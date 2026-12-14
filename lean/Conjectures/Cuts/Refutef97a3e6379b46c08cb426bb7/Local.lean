import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridDefs

/-!
Local densities in the two grids. After fixing the first coordinate of
the low grid, the other two coordinates independently avoid a pair of
roots. In the high grid we count along the first coordinate instead.
-/

noncomputable section
namespace PreGcd
open Finset
open scoped Classical

namespace Local

private def ind (P : Prop) : ℝ := if P then 1 else 0

private lemma ind_or (P Q : Prop) :
    ind (P ∨ Q) = ind P + ind Q - ind P * ind Q := by
  by_cases h : P <;> simp [ind,h]

private lemma ind_sum {α : Type} [Fintype α] (a : α) :
    ∑ x : α, ind (x = a) = 1 := by simp [ind]

private lemma ind_two {α : Type} [Fintype α] (a b : α) :
    ∑ x : α, ind (x = a ∨ x = b) = 2 - ind (a = b) := by
  simp_rw [ind_or, sum_sub_distrib, sum_add_distrib, ind_sum]
  have e : (∑ x : α, ind (x = a) * ind (x = b)) = ind (a = b) := by
    rw [sum_eq_single a]
    · simp [ind]
    · intro x _ hx
      simp [ind,hx]
    · simp
  rw [e]
  ring

private lemma sum_pair {α : Type} [Fintype α] (F : α → α → ℝ) :
    (∑ x : Fin 2 → α, F (x 0) (x 1)) = ∑ y : α, ∑ z : α, F y z := by
  exact (Fintype.sum_equiv (finTwoArrowEquiv α) _ (fun a => F a.1 a.2) (fun _ => rfl)).trans
    (Fintype.sum_prod_type _)

private lemma sum_three {α : Type} [Fintype α] (F : α → α → α → ℝ) :
    (∑ x : Fin 3 → α, F (x 0) (x 1) (x 2)) = ∑ t : α, ∑ y : α, ∑ z : α, F t y z := by
  calc
    _ = ∑ a : α × (Fin 2 → α), F a.1 (a.2 0) (a.2 1) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 => α)).symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun t _ => sum_pair (F t)

variable {p : ℕ} [Fact p.Prime]

private lemma frac_eq {k : ℕ} (bad : (q : ℕ) → (Fin k → ZMod q) → Prop) :
    badFrac bad p = (∑ x, ind (bad p x)) / (p:ℝ)^k := by
  rw [badFrac, dite_eq_left (Fact.out : p.Prime)]
  simp only [ind, sum_boole]

private lemma sum_roots {d : ZMod p} (hd : d ≠ 0) (a b : ZMod p) :
    (∑ x : ZMod p, ind (d*x = a ∨ d*x = b)) = 2 - ind (a = b) := by
  exact
    ((Fintype.sum_equiv (Equiv.mulLeft₀ d hd)
      (fun x => ind (d*x = a ∨ d*x = b)) (fun x => ind (x = a ∨ x = b))
      (fun _ => rfl)).trans (ind_two a b))

private lemma sum_root {d : ZMod p} (hd : d ≠ 0) (a : ZMod p) :
    (∑ x : ZMod p, ind (d*x = a)) = 1 := by
  exact (Fintype.sum_equiv (Equiv.mulLeft₀ d hd) _ (fun x => ind (x = a))
      (fun _ => rfl)).trans (ind_sum a)

private lemma sum_root_le (d : ZMod p) :
    (∑ x : ZMod p, ind (d*x = -1)) ≤ 1 := by
  by_cases h : d = 0
  · have hn : (0:ZMod p) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
    simp [h,ind,hn]
  exact (sum_root h _).le

private lemma disjoint {m W : ℕ} (hc : m.Coprime W) (hW : (W:ZMod p) = 0) :
    (m:ZMod p) ≠ 0 := by
  exact fun e => Nat.not_coprime_of_dvd_of_dvd (Fact.out : p.Prime).one_lt
    ((ZMod.natCast_eq_zero_iff ..).mp e) ((ZMod.natCast_eq_zero_iff ..).mp hW) hc

private def row (d t : ZMod p) (y : ZMod p) : Prop := d*y = -1 ∨ d*y = t

private lemma low_fiber {d : ZMod p} (hd : d ≠ 0) (t : ZMod p) :
    (∑ y : ZMod p, ∑ z : ZMod p, ind (row d t y ∨ row d t z)) =
      (4*(p:ℝ)-4) - (2*p-3)*ind (t = -1) := by
  have he : ∑ y, ind (row d t y) = 2 - ind (t = -1) := by
    rw [show (t = -1) = (-1 = t) from propext eq_comm]
    exact sum_roots hd _ _
  simp_rw [ind_or, sum_sub_distrib, sum_add_distrib, ← mul_sum, he, sum_const,
    nsmul_eq_mul, card_univ, ZMod.card, ← sum_mul, ← mul_sum, he]
  unfold ind
  split <;> ring

private lemma low_count {d : ZMod p} (hd : d ≠ 0) (W : ZMod p) :
    (∑ x : Fin 3 → ZMod p, ind (d*x 1+1=0 ∨ d*x 2+1=0 ∨ W*x 0=d*x 1 ∨ W*x 0=d*x 2)) =
      (p:ℝ)*(4*p-4) - (2*p-3)*(∑ t : ZMod p, ind (W*t = -1)) := by
  calc
    _ = ∑ x : Fin 3 → ZMod p, ind (row d (W*x 0) (x 1) ∨ row d (W*x 0) (x 2)) := by
      refine sum_congr rfl fun x _ => congrArg ind (propext ?_)
      simp only [row, eq_neg_iff_add_eq_zero]
      grind
    _ = _ := by
      rw [sum_three (fun t y z => ind (row d (W*t) y ∨ row d (W*t) z))]
      simp_rw [low_fiber hd, sum_sub_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul, card_univ, ZMod.card]

      ring

private lemma low_zero {W : ZMod p} (hw : W ≠ 0) :
    (∑ x : Fin 3 → ZMod p, ind (W*x 0 = 0)) = (p:ℝ)^2 := by
  rw [sum_three (fun t _ _ => ind (W*t = 0))]
  simp only [sum_const, nsmul_eq_mul, card_univ, ZMod.card, ← mul_sum, sum_root hw]
  ring

private lemma frac_nonneg {k : ℕ} (bad : (q : ℕ) → (Fin k → ZMod q) → Prop) :
    0 ≤ badFrac bad p := by
  rw [badFrac, dite_eq_left (Fact.out : p.Prime)]
  positivity

end Local
open Local

theorem badLo_mass (W d : ℕ) (hd : d.Coprime W) : massCond 1 d (badFrac (badLo W d)) := by
  intro p hp h100
  let : Fact p.Prime := ⟨hp⟩
  have hp' : (100:ℝ) < p := by exact_mod_cast h100
  have hp0 : (0:ℝ) < p := by linarith
  refine ⟨frac_nonneg _, ?_⟩
  rw [frac_eq]
  unfold badLo
  by_cases hd' : (d:ZMod p) = 0
  · have hw : (W:ZMod p) ≠ 0 := fun hw => disjoint hd hw hd'
    simp only [hd', zero_mul, zero_add, one_ne_zero, false_or, or_self, low_zero hw]
    refine ⟨?_, fun h => (h ((ZMod.natCast_eq_zero_iff ..).mp hd')).elim⟩
    field_simp
    norm_num
  rw [low_count hd']
  have h₁ := sum_root_le (W:ZMod p)
  have h₀ : 0 ≤ ∑ x : ZMod p, ind ((W:ZMod p) * x = -1) :=
    sum_nonneg (fun _ _ => by unfold ind; split <;> norm_num)
  have h₂ : (0:ℝ) ≤ 2*p - 3 := by linarith
  constructor
  · field_simp
    linarith [mul_nonneg h₂ h₀]
  intro _
  have hn : ¬p ∣ 1 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one h)
  rw [ite_eq_right hn]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ h₂]


namespace Local
variable {p : ℕ} [Fact p.Prime]

private def vert (u v y : ZMod p) : Prop := u*y = -1 ∨ v*y = -1

private def fiber (W u v y : ZMod p) : ℝ :=
  ∑ t : ZMod p, ind (vert u v y ∨ W*t = u*y ∨ W*t = v*y)

private lemma hi_form (W u v : ZMod p) :
    (∑ x : Fin 2 → ZMod p, ind (u*x 1+1=0 ∨ v*x 1+1=0 ∨ W*x 0=u*x 1 ∨ W*x 0=v*x 1)) =
      ∑ y, fiber W u v y := by
  rw [sum_pair (fun t y => ind (u*y+1=0 ∨ v*y+1=0 ∨ W*t=u*y ∨ W*t=v*y)), sum_comm]
  simp only [fiber, vert, eq_neg_iff_add_eq_zero, or_assoc]

private lemma vert_le (u v : ZMod p) :
    (∑ y, ind (vert u v y)) ≤ 2 := by
  simp_rw [vert, ind_or, sum_sub_distrib, sum_add_distrib]
  have h : 0 ≤ ∑ y, ind (u*y = -1) * ind (v*y = -1) := by
    apply sum_nonneg
    intro y _
    unfold ind
    split_ifs <;> norm_num
  linarith [sum_root_le u, sum_root_le v]

private lemma vert_eq {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (∑ y, ind (vert u v y)) = 2 := by
  have e (y : ZMod p) : ind (u*y = -1) * ind (v*y = -1) = 0 := by
    by_cases hy : u*y = -1
    · have hy' : v*y ≠ -1 := by
        intro hv'
        have hn : y ≠ 0 := by
          intro h
          rw [h,mul_zero] at hy
          exact neg_ne_zero.mpr (one_ne_zero (α := ZMod p)) hy.symm
        exact huv (mul_right_cancel₀ hn (hy.trans hv'.symm))
      simp [ind,hy']
    simp [ind,hy]
  simp_rw [vert, ind_or, e, sub_zero, sum_add_distrib, sum_root hu, sum_root hv]
  norm_num

private lemma zero_count {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∑ y, fiber 0 u v y) = (p:ℝ) * ((∑ y, ind (vert u v y)) + 1) := by
  have e (y : ZMod p) : fiber 0 u v y =
      (p:ℝ) * (ind (vert u v y) + ind (y = 0)) := by
    by_cases hy : y = 0
    · simp [fiber, hy, ind, vert, ZMod.card]
    have he : 0 ≠ u*y := (mul_ne_zero hu hy).symm
    have he' : 0 ≠ v*y := (mul_ne_zero hv hy).symm
    simp [fiber, he, he', hy, ind, ZMod.card]
  simp_rw [e, ← mul_sum, sum_add_distrib, ind_sum]

private lemma full_fiber {W : ZMod p} (hw : W ≠ 0) (u v y : ZMod p) :
    (p-2 : ℝ) * ind (vert u v y) + 2 - ind (u*y = v*y) ≤ fiber W u v y ∧
      fiber W u v y ≤ (p:ℝ) * ind (vert u v y) + 2 := by
  by_cases hy : vert u v y
  · have hf : fiber W u v y = (p:ℝ) := by simp [fiber,hy,ind,ZMod.card]
    rw [hf]
    simp only [ind, ite_eq_left hy]
    split <;> constructor <;> linarith
  have hf : fiber W u v y = 2 - ind (u*y = v*y) := by
    simp only [fiber, hy, false_or]
    exact sum_roots hw _ _
  rw [hf]
  simp only [ind, ite_eq_right hy]
  split <;> constructor <;> linarith

private lemma full_le {W : ZMod p} (hw : W ≠ 0) (u v : ZMod p) :
    (∑ y, fiber W u v y) ≤ 4 * p := by
  refine (sum_le_sum fun y _ => (full_fiber hw u v y).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, ZMod.card]
  linarith [mul_le_mul_of_nonneg_left (vert_le u v) (Nat.cast_nonneg (α := ℝ) p)]

private lemma full_ge {W u v : ZMod p} (hw : W ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    4 * (p:ℝ) - 5 ≤ ∑ y, fiber W u v y := by
  have he (y : ZMod p) : (u*y = v*y) = (y = 0) := by
    exact propext ⟨fun h => by_contra fun h' => huv (mul_right_cancel₀ h' h),
      fun h => by rw [h, mul_zero, mul_zero]⟩
  refine le_trans ?_ (sum_le_sum fun y _ => (full_fiber hw u v y).1)
  simp_rw [he, sum_sub_distrib, ind_sum, sum_add_distrib, ← mul_sum, vert_eq hu hv huv,
    sum_const, nsmul_eq_mul, card_univ, ZMod.card]
  exact le_of_eq (by ring)

end Local


theorem badHi_mass (W u v : ℕ) (hu : u.Coprime W) (hv : v.Coprime W) (huv : u < v) :
    massCond W (u*v*(v-u)) (badFrac (badHi W u v)) := by
  intro p hp _
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine ⟨frac_nonneg _, ?_⟩
  rw [frac_eq]
  unfold badHi
  rw [hi_form]
  constructor
  · by_cases hw : (W:ZMod p) = 0
    · rw [hw, zero_count (disjoint hu hw) (disjoint hv hw)]
      field_simp
      linarith [vert_le (u:ZMod p) (v:ZMod p)]
    field_simp
    linarith [full_le hw (u:ZMod p) (v:ZMod p)]
  intro h
  simp only [hp.dvd_mul, not_or] at h
  have hu' : (u:ZMod p) ≠ 0 := fun e => h.1.1 ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hv' : (v:ZMod p) ≠ 0 := fun e => h.1.2 ((ZMod.natCast_eq_zero_iff ..).mp e)
  have huv' : (u:ZMod p) ≠ (v:ZMod p) := by
    intro e
    apply h.2
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub huv.le, e, sub_self]
  by_cases hw : p ∣ W
  · rw [ite_eq_left hw, (ZMod.natCast_eq_zero_iff ..).mpr hw, zero_count hu' hv',
      vert_eq hu' hv' huv']
    field_simp
    linarith
  rw [ite_eq_right hw]
  have hw' : (W:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hw
  field_simp
  linarith [full_ge hw' hu' hv' huv']

end PreGcd
