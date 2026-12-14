import Mathlib

noncomputable section
namespace T342
open Finset
lemma estimate {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A] (x : V → ℚ) (L : ℚ)
    (hx : ∀ i, 0 < x i) (anti : ∀ i j, A i j → ¬ A j i)
    (row : ∀ i, (∑ j, if A i j then x j else 0) = L) :
    2 * L * (∑ i, x i) + (∑ i, x i ^ 2) ≤ (∑ i, x i)^2 := by
  classical
  let B := fun i j => if A i j then x i * x j else 0
  have count : (∑ i, ∑ j, B i j) = (∑ i, x i) * L := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← row i,mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases e : A i j <;> simp [B,e]
  have rev : (∑ i, ∑ j, B j i) = (∑ i, x i) * L := by rw [sum_comm,count]
  have low : (∑ i, ∑ j, (B i j + B j i + if i = j then x i ^ 2 else 0)) ≤
      ∑ i, ∑ j, x i * x j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases e : i = j
    · subst j
      have n : ¬ A i i := fun a => anti _ _ a a
      simp [B,n,sq]
    · by_cases a : A i j
      · simp [B,e,a,anti i j a]
      · by_cases b : A j i
        · simp [B,e,a,b,mul_comm]
        · simpa [B,e,a,b] using mul_nonneg (hx i).le (hx j).le
  have total : (∑ i, ∑ j, x i * x j) = (∑ i, x i)^2 := by
    simp only [← mul_sum,← sum_mul,sq]
  rw [total] at low
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, count, rev] at low
  linarith

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    (2 ≤ k → ∀ A x, Avoid A → Flat A x → 2 * Level x * Tot x + Sq x ≤ (Tot x)^2 ∧ 3 ≤ k)
) := by
  classical
  intro k V inst ne Rel Out Walk Avoid Vec Mass Tot Hit Act Flat Level Sq hk A x ha flat
  have anti (i j : V) (a : A i j) (b : A j i) : False := by
    apply ha i 2 (by decide) hk
    refine ⟨fun t => if t = 1 then j else i,rfl,rfl,?_⟩
    intro t ht
    interval_cases t
    · exact a
    · exact b
  have rows (i : V) : (∑ j, if A i j then x j else 0) = Level x := by
    rw [← sum_filter]
    change Hit A x i = (Tot x + 1) / (k : ℚ)
    apply (eq_div_iff (by exact_mod_cast (show k ≠ 0 by omega))).mpr
    have eq : (k : ℚ) * Hit A x i - Tot x = 1 := flat.2 i
    linarith
  have bound : 2 * Level x * Tot x + Sq x ≤ (Tot x)^2 :=
    estimate A x (Level x) flat.1 anti rows
  refine ⟨bound,?_⟩
  have tot : 0 < Tot x := sum_pos (fun i _ => flat.1 i) univ_nonempty
  have sn : 0 ≤ Sq x := sum_nonneg (fun i _ => sq_nonneg (x i))
  by_contra! h
  have eq : Level x = (Tot x + 1) / 2 := by
    change (Tot x + 1) / (k : ℚ) = _
    rw [show k = 2 by omega]
    norm_num
  rw [eq] at bound
  nlinarith

end T342
end

theorem Conjectures.CaccettaHaggkvist.WeightedOrientationGap : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    (2 ≤ k → ∀ A x, Avoid A → Flat A x → 2 * Level x * Tot x + Sq x ≤ (Tot x)^2 ∧ 3 ≤ k)
) := by
  classical
  exact T342.bound
