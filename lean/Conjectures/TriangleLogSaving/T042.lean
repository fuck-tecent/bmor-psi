import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
open scoped ComplexConjugate

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.T042 : (∀ (M L Q : ℕ) (b : Fin L → Fin M → ℂ),
  5 ≤ Q →
  let phase : (Fin M → Fin Q) → Fin M → ℂ := fun φ j =>
    Complex.exp (Complex.I * ((2 * Real.pi * (φ j).1 / (Q : ℝ) : ℝ) : ℂ))
  let E : ((Fin M → Fin Q) → ℝ) → ℝ := fun F =>
    (1 / ((Q : ℝ) ^ M)) * ∑ φ : Fin M → Fin Q, F φ
  let P2 : Fin L → ℝ := fun l => ∑ j : Fin M, ‖b l j‖ ^ 4
  let Z : Fin L → (Fin M → Fin Q) → ℝ := fun l φ =>
    ‖∑ j : Fin M, (b l j) ^ 2 * (phase φ j) ^ 2‖ ^ 2 / P2 l
  let covFormula : Fin L → Fin L → ℝ := fun l m =>
    (‖∑ j : Fin M, (b l j) ^ 2 * (starRingEnd ℂ (b m j)) ^ 2‖ ^ 2 -
      ∑ j : Fin M, ‖b l j‖ ^ 4 * ‖b m j‖ ^ 4) / (P2 l * P2 m)
  (∀ l : Fin L, 0 < P2 l) →
  (∀ l m : Fin L, E (fun φ => (Z l φ - 1) * (Z m φ - 1)) = covFormula l m) ∧
  (∀ w : Fin L → ℝ, (∑ l : Fin L, w l) = 1 →
    E (fun φ => ((∑ l : Fin L, w l * Z l φ) - 1) ^ 2)
      = ∑ l : Fin L, ∑ m : Fin L, w l * w m * covFormula l m) ∧
  (∀ l m : Fin L, (∀ j : Fin M, b l j = 0 ∨ b m j = 0) → covFormula l m = 0)) := by
  intro M L Q b hQ phase E P Z C hp
  have hq : Q ≠ 0 := by omega
  let _ : NeZero Q := ⟨hq⟩
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / Q)
  have root (n : ℕ) : z ^ n = 1 ↔ Q ∣ n := by
    unfold z
    rw [← Complex.exp_nat_mul, show (n:ℂ) * (2 * Real.pi * Complex.I / Q) =
      2 * Real.pi * Complex.I * n / Q by ring]
    exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hq
  have zq : z ^ Q = 1 := (root Q).mpr (dvd_refl _)
  have z2 : z ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) ((root 2).mp h)
    omega
  have z4 : z ^ 4 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 4) ((root 4).mp h)
    omega
  have pv (φ : Fin M → Fin Q) (i) : phase φ i = z ^ (φ i).val := by
    unfold phase z
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have pn (φ : Fin M → Fin Q) (i) : ‖phase φ i‖ = 1 := by
    unfold phase
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let U := (univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2)
  let X := fun (p : Fin M × Fin M) (φ : Fin M → Fin Q) =>
    phase φ p.1 ^ 2 * conj (phase φ p.2 ^ 2)
  let δ := fun i : Fin M => fun j : Fin M => if j = i then (⟨1,by omega⟩ : Fin Q) else 0
  have shift (φ : Fin M → Fin Q) (i j) :
      phase (φ + δ i) j = phase φ j * (if j = i then z else 1) := by
    rw [pv,pv, Pi.add_apply, Fin.val_add, ← pow_eq_pow_mod _ zq, pow_add]
    by_cases e : j = i <;> simp [δ,e]
  have orth (p : Fin M × Fin M) (a : p ∈ U) (q : Fin M × Fin M) (d : q ∈ U) :
      (∑ φ, X p φ * conj (X q φ)) = if p = q then (Q:ℂ)^M else 0 := by
    by_cases e : p = q
    · subst q
      have h (φ) : X p φ * conj (X p φ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [X,pn]
      simp [h]
    rw [ite_eq_right e]
    have ha : p.1 ≠ p.2 := (mem_filter.mp a).2
    have hd : q.1 ≠ q.2 := (mem_filter.mp d).2
    obtain ⟨i,h1,h2,h3⟩ : ∃ i, p.2 ≠ i ∧ q.1 ≠ i ∧ (p.1 = i ∨ q.2 = i) := by
      by_cases eq : p.1 = q.1
      · exact ⟨q.2,fun f => e (Prod.ext eq f),hd,Or.inr rfl⟩
      · exact ⟨p.1,ha.symm,Ne.symm eq,Or.inl rfl⟩
    let r := (if p.1 = i then z else 1)^2 * (if q.2 = i then z else 1)^2
    have hr : r ≠ 1 := by
      by_cases u : p.1 = i
      · by_cases v : q.2 = i
        · simpa [r,u,v,← pow_add] using z4
        · simpa [r,u,v] using z2
      · simpa [r,u,h3.resolve_left u] using z2
    let F := fun φ => X p φ * conj (X q φ)
    have hf : r * ∑ φ, F φ = 1 * ∑ φ, F φ := by
      rw [one_mul, mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (δ i)) F)
      apply sum_congr rfl
      intro φ _
      change r * F φ = F (φ + δ i)
      simp only [F, X,shift,ite_eq_right h1,ite_eq_right h2,mul_one,map_mul,starRingEnd_self_apply,r]
      ring
    exact (mul_eq_mul_right_iff.mp hf).resolve_left hr
  have parseval (f g : Fin M × Fin M → ℂ) :
      (∑ φ, (∑ p ∈ U, f p * X p φ) * conj (∑ q ∈ U, g q * X q φ)) =
      (Q:ℂ)^M * ∑ p ∈ U, f p * conj (g p) := by
    simp only [map_sum,sum_mul]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro p a
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ q ∈ U, (f p * conj (g q)) * (if p = q then (Q:ℂ)^M else 0) := by
        apply sum_congr rfl
        intro q d
        rw [← orth p a q d,mul_sum]
        apply sum_congr rfl
        intro φ _
        rw [map_mul]
        ring
      _ = _ := by simp [a,mul_comm]
  have expand (f : Fin M → ℂ) :
      ((‖∑ i, f i‖ ^ 2 - ∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ U, f p.1 * conj (f p.2) := by
    let H := fun p : Fin M × Fin M => f p.1 * conj (f p.2)
    have diag : (∑ p : Fin M × Fin M with p.1 = p.2, H p) =
        ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_filter, Fintype.sum_prod_type]
      simp [H,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sub,← diag,sub_eq_iff_eq_add,add_comm]
    change _ = _ + ∑ p : Fin M × Fin M with ¬p.1 = p.2, H p
    rw [sum_filter_add_sum_filter_not, Fintype.sum_prod_type,
      ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp only [H,mul_sum]
  let A (l : Fin L) (p : Fin M × Fin M) :=
    b l p.1 ^ 2 * conj (b l p.2 ^ 2) / (P l : ℂ)
  have center (l : Fin L) (φ : Fin M → Fin Q) :
      ((Z l φ - 1 : ℝ) : ℂ) = ∑ p ∈ U, A l p * X p φ := by
    let f := fun j => b l j ^ 2 * phase φ j ^ 2
    have h : (∑ j, ‖f j‖ ^ 2) = P l := by
      apply sum_congr rfl
      intro j _
      simp [f,norm_mul,norm_pow,pn,← pow_mul]
    have he := expand f
    rw [h] at he
    change ((‖∑ j, f j‖ ^ 2 / P l - 1 : ℝ) : ℂ) = _
    rw [div_sub_one (hp l).ne',Complex.ofReal_div,he,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro p _
    simp only [A,f,X,map_mul]
    ring
  have co (l m : Fin L) : E (fun φ => (Z l φ - 1) * (Z m φ - 1)) = C l m := by
    apply Complex.ofReal_injective
    unfold E
    rw [Complex.ofReal_mul,Complex.ofReal_sum]
    have ec (φ) : (((Z l φ - 1) * (Z m φ - 1) : ℝ) : ℂ) =
        (∑ p ∈ U, A l p * X p φ) * conj (∑ p ∈ U, A m p * X p φ) := by
      rw [← center,← center,Complex.conj_ofReal,Complex.ofReal_mul]
    simp_rw [ec]
    rw [parseval,Complex.ofReal_div, Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_natCast,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
    let g := fun i => b l i ^ 2 * conj (b m i) ^ 2
    have h : (∑ i, ‖g i‖ ^ 2) = ∑ i, ‖b l i‖ ^ 4 * ‖b m i‖ ^ 4 := by
      apply sum_congr rfl
      intro i _
      simp only [g,norm_mul,norm_pow,RCLike.norm_conj,mul_pow,← pow_mul]
    have he := expand g
    rw [h] at he
    unfold C
    rw [Complex.ofReal_div,he,div_eq_mul_inv,sum_mul,Complex.ofReal_mul]
    apply sum_congr rfl
    intro p _
    simp only [g,A,map_div₀,map_mul,map_pow,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  refine ⟨co,?_,?_⟩
  · intro w hw
    have ex (F : Fin L → (Fin M → Fin Q) → ℝ) :
        E (fun φ => ∑ i, F i φ) = ∑ i, E (F i) := by
      unfold E
      rw [sum_comm,mul_sum]
    have eq (φ) : ((∑ l, w l * Z l φ) - 1) ^ 2 =
        ∑ l, ∑ m, w l * w m * ((Z l φ - 1) * (Z m φ - 1)) := by
      have h : (∑ l, w l * Z l φ) - 1 = ∑ l, w l * (Z l φ - 1) := by
        simp [mul_sub,sum_sub_distrib,hw]
      rw [h,pow_two,sum_mul]
      apply sum_congr rfl
      intro l _
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    simp_rw [eq]
    rw [ex]
    apply sum_congr rfl
    intro l _
    rw [ex]
    apply sum_congr rfl
    intro m _
    rw [← co]
    unfold E
    rw [← mul_sum]
    ring
  · intro l m h
    have h1 (i) : b l i ^ 2 * conj (b m i) ^ 2 = 0 := by
      rcases h i with t|t <;> simp [t]
    have h2 (i) : ‖b l i‖ ^ 4 * ‖b m i‖ ^ 4 = 0 := by
      rcases h i with t|t <;> simp [t]
    simp [C,h1,h2]
