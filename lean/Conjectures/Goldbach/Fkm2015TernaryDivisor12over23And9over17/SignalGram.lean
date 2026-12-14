import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Signal

/-! Isolate the simultaneous exceptional projective row at the zero shift.
The auxiliary modulus and coefficient bound may vary with the row. -/
noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau
open scoped ComplexConjugate

private theorem norm_gram {ι : Type*} (I : Finset ι) (S : Finset ℕ)
    (α : ι → ℂ) (F : ι → ℕ → ℂ) :
    (∑ w ∈ S, ‖∑ i ∈ I, α i * F i w‖^2) ≤
      ∑ i ∈ I, ∑ j ∈ I, ‖α i‖ * ‖α j‖ * ‖∑ w ∈ S, F i w * conj (F j w)‖ := by
  let a (w : ℕ) := ∑ i ∈ I, α i * F i w
  have hh : ((∑ w ∈ S, ‖a w‖^2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, (α i * conj (α j)) * ∑ w ∈ S, F i w * conj (F j w) := by
    simp only [mul_sum]
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
    unfold a
    simp only [map_sum, map_mul, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h := congrArg norm hh
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  refine h.le.trans ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
  exact (norm_sum_le _ _).trans_eq
    (sum_congr rfl fun _ _ => by rw [norm_mul,norm_mul,RCLike.norm_conj])


private theorem row_trivial {p : ℕ} [Fact p.Prime] (u l j v k i t : ZMod p) :
    ‖∑ r : ZMod p, traceRow u l j r * conj (traceRow v k i (r+t))‖ ≤ 4 * (p:ℝ)^2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod p, 4 * (p:ℝ) := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul,RCLike.norm_conj]
      refine (mul_le_mul (norm_traceRow _ _ _ _) (norm_traceRow _ _ _ _)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
      ring
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; ring

theorem signal_pair (hc : CorrBound) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {p c d : ℕ} [Fact p.Prime] [NeZero c] [NeZero d]
      {u l v k : ZMod p} (j i : ZMod p) (x : ZMod c) (y : ZMod d) (A : ℕ),
      u ≠ 0 → l ≠ 0 → v ≠ 0 → k ≠ 0 →
      ‖∑ w ∈ Icc 1 A, signal u l j x w * conj (signal v k i y w)‖ ≤
        C * p * Real.sqrt p * (∑ t : ZMod p, massTone t x y A) +
        (if u*k = v*l ∧ u*i = v*j then 4 * (p:ℝ)^2 * massTone (0:ZMod p) x y A else 0) := by
  obtain ⟨C,hC,h⟩ := row_corr hc
  refine ⟨C,hC,?_⟩
  intro p c d _ _ _ u l v k j i x y A hu hl hv hk
  let E := if u*k = v*l ∧ u*i = v*j then 4 * (p:ℝ)^2 * massTone (0:ZMod p) x y A else 0
  have hE : 0 ≤ E := by unfold E massTone; split <;> positivity
  rw [signal_correlation]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t : ZMod p, (C * p * Real.sqrt p * massTone t x y A + if t = 0 then E else 0) := by
      refine sum_le_sum fun t _ => ?_
      rw [norm_mul, mul_comm]
      by_cases he : t = 0 ∧ u*k = v*l ∧ u*i = v*j
      · obtain ⟨rfl,h₁,h₂⟩ := he
        rw [ite_eq_left rfl]
        apply le_add_of_nonneg_of_le (by unfold massTone; positivity)
        rw [show E = 4 * (p:ℝ)^2 * massTone (0:ZMod p) x y A from ite_eq_left ⟨h₁,h₂⟩]
        exact mul_le_mul_of_nonneg_right (row_trivial _ _ _ _ _ _ _) (norm_nonneg _)
      · apply le_add_of_le_of_nonneg _ (by split <;> simp [hE])
        have hor : t ≠ 0 ∨ u*k ≠ v*l ∨ u*i ≠ v*j := by tauto
        exact mul_le_mul_of_nonneg_right (h j i t hu hl hv hk hor) (norm_nonneg _)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ _)]

theorem signal_gram (hc : CorrBound) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {p : ℕ} [Fact p.Prime] {ι : Type*} (I : Finset ι) {c : ι → ℕ} [∀ a, Fact (c a).Prime]
      (u l j : ι → ZMod p) (x : ∀ a, ZMod (c a)) (A : ℕ) (β : ι → ℂ) (B : ι → ℝ),
      (∀ a ∈ I, u a ≠ 0) → (∀ a ∈ I, l a ≠ 0) → (∀ a ∈ I, ‖β a‖ ≤ B a) →
      (∑ w ∈ Icc 1 A, ‖∑ a ∈ I, β a * signal (u a) (l a) (j a) (x a) w‖^2) ≤
        ∑ a ∈ I, ∑ b ∈ I, B a * B b *
          (C * p * Real.sqrt p * (∑ t : ZMod p, massTone t (x a) (x b) A) +
           if u a*l b = u b*l a ∧ u a*j b = u b*j a then
             4 * (p:ℝ)^2 * massTone (0:ZMod p) (x a) (x b) A else 0) := by
  obtain ⟨C,hC,h⟩ := signal_pair hc
  refine ⟨C,hC,?_⟩
  intro p _ ι I c _ u l j x A β B hu hl hB
  refine (norm_gram I (Icc 1 A) β (fun a => signal (u a) (l a) (j a) (x a))).trans ?_
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  exact mul_le_mul
    (mul_le_mul (hB a ha) (hB b hb) (norm_nonneg _) ((norm_nonneg _).trans (hB a ha)))
    (h _ _ _ _ _ (hu a ha) (hl a ha) (hu b hb) (hl b hb)) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans (hB a ha)) ((norm_nonneg _).trans (hB b hb)))

end Dwork.FKM
