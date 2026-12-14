import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.Excision
noncomputable section
open scoped BigOperators
open Finset Classical
namespace KcShift95.Reduction
open KcShiftTII
set_option maxHeartbeats 2000000 in
noncomputable def SYc (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (h : ℕ → ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ) : ℂ :=
  ∑ a ∈ AY x N k lam Y, ∑ m ∈ I₁,
    ∑ n ∈ I₂.filter (fun n => ((m*n : ℕ) : ℤ)-N = (a : ℤ)*(q : ℤ)),
      ((η ((a : ℝ)/(Y : ℝ)) : ℝ) : ℂ) * h a (m*n) * α m * β n
set_option maxHeartbeats 2000000 in
noncomputable def QYc (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (h : ℕ → ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (Nat.floor (5*x)), ‖SYc x N k lam η h I₁ I₂ α β Y q‖^2
set_option maxHeartbeats 2000000 in
private lemma sum3_mul_sum3 {R : Type*} [Semiring R] (A B C : Finset ℕ) (f g : ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ m ∈ B, ∑ n ∈ C, f a m n) * (∑ b ∈ A, ∑ r ∈ B, ∑ s ∈ C, g b r s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a m n * g b r s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

set_option maxHeartbeats 2000000 in
private lemma sum_comm7 {R : Type*} [AddCommMonoid R] (Q A B C : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ q ∈ Q, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f q a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ∑ q ∈ Q, f q a b m r n s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]

set_option maxHeartbeats 2000000 in
lemma square_expand {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η : ℝ → ℝ} {h : ℕ → ℕ → ℂ}
    {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ} {Y : ℕ} (hY : 1 ≤ Y) :
    ((QYc x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) =
      ∑ a ∈ AY x N k lam Y, ∑ b ∈ AY x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
            ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ) ∧ ((r * s : ℕ) : ℤ) - N = (b : ℤ) * (q : ℤ))
        then ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a (m*n) * star (h b (r*s)) *
          α m * star (α r) * β n * star (β s)
        else 0 := by
  set A := AY x N k lam Y
  set Qs := Finset.Icc 1 (Nat.floor (5 * x))
  let F : ℕ → ℕ → ℕ → ℕ → Prop := fun a m n q => ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)
  let w : ℕ → ℕ → ℕ → ℂ := fun a m n => ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a (m*n) * α m * β n
  have hS : ∀ q, SYc x N k lam η h I₁ I₂ α β Y q =
      ∑ a ∈ A, ∑ m ∈ I₁, ∑ n ∈ I₂, if F a m n q then w a m n else 0 := by
    intro q
    unfold SYc
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
  have hterm_q : ∀ q, ((‖SYc x N k lam η h I₁ I₂ α β Y q‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) := by
    intro q
    have hsq : ((‖SYc x N k lam η h I₁ I₂ α β Y q‖ ^ 2 : ℝ) : ℂ) =
        SYc x N k lam η h I₁ I₂ α β Y q * star (SYc x N k lam η h I₁ I₂ α β Y q) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
    rw [hsq, hS q]
    have hstar : star (∑ b ∈ A, ∑ r ∈ I₁, ∑ s ∈ I₂, if F b r s q then w b r s else 0) =
        ∑ b ∈ A, ∑ r ∈ I₁, ∑ s ∈ I₂, star (if F b r s q then w b r s else 0) := by
      simp only [star_sum]
    rw [hstar]
    exact sum3_mul_sum3 A I₁ I₂ (fun a m n => if F a m n q then w a m n else 0)
      (fun b r s => star (if F b r s q then w b r s else 0))
  unfold QYc
  rw [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun q _ => hterm_q q]
  rw [sum_comm7 Qs A I₁ I₂]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  have ha1 : 1 ≤ a := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    omega
  have hprod : ∀ q, (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) =
      if F a m n q ∧ F b r s q then w a m n * star (w b r s) else 0 := by
    intro q; by_cases h1 : F a m n q <;> by_cases h2 : F b r s q <;> simp [h1, h2]
  simp_rw [hprod]
  rw [← Finset.sum_filter]
  have hw : w a m n * star (w b r s) =
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a (m*n) * star (h b (r*s)) *
        α m * star (α r) * β n * star (β s) := by
    simp only [w, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hw]
  by_cases hex : ∃ q ∈ Qs, F a m n q ∧ F b r s q
  · rw [if_pos hex]
    obtain ⟨q₀, hq₀, hF⟩ := hex
    have hone : Qs.filter (fun q => F a m n q ∧ F b r s q) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, _⟩
        by_contra hne
        have e : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := by
          have := hF.1; simp only [F] at h1 this; rw [← h1, ← this]
        have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have : (q : ℤ) = (q₀ : ℤ) := mul_left_cancel₀ ha0 e
        exact hne (by exact_mod_cast this)
      · rintro rfl; exact ⟨hq₀, hF⟩
    rw [hone, Finset.sum_singleton]
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro q hq
    exact absurd ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩ hex


set_option maxHeartbeats 2000000 in
lemma cell_square_eq (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (hY : 1 ≤ Y)
    (U : Finset ℕ) (T : ℕ → ℝ × ℝ) :
    QYw x N k lam η (KcSec10.W.cellTW U T) I₁ I₂ α β Y =
      (QYc x N k lam η (fun a v => ((KcSec10.W.setInd U a * KcSec10.W.cellInd T a v : ℝ) : ℂ))
        I₁ I₂ α β Y : ℂ) := by
  rw [square_expand hY]
  unfold QYw
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · simp only [KcSec10.W.cellTW, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  · rfl

end KcShift95.Reduction
