import Conjectures.Goldbach.Anon16Fermat7p11.Part9KInfinite
import Conjectures.Goldbach.Anon16Fermat7p11.Part9LCertificate
import Conjectures.Goldbach.Anon16Fermat7p11.Part8D0Proofs

noncomputable section
namespace F711.D4
open NumberField
open LocalD0 (Newton baseCount numerator newtonFive)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The change of coordinates X ↦ 5X removes the reduced coefficient. -/
theorem normalized7 {k : Type} [Field k] [CharP k 7] (ρ : 𝓞 K →+* k) (x y : k) :
    y^2 = ρ coeff*x^11+1 ↔ y^2 = (5*x)^11+1 := by
  have h7 : (7:k) = 0 := CharP.cast_eq_zero k 7
  have he : (5:k)^11 = 3 := by linear_combination 6975446*h7
  rw [mul_pow,he,residue_coeff]

theorem normalized_counts (i : ℕ) (hi : i < 5) :
    baseCount 7 (i+1) 1 = 7^(i+1)+1 := by
  unfold baseCount
  rw [LocalD0.countPerm _ one_ne_zero, GaloisField.card 7 (i+1) (by omega)]
  rw [GaloisField.card 7 (i+1) (by omega)]
  interval_cases i <;> decide

theorem newton7 : Newton 7 1 (fun i => if i = 0 then 1 else 0) := by
  refine ⟨rfl, fun j hj hj' => ?_⟩
  dsimp only
  rw [ite_eq_right (by omega : j ≠ 0),mul_zero]
  symm
  apply Finset.sum_eq_zero
  intro i hi
  rw [normalized_counts i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj')]
  push_cast
  ring

theorem numerator7 {c : ℕ → ℤ} (h : Newton 7 1 c) {R : Type} [CommRing R] (z : R) :
    numerator 7 c z = 1 + 16807*z^10 := by
  have hc := newtonFive 7 16808 c h.1 (by
    intro j hj hj'
    rw [h.2 j hj hj']
    apply Finset.sum_congr rfl
    intro i hi
    rw [normalized_counts i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj')]
    push_cast
    norm_num)
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  have he : c 5 = 0 := by norm_num at h5; omega
  norm_num [numerator,Finset.sum_range_succ,h.1,h1,h2,h3,h4,he]

/-- Interface between the affine ideal presentation and the finite group
in the smooth model. The group order is the zeta numerator at one. -/
structure Reduction (A : Type) [AddCommGroup A] where
  red : Jac d4 →+ A
  coords : KernelCharts red
  count : ∀ c, Newton 7 1 c → (Nat.card A : ℤ) = numerator 7 c (1:ℤ)

variable {A : Type} [AddCommGroup A] {B : Type} [CommGroup B]

theorem Reduction.order (r : Reduction A) : Nat.card A = 7^5+1 := by
  have h := r.count _ newton7
  rw [numerator7 newton7] at h
  norm_num at h ⊢
  exact_mod_cast h

theorem Reduction.no_seven (r : Reduction A) (P : Jac d4) (h : (7:ℤ) • P = 0) : P = 0 :=
  no_seven_of_reduction r.red r.order r.coords P h

theorem rankD4_of_growth (c : Certificate B) (hg : Growth) (r : Reduction A) (P Q : Jac d4) :
    ∃ a b : ℤ, (¬ (7 : ℤ) ∣ a ∨ ¬ (7 : ℤ) ∣ b) ∧ a • P + b • Q = 0 :=
  rankD4_of_certificate c hg r.red r.order r.coords P Q

theorem rankD4_of_finite_generation (c : Certificate B) (fg : Module.Finite ℤ (Jac d4))
    (r : Reduction A) (P Q : Jac d4) :
    ∃ a b : ℤ, (¬ (7 : ℤ) ∣ a ∨ ¬ (7 : ℤ) ∣ b) ∧ a • P + b • Q = 0 :=
  primitive P Q r.no_seven (Descent.relation_of_double_cover point (cover c.card.le) P Q)

end F711.D4
end
