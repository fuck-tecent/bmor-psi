import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic

/-!
Completion in all three coordinates of an arbitrary finite box. Compare
D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic progressions*,
Acta Arith. 47 (1986), §§2–4. The identity counts residues with multiplicity,
also for intervals longer than the modulus.
-/

noncomputable section

open Finset
namespace Dwork.Tau

variable {q : ℕ} [NeZero q]

/-- On a function supported on the units, the discrete residue mass recovers
the full sum, including all repetitions of a residue. -/
theorem sum_unit_masses (I : Finset ℕ) (f : ZMod q → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) :
    (∑ x : (ZMod q)ˣ, ((I.filter fun n : ℕ => (n : ZMod q) = (x : ZMod q)).card : ℂ) *
      f (x : ZMod q)) = ∑ n ∈ I, f n := by
  simp only [← sum_boole, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : IsUnit (n : ZMod q)
  · obtain ⟨x,hx⟩ := hn
    simp only [← hx, Units.val_inj, sum_ite_eq, mem_univ, ite_true]
  · rw [hf _ hn]
    exact sum_eq_zero fun x _ => ite_eq_right (fun h => hn ⟨x,h.symm⟩)

private def fiber (W : Finset ℕ) (a x y : ZMod q) : ℂ :=
  ∑ z ∈ W, if x*y*(z : ZMod q) = a then 1 else 0

private lemma fiber_zero {W : Finset ℕ} {a x y : ZMod q} (ha : IsUnit a)
    (h : ¬ (IsUnit x ∧ IsUnit y)) : fiber W a x y = 0 := by
  refine sum_eq_zero fun z _ => ite_eq_right fun hz => h ?_
  rw [← hz] at ha
  have hxy := isUnit_of_mul_isUnit_left ha
  exact ⟨isUnit_of_mul_isUnit_left hxy, isUnit_of_mul_isUnit_right hxy⟩

omit [NeZero q] in
private lemma fiber_units (W : Finset ℕ) (a : ZMod q) (x y : (ZMod q)ˣ) :
    fiber W a x y =
    ((W.filter fun n : ℕ => (n : ZMod q) = a * ((x*y)⁻¹ : (ZMod q)ˣ).val).card : ℂ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun z _ => ?_
  simp only [Units.eq_mul_inv_iff_mul_eq, Units.val_mul, mul_comm (z : ZMod q)]

private lemma box_units (I J W : Finset ℕ) {a : ℕ} (ha : a.Coprime q) :
    (N q a I J W : ℂ) =
    ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
      ((I.filter fun n : ℕ => (n : ZMod q) = (x : ZMod q)).card : ℂ) *
      ((J.filter fun n : ℕ => (n : ZMod q) = (y : ZMod q)).card : ℂ) *
      ((W.filter fun n : ℕ => (n : ZMod q) = (a : ZMod q) * ((x*y)⁻¹ : (ZMod q)ˣ).val).card : ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).2 ha
  calc
    _ = ∑ x ∈ I, ∑ y ∈ J, fiber W (a : ZMod q) x y := by
      simp only [N, Complex.ofReal_sum, fiber]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      have he : x*y*z % q = a % q ↔ (x : ZMod q) * y * z = (a : ZMod q) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
        rfl
      simp [he, apply_ite]
    _ = _ := by
      rw [← sum_unit_masses I (fun x => ∑ y ∈ J, fiber W (a : ZMod q) x y)
        (fun x hx => sum_eq_zero fun _ _ => fiber_zero hu fun h => hx h.1)]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_unit_masses J (fiber W (a : ZMod q) x)
        (fun y hy => fiber_zero hu fun h => hy h.2), mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [fiber_units, mul_assoc]

private lemma mul_three_sums (A B D : ZMod q → ℂ) :
    (∑ r, A r) * (∑ s, B s) * (∑ t, D t) =
    ∑ r, ∑ s, ∑ t, A r * B s * D t := by
  rw [sum_mul_sum]
  simp only [sum_mul]
  simp only [mul_sum]

private lemma switch23 (f : (ZMod q)ˣ → (ZMod q)ˣ → ZMod q → ZMod q → ZMod q → ℂ) :
    (∑ x, ∑ y, ∑ r, ∑ s, ∑ t, f x y r s t) =
    (∑ r, ∑ s, ∑ t, ∑ x, ∑ y, f x y r s t) := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset ((ZMod q)ˣ × (ZMod q)ˣ)))
      (t := (univ : Finset (ZMod q × ZMod q × ZMod q)))
      (f := fun p b => f p.1 p.2 b.1 b.2.1 b.2.2))

theorem box_fourier (I J W : Finset ℕ) {a : ℕ} (ha : a.Coprime q) :
    (q : ℂ) ^ 3 * (N q a I J W : ℂ) =
    ∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q,
      coef I r * coef J s * coef W t * K r s ((a : ZMod q) * t) := by
  rw [box_units I J W ha]
  simp only [mul_sum, K, ← switch23]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show ∀ A B C : ℂ, (q : ℂ) ^ 3 * (A*B*C) = q*A*(q*B)*(q*C) from
    fun A B C => by ring]
  rw [← sum_coef_phase, ← sum_coef_phase, ← sum_coef_phase, mul_three_sums]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [phase_add, phase_add, mul_comm (x : ZMod q), mul_comm (y : ZMod q)]
  rw [show (a : ZMod q) * ((x*y)⁻¹ : (ZMod q)ˣ).val * t =
    a*t*((x*y)⁻¹ : (ZMod q)ˣ).val by ring]
  ring

theorem box_fourier_diff (I J W : Finset ℕ) {a b : ℕ} (ha : a.Coprime q) (hb : b.Coprime q) :
    (q : ℂ) ^ 3 * ((N q a I J W : ℂ) - (N q b I J W : ℂ)) =
    ∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q,
      coef I r * coef J s * coef W t *
        (K r s ((a : ZMod q) * t) - K r s ((b : ZMod q) * t)) := by
  simp only [mul_sub, box_fourier I J W ha, box_fourier I J W hb, sum_sub_distrib]

end Dwork.Tau
