import Conjectures.Erdos.Merel2dMinkowskiMod5AndLocalTorsionBound
import Conjectures.Erdos.MerelTwoReductions
import Conjectures.Erdos.MerelToricAction

/-! Local steps in the all-dimensional Merel argument, §6, Lemma 6.5.
Finite image is required only of the representation. No finiteness of the
inertia group or the source of reduction is assumed. -/
namespace MerelLocal

private theorem periodic {Γ R : Type} [Group Γ] [CommRing R] {n : ℕ}
    (ρ : Γ →* Matrix.GeneralLinearGroup (Fin n) R) [Finite ρ.range] (x : Γ) :
    ∃ m : ℕ, 1 ≤ m ∧ (ρ x).val ^ m = 1 := by
  let u : ρ.range := ρ.rangeRestrict x
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  have h : ρ x ^ orderOf u = 1 := by
    change (u : Matrix.GeneralLinearGroup (Fin n) R) ^ orderOf u = 1
    exact_mod_cast pow_orderOf_eq_one u
  exact congrArg Units.val h

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Apply to inertia on the 5-adic Tate module at places over 2 or 3. -/
theorem level_five {Γ : Type} [Group Γ] {n : ℕ}
    (ρ : Γ →* Matrix.GeneralLinearGroup (Fin n) (PadicInt 5)) [Finite ρ.range]
    (h : ∀ x i j, PadicInt.toZMod ((ρ x).val i j) = PadicInt.toZMod ((1 : Matrix (Fin n) (Fin n) (PadicInt 5)) i j)) : ρ = 1 := by
  have h5 := (Conjectures.Erdos.Merel2dMinkowskiMod5AndLocalTorsionBound.1 5 (by decide)).2.2
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply h5 n _ (periodic ρ x)
  intro i j
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
  exact h x i j

theorem no_torus {g : ℕ} {D V : Type} [DivisionRing D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hD : Module.finrank ℚ D = 2*g) (hV : Module.finrank ℚ V ≤ g)
    (act : MulOpposite D →ₐ[ℚ] Module.End ℚ V) : Module.finrank ℚ V = 0 := by
  have h := Conjectures.Erdos.MerelToricAction D V act
  rw [hD] at h
  by_contra hn
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
  omega

/-- The Weil product formula and the absolute values of the roots are inputs. -/
theorem residue_bound {p f D g N : ℕ} (hp : 1 ≤ p) (hf : f ≤ D)
    (α : Fin (2*g) → ℂ)
    (hα : ∀ i, ‖α i‖ = Real.sqrt ((p : ℝ)^f))
    (hN : (N : ℂ) = ∏ i, (1 - α i)) :
    (N : ℝ) ≤ (1 + Real.sqrt ((p : ℝ)^D))^(2*g) := by
  have hm : (p : ℝ)^f ≤ (p : ℝ)^D :=
    pow_le_pow_right₀ (by exact_mod_cast hp) hf
  calc
    (N : ℝ) = ‖(N : ℂ)‖ := by simp
    _ = ∏ i, ‖1 - α i‖ := by rw [hN, norm_prod]
    _ ≤ ∏ _i : Fin (2*g), (1 + Real.sqrt ((p : ℝ)^D)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, hα]
      exact add_le_add le_rfl (Real.sqrt_le_sqrt hm)
    _ = _ := by simp

/-- Uniform estimate from two specialization maps. The source may be infinite. -/
theorem two_places {G H J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
    [Finite H] [Finite J] (r : G →+ H) (s : G →+ J)
    (hr : ∀ x, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) 2 → r x = 0 → x = 0)
    (hs : ∀ x, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) 3 → s x = 0 → x = 0)
    {g D f₂ f₃ : ℕ} (h₂ : f₂ ≤ D) (h₃ : f₃ ≤ D)
    (α β : Fin (2*g) → ℂ)
    (ha : ∀ i, ‖α i‖ = Real.sqrt ((2 : ℝ)^f₂))
    (hb : ∀ i, ‖β i‖ = Real.sqrt ((3 : ℝ)^f₃))
    (na : (Nat.card H : ℂ) = ∏ i, (1 - α i))
    (nb : (Nat.card J : ℂ) = ∏ i, (1 - β i)) :
    Set.encard {x : G | IsOfFinAddOrder x} ≤
      (⌈(1 + Real.sqrt ((2 : ℝ)^D))^(2*g) * (1 + Real.sqrt ((3 : ℝ)^D))^(2*g)⌉₊ : ENat) := by
  have a := residue_bound (p := 2) (by decide) h₂ α (by simpa using ha) na
  have b := residue_bound (p := 3) (by decide) h₃ β (by simpa using hb) nb
  push_cast at a b
  apply (Conjectures.Erdos.MerelTwoReductions G H J r s hr hs).trans
  have h := mul_le_mul a b (by positivity) (by positivity)
  have k := h.trans (Nat.le_ceil _)
  exact_mod_cast k

end MerelLocal

#print axioms MerelLocal.level_five
#print axioms MerelLocal.no_torus
#print axioms MerelLocal.two_places
