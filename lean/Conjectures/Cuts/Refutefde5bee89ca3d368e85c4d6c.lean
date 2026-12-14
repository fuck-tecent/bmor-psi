import Mathlib

namespace Es3rAux

lemma norm_sym (c : ℕ) (hc : c ≤ 6) :
    ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((6 - c : ℕ) : ℂ) / ((6:ℕ) : ℂ))‖ =
    ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / ((6:ℕ) : ℂ))‖ := by
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((6 - c : ℕ) : ℂ) / ((6:ℕ) : ℂ)) =
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / ((6:ℕ) : ℂ))) := by
    rw [← Complex.exp_conj, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    rw [Nat.cast_sub hc]
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    push_cast
    ring
  rw [h1]
  have h2 : ∀ z : ℂ, (1:ℂ) - (starRingEnd ℂ) z = (starRingEnd ℂ) (1 - z) := by
    intro z; simp
  rw [h2, Complex.norm_conj]

lemma key (a : ℕ) :
    ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * 5 % 6 : ℕ) : ℂ) / ((6:ℕ) : ℂ))‖ =
    ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * 1 % 6 : ℕ) : ℂ) / ((6:ℕ) : ℂ))‖ := by
  have h : a * 5 % 6 = 6 - a * 1 % 6 ∨ (a * 5 % 6 = 0 ∧ a * 1 % 6 = 0) := by omega
  rcases h with h | ⟨h1, h2⟩
  · rw [h]; exact norm_sym _ (by omega)
  · rw [h1, h2]

lemma tot6 : Nat.totient 6 = 2 := by
  have h := Nat.totient_mul (show Nat.Coprime 2 3 by norm_num)
  rw [Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three] at h
  exact h

lemma pf6 : (6:ℕ).primeFactors.card = 2 := by
  have h' := Nat.primeFactors_mul (show (2:ℕ) ≠ 0 by norm_num) (show (3:ℕ) ≠ 0 by norm_num)
  have h6 : (6:ℕ).primeFactors = Nat.primeFactors 2 ∪ Nat.primeFactors 3 := h'
  rw [h6, Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
  decide

lemma finrank_lt (s : Set ((ZMod 6)ˣ → ℝ)) (hs : ∀ f ∈ s, f 1 = f (-1)) :
    Module.finrank ℝ (Submodule.span ℝ s) < 2 := by
  let φ : ((ZMod 6)ˣ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : (ZMod 6)ˣ => ℝ) 1 -
    LinearMap.proj (R := ℝ) (φ := fun _ : (ZMod 6)ˣ => ℝ) (-1)
  have hle : Submodule.span ℝ s ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    intro f hf
    simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.sub_apply, LinearMap.proj_apply]
    rw [sub_eq_zero]; exact hs f hf
  have hne : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hm : (Pi.single 1 1 : (ZMod 6)ˣ → ℝ) ∈ LinearMap.ker φ := by rw [htop]; trivial
    simp only [LinearMap.mem_ker, φ, LinearMap.sub_apply, LinearMap.proj_apply] at hm
    have hne1 : (-1 : (ZMod 6)ˣ) ≠ 1 := by decide
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne1] at hm
    norm_num at hm
  have h1 := Submodule.finrank_lt hne
  have h2 := Submodule.finrank_mono hle
  have h3 : Module.finrank ℝ ((ZMod 6)ˣ → ℝ) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, ZMod.card_units_eq_totient, tot6]
  omega

end Es3rAux

theorem Conjectures.Cuts.Refutefde5bee89ca3d368e85c4d6c : ¬ ((∀ (Q : ℕ) [NeZero Q],
  3 ≤ Q →
  let zeta : ℕ → ℂ := fun c =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / (Q : ℂ))
  let v_log : ℕ → (ZMod Q)ˣ → ℝ := fun a b =>
    Real.log ‖(1 : ℂ) - zeta ((a * ((b : ZMod Q).val)) % Q)‖
  Module.finrank ℝ
    (Submodule.span ℝ (Set.image v_log ((Finset.Icc 1 (Q - 1) : Finset ℕ) : Set ℕ))) =
    Nat.totient Q / 2 - 1 + Q.primeFactors.card) ∧
(∀ (F : Type) [Field F] [CharZero F] (Gamma : Type) [CommGroup Gamma]
   (V : Type) [AddCommGroup V] [Module F V]
   (chi : Gamma →* Fˣ) (j : ℕ) (c : Gamma → V),
  1 ≤ j →
  (∃ g0 : Gamma, (((chi g0 : Fˣ) : F) ^ j) ≠ 1) →
  (∀ g h : Gamma, c (g * h) = c g + ((((chi g : Fˣ) : F) ^ j) • c h)) →
  ∃! v0 : V, ∀ g : Gamma, c g = (((((chi g : Fˣ) : F) ^ j) - 1) • v0))) := by
  intro h
  have h6 := h.1 6 (by norm_num)
  dsimp only at h6
  rw [Es3rAux.tot6, Es3rAux.pf6] at h6
  refine absurd h6 (ne_of_lt (lt_of_lt_of_eq (Es3rAux.finrank_lt _ ?_) (by norm_num)))
  rintro _ ⟨a, -, rfl⟩
  have hv1 : ((1 : (ZMod 6)ˣ) : ZMod 6).val = 1 := by decide
  have hv5 : ((-1 : (ZMod 6)ˣ) : ZMod 6).val = 5 := by decide
  simp only [hv1, hv5]
  rw [Es3rAux.key a]
