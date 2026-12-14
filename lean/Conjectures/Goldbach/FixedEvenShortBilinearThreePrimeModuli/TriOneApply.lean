import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase

/- TriPhaseUnit -/
section

/-! At p = 1 the second character disappears, as does its unit restriction. -/

namespace Tri
noncomputable section

theorem phaseP_one (A q s t v w j : ℕ) (h : ℤ) :
    phaseP A q s t 1 v w j h = phaseOne A s t v w j h := by
  by_cases hc : 0 < v*t
  · let : NeZero (v*t) := ⟨hc.ne'⟩
    have hu (a : ZMod 1) : ZMod.stdAddChar a = 1 := by
      rw [Subsingleton.elim a 0, AddChar.map_zero_eq_one]
    rw [phaseP_eq, phaseOne_eq, Nat.cast_one, one_mul, hu, mul_one]
  · simp only [phaseP, phaseOne, dite_eq_right hc]

private theorem phase_sum_congr {r d : ℕ} [NeZero r] [NeZero d] (he : r = d)
    (m : ℤ) (F : ℕ → ℂ) :
    (∑ q : ZMod r, ZMod.stdAddChar ((m:ZMod r)*q) * F q.val) =
      ∑ q : ZMod d, ZMod.stdAddChar ((m:ZMod d)*q) * F q.val := by
  subst r
  rfl

theorem completeP_one (A s s' t v j : ℕ) (h h' m : ℤ) :
    completeP A s s' t 1 v j h h' m = completeOne A s s' t v j h h' m := by
  by_cases hc : 0 < v*t
  · let : NeZero (v*t) := ⟨hc.ne'⟩
    let F (a : ℕ) : ℂ :=
      let z : ZMod (v*t) := v - (a:ZMod (v*t))*j
      if IsUnit (a:ZMod 1) ∧ IsUnit z then
        phaseP A a s t 1 v z.val j h *
        star (phaseP A a s' t 1 v z.val j h')
      else 0
    rw [completeP_eq, completeOne_eq]
    refine (phase_sum_congr (one_mul (v*t)) m F).trans ?_
    apply Finset.sum_congr rfl
    intro q _
    have hu : IsUnit (q.val:ZMod 1) := (ZMod.isUnit_iff_coprime _ _).mpr q.val.coprime_one_right
    simp only [F, hu, true_and, phaseP_one, ZMod.natCast_zmod_val]
  · simp only [completeP, completeOne, dite_eq_right hc,
      dite_eq_right (show ¬(0 < v*t ∧ 0 < 1) from fun h => hc h.1)]

end
end Tri

end

/- TriOneApply -/
section

/-! Transfer the complete geometric estimate to the cofactor-one fibers. -/
namespace Tri
open Filter Finset

def OneInput : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ {D Q U E s s' t j : ℕ},
    Scale x D Q U → 0 < E → 0 < j → (E:ℝ)*j ≤ F Q U →
    s.Prime → s'.Prime → D ≤ s → s ≤ 2*D → D ≤ s' → s' ≤ 2*D → D ≤ t → t ≤ 2*D →
    Odd (s*s') → Odd t → (s*s').Coprime t → (E*(2*x)).Coprime (s*s'*t) →
    j.Coprime (E*(2*x)) → j.Coprime (s*s'*t) →
    ∀ A : Finset (ℤ × ℤ), (∀ z ∈ A,
      z.1 ∈ Slope.freq ⌊L x * B x D Q U⌋₊ ∧ z.2 ∈ Slope.freq ⌊L x * B x D Q U⌋₊ ∧
      z.1*s' - z.2*s ≠ 0) →
    ∀ a : ℤ → ℤ → ℤ → ℂ,
    (∀ z ∈ A, ∀ m ∈ Slope.freq ⌊L x * F Q U * D / E⌋₊, ‖a z.1 z.2 m‖ ≤ 1) →
    ‖∑ n ∈ (Icc 1 (4*U)).filter (fun n => (s*s').Coprime n),
      ∑ z ∈ A, ∑ m ∈ Slope.freq ⌊L x * F Q U * D / E⌋₊,
        a z.1 z.2 m * (Wc ((n:ℝ)/U) * Wh ((m:ℝ)*E*Q/((n:ℝ)*t)) *
          completeOne (E*(2*x)) s s' t n j z.1 z.2 m / ((n:ℂ)*t))‖ ≤
      (if s = s' then (D:ℝ) else 1) * U * (x:ℝ)^(-0.005:ℝ)

private theorem power_one {x : ℕ} (hx : 2 ≤ x) :
    (x:ℝ)^(-0.005:ℝ) ≤ (L x ^ 400)⁻¹ := by
  rw [l_pow, Real.rpow_neg (Nat.cast_nonneg x)]
  have h1 : (1:ℝ) ≤ x := by exact_mod_cast (le_trans (show 1 ≤ 2 by decide) hx)
  exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _)
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))

theorem fiber_one_of (hgeom : OneInput) : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ},
    Cluster x D Q U E p t j → p = 1 → FiberAt x D Q U E p t j (ks x D Q U E) := by
  unfold OneInput at hgeom
  filter_upwards [hgeom] with x hg
  intro D Q U E p t j h hp
  subst p
  intro s s' hs hs' A hA a ha
  have h₁ := (mem_erase.mp hs).2
  have h₂ := (mem_erase.mp hs').2
  obtain ⟨hI, hP, _⟩ := mem_filter.mp h₁
  obtain ⟨hI', hP', _⟩ := mem_filter.mp h₂
  obtain ⟨hs0, hs1⟩ := mem_Ico.mp hI
  obtain ⟨hs0', hs1'⟩ := mem_Ico.mp hI'
  obtain ⟨ht0, ht1⟩ := mem_Ico.mp (mem_filter.mp h.ht).1
  have hej : (E:ℝ)*j ≤ F Q U := by simpa using h.size
  have hj : j.Coprime (E*(2*x)) := h.kind.elim And.right fun v =>
    False.elim (Nat.not_prime_one v.2.1)
  have hst := Nat.coprime_mul_iff_left.mpr ⟨h.s_coprime_t hs, h.s_coprime_t hs'⟩
  have hstA : (E*(2*x)).Coprime (s*s'*t) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨(h.s_coprime_A h₁).symm, (h.s_coprime_A h₂).symm⟩, (h.s_coprime_A h.ht).symm⟩
  have hstj : j.Coprime (s*s'*t) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨(h.s_coprime_j h₁).symm, (h.s_coprime_j h₂).symm⟩, (h.s_coprime_j h.ht).symm⟩
  have g := hg h.toScale h.he h.hj hej hP hP' hs0 hs1.le hs0' hs1'.le ht0 ht1.le
    ((Cluster.s_odd h₁).mul (Cluster.s_odd h₂)) (Cluster.s_odd h.ht) hst hstA hj hstj
    A hA (fun l r _ => a l r) (fun z hz _ _ => ha z hz)
  rw [Nat.cast_one, mul_one, div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (power_one h.hx) (by positivity))
  simpa only [fiber, ks, vs, term, true_or, Nat.cast_one, one_mul, filter_true,
    completeP_one] using g

end Tri

end
