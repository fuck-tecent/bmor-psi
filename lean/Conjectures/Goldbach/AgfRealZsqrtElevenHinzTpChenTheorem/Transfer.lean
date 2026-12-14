import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part000
import Mathlib.NumberTheory.Zsqrtd.Basic

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Transfer.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
namespace Zsqrt3Chen

/-- Coordinates in the integral basis consisting of one and three plus the square root of eleven. -/
def toOrder : Zsqrtd 11 ≃+* QuadraticAlgebra ℤ 2 6 where
  toFun z := ⟨z.re - 3 * z.im, z.im⟩
  invFun z := ⟨z.re + 3 * z.im, z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;> ring

theorem norm_toOrder (z : Zsqrtd 11) : QuadraticAlgebra.norm (toOrder z) = z.norm := by
  simp [toOrder, QuadraticAlgebra.norm_def, Zsqrtd.norm_def]
  ring

theorem even_iff (z : Zsqrtd 11) :
    (z.re + z.im) % 2 = 0 ↔ (⟨0,1⟩ : QuadraticAlgebra ℤ 2 6) ∣ toOrder z := by
  constructor
  · intro h
    let k := (z.re - 3 * z.im) / 2
    refine ⟨⟨z.im - 6*k, k⟩, ?_⟩
    ext <;> simp [toOrder, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, k] <;> omega
  · rintro ⟨w, hw⟩
    have h := congrArg QuadraticAlgebra.re hw
    change z.re - 3 * z.im = 0 * w.re + 2 * 1 * w.im at h
    omega

theorem norm_fromOrder (x : QuadraticAlgebra ℤ 2 6) :
    (toOrder.symm x).norm = QuadraticAlgebra.norm x := by
  rw [← norm_toOrder, RingEquiv.apply_symm_apply]

theorem transfer (h : HinzBridge.AnalyticRepresentation) : (by
  classical
  exact ∃ N : ℕ, ∀ z : Zsqrtd 11,
    0 < z.re → 0 < z.norm → (z.re + z.im) % 2 = 0 → (N : ℤ) ≤ z.norm →
    ∃ p q : Zsqrtd 11,
      Prime p ∧ 0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧
      (Prime q ∨ ∃ a b : Zsqrtd 11,
        Prime a ∧ Prime b ∧ q = a * b) ∧
      p + q = z) := by
  obtain ⟨N,hN⟩ := HinzBridge.frozen_hinz_of_analytic_representation h
  refine ⟨N, ?_⟩
  intro z hz hn he hN'
  have ht : 0 < 2 * (toOrder z).re + 6 * (toOrder z).im := by
    change 0 < 2 * (z.re - 3 * z.im) + 6 * z.im
    omega
  obtain ⟨p,q,hp,hpt,hpn,hqt,hqn,hq,heq⟩ :=
    hN (toOrder z) ht (by rwa [norm_toOrder]) (by rwa [norm_toOrder]) ((even_iff z).mp he)
  refine ⟨toOrder.symm p, toOrder.symm q, (MulEquiv.prime_iff toOrder.symm).mpr hp,
    ?_, by rwa [norm_fromOrder], ?_, by rwa [norm_fromOrder], ?_, ?_⟩
  · change 0 < p.re + 3 * p.im
    omega
  · change 0 < q.re + 3 * q.im
    omega
  · rcases hq with hq | ⟨a,b,ha,hb,hab⟩
    · exact .inl ((MulEquiv.prime_iff toOrder.symm).mpr hq)
    · exact .inr ⟨toOrder.symm a, toOrder.symm b,
        (MulEquiv.prime_iff toOrder.symm).mpr ha, (MulEquiv.prime_iff toOrder.symm).mpr hb,
        by rw [hab, map_mul]⟩
  · rw [← map_add, heq, RingEquiv.symm_apply_apply]

end Zsqrt3Chen
