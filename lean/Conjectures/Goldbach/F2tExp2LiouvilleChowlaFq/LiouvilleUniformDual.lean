import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleMaskedPeriod

namespace LiouvilleUniformDual

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part29a Char2Chowla.Part29b
open LiouvilleMaskedPeriod
open scoped Classical

variable {K : Type*} [Field K]

/-- If division leaves an X in the fixed coordinate, absorb that X into the short denominator
of both transformed coordinates. The T-dual affine map can then be the same in either case. -/
noncomputable def effective (d G : K[X]) : K[X] := if X ∣ (G /ₘ d) then d*X else d

theorem effective_monic {d G : K[X]} (hd : d.Monic) : (effective d G).Monic := by
  unfold effective
  split_ifs
  · exact hd.mul monic_X
  · exact hd

theorem effective_dvd {d D G : K[X]} (h : d ∣ D) : effective d G ∣ D*X := by
  unfold effective
  split_ifs
  · exact mul_dvd_mul h (dvd_refl _)
  · exact dvd_mul_of_dvd_left h _

theorem effective_degree (d G : K[X]) : (effective d G).natDegree ≤ d.natDegree + 1 := by
  unfold effective
  split_ifs
  · exact natDegree_mul_le.trans (by rw [natDegree_X])
  · omega

variable [CharP K 2]

/-- On a residue class for a short square divisor, the original Möbius factor becomes
a single sharp-coordinate Möbius factor with an explicit X-adic indicator. -/
theorem uniform_sharp {d G Y : K[X]} (hd : d.Monic) (hG : d ∣ G) (hY : d ∣ Y)
    {s : K} (hs : s ≠ 0) :
    muK ((G /ₘ d)^2 + X*(Y /ₘ d)^2) =
      if X ∣ G /ₘ d ∧ X ∣ Y /ₘ d then 0 else
        -muK (((C s * X * Y) /ₘ effective d G)^2 + X*((C s*G) /ₘ effective d G)^2) := by
  obtain ⟨g, rfl⟩ := hG
  obtain ⟨y, rfl⟩ := hY
  simp only [effective, Polynomial.mul_divByMonic_cancel_left _ hd]
  by_cases hx : X ∣ g
  · simp only [hx, ite_true, true_and]
    rcases hx with ⟨g', rfl⟩
    have hm : (d*X).Monic := hd.mul monic_X
    have hu : (C s * X * (d*y)) /ₘ (d*X) = C s*y := by
      rw [show C s * X * (d*y) = (d*X)*(C s*y) by ring, mul_divByMonic_cancel_left _ hm]
    have hv : (C s * (d*(X*g'))) /ₘ (d*X) = C s*g' := by
      rw [show C s * (d*(X*g')) = (d*X)*(C s*g') by ring, mul_divByMonic_cancel_left _ hm]
    rw [hu,hv]
    simpa only [add_zero, mul_zero] using
      (muK_tdual_star_K (G₁ := g') (F₁ := y) (w := 0) hs)
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.1)]
    have hu : (C s * X * (d*y)) /ₘ d = C s*X*y := by
      rw [show C s * X * (d*y) = d*(C s*X*y) by ring, mul_divByMonic_cancel_left _ hd]
    have hv : (C s * (d*g)) /ₘ d = C s*g := by
      rw [show C s * (d*g) = d*(C s*g) by ring, mul_divByMonic_cancel_left _ hd]
    rw [hu,hv]
    simpa only [add_zero, mul_zero] using
      (muK_tdual_sharp_K (G := g) (F₁ := y) (w := 0) hx hs)

omit [CharP K 2] in
/-- When both original coordinates are divisible by d, the effective denominator divides
both transformed coordinates and reconstructs the common modulus exactly. -/
theorem effective_dvd_scaled {d G Y : K[X]} (hd : d.Monic) (hG : d ∣ G) (hY : d ∣ Y) (s : K) :
    effective d G ∣ C s * X * Y ∧ effective d G ∣ C s * G := by
  obtain ⟨g,rfl⟩ := hG
  obtain ⟨y,rfl⟩ := hY
  simp only [effective, mul_divByMonic_cancel_left _ hd]
  split_ifs with h
  · obtain ⟨g',rfl⟩ := h
    exact ⟨⟨C s*y, by ring⟩,⟨C s*g', by ring⟩⟩
  · exact ⟨⟨C s*X*y,by ring⟩,⟨C s*g,by ring⟩⟩

omit [CharP K 2] in
theorem effective_mul_modulus {d G : K[X]} (hd : d.Monic) (hG : d ∣ G) (s : K) :
    effective d G * ((C s * G) /ₘ effective d G) = C s * G := by
  have h := (effective_dvd_scaled hd hG (dvd_zero d) s).2
  obtain ⟨t,ht⟩ := h
  rw [ht, mul_divByMonic_cancel_left _ (effective_monic hd)]

end LiouvilleUniformDual
