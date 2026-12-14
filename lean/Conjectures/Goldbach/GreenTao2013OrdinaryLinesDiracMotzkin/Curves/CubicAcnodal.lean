import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicAcnodalTrig

namespace Conjectures.Goldbach.GreenTao2013

private lemma acnodal_tan_poly_zero (p : RP2) (r : ℝ)
    (hcos : Real.cos (Real.pi * r) ≠ 0)
    (hne2u : (r : AddCircle (1 : ℝ)) ≠ -(2 • (r : AddCircle (1 : ℝ))))
    (hinc : incident p (join (acnodalCircleMap (r : AddCircle (1 : ℝ)))
      (acnodalCircleMap (-(2 • (r : AddCircle (1 : ℝ))))))) :
    let pv := repVec p
    (pv.2.2 - pv.2.1) * Real.tan (Real.pi * r) ^ 4 + 8 * pv.1 * Real.tan (Real.pi * r) ^ 3 +
      (2 * pv.2.2 - 6 * pv.2.1) * Real.tan (Real.pi * r) ^ 2 + (pv.2.2 + 3 * pv.2.1) = 0 := by
  set pv := repVec p
  set a := Real.pi * r
  have h2u : -(2 • (r : AddCircle (1 : ℝ))) = ((-2 * r : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_neg]; congr 1; simp [nsmul_eq_mul]
  have hsin3 : Real.sin (3 * a) ≠ 0 := by
    intro h0; apply hne2u
    rw [h2u]
    exact addCircle_eq_of_sin_pi_sub (by rw [show Real.pi * (r - -2 * r) = 3 * a by simp only [a]; ring]; exact h0)
  have hcross_ne : cross3 (Real.cos a, Real.sin a, -Real.sin (3 * a))
      (Real.cos (-2 * a), Real.sin (-2 * a), -Real.sin (3 * (-2 * a))) ≠ (0, 0, 0) := by
    rw [acnodal_cross_tangent_trig]; intro h0
    have hz := congrArg (fun v : Vec3 => v.2.2) h0
    simp only [smul3, Real.cos_sq_add_sin_sq, one_pow, mul_one, neg_eq_zero] at hz
    exact hsin3 hz
  have hdot : dot3 pv (cross3 (Real.cos a, Real.sin a, -Real.sin (3 * a))
      (Real.cos (-2 * a), Real.sin (-2 * a), -Real.sin (3 * (-2 * a)))) = 0 := by
    have hinc2 : incident (mkRP2 pv (repVec_ne_zero p))
        (join (acnodalCircleMap (r : AddCircle (1 : ℝ)))
              (acnodalCircleMap ((-2 * r : ℝ) : AddCircle (1 : ℝ)))) := by
      rw [mkRP2_repVec, ← h2u]; exact hinc
    rw [acnodalCircleMap_coe, acnodalCircleMap_coe] at hinc2
    have harg2 : Real.pi * (-2 * r) = -2 * a := by simp only [a]; ring
    have hcross_ne' : cross3 (Real.cos a, Real.sin a, -Real.sin (3 * a))
        (Real.cos (Real.pi * (-2 * r)), Real.sin (Real.pi * (-2 * r)),
          -Real.sin (3 * (Real.pi * (-2 * r)))) ≠ (0, 0, 0) := by
      rw [harg2]; exact hcross_ne
    rw [join_mkRP2 _ _ hcross_ne', incident_mkRP2] at hinc2
    rwa [harg2] at hinc2
  rw [acnodal_cross_tangent_trig] at hdot; simp only [dot3, smul3] at hdot
  have hdot' : pv.1 * (8 * Real.cos a * Real.sin a ^ 3) +
      pv.2.1 * (3 * Real.cos a ^ 4 - 6 * Real.cos a ^ 2 * Real.sin a ^ 2 - Real.sin a ^ 4) +
      pv.2.2 * (Real.cos a ^ 2 + Real.sin a ^ 2) ^ 2 = 0 := by
    have hmul : (-Real.sin (3 * a)) * (pv.1 * (8 * Real.cos a * Real.sin a ^ 3) +
        pv.2.1 * (3 * Real.cos a ^ 4 - 6 * Real.cos a ^ 2 * Real.sin a ^ 2 - Real.sin a ^ 4) +
        pv.2.2 * (Real.cos a ^ 2 + Real.sin a ^ 2) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hsin3)
  dsimp only; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; linarith

private lemma acnodal_dual_degree_bound (p : RP2) (S : Finset (AddCircle (1 : ℝ)))
    (hS : ∀ u ∈ S, u ≠ -(2 • u) ∧ incident p (join (acnodalCircleMap u) (acnodalCircleMap (-(2 • u))))) :
    S.card ≤ 6 := by
  set pv := repVec p
  let P : Polynomial ℝ :=
    Polynomial.C (pv.2.2 - pv.2.1) * Polynomial.X ^ 4 +
    Polynomial.C (8 * pv.1) * Polynomial.X ^ 3 +
    Polynomial.C (2 * pv.2.2 - 6 * pv.2.1) * Polynomial.X ^ 2 +
    Polynomial.C (pv.2.2 + 3 * pv.2.1)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc4 : P.coeff 4 = 0 := by rw [h0]; simp
    have hc3 : P.coeff 3 = 0 := by rw [h0]; simp
    have hc0 : P.coeff 0 = 0 := by rw [h0]; simp
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] at hc4 hc3 hc0
    norm_num at hc4 hc3 hc0
    exact repVec_ne_zero p (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hP_deg : P.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp only [Polynomial.natDegree_C]; omega))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  let halfPt : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  let S' := S.erase halfPt
  have hS'_card : S'.card ≤ P.roots.toFinset.card := by
    let tanMap : AddCircle (1 : ℝ) → ℝ := fun u =>
      Quotient.liftOn u (fun r : ℝ => Real.tan (Real.pi * r)) (by
        intro r1 r2 h
        obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff r1 r2).mp (Quotient.sound h)
        rw [show Real.pi * r2 = Real.pi * r1 + k * Real.pi by
          have : r2 = r1 + k := by linarith
          rw [this]; ring, Real.tan_add_int_mul_pi])
    have hinj : Set.InjOn tanMap (S' : Set (AddCircle (1 : ℝ))) := by
      intro u1 hu1 u2 hu2 heq
      have hne1 : u1 ≠ halfPt := (Finset.mem_erase.mp hu1).1
      have hne2 : u2 ≠ halfPt := (Finset.mem_erase.mp hu2).1
      induction u1 using Quotient.ind with
      | _ r1 =>
        induction u2 using Quotient.ind with
        | _ r2 =>
          have hc1 : Real.cos (Real.pi * r1) ≠ 0 := cos_pi_ne_zero_of_ne_half hne1
          have hc2 : Real.cos (Real.pi * r2) ≠ 0 := cos_pi_ne_zero_of_ne_half hne2
          have htan : Real.sin (Real.pi * r1) / Real.cos (Real.pi * r1) =
              Real.sin (Real.pi * r2) / Real.cos (Real.pi * r2) := by
            simpa [tanMap, Real.tan_eq_sin_div_cos] using heq
          exact (addCircle_eq_of_sin_pi_sub (by
            rw [mul_sub, Real.sin_sub]; field_simp [hc1, hc2] at htan; linarith)).symm
    have hmaps : Set.MapsTo tanMap (S' : Set (AddCircle (1 : ℝ))) (P.roots.toFinset : Set ℝ) := by
      intro u hu
      have hne_half : u ≠ halfPt := (Finset.mem_erase.mp hu).1
      obtain ⟨hne2u, hinc⟩ := hS u (Finset.mem_erase.mp hu).2
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      induction u using Quotient.ind with
      | _ r =>
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact acnodal_tan_poly_zero p r (cos_pi_ne_zero_of_ne_half hne_half) hne2u hinc
    exact Finset.card_le_card_of_injOn tanMap hmaps hinj
  have hroots : P.roots.toFinset.card ≤ 4 :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hP_deg)
  have hS_le : S.card ≤ S'.card + 1 := by
    dsimp only [S']
    by_cases hm : halfPt ∈ S
    · have := Finset.card_erase_add_one hm; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  omega

lemma acnodal_cubic_group_law :
    ∃ φ : AddCircle (1 : ℝ) ≃ SmoothCubicPoints acnodalCubic,
      (∀ u v w : AddCircle (1 : ℝ), u ≠ v → v ≠ w → u ≠ w →
        (collinear3 (φ u).1 (φ v).1 (φ w).1 ↔ u + v + w = 0)) ∧
      (∀ h0 : AddCircle (1 : ℝ), ∀ S : Finset (AddCircle (1 : ℝ)),
        (∀ h ∈ S, 3 • h + h0 = 0) → S.card ≤ 9) ∧
      (∀ p : RP2, ∀ S : Finset (AddCircle (1 : ℝ)),
        (∀ u ∈ S, u ≠ -(2 • u) ∧ incident p (join (φ u).1 (φ (-(2 • u))).1)) → S.card ≤ 6) := by
  have hmem : ∀ t : AddCircle (1 : ℝ),
      vanishesCubic acnodalCubic (acnodalCircleMap t) ∧ ¬ IsSingularCubic acnodalCubic (acnodalCircleMap t) := by
    intro t
    induction t using Quotient.ind with
    | _ r =>
      set a := Real.pi * r
      have hcs : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
      constructor
      · change evalCubic acnodalCubic (Real.cos a, Real.sin a, -Real.sin (3 * a)) = 0
        rw [evalCubic_acnodal, hcs, Real.sin_three_mul]; linear_combination 3 * Real.sin a * hcs
      · change ¬ IsSingularCubic acnodalCubic (mkRP2 (Real.cos a, Real.sin a, -Real.sin (3 * a)) _)
        rw [isSingularCubic_iff_mkRP2]; intro h0
        have hz := congrArg (fun v : Vec3 => v.2.2) h0
        simp only [gradCubic, acnodalCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz
        linarith
  have hbij : Function.Bijective (fun t : AddCircle (1 : ℝ) =>
      (⟨acnodalCircleMap t, hmem t⟩ : SmoothCubicPoints acnodalCubic)) := by
    constructor
    · intro t1 t2 h
      have hval : acnodalCircleMap t1 = acnodalCircleMap t2 := congrArg Subtype.val h
      induction t1 using Quotient.ind with
      | _ r1 =>
        induction t2 using Quotient.ind with
        | _ r2 =>
          obtain ⟨c, -, hvec⟩ := (mkRP2_eq_iff _ _).mp hval
          have h1 : Real.cos (Real.pi * r2) = c * Real.cos (Real.pi * r1) := congrArg (fun v : Vec3 => v.1) hvec
          have h2 : Real.sin (Real.pi * r2) = c * Real.sin (Real.pi * r1) := congrArg (fun v : Vec3 => v.2.1) hvec
          exact (addCircle_eq_of_sin_pi_sub (by rw [mul_sub, Real.sin_sub, h1, h2]; ring)).symm
    · rintro ⟨p, hpv, hps⟩
      set u := repVec p
      have hu_eq : (u.1 ^ 2 + u.2.1 ^ 2) * u.2.2 + 3 * u.1 ^ 2 * u.2.1 - u.2.1 ^ 3 = 0 := by
        rw [vanishesCubic_iff, evalCubic_acnodal] at hpv; exact hpv
      have hpos : 0 < u.1 ^ 2 + u.2.1 ^ 2 := by
        rcases lt_or_eq_of_le (by positivity : 0 ≤ u.1 ^ 2 + u.2.1 ^ 2) with hlt | heq
        · exact hlt
        · exfalso
          have hx0 : u.1 = 0 := by nlinarith
          have hy0 : u.2.1 = 0 := by nlinarith
          apply hps; change gradCubic acnodalCubic u = (0, 0, 0)
          simp [gradCubic, acnodalCubic, hx0, hy0]
      let ρ := Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
      have hρ_sq : ρ ^ 2 = u.1 ^ 2 + u.2.1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      let c0 := u.1 / ρ
      let s0 := u.2.1 / ρ
      have hcs0 : c0 ^ 2 + s0 ^ 2 = 1 := by dsimp only [c0, s0]; field_simp [ne_of_gt hρ_pos]; linarith
      have hc0_le : |c0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg s0], by nlinarith [sq_nonneg s0]⟩
      let θ := if 0 ≤ s0 then Real.arccos c0 else -Real.arccos c0
      have hcosθ : Real.cos θ = c0 := by
        dsimp only [θ]; split_ifs
        · exact Real.cos_arccos (abs_le.mp hc0_le).1 (abs_le.mp hc0_le).2
        · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hc0_le).1 (abs_le.mp hc0_le).2
      have hsinθ : Real.sin θ = s0 := by
        dsimp only [θ]; split_ifs with hs
        · rw [Real.sin_arccos, show 1 - c0 ^ 2 = s0 ^ 2 by linarith, Real.sqrt_sq hs]
        · rw [Real.sin_neg, Real.sin_arccos, show 1 - c0 ^ 2 = s0 ^ 2 by linarith,
            Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs)]; ring
      refine ⟨((θ / Real.pi : ℝ) : AddCircle (1 : ℝ)), Subtype.ext ?_⟩
      change acnodalCircleMap ((θ / Real.pi : ℝ) : AddCircle (1 : ℝ)) = p
      rw [← mkRP2_repVec p]
      have harg : Real.pi * (θ / Real.pi) = θ := mul_div_cancel₀ θ Real.pi_ne_zero
      refine (mkRP2_eq_iff _ _).mpr ⟨ρ, ne_of_gt hρ_pos, ?_⟩
      change u = smul3 ρ (Real.cos (Real.pi * (θ / Real.pi)), Real.sin (Real.pi * (θ / Real.pi)),
        -Real.sin (3 * (Real.pi * (θ / Real.pi))))
      rw [harg, hcosθ, hsinθ, Real.sin_three_mul, hsinθ]; simp only [smul3]
      refine Prod.ext (by dsimp only [c0]; field_simp [ne_of_gt hρ_pos])
        (Prod.ext (by dsimp only [s0]; field_simp [ne_of_gt hρ_pos]) ?_)
      have hz_eq : u.2.2 = (u.2.1 ^ 3 - 3 * u.1 ^ 2 * u.2.1) / ρ ^ 2 := by
        rw [← hρ_sq] at hu_eq; field_simp [ne_of_gt hρ_pos]; linarith
      rw [hz_eq]; dsimp only [s0]; field_simp [ne_of_gt hρ_pos]; rw [hρ_sq]; ring
  refine ⟨Equiv.ofBijective _ hbij, ?_, addCircle_three_smul_card_le_nine, acnodal_dual_degree_bound⟩
  intro u v w huv hvw huw
  have hne_pt : acnodalCircleMap u ≠ acnodalCircleMap v := fun h => huv (hbij.1 (Subtype.ext h))
  change collinear3 (acnodalCircleMap u) (acnodalCircleMap v) (acnodalCircleMap w) ↔ u + v + w = 0
  induction u using Quotient.ind with
  | _ r1 =>
    induction v using Quotient.ind with
    | _ r2 =>
      induction w using Quotient.ind with
      | _ r3 =>
        change collinear3 (mkRP2 _ _) (mkRP2 _ _) (mkRP2 _ _) ↔ _
        rw [collinear3_mkRP2_iff _ _ _ hne_pt, acnodal_det_trig]
        have h12 : Real.sin (Real.pi * r1 - Real.pi * r2) ≠ 0 := by
          rw [← mul_sub]; exact fun h0 => huv (addCircle_eq_of_sin_pi_sub h0)
        have h23 : Real.sin (Real.pi * r2 - Real.pi * r3) ≠ 0 := by
          rw [← mul_sub]; exact fun h0 => hvw (addCircle_eq_of_sin_pi_sub h0)
        have h31 : Real.sin (Real.pi * r3 - Real.pi * r1) ≠ 0 := by
          rw [← mul_sub]; exact fun h0 => huw (addCircle_eq_of_sin_pi_sub h0).symm
        have hfac : 4 * Real.sin (Real.pi * r1 - Real.pi * r2) *
            Real.sin (Real.pi * r2 - Real.pi * r3) * Real.sin (Real.pi * r3 - Real.pi * r1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h12) h23) h31
        rw [mul_eq_zero, or_iff_right hfac, show Real.pi * r1 + Real.pi * r2 + Real.pi * r3 =
          Real.pi * (r1 + r2 + r3) by ring, sin_pi_eq_zero_iff]
        rfl

end Conjectures.Goldbach.GreenTao2013
