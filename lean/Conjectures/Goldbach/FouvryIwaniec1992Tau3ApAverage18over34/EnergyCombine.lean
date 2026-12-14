import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEShift

/-!
The original sum is controlled by an integral of shifted sums and
a sixth-power remainder. For the integral we separate frequency zero
before using the bound on the nonconstant part of the mixed sum.
-/

noncomputable section
open Finset MeasureTheory
namespace Dwork.Tau.Mean
open Geom

private def integralSum (a : ℤ) (Q V H U : ℕ) (α : ℕ → ℕ → ℂ) : ℝ :=
  ∑ c ∈ Ioc (Q / 2) Q, ∑ d ∈ Recip.units c 0 V, ∫ t in Set.Icc (1 : ℝ) 2,
    ‖shifted a c d U H α t‖ ^ 2

private lemma aggregate_shift (a : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q V H U : ℕ, 1 ≤ U → 1 ≤ H →
      ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
        energy a Q V H U α ≤ K * (integralSum a Q V H U α +
          (Q : ℝ) * V * (H : ℝ) ^ 2 * (U : ℝ) ^ 2 * ((H : ℝ) / U) ^ 6) := by
  obtain ⟨K,hK,hshift⟩ := shifted_bound a
  refine ⟨K,hK,?_⟩
  intro Q V H U hU hH α hα
  let T := (H : ℝ) ^ 2 * (U : ℝ) ^ 2 * ((H : ℝ) / U) ^ 6
  have hcount : (∑ c ∈ Ioc (Q / 2) Q, ∑ _d ∈ Recip.units c 0 V, T) ≤
      (Q : ℝ) * V * (H : ℝ) ^ 2 * (U : ℝ) ^ 2 * ((H : ℝ) / U) ^ 6 := by
    have hT : 0 ≤ T := by unfold T; positivity
    calc
      _ ≤ ∑ _c ∈ Ioc (Q / 2) Q, (V : ℝ) * T := by
        refine sum_le_sum fun c _ => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Recip.units_card_le c 0 V) hT
      _ ≤ (Q : ℝ) * (V * T) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le Q (Q / 2)) (by positivity)
      _ = _ := by unfold T; ring
  unfold energy
  refine (sum_le_sum fun c _ => sum_le_sum fun d _ => hshift c d U H hU hH α hα).trans ?_
  simp_rw [← mul_sum, sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hcount) hK.le

private lemma split_cross (s : Finset ℕ) (f g k : ℕ → ℂ) {B : ℝ}
    (h : ∀ r, ‖g r‖ ≤ B) :
    (∑ r ∈ s, (f r * g r + k r).re) ≤ (∑ r ∈ s, ‖f r‖) * B + ∑ r ∈ s, ‖k r‖ := by
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h r) (norm_nonneg _)) le_rfl

private lemma aggregate_cost {Q U V H X η Z D O : ℝ}
    (hq : 0 < Q) (hv : 0 < V) (hu : 0 < U) (hh : 0 < H) (hx : 1 ≤ X)
    (hux : U ≤ X) (hqx : Q ≤ X) (he : 0 < η) (hz : 0 < Z) (hd : 0 < D) (ho : 0 < O) :
    D * U ^ (η / 2) * H * U * (Z * Q ^ (1 + η / 2) * V) +
      O * Q ^ η * (Real.sqrt (Q * V) * max (U ^ 2) Q * H * U + Q * H ^ 2 * U ^ 2) +
      Q * V * H ^ 2 * U ^ 2 * (H / U) ^ 6 ≤
    (D * Z + O + 1) * X ^ η * price Q V H U := by
  let F := Real.sqrt (Q * V) * max (U ^ 2) Q * H * U + Q * H ^ 2 * U ^ 2
  let T := Q * V * H ^ 2 * U ^ 2 * (H / U) ^ 6
  have hf : 0 ≤ F := by unfold F; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have hs : price Q V H U = Q * V * H * U + F + H ^ 2 * U ^ 2 + T := by
    unfold F T price
    ring
  have h₁ : D * U ^ (η / 2) * H * U * (Z * Q ^ (1 + η / 2) * V) ≤
      D * Z * X ^ η * (Q * V * H * U) := by
    rw [Real.rpow_add hq, Real.rpow_one]
    calc
      _ ≤ D * X ^ (η / 2) * H * U * (Z * (Q * X ^ (η / 2)) * V) := by gcongr
      _ = D * Z * (X ^ (η / 2) * X ^ (η / 2)) * (Q * V * H * U) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by positivity), show η / 2 + η / 2 = η by ring]
  have h₂ : O * Q ^ η * F ≤ O * X ^ η * F := by gcongr
  have h₃ : T ≤ X ^ η * T := le_mul_of_one_le_left ht (Real.one_le_rpow hx he.le)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  rw [hs]
  calc
    _ ≤ D * Z * X ^ η * (Q * V * H * U + F + H ^ 2 * U ^ 2 + T) +
        O * X ^ η * (Q * V * H * U + F + H ^ 2 * U ^ 2 + T) +
        X ^ η * (Q * V * H * U + F + H ^ 2 * U ^ 2 + T) := by
      have hp : 0 ≤ Q * V * H * U := by positivity
      have hm : 0 ≤ H ^ 2 * U ^ 2 := by positivity
      gcongr <;> linarith only [hp, hf, ht, hm]
    _ = _ := by ring

/-- A sufficient set of estimates for the quadratic mean. The zero
frequency uses half of the allowed exponent for the row coefficients
and half for the modulus sum. -/
theorem energy_of_cross {a : ℤ}
    (hshift : ∀ Q V H U : ℕ, 1 ≤ V → 256 * V ≤ Q → 1 ≤ U →
      ∀ α : ℕ → ℕ → ℂ,
        (∑ c ∈ Ioc (Q / 2) Q, ∑ d ∈ Recip.units c 0 V, ∫ t in Set.Icc (1 : ℝ) 2,
          ‖shifted a c d U H α t‖ ^ 2) ≤ ∑ r ∈ rows U,
          (cSum a U H α r 0 * mainCross r Q ((Q : ℝ) / (4 * V)) (fun _ => 1) +
            mainCross r Q ((Q : ℝ) / (4 * V)) (trig (ns a U H) (cSum a U H α r))).re)
    (hzero : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ r Q V : ℕ, 1 ≤ V → 256 * V ≤ Q →
      ‖mainCross r Q ((Q : ℝ) / (4 * V)) (fun _ => 1)‖ ≤ K * (Q : ℝ) ^ (1 + ε) * V)
    (hdiag : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ U H : ℕ, 1 ≤ H → H ≤ U →
      ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
        (∑ r ∈ rows U, ‖cSum a U H α r 0‖) ≤ K * (U : ℝ) ^ ε * H * U)
    (hmain : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ Q V H U : ℕ, 1 ≤ V → 256 * V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V → Q ≤ U ^ 2 * V →
      ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
        (∑ r ∈ rows U, ‖mainCross r Q ((Q : ℝ) / (4 * V)) (trig (ns a U H) (cSum a U H α r))‖) ≤
          K * (Q : ℝ) ^ ε * (Real.sqrt ((Q : ℝ) * V) * max ((U : ℝ) ^ 2) Q * H * U +
            (Q : ℝ) * (H : ℝ) ^ 2 * (U : ℝ) ^ 2)) : EnergyBound a := by
  intro η he
  obtain ⟨K,hK,hk⟩ := aggregate_shift a
  obtain ⟨Z,hZ,hz⟩ := hzero (η / 2) (by positivity)
  obtain ⟨D,hD,hd⟩ := hdiag (η / 2) (by positivity)
  obtain ⟨O,hO,ho⟩ := hmain η he
  refine ⟨K * (D * Z + O + 1), by positivity, ?_⟩
  intro X Q V H U hX hQ hQX hV hVQ hH hHU hU hUV hQU α hα
  have h₁ := hshift Q V H U hV hVQ hU α
  have h₂ := split_cross (rows U) (fun r => cSum a U H α r 0)
    (fun r => mainCross r Q ((Q : ℝ) / (4 * V)) (fun _ => 1))
    (fun r => mainCross r Q ((Q : ℝ) / (4 * V)) (trig (ns a U H) (cSum a U H α r)))
    (fun r => hz r Q V hV hVQ)
  have h₃ := add_le_add
    (mul_le_mul_of_nonneg_right (hd U H hH hHU α hα)
      (by positivity : 0 ≤ Z * (Q : ℝ) ^ (1 + η / 2) * V))
    (ho Q V H U hV hVQ hH hHU hUV hQU α hα)
  have h₄ := aggregate_cost (by positivity : (0 : ℝ) < Q) (by positivity : (0 : ℝ) < V)
    (by positivity : (0 : ℝ) < U) (by positivity : (0 : ℝ) < H)
    (by exact_mod_cast (show 1 ≤ X by omega) : (1 : ℝ) ≤ X)
    (by exact_mod_cast (show U ≤ X by omega)) (by exact_mod_cast hQX) he hZ hD hO
  refine (hk Q V H U hU hH α hα).trans ?_
  rw [mul_assoc K, mul_assoc K]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add (h₁.trans (h₂.trans h₃)) le_rfl).trans h₄) hK.le

end Dwork.Tau.Mean
