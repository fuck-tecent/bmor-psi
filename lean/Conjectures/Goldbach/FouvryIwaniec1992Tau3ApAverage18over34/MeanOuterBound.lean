import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanOuterCost
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.HardRange
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBExponents

/-!
Separation of the ordered nonempty boxes outside the central range.
The low moduli use the pointwise theorem at level 21/41. For larger
moduli the three box estimates are compared before summing in q.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Outer

private lemma large_range {X q U V W e : ℝ} (hx : 1 ≤ X) (hq : 0 < q)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (he : 0 < e)
    (hlo : X ^ (51 / 100 : ℝ) ≤ q) (hhi : q ≤ X ^ (9 / 17 - e))
    (huv : U ≤ V) (hvw : V ≤ W) (hp : U * V * W ≤ X)
    (hs : X ^ (7 / 34 : ℝ) ≤ U) : U ≤ q ∧ q ≤ U ^ 3 := by
  have hx₀ : 0 < X := by positivity
  have h₁ := Real.log_le_log (by positivity) hlo
  have h₂ := Real.log_le_log hq hhi
  have h₃ := Real.log_le_log (by positivity) hs
  rw [Real.log_rpow hx₀] at h₁ h₂ h₃
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by positivity) hw.ne', Real.log_mul hu.ne' hv.ne'] at ht
  have hl := Real.log_nonneg hx
  constructor
  · apply (Real.log_le_log_iff hu hq).mp
    linarith only [ht, Real.log_le_log hu huv, Real.log_le_log hv hvw, h₁, hl]
  · apply (Real.log_le_log_iff hq (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    linarith only [h₂, h₃, hl, mul_nonneg he.le hl]

lemma pointwise (hP : Principal) (hS : Small) (hL : LargeHB)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 1000) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ,
      3 ≤ X → 1 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - e) →
      u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
      ((q : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) ∨ ¬ CoreBox X u U v V w W) →
      ∀ a b : ℕ, a.Coprime q → b.Coprime q →
        (q : ℝ) * |N q a (Ioc u U) (Ioc v V) (Ioc w W) -
          N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤ C * (X : ℝ) ^ (1 - e / 2) := by
  obtain ⟨C₀,hC₀,H₀⟩ := hb_uniform_box hP hS hL he
  obtain ⟨C₁,hC₁,H₁⟩ := hP (e / 2) (by positivity)
  obtain ⟨C₂,hC₂,H₂⟩ := hS (e / 2) (by positivity)
  obtain ⟨C₃,hC₃,H₃⟩ := hL (3 * e) (by positivity)
  let C := C₀ + C₁ * 3 + C₂ + max 1 C₃
  have hm : 0 < max 1 C₃ := by positivity
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro X q u U v V w W hX hq hqX hu hv hw hUV hVW hprod hout a b ha hb
  have h₂ : 2 ≤ X := by omega
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ : 0 < (X : ℝ) := by positivity
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  by_cases hq₂ : 2 ≤ q
  case neg =>
    rw [show q = 1 by omega]
    simp only [N, Nat.mod_one, ite_true, sub_self, abs_zero, mul_zero]
    positivity
  by_cases hlo : (q : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ)
  · have hhb := hlo.trans (Real.rpow_le_rpow_of_exponent_le hx
      (by linarith : (51 / 100 : ℝ) ≤ 21 / 41 - e))
    have hb₀ := H₀ X q u U v V w W h₂ hq₂ hhb hprod a b ha hb
    rw [min_eq_left (by linarith : e ≤ 1 / 10)] at hb₀
    refine (mul_le_mul_of_nonneg_left hb₀ hq₀.le).trans ?_
    calc
      _ = C₀ * (X : ℝ) ^ (1 - e / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hx₀, Real.rpow_one]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  have hQ : q ≤ X := by
    have ht := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 9 / 17 - e ≤ 1))
    rw [Real.rpow_one] at ht
    exact_mod_cast ht
  have hU : (0 : ℝ) < U := by exact_mod_cast Nat.zero_lt_of_lt hu
  have hV : (0 : ℝ) < V := by exact_mod_cast Nat.zero_lt_of_lt hv
  have hW : (0 : ℝ) < W := by exact_mod_cast Nat.zero_lt_of_lt hw
  have huv : (U : ℝ) ≤ V := by exact_mod_cast hUV
  have hvw : (V : ℝ) ≤ W := by exact_mod_cast hVW
  have hp : (U : ℝ) * V * W ≤ X := by exact_mod_cast hprod
  by_cases hs : (U : ℝ) ≤ (X : ℝ) ^ (7 / 34 : ℝ)
  · have hb₂ := H₂ X q u U v V w W h₂ hq₂ hQ hu hv hw hUV hVW hprod a b ha hb
    refine (mul_le_mul_of_nonneg_left hb₂ hq₀.le).trans ?_
    rw [mul_assoc C₂, mul_left_comm (q : ℝ) C₂]
    exact mul_le_mul (by unfold C; linarith : C₂ ≤ C) (small_cost hx hq₀ hU he hqX hs)
      (by positivity) hc.le
  by_cases ht : (W : ℝ) ≤ (X : ℝ) ^ (7 / 17 : ℝ)
  · have hb₁ := H₁ X q u U v V w W h₂ hq₂ hQ hu hv hw hUV hVW hprod a b ha hb
    refine (mul_le_mul_of_nonneg_left hb₁ hq₀.le).trans ?_
    rw [mul_assoc C₁, mul_left_comm (q : ℝ) C₁]
    refine (mul_le_mul_of_nonneg_left
      (principal_cost hx hq₀ hU hV hW he hqX huv hvw hp ht) hC₁.le).trans ?_
    rw [← mul_assoc C₁]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  have hu' := (lt_of_not_ge hs).le
  have hw' : (X : ℝ) ^ (25 / 51 : ℝ) ≤ W := by
    by_contra! hcontra
    exact (hout.resolve_left hlo)
      ⟨hu,hv,hw,hUV,hVW,hprod,hu',(lt_of_not_ge ht).le,hcontra.le⟩
  obtain ⟨hl,hh⟩ := large_range hx hq₀ hU hV hW he (lt_of_not_ge hlo).le hqX huv hvw hp hu'
  have hb₃ := H₃ X q u U v V w W h₂ hq₂ hQ hu hv hw hUV hVW hprod
    (by exact_mod_cast hl) (by exact_mod_cast hh) a b ha hb
  exact (large_cost hx hq₀ hU hV hW hqX huv hp hw' hC₃ hb₃).trans
    (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))

end Dwork.Tau.Mean.Outer
