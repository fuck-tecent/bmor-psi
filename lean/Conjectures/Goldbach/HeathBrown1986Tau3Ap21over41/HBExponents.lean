import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBDefs
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTransfer

/-!
Box optimization for the exponent 21/41. The estimates are those of
D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic progressions*,
Acta Arith. 47 (1986), §§4–7. We keep the modulus on the left in the
eighth-power inequality. The balance point is W = X^(19/41): both the
principal and long-variable estimates give q D^8 at most X^(181/41)
before the arbitrarily small loss, where D is the discrepancy.
-/

noncomputable section
open Finset
namespace Dwork.Tau
namespace HB

/-- A monomial with q M^8 ≤ X^(181/41) pays the box loss and saves
half of the gap in the modulus exponent. -/
private lemma monomial {X q e M : ℝ} (hX : 1 ≤ X) (hq : 0 < q)
    (h : q ≤ X ^ (21 / 41 - e)) (hM : 0 < M)
    (hcost : Real.log q + 8 * Real.log M ≤ 181 / 41 * Real.log X) :
    X ^ (3 * e / 8) * M ≤ X / q * X ^ (-(e / 2)) := by
  have hx : 0 < X := by positivity
  have hQ := Real.log_le_log hq h
  rw [Real.log_rpow hx] at hQ
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hM.ne', Real.log_rpow hx,
    Real.log_mul (by positivity) (by positivity), Real.log_div hx.ne' hq.ne', Real.log_rpow hx]
  linarith only [hcost, hQ]

private lemma short_side {X q U V W e : ℝ} (hX : 1 ≤ X) (hq : 0 < q)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (he : 0 < e)
    (h : q ≤ X ^ (21 / 41 - e)) (hUV : U ≤ V) (hVW : V ≤ W) (hP : U * V * W ≤ X)
    (hs : q ≤ U ∨ U ^ 3 ≤ q) :
    X ^ (3 * e / 8) * (Real.sqrt q * U) ≤ X / q * X ^ (-(e / 2)) := by
  have hx : 0 < X := by positivity
  have hl := Real.log_nonneg hX
  have hu := Real.log_le_log hU hUV
  have hv := Real.log_le_log hV hVW
  have hp := Real.log_le_log (by positivity) hP
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at hp
  apply monomial hX hq h (by positivity)
  rw [Real.log_mul (by positivity) hU.ne', Real.log_sqrt hq.le]
  rcases hs with h1 | h1
  · have hq1 := Real.log_le_log hq h1
    linarith only [hu, hv, hp, hq1, hl]
  · have hq1 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at hq1
    push_cast at hq1
    have hq2 := Real.log_le_log hq h
    rw [Real.log_rpow hx] at hq2
    linarith only [hq1, hq2, mul_nonneg he.le hl, hl]

private lemma middle {X q U V W e : ℝ} (hX : 1 ≤ X) (hq : 0 < q)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (he : 0 < e)
    (h : q ≤ X ^ (21 / 41 - e)) (hUV : U ≤ V) (hVW : V ≤ W) (hP : U * V * W ≤ X)
    (hw : W ≤ X ^ (19 / 41 : ℝ)) :
    X ^ (3 * e / 8) * (q ^ (5 / 6 : ℝ) + q ^ (1 / 4 : ℝ) * Real.sqrt (U * V) +
      Real.sqrt (q * W)) ≤ 3 * (X / q * X ^ (-(e / 2))) := by
  have hx : 0 < X := by positivity
  have hl := Real.log_nonneg hX
  have hu := Real.log_le_log hU hUV
  have hv := Real.log_le_log hV hVW
  have hp := Real.log_le_log (by positivity) hP
  have hq1 := Real.log_le_log hq h
  have hw1 := Real.log_le_log hW hw
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at hp
  rw [Real.log_rpow hx] at hq1 hw1
  have hq2 : Real.log q ≤ 21 / 41 * Real.log X := by
    linarith only [hq1, mul_nonneg he.le hl]
  rw [mul_add, mul_add]
  have hs (x : ℝ) : 3 * x = x + x + x := by ring
  rw [hs (X / q * X ^ (-(e / 2)))]
  refine add_le_add (add_le_add (monomial hX hq h (by positivity) ?_)
    (monomial hX hq h (by positivity) ?_)) (monomial hX hq h (by positivity) ?_)
  · rw [Real.log_rpow hq]
    linarith only [hq2, hl]
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hq, Real.log_sqrt (by positivity),
      Real.log_mul hU.ne' hV.ne']
    linarith only [hp, hu, hv, hq2, hl]
  · rw [Real.log_sqrt (by positivity), Real.log_mul hq.ne' hW.ne']
    linarith only [hq2, hw1]

private lemma long_side {X q U V W e C D : ℝ} (hX : 1 ≤ X) (hq : 0 < q)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (h : q ≤ X ^ (21 / 41 - e)) (hUV : U ≤ V) (hP : U * V * W ≤ X)
    (hw : X ^ (19 / 41 : ℝ) ≤ W) (hC : 0 < C)
    (hD : q * D ^ 8 ≤ C * X ^ (3 * e) * V ^ 6 * W ^ 2 * U ^ 7) :
    D ≤ max 1 C * (X / q * X ^ (-(e / 2))) := by
  have hx : 0 < X := by positivity
  rcases le_or_gt D 0 with hd|hd
  · exact hd.trans (by positivity)
  have hc : Real.log C ≤ 8 * Real.log (max 1 C) := by
    linarith only [Real.log_le_log hC (le_max_right (1 : ℝ) C),
      Real.log_nonneg (le_max_left (1 : ℝ) C)]
  have hu := Real.log_le_log hU hUV
  have hp := Real.log_le_log (by positivity) hP
  have hq1 := Real.log_le_log hq h
  have hw1 := Real.log_le_log (by positivity) hw
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at hp
  rw [Real.log_rpow hx] at hq1 hw1
  have hmon : 6 * Real.log V + 2 * Real.log W + 7 * Real.log U ≤
      181 / 41 * Real.log X := by linarith only [hu, hp, hw1]
  have hcost := Real.log_le_log (by positivity) hD
  rw [Real.log_mul hq.ne' (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_rpow hx, Real.log_pow, Real.log_pow, Real.log_pow] at hcost
  push_cast at hcost
  apply (Real.log_le_log_iff hd (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div hx.ne' hq.ne', Real.log_rpow hx]
  linarith only [hcost, hmon, hq1, hc]

private theorem ordered (hP : Principal) (hS : Small) (hL : LargeHB)
    {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ,
    2 ≤ X → 2 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (21 / 41 - e) →
    u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-(e / 2)) := by
  obtain ⟨C₁,hC₁,H₁⟩ := hP (3 * e / 8) (by positivity)
  obtain ⟨C₂,hC₂,H₂⟩ := hS (3 * e / 8) (by positivity)
  obtain ⟨C₃,hC₃,H₃⟩ := hL (3 * e) (by positivity)
  let B := 3 * C₁ + C₂ + max 1 C₃
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro X q u U v V w W hX hq hqX hu hv hw hUV hVW hprod a b ha hb
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hU : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hV : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hW : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hUV' : (U : ℝ) ≤ V := by exact_mod_cast hUV
  have hVW' : (V : ℝ) ≤ W := by exact_mod_cast hVW
  have hP' : (U : ℝ) * V * W ≤ X := by exact_mod_cast hprod
  have hQ : q ≤ X := by
    have h := hqX.trans
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 21 / 41 - e ≤ 1))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hc : 0 < max 1 C₃ := by positivity
  rw [mul_assoc B]
  by_cases hsmall : q ≤ U ∨ U ^ 3 ≤ q
  · refine (H₂ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod a b ha hb).trans ?_
    rw [mul_assoc C₂]
    exact mul_le_mul (by unfold B; linarith : C₂ ≤ B)
      (short_side hX1 hq' hU hV hW he hqX hUV' hVW' hP' (by exact_mod_cast hsmall))
      (by positivity) (by unfold B; positivity)
  by_cases hmiddle : (W : ℝ) ≤ (X : ℝ) ^ (19 / 41 : ℝ)
  · refine (H₁ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod a b ha hb).trans ?_
    rw [mul_assoc C₁]
    refine (mul_le_mul_of_nonneg_left
      (middle hX1 hq' hU hV hW he hqX hUV' hVW' hP' hmiddle) hC₁.le).trans ?_
    rw [← mul_assoc C₁]
    exact mul_le_mul_of_nonneg_right (by unfold B; linarith : C₁ * 3 ≤ B) (by positivity)
  push Not at hsmall
  have h8 := H₃ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod hsmall.1.le hsmall.2.le
    a b ha hb
  refine (long_side hX1 hq' hU hV hW hqX hUV' hP' (le_of_not_ge hmiddle) hC₃ h8).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold B; linarith : max 1 C₃ ≤ B) (by positivity)

end HB

/-- Uniform rectangular savings, including empty intervals and unordered endpoints. -/
theorem hb_uniform_box (hP : Principal) (hS : Small) (hL : LargeHB) {ε : ℝ} (hε : 0 < ε) :
    BoxSaving (21 / 41 - ε) (min ε (1 / 10) / 2) := by
  let e := min ε (1 / 10)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C, hC, hbox⟩ := HB.ordered hP hS hL he
  refine ⟨C,hC,?_⟩
  intro X q u U v V w W hX hq hqX hprod a b ha hb
  have hqX' : (q : ℝ) ≤ (X : ℝ) ^ (21 / 41 - e) := by
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    apply hqX.trans
    exact Real.rpow_le_rpow_of_exponent_le hx (by unfold e; linarith [min_le_left ε (1/10)])
  let B := C * ((X : ℝ) / q) * (X : ℝ) ^ (-(e / 2))
  have hB : 0 ≤ B := by unfold B; positivity
  have aux (u U v V w W : ℕ) (hUV : U ≤ V) (hVW : V ≤ W) (h : U * V * W ≤ X) :
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤ B := by
    by_cases hu : u < U
    case neg => simpa only [N, Ioc_eq_empty_of_le (le_of_not_gt hu), sum_empty, sub_zero,
      abs_zero] using hB
    by_cases hv : v < V
    case neg => simpa only [N, Ioc_eq_empty_of_le (le_of_not_gt hv), sum_empty, sum_const_zero,
      sub_zero, abs_zero] using hB
    by_cases hw : w < W
    case neg => simpa only [N, Ioc_eq_empty_of_le (le_of_not_gt hw), sum_empty, sum_const_zero,
      sub_zero, abs_zero] using hB
    exact hbox X q u U v V w W hX hq hqX' hu hv hw hUV hVW h a b ha hb
  have ordered (u U v V w W : ℕ) (hUV : U ≤ V) (h : U * V * W ≤ X) :
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤ B := by
    rcases le_total V W with hVW | hWV
    · exact aux _ _ _ _ _ _ hUV hVW h
    rw [N_swap' q a, N_swap' q b]
    rw [mul_right_comm] at h
    rcases le_total U W with hUW | hWU
    · exact aux _ _ _ _ _ _ hUW hWV h
    rw [N_swap q a, N_swap q b]
    rw [mul_comm U W] at h
    exact aux _ _ _ _ _ _ hWU hUV h
  rcases le_total U V with hUV | hVU
  · exact ordered _ _ _ _ _ _ hUV hprod
  rw [N_swap q a, N_swap q b]
  rw [mul_comm U V] at hprod
  exact ordered _ _ _ _ _ _ hVU hprod

/-- The exact average over the unit classes, using geometric partitioning
and the endpoint estimate from the earlier 58/115 result. -/
theorem hb_saving (hP : Principal) (hS : Small) (hL : LargeHB) {ε : ℝ} (hε : 0 < ε) :
    APSaving (21 / 41 - ε) (min ε (1 / 10) / 32) := by
  rw [show min ε (1 / 10) / 32 = min ε (1 / 10) / 2 / 16 by ring]
  exact ap_of_box (by linarith) (by positivity)
    (by linarith [min_le_right ε (1/10)]) (hb_uniform_box hP hS hL hε)

/-- Transfer to the original statement, including the modulus one and
the prescribed local decision procedures. -/
theorem hb_transfer (hP : Principal) (hS : Small) (hL : LargeHB) :
    (letI := Classical.propDecidable;
    let tau3 : ℕ → ℕ := fun n => ∑ d ∈ Nat.divisors n, (Nat.divisors d).card;
    ∀ (ε : ℝ), 0 < ε →
      ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
        ∀ (X q a : ℕ),
          2 ≤ X → 1 ≤ q → Nat.Coprime a q →
          (q : ℝ) ≤ ((X : ℝ) ^ (((21 : ℝ) / 41) - ε)) →
          |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q), (tau3 n : ℝ)) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), (tau3 n : ℝ))| ≤
            C * ((X : ℝ) / (q : ℝ)) * ((X : ℝ) ^ (-δ))) := by
  intro _ ε hε
  obtain ⟨C, hC, H⟩ := hb_saving hP hS hL hε
  refine ⟨min ε (1 / 10) / 32, C, by positivity, hC, ?_⟩
  intro X q a hX hq ha hqX
  rw [Finset.filter_congr_decidable (Finset.Icc 1 X) (fun n : ℕ => n % q = a % q) _,
      Finset.filter_congr_decidable (Finset.Icc 1 X) (fun n : ℕ => Nat.Coprime n q) _]
  exact H X q a hX hq ha hqX

end Dwork.Tau
