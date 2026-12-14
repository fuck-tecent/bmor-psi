import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauSmall

/-!
Exponent choices for the three box estimates of Heath-Brown
(Acta Arith. 47 (1986), §7). We need only the exponent 58/115;
all the estimates below work up to 101/200.
-/

noncomputable section
open Finset
namespace Dwork.Tau

private lemma principal_cost {X q U V W : ℝ} (hX : 1 ≤ X)
    (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hqX : q ≤ X ^ (101 / 200 : ℝ))
    (hUV : U ≤ V) (hVW : V ≤ W) (hprod : U * V * W ≤ X)
    (hsmall : X ^ (23 / 100 : ℝ) ≤ U)
    (hcase : W ≤ X ^ (48 / 100 : ℝ) ∨ q ≤ X ^ (30 / 100 : ℝ)) :
    q ^ (5 / 6 : ℝ) + q ^ (1 / 4 : ℝ) * Real.sqrt (U * V) +
      Real.sqrt (q * W) ≤ 3 * X ^ (197 / 400 : ℝ) := by
  have hX0 : 0 < X := by positivity
  have hlog := Real.log_nonneg hX
  have hQ := Real.log_le_log hq hqX
  have h1 := Real.log_le_log (by positivity) hsmall
  have h2 := Real.log_le_log hU hUV
  have h3 := Real.log_le_log hV hVW
  have h4 := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at h4
  rw [Real.log_rpow hX0] at hQ h1
  have ha : q ^ (5 / 6 : ℝ) ≤ X ^ (197 / 400 : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hq, Real.log_rpow hX0]
    linarith
  have hb : q ^ (1 / 4 : ℝ) * Real.sqrt (U * V) ≤ X ^ (197 / 400 : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hq,
      Real.log_sqrt (by positivity), Real.log_mul hU.ne' hV.ne', Real.log_rpow hX0]
    linarith
  have hc : Real.sqrt (q * W) ≤ X ^ (197 / 400 : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_sqrt (by positivity), Real.log_mul hq.ne' hW.ne', Real.log_rpow hX0]
    rcases hcase with h | h
    · have h5 := Real.log_le_log hW h
      rw [Real.log_rpow hX0] at h5
      linarith
    · have h5 := Real.log_le_log hq h
      rw [Real.log_rpow hX0] at h5
      linarith
  linarith

private lemma small_cost {X q U : ℝ} (hX : 1 ≤ X) (hq : 0 < q) (hU : 0 < U)
    (hqX : q ≤ X ^ (101 / 200 : ℝ)) (huX : U ≤ X ^ (23 / 100 : ℝ)) :
    Real.sqrt q * U ≤ X ^ (197 / 400 : ℝ) := by
  have hX0 : 0 < X := by positivity
  have hlog := Real.log_nonneg hX
  have hQ := Real.log_le_log hq hqX
  have h1 := Real.log_le_log hU huX
  rw [Real.log_rpow hX0] at hQ h1
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hU.ne', Real.log_sqrt hq.le, Real.log_rpow hX0]
  linarith

private lemma large_cost {X q U V W : ℝ} (hX : 1 ≤ X)
    (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hqX : q ≤ X ^ (101 / 200 : ℝ))
    (hUV : U ≤ V) (hprod : U * V * W ≤ X)
    (hsmall : X ^ (23 / 100 : ℝ) ≤ U) (hcase : X ^ (48 / 100 : ℝ) ≤ W) :
    U ≤ X ^ (26 / 100 : ℝ) ∧ V ≤ X ^ (29 / 100 : ℝ) ∧ U * V ≤ X ^ (52 / 100 : ℝ) ∧
    V ^ (3 / 4 : ℝ) * U ^ (1 / 2 : ℝ) * q ^ (1 / 4 : ℝ) *
    (1 + U ^ (3 / 8 : ℝ) * q ^ (-1 / 8 : ℝ)) ≤ 2 * X ^ (197 / 400 : ℝ) := by
  have hX0 : 0 < X := by positivity
  have hlog := Real.log_nonneg hX
  have hQ := Real.log_le_log hq hqX
  have h1 := Real.log_le_log (by positivity) hsmall
  have h2 := Real.log_le_log hU hUV
  have h3 := Real.log_le_log (by positivity) hcase
  have h4 := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at h4
  rw [Real.log_rpow hX0] at hQ h1 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Real.log_le_log_iff hU (by positivity)).mp
    rw [Real.log_rpow hX0]
    linarith
  · apply (Real.log_le_log_iff hV (by positivity)).mp
    rw [Real.log_rpow hX0]
    linarith
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul hU.ne' hV.ne', Real.log_rpow hX0]
    linarith
  · rw [mul_add, mul_one, two_mul]
    apply add_le_add
    · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_rpow hU, Real.log_rpow hV,
        Real.log_rpow hq, Real.log_rpow hX0]
      linarith
    · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_rpow hU, Real.log_rpow hV,
        Real.log_rpow hq, Real.log_rpow hU, Real.log_rpow hq, Real.log_rpow hX0]
      linarith

private lemma pay_box {X C K T : ℝ} (hX : 1 ≤ X)
    (hC : 0 < C) (hCK : C ≤ K) (hT : T ≤ 3 * X ^ (197 / 400 : ℝ)) :
    C * X ^ (1 / 2000 : ℝ) * T ≤ 3 * K * X ^ (493 / 1000 : ℝ) := by
  have hX0 : 0 < X := by positivity
  refine (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ C * X ^ (1 / 2000 : ℝ))).trans ?_
  calc
    _ = 3 * C * X ^ (493 / 1000 : ℝ) := by
      rw [show (493 / 1000 : ℝ) = 1 / 2000 + 197 / 400 by norm_num,
        Real.rpow_add hX0]
      ring
    _ ≤ _ := by gcongr

private lemma sorted_box (hp : Principal) (hl : Large) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ,
    2 ≤ X → 2 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (101 / 200 : ℝ) →
    u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      C * (X : ℝ) ^ (493 / 1000 : ℝ) := by
  obtain ⟨C₁, hC₁, H₁⟩ := hp (1 / 2000) (by norm_num)
  obtain ⟨C₂, hC₂, H₂⟩ := small (1 / 2000) (by norm_num)
  obtain ⟨C₃, hC₃, H₃⟩ := hl (1 / 2000) (by norm_num)
  refine ⟨3 * (C₁ + C₂ + C₃), by positivity, ?_⟩
  intro X q u U v V w W hX hq hqX hu hv hw hUV hVW hprod a b ha hb
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hU : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hV : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hW : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hQ : q ≤ X := by
    have h := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (101:ℝ)/200 ≤ 1))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hUV' : (U : ℝ) ≤ V := by exact_mod_cast hUV
  have hVW' : (V : ℝ) ≤ W := by exact_mod_cast hVW
  have hP : (U : ℝ) * V * W ≤ X := by exact_mod_cast hprod
  by_cases hs : (U : ℝ) ≤ (X : ℝ) ^ (23 / 100 : ℝ)
  · refine (H₂ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod a b ha hb).trans
      (pay_box hx hC₂ (by linarith) ?_)
    exact (small_cost hx hq' hU hqX hs).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  by_cases hc : (W : ℝ) ≤ (X : ℝ) ^ (48 / 100 : ℝ) ∨ (q : ℝ) ≤ (X : ℝ) ^ (30 / 100 : ℝ)
  · exact (H₁ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod a b ha hb).trans
      (pay_box hx hC₁ (by linarith)
        (principal_cost hx hq' hU hV hW hqX hUV' hVW' hP (le_of_not_ge hs) hc))
  push Not at hc
  obtain ⟨h1, h2, h3, h4⟩ :=
    large_cost hx hq' hU hV hW hqX hUV' hP (le_of_not_ge hs) hc.1.le
  refine (H₃ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod h1 h2 h3 hc.2.le
    a b ha hb).trans (pay_box hx hC₃ (by linarith) ?_)
  exact h4.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem N_swap (q a : ℕ) (I J K : Finset ℕ) : N q a I J K = N q a J I K := by
  unfold N
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [mul_comm x y]

theorem N_swap' (q a : ℕ) (I J K : Finset ℕ) : N q a I J K = N q a I K J := by
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  rw [mul_right_comm]

/-- The univariate exponent cost, with no ordering conditions on the three boxes. -/
theorem uniform_box (hp : Principal) (hl : Large) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ,
    2 ≤ X → 1 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (101 / 200 : ℝ) →
    U * V * W ≤ X → ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      C * (X : ℝ) ^ (493 / 1000 : ℝ) := by
  obtain ⟨C, hC, hbox⟩ := sorted_box hp hl
  refine ⟨C, hC, ?_⟩
  intro X q u U v V w W hX hq hqX hprod a b ha hb
  by_cases hq' : 2 ≤ q
  case neg =>
    rw [show q = 1 by omega]
    simp only [N, Nat.mod_one, ite_true, sub_self, abs_zero]
    positivity
  have haux (u U v V w W : ℕ) (hUV : U ≤ V) (hVW : V ≤ W) (h : U * V * W ≤ X) :
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      C * (X : ℝ) ^ (493 / 1000 : ℝ) := by
    by_cases hu : u < U
    case neg => simp [N, Ioc_eq_empty_of_le (le_of_not_gt hu)]; positivity
    by_cases hv : v < V
    case neg => simp [N, Ioc_eq_empty_of_le (le_of_not_gt hv)]; positivity
    by_cases hw : w < W
    case neg => simp [N, Ioc_eq_empty_of_le (le_of_not_gt hw)]; positivity
    exact hbox X q u U v V w W hX hq' hqX hu hv hw hUV hVW h a b ha hb
  have hsort (u U v V w W : ℕ) (hUV : U ≤ V) (h : U * V * W ≤ X) :
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      C * (X : ℝ) ^ (493 / 1000 : ℝ) := by
    rcases le_total V W with hVW | hWV
    · exact haux _ _ _ _ _ _ hUV hVW h
    rw [N_swap' q a, N_swap' q b]
    rw [mul_right_comm] at h
    rcases le_total U W with hUW | hWU
    · exact haux _ _ _ _ _ _ hUW hWV h
    rw [N_swap q a, N_swap q b]
    rw [mul_comm U W] at h
    exact haux _ _ _ _ _ _ hWU hUV h
  rcases le_total U V with hUV | hVU
  · exact hsort _ _ _ _ _ _ hUV hprod
  rw [N_swap q a, N_swap q b]
  rw [mul_comm U V] at hprod
  exact hsort _ _ _ _ _ _ hVU hprod

end Dwork.Tau
