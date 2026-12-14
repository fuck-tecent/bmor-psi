import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Base
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Contour

namespace SpBWA
namespace Tw
open SpBW Finset ArithmeticFunction GoldbachDensity GoldbachDensityProgression FrontierTwist
noncomputable section

def mv (f : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (n + 1), f m * (vonMangoldt m : ℂ) * phase t m

def mainTw (n : ℕ) (t : ℝ) : ℂ :=
  (n : ℂ) ^ (1 - t * Complex.I) / (1 - t * Complex.I)

lemma phase_norm (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma discrepancy {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (t : ℝ)
    (f g : ℕ → ℂ) (h : ∀ m, m.Coprime q → f m = g m)
    (h' : ∀ m, ¬ m.Coprime q → ‖f m - g m‖ ≤ 1) :
    ‖mv f n t - mv g n t‖ ≤ Real.log q / Real.log 2 * Real.log n := by
  unfold mv
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine le_trans ?_ (sum_vonMangoldt_not_coprime_le_logs q n hq hn)
  rw [sum_filter]
  apply sum_le_sum
  intro m _
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, phase_norm, mul_one,
    Complex.norm_of_nonneg (vonMangoldt_nonneg (n:=m))]
  by_cases hm : m.Coprime q
  · simp [h m hm, hm]
  · rw [ite_eq_left hm]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (h' m hm)

lemma change_level {q d n : ℕ} (hd : d ∣ q) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (ψ : DirichletCharacter ℂ d) (t : ℝ) :
    ‖mv (fun m => (ψ.changeLevel hd) (m : ZMod q)) n t - mv (fun m => ψ (m : ZMod d)) n t‖ ≤
      Real.log q / Real.log 2 * Real.log n := by
  apply discrepancy hq hn
  · intro m hm
    simpa using ψ.changeLevel_eq_cast_of_dvd' hd (show IsCoprime (m:ℤ) (q:ℤ) from hm.cast)
  · intro m hm
    have hz := MulChar.map_nonunit (ψ.changeLevel hd) (mt (ZMod.isUnit_iff_coprime m q).mp hm)
    rw [hz, zero_sub, norm_neg]
    exact ψ.norm_le_one _

lemma expansion {q n : ℕ} [NeZero q] (hq : 1 ≤ q) (hn : 1 ≤ n)
    (g : ZMod q → ℂ) (hg : ∀ u, ‖g u‖ = 1) (t : ℝ) :
    ‖mv (fun m => g (m : ZMod q)) n t -
      ∑ χ : DirichletCharacter ℂ q, charCoefficient (fun u => g (u:ZMod q)) χ *
        mv (fun m => χ (m : ZMod q)) n t‖ ≤ Real.log q / Real.log 2 * Real.log n := by
  classical
  let cf := charCoefficient (fun u : (ZMod q)ˣ => g (u:ZMod q))
  let f := fun m : ℕ => ∑ χ, cf χ * χ (m:ZMod q)
  have he : (∑ χ, cf χ * mv (fun m => χ (m : ZMod q)) n t) = mv f n t := by
    simp only [mv, f, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact sum_comm
  change ‖_ - (∑ χ, cf χ * mv (fun m => χ (m : ZMod q)) n t)‖ ≤ _
  rw [he]
  apply discrepancy hq hn
  · intro m hm
    have hi := charCoefficient_inversion (fun u : (ZMod q)ˣ => g (u:ZMod q)) (ZMod.unitOfCoprime m hm)
    simp only [ZMod.coe_unitOfCoprime] at hi
    exact hi.symm
  · intro m hm
    have hz (χ : DirichletCharacter ℂ q) : χ (m:ZMod q) = 0 :=
      MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime m q).mp hm)
    simp [f, hz, hg]

lemma prime_discrepancy {n : ℕ} (hn : 1 ≤ n)
    (g : ℕ → ℂ) (hg : ∀ m, ‖g m‖ = 1) (t : ℝ) :
    ‖(∑ m ∈ Icc 1 n, (w m : ℂ) * g m * phase t m) - mv g n t‖ ≤
    2 * Real.sqrt n * Real.log n := by
  have hi : Icc 1 n = Ioc 0 n := by ext; simp; omega
  have h0 : vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
  unfold mv
  rw [Nat.range_eq_Icc_zero_sub_one _ (by omega), Nat.add_sub_cancel, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n),
    h0, Complex.ofReal_zero, mul_zero, zero_mul, zero_add, hi, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases hp : Nat.Prime m
  · simp [w, hp, vonMangoldt_apply_prime hp, mul_comm (g m)]
  · simp [w, hp, hg, phase_norm, abs_of_nonneg (vonMangoldt_nonneg (n:=m))]

lemma log_large {Y : ℝ} (hY : 16 ≤ Y) : 1 ≤ Real.log Y := by
  have hlo := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ Y by linarith)
  rw [Real.log_pow] at hlo
  norm_num at hlo
  linarith [Real.log_two_gt_d9]

lemma log_scale {Y d n t : ℝ} (hY : 16 ≤ Y) (hd₀ : 1 ≤ d) (hd : d ≤ Y)
    (hn₀ : 1 ≤ n) (hn : n ≤ Y) (ht : |t| ≤ 64 * Y) :
    Real.log (4 * d * (2 * |t| + (n + 2) ^ 3 + 2 + 2)) ^ 2 ≤ (7 * Real.log Y) ^ 2 := by
  have h1 : 1 ≤ Y := by linarith
  have hy : 0 < Y := by linarith
  have hn1 : 0 < n := by linarith
  have hd1 : 0 < d := by linarith
  have harg : 1 ≤ 4 * d * (2 * |t| + (n + 2) ^ 3 + 2 + 2) := by
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    have := pow_nonneg (show 0 ≤ n + 2 by linarith) 3
    linarith [abs_nonneg t]
  apply pow_le_pow_left₀ (Real.log_nonneg harg)
  have hcube : (n + 2)^3 ≤ 8 * Y^3 := by
    have h := pow_le_pow_left₀ (show 0 ≤ n + 2 by linarith) (show n + 2 ≤ 2 * Y by linarith) 3
    linarith
  have h3 : Y ≤ Y^3 := le_self_pow₀ h1 (by norm_num)
  have hprod : 4 * d * (2 * |t| + (n + 2) ^ 3 + 2 + 2) ≤ Y ^ 7 := by
    calc
      _ ≤ 4 * Y * (140 * Y ^ 3) := by gcongr; linarith
      _ = 560 * Y ^ 4 := by ring
      _ ≤ Y ^ 3 * Y ^ 4 := by
        have h := pow_le_pow_left₀ (by norm_num) hY 3
        gcongr
        linarith
      _ = Y ^ 7 := by ring
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith) hprod

lemma log_bad {q n : ℕ} {Y : ℝ} (hY : 16 ≤ Y) (hq : 1 ≤ q) (hQ : (q:ℝ) ≤ Y)
    (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y) :
    Real.log q / Real.log 2 * Real.log n ≤ 2 * Real.sqrt n * Real.log Y ^ 2 := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log Y := (by norm_num : (0:ℝ) ≤ 1).trans (log_large hY)
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : Real.log q / Real.log 2 ≤ 2 * Real.log Y := by
    rw [div_le_iff₀ h2]
    have h := Real.log_le_log (by linarith) hQ
    nlinarith [mul_nonneg hL (sub_nonneg.mpr (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]))]
  calc
    _ ≤ 2 * Real.log Y * Real.log Y := mul_le_mul he (Real.log_le_log (by linarith) hN)
      (Real.log_nonneg hn1) (by positivity)
    _ = 2 * 1 * Real.log Y ^ 2 := by ring
    _ ≤ _ := by gcongr; exact Real.one_le_sqrt.mpr hn1

lemma primitive_est (gr : GR) {d n : ℕ} [NeZero d] {Y t : ℝ}
    (hY : 16 ≤ Y) (hD : (d:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y) (ht : |t| ≤ 64 * Y)
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) :
    ‖mv (fun m => ψ (m : ZMod d)) n t - (if ψ = 1 then mainTw n t else 0)‖ ≤
      98 * primTwistedConst * Real.sqrt n * Real.log Y ^ 2 := by
  have hd₀ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from NeZero.pos d)
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL := log_scale hY hd₀ hD hn₀ hN ht
  have hsqrt : Real.sqrt ((n:ℝ)+1) ≤ 2 * Real.sqrt n := by
    calc
      _ ≤ Real.sqrt ((2:ℝ)^2 * n) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  apply (primitive_twisted_vonMangoldt_bound ψ hprim hn t (gr d ψ)).trans
  have hp := primTwistedConst_pos
  calc
    _ ≤ primTwistedConst * (2 * Real.sqrt n) * (7 * Real.log Y) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hp.le) hL (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma character_est (gr : GR) {q n : ℕ} [NeZero q] {Y t : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y) (ht : |t| ≤ 64 * Y)
    (χ : DirichletCharacter ℂ q) :
    ‖mv (fun m => χ (m : ZMod q)) n t - (if χ = 1 then mainTw n t else 0)‖ ≤
      (2 + 98 * primTwistedConst) * Real.sqrt n * Real.log Y ^ 2 := by
  have hq : 1 ≤ q := NeZero.pos q
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd : (χ.conductor : ℝ) ≤ Y := (Nat.cast_le.mpr (Nat.le_of_dvd hq χ.conductor_dvd_level)).trans hQ
  have hc := change_level χ.conductor_dvd_level hq hn χ.primitiveCharacter t
  rw [χ.changeLevel_primitiveCharacter] at hc
  have h₁ : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff (χ := χ.primitiveCharacter) χ.conductor_dvd_level)
  simp only [h₁]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (mv (fun m => χ.primitiveCharacter (m : ZMod χ.conductor)) n t) _).trans
  refine (add_le_add (hc.trans (log_bad hY hq hQ hn hN))
    (primitive_est gr hY hd hn hN ht χ.primitiveCharacter χ.primitiveCharacter_isPrimitive)).trans_eq ?_
  ring

lemma additive_est (gr : GR) {q n : ℕ} [NeZero q] {Y t : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y) (ht : |t| ≤ 64 * Y)
    (g : ZMod q → ℂ) (hg : ∀ u, ‖g u‖ = 1) :
    ‖(∑ m ∈ Icc 1 n, (w m : ℂ) * g (m:ZMod q) * phase t m) -
      charCoefficient (fun u : (ZMod q)ˣ => g (u:ZMod q)) 1 * mainTw n t‖ ≤
      (6 + 98 * primTwistedConst) * Real.log Y ^ 2 * Real.sqrt q * Real.sqrt n := by
  classical
  have hq : 1 ≤ q := NeZero.pos q
  have hq₀ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hs := Real.one_le_sqrt.mpr hq₀
  have hL := log_large hY
  have hp := primTwistedConst_pos
  let f := fun m : ℕ => g (m : ZMod q)
  let cf := charCoefficient (fun u : (ZMod q)ˣ => g (u:ZMod q))
  let A := fun χ : DirichletCharacter ℂ q => mv (fun m => χ (m : ZMod q)) n t
  have hA := additive_twist_error (q:=q) (g:=fun u => g (u:ZMod q))
    (fun _ => hg _) A (mainTw n t) (by positivity : 0 ≤ (2 + 98 * primTwistedConst) *
      Real.sqrt n * Real.log Y ^ 2) (character_est gr hY hQ hn hN ht)
  have herr : 2 * Real.sqrt n * Real.log n ≤ 2 * Real.sqrt n * Real.log Y ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.log_le_log (by positivity) hN).trans (by nlinarith)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (mv f n t) _).trans
  refine le_trans (add_le_add ((prime_discrepancy hn f (fun _ => hg _) t).trans herr)
    ((norm_sub_le_norm_sub_add_norm_sub _ (∑ χ, cf χ * A χ) _).trans
    (add_le_add ((expansion hq hn g hg t).trans (log_bad hY hq hQ hn hN)) hA))) ?_
  have htq : Real.sqrt q.totient ≤ Real.sqrt q :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.totient_le q))
  have hsq : 2 * Real.sqrt n * Real.log Y ^ 2 ≤ Real.sqrt q * (2 * Real.sqrt n * Real.log Y ^ 2) :=
    le_mul_of_one_le_left (by positivity) hs
  exact (add_le_add hsq (add_le_add hsq (mul_le_mul_of_nonneg_right htq (by positivity)))).trans_eq (by ring)

lemma phase_eq (t : ℝ) (m : ℕ) : phase (-(2 * Real.pi * t)) m = e (t * Real.log m) := by
  simp only [phase, e, neg_neg, mul_assoc]

lemma rat_eq (q a m : ℕ) [NeZero q] :
    rationalAdditivePhase q a (m : ZMod q) = e (m * ((a:ℝ)/q)) := by
  rw [rationalAdditivePhase_nat]
  unfold e
  push_cast
  congr 1
  ring

lemma principal_eq {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    charCoefficient (fun u : (ZMod q)ˣ => rationalAdditivePhase q a u) 1 = (c q : ℂ) := by
  rw [rationalAdditive_principal q a ha]
  unfold c
  push_cast
  rfl

end
end Tw
open Tw SpBW Finset FrontierTwist GoldbachDensity
theorem twists (gr : GR) (C : ℝ) (hc : 4 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧
  ∀ (X : ℝ), 16 ≤ X → ∀ (q a : ℕ), 1 ≤ q → (q:ℝ) ≤ C * X → a.Coprime q →
  ∀ (n : ℕ), 1 ≤ n → (n:ℝ) ≤ C * X → ∀ t : ℝ, |t| ≤ 8 * C * X →
    ‖(∑ m ∈ Icc 1 n, (w m : ℂ) * e (m*((a:ℝ)/q)) * e (t * Real.log m)) -
      (c q : ℂ) * ((n:ℂ) ^ (1 + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) / (1 + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))‖ ≤
      K * Real.log X ^ 2 * Real.sqrt q * Real.sqrt n := by
  have hc₀ : 0 < C := by linarith
  have hcl : 0 ≤ Real.log C := Real.log_nonneg (by linarith)
  have hp := primTwistedConst_pos
  refine ⟨(6 + 98 * primTwistedConst) * (Real.log C + 1)^2,
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)), ?_⟩
  intro X hX q a hq hQ ha n hn hN t ht
  let _ : NeZero q := ⟨by omega⟩
  have hx : 0 < X := by linarith
  have hY : 16 ≤ C * X := by nlinarith
  have ht' : |-(2 * Real.pi * t)| ≤ 64 * (C * X) := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    exact (mul_le_mul (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8) ht
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h := additive_est gr hY hQ hn hN ht' (rationalAdditivePhase q a)
    (norm_rationalAdditivePhase q a)
  simp only [phase_eq, rat_eq, principal_eq ha, mainTw, Complex.ofReal_neg, neg_mul, sub_neg_eq_add] at h
  refine h.trans ?_
  have hlog : Real.log (C * X) ≤ (Real.log C + 1) * Real.log X := by
    rw [Real.log_mul hc₀.ne' hx.ne']
    nlinarith [log_large hX]
  have hy : 0 ≤ Real.log (C * X) := Real.log_nonneg (by linarith)
  calc
    _ ≤ (6 + 98 * primTwistedConst) * ((Real.log C + 1) * Real.log X)^2 *
        Real.sqrt q * Real.sqrt n := by gcongr
    _ = _ := by ring
end SpBWA
