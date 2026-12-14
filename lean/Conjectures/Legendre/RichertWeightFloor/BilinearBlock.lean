import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.AveragedWeyl
import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput

section BilinearInvFactsPart

open Finset

namespace LegendreFloor.Bilinear

noncomputable section

def inversePhaseDeriv (c α : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  c * (j.factorial : ℝ) / (α - t) ^ (j + 1)

theorem hasDerivAt_inversePhaseDeriv (c α t : ℝ) (j : ℕ) (ht : t < α) :
    HasDerivAt (inversePhaseDeriv c α j) (inversePhaseDeriv c α (j + 1) t) t := by
  have hsub : HasDerivAt (fun x : ℝ => α - x) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_const t α).fun_sub (hasDerivAt_id' t)
  have hn : α - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hpow := hsub.fun_pow (j + 1)
  have hc := hasDerivAt_const t (c * (j.factorial : ℝ))
  have hd := hc.fun_div hpow (pow_ne_zero (j + 1) hn)
  have he :
      (0 * (α - t) ^ (j + 1) -
        c * (j.factorial : ℝ) * ((j + 1 : ℕ) * (α - t) ^ (j + 1 - 1) * -1)) /
          ((α - t) ^ (j + 1)) ^ 2 = inversePhaseDeriv c α (j + 1) t := by
    unfold inversePhaseDeriv
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, zero_mul, zero_sub,
      mul_neg, neg_neg]
    apply (div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero (j + 1) hn))
      (pow_ne_zero (j + 1 + 1) hn)).mpr
    rw [pow_succ (α - t) (j + 1), pow_succ (α - t) j]
    ring
  exact he ▸ hd

theorem inv_interval_card_le {Y α : ℝ} {p q : ℤ} (hY : 2 ≤ Y)
    (hband : ∀ j ∈ Icc p q, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) :
    ((Icc p q).card : ℝ) ≤ Y := by
  by_cases hpq : p ≤ q
  · have hp := (hband p (mem_Icc.mpr ⟨le_rfl, hpq⟩)).2
    have hq := (hband q (mem_Icc.mpr ⟨hpq, le_rfl⟩)).1
    have hcard : ((Icc p q).card : ℤ) = q + 1 - p := Int.card_Icc_of_le p q (by omega)
    have hcardR : ((Icc p q).card : ℝ) = (q : ℝ) + 1 - p := by exact_mod_cast hcard
    linarith only [hp, hq, hY, hcardR]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hpq)]
    simpa using (show 0 ≤ Y by linarith only [hY])

theorem inv_interval_real_band {Y α : ℝ} {p q : ℤ} (hY : 4 ≤ Y) (hpq : p ≤ q)
    (hband : ∀ j ∈ Icc p q, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) :
    ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), Y / 4 ≤ α - t ∧ α - t ≤ Y := by
  intro t ht
  have hp := (hband p (mem_Icc.mpr ⟨le_rfl, hpq⟩)).2
  have hq := (hband q (mem_Icc.mpr ⟨hpq, le_rfl⟩)).1
  exact ⟨by linarith only [ht.2, hq, hY], by linarith only [ht.1, hp]⟩

theorem inversePhaseDeriv_band {c Y α t : ℝ} (hc : 0 < c) (hY : 0 < Y)
    (hl : Y / 4 ≤ α - t) (hu : α - t ≤ Y) (r : ℕ) :
    c / Y ^ (r + 1) ≤ inversePhaseDeriv c α r t ∧
      inversePhaseDeriv c α r t ≤
        ((r.factorial : ℝ) * 4 ^ (r + 1)) * (c / Y ^ (r + 1)) := by
  have ht : 0 < α - t := lt_of_lt_of_le (by positivity) hl
  have hfact : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hden : 0 < (Y / 4 : ℝ) ^ (r + 1) := by positivity
  constructor
  · calc
      c / Y ^ (r + 1) ≤ c / (α - t) ^ (r + 1) :=
        div_le_div_of_nonneg_left hc.le (pow_pos ht _) (pow_le_pow_left₀ ht.le hu _)
      _ ≤ _ := div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfact hc.le) (pow_pos ht _).le
  · calc
      inversePhaseDeriv c α r t ≤ c * r.factorial / (Y / 4) ^ (r + 1) :=
        div_le_div_of_nonneg_left (by positivity) hden (pow_le_pow_left₀ (by positivity) hl _)
      _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring

end

end LegendreFloor.Bilinear

end BilinearInvFactsPart

section BilinearInvFifthPart

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_neg)

namespace LegendreFloor.Bilinear

noncomputable section

theorem inv_eC_eq_eK (x : ℝ) : IwaniecLaborde.eC x = eK x := by
  unfold IwaniecLaborde.eC eK
  congr 1
  push_cast
  ring

theorem norm_sum_inv_phase {Y α c : ℝ} {p q : ℤ} (hY : 2 ≤ Y)
    (hband : ∀ j ∈ Icc p q, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) :
    ‖∑ j ∈ Icc p q, IwaniecLaborde.eC (-c / (α - (j : ℝ)))‖ ≤ Y := by
  calc
    _ ≤ ∑ j ∈ Icc p q, ‖IwaniecLaborde.eC (-c / (α - (j : ℝ)))‖ := norm_sum_le _ _
    _ = ((Icc p q).card : ℝ) := by simp [inv_eC_eq_eK]
    _ ≤ Y := inv_interval_card_le hY hband

set_option maxHeartbeats 1200000 in
theorem inv_derivative_of_signed {r : ℕ} {σ τ D : ℝ} (hD : 4 ≤ D)
    (hvd : ∀ (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam : ℝ}, 0 < U → 0 < lam →
      ((Icc p q).card : ℝ) ≤ U →
      (∀ j < r, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t) →
      (∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1),
        lam ≤ f r t ∧ f r t ≤ ((r.factorial : ℝ) * 4 ^ (r + 1)) * lam) →
      ‖∑ j ∈ Icc p q, eK (f 0 j)‖ ≤ D * (U * lam ^ σ + U ^ τ * lam ^ (-σ)))
    {Y α c : ℝ} (hY : 2 ≤ Y) (hc : 0 < c) (p q : ℤ)
    (hband : ∀ j ∈ Icc p q, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) :
    ‖∑ j ∈ Icc p q, IwaniecLaborde.eC (-c / (α - (j : ℝ)))‖ ≤
      D * (1 + Y * (c / Y ^ (r + 1)) ^ σ + Y ^ τ * (c / Y ^ (r + 1)) ^ (-σ)) := by
  let lam := c / Y ^ (r + 1)
  change _ ≤ D * (1 + Y * lam ^ σ + Y ^ τ * lam ^ (-σ))
  have hY0 : 0 < Y := by linarith only [hY]
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hfirst : 0 ≤ Y * lam ^ σ := by positivity
  have hlast : 0 ≤ Y ^ τ * lam ^ (-σ) := by positivity
  by_cases hpq : p ≤ q
  · by_cases hY4 : 4 ≤ Y
    · have ht := inv_interval_real_band hY4 hpq hband
      have h := hvd (inversePhaseDeriv c α) p q hY0 hlam (inv_interval_card_le hY hband)
        (fun j _ t hx => hasDerivAt_inversePhaseDeriv c α t j (by have := (ht t hx).1; linarith only [this, hY0]))
        (fun t hx => inversePhaseDeriv_band hc hY0 (ht t hx).1 (ht t hx).2 r)
      rw [← Complex.norm_conj, map_sum] at h
      simp only [← eK_neg, inversePhaseDeriv, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add,
        pow_one] at h
      simp only [inv_eC_eq_eK, neg_div]
      have hmargin : Y * lam ^ σ + Y ^ τ * lam ^ (-σ) ≤
          1 + Y * lam ^ σ + Y ^ τ * lam ^ (-σ) := by linarith only
      exact h.trans (mul_le_mul_of_nonneg_left hmargin hD0)
    · apply (norm_sum_inv_phase (c := c) hY hband).trans
      calc
        Y ≤ D := (le_of_not_ge hY4).trans hD
        _ ≤ D * (1 + Y * lam ^ σ + Y ^ τ * lam ^ (-σ)) :=
          le_mul_of_one_le_right hD0 (by linarith only [hfirst, hlast])
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hpq), sum_empty, norm_zero]
    exact mul_nonneg hD0 (by linarith only [hfirst, hlast])

theorem inv_fifth_derivative_bound {Y α c : ℝ} (hY : 2 ≤ Y) (hc : 0 < c) (p q : ℤ)
    (hband : ∀ j ∈ Icc p q, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) :
    ‖∑ j ∈ Icc p q, IwaniecLaborde.eC (-c / (α - (j : ℝ)))‖ ≤
      15728640 * (1 + Y * (c / Y ^ 6) ^ (1 / 30 : ℝ) +
        Y ^ (7 / 8 : ℝ) * (c / Y ^ 6) ^ (-(1 / 30 : ℝ))) := by
  refine inv_derivative_of_signed (r := 5) (by norm_num) ?_ hY hc p q hband
  intro f u v U lam hU hlam hsize hd h5
  have h := RivatSargos2001.fifth_derivative_signed f u v hU hlam
    (A := ((5 : ℕ).factorial : ℝ) * 4 ^ (5 + 1 : ℕ))
    (by norm_num [Nat.factorial]) hsize hd h5
  norm_num [Nat.factorial] at h ⊢
  exact h

end

end LegendreFloor.Bilinear

end BilinearInvFifthPart

section BilinearInvHigherPart

open Finset
open RivatSargos2001
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
  (eK eK_norm eK_neg backwardDifferences vdC_second_derivative)

namespace LegendreFloor.Bilinear

noncomputable section

private theorem phaseSize_le_one (f : ℝ → ℝ) (p q : ℤ) {U : ℝ} (hU : 0 < U)
    (hsize : ((Icc p q).card : ℝ) ≤ U) : phaseSize U f p q ≤ 1 := by
  apply (div_le_one hU).mpr
  calc
    _ ≤ ∑ n ∈ Icc p q, ‖eK (f (n : ℝ))‖ := norm_sum_le _ _
    _ = ((Icc p q).card : ℝ) := by simp
    _ ≤ U := hsize

private theorem phaseSize_neg (f : ℝ → ℝ) (p q : ℤ) (U : ℝ) :
    phaseSize U (fun t => -f t) p q = phaseSize U f p q := by
  unfold phaseSize
  rw [← Complex.norm_conj (∑ n ∈ Icc p q, eK (f n)), map_sum]
  simp only [← eK_neg]

private theorem nat_interval_translate (F : ℝ → ℝ) (p q : ℤ) :
    (∑ n ∈ Icc p q, eK (F (n : ℝ))) =
      ∑ n ∈ Ioc 0 (q - p + 1).toNat, eK (F ((p : ℝ) - 1 + (n : ℝ))) := by
  apply sum_bij (fun n _ => (n - p + 1).toNat)
  · intro n hn
    have hh := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn m hm he
    have h1 := mem_Icc.mp hn
    have h2 := mem_Icc.mp hm
    omega
  · intro n hn
    have hh := mem_Ioc.mp hn
    refine ⟨p - 1 + (n : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    have hh := mem_Icc.mp hn
    have hZ : ((n - p + 1).toNat : ℤ) = n - p + 1 := Int.toNat_of_nonneg (by omega)
    have hR : ((n - p + 1).toNat : ℝ) = (n : ℝ) - p + 1 := by exact_mod_cast hZ
    rw [hR]
    congr 2
    ring

private theorem second_phaseSize (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ} (hU : 0 < U)
    (hlam : 0 < lam) (hA : 1 ≤ A) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (h2 : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f 2 t ∧ f 2 t ≤ A * lam) :
    phaseSize U (f 0) p q ≤ 8 * (A * Real.sqrt lam + 1 / (U * Real.sqrt lam)) := by
  by_cases hpq : p ≤ q
  · let T := (q - p + 1).toNat
    have htInt : (T : ℤ) = q - p + 1 := Int.toNat_of_nonneg (by omega)
    have htReal : (T : ℝ) = (q : ℝ) - p + 1 := by exact_mod_cast htInt
    have htU : (T : ℝ) ≤ U := by
      have hcard : (Icc p q).card = T := by rw [Int.card_Icc]; congr 1; omega
      rwa [hcard] at hsize
    let G := fun n : ℕ => f 0 ((p : ℝ) - 1 + n)
    have hdisc (n : ℕ) (hn0 : 0 < n) (hnT : n < T) :
        lam ≤ (G (n + 1 + 1) - G (n + 1)) - (G (n + 1) - G n) ∧
        (G (n + 1 + 1) - G (n + 1)) - (G (n + 1) - G n) ≤ A * lam := by
      let x := (p : ℝ) - 1 + n
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have hn2 : (n : ℝ) + 1 ≤ T := by exact_mod_cast hnT
      have hdom : Set.Icc x (x + ([1, 1] : List ℝ).sum) ⊆ Set.Icc (p : ℝ) ((q : ℝ) + 1) := by
        intro y hy
        norm_num only [List.sum_cons, List.sum_nil, add_zero] at hy
        dsimp [x] at hy
        exact ⟨by linarith only [hy.1, hn1], by linarith only [hy.2, hn2, htReal]⟩
      obtain ⟨y, hy, he⟩ := differences_mean_value [1, 1] (by simp) f x (by
        intro j hj t ht
        exact hd j (by simpa using hj) t (hdom ht))
      norm_num only [backwardDifferences, List.length_cons, List.length_nil, List.prod_cons,
        List.prod_nil, Nat.reduceAdd, mul_one, one_mul, neg_one_sq] at he
      have hval : (G (n + 1 + 1) - G (n + 1)) - (G (n + 1) - G n) = f 2 y := by
        simp only [G, Nat.cast_add, Nat.cast_one]
        rw [show (p : ℝ) - 1 + (n + 1 + 1) = x + 1 + 1 by dsimp [x]; ring,
          show (p : ℝ) - 1 + (n + 1) = x + 1 by dsimp [x]; ring]
        change _ - _ - (_ - f 0 x) = _
        linarith only [he]
      exact hval ▸ h2 y (hdom hy)
    have hs := vdC_second_derivative (f := G) (a := 0) (b := T)
      (Nat.zero_le T) hlam hA (fun n hn ht => (hdisc n hn ht).1) (fun n hn ht => (hdisc n hn ht).2)
    unfold phaseSize
    rw [nat_interval_translate]
    apply (div_le_div_of_nonneg_right hs hU.le).trans
    rw [Nat.cast_zero, sub_zero]
    have hm : A * (T : ℝ) * Real.sqrt lam ≤ A * U * Real.sqrt lam :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htU (by linarith only [hA]))
        (Real.sqrt_nonneg _)
    calc
      _ ≤ 8 * (A * U * Real.sqrt lam + 1 / Real.sqrt lam) / U := by gcongr
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hlam).ne']
  · unfold phaseSize
    rw [Icc_eq_empty_of_lt (lt_of_not_ge hpq), sum_empty, norm_zero, zero_div]
    have hA0 : 0 ≤ A := by linarith only [hA]
    positivity

private theorem shiftMean_pow_two_pow (L : ℕ) (F : ℤ → ℝ) (r : ℕ) :
    shiftMean L F ^ (2 ^ r) ≤ shiftMean L (fun h => F h ^ (2 ^ r)) := by
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    simp only [pow_succ' 2 r, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (shiftMean_square L F) _).trans (ih _)

private theorem vdc_power_step (f : ℝ → ℝ) (p q : ℤ) (L r : ℕ) {U : ℝ}
    (hL : 1 ≤ L) (hLU : (L : ℝ) ≤ U) (hsize : ((Icc p q).card : ℝ) ≤ U) :
    phaseSize U f p q ^ (2 ^ (r + 1)) ≤
      8 ^ (2 ^ r) * ((1 / (L : ℝ)) ^ (2 ^ r) +
        shiftMean L (fun h => phaseSize U (phaseShift h f) p (q - h) ^ (2 ^ r))) := by
  let F := fun h => phaseSize U (phaseShift h f) p (q - h)
  let X : ℝ := 1 / (L : ℝ)
  let M := shiftMean L F
  have hU : 0 < U := (show 0 < (L : ℝ) by exact_mod_cast hL).trans_le hLU
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hM : 0 ≤ M := shiftMean_nonneg L F fun _ _ => div_nonneg (norm_nonneg _) hU.le
  have hs : phaseSize U f p q ^ 2 ≤ 4 * (X + M) := by
    have h := normalized_vdc_mean f p q L hL hLU hsize
    change _ ≤ 2 * X + 4 * M at h
    linarith only [h, hX]
  have hmax : X + M ≤ 2 * max X M := by
    linarith only [le_max_left X M, le_max_right X M]
  have hm : (max X M) ^ (2 ^ r) ≤ X ^ (2 ^ r) + M ^ (2 ^ r) := by
    rcases le_total X M with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg hX _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hM _)
  rw [pow_succ' 2 r, pow_mul]
  calc
    _ ≤ (4 * (X + M)) ^ (2 ^ r) := pow_le_pow_left₀ (sq_nonneg _) hs _
    _ ≤ (8 * max X M) ^ (2 ^ r) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hmax]) _
    _ = 8 ^ (2 ^ r) * (max X M) ^ (2 ^ r) := mul_pow _ _ _
    _ ≤ 8 ^ (2 ^ r) * (X ^ (2 ^ r) + M ^ (2 ^ r)) := by gcongr
    _ ≤ _ := by gcongr; exact shiftMean_pow_two_pow L F r

private theorem forward_derivative_chain (f : ℕ → ℝ → ℝ) (r : ℕ) (p q h : ℤ)
    (hh : 1 ≤ h) {lam A : ℝ}
    (hd : ∀ j < r + 1, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1),
      HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 1) t ∧ f (r + 1) t ≤ A * lam) :
    let g := fun j t => f j (t + (h : ℝ)) - f j t
    (∀ j < r, ∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
      HasDerivAt (g j) (g (j + 1) t) t) ∧
    (∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
      lam * (h : ℝ) ≤ g r t ∧ g r t ≤ A * (lam * (h : ℝ))) := by
  intro g
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hspan (t : ℝ) (ht : t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1)) :
      Set.Icc t (t + (h : ℝ)) ⊆ Set.Icc (p : ℝ) ((q : ℝ) + 1) := by
    intro x hx
    have hu := ht.2
    push_cast at hu
    exact ⟨ht.1.trans hx.1, by linarith only [hx.2, hu]⟩
  constructor
  · intro j hj t ht
    have h0 := hd j (by omega) t (hspan t ht ⟨le_rfl, by linarith only [hh0]⟩)
    have h1 := hd j (by omega) (t + (h : ℝ))
      (hspan t ht ⟨by linarith only [hh0], le_rfl⟩)
    simpa only [g, Function.comp_def, id, mul_one, Pi.sub_def] using
      (h1.comp t ((hasDerivAt_id t).add_const (h : ℝ))).fun_sub h0
  · intro t ht
    have d x (hx : x ∈ Set.Icc t (t + (h : ℝ))) :=
      hd r (by omega) x (hspan t ht hx)
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (f r) (f (r + 1))
      (show t < t + (h : ℝ) by linarith only [hh0])
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => d x ⟨hx.1.le, hx.2.le⟩)
    rw [show t + (h : ℝ) - t = h by ring, eq_div_iff hh0.ne'] at he
    change f (r + 1) x * (h : ℝ) = g r t at he
    rw [← he]
    exact ⟨mul_le_mul_of_nonneg_right (hr x (hspan t ht ⟨hx.1.le, hx.2.le⟩)).1 hh0.le,
      by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (hr x (hspan t ht ⟨hx.1.le, hx.2.le⟩)).2 hh0.le⟩

private def inverseMomentConst : ℕ → ℝ
  | 0 => 8
  | r + 1 => 8 ^ (2 ^ r) * (1 + 2 * inverseMomentConst r)

private theorem one_le_inverseMomentConst (r : ℕ) : 1 ≤ inverseMomentConst r := by
  induction r with
  | zero => norm_num [inverseMomentConst]
  | succ r ih =>
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith only [ih])

set_option maxHeartbeats 1600000 in
private theorem higher_moment (r : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ} {k : ℕ}
    (hU : 0 < U) (hlam : 0 < lam) (hA : 1 ≤ A) (hk : 1 ≤ k)
    (hcap : (k : ℝ) ^ (2 ^ r) ≤ U) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 2) t ∧ f (r + 2) t ≤ A * lam) :
    phaseSize U (f 0) p q ^ (2 ^ r) ≤ inverseMomentConst r *
      (1 / (k : ℝ) ^ (2 ^ r) +
        A * Real.sqrt lam * (k : ℝ) ^ (2 ^ r - 1) +
        (1 / (U * Real.sqrt lam)) / (k : ℝ) ^ (2 ^ r - 1)) := by
  induction r generalizing f q k lam with
  | zero =>
    have h := second_phaseSize f p q hU hlam hA hsize hd hr
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hh : 0 ≤ 1 / (k : ℝ) := by positivity
    simpa only [pow_zero, pow_one, Nat.sub_self, div_one, mul_one, inverseMomentConst] using
      h.trans (mul_le_mul_of_nonneg_left
        (by linarith only [hh] : A * Real.sqrt lam + 1 / (U * Real.sqrt lam) ≤
          1 / (k : ℝ) + A * Real.sqrt lam + 1 / (U * Real.sqrt lam)) (by norm_num : (0 : ℝ) ≤ 8))
  | succ r ih =>
    let K : ℝ := k
    let L := k ^ 2
    let m : ℕ := 2 ^ r
    let C := inverseMomentConst r
    let X : ℝ := 1 / K ^ (2 * m)
    let P := A * Real.sqrt lam * (K ^ 2) ^ (m - 1)
    let Q := (1 / (U * Real.sqrt lam)) / (K ^ 2) ^ (m - 1)
    let B := A * Real.sqrt lam * K ^ (2 * m - 1)
    let J := (1 / (U * Real.sqrt lam)) / K ^ (2 * m - 1)
    let F := fun h => phaseSize U (phaseShift h (f 0)) p (q - h) ^ m
    have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
    have hK : 0 < K := zero_lt_one.trans_le hK1
    have hm : 1 ≤ m := Nat.one_le_two_pow
    have hExp : 2 ^ (r + 1) = 2 * m := pow_succ' _ _
    have hExp' : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    have hL : 1 ≤ L := one_le_pow₀ hk
    have hUcap : (L : ℝ) ^ m ≤ U := by
      change ((k ^ 2 : ℕ) : ℝ) ^ m ≤ U
      rw [Nat.cast_pow, ← pow_mul, ← hExp]
      exact hcap
    have hLU : (L : ℝ) ≤ U := by
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hLm : (L : ℝ) ≤ (L : ℝ) ^ m := by
        simpa only [pow_one] using pow_le_pow_right₀ hL1 hm
      exact hLm.trans hUcap
    have hA0 : 0 ≤ A := by linarith only [hA]
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hC : 0 ≤ C := zero_le_one.trans (one_le_inverseMomentConst r)
    have hpoint (h : ℤ) (hh : h ∈ Ico (1 : ℤ) L) :
        F h ≤ C * (X + P * shiftRoot h + Q * shiftInvRoot h) := by
      have hh0 := (mem_Ico.mp hh).1
      have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
      let g := fun j t => f j (t + (h : ℝ)) - f j t
      have hchain := forward_derivative_chain f (r + 2) p q h hh0
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hd)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hr)
      change (∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
        HasDerivAt (g j) (g (j + 1) t) t) ∧
        (∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
          lam * (h : ℝ) ≤ g (r + 2) t ∧ g (r + 2) t ≤ A * (lam * (h : ℝ))) at hchain
      have hs' : ((Icc p (q - h)).card : ℝ) ≤ U :=
        (Nat.cast_le.mpr (card_le_card (Icc_subset_Icc le_rfl (by omega)))).trans hsize
      have hshift : phaseShift h (f 0) = fun t => -g 0 t := by
        funext t
        dsimp [phaseShift, g]
        ring
      change phaseSize U (phaseShift h (f 0)) p (q - h) ^ m ≤ _
      rw [hshift, phaseSize_neg]
      have hi := ih g (q - h) (mul_pos hlam hhR) hL hUcap hs' hchain.1 hchain.2
      change _ ≤ C * (1 / (L : ℝ) ^ m + A * Real.sqrt (lam * (h : ℝ)) * (L : ℝ) ^ (m - 1) +
        (1 / (U * Real.sqrt (lam * (h : ℝ)))) / (L : ℝ) ^ (m - 1)) at hi
      apply hi.trans_eq
      have hLK : (L : ℝ) = K ^ 2 := by dsimp only [L, K]; exact Nat.cast_pow _ _
      rw [hLK, Real.sqrt_mul hlam.le]
      dsimp only [X, P, Q, shiftRoot, shiftInvRoot]
      rw [pow_mul K 2 m]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have havg : shiftMean L F ≤ C * (X + P * Real.sqrt L + Q * (2 / Real.sqrt L)) := by
      apply (shiftMean_mono L hpoint).trans
      rw [shiftMean_mul, shiftMean_add, shiftMean_add, shiftMean_mul, shiftMean_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (shiftMean_const L hX)
          (mul_le_mul_of_nonneg_left (shiftMean_root L) hP))
          (mul_le_mul_of_nonneg_left (shiftMean_invRoot L hL) hQ)) hC
    have hrootL : Real.sqrt (L : ℝ) = K := by
      change Real.sqrt ((k ^ 2 : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Real.sqrt_sq hK.le]
    have hPX : P * K = B := by
      dsimp only [P, B]
      rw [mul_assoc (A * Real.sqrt lam), ← pow_mul, ← pow_succ, hExp']
    have hQX : Q * (2 / K) = 2 * J := by
      dsimp only [Q, J]
      rw [← pow_mul, show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hrootL, hPX, hQX] at havg
    have hdiag : (1 / (L : ℝ)) ^ m = X := by
      simp only [L, Nat.cast_pow, div_pow, one_pow, X, ← pow_mul, K]
    have hv := vdc_power_step (f 0) p q L r hL hLU hsize
    change _ ≤ 8 ^ m * ((1 / (L : ℝ)) ^ m + shiftMean L F) at hv
    rw [hdiag, hExp] at hv
    rw [hExp]
    change _ ≤ (8 : ℝ) ^ m * (1 + 2 * C) * (X + B + J)
    calc
      _ ≤ (8 : ℝ) ^ m * (X + C * (X + B + 2 * J)) :=
        hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl havg) (by positivity))
      _ ≤ (8 : ℝ) ^ m * (1 + 2 * C) * (X + B + J) := by
        rw [mul_assoc (8 ^ m)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hB, hJ, mul_nonneg hC hX, mul_nonneg hC hB]

def higherDerivativeConstant (r : ℕ) : ℝ :=
  2 + 2 * inverseMomentConst r * (1 + 2 ^ (2 ^ r))

theorem two_le_higherDerivativeConstant (r : ℕ) : 2 ≤ higherDerivativeConstant r := by
  have h := (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_inverseMomentConst r)
  unfold higherDerivativeConstant
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 1600000 in
private theorem higher_derivative_size (r : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ}
    (hU : 0 < U) (hlam : 0 < lam) (hA : 1 ≤ A) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 2) t ∧ f (r + 2) t ≤ A * lam) :
    let m : ℕ := 2 ^ r
    let d : ℕ := 2 * m - 1
    let R := lam ^ (-(1 / (2 * (d : ℝ)) : ℝ))
    let W := U ^ (1 / (m : ℝ) : ℝ)
    phaseSize U (f 0) p q ≤ higherDerivativeConstant r * A * (1 / R + R / W) := by
  intro m d R W
  let C := inverseMomentConst r
  let D := higherDerivativeConstant r
  let T := D * A
  let Z := phaseSize U (f 0) p q
  let x := 1 / R
  let y := R / W
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hD := two_le_higherDerivativeConstant r
  have hT : 2 ≤ T := hD.trans (le_mul_of_one_le_right (by linarith only [hD]) hA)
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hR : 0 < R := Real.rpow_pos_of_pos hlam _
  have hW : 0 < W := Real.rpow_pos_of_pos hU _
  have hZ : 0 ≤ Z := div_nonneg (norm_nonneg _) hU.le
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hWpow : W ^ m = U := by
    dsimp only [W]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le, one_div_mul_cancel hmR.ne', Real.rpow_one]
  change Z ≤ T * (x + y)
  by_cases hsmall : 1 ≤ R
  · let k := ⌈R⌉₊
    let K : ℝ := k
    have hKlo : R ≤ K := Nat.le_ceil _
    have hKhi : K ≤ 2 * R := by
      have h := Nat.ceil_lt_add_one hR.le
      change K < R + 1 at h
      linarith only [h, hsmall]
    have hK : 0 < K := hR.trans_le hKlo
    have hk : 1 ≤ k := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := hsmall.trans hKlo
      exact_mod_cast hkR
    by_cases hcap : K ^ m ≤ U
    · have hmoment := higher_moment r f p q hU hlam hA hk hcap hsize hd hr
      change Z ^ m ≤ C * (1 / K ^ m + A * Real.sqrt lam * K ^ (m - 1) +
        (1 / (U * Real.sqrt lam)) / K ^ (m - 1)) at hmoment
      have hC : 0 ≤ C := zero_le_one.trans (one_le_inverseMomentConst r)
      have hA0 : 0 ≤ A := zero_le_one.trans hA
      have hRp : R ^ d = (Real.sqrt lam)⁻¹ := by
        dsimp only [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
          show -(1 / (2 * (d : ℝ)) : ℝ) * (d : ℝ) = -(1 / 2 : ℝ) by field_simp,
          Real.rpow_neg hlam.le, Real.sqrt_eq_rpow]
      have hS : Real.sqrt lam * R ^ (m - 1) = x ^ m := by
        have hcast : d = m + (m - 1) := by dsimp [d]; omega
        have hs : R ^ d * Real.sqrt lam = 1 := by
          rw [hRp, inv_mul_cancel₀ (Real.sqrt_pos.mpr hlam).ne']
        rw [hcast, pow_add] at hs
        dsimp only [x]
        rw [div_pow, one_pow, eq_div_iff (pow_ne_zero _ hR.ne')]
        linear_combination hs
      have hYpow : y ^ m = R ^ m / U := by dsimp [y]; rw [div_pow, hWpow]
      have hdiag : 1 / K ^ m ≤ x ^ m := by
        dsimp only [x]
        rw [div_pow, one_pow]
        exact div_le_div_of_nonneg_left zero_le_one (pow_pos hR _) (pow_le_pow_left₀ hR.le hKlo _)
      have hpos : Real.sqrt lam * K ^ (m - 1) ≤ 2 ^ (m - 1) * x ^ m := by
        calc
          _ ≤ Real.sqrt lam * (2 * R) ^ (m - 1) := by gcongr
          _ = _ := by rw [mul_pow, ← hS]; ring
      have hneg : (1 / (U * Real.sqrt lam)) / K ^ (m - 1) ≤ y ^ m := by
        calc
          _ ≤ (1 / (U * Real.sqrt lam)) / R ^ (m - 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hR _) (pow_le_pow_left₀ hR.le hKlo _)
          _ = _ := by rw [div_div, mul_assoc, hS, hYpow]; dsimp [x]; rw [div_pow, one_pow]; field_simp
      have hx' := pow_le_pow_left₀ hx (le_add_of_nonneg_right hy : x ≤ x + y) m
      have hy' := pow_le_pow_left₀ hy (le_add_of_nonneg_left hx : y ≤ x + y) m
      have ha₁ := le_mul_of_one_le_left (by positivity : 0 ≤ x ^ m) hA
      have ha₂ := le_mul_of_one_le_left (by positivity : 0 ≤ y ^ m) hA
      have hp₂ : (2 : ℝ) ^ (m - 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos' : A * Real.sqrt lam * K ^ (m - 1) ≤ A * (2 ^ m * x ^ m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hpos.trans (mul_le_mul_of_nonneg_right hp₂ (pow_nonneg hx _))) hA0
      have hnumeric :
          1 / K ^ m + A * Real.sqrt lam * K ^ (m - 1) +
              (1 / (U * Real.sqrt lam)) / K ^ (m - 1) ≤
            2 * (1 + 2 ^ m) * A * (x + y) ^ m := by
        have hM := mul_le_mul_of_nonneg_left hx' (show 0 ≤ (2 : ℝ) ^ m * A by positivity)
        have hMX := mul_le_mul_of_nonneg_left hx' hA0
        have hMY := mul_le_mul_of_nonneg_left hy' hA0
        have hrem : 0 ≤ 2 ^ m * A * (x + y) ^ m := by positivity
        nlinarith only [hdiag, hpos', hneg, ha₁, ha₂, hM, hMX, hMY, hrem]
      apply (pow_le_pow_iff_left₀ hZ (by positivity : 0 ≤ T * (x + y)) (by omega : m ≠ 0)).mp
      have hTpow : T ≤ T ^ m := by simpa only [pow_one] using pow_le_pow_right₀ hT1 hm
      calc
        _ ≤ C * (2 * (1 + 2 ^ m) * A * (x + y) ^ m) :=
          hmoment.trans (mul_le_mul_of_nonneg_left hnumeric hC)
        _ ≤ T * (x + y) ^ m := by
          have hT' : T = (2 + 2 * C * (1 + 2 ^ m)) * A := rfl
          rw [hT']
          nlinarith only [show 0 ≤ A * (x + y) ^ m by positivity]
        _ ≤ T ^ m * (x + y) ^ m := mul_le_mul_of_nonneg_right hTpow (by positivity)
        _ = _ := (mul_pow _ _ _).symm
    · have hWK : W ≤ K := by
        apply (pow_le_pow_iff_left₀ hW.le hK.le (by omega : m ≠ 0)).mp
        rw [hWpow]
        exact (lt_of_not_ge hcap).le
      have hy1 : 1 ≤ 2 * y := by
        change 1 ≤ 2 * (R / W)
        rw [← mul_div_assoc, one_le_div hW]
        exact hWK.trans hKhi
      exact (phaseSize_le_one (f 0) p q hU hsize).trans (calc
        1 ≤ 2 * y := hy1
        _ ≤ T * (x + y) := mul_le_mul hT (le_add_of_nonneg_left hx) hy (by linarith only [hT]))
  · have hx1 : 1 ≤ x := (one_le_div hR).mpr (lt_of_not_ge hsmall).le
    exact (phaseSize_le_one (f 0) p q hU hsize).trans (calc
      1 ≤ x + y := hx1.trans (le_add_of_nonneg_right hy)
      _ ≤ T * (x + y) := le_mul_of_one_le_left (by positivity) hT1)

theorem higher_derivative_signed (r : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ}
    (hU : 0 < U) (hlam : 0 < lam) (hA : 1 ≤ A) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 2) t ∧ f (r + 2) t ≤ A * lam) :
    let m : ℕ := 2 ^ r
    let d : ℕ := 2 * m - 1
    let σ : ℝ := 1 / (2 * (d : ℝ))
    let β : ℝ := 1 - 1 / (m : ℝ)
    ‖∑ j ∈ Icc p q, eK (f 0 j)‖ ≤
      higherDerivativeConstant r * A * (U * lam ^ σ + U ^ β * lam ^ (-σ)) := by
  intro m d σ β
  have h := higher_derivative_size r f p q hU hlam hA hsize hd hr
  change _ / U ≤
    higherDerivativeConstant r * A * (1 / lam ^ (-σ) + lam ^ (-σ) / U ^ (1 / (m : ℝ) : ℝ)) at h
  have he : U / U ^ (1 / (m : ℝ) : ℝ) = U ^ β := by
    dsimp only [β]
    rw [Real.rpow_sub hU, Real.rpow_one]
  apply ((div_le_iff₀ hU).mp h).trans_eq
  have hrec : 1 / lam ^ (-σ) = lam ^ σ := by
    rw [Real.rpow_neg hlam.le, one_div, inv_inv]
  rw [hrec, ← he]
  ring

theorem inv_fourth_derivative_bound {Y α c : ℝ} (hY : 2 ≤ Y) (hc : 0 < c) (p q : ℤ)
    (hband : ∀ j ∈ Icc p q, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) :
    ‖∑ j ∈ Icc p q, IwaniecLaborde.eC (-c / (α - (j : ℝ)))‖ ≤
      higherDerivativeConstant 2 * 24576 * (1 + Y * (c / Y ^ 5) ^ (1 / 14 : ℝ) +
        Y ^ (3 / 4 : ℝ) * (c / Y ^ 5) ^ (-(1 / 14 : ℝ))) := by
  refine inv_derivative_of_signed (r := 4) (by linarith only [two_le_higherDerivativeConstant 2])
    ?_ hY hc p q hband
  intro f u v U lam hU hlam hsize hd h4
  norm_num [Nat.factorial] at h4
  have h := higher_derivative_signed 2 f u v hU hlam (A := 24576) (by norm_num) hsize hd
    (fun t ht => h4 t ht.1 ht.2)
  norm_num at h ⊢
  exact h

theorem inv_sixth_derivative_bound {Y α c : ℝ} (hY : 2 ≤ Y) (hc : 0 < c) (p q : ℤ)
    (hband : ∀ j ∈ Icc p q, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) :
    ‖∑ j ∈ Icc p q, IwaniecLaborde.eC (-c / (α - (j : ℝ)))‖ ≤
      higherDerivativeConstant 4 * 11796480 * (1 + Y * (c / Y ^ 7) ^ (1 / 62 : ℝ) +
        Y ^ (15 / 16 : ℝ) * (c / Y ^ 7) ^ (-(1 / 62 : ℝ))) := by
  refine inv_derivative_of_signed (r := 6) (by linarith only [two_le_higherDerivativeConstant 4])
    ?_ hY hc p q hband
  intro f u v U lam hU hlam hsize hd h6
  norm_num [Nat.factorial] at h6
  have h := higher_derivative_signed 4 f u v hU hlam (A := 11796480) (by norm_num) hsize hd
    (fun t ht => h6 t ht.1 ht.2)
  norm_num at h ⊢
  exact h

end

end LegendreFloor.Bilinear

end BilinearInvHigherPart

section BilinearSecondBPhasePart

namespace LegendreFloor.Bilinear.SecondBPhase

noncomputable section

def phase (s α t : ℝ) : ℝ := -2 * s * t ^ (1 / 2 : ℝ) + α * t

def first (s α t : ℝ) : ℝ := α - s * t ^ (-(1 / 2) : ℝ)

def second (s t : ℝ) : ℝ := s / 2 * t ^ (-(3 / 2) : ℝ)

def third (s t : ℝ) : ℝ := -(3 * s / 4 * t ^ (-(5 / 2) : ℝ))

def fourth (s t : ℝ) : ℝ := 15 * s / 8 * t ^ (-(7 / 2) : ℝ)

def fifth (s t : ℝ) : ℝ := -(105 * s / 16 * t ^ (-(9 / 2) : ℝ))

def scale (s K : ℝ) : ℝ := s / (8 * (K * Real.sqrt K))

def stationary (s α j : ℝ) : ℝ := (s / (α - j)) ^ 2

private lemma rpow_neg_half_shift {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ (-(n : ℝ) - 1 / 2) = 1 / (t ^ n * Real.sqrt t) := by
  rw [show -(n : ℝ) - 1 / 2 = -((n : ℝ) + 1 / 2) by ring,
    Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow, one_div]

lemma phase_eq {c t : ℝ} (hc : 0 ≤ c) (α : ℝ) :
    phase (Real.sqrt c) α t = -(2 * Real.sqrt (c * t) - α * t) := by
  rw [phase, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc]
  ring

lemma first_eq {t : ℝ} (ht : 0 < t) (s α : ℝ) :
    first s α t = α - s / Real.sqrt t := by
  have h := rpow_neg_half_shift ht 0
  norm_num at h
  rw [first, h, div_eq_mul_inv]

lemma second_eq {t : ℝ} (ht : 0 < t) (s : ℝ) :
    second s t = s / (2 * (t * Real.sqrt t)) := by
  have h := rpow_neg_half_shift ht 1
  norm_num at h
  rw [second, h]
  field_simp

lemma derivatives (s α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phase s α) (first s α t) t ∧
    HasDerivAt (first s α) (second s t) t ∧
    HasDerivAt (second s) (third s t) t ∧
    HasDerivAt (third s) (fourth s t) t ∧
    HasDerivAt (fourth s) (fifth s t) t := by
  have hp (p : ℝ) : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hlin : HasDerivAt (fun x : ℝ => α * x) α t := by
    simpa using (hasDerivAt_id t).const_mul α
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show first s α t = (-2 * s) * ((1 / 2) * t ^ (1 / 2 - 1 : ℝ)) + α by
      rw [first, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
      ring]
    exact ((hp (1 / 2)).const_mul (-2 * s)).add hlin
  · rw [show second s t = -(s * (-(1 / 2) * t ^ (-(1 / 2) - 1 : ℝ))) by
      rw [second, show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num]
      ring]
    exact ((hp (-(1 / 2))).const_mul s).const_sub α
  · rw [show third s t = (s / 2) * (-(3 / 2) * t ^ (-(3 / 2) - 1 : ℝ)) by
      rw [third, show (-(3 / 2) - 1 : ℝ) = -(5 / 2) by norm_num]
      ring]
    exact (hp (-(3 / 2))).const_mul (s / 2)
  · rw [show fourth s t = -(3 * s / 4 * (-(5 / 2) * t ^ (-(5 / 2) - 1 : ℝ))) by
      rw [fourth, show (-(5 / 2) - 1 : ℝ) = -(7 / 2) by norm_num]
      ring]
    exact ((hp (-(5 / 2))).const_mul (3 * s / 4)).neg
  · rw [show fifth s t = (15 * s / 8) * (-(7 / 2) * t ^ (-(7 / 2) - 1 : ℝ)) by
      rw [fifth, show (-(7 / 2) - 1 : ℝ) = -(9 / 2) by norm_num]
      ring]
    exact (hp (-(7 / 2))).const_mul (15 * s / 8)

lemma fifth_continuous (s : ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fifth s) (Set.Ioo a b) := by
  intro t ht
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  exact ((Real.hasDerivAt_rpow_const (p := -(9 / 2)) (Or.inl ht0.ne')).const_mul
    (105 * s / 16)).neg.continuousAt.continuousWithinAt

lemma root_bounds {K t : ℝ} (hK : 0 < K) (hlo : K ≤ t) (hhi : t ≤ 2 * K) :
    Real.sqrt K ≤ Real.sqrt t ∧ Real.sqrt t ≤ 2 * Real.sqrt K := by
  refine ⟨Real.sqrt_le_sqrt hlo, ?_⟩
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt K)]
  exact Real.sqrt_le_sqrt (by nlinarith only [hhi, Real.sq_sqrt hK.le])

lemma curvature_bounds {s K t : ℝ} (hs : 0 < s) (hK : 0 < K)
    (hlo : K ≤ t) (hhi : t ≤ 2 * K) :
    (scale s K ≤ second s t ∧ second s t ≤ 4 * scale s K) ∧
    |third s t| ≤ 6 * scale s K / K ∧
    |fourth s t| ≤ 15 * scale s K / K ^ 2 ∧
    |fifth s t| ≤ 53 * scale s K / K ^ 3 := by
  have ht : 0 < t := hK.trans_le hlo
  obtain ⟨hrlo, hrhi⟩ := root_bounds hK hlo hhi
  have hpLo : K * Real.sqrt K ≤ t * Real.sqrt t := by gcongr
  have hpHi : t * Real.sqrt t ≤ 4 * (K * Real.sqrt K) := by
    calc
      _ ≤ (2 * K) * (2 * Real.sqrt K) := by gcongr
      _ = _ := by ring
  have hbound (n : ℕ) : s * t ^ (-(n : ℝ) - 1 / 2) ≤ s / (K ^ n * Real.sqrt K) := by
    rw [rpow_neg_half_shift ht, mul_one_div]
    exact div_le_div_of_nonneg_left hs.le (by positivity) (by gcongr)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [second_eq ht, scale]
    exact div_le_div_of_nonneg_left hs.le (by positivity) (by linarith only [hpHi])
  · rw [second_eq ht, scale, show 4 * (s / (8 * (K * Real.sqrt K))) =
      s / (2 * (K * Real.sqrt K)) by ring]
    exact div_le_div_of_nonneg_left hs.le (by positivity) (by linarith only [hpLo])
  · have h := hbound 2
    norm_num at h
    rw [third, abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ = 3 / 4 * (s * t ^ (-(5 / 2) : ℝ)) := by ring
      _ ≤ 3 / 4 * (s / (K ^ 2 * Real.sqrt K)) := by gcongr
      _ = _ := by rw [scale]; field_simp; ring
  · have h := hbound 3
    norm_num at h
    rw [fourth, abs_of_nonneg (by positivity)]
    calc
      _ = 15 / 8 * (s * t ^ (-(7 / 2) : ℝ)) := by ring
      _ ≤ 15 / 8 * (s / (K ^ 3 * Real.sqrt K)) := by gcongr
      _ = _ := by rw [scale]; field_simp
  · have h := hbound 4
    norm_num at h
    rw [fifth, abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ = 105 / 16 * (s * t ^ (-(9 / 2) : ℝ)) := by ring
      _ ≤ 105 / 16 * (s / (K ^ 4 * Real.sqrt K)) := by gcongr
      _ ≤ 53 / 8 * (s / (K ^ 4 * Real.sqrt K)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [scale]; field_simp

lemma second_antitone {s t₁ t₂ : ℝ} (hs : 0 ≤ s) (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
    second s t₂ ≤ second s t₁ := by
  unfold second
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht₁ ht (by norm_num))
    (by positivity)

lemma stationary_mono {s α j k : ℝ} (hs : 0 ≤ s) (hj : j ≤ k) (hk : k < α) :
    stationary s α j ≤ stationary s α k := by
  unfold stationary
  have hd : 0 < α - j := by linarith
  gcongr

lemma stationary_spec {s α K K₁ j : ℝ} (hs : 0 < s) (hK : 0 < K) (hK₁ : 0 < K₁)
    (hlo : first s α K < j) (hhi : j < first s α K₁) :
    stationary s α j ∈ Set.Ioo K K₁ ∧
      first s α (stationary s α j) = j ∧
      phase s α (stationary s α j) - j * stationary s α j = -s ^ 2 / (α - j) := by
  rw [first_eq hK] at hlo
  rw [first_eq hK₁] at hhi
  have hd : 0 < α - j := by linarith only [hhi, div_pos hs (Real.sqrt_pos.2 hK₁)]
  have hroot : Real.sqrt (stationary s α j) = s / (α - j) :=
    Real.sqrt_sq (div_nonneg hs.le hd.le)
  have hx0 : 0 < stationary s α j := by unfold stationary; positivity
  have ha : Real.sqrt K < s / (α - j) := by
    rw [lt_div_iff₀ hd]
    have h := (lt_div_iff₀ (Real.sqrt_pos.2 hK)).mp (show α - j < s / Real.sqrt K by linarith)
    simpa only [mul_comm] using h
  have hb : s / (α - j) < Real.sqrt K₁ := by
    rw [div_lt_iff₀ hd]
    have h := (div_lt_iff₀ (Real.sqrt_pos.2 hK₁)).mp (show s / Real.sqrt K₁ < α - j by linarith)
    simpa only [mul_comm] using h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (Real.sqrt_lt_sqrt_iff hK.le).mp (hroot ▸ ha)
  · exact (Real.sqrt_lt_sqrt_iff hx0.le).mp (hroot ▸ hb)
  · rw [first_eq hx0, hroot]
    field_simp
    ring
  · rw [phase, ← Real.sqrt_eq_rpow, hroot, stationary]
    field_simp
    ring

end

end LegendreFloor.Bilinear.SecondBPhase

end BilinearSecondBPhasePart

section BilinearSecondBPart

namespace LegendreFloor.Bilinear

open Finset
open IwaniecLaborde (eC)
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)
open PSScratch.BProcess (C_sp C_sp_nonneg)
open SecondBPhase

noncomputable section

private lemma eC_eq_eK_secondB (x : ℝ) : eC x = eK x := by
  unfold IwaniecLaborde.eC eK
  congr 1
  push_cast
  ring

private lemma int_prefix_reindex (u : ℤ) (n : ℕ) (z : ℤ → ℂ) :
    (∑ i ∈ Ioc (0 : ℕ) n, z (u + (i : ℤ) - 1)) =
      ∑ j ∈ Icc u (u + (n : ℤ) - 1), z j := by
  refine Finset.sum_bij (fun i _ => u + (i : ℤ) - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Ioc, mem_Icc] at hi ⊢
    omega
  · intro i hi j hj hij
    omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨(j - u + 1).toNat, mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
  · intros
    rfl

private lemma norm_weighted_int_interval {u v : ℤ} {w : ℤ → ℝ} (z : ℤ → ℂ)
    {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hw : ∀ j ∈ Icc u v, 0 ≤ w j ∧ w j ≤ W)
    (hmono : ∀ j ∈ Icc u v, ∀ k ∈ Icc u v, j ≤ k → w j ≤ w k)
    (hpref : ∀ r ≤ v, ‖∑ j ∈ Icc u r, z j‖ ≤ B) :
    ‖∑ j ∈ Icc u v, (w j : ℂ) * z j‖ ≤ 2 * W * B := by
  by_cases huv : u ≤ v
  · let n : ℕ := (v - u + 1).toNat
    have hn : u + (n : ℤ) - 1 = v := by dsimp [n]; omega
    let wn (i : ℕ) := w (u + (i : ℤ) - 1)
    let zn (i : ℕ) := z (u + (i : ℤ) - 1)
    have hmem (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : u + (i : ℤ) - 1 ∈ Icc u v :=
      mem_Icc.mpr (by omega)
    have hwn : 0 ≤ wn n := by simpa only [wn, hn] using (hw v (mem_Icc.mpr ⟨huv, le_rfl⟩)).1
    have hsum := PSScratch.TypeI.abel_summation_monotone (Nat.zero_le n) hwn
      (fun i hi hin => (hw _ (hmem i hi hin)).1)
      (fun i hi hin => hmono _ (hmem i hi hin.le) _ (hmem (i + 1) (by omega) (by omega)) (by omega))
      zn hB (fun r _ hr => by
        dsimp only [zn]
        rw [int_prefix_reindex]
        exact hpref _ (by omega))
    dsimp only [wn, zn] at hsum
    rw [int_prefix_reindex u n (fun j => (w j : ℂ) * z j), hn] at hsum
    exact hsum.trans (by gcongr; exact (hw v (mem_Icc.mpr ⟨huv, le_rfl⟩)).2)
  · rw [Icc_eq_empty huv, sum_empty, norm_zero]
    positivity

private lemma secondB_short_interval {K K₁ α c : ℝ} (hK₁ : 0 ≤ K₁) (hshort : K₁ < K + 1) :
    ‖∑ k ∈ Ioc ⌊K⌋₊ ⌊K₁⌋₊, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤ 1 := by
  have hlt : (⌊K₁⌋₊ : ℝ) < (⌊K⌋₊ : ℝ) + 2 :=
    by linarith only [Nat.floor_le hK₁, Nat.lt_floor_add_one K, hshort]
  have hlt' : ⌊K₁⌋₊ < ⌊K⌋₊ + 2 := by exact_mod_cast hlt
  calc
    _ ≤ ∑ k ∈ Ioc ⌊K⌋₊ ⌊K₁⌋₊, ‖eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ :=
      norm_sum_le _ _
    _ = (⌊K₁⌋₊ - ⌊K⌋₊ : ℕ) := by simp [IwaniecLaborde.norm_eC, Nat.card_Ioc]
    _ ≤ 1 := by exact_mod_cast (show ⌊K₁⌋₊ - ⌊K⌋₊ ≤ 1 by omega)

set_option maxHeartbeats 900000 in
/-- The second B transform for the square-root phase with an arbitrary real linear term.
The hypothesis bounds reciprocal-phase sums on all integer subintervals of the
dual window. -/
theorem second_b_sqrt_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {c K K₁ α B : ℝ}, 0 < c → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
      let Y := Real.sqrt c / Real.sqrt K
      2 ≤ Y → 1 ≤ B →
      (∀ u v : ℤ, (∀ j ∈ Icc u v, Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y) →
        ‖∑ j ∈ Icc u v, eC (-c / (α - (j : ℝ)))‖ ≤ B) →
      ‖∑ k ∈ Ioc ⌊K⌋₊ ⌊K₁⌋₊, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
        C * (Real.sqrt (K / Y) * B + Real.log (2 + Y) + 1) := by
  let CB : ℝ := 60 + 4 * 4 ^ 2 + (1 + 4) * C_sp 4 6 15 53
  have hCB : 0 ≤ CB := by
    have h := C_sp_nonneg (A2 := 4) (A3 := 6) (A4 := 15) (A5 := 53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [CB]
    positivity
  refine ⟨6 + 3 * CB, by positivity, ?_⟩
  intro c K K₁ α B hc hK hKK₁ hK₁ Y hY hB hpref
  have hK0 : 0 < K := by linarith
  have hK₁0 : 0 < K₁ := hK0.trans hKK₁
  have hY0 : 0 < Y := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hlog0 : 0 ≤ Real.log (2 + Y) := Real.log_nonneg (by linarith)
  have hM0 : 0 ≤ Real.sqrt (K / Y) * B := by positivity
  by_cases hlong : K + 1 ≤ K₁
  swap
  · apply (secondB_short_interval hK₁0.le (lt_of_not_ge hlong)).trans
    have hmain : 1 ≤ Real.sqrt (K / Y) * B + Real.log (2 + Y) + 1 := by linarith
    nlinarith only [hmain, hCB, mul_nonneg hCB (le_of_lt (lt_of_lt_of_le zero_lt_one hmain))]
  let s := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  let lam := scale s K
  have hlam : 0 < lam := by dsimp [lam, scale]; positivity
  have hscale : 1 / Real.sqrt lam ≤ 3 * Real.sqrt (K / Y) := by
    have heq : 1 / lam = 8 * (K / Y) := by
      dsimp [lam, scale, Y, s]
      field_simp
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, heq, Real.sqrt_mul (by norm_num : 0 ≤ (8 : ℝ))]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
      (Real.sqrt_nonneg _)
  let X (j : ℤ) := stationary s α (j : ℝ)
  let T := Ioo ⌊first s α K⌋ ⌈first s α K₁⌉
  have hExt (j : ℤ) (hj : j ∈ T) : first s α K < (j : ℝ) ∧ (j : ℝ) < first s α K₁ :=
    ⟨Int.floor_lt.mp (mem_Ioo.mp hj).1, Int.lt_ceil.mp (mem_Ioo.mp hj).2⟩
  have hstat (j : ℤ) (hj : j ∈ T) :
      X j ∈ Set.Ioo K K₁ ∧ first s α (X j) = (j : ℝ) ∧
        phase s α (X j) - (j : ℝ) * X j = -c / (α - (j : ℝ)) := by
    simpa only [X, s, Real.sq_sqrt hc.le] using
      stationary_spec hs hK0 hK₁0 (hExt j hj).1 (hExt j hj).2
  obtain ⟨hrlo, hrhi⟩ := root_bounds hK0 hKK₁.le hK₁
  have hslo : Y / 2 ≤ s / Real.sqrt K₁ := by
    calc
      _ = s / (2 * Real.sqrt K) := by dsimp [Y, s]; ring
      _ ≤ _ := div_le_div_of_nonneg_left hs.le (Real.sqrt_pos.2 hK₁0) hrhi
  have hshi : s / Real.sqrt K₁ ≤ Y :=
    div_le_div_of_nonneg_left hs.le (Real.sqrt_pos.2 hK0) hrlo
  have hd (j : ℤ) (hj : j ∈ T) : Y / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ Y := by
    obtain ⟨ha, hb⟩ := hExt j hj
    rw [first_eq hK0] at ha
    rw [first_eq hK₁0] at hb
    change α - s / Real.sqrt K < (j : ℝ) at ha
    exact ⟨by linarith only [hb, hslo], by change α - (j : ℝ) ≤ s / Real.sqrt K; linarith only [ha]⟩
  have hlog : Real.log (2 + (first s α K₁ - first s α K)) ≤ Real.log (2 + Y) := by
    rw [first_eq hK₁0, first_eq hK0]
    change Real.log (2 + (α - s / Real.sqrt K₁ - (α - Y))) ≤ Real.log (2 + Y)
    exact Real.log_le_log (by linarith only [hshi])
      (by linarith only [div_nonneg hs.le (Real.sqrt_nonneg K₁)])
  have hcurv (t : ℝ) (ht : t ∈ Set.Icc K K₁) :=
    curvature_bounds hs hK0 ht.1 (ht.2.trans hK₁)
  have hder (t : ℝ) (ht : t ∈ Set.Ioo 0 (K₁ + 1)) := derivatives s α ht.1
  have htransform := PSScratch.BProcessReal.vdC_B_process_real hK0.le hlong
    (a_ext := 0) (b_ext := K₁ + 1) (L0 := K) (lam2 := lam)
    (A2 := 4) (A3 := 6) (A4 := 15) (A5 := 53)
    hK0 (by linarith) hK (by linarith) hlam
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (hder t ht).1) (fun t ht => (hder t ht).2.1)
    (fun t ht => (hder t ht).2.2.1) (fun t ht => (hder t ht).2.2.2.1)
    (fun t ht => (hder t ht).2.2.2.2) (fifth_continuous s le_rfl)
    (fun t ht => (hcurv t ht).1) (fun t ht => (hcurv t ht).2.1)
    (fun t ht => (hcurv t ht).2.2.1) (fun t ht => (hcurv t ht).2.2.2)
    X (fun j hj => ⟨(hstat j hj).1, (hstat j hj).2.1⟩)
  let z (j : ℤ) := eC (-c / (α - (j : ℝ)))
  let w (j : ℤ) := 1 / Real.sqrt (second s (X j))
  have hX (j : ℤ) (hj : j ∈ T) : X j ∈ Set.Icc K K₁ :=
    ⟨(hstat j hj).1.1.le, (hstat j hj).1.2.le⟩
  have hw (j : ℤ) (hj : j ∈ T) : 0 ≤ w j ∧ w j ≤ 3 * Real.sqrt (K / Y) := by
    refine ⟨by dsimp [w]; positivity, ?_⟩
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 hlam)
      (Real.sqrt_le_sqrt (hcurv (X j) (hX j hj)).1.1)).trans hscale
  have hmono (j : ℤ) (hj : j ∈ T) (k : ℤ) (hk : k ∈ T) (hjk : j ≤ k) : w j ≤ w k := by
    have hkn : (k : ℝ) < α := by linarith only [(hd k hk).1, hY0]
    have hxj : 0 < X j := hK0.trans_le (hX j hj).1
    have hxjk : X j ≤ X k := stationary_mono hs.le (by exact_mod_cast hjk) hkn
    exact one_div_le_one_div_of_le
      (Real.sqrt_pos.2 (hlam.trans_le (hcurv (X k) (hX k hk)).1.1))
      (Real.sqrt_le_sqrt (second_antitone hs.le hxj hxjk))
  let u : ℤ := ⌊first s α K⌋ + 1
  let v : ℤ := ⌈first s α K₁⌉ - 1
  have hT : T = Icc u v := by ext j; simp only [T, u, v, mem_Ioo, mem_Icc]; omega
  have hweighted : ‖∑ j ∈ T, (w j : ℂ) * z j‖ ≤ 6 * Real.sqrt (K / Y) * B := by
    have hsub (r : ℤ) (hr : r ≤ v) : Icc u r ⊆ T := by
      rw [hT]
      exact Icc_subset_Icc le_rfl hr
    rw [hT]
    calc
      _ ≤ 2 * (3 * Real.sqrt (K / Y)) * B :=
        norm_weighted_int_interval z hB0 (by positivity)
          (by simpa only [hT] using hw) (by simpa only [hT] using hmono)
          (fun r hr => hpref u r (fun j hj => hd j (hsub r hr hj)))
      _ = _ := by ring
  have hdual :
      (∑ j ∈ T, eK (phase s α (X j) - (j : ℝ) * X j) /
        (Real.sqrt (second s (X j)) : ℂ)) = ∑ j ∈ T, (w j : ℂ) * z j := by
    refine sum_congr rfl fun j hj => ?_
    rw [(hstat j hj).2.2, ← eC_eq_eK_secondB]
    dsimp [w, z]
    push_cast
    ring
  have hnorm :
      ‖∑ k ∈ Ioc ⌊K⌋₊ ⌊K₁⌋₊, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ =
        ‖∑ k ∈ Ioc ⌊K⌋₊ ⌊K₁⌋₊, eK (phase s α (k : ℝ))‖ := by
    calc
      _ = ‖starRingEnd ℂ (∑ k ∈ Ioc ⌊K⌋₊ ⌊K₁⌋₊,
          eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ)))‖ := by rw [Complex.norm_conj]
      _ = _ := by
        rw [map_sum]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [IwaniecLaborde.conj_eC, eC_eq_eK_secondB, phase_eq hc.le]
  rw [hnorm]
  change ‖_ - eK (1 / 8) * ∑ j ∈ T, _‖ ≤ CB *
    (1 / Real.sqrt lam + Real.log (2 + (first s α K₁ - first s α K)) + 1) at htransform
  rw [hdual] at htransform
  have herr : 1 / Real.sqrt lam + Real.log (2 + (first s α K₁ - first s α K)) + 1 ≤
      3 * (Real.sqrt (K / Y) * B + Real.log (2 + Y) + 1) := by
    have h := mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg (K / Y))
    linarith only [h, hscale, hlog, hlog0]
  calc
    _ ≤ ‖_ - eK (1 / 8) * ∑ j ∈ T, (w j : ℂ) * z j‖ +
        ‖eK (1 / 8) * ∑ j ∈ T, (w j : ℂ) * z j‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ CB * (1 / Real.sqrt lam + Real.log (2 + (first s α K₁ - first s α K)) + 1) +
        6 * Real.sqrt (K / Y) * B := by
      rw [norm_mul, eK_norm, one_mul]
      exact add_le_add htransform hweighted
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left herr hCB
      linarith only [h, hlog0]

end

end LegendreFloor.Bilinear

end BilinearSecondBPart

section BilinearBlockSqrtPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-- Normalize the second B transform using a derivative estimate on its reciprocal sum. -/
theorem sqrtBlockBound_of_reciprocal {r : ℕ} (hr : r = 4 ∨ r = 5) {D : ℝ} (hD : 1 ≤ D)
    (hInv : ∀ {c K U α : ℝ}, 0 < c → 2 ≤ U → c = K * U ^ 2 → ∀ u v : ℤ,
      (∀ j ∈ Icc u v, U / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ U) →
      ‖∑ j ∈ Icc u v, eC (-c / (α - (j : ℝ)))‖ ≤ D * inverseBlockFactor r K U) :
    SqrtBlockBound r := by
  obtain ⟨Cb, hCb, hB⟩ := second_b_sqrt_sum_bound
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨Cb * (18 * D), by positivity, ?_⟩
  intro c α Y K J hc hK hKJ hJ hY hlo hhi
  have hK₁ : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK₀ : (0 : ℝ) < (K : ℝ) := zero_lt_one.trans_le hK₁
  have hY₀ : 0 < Y := by linarith only [hY]
  let U := Real.sqrt c / Real.sqrt (K : ℝ)
  have ⟨hU, hUY, hcu, hsqrt, hlog⟩ := sqrtBlock_scales hc hK₀ hY hlo hhi
  have hU₀ : 0 < U := by linarith only [hU]
  let F := inverseBlockFactor r (K : ℝ) Y
  let A := Real.log (2 + Y) + 1
  have hF₀ : 0 ≤ F := zero_le_one.trans (one_le_inverseBlockFactor r hK₀.le hY₀.le)
  have hA₀ : 0 ≤ A := by
    have h := Real.log_nonneg (by linarith only [hY] : (1 : ℝ) ≤ 2 + Y)
    dsimp [A]
    linarith only [h]
  let B := 9 * D * F
  have hscale := inverseBlockFactor_le_of_le_mul hr hK₀.le hU₀ hY₀ hUY
  have hB₁ : 1 ≤ B := by
    have hf := one_le_inverseBlockFactor r hK₀.le hY₀.le
    change 1 ≤ 9 * D * F
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (9 * D) * F := mul_le_mul (by linarith only [hD]) hf zero_le_one (by positivity)
  have hdual : ∀ u v : ℤ, (∀ j ∈ Icc u v, U / 2 ≤ α - (j : ℝ) ∧ α - (j : ℝ) ≤ U) →
      ‖∑ j ∈ Icc u v, eC (-c / (α - (j : ℝ)))‖ ≤ B := by
    intro u v hband
    calc
      _ ≤ D * inverseBlockFactor r (K : ℝ) U := hInv hc hU hcu u v hband
      _ ≤ D * (9 * F) := mul_le_mul_of_nonneg_left hscale hD₀
      _ = B := by dsimp [B]; ring
  have hsum := hB (K := (K : ℝ)) (K₁ := (J : ℝ)) hc hK₁ (by exact_mod_cast hKJ)
    (by exact_mod_cast hJ) hU hB₁ hdual
  rw [Nat.floor_natCast, Nat.floor_natCast] at hsum
  change _ ≤ Cb * (18 * D) * (Real.sqrt ((K : ℝ) / Y) * F + A)
  calc
    _ ≤ Cb * (Real.sqrt ((K : ℝ) / U) * B + (Real.log (2 + U) + 1)) := by
      simpa only [add_assoc] using hsum
    _ ≤ Cb * ((2 * Real.sqrt ((K : ℝ) / Y)) * B + 3 * A) := by
      gcongr
    _ = Cb * ((18 * D) * (Real.sqrt ((K : ℝ) / Y) * F) + 3 * A) := by dsimp [B]; ring
    _ ≤ Cb * ((18 * D) * (Real.sqrt ((K : ℝ) / Y) * F) + (18 * D) * A) := by
      gcongr
      linarith only [hD]
    _ = _ := by ring

end

end LegendreFloor.Bilinear

end BilinearBlockSqrtPart

section BilinearBlockPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

theorem lemma3PoissonBR : Lemma3PoissonProp := lemma3_poisson_b

theorem sqrtBlockBound {r : ℕ} (hr : r = 4 ∨ r = 5) : SqrtBlockBound r := by
  rcases hr with rfl | rfl
  · apply sqrtBlockBound_of_reciprocal (Or.inl rfl) (D := higherDerivativeConstant 2 * 24576)
    · linarith only [two_le_higherDerivativeConstant 2]
    · intro c K U α hc hU hcu u v hband
      have hU₀ : 0 < U := by linarith only [hU]
      have hscale := reciprocalScale_eq hcu hU₀ (r := 4) (Or.inl rfl)
      norm_num at hscale
      simpa only [hscale, inverseBlockFactor_fourth] using inv_fourth_derivative_bound hU hc u v hband
  · apply sqrtBlockBound_of_reciprocal (Or.inr rfl) (D := 15728640)
    · norm_num
    · intro c K U α hc hU hcu u v hband
      have hU₀ : 0 < U := by linarith only [hU]
      have hscale := reciprocalScale_eq hcu hU₀ (r := 5) (Or.inr rfl)
      norm_num at hscale
      simpa only [hscale, inverseBlockFactor_fifth] using inv_fifth_derivative_bound hU hc u v hband

/-- The Richert dyadic block estimate using the reciprocal fourth or fifth derivative. -/
theorem dyadic_U_block_bound (hL3p : Lemma3PoissonProp) (r : ℕ) (hr : r = 4 ∨ r = 5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M q K K₁ : ℕ) (ξ α : ℝ), 2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
        let Y := ξ / ((q : ℝ) * (M : ℝ))
        10 ≤ Y → (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (K : ℝ) * ξ / (q : ℝ) →
        ‖∑ k ∈ Ioc K K₁,
          eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
        C * ((K : ℝ) * inverseBlockFactor r (K : ℝ) Y +
          Real.sqrt ((K : ℝ) * Y) * (Real.log (2 + Y) + 1) + (K : ℝ) / (M : ℝ)) :=
  dyadic_U_block_bound_of_sqrt hL3p r (sqrtBlockBound hr)

end

end LegendreFloor.Bilinear

end BilinearBlockPart
