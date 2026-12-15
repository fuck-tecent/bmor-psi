import Mathlib
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic2
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic4
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseLinnikK3GrhOutsideL2Mass
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleNGeneral2sEnergyGrh3
import Conjectures.NegMoments.ExpsumUniformGrhClosure

namespace SphMS
open Finset
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval

noncomputable section
namespace PCFourier

def block (f : ℕ → ℂ) (β : ℝ) (A B : ℕ) : ℂ :=
  ∑ n ∈ Ioc A B, ee (β * n) * f n

theorem step_bound (β : ℝ) (n : ℕ) :
    ‖ee (β * (↑(n + 1 : ℕ))) - ee (β * n)‖ ≤ 8 * |β| := by
  rw [show β * (↑(n + 1 : ℕ)) = β * (n : ℝ) + β by push_cast; ring,
    ee_add, ← mul_sub_one, norm_mul, norm_ee, one_mul]
  have h : ee β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold ee
    push_cast
    ring_nf
  rw [h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem edge_bound {f : ℕ → ℂ} {β H : ℝ} {A B : ℕ}
    (hH : 0 ≤ H) (hlen : ((B - A : ℕ) : ℝ) * |β| ≤ 1)
    (hf : ∀ n, A ≤ n → n ≤ B → ‖∑ i ∈ range (n + 1), f i‖ ≤ H) :
    ‖block f β A B‖ ≤ 10 * H := by
  unfold block
  by_cases h : A < B
  · have hp := sum_Ioc_by_parts (fun i : ℕ => ee (β * i)) f h
    simp only [smul_eq_mul] at hp
    rw [hp]
    have ht : ‖∑ i ∈ Ioc A (B - 1), (ee (β * ↑(i + 1)) - ee (β * ↑i)) *
        ∑ k ∈ range (i + 1), f k‖ ≤ 8 * H := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ Ioc A (B - 1), 8 * |β| * H := by
          apply sum_le_sum
          intro i hi
          rw [mem_Ioc] at hi
          rw [norm_mul]
          exact mul_le_mul (step_bound β i) (hf i (by omega) (by omega))
            (norm_nonneg _) (by positivity)
        _ = ((B - 1 - A : ℕ) : ℝ) * (8 * |β| * H) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ ((B - A : ℕ) : ℝ) * (8 * |β| * H) := by
          gcongr
          omega
        _ ≤ 8 * H := by nlinarith only [mul_le_mul_of_nonneg_right hlen hH]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) ht).trans ?_)
    rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, one_mul]
    linarith [hf A le_rfl h.le, hf B h.le le_rfl]
  · rw [Ioc_eq_empty (by omega), sum_empty, norm_zero]
    positivity

theorem shift_block (f : ℕ → ℂ) (β : ℝ) (A B j : ℕ) :
    (∑ k ∈ Ioc A B, ee (β * k) * f (k + j)) =
      ee (-β * j) * block f β (A + j) (B + j) := by
  unfold block
  rw [mul_sum]
  refine sum_bij (fun k _ => k + j) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Ioc] at hk ⊢
    omega
  · intro i _ k _ he
    omega
  · intro k hk
    rw [mem_Ioc] at hk
    exact ⟨k - j, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    rw [← mul_assoc, ← ee_add, show -β * j + β * ↑(k + j) = β * k by push_cast; ring]

theorem shift_cost {f : ℕ → ℂ} {β H : ℝ} {A B L : ℕ}
    (hH : 0 ≤ H) (hAB : A ≤ B) (hβ : (L : ℝ) * |β| ≤ 1)
    (hf : ∀ n, A ≤ n → n ≤ B + L → ‖∑ i ∈ range (n + 1), f i‖ ≤ H)
    (j : ℕ) (hj : j < L) :
    ‖block f β A B - block f β (A + j) (B + j)‖ ≤ 20 * H := by
  have he : ∀ N, A ≤ N → N ≤ B → ‖block f β N (N + j)‖ ≤ 10 * H := by
    intro N hN hNB
    refine edge_bound hH (le_trans ?_ hβ) (fun n hn hn' => hf n (by omega) (by omega))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N + j - N ≤ L by omega))
      (abs_nonneg _)
  have hsplit : block f β A B - block f β (A + j) (B + j) =
      block f β A (A + j) - block f β B (B + j) := by
    rw [sub_eq_sub_iff_add_eq_add]
    unfold block
    rw [sum_Ioc_consecutive _ hAB (by omega), sum_Ioc_consecutive _ (by omega) (by omega)]
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by linarith [he A le_rfl hAB, he B hAB le_rfl])

def window (f : ℕ → ℂ) (L k : ℕ) : ℂ := ∑ j ∈ range L, f (k + j)

theorem smooth_block {f : ℕ → ℂ} {β H : ℝ} {A B L : ℕ}
    (hH : 0 ≤ H) (hAB : A ≤ B) (hL : 1 ≤ L)
    (hβ : |β| ≤ 1 / (2 * (L : ℝ)))
    (hf : ∀ n, A ≤ n → n ≤ B + L → ‖∑ i ∈ range (n + 1), f i‖ ≤ H) :
    (L : ℝ) / 2 * ‖block f β A B‖ ≤
      (∑ k ∈ Ioc A B, ‖window f L k‖) + (L : ℝ) * (20 * H) := by
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hβ' : (L : ℝ) * |β| ≤ 1 := by
    linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 2 * L)).mp hβ]
  let w := fun j : ℕ => ee (-β * j)
  have hw : (L : ℝ) / 2 ≤ ‖∑ j ∈ range L, w j‖ := by
    refine le_trans ?_ (norm_geom_sum_ee_ge hL hβ)
    rw [show (L : ℝ) / 2 = (1 / 2 : ℝ) * L by ring]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ Real.pi_pos).mpr
      (by linarith [Real.pi_lt_four])) hLp.le
  have heq : (∑ j ∈ range L, w j) * block f β A B =
      (∑ k ∈ Ioc A B, ee (β * k) * window f L k) +
      ∑ j ∈ range L, w j * (block f β A B - block f β (A+j) (B+j)) := by
    simp only [window, mul_sum]
    rw [sum_comm (s := Ioc A B), sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [shift_block]
    unfold w
    ring
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [← norm_mul, heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_ee, one_mul]
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range L, 20 * H := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul, show ‖w j‖ = 1 from norm_ee _, one_mul]
        exact shift_cost hH hAB hβ' hf j (mem_range.mp hj)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end PCFourier
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.MinorArcs GoldbachProgression
open scoped Classical
namespace PCFourier

def err {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (vonMangoldt n : ℂ) - if n = 0 then 0 else if χ = 1 then 1 else 0

theorem err_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ range (N+1), err χ n = twistedVonMangoldt χ N - principalMainTerm χ N := by
  unfold err twistedVonMangoldt principalMainTerm
  rw [sum_sub_distrib]
  congr 1
  rw [sum_range_succ']
  by_cases h : χ = 1 <;> simp [h]

theorem selberg_windows (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (A Y L : ℕ), 1000 ≤ Y → q ≤ Y → 1 ≤ L → L ≤ Y / 100 → Y / 2 ≤ A →
      ∑ k ∈ Ioc A Y, ‖window (err χ) L k‖ ^ 2 ≤
        C * (L : ℝ) * Y * (Real.log (4 * Y + 2 : ℝ)) ^ 6 := by
  obtain ⟨C,hC,hS⟩ := selberg_imprimitive_discrete_L2 grh
  refine ⟨C,hC,?_⟩
  intro q _ χ A Y L hY hq hL hLY hA
  let v (k : ℤ) := ∑ n ∈ (Icc 1 (4*Y)).filter
    (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
      (χ (n : ZMod q) * (vonMangoldt n : ℂ) - if χ = 1 then (1 : ℂ) else 0)
  let i (k : ℕ) : ℤ := (k : ℤ) - 1
  have hi : Set.InjOn i (↑(Ioc A Y)) := by
    intro m _ n _ he
    dsimp [i] at he
    omega
  have hsub : (Ioc A Y).image i ⊆ Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [mem_Ioc] at hk
    rw [mem_Icc]
    dsimp [i]
    omega
  have hv : ∀ k ∈ Ioc A Y, window (err χ) L k = v (i k) := by
    intro k hk
    rw [mem_Ioc] at hk
    unfold window v i
    refine sum_bij (fun j _ => k+j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      rw [mem_filter, mem_Icc]
      omega
    · intro j _ l _ e
      omega
    · intro n hn
      rw [mem_filter, mem_Icc] at hn
      exact ⟨n-k, mem_range.mpr (by omega), by omega⟩
    · intro j _
      by_cases hχ : χ = 1 <;> simp [err, show k ≠ 0 by omega, hχ]
  calc
    _ = ∑ k ∈ (Ioc A Y).image i, ‖v k‖ ^ 2 := by
      rw [sum_image hi]
      exact sum_congr rfl (fun k hk => by rw [hv k hk])
    _ ≤ ∑ k ∈ Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ), ‖v k‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hS q χ Y L hY hq hL hLY

def logs (X : ℕ) : ℝ := 3 * Real.log X

theorem one_le_logs {X : ℕ} (hX : 10 ≤ X) : 1 ≤ logs X := by
  have hx : (10 : ℝ) ≤ X := by exact_mod_cast hX
  have : 1 ≤ Real.log X := Real.log_exp 1 ▸
    (Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ X by linarith [Real.exp_one_lt_d9]))
  unfold logs
  linarith

theorem small_log {X : ℕ} {t : ℝ} (hX : 10 ≤ X) (ht : 0 < t)
    (ht' : t ≤ 4 * (X:ℝ)^2) : Real.log t ≤ logs X := by
  have hx : (10:ℝ) ≤ X := by exact_mod_cast hX
  have hb : t ≤ (X:ℝ)^3 := by
    nlinarith only [ht', mul_le_mul_of_nonneg_right hx (sq_nonneg (X:ℝ)), sq_nonneg (X:ℝ)]
  have h := Real.log_le_log ht hb
  rw [Real.log_pow] at h
  norm_num [logs] at h ⊢
  exact h

theorem err_sums (grh : SingleN2sSelberg.GRHProp) :
    ∃ D : ℝ, 0 < D ∧ ∀ (X Y q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (n : ℕ), 10 ≤ X → Y ≤ X → q ≤ Y → 2 ≤ n → n ≤ 2 * Y →
      ‖∑ i ∈ range (n+1), err χ i‖ ≤ D * Real.sqrt Y * logs X ^ 3 := by
  obtain ⟨D,hD,h⟩ := LinnikK3Outside.twistedPrefix grh
  refine ⟨2*D, by positivity, ?_⟩
  intro X Y q _ χ n hX hY hq hn hnY
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le (n := q))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hns : (n:ℝ) ≤ 2*Y := by exact_mod_cast hnY
  have hnp : (0 : ℝ) < n := by linarith
  have hqp : (0 : ℝ) < q := by linarith
  have hlg : 0 ≤ Real.log (2 * (q:ℝ) * n) :=
    Real.log_nonneg (by nlinarith [mul_le_mul_of_nonneg_right hq1 hnp.le])
  have hlg' : Real.log (2 * (q:ℝ) * n) ≤ logs X := by
    refine small_log hX (by positivity) ?_
    calc
      _ ≤ 2 * (X:ℝ) * (2 * (X:ℝ)) := by
        have hnX : (n:ℝ) ≤ 2*X := by exact_mod_cast (show n ≤ 2*X by omega)
        have hqX : (q:ℝ) ≤ X := by exact_mod_cast hq.trans hY
        gcongr
      _ = _ := by ring
  have hs : Real.sqrt n ≤ 2 * Real.sqrt Y := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) Y]⟩
  have hl := one_le_logs hX
  rw [err_sum]
  refine (h q χ n hn).trans ?_
  calc
    _ ≤ D * (2 * Real.sqrt Y) * logs X ^ 2 := by gcongr
    _ ≤ D * (2 * Real.sqrt Y) * logs X ^ 3 := by gcongr; norm_num
    _ = _ := by ring

theorem choose_length {Y X J q : ℕ} (hJ : 1 ≤ J) (hJX : X ≤ 4 * J^2)
    (hq : 1 ≤ q) (hqJ : q ≤ J) (hYJ : 1000 * J ≤ Y) (hYX : Y ≤ X) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ Y / 100 ∧ 2 * L ≤ q * J ∧ q * Y ≤ 2000 * L * J := by
  let L := q * Y / (1000 * J)
  have hpos : 0 < 1000 * J := by omega
  have hL : 1 ≤ L := (Nat.le_div_iff_mul_le hpos).mpr (by
    rw [one_mul]
    exact hYJ.trans (Nat.le_mul_of_pos_left Y hq))
  have hlow : L * (1000 * J) ≤ q * Y := Nat.div_mul_le_self _ _
  have hup : q * Y < (L+1) * (1000 * J) :=
    (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self L)
  refine ⟨L,hL,?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    apply Nat.le_of_mul_le_mul_right _ hJ
    nlinarith only [hlow,Nat.mul_le_mul_right Y hqJ,Nat.zero_le (L * J)]
  · apply Nat.le_of_mul_le_mul_right _ hJ
    nlinarith only [hlow, Nat.mul_le_mul_left q (hYX.trans hJX), Nat.zero_le (L*J)]
  · nlinarith only [hup, Nat.mul_le_mul_right J hL]

theorem window_l1 {A Y L : ℕ} {C R : ℝ} {f : ℕ → ℂ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : ∑ k ∈ Ioc A Y, ‖window f L k‖ ^ 2 ≤ C * L * Y * R ^ 6) :
    ∑ k ∈ Ioc A Y, ‖window f L k‖ ≤ Real.sqrt C * Real.sqrt L * Y * R ^ 3 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (Ioc A Y)
    (fun _ => (1:ℝ)) (fun k => ‖window f L k‖)
  simp only [one_mul, one_pow, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one] at hcs
  apply le_of_sq_le_sq _ (by positivity)
  refine hcs.trans ?_
  calc
    _ ≤ (Y:ℝ) * (C * L * Y * R ^ 6) := by
      have hy : ((Y-A : ℕ) : ℝ) ≤ Y := by exact_mod_cast (Nat.sub_le Y A)
      gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (by positivity)]
      ring

theorem window_scale {q Y L J : ℕ} (h : q * Y ≤ 2000 * L * J) :
    Real.sqrt q * (Real.sqrt L * Y) ≤ 50 * L * Real.sqrt J * Real.sqrt Y := by
  apply le_of_sq_le_sq _ (by positivity)
  have h' : (q:ℝ) * Y ≤ 2000 * L * (J:ℝ) := by exact_mod_cast h
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hm := mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ (L:ℝ) * Y)
  nlinarith only [hm, show (0:ℝ) ≤ (L:ℝ)^2 * J * Y by positivity]


theorem combine_windows {q Y L J : ℕ} {C D R S : ℝ}
    (_hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hL : 1 ≤ L) (hqJ : q ≤ J)
    (h : q * Y ≤ 2000 * L * J)
    (hs : L / (2:ℝ) * S ≤ Real.sqrt C * Real.sqrt L * Y * R ^ 3 +
      L * (20 * (D * Real.sqrt Y * R ^ 3))) :
    Real.sqrt q * S ≤ (100 * Real.sqrt C + 40 * D) * Real.sqrt J * Real.sqrt Y * R ^ 3 := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hsq : Real.sqrt q ≤ Real.sqrt J := Real.sqrt_le_sqrt (by exact_mod_cast hqJ)
  have h1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg q)
  have h2 := mul_le_mul_of_nonneg_right (window_scale h)
    (show 0 ≤ Real.sqrt C * R^3 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ (L:ℝ) * D * Real.sqrt Y * R^3 by positivity)
  apply le_of_mul_le_mul_left _ hLp
  linarith only [h1,h2,h3]

set_option maxHeartbeats 600000 in
theorem char_segment (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (β : ℝ) (A Y : ℕ), 10 ≤ X → X ≤ 4 * J^2 → q ≤ J →
      |β| ≤ 1 / ((q : ℝ) * J) → 1000 * J ≤ Y → Y ≤ X → Y / 2 ≤ A → A ≤ Y →
      Real.sqrt q * ‖block (err χ) β A Y‖ ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by
  obtain ⟨C,hC,hS⟩ := selberg_windows grh
  obtain ⟨D,hD,hP⟩ := err_sums grh
  refine ⟨100 * Real.sqrt C + 40*D,by positivity,?_⟩
  intro X J q _ χ β A Y hX hJX hqJ hβ hYJ hYX hA hAY
  have hq : 1 ≤ q := NeZero.one_le
  have hJ := hq.trans hqJ
  have hqY : q ≤ Y := by omega
  have hR : 0 ≤ logs X := le_trans zero_le_one (one_le_logs hX)
  obtain ⟨L,hL,hLY,hLq,hqL⟩ := choose_length hJ hJX hq hqJ hYJ hYX
  have hl : |β| ≤ 1 / (2 * (L:ℝ)) := by
    have hLp : (0 : ℝ) < L := by exact_mod_cast hL
    exact hβ.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hLq))
  have hs := smooth_block (f := err χ) (A := A) (B := Y)
    (H := D * Real.sqrt Y * logs X ^ 3) (by positivity) hAY hL hl
    (fun n hn hn' => hP X Y q χ n hX hYX hqY (by omega) (by omega))
  apply combine_windows hC.le hD.le hR hL hqJ hqL
  refine hs.trans (add_le_add (window_l1 hC.le hR ?_) le_rfl)
  refine (hS q χ A Y L (by omega) hqY hL hLY hA).trans ?_
  have h1 : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (Y:ℝ) ≤ X := by exact_mod_cast hYX
  have h3 : Real.log (4 * (Y:ℝ) + 2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  have h4 : 0 ≤ Real.log (4 * (Y:ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
  gcongr

theorem join_blocks (f : ℕ → ℂ) (β : ℝ) {A B Y : ℕ} (hab : A ≤ B) (hby : B ≤ Y) :
    block f β A B + block f β B Y = block f β A Y :=
  sum_Ioc_consecutive _ hab hby

theorem halve (Y : ℕ) : Real.sqrt (↑(Y / 2 : ℕ)) ≤ 3/4 * Real.sqrt Y := by
  have h : (2:ℝ) * ↑(Y / 2 : ℕ) ≤ Y := by exact_mod_cast (show 2 * (Y/2) ≤ Y by omega)
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
  exact ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) Y]⟩

theorem char_interval (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (β : ℝ) (A Y : ℕ), 10 ≤ X → X ≤ 4 * J^2 → q ≤ J →
      |β| ≤ 1 / ((q : ℝ) * J) → 1000 * J ≤ A → Y ≤ X →
      Real.sqrt q * ‖block (err χ) β A Y‖ ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by
  obtain ⟨E,hE,h⟩ := char_segment grh
  refine ⟨4*E, by positivity, ?_⟩
  intro X J q _ χ β A Y hX hJX hqJ hβ hAJ hYX
  have hR : 0 ≤ logs X := le_trans zero_le_one (one_le_logs hX)
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    by_cases hy : Y ≤ A
    · rw [block, Ioc_eq_empty (not_lt.mpr hy), sum_empty, norm_zero, mul_zero]
      positivity
    have hseg := h X J q χ β (max A (Y/2)) Y hX hJX hqJ hβ (by omega) hYX
      (by omega) (by omega)
    by_cases ha : Y / 2 ≤ A
    · rw [max_eq_left ha] at hseg
      refine hseg.trans ?_
      have hnn : 0 ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by positivity
      linarith only [hnn]
    rw [max_eq_right (by omega : A ≤ Y / 2)] at hseg
    have hprev := ih (Y / 2) (by omega) (by omega)
    rw [← join_blocks _ _ (by omega : A ≤ Y / 2) (by omega : Y / 2 ≤ Y)]
    have hsum := mul_le_mul_of_nonneg_left (norm_add_le (block (err χ) β A (Y/2))
        (block (err χ) β (Y/2) Y)) (Real.sqrt_nonneg q)
    have hh := mul_le_mul_of_nonneg_right (halve Y)
      (show 0 ≤ E * Real.sqrt J * logs X ^ 3 by positivity)
    linarith only [hsum,hseg,hprev,hh]

end PCFourier
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open scoped Classical
namespace PCFourier

def coeff (q : ℕ) : ℂ := ((moebius q : ℤ) : ℂ) / (q.totient : ℂ)
def pw (n : ℕ) : ℂ := ((if n.Prime then Real.log n else 0 : ℝ) : ℂ)
def geom (A B : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Ioc A B, ee (β * n)
def vm (n : ℕ) := (vonMangoldt n : ℂ)
def good (q n : ℕ) := if n.Coprime q then vm n else 0

theorem char_point {q : ℕ} [NeZero q] {a : ℤ} (ha : a.natAbs.Coprime q)
    (β : ℝ) {n : ℕ} (hn : 0 < n) :
    ee (((a : ℝ) / q + β) * n) * good q n - coeff q * ee (β * n) =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        tauA a χ * (ee (β * n) * err χ n) := by
  have h1 : ee (((a : ℝ) / q + β) * n) * good q n =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        tauA a χ * (ee (β * n) * (χ (n : ZMod q) * vm n)) := by
    by_cases hc : n.Coprime q
    · rw [good, ite_eq_left hc, show ((a : ℝ) / q + β) * n = (a : ℝ) * n / q + β*n by ring,
        ee_add, ee_div_eq_char_sum a hc, mul_sum, sum_mul, sum_mul, mul_sum]
      exact sum_congr rfl (fun χ _ => by ring)
    · rw [good, ite_eq_right hc, mul_zero, sum_eq_zero, mul_zero]
      intro χ _
      rw [MulChar.map_nonunit χ (fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h))]
      ring
  rw [h1]
  simp only [err, ite_eq_right hn.ne', mul_sub, sum_sub_distrib, vm, coeff,
    mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true, tauA_one ha]
  ring

theorem char_decomp {q : ℕ} [NeZero q] {a : ℤ} (ha : a.natAbs.Coprime q)
    (β : ℝ) (A B : ℕ) :
    block (good q) ((a : ℝ) / q + β) A B - coeff q * geom A B β =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * block (err χ) β A B := by
  unfold block geom
  rw [mul_sum, ← sum_sub_distrib]
  have hpt := fun (n : ℕ) (hn : n ∈ Ioc A B) =>
    char_point ha β (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
  rw [sum_congr rfl hpt, ← mul_sum, sum_comm]
  simp only [mul_sum]

theorem char_average {q : ℕ} [NeZero q] (a : ℤ) (F : DirichletCharacter ℂ q → ℂ)
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ χ, Real.sqrt q * ‖F χ‖ ≤ T) :
    ‖(1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * F χ‖ ≤ T := by
  have hq : 0 < q := NeZero.pos q
  have hp : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hsq : ∑ χ, ‖F χ‖ ^ 2 ≤ T ^ 2 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hq)
    rw [mul_sum]
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, T ^ 2 := by
        apply sum_le_sum
        intro χ _
        have hs := pow_le_pow_left₀ (by positivity) (h χ) 2
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at hs
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (sq_nonneg _)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ (fun χ => ‖tauA a χ‖) (fun χ => ‖F χ‖)).trans ?_
  rw [sum_norm_sq_tauA, mul_pow]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

theorem prime_power_cost :
    ∃ D : ℝ, 0 < D ∧ ∀ (X A B : ℕ) (θ : ℝ), B ≤ X →
      ‖block pw θ A B - block vm θ A B‖ ≤ D * Real.sqrt X := by
  obtain ⟨D,hD,h⟩ := SingleN2sMain.exists_prime_power_sum_le
  refine ⟨D,hD,?_⟩
  intro X A B θ hb
  unfold block
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h X))
  have hpt : ∀ n : ℕ, ‖ee (θ * n) * pw n - ee (θ * n) * vm n‖ =
      if ¬ n.Prime then vonMangoldt n else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp [pw,vm,hn,vonMangoldt_apply_prime hn]
    · simp [pw,vm,hn,norm_ee,abs_of_nonneg (vonMangoldt_nonneg (n := n))]
  simp_rw [hpt]
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [mem_filter,mem_Ioc] at hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn.2⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

theorem nc_cost {q X A B : ℕ} (hq : 1 ≤ q) (hqX : q ≤ X)
    (hX : 10 ≤ X) (hb : B ≤ X) (θ : ℝ) :
    ‖block vm θ A B - block (good q) θ A B‖ ≤ 6 * logs X ^ 3 := by
  have hsub : Ioc A B ⊆ Icc 1 X := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Icc]
    omega
  have hsplit : block vm θ A B - block (good q) θ A B =
      ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Coprime q), ee (θ * n) * vm n := by
    rw [block,block,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Coprime q
    · rw [good, ite_eq_left h, ite_eq_right (not_not.mpr h), sub_self]
    · rw [good, ite_eq_right h, ite_eq_left h, mul_zero, sub_zero]
  rw [hsplit]
  refine (norm_sum_vonMangoldt_noncoprime_le hq (by omega : 2 ≤ X) (Ioc A B) hsub
    (fun n => ee (θ * n)) (fun n => (norm_ee _).le)).trans ?_
  have h1 : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (q:ℝ) ≤ X := by exact_mod_cast hqX
  have h3 : 0 ≤ Real.log ((X:ℝ)+2) := Real.log_nonneg (by linarith)
  have h4 : 0 ≤ Real.log ((q:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hR : 0 ≤ logs X := zero_le_one.trans (one_le_logs hX)
  have h5 : Real.log ((q:ℝ)+2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  have h6 : Real.log ((X:ℝ)+2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  calc
    _ ≤ 6 * logs X * logs X ^ 2 := by gcongr
    _ = _ := by ring

theorem prime_approx (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J q : ℕ) (a : ℤ) (β : ℝ) (A B : ℕ), 10 ≤ X →
      X ≤ 4 * J^2 → J ≤ X → 1 ≤ q → q ≤ J → a.natAbs.Coprime q →
      |β| ≤ 1 / ((q : ℝ) * J) → 1000 * J ≤ A → B ≤ X →
      ‖block pw ((a:ℝ) / q + β) A B - coeff q * geom A B β‖ ≤
        E * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
  obtain ⟨D,hD,hpp⟩ := prime_power_cost
  obtain ⟨E,hE,hc⟩ := char_interval grh
  refine ⟨D + 6 + E, by positivity, ?_⟩
  intro X J q a β A B hX hXJ hJX hq hqJ ha hβ hA hB
  have : NeZero q := ⟨by omega⟩
  have hR := one_le_logs hX
  have hR0 : 0 ≤ logs X := zero_le_one.trans hR
  have hJ : 1 ≤ Real.sqrt J := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (hq.trans hqJ))
  have hx : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ X by omega))
  let θ := (a:ℝ) / q + β
  have hgood : ‖block (good q) θ A B - coeff q * geom A B β‖ ≤
      E * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
    unfold θ
    rw [char_decomp ha]
    refine char_average a _ (by positivity) ?_
    intro χ
    refine (hc X J q χ β A B hX hXJ hqJ hβ hA hB).trans ?_
    gcongr
  have hpp' : D * Real.sqrt X ≤ D * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
    calc
      _ = D * 1 * Real.sqrt X * (1:ℝ)^3 := by ring
      _ ≤ _ := by gcongr
  have hnc' : 6 * logs X ^ 3 ≤ 6 * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
    calc
      _ = 6 * 1 * 1 * logs X ^ 3 := by ring
      _ ≤ _ := by gcongr
  have h1 := norm_sub_le_norm_sub_add_norm_sub (block pw θ A B) (block vm θ A B)
    (coeff q * geom A B β)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (block vm θ A B) (block (good q) θ A B)
    (coeff q * geom A B β)
  have h3 := nc_cost hq (hqJ.trans hJX) hX hB θ (A := A)
  change ‖block pw θ A B - _‖ ≤ _
  linarith only [h1,h2,h3,hgood,hpp X A B θ hB,hpp',hnc']

end PCFourier
end
end SphMS

namespace SphMS
noncomputable section
open Finset
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
namespace PCFourier

def units (r : ℕ) : Finset ℕ := (Icc 1 r).filter (fun u => u.Coprime r)

theorem find_unit {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    ∃ u ∈ units q, ∃ k : ℤ, a + u = (q:ℤ) * k := by
  have hq' : (0:ℤ) < q := by omega
  let u := q - (a % (q:ℤ)).toNat
  let k := a / (q:ℤ) + 1
  have h0 := Int.emod_nonneg a hq'.ne'
  have h1 := Int.emod_lt_of_pos a hq'
  have hu : (u:ℤ) = (q:ℤ) - a % (q:ℤ) := by unfold u; omega
  have he : a + (u:ℤ) = (q:ℤ)*k := by
    rw [hu, show k = a / (q:ℤ) + 1 from rfl, mul_add, mul_one]
    linarith [Int.emod_add_mul_ediv a (q:ℤ)]
  have hcop : IsCoprime a (q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha)
  obtain ⟨x,y,hxy⟩ := hcop
  have hco : IsCoprime (u:ℤ) (q:ℤ) := by
    refine ⟨-x,y+x*k,?_⟩
    linear_combination hxy - x * he
  refine ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,k,he⟩
  simpa using Int.isCoprime_iff_nat_coprime.mp hco

theorem uniq_residue {u v r : ℕ} (hu : u ∈ units r) (hv : v ∈ units r)
    (h : (r:ℤ) ∣ (u:ℤ) - v) : u = v := by
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp (mem_filter.mp hu).1
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp (mem_filter.mp hv).1
  have hd := Int.natCast_dvd.mp h
  by_contra hn
  have hm := Nat.le_of_dvd (show 0 < ((u:ℤ)-v).natAbs by omega) hd
  omega

theorem match_unit {q r u v : ℕ} {a k l : ℤ} (ha : a.natAbs.Coprime q)
    (hu : u ∈ units r) (hv : v ∈ units q) (he : a + v = (q:ℤ) * k)
    (h : a * r + (q:ℤ) * u = q * r * l) : r = q ∧ u = v := by
  have h1 : IsCoprime (q:ℤ) a := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha.symm))
  have h2 : IsCoprime (r:ℤ) (u:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using (mem_filter.mp hu).2.symm)
  have hqr : (q:ℤ) ∣ (r:ℤ) := h1.dvd_of_dvd_mul_left ⟨r*l-u,by linarith only [h]⟩
  have hrq : (r:ℤ) ∣ (q:ℤ) := h2.dvd_of_dvd_mul_right ⟨q*l-a,by linarith only [h]⟩
  have hr := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hrq) (Int.natCast_dvd_natCast.mp hqr)
  subst r
  have hq : (q:ℤ) ≠ 0 := by
    have := mem_Icc.mp (mem_filter.mp hv).1
    omega
  have h3 : a + (u:ℤ) = (q:ℤ) * l := by
    apply mul_left_cancel₀ hq
    linarith only [h]
  exact ⟨rfl,uniq_residue hu hv ⟨l-k,by linarith only [h3,he]⟩⟩


def shift (x : ℝ) := x - round x

theorem int_gap {z : ℤ} (hz : z ≠ 0) : (1:ℝ) ≤ |(z:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr hz; omega)

theorem shift_unique {r u v : ℕ} (hr : 1 ≤ r) (hu : u ∈ units r) (hv : v ∈ units r)
    (θ : ℝ) (h₁ : 2 * (r:ℝ) * |shift (θ + (u:ℝ)/r)| < 1)
    (h₂ : 2 * (r:ℝ) * |shift (θ + (v:ℝ)/r)| < 1) : u = v := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  let x := θ + (u:ℝ)/r
  let y := θ + (v:ℝ)/r
  let z := (u:ℤ) - v - r * (round x - round y)
  have he : (z:ℝ) = (r:ℝ) * (shift x - shift y) := by
    dsimp [shift,z,x,y]
    push_cast
    field_simp
    ring
  by_contra h
  have hn : z ≠ 0 := fun hz => h (uniq_residue hu hv ⟨round x - round y, sub_eq_zero.mp hz⟩)
  have hb := int_gap hn
  rw [he, abs_mul, abs_of_pos hr'] at hb
  have hm := mul_le_mul_of_nonneg_left (abs_sub (shift x) (shift y)) hr'.le
  change 2 * (r:ℝ) * |shift x| < 1 at h₁
  change 2 * (r:ℝ) * |shift y| < 1 at h₂
  linarith only [h₁,h₂,hb,hm]

theorem shift_gap {q r u v J : ℕ} {a k : ℤ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha : a.natAbs.Coprime q) (hu : u ∈ units r) (hv : v ∈ units q)
    (he : a + v = (q:ℤ) * k) (hne : ¬(r = q ∧ u = v)) (hrJ : 2*r ≤ J)
    {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J)) :
    1 ≤ 2 * ((q:ℝ) * r) * |shift ((a:ℝ)/q + β + (u:ℝ)/r)| := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hJ' : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let x := (a:ℝ)/q + β + (u:ℝ)/r
  let z := a * r + (q:ℤ)*u - q*r*round x
  have hn : z ≠ 0 := fun hz => hne (match_unit ha hu hv he (sub_eq_zero.mp hz))
  have heq : (z:ℝ) = ((q:ℝ) * r) * (shift x - β) := by
    dsimp [z,shift,x]
    push_cast
    field_simp
    ring
  have hb := int_gap hn
  rw [heq, abs_mul, abs_of_pos (mul_pos hq' hr')] at hb
  have h1 := hb.trans (mul_le_mul_of_nonneg_left (abs_sub (shift x) β) (by positivity))
  have h2 : 2 * ((q:ℝ) * r) * |β| ≤ 1 := by
    calc
      _ ≤ ((q:ℝ) * J) * |β| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have : (2:ℝ) * r ≤ J := by exact_mod_cast hrJ
        nlinarith
      _ ≤ _ := by linarith [(le_div_iff₀ (mul_pos hq' hJ')).mp hβ]
  change 1 ≤ 2 * ((q:ℝ) * r) * |shift x|
  linarith only [h1,h2]

theorem geom_period (A B : ℕ) (x : ℝ) (z : ℤ) : geom A B (x + z) = geom A B x := by
  refine sum_congr rfl fun n _ => ?_
  rw [add_mul,ee_add,show (z:ℝ) * n = ((z * (n:ℤ) : ℤ):ℝ) by push_cast; rfl,ee_int,mul_one]

theorem geom_bound (A B : ℕ) (x M : ℝ) (h : 1 ≤ 2 * M * |shift x|) :
    ‖geom A B x‖ ≤ M := by
  have hp : 0 < |shift x| := lt_of_le_of_ne (abs_nonneg _) (fun he => by
    rw [← he, mul_zero] at h
    norm_num at h)
  have he : geom A B x = geom A B (shift x) := by
    simpa only [shift, sub_add_cancel] using geom_period A B (shift x) (round x)
  rw [he]
  exact (norm_sum_Ioc_ee_le A B hp (abs_sub_round x)).trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [h]))

theorem geom_size (A B : ℕ) (x : ℝ) : ‖geom A B x‖ ≤ (B : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ee, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.sub_le B A

theorem sum_except (A B : ℕ) {q r v J : ℕ} {a k : ℤ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha : a.natAbs.Coprime q) (hv : v ∈ units q)
    (he : a + v = (q:ℤ) * k) (hrJ : 2*r ≤ J)
    {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J))
    (s : Finset ℕ) (hs : s ⊆ units r) (hne : ∀ u ∈ s, ¬(r = q ∧ u = v)) :
    ‖∑ u ∈ s, geom A B ((a:ℝ)/q + β + (u:ℝ)/r)‖ ≤ (q:ℝ)*r + (r:ℝ)*r := by
  let θ := (a:ℝ)/q + β
  let near := fun u : ℕ => 2 * (r:ℝ) * |shift (θ + (u:ℝ)/r)| < 1
  let G := fun u : ℕ => geom A B (θ + (u:ℝ)/r)
  have hcard : (s.filter near).card ≤ 1 := by
    rw [card_le_one_iff]
    intro u w hu hw
    rw [mem_filter] at hu hw
    exact shift_unique hr (hs hu.1) (hs hw.1) θ hu.2 hw.2
  have hcard' : (s.filter (fun u => ¬ near u)).card ≤ r := by
    have hsub : s.filter (fun u => ¬ near u) ⊆ Icc 1 r :=
      (filter_subset _ _).trans (hs.trans (filter_subset _ _))
    have h := card_le_card hsub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h
  change ‖∑ u ∈ s, G u‖ ≤ _
  rw [← sum_filter_add_sum_filter_not s near G]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u ∈ s.filter near, (q:ℝ)*r := by
        apply sum_le_sum
        intro u hu
        have h := (mem_filter.mp hu).1
        exact geom_bound A B _ _ (shift_gap hq hr ha (hs h) hv he (hne u h) hrJ hβ)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u ∈ s.filter (fun u => ¬ near u), (r:ℝ) := by
        apply sum_le_sum
        intro u hu
        exact geom_bound A B _ _ (not_lt.mp (mem_filter.mp hu).2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard') (by positivity)

end PCFourier
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
namespace PCFourier

def model (Q n : ℕ) : ℂ :=
  ∑ r ∈ Icc 1 Q, coeff r * ∑ u ∈ units r, ee ((u:ℝ) * n / r)

def row (A B : ℕ) (θ : ℝ) (r : ℕ) : ℂ :=
  coeff r * ∑ u ∈ units r, geom A B (θ + (u:ℝ)/r)

theorem model_sum (Q A B : ℕ) (θ : ℝ) :
    block (model Q) θ A B = ∑ r ∈ Icc 1 Q, row A B θ r := by
  unfold block model row geom
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun n _ => ?_
  rw [show (θ + (u:ℝ)/r) * n = θ * n + (u:ℝ)*n/r by ring, ee_add]
  ring

theorem coeff_mul_le {X r : ℕ} (hX : 10 ≤ X) (hr : 1 ≤ r) (hrX : r ≤ X) :
    ‖coeff r‖ * r ≤ 30 * logs X ^ 2 := by
  have h1 : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (r:ℝ) ≤ X := by exact_mod_cast hrX
  have h3 : Real.log ((r:ℝ)+2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  have h4 : 0 ≤ Real.log ((r:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hm : |((moebius r : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := r)
  rw [coeff, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  calc
    _ ≤ 1 / (r.totient : ℝ) * r := by gcongr
    _ = (r:ℝ) / r.totient := by ring
    _ ≤ 30 * Real.log ((r:ℝ)+2) ^ 2 := div_totient_le hr
    _ ≤ _ := by gcongr

theorem row_bound (A B : ℕ) {X q J r v : ℕ} {a k : ℤ} (hX : 10 ≤ X)
    (hJX : J ≤ X) (hq : 1 ≤ q) (hqJ : q ≤ J) (hr : 1 ≤ r) (hrJ : 2*r ≤ J)
    (ha : a.natAbs.Coprime q) (hv : v ∈ units q) (he : a + v = (q:ℤ) * k)
    {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J)) :
    ‖row A B ((a:ℝ)/q + β) r - (if r = q then coeff q * geom A B β else 0)‖ ≤
      60 * (J:ℝ) * logs X ^ 2 := by
  let θ := (a:ℝ)/q + β
  let s := if r = q then (units r).erase v else units r
  have hsub : s ⊆ units r := by
    unfold s
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have hne : ∀ u ∈ s, ¬(r = q ∧ u = v) := by
    rintro u hu ⟨rfl,rfl⟩
    simp [s] at hu
  have hsum := sum_except A B hq hr ha hv he hrJ hβ s hsub hne
  have heq : row A B θ r - (if r = q then coeff q * geom A B β else 0) =
      coeff r * ∑ u ∈ s, geom A B (θ + (u:ℝ)/r) := by
    by_cases h : r = q
    · subst r
      have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have hi : θ + (v:ℝ)/q = β + k := by
        have he' : (a:ℝ) + v = (q:ℝ) * k := by exact_mod_cast he
        unfold θ
        field_simp
        linarith
      rw [row, ite_eq_left rfl, ← add_sum_erase _ _ hv, hi, geom_period,
        mul_add, add_sub_cancel_left]
      simp [s]
    · simp [s,h,row]
  change ‖row A B θ r - _‖ ≤ _
  rw [heq,norm_mul]
  have hc := coeff_mul_le hX hr (show r ≤ X by omega)
  have hqr : (q:ℝ) + r ≤ 2 * J := by exact_mod_cast (show q+r ≤ 2*J by omega)
  calc
    _ ≤ ‖coeff r‖ * ((q:ℝ)*r + (r:ℝ)*r) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ‖coeff r‖ * r * ((q:ℝ) + r) := by ring
    _ ≤ 30 * logs X ^ 2 * (2 * J) := by gcongr
    _ = _ := by ring

theorem model_approx (A B : ℕ) {X J Q q : ℕ} {a : ℤ} (hX : 10 ≤ X)
    (hJX : J ≤ X) (hQJ : 2*Q ≤ J) (hq : 1 ≤ q) (hqJ : q ≤ J)
    (ha : a.natAbs.Coprime q) {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J)) :
    ‖block (model Q) ((a:ℝ)/q + β) A B - (if q ≤ Q then coeff q * geom A B β else 0)‖ ≤
      60 * (J:ℝ) * Q * logs X ^ 2 := by
  obtain ⟨v,hv,k,he⟩ := find_unit hq ha
  have hm : (if q ≤ Q then coeff q * geom A B β else 0) =
      ∑ r ∈ Icc 1 Q, if r = q then coeff q * geom A B β else 0 := by
    simp only [sum_ite_eq',mem_Icc,hq,true_and]
  rw [model_sum,hm,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ Icc 1 Q, 60 * (J:ℝ) * logs X ^ 2 := by
      apply sum_le_sum
      intro r hr
      rw [mem_Icc] at hr
      exact row_bound A B hX hJX hq hqJ hr.1 (by omega) ha hv he hβ
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]; ring

theorem tail_main {X Q q A B : ℕ} (hX : 10 ≤ X) (hq : 1 ≤ q) (hqX : q ≤ X)
    (hb : B ≤ X) (β : ℝ) :
    ‖coeff q * geom A B β - (if q ≤ Q then coeff q * geom A B β else 0)‖ ≤
      30 * logs X ^ 2 * ((X:ℝ) / (Q+1:ℝ)) := by
  by_cases h : q ≤ Q
  · rw [ite_eq_left h,sub_self,norm_zero]
    positivity
  rw [ite_eq_right h,sub_zero,norm_mul]
  have h1 : (Q:ℝ)+1 ≤ q := by exact_mod_cast (show Q+1 ≤ q by omega)
  have h2 : ‖geom A B β‖ ≤ (X:ℝ) := (geom_size A B β).trans (by exact_mod_cast hb)
  have h3 := coeff_mul_le hX hq hqX
  calc
    _ ≤ ‖coeff q‖ * (X:ℝ) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖coeff q‖ * ((Q:ℝ)+1) * ((X:ℝ) / (Q+1:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans h3) (by positivity)

end PCFourier
end
end SphMS

namespace SphMS
noncomputable section
open Finset
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
namespace PCFourier

def level (X : ℕ) := ⌊(X:ℝ) ^ (244/1000:ℝ)⌋₊
def scale (X : ℕ) := (X:ℝ) ^ (1 - 244/1000:ℝ)
def budget (X : ℕ) := scale X * logs X ^ 3

theorem x_ge {X : ℕ} (hx : 256 ≤ X) : (1:ℝ) ≤ X := by
  exact_mod_cast (show 1 ≤ X by omega)

theorem scale_nonneg (X : ℕ) : 0 ≤ scale X := by unfold scale; positivity

theorem scale_mono {X : ℕ} (hx : 256 ≤ X) :
    (X:ℝ) ^ (3/4:ℝ) ≤ scale X :=
  Real.rpow_le_rpow_of_exponent_le (x_ge hx) (by norm_num)

theorem quarter_sq (X : ℕ) : ((X:ℝ) ^ (1/4:ℝ)) ^ 2 = Real.sqrt X := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem level_le {X : ℕ} (hx : 256 ≤ X) :
    (level X : ℝ) ≤ (X:ℝ) ^ (1/4:ℝ) :=
  (Nat.floor_le (by positivity : 0 ≤ (X:ℝ) ^ (244/1000:ℝ))).trans
    (Real.rpow_le_rpow_of_exponent_le (x_ge hx) (by norm_num))

theorem level_small {X : ℕ} (hx : 256 ≤ X) : 2 * level X ≤ X.sqrt := by
  have h₁ : (4:ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by
      have : (256:ℝ) ≤ X := by exact_mod_cast hx
      linarith)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (level X) : (0:ℝ) ≤ level X) (level_le hx) 2
  rw [quarter_sq] at h₂
  have h₃ : ((↑(2 * level X : ℕ) : ℝ))^2 ≤ (X:ℝ) := by
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg X)]
  exact Nat.le_sqrt'.mpr (by exact_mod_cast h₃)

theorem J_le (X : ℕ) : (X.sqrt:ℝ) ≤ Real.sqrt X :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)

theorem J_lower {X : ℕ} (hx : 256 ≤ X) : X ≤ 4 * X.sqrt ^ 2 := by
  have hj : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  nlinarith [Nat.lt_succ_sqrt' X]

theorem quarter_product (X : ℕ) :
    (X:ℝ) ^ (1/4:ℝ) * Real.sqrt X = (X:ℝ) ^ (3/4:ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
  norm_num

theorem J_times_level {X : ℕ} (hx : 256 ≤ X) :
    (X.sqrt:ℝ) * level X ≤ scale X := by
  refine le_trans ?_ (scale_mono hx)
  rw [← quarter_product, mul_comm (X.sqrt:ℝ)]
  exact mul_le_mul (level_le hx) (J_le X) (by positivity) (by positivity)

theorem sqrt_J_times_sqrt {X : ℕ} (hx : 256 ≤ X) :
    Real.sqrt X.sqrt * Real.sqrt X ≤ scale X := by
  refine le_trans ?_ (scale_mono hx)
  rw [← quarter_product]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by rw [quarter_sq]; exact J_le _⟩

theorem level_tail {X : ℕ} (hx : 256 ≤ X) :
    (X:ℝ) / (level X + 1 : ℝ) ≤ scale X := by
  have hp : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one (x_ge hx)
  have ht : (X:ℝ) ^ (244/1000:ℝ) < (level X:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_le_iff₀ (by positivity)]
  calc
    (X:ℝ) = scale X * (X:ℝ) ^ (244/1000:ℝ) := by
      rw [scale, ← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht.le (scale_nonneg X)

theorem bound_add {X : ℕ} {E : ℝ} (hx : 256 ≤ X) (hE : 0 < E) :
    E * Real.sqrt X.sqrt * Real.sqrt X * logs X ^ 3 +
    30 * logs X ^ 2 * ((X:ℝ) / (level X + 1 : ℝ)) +
    60 * (X.sqrt:ℝ) * level X * logs X ^ 2 ≤ (E + 90) * budget X := by
  have hr := one_le_logs (show 10 ≤ X by omega)
  have hr0 := zero_le_one.trans hr
  have h23 : logs X ^ 2 ≤ logs X ^ 3 := by gcongr; norm_num
  have hs := scale_nonneg X
  have h₁ := mul_le_mul_of_nonneg_right (sqrt_J_times_sqrt hx)
    (show 0 ≤ E * logs X ^ 3 by positivity)
  have h₂ := mul_le_mul (level_tail hx) h23 (sq_nonneg _) hs
  have h₃ := mul_le_mul (J_times_level hx) h23 (sq_nonneg _) hs
  unfold budget
  linarith only [h₁,h₂,h₃]

theorem prime_minus_model (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ X A B : ℕ, 256 ≤ X → 1000 * X.sqrt ≤ A → B ≤ X →
      ∀ θ : ℝ, ‖block pw θ A B - block (model (level X)) θ A B‖ ≤ C * budget X := by
  obtain ⟨E,hE,h⟩ := prime_approx grh
  refine ⟨E+90,by positivity,?_⟩
  intro X A B hx hA hB θ
  have hj : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hJX := Nat.sqrt_le_self X
  have hX : 10 ≤ X := by omega
  obtain ⟨q,a,hq,hqJ,ha,hβ⟩ := dirichlet_approx θ X.sqrt hj
  let β := θ - (a:ℝ)/q
  have he : (a:ℝ)/q + β = θ := by dsimp [β]; ring
  have hp := h X X.sqrt q a β A B hX (J_lower hx) hJX hq hqJ ha hβ hA hB
  have hm := model_approx A B hX hJX (level_small hx) hq hqJ ha (β := β) hβ
  rw [he] at hp hm
  have ht := tail_main (Q := level X) (A := A) hX hq (hqJ.trans hJX) hB β
  let V := if q ≤ level X then coeff q * geom A B β else 0
  calc
    _ ≤ ‖block pw θ A B - V‖ + ‖V - block (model (level X)) θ A B‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev V]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (block pw θ A B) (coeff q * geom A B β) V
      exact (add_le_add (h1.trans (add_le_add hp ht)) hm).trans (bound_add hx hE)

end PCFourier
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic
open scoped Classical
namespace PCFourier

def ft (X : ℕ) (F : ℕ → ℂ) (θ : ℝ) := ∑ n ∈ range X, F n * ee ((n : ℝ) * θ)

def mask (b : ℕ) (F : ℕ → ℂ) (n : ℕ) := if n.Coprime b then F n else 0

def indicator (b : ℕ) (y : ZMod b) : ℂ := if IsUnit y then 1 else 0

def weight (b : ℕ) [NeZero b] (j : ZMod b) : ℂ :=
  (b : ℂ)⁻¹ * ZMod.dft (indicator b) j

theorem add_char {b : ℕ} [NeZero b] (j : ZMod b) (n : ℕ) :
    ZMod.stdAddChar (j * (n : ZMod b)) = ee ((n : ℝ) * ((j.val : ℝ) / b)) := by
  have h : j * (n : ZMod b) = ((j.val * n : ℕ) : ZMod b) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ee]
  push_cast
  congr 1
  ring

theorem mask_eq {b : ℕ} [NeZero b] (F : ℕ → ℂ) (n : ℕ) :
    mask b F n = ∑ j : ZMod b, weight b j * (F n * ee ((n:ℝ) * ((j.val:ℝ)/b))) := by
  have hinv := congrFun (ZMod.dft.symm_apply_apply (indicator b)) (n : ZMod b)
  rw [ZMod.invDFT_apply,smul_eq_mul] at hinv
  have h₀ : mask b F n = F n * indicator b (n : ZMod b) := by
    by_cases hn : n.Coprime b
    · rw [mask, ite_eq_left hn, indicator, ite_eq_left ((ZMod.isUnit_iff_coprime n b).mpr hn), mul_one]
    · rw [mask, ite_eq_right hn, indicator,
        ite_eq_right (mt (ZMod.isUnit_iff_coprime n b).mp hn), mul_zero]
  rw [h₀,← hinv,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_eq_mul, add_char, weight]
  ring

theorem mask_ft {b : ℕ} [NeZero b] (X : ℕ) (F : ℕ → ℂ) (θ : ℝ) :
    ft X (mask b F) θ = ∑ j : ZMod b, weight b j * ft X F (θ + (j.val:ℝ)/b) := by
  simp only [ft,mask_eq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
  rw [mul_add,ee_add]
  ring

theorem mask_le {b : ℕ} [NeZero b] {X : ℕ} {F : ℕ → ℂ} {T : ℝ}
    (h : ∀ θ, ‖ft X F θ‖ ≤ T) (θ : ℝ) :
    ‖ft X (mask b F) θ‖ ≤ (∑ j : ZMod b, ‖weight b j‖) * T := by
  rw [mask_ft,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

def intF (g : ArithmeticFunction ℤ) (n : ℕ) := ((g n : ℤ) : ℂ)

theorem intF_ft (g : ArithmeticFunction ℤ) {X : ℕ} (hx : 1 ≤ X) (θ : ℝ) :
    ft X (intF g) θ =
      ∑ n ∈ Icc 1 ⌊((X-1:ℕ):ℝ)⌋₊,
        ((g n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
  have hset : range X = insert 0 (Icc 1 (X-1)) := by
    ext n
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [ft,hset,sum_insert (by simp),Nat.floor_natCast]
  simp only [intF, ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, zero_add,
    Complex.ofReal_intCast, ee]

theorem liouville_eq (n : ℕ) :
    intF liouville n = if n = 0 then 0 else (-1 : ℂ) ^ (n.factorization.sum fun _ k => k) := by
  by_cases hn : n = 0
  · simp [intF,hn]
  · rw [intF,liouville_apply hn,cardFactors_eq_sum_factorization,ite_eq_right hn]
    push_cast
    rfl

theorem budget_nonneg {X : ℕ} (hx : 256 ≤ X) : 0 ≤ budget X := by
  have h := zero_le_one.trans (one_le_logs (X := X) (by omega))
  exact mul_nonneg (scale_nonneg X) (pow_nonneg h _)

theorem budget_cmp {X : ℕ} (hx : 256 ≤ X) :
    ((X-1:ℕ):ℝ) ^ (3/4:ℝ) * Real.log ((X-1:ℕ):ℝ) ^ (3/4:ℝ) ≤ budget X := by
  have h1 : (1:ℝ) ≤ ((X-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ X-1 by omega)
  have h2 : ((X-1:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.sub_le X 1
  have h3 : 0 ≤ Real.log ((X-1:ℕ):ℝ) := Real.log_nonneg h1
  have h4 := Real.log_le_log (zero_lt_one.trans_le h1) h2
  have hl := one_le_logs (show 10 ≤ X by omega)
  have h5 : Real.log ((X-1:ℕ):ℝ) ≤ logs X := by unfold logs; linarith
  unfold budget
  apply mul_le_mul _ _ (by positivity) (scale_nonneg _)
  · exact (Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0:ℝ) ≤ 3/4)).trans (scale_mono hx)
  · rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow h3 h5 (by norm_num : (0:ℝ) ≤ 3/4)).trans
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))

theorem multiplicative_bound (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, ∃ X₀ : ℕ, 0 < C ∧ 256 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      ‖ft X (intF moebius) θ‖ ≤ C * budget X ∧
      ‖ft X (intF liouville) θ‖ ≤ C * budget X := by
  obtain ⟨C,x₀,hC,_,h⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure grh
  obtain ⟨N,hN⟩ := exists_nat_gt x₀
  refine ⟨C, max 256 (N+1), hC, by omega, ?_⟩
  intro X hX θ
  have hx : 256 ≤ X := by omega
  have hx' : x₀ ≤ ((X-1:ℕ):ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ X-1 by omega))
  obtain ⟨hm,hl⟩ := h _ θ hx'
  have hc := mul_le_mul_of_nonneg_left (budget_cmp hx) hC.le
  rw [← mul_assoc] at hc
  rw [intF_ft _ (by omega), intF_ft _ (by omega)]
  exact ⟨hm.trans hc,hl.trans hc⟩

end PCFourier
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic
namespace PCFourier

def cutoff (b h : ℕ) := b ^ ⌈(985:ℝ) * h / 1000⌉₊

def residual (X Z n : ℕ) :=
  if Z ≤ n ∧ n < X then pw n - model (level X) n else 0

theorem cutoff_large {b h : ℕ} (hb : 100 ≤ b) (hh : 8 ≤ h) :
    1000 * (b^h).sqrt ≤ cutoff b h - 1 := by
  let m := ⌈(985:ℝ) * h / 1000⌉₊
  have h1 : (985:ℝ) * h / 1000 ≤ m := Nat.le_ceil _
  have h2 : (8:ℝ) ≤ h := by exact_mod_cast hh
  have h3 : (h:ℝ) + 4 ≤ (m:ℝ) * 2 := by linarith
  have h4 : h + 4 ≤ m * 2 := by exact_mod_cast h3
  have h5 : 1001^2 ≤ b^4 := by
    exact le_trans (by norm_num : 1001^2 ≤ (100:ℕ)^4) (Nat.pow_le_pow_left hb _)
  have h6 : (1001 * (b^h).sqrt)^2 ≤ (cutoff b h)^2 := by
    rw [mul_pow]
    calc
      _ ≤ b^4 * b^h := Nat.mul_le_mul h5 (Nat.sqrt_le' _)
      _ = b^(h+4) := by rw [mul_comm,pow_add]
      _ ≤ b^(m*2) := Nat.pow_le_pow_right (by omega) h4
      _ = _ := pow_mul b m 2
  have h7 := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) h6
  have h8 : 0 < (b^h).sqrt := Nat.sqrt_pos.mpr (pow_pos (by omega) _)
  omega

theorem ft_residual {X Z : ℕ} (hx : 1 ≤ X) (hz : 1 ≤ Z) (θ : ℝ) :
    ft X (residual X Z) θ =
      block pw θ (Z-1) (X-1) - block (model (level X)) θ (Z-1) (X-1) := by
  have hi : (range X).filter (fun n => Z ≤ n ∧ n < X) = Ioc (Z-1) (X-1) := by
    ext n
    rw [mem_filter,mem_range,mem_Ioc]
    omega
  unfold ft residual block
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,hi,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_comm (n:ℝ) θ]
  ring

def casesF (X Z b : ℕ) (F : ℕ → ℂ) : Prop :=
  F = residual X Z ∨ F = intF moebius ∨ F = intF liouville ∨
  F = mask b (intF moebius) ∨ F = mask b (intF liouville)

theorem unnormalized (grh : SingleN2sSelberg.GRHProp) (b : ℕ) (hb : 100 ≤ b) :
    ∃ C : ℝ, ∃ H : ℕ, 0 < C ∧ 2 ≤ H ∧ ∀ h : ℕ, H ≤ h →
      ∀ F : ℕ → ℂ, casesF (b^h) (cutoff b h) b F →
        ∀ θ : ℝ, ‖ft (b^h) F θ‖ ≤ C * budget (b^h) := by
  obtain ⟨C,hC,hp⟩ := prime_minus_model grh
  obtain ⟨D,N,hD,hN,hm⟩ := multiplicative_bound grh
  have : NeZero b := ⟨by omega⟩
  let W := ∑ j : ZMod b, ‖weight b j‖
  have hW : 0 ≤ W := sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨C+D+W*D,N,by positivity,by omega,?_⟩
  intro h hh F hF θ
  have hx : N ≤ b^h := by
    exact hh.trans ((Nat.lt_two_pow_self (n := h)).le.trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ b) h))
  have hx' := hN.trans hx
  have hz : 1 ≤ cutoff b h := pow_pos (by omega : 0 < b) _
  have hnn := budget_nonneg hx'
  have h₁ : C * budget (b^h) ≤ (C+D+W*D) * budget (b^h) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hnn
  have h₂ : D * budget (b^h) ≤ (C+D+W*D) * budget (b^h) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hnn
  have h₃ : W * (D * budget (b^h)) ≤ (C+D+W*D) * budget (b^h) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hnn
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · rw [ft_residual (by omega) hz]
    exact (hp _ _ _ hx' (cutoff_large hb (by omega)) (Nat.sub_le _ 1) θ).trans h₁
  · exact (hm _ hx θ).1.trans h₂
  · exact (hm _ hx θ).2.trans h₂
  · exact (mask_le (b := b) (fun t => (hm _ hx t).1) θ).trans h₃
  · exact (mask_le (b := b) (fun t => (hm _ hx t).2) θ).trans h₃

theorem normalize {X : ℕ} (hx : 0 < X) {F : ℕ → ℂ} {θ C : ℝ}
    (h : ‖ft X F θ‖ ≤ C * budget X) :
    ‖(X:ℂ)⁻¹ * ft X F θ‖ ≤
      27*C * (X:ℝ) ^ (-(244 / 1000:ℝ)) * Real.log X ^ (3:ℝ) := by
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (X:ℝ)⁻¹)).trans_eq ?_
  rw [budget,scale,logs,sub_eq_add_neg,Real.rpow_add hx',Real.rpow_one,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  ring

theorem ee_spec (x : ℝ) : Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) = ee x := by
  unfold ee
  push_cast
  congr 1
  ring

end PCFourier
end
end SphMS

namespace SphMS
theorem Conjectures.Goldbach.PcErhPrimeMobiusFourier : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    let ramanujan : ℕ → ℕ → ℂ := fun q x =>
      ∑ u ∈ (Finset.Icc 1 q).filter (fun u => Nat.Coprime u q), e ((u : ℝ) * (x : ℝ) / (q : ℝ))
    ∀ b : ℕ, 100 ≤ b → ∃ C_b C₀ : ℝ, ∃ h₀ : ℕ, 0 < C_b ∧ 0 < C₀ ∧ 2 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h →
        let X : ℕ := b ^ h
        let Q : ℕ := Nat.floor ((X : ℝ) ^ ((244 / 1000 : ℝ)))
        let Z : ℕ := b ^ Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
        let LambdaQ : ℕ → ℂ := fun x =>
          ∑ q ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℂ) * ramanujan q x
        let f : ℕ → ℂ := fun x => if Z ≤ x ∧ x < X then (P x : ℂ) - LambdaQ x else 0
        let muC : ℕ → ℂ := fun x => ((ArithmeticFunction.moebius x : ℤ) : ℂ)
        let lamC : ℕ → ℂ := fun x => if x = 0 then 0 else (-1 : ℂ) ^ (x.factorization.sum fun _ k => k)
        let muB : ℕ → ℂ := fun x => if Nat.Coprime x b then muC x else 0
        let lamB : ℕ → ℂ := fun x => if Nat.Coprime x b then lamC x else 0
        ∀ F : ℕ → ℂ, (F = f ∨ F = muC ∨ F = lamC ∨ F = muB ∨ F = lamB) →
          ∀ θ : ℝ, ‖((X : ℂ)⁻¹) * ∑ x ∈ Finset.range X, F x * e ((x : ℝ) * θ)‖ ≤
            C_b * (X : ℝ) ^ (-(244 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ C₀) := by
  classical
  intro grh e P ramanujan b hb
  obtain ⟨C,H,hC,hH,he⟩ := PCFourier.unnormalized grh b hb
  refine ⟨27*C,3,H,by positivity,by norm_num,hH,?_⟩
  intro h hh X Q Z LambdaQ f muC lamC muB lamB F hF θ
  have e_eq : e = KcOmegaVeryShortAsymptotic.Basic.ee := funext PCFourier.ee_spec
  have hm : LambdaQ = PCFourier.model Q := by
    funext n
    dsimp only [LambdaQ,ramanujan,PCFourier.model,PCFourier.units,PCFourier.coeff]
    rw [e_eq]
    push_cast
    rfl
  have hf : f = PCFourier.residual X Z := by
    funext n
    dsimp only [f]
    rw [hm]
    rfl
  have hl : lamC = PCFourier.intF ArithmeticFunction.liouville :=
    funext fun n => (PCFourier.liouville_eq n).symm
  have hlb : lamB = PCFourier.mask b (PCFourier.intF ArithmeticFunction.liouville) := by
    funext n
    dsimp only [lamB]
    rw [hl]
    rfl
  rw [hf,hl,hlb] at hF
  have hc : PCFourier.casesF X Z b F := hF
  rw [e_eq]
  exact PCFourier.normalize (pow_pos (by omega : 0 < b) h) (he h hh F hc θ)
end SphMS
