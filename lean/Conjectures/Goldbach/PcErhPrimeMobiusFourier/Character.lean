import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Window
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcs
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.TwistedPrefix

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
