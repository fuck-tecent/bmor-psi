import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.GraphData

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real
open scoped Classical
noncomputable section

lemma base_one (J : ℕ) : 1 ≤ spectralBase J := by
  have h2 : 1 ≤ 2 * exp 150 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp (by norm_num))
  exact one_le_mul_of_one_le_of_one_le (cap_one _)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h2 (one_le_sqrt.mpr GaussDisk.W_one)))

lemma base_room {J : ℕ} (hj : 1 ≤ J) :
    exp 16 * spectralBase J ≤ liftedBase J := by
  have h16 := one_le_exp (show (0:ℝ) ≤ 16 by norm_num)
  have h1 : exp 16 * 2 ≤ exp 50 := by
    have ht : 2 ≤ exp 34 := by linarith [Real.add_one_le_exp 34]
    exact (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq
      (by rw [← exp_add]; norm_num)
  have h2 : exp 16 * (2 * exp 150 * √GaussDisk.W) ≤ exp 200 * √GaussDisk.W := by
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq (by rw [← exp_add]; norm_num)
  unfold spectralBase liftedBase
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (cap_one J))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h2 J)
  rw [mul_pow (exp 16)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ h16 (by omega : J ≠ 0)) (by positivity)

lemma trace_cost {L : ℝ} (hl : 1000 ≤ L) {J : ℕ} (hj : 1 ≤ J) :
    exp (418*L) * (exp (2*L) *
      (spectralBase J ^ (2*⌊L⌋₊) / exp (108*L) + exp (210*L^2) * exp (-(L^9)))) ≤
        (exp 400 * liftedBase J) ^ (2*⌊L⌋₊) := by
  have hl1 : 1 ≤ L := by linarith
  have hl0 := zero_le_one.trans hl1
  have hf := Nat.lt_floor_add_one L
  have hx := pow_le_pow_right₀ hl1 (show 3 ≤ 9 by decide)
  have hl3 := mul_le_mul_of_nonneg_right hl (sq_nonneg L)
  have hy := mul_le_mul_of_nonneg_right hl1 hl0
  let R := 2 * ⌊L⌋₊
  have hS : 1 ≤ spectralBase J ^ R := one_le_pow₀ (base_one _)
  have he : exp (210*L^2) * exp (-(L^9)) ≤ spectralBase J ^ R / exp (108*L) := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add, ← exp_add]
    exact (exp_le_one_iff.mpr (by nlinarith)).trans hS
  calc
    _ ≤ exp (418*L) * (exp (2*L) * (spectralBase J ^ R / exp (108*L) +
          spectralBase J ^ R / exp (108*L))) := by gcongr
    _ = (2 * exp (312*L)) * spectralBase J ^ R := by
      rw [← two_mul, ← mul_assoc, ← exp_add, ← mul_div_assoc, ← mul_div_assoc,
        div_eq_mul_inv, ← exp_neg, show 418*L+2*L = 420*L by ring]
      calc
        _ = 2 * (exp (420*L) * exp (-(108*L))) * spectralBase J ^ R := by ring
        _ = _ := by rw [← exp_add, show 420*L + -(108*L) = 312*L by ring]
    _ ≤ exp 416 ^ R * spectralBase J ^ R := by
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hS)
      have h : 2 ≤ exp L := by linarith [Real.add_one_le_exp L]
      refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
      rw [← exp_add, ← exp_nat_mul]
      apply exp_le_exp.mpr
      dsimp [R]
      push_cast
      linarith
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (zero_le_one.trans (base_one _)))
        (by
          rw [show exp 416 = exp 400 * exp 16 by rw [← exp_add]; norm_num, mul_assoc]
          exact mul_le_mul_of_nonneg_left (base_room hj) (exp_pos _).le) R

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

theorem card_label (hl : 1000 ≤ L) : (Fintype.card u.Label : ℝ) ≤ exp (3*L) := by
  let e (w : u.Label) : GaussDisk.disk (exp (2*L)) :=
    ⟨u.tuple w, GaussDisk.mem_disk.mpr (by rw [GaussDisk.N_nat]; exact u.dlim w)⟩
  have hc := Fintype.card_le_of_injective e (fun a b he => u.hinj (congrArg Subtype.val he))
  rw [Fintype.card_coe] at hc
  have hb : 47 ≤ exp L := by linarith [Real.add_one_le_exp L]
  exact (Nat.cast_le.mpr hc).trans ((GaussDisk.disk_le (one_le_exp (by linarith))).trans
    ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq
      (by rw [← exp_add, show L+2*L = 3*L by ring])))

theorem card_padding (hl : 1000 ≤ L) : (Fintype.card u.Q : ℝ) ≤ exp (102*L) := by
  have hc : u.Q ⊆ GaussDisk.disk (exp (100*L+1)) := fun q hq =>
    GaussDisk.mem_disk.mpr (by rw [GaussDisk.N_nat]; exact u.qlim q hq)
  rw [Fintype.card_coe]
  have hb : 47 ≤ exp (2*L-1) := by linarith [Real.add_one_le_exp (2*L-1)]
  exact (Nat.cast_le.mpr (card_le_card hc)).trans
    ((GaussDisk.disk_le (one_le_exp (by linarith))).trans
      ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq
        (by rw [← exp_add, show 2*L-1+(100*L+1) = 102*L by ring])))

theorem card_array (hl : 1000 ≤ L) :
    (Fintype.card (u.Array ⌊L⌋₊) : ℝ) ≤ exp (210*L^2) := by
  have hc : Fintype.card (u.Array ⌊L⌋₊) =
      (Fintype.card u.Label * Fintype.card u.Q) ^ (2*⌊L⌋₊) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow]
    simp only [ColumnPrimeAssignment, Label, Fintype.card_pi, prod_const, card_univ,
      Fintype.card_fin, prod_pow]
  rw [hc, Nat.cast_pow, Nat.cast_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (u.card_label hl) (u.card_padding hl) (by positivity)
      (exp_pos _).le) _).trans ?_
  rw [← exp_add, ← exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast
  nlinarith [Nat.floor_le (show 0 ≤ L by linarith)]

lemma card_directions (hl : 1000 ≤ L) :
    (Fintype.card (Fin (2*⌊L⌋₊) → Bool) : ℝ) ≤ exp (2*L) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) h _).trans ?_
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast
  linarith [Nat.floor_le (show 0 ≤ L by linarith)]

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real
open scoped Classical
noncomputable section

namespace ShiftGraph

theorem eventually_trace :
    ∀ᶠ L : ℝ in atTop, ∀ (u : ShiftGraph L) (V : Type) [Fintype V] [DecidableEq V]
      (embed : V → u.Label × G) (x : u.Label × G) (forward : Fin (2 * ⌊L⌋₊) → Bool),
      exp (108 * L) * (∑ a ∈ u.slice embed x forward, u.modelMean forward a) ≤
        spectralBase u.J ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_actual_column_trace 101 GaussDisk.W (by norm_num) GaussDisk.W_one,
    eventually_ge_atTop (1 : ℝ)] with L he hl
  intro u V _ _ embed x forward
  have hM := Nat.floor_le (show 0 ≤ 100 * log L by have := log_nonneg hl; positivity)
  have hJM : ((u.J + ⌊100 * log L⌋₊ : ℕ) : ℝ) ≤ 101 * log L := by
    push_cast; linarith [u.hJL]
  have hp (q : G) (hq : q ∈ u.Q) := retainedPrimeDivisor_factors _ u.data.primeQ _ (u.hQ hq)
  exact he u.h u.hn u.hh u.J _ _ ⌈exp (L ^ (199/200:ℝ))⌉₊ ⌊exp L⌋₊
    ⌊exp (100*L+1)⌋₊ ⌊exp (2*L)⌋₊ u.data u.hB u.P u.Q u.hP u.hJ hJM u.mass u.top
    (fun j => (mass_le (u.hP j)).trans u.tot) u.one_tot u.tot u.pmass hM u.hprime u.hdis
    (fun p hp => Nat.ceil_le.mpr (u.low p hp))
    (fun p hp => u.hB _ (mem_union_left _ hp))
    (Nat.floor_pos.mpr (one_le_exp (by linarith))) (Nat.floor_le (exp_pos _).le)
    (Nat.le_ceil _) (Nat.floor_le (exp_pos _).le) (Nat.floor_le (exp_pos _).le)
    (fun dq hd => Nat.le_floor (u.qlim _ (u.qmem _ hd))) u.dsub
    (fun q hq => (hp q hq).1) (fun q hq => (hp q hq).2)
    actualPaddingCoefficient u.g u.K u.pair (fun _ => u.degreeCut)
    actualPaddingCoefficient_nonneg (fun _ => le_rfl)
    (fun n => (actualPaddingVertex_sq _ _).symm ▸ actualPaddingWeight_one_le u.data.Q n)
    (cap_one _) (actualPaddingVertex_residue_congr _) (fun _ => actualPaddingDegreeCut_residue_congr _ _)
    V embed (fun _ _ _ => True) x forward

theorem disk_room {A B : ℕ} (ha : A < B) {L X : ℝ} (hl : 1000 ≤ L)
    (hx : exp (L ^ B / 2) ≤ X) :
    100 * (⌈exp (L ^ A / 2)⌉₊ : ℝ) ≤ √X := by
  have h1 : 1 ≤ L := by linarith
  have hA : 1 ≤ L ^ A := one_le_pow₀ h1
  have ha1 := pow_le_pow_right₀ h1 (show A + 1 ≤ B by omega)
  rw [pow_succ] at ha1
  calc
    _ ≤ exp 200 * exp (L^A / 2) := by
      have h2 : 1 ≤ exp (L^A / 2) := one_le_exp (by linarith)
      nlinarith [Nat.ceil_lt_add_one (show 0 ≤ exp (L^A/2) from (exp_pos _).le), add_one_le_exp 200]
    _ ≤ _ := by
      rw [← exp_add, Real.le_sqrt' (exp_pos _), pow_two, ← exp_add]
      exact (exp_le_exp.mpr (by nlinarith : 200 + L^A/2 + (200 + L^A/2) ≤ L^B/2)).trans hx

lemma eventually_log_half :
    ∀ᶠ L : ℝ in atTop, 2 * log L ≤ L := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with L h hl
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hl), Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ L)] at h
  linarith

theorem eventually_disk :
    ∀ᶠ L : ℝ in atTop, ∀ (u : ShiftGraph L) (X : ℝ), exp (L ^ 200000 / 2) ≤ X →
      ∀ (V : Type) [Fintype V] (embed : V → u.Label × G) (x : u.Label × G)
        (forward : Fin (2 * ⌊L⌋₊) → Bool) (a : u.Array ⌊L⌋₊), a ∈ u.slice embed x forward →
      walkMean u.h u.weight X x.2 (u.word forward a) ≤
        u.modelMean forward a + exp (-(L ^ 9)) := by
  obtain ⟨A, _, ha, hc⟩ := circuitBound.eventually_actual_disk_word_comparison
  filter_upwards [hc, eventually_log_half, eventually_ge_atTop (1000 : ℝ)] with L hc hlog hl
  intro u X hx V _ embed x forward a ha'
  have hroom := disk_room (A:=A) (by omega) hl hx
  have hx0 := (exp_pos _).le.trans hx
  clear hx
  have hl1 : 1 ≤ L := by linarith
  have hl0 : 0 ≤ L := by linarith
  have hk := Nat.floor_le hl0
  have hk1 := Nat.floor_pos.mpr hl1
  have hr : 0 < 2 * ⌊L⌋₊ := by omega
  have hs : (shortLength L : ℝ) ≤ L :=
    (Nat.floor_le (rpow_nonneg hl0 _)).trans
      (by simpa only [Real.rpow_one] using
        (rpow_le_rpow_of_exponent_le hl1 (show (1/10 : ℝ) ≤ 1 by norm_num)))
  have hM := Nat.floor_le (show 0 ≤ 100 * log L by have := log_nonneg hl1; positivity)
  have hJM : ((u.J + ⌊100 * log L⌋₊ : ℕ) : ℝ) ≤ L^2 := by
    push_cast; nlinarith [u.hJL]
  have hslots : ((2 * ⌊L⌋₊ * u.J : ℕ) : ℝ) ≤ L^2 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (show 2*(u.J:ℝ) ≤ L by linarith [u.hJL]) hl0,
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg u.J : (0:ℝ) ≤ u.J)]
  have hc' := u.slice_closed ha'
  have hcard (i : Fin (2 * ⌊L⌋₊)) : (((a.2 i).val.primeFactors.card) : ℝ) ≤ 100 * log L :=
    (Nat.cast_le.mpr (u.data.padding_card _ (actualColumnCatalog_pairs u.data embed u.Q (fun _ _ _ => True) x forward a ha' i))).trans hM
  have hv := hc u.h u.J _ _ (shortLength L) _ u.data u.hB u.pool_ne
    (Nat.floor_le (exp_pos _).le) u.cardP hs hJM u.cardPairs hr (by push_cast; linarith) hslots
    u.Q u.hQ u.P a.1 forward (fun i => (a.2 i).val) u.hprime u.hdis hcard
    (actualColumnLabel u.data u.hP a.1) (fun _ _ => rfl) hc' u.pair u.K x.2 _ X
    hx0 hroom (Nat.le_ceil _)
  dsimp only at hv
  rw [maskedClosedWord_residue_average u.data u.hB _ _ _ u.hprime u.hdis
    (actualColumnLabel u.data u.hP a.1) (fun _ _ => rfl) (shortLength L) (traceBudget L)
    hr (Nat.le_add_right _ _) hc' _ _ _ _ _ _ _ (actualPaddingVertex_ne_zero _)] at hv
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hv))

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real
open scoped Classical
noncomputable section

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

def lift {V : Type} (embed : V → u.Label × G) (phase : u.Letter → ℂ) (t : G) :
    Matrix V V ℂ :=
  ∑ e : u.Letter, phase e • letterMatrix embed (integerShiftNext u.Q u.tuple u.h)
    (translatedWeight u.Q u.tuple u.h (fun _ _ _ => True) u.weight t) e

theorem eventually_moment :
    ∀ᶠ L : ℝ in atTop, ∀ (u : ShiftGraph L) (X : ℝ), exp (L ^ 200000 / 2) ≤ X →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (embed : V → u.Label × G),
      Function.Injective embed → (Fintype.card V : ℝ) ≤ exp (418 * L) →
      ∀ phase : u.Letter → ℂ, (∀ e, ‖phase e‖ ≤ 1) →
      uniformAverage (fun t : GaussDisk.disk X => hsSquared (u.lift embed phase t.val ^ ⌊L⌋₊)) ≤
        (exp 400 * liftedBase u.J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_trace, eventually_disk, eventually_ge_atTop (1000:ℝ)]
    with L ht hd hl
  intro u X hx V _ _ embed hi hv phase hphase
  specialize ht u V embed
  specialize hd u X hx V embed
  apply (hs_le_catalog embed u.Q u.tuple u.h (fun _ _ _ => True)
    u.data.pairs u.weight u.weight_flip u.weight_supported hi X phase hphase ⌊L⌋₊).trans
  let k := ⌊L⌋₊
  let A := spectralBase u.J ^ (2*k) / exp (108*L)
  let B := exp (210*L^2) * exp (-(L^9))
  have hA : 0 ≤ A := div_nonneg (zero_le_one.trans (one_le_pow₀ (base_one _))) (exp_pos _).le
  have hB : 0 ≤ B := by unfold B; positivity
  have hpiece (x : u.Label × G) (f : Fin (2*k) → Bool) :
      ∑ a ∈ u.slice embed x f, walkMean u.h u.weight X x.2 (u.word f a) ≤ A+B := by
    apply (sum_le_sum (fun a ha => hd x f a ha)).trans
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact add_le_add ((le_div_iff₀' (exp_pos _)).mpr (ht x f))
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans (u.card_array hl))
        (exp_pos _).le)
  apply le_trans _ (trace_cost hl u.hJ)
  calc
    _ ≤ ∑ _ : V, exp (2*L)*(A+B) := by
      apply sum_le_sum
      intro i _
      rw [catalog_sum _ _ u.hinj]
      apply (sum_le_sum (fun f _ => hpiece (embed i) f)).trans
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact mul_le_mul_of_nonneg_right (card_directions hl) (add_nonneg hA hB)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact mul_le_mul_of_nonneg_right hv (mul_nonneg (exp_pos _).le (add_nonneg hA hB))

end ShiftGraph
