import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.LossMoments
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.UnitsMass

/-! Restricting the ordinary and two-variable loss moments to unit classes. -/

namespace PreGcd
open Filter Finset

private theorem weighted_bound {ι : Type} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {Y A : ℝ} (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (h0 : (∑ i ∈ s, 1 / w i) ≤ A^2 * Y)
    (h2 : (∑ i ∈ s, (f i)^2 / w i) ≤ Y) :
    (∑ i ∈ s, f i / w i) ≤ A*Y := by
  let g : ι → ℝ := fun i => Real.sqrt (1 / w i)
  have hg (i : ι) : (g i)^2 = 1 / w i := Real.sq_sqrt (div_nonneg zero_le_one (hw i))
  have hi (i : ι) : g i * (g i * f i) = f i / w i := by
    rw [← mul_assoc, ← sq, hg]
    ring
  have hj (i : ι) : (g i * f i)^2 = (f i)^2 / w i := by
    rw [mul_pow, hg]
    ring
  have h := sum_mul_sq_le_sq_mul_sq s g (fun i => g i * f i)
  simp only [hi, hj, hg] at h
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA hY)).mp ?_)
  rw [sq_abs]
  exact h.trans ((mul_le_mul h0 h2
    (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i))
    (by positivity)).trans_eq (by ring))

private theorem product_fourth {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a*b*c)^4 ≤ a^12 + b^12 + c^12 := by
  let m := max (max a b) c
  have hm : 0 ≤ m := hc.trans (le_max_right _ _)
  calc
    _ ≤ (m*m*m)^4 := by
      have h1 : a ≤ m := le_max_of_le_left (le_max_left _ _)
      have h2 : b ≤ m := le_max_of_le_left (le_max_right _ _)
      have h3 : c ≤ m := le_max_right _ _
      gcongr
    _ = m^12 := by ring
    _ ≤ _ := by
      unfold m
      have h1 : 0 ≤ a^12 := by positivity
      have h2 : 0 ≤ b^12 := by positivity
      have h3 : 0 ≤ c^12 := by positivity
      rcases max_choice (max a b) c with h|h
      · rw [h]
        rcases max_choice a b with h'|h' <;> rw [h'] <;> linarith
      · rw [h]
        linarith

private theorem sum_reflected (f : ℕ → ℝ) (v : ℕ) :
    (∑ u ∈ Icc 1 (v-1), f (v-u)) = ∑ u ∈ Icc 1 (v-1), f u := by
  apply sum_bij (fun u _ => v-u)
  · simp only [mem_Icc]
    omega
  · simp only [mem_Icc]
    omega
  · intro t ht
    simp only [mem_Icc] at ht
    exact ⟨v-t, mem_Icc.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem loss_product_fourth (u v : ℕ) :
    (loss (u*v*(v-u))^2)^2 ≤ loss u ^ 12 + loss v ^ 12 + loss (v-u) ^ 12 := by
  rw [← pow_mul, show 2*2 = 4 by rfl]
  refine le_trans ?_ (product_fourth (loss_nonneg u) (loss_nonneg v) (loss_nonneg (v-u)))
  exact pow_le_pow_left₀ (loss_nonneg _)
    ((loss_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (loss_mul_le u v) (loss_nonneg _))) _

private theorem pair_row {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ X : ℕ, (∑ n ∈ Icc 1 X, loss n ^ 12) ≤ C * X)
    (W v : ℕ) (hv : 1 ≤ v) :
    (∑ u ∈ unitsTo W (v-1), (loss (u*v*(v-u))^2)^2 / (v:ℝ)^2) ≤
      (2*C + loss v ^ 12) / v := by
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast hv
  have hvc : ((v-1:ℕ):ℝ) ≤ v := by exact_mod_cast Nat.sub_le v 1
  have ht : (∑ n ∈ Icc 1 (v-1), loss n ^ 12) ≤ C * v :=
    (hm _).trans (mul_le_mul_of_nonneg_left hvc hC)
  rw [← sum_div]
  calc
    _ ≤ (∑ u ∈ Icc 1 (v-1), (loss (u*v*(v-u))^2)^2) / (v:ℝ)^2 :=
      div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (by intros; positivity)) (sq_nonneg _)
    _ ≤ (∑ u ∈ Icc 1 (v-1),
      (loss u ^ 12 + loss v ^ 12 + loss (v-u) ^ 12)) / (v:ℝ)^2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun _ _ => loss_product_fourth _ _) (sq_nonneg _)
    _ ≤ (C*v + (v:ℝ)*loss v^12 + C*v) / (v:ℝ)^2 := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel, sum_reflected (fun w => loss w ^ 12) v]
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add ht (mul_le_mul_of_nonneg_right hvc (by positivity))) ht)
        (sq_nonneg _)
    _ = _ := by field_simp; ring

private theorem mass_sum {C : ℝ} (hm : ∀ X : ℕ, (∑ n ∈ Icc 1 X, loss n ^ 12) ≤ C * X)
    (X : ℕ) :
    (∑ n ∈ Icc 1 X, (2*C + loss n ^ 12)) ≤ 3*C*X := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  linarith only [hm X]

private theorem mass_restrict {C : ℝ} (hC : 0 ≤ C) (W X : ℕ) :
    (∑ n ∈ unitsTo W X.sqrt, (2*C + loss n ^ 12) / n) ≤
      ∑ n ∈ Icc 1 X, (2*C + loss n ^ 12) / n := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact (filter_subset _ _).trans (Icc_subset_Icc le_rfl (Nat.sqrt_le_self X))
  · intros
    positivity

private theorem mass_single {C Y : ℝ} (hC : 0 ≤ C) (hY : 0 ≤ Y) (W X : ℕ)
    (h0 : (∑ d ∈ unitsTo W X.sqrt, 1 / (d:ℝ)) ≤ density W * Y)
    (h2 : (∑ d ∈ unitsTo W X.sqrt, (2*C + loss d ^ 12) / d) ≤ Y) :
    (∑ d ∈ unitsTo W X.sqrt, loss d / d) ≤ Real.sqrt (density W) * Y := by
  have hδ : 0 ≤ density W := by unfold density; positivity
  refine weighted_bound _ (fun d : ℕ => (d:ℝ)) loss (by intros; positivity)
    hY (Real.sqrt_nonneg _) ?_ ?_
  · rwa [Real.sq_sqrt hδ]
  · refine (sum_le_sum fun d _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans h2
    exact (pow_le_pow_right₀ (loss_one_le d) (by decide : 2 ≤ 12)).trans
      (le_add_of_nonneg_left (by positivity))

private theorem mass_double {C Y : ℝ} (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hm : ∀ X : ℕ, (∑ n ∈ Icc 1 X, loss n ^ 12) ≤ C * X) (W X : ℕ)
    (h0 : (∑ v ∈ unitsTo W X.sqrt, ∑ _u ∈ unitsTo W (v-1), 1 / (v:ℝ)^2)
      ≤ density W ^ 2 * Y)
    (h4 : (∑ d ∈ unitsTo W X.sqrt, (2*C + loss d ^ 12) / d) ≤ Y) :
    (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        loss (u*v*(v-u)) / (v:ℝ)^2) ≤ Real.sqrt (density W) * (density W * Y) := by
  let s : Finset (Σ _v : ℕ, ℕ) := (unitsTo W X.sqrt).sigma (fun v => unitsTo W (v-1))
  let w : (Σ _v : ℕ, ℕ) → ℝ := fun t => (t.1:ℝ)^2
  let f : (Σ _v : ℕ, ℕ) → ℝ := fun t => loss (t.2*t.1*(t.1-t.2))
  have hδ : 0 ≤ density W := by unfold density; positivity
  have hw (i) : 0 ≤ w i := sq_nonneg _
  have hu : (∑ i ∈ s, 1 / w i) ≤ density W ^ 2 * Y := by
    simpa only [s, w, sum_sigma] using h0
  have hu' : (∑ i ∈ s, 1 / w i) ≤ Real.sqrt (density W)^2 * (density W*Y) := by
    rw [Real.sq_sqrt hδ, ← mul_assoc, ← sq]
    exact hu
  have hv : (∑ i ∈ s, (f i ^ 2)^2 / w i) ≤ Y := by
    simp only [s, w, f, sum_sigma]
    exact le_trans (sum_le_sum fun v hv => pair_row hC hm W v
      (mem_Icc.mp (mem_filter.mp hv).1).1) h4
  have h2 := weighted_bound s w (fun i => f i ^ 2) hw hY hδ hu hv
  simpa only [s, w, f, sum_sigma] using
    weighted_bound s w f hw (mul_nonneg hδ hY) (Real.sqrt_nonneg _) hu' h2

theorem mass_bounds : ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ, Suitable W →
    ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ unitsTo W X.sqrt, loss d / d) ≤
        C * Real.sqrt (density W) * Real.log X ∧
      (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        loss (u*v*(v-u)) / (v:ℝ)^2) ≤
        C * density W * Real.sqrt (density W) * Real.log X := by
  obtain ⟨C, hC, hm⟩ := loss_moment 12
  let K := 4 + 6*C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro W hW
  have hδ : 0 ≤ density W := by unfold density; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [units_mass W hW, hlog.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X hmass hl hX
  have hl' := zero_lt_one.trans_le hl
  have hm' : (∑ d ∈ unitsTo W X.sqrt, (2*C + loss d ^ 12) / d) ≤ K * Real.log X := by
    calc
      _ ≤ 3*C * (1 + Real.log X) :=
        (mass_restrict hC.le W X).trans (recip_of_sum (f := fun n => 2*C + loss n ^ 12)
          (by positivity) (fun n _ => mass_sum hm n) hX)
      _ ≤ 3*C * (Real.log X + Real.log X) := by gcongr
      _ = 6*C * Real.log X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hl'.le
  constructor
  · have h0 : (∑ d ∈ unitsTo W X.sqrt, 1 / (d:ℝ)) ≤ density W * (K * Real.log X) := by
      refine hmass.1.trans ?_
      rw [mul_comm 2, mul_assoc]
      have h2 : (2:ℝ) ≤ K := by unfold K; linarith
      gcongr
    exact (mass_single hC.le (by positivity) W X h0 hm').trans_eq (by ring)
  · have h0 : (∑ v ∈ unitsTo W X.sqrt, ∑ _u ∈ unitsTo W (v-1), 1 / (v:ℝ)^2) ≤
        density W ^ 2 * (K * Real.log X) := by
      refine hmass.2.trans ?_
      rw [mul_comm 4, mul_assoc]
      have h4 : (4:ℝ) ≤ K := le_add_of_nonneg_right (by positivity)
      gcongr
    exact (mass_double hC.le (by positivity) hm W X h0 hm').trans_eq (by ring)

end PreGcd
