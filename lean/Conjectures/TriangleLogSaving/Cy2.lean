import Mathlib

namespace Conjectures.TriangleLogSaving.Cy2Aux

open MeasureTheory

private noncomputable def ee (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  simp only [ee, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_shift_step (G : ℝ → ℂ) (w : ℂ) (hw : ‖w‖ = 1) (s v h : ℝ) :
    ‖G (s + v) - G s‖ ≤
      ‖G (s + h + v) - G (s + h)‖ + ‖G (s + h) - w * G s‖ + ‖G (s + v + h) - w * G (s + v)‖ := by
  have h1 : w * (G (s + v) - G s) =
      (G (s + h + v) - G (s + h)) + (G (s + h) - w * G s) - (G (s + v + h) - w * G (s + v)) := by
    have hadd : s + h + v = s + v + h := by ring
    rw [hadd]
    ring
  have h2 : ‖G (s + v) - G s‖ = ‖w * (G (s + v) - G s)‖ := by
    rw [norm_mul, hw, one_mul]
  rw [h2, h1]
  calc
    ‖(G (s + h + v) - G (s + h)) + (G (s + h) - w * G s) - (G (s + v + h) - w * G (s + v))‖
        ≤ ‖(G (s + h + v) - G (s + h)) + (G (s + h) - w * G s)‖ +
            ‖G (s + v + h) - w * G (s + v)‖ := norm_sub_le _ _
    _ ≤ ‖G (s + h + v) - G (s + h)‖ + ‖G (s + h) - w * G s‖ +
          ‖G (s + v + h) - w * G (s + v)‖ := by
          gcongr
          exact norm_add_le _ _

private lemma norm_shift_step_back (G : ℝ → ℂ) (w : ℂ) (hw : ‖w‖ = 1) (s v h : ℝ) :
    ‖G (s + h + v) - G (s + h)‖ ≤
      ‖G (s + v) - G s‖ + ‖G (s + h) - w * G s‖ + ‖G (s + v + h) - w * G (s + v)‖ := by
  have h1 : G (s + h + v) - G (s + h) =
      w * (G (s + v) - G s) + (G (s + v + h) - w * G (s + v)) - (G (s + h) - w * G s) := by
    have hadd : s + h + v = s + v + h := by ring
    rw [hadd]
    ring
  rw [h1]
  calc
    ‖w * (G (s + v) - G s) + (G (s + v + h) - w * G (s + v)) - (G (s + h) - w * G s)‖
        ≤ ‖w * (G (s + v) - G s) + (G (s + v + h) - w * G (s + v))‖ +
            ‖G (s + h) - w * G s‖ := norm_sub_le _ _
    _ ≤ ‖w * (G (s + v) - G s)‖ + ‖G (s + v + h) - w * G (s + v)‖ +
          ‖G (s + h) - w * G s‖ := by
          gcongr
          exact norm_add_le _ _
    _ = ‖G (s + v) - G s‖ + ‖G (s + h) - w * G s‖ + ‖G (s + v + h) - w * G (s + v)‖ := by
          rw [norm_mul, hw, one_mul]
          ring

private lemma step_right_iter (G : ℝ → ℂ) (w : ℂ) (hw : ‖w‖ = 1) (v h : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      ‖G (t + v) - G t‖ ≤ ‖G (t + (k : ℝ) * h + v) - G (t + (k : ℝ) * h)‖ +
        ∑ j ∈ Finset.range k,
          (‖G (t + (j : ℝ) * h + h) - w * G (t + (j : ℝ) * h)‖ +
            ‖G (t + (j : ℝ) * h + v + h) - w * G (t + (j : ℝ) * h + v)‖) := by
  intro k
  induction k with
  | zero =>
    intro t
    simp
  | succ k ih =>
    intro t
    have hstep := norm_shift_step G w hw (t + (k : ℝ) * h) v h
    have hprev := ih t
    rw [Finset.sum_range_succ]
    have hcast : t + ((k + 1 : ℕ) : ℝ) * h = t + (k : ℝ) * h + h := by push_cast; ring
    rw [hcast]
    linarith

private lemma step_left_iter (G : ℝ → ℂ) (w : ℂ) (hw : ‖w‖ = 1) (v h : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      ‖G (t + v) - G t‖ ≤ ‖G (t - (k : ℝ) * h + v) - G (t - (k : ℝ) * h)‖ +
        ∑ j ∈ Finset.range k,
          (‖G (t - ((j + 1 : ℕ) : ℝ) * h + h) - w * G (t - ((j + 1 : ℕ) : ℝ) * h)‖ +
            ‖G (t - ((j + 1 : ℕ) : ℝ) * h + v + h) - w * G (t - ((j + 1 : ℕ) : ℝ) * h + v)‖) := by
  intro k
  induction k with
  | zero =>
    intro t
    simp
  | succ k ih =>
    intro t
    have hstep := norm_shift_step_back G w hw (t - ((k + 1 : ℕ) : ℝ) * h) v h
    have hshift : t - ((k + 1 : ℕ) : ℝ) * h + h = t - (k : ℝ) * h := by push_cast; ring
    have hprev := ih t
    rw [Finset.sum_range_succ]
    rw [hshift] at hstep ⊢
    linarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma sq_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma integrable_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_cons ha
    rw [h1]
    exact ha_int.add hs_int

private lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s f (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_cons ha
    rw [h1, integral_add ha_int hs_int, Finset.sum_cons, ih]
    intro i hi
    exact hf i (Finset.mem_cons_of_mem hi)

private lemma integral_Icc_shift_indicator_le {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (L h v c : ℝ) :
    let ind : ℝ → ℝ := (Set.Icc (0 : ℝ) (L - h)).indicator g
    (∫ t in Set.Icc (0 : ℝ) (L - v), ind (t + c)) ≤ ∫ u in Set.Icc (0 : ℝ) (L - h), g u := by
  intro ind
  have hind_int : Integrable ind volume := by
    have h1 : IntegrableOn g (Set.Icc (0 : ℝ) (L - h)) volume :=
      hg_cont.continuousOn.integrableOn_compact isCompact_Icc
    exact (integrable_indicator_iff measurableSet_Icc).mpr h1
  have hind_shift_int : Integrable (fun t => ind (t + c)) volume :=
    hind_int.comp_add_right c
  have hind_nonneg : ∀ t, 0 ≤ ind (t + c) := by
    intro t
    exact Set.indicator_nonneg (fun x _ => hg_nonneg x) (t + c)
  have hle_univ : (∫ t in Set.Icc (0 : ℝ) (L - v), ind (t + c)) ≤ ∫ t : ℝ, ind (t + c) := by
    exact setIntegral_le_integral hind_shift_int (Filter.Eventually.of_forall hind_nonneg)
  have htrans : (∫ t : ℝ, ind (t + c)) = ∫ u : ℝ, ind u :=
    MeasureTheory.integral_add_right_eq_self ind c
  have hind_eq : (∫ u : ℝ, ind u) = ∫ u in Set.Icc (0 : ℝ) (L - h), g u :=
    integral_indicator measurableSet_Icc
  linarith

end Conjectures.TriangleLogSaving.Cy2Aux

theorem Conjectures.TriangleLogSaving.Cy2 : (let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let L := Real.log (5/4:ℝ)
let E := fun (F : ℝ → ℂ) (h : ℝ) (z : ℂ) =>
 ∫ t in Set.Icc 0 (L-h), ‖F (t+h)-z*F t‖^2
∃ C : ℝ, 0 < C ∧
∀ F : ℝ → ℂ, Continuous F → (∀ t ∈ Set.Icc 0 L, ‖F t‖ = 1) →
∀ a h B σ : ℝ, 0 ≤ a → 0 < h → a+4*h ≤ L → 0 ≤ B →
 let G := fun t : ℝ => F t * e (-σ*t)
 (∀ x ∈ Set.Icc a (a+4*h), ∀ y ∈ Set.Icc a (a+4*h),
    ‖G x-G y‖ ≤ B*|x-y|) →
 ∀ z : ℂ, ‖z‖ = 1 → ∀ v ∈ Set.Icc (0:ℝ) h,
 E G v 1 ≤ C*(E F h z / h^2 + B^2*v^2)) := by
  dsimp only
  refine ⟨128, by norm_num, ?_⟩
  intro F hF_cont hF_norm a h B σ ha hh ha4h hB hG_lip z hz v hv
  set L : ℝ := Real.log (5 / 4 : ℝ)
  set G : ℝ → ℂ := fun t => F t * Conjectures.TriangleLogSaving.Cy2Aux.ee (-σ * t)
  have hG_lip' : ∀ x ∈ Set.Icc a (a + 4 * h), ∀ y ∈ Set.Icc a (a + 4 * h),
      ‖G x - G y‖ ≤ B * |x - y| := hG_lip
  set w : ℂ := z * Conjectures.TriangleLogSaving.Cy2Aux.ee (-σ * h)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_mul, hz, Conjectures.TriangleLogSaving.Cy2Aux.norm_ee, mul_one]
  have hGw_eq : ∀ r : ℝ, ‖G (r + h) - w * G r‖ = ‖F (r + h) - z * F r‖ := by
    intro r
    have hexp : Conjectures.TriangleLogSaving.Cy2Aux.ee (-σ * (r + h)) =
        Conjectures.TriangleLogSaving.Cy2Aux.ee (-σ * h) *
          Conjectures.TriangleLogSaving.Cy2Aux.ee (-σ * r) := by
      simp only [Conjectures.TriangleLogSaving.Cy2Aux.ee, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hfactor : G (r + h) - w * G r =
        (F (r + h) - z * F r) * Conjectures.TriangleLogSaving.Cy2Aux.ee (-σ * (r + h)) := by
      simp only [G, w, hexp]
      ring
    rw [hfactor, norm_mul, Conjectures.TriangleLogSaving.Cy2Aux.norm_ee, mul_one]
  have hL_le : L ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  have h4h_le : 4 * h ≤ L := by linarith
  have hLv_nonneg : 0 ≤ L - v := by linarith [hv.2]
  set K : ℕ := ⌊L / h⌋₊ + 1
  have hK_le : (K : ℝ) ≤ 2 * L / h := by
    have h1 : (⌊L / h⌋₊ : ℝ) ≤ L / h := Nat.floor_le (by positivity)
    have h2 : 1 ≤ L / h := by
      rw [le_div_iff₀ hh]
      linarith
    have h3 : 2 * L / h = 2 * (L / h) := by ring
    push_cast [K]
    linarith
  have hK_le_inv : (K : ℝ) ≤ 1 / h := by
    calc
      (K : ℝ) ≤ 2 * L / h := hK_le
      _ ≤ 2 * (1 / 4) / h := div_le_div_of_nonneg_right (by linarith) hh.le
      _ ≤ 1 / h := div_le_div_of_nonneg_right (by norm_num) hh.le
  set δ : ℝ → ℝ := (Set.Icc (0 : ℝ) (L - h)).indicator (fun r => ‖F (r + h) - z * F r‖)
  set δ2 : ℝ → ℝ := (Set.Icc (0 : ℝ) (L - h)).indicator (fun r => ‖F (r + h) - z * F r‖ ^ 2)
  have hδ_nonneg : ∀ r, 0 ≤ δ r := fun r => Set.indicator_nonneg (fun _ _ => norm_nonneg _) r
  have hδ_sq : ∀ r, (δ r) ^ 2 = δ2 r := by
    intro r
    by_cases hr : r ∈ Set.Icc (0 : ℝ) (L - h)
    · simp [δ, δ2, hr]
    · simp [δ, δ2, hr]
  have hpoint_norm : ∀ t ∈ Set.Icc (0 : ℝ) (L - v),
      ‖G (t + v) - G t‖ ≤ B * v +
        ∑ j ∈ Finset.range K,
          (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
            δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
    intro t ht
    have hsum_nonneg : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ j ∈ S, 0 ≤ f j) → 0 ≤ ∑ j ∈ S, f j :=
      fun S f hf => Finset.sum_nonneg hf
    by_cases ht_mid : a ≤ t ∧ t ≤ a + 3 * h
    · have hlip := hG_lip' (t + v) ⟨by linarith [ht_mid.1, hv.1], by linarith [ht_mid.2, hv.2]⟩
        t ⟨ht_mid.1, by linarith [ht_mid.2]⟩
      have hsub : |(t + v) - t| = v := by rw [add_sub_cancel_left, abs_of_nonneg hv.1]
      rw [hsub] at hlip
      have h0 : 0 ≤ ∑ j ∈ Finset.range K,
          (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
            δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) :=
        Finset.sum_nonneg (fun j _ => by
          linarith [hδ_nonneg (t + (j : ℝ) * h), hδ_nonneg (t + v + (j : ℝ) * h),
            hδ_nonneg (t - ((j + 1 : ℕ) : ℝ) * h), hδ_nonneg (t + v - ((j + 1 : ℕ) : ℝ) * h)])
      linarith
    · by_cases ht_lt : t < a
      · set k : ℕ := ⌊(a - t) / h⌋₊ + 1
        have hk_le_K : k ≤ K := by
          apply Nat.add_le_add_right
          apply Nat.floor_mono
          exact div_le_div_of_nonneg_right (by linarith [ht.1]) hh.le
        have htk_ge : a ≤ t + (k : ℝ) * h := by
          have h1 : (a - t) / h < (k : ℝ) := by
            push_cast [k]
            exact Nat.lt_floor_add_one _
          have h2 : a - t < (k : ℝ) * h := (div_lt_iff₀ hh).mp h1
          linarith
        have htk_le : t + (k : ℝ) * h ≤ a + h := by
          have h1 : (⌊(a - t) / h⌋₊ : ℝ) ≤ (a - t) / h := Nat.floor_le (by
            exact div_nonneg (by linarith) hh.le)
          have h2 : (⌊(a - t) / h⌋₊ : ℝ) * h ≤ a - t := (le_div_iff₀ hh).mp h1
          push_cast [k]
          linarith
        have hiter := Conjectures.TriangleLogSaving.Cy2Aux.step_right_iter G w hw_norm v h k t
        have hlip := hG_lip' (t + (k : ℝ) * h + v)
          ⟨by linarith [hv.1], by linarith [hv.2]⟩
          (t + (k : ℝ) * h) ⟨htk_ge, by linarith⟩
        have hsub : |(t + (k : ℝ) * h + v) - (t + (k : ℝ) * h)| = v := by
          rw [add_sub_cancel_left, abs_of_nonneg hv.1]
        rw [hsub] at hlip
        have hsum_k : (∑ j ∈ Finset.range k,
            (‖G (t + (j : ℝ) * h + h) - w * G (t + (j : ℝ) * h)‖ +
              ‖G (t + (j : ℝ) * h + v + h) - w * G (t + (j : ℝ) * h + v)‖)) ≤
            ∑ j ∈ Finset.range K,
              (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
                δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
          calc
            (∑ j ∈ Finset.range k,
                (‖G (t + (j : ℝ) * h + h) - w * G (t + (j : ℝ) * h)‖ +
                  ‖G (t + (j : ℝ) * h + v + h) - w * G (t + (j : ℝ) * h + v)‖))
                = ∑ j ∈ Finset.range k, (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h)) := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  rw [Finset.mem_range] at hj
                  have hj_le : (j + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
                  have hr1 : t + (j : ℝ) * h ∈ Set.Icc (0 : ℝ) (L - h) := by
                    refine ⟨by nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) j], ?_⟩
                    nlinarith [htk_le]
                  have hr2 : t + v + (j : ℝ) * h ∈ Set.Icc (0 : ℝ) (L - h) := by
                    refine ⟨by nlinarith [ht.1, hv.1, Nat.cast_nonneg (α := ℝ) j], ?_⟩
                    nlinarith [htk_le, hv.2]
                  rw [hGw_eq, hGw_eq]
                  have hcomm : t + (j : ℝ) * h + v = t + v + (j : ℝ) * h := by ring
                  rw [hcomm]
                  simp [δ, hr1, hr2]
            _ ≤ ∑ j ∈ Finset.range k,
                  (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
                    δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
                  refine Finset.sum_le_sum ?_
                  intro j _
                  linarith [hδ_nonneg (t - ((j + 1 : ℕ) : ℝ) * h),
                    hδ_nonneg (t + v - ((j + 1 : ℕ) : ℝ) * h)]
            _ ≤ ∑ j ∈ Finset.range K,
                  (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
                    δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le_K) ?_
                  intro j _ _
                  linarith [hδ_nonneg (t + (j : ℝ) * h), hδ_nonneg (t + v + (j : ℝ) * h),
                    hδ_nonneg (t - ((j + 1 : ℕ) : ℝ) * h), hδ_nonneg (t + v - ((j + 1 : ℕ) : ℝ) * h)]
        linarith
      · have ht_gt : a + 3 * h < t := by
          by_contra hle
          exact ht_mid ⟨by linarith, by linarith⟩
        set k : ℕ := ⌊(t - (a + 3 * h)) / h⌋₊ + 1
        have hk_le_K : k ≤ K := by
          apply Nat.add_le_add_right
          apply Nat.floor_mono
          exact div_le_div_of_nonneg_right (by linarith [ht.2, hv.1]) hh.le
        have htk_le : t - (k : ℝ) * h ≤ a + 3 * h := by
          have h1 : (t - (a + 3 * h)) / h < (k : ℝ) := by
            push_cast [k]
            exact Nat.lt_floor_add_one _
          have h2 : t - (a + 3 * h) < (k : ℝ) * h := (div_lt_iff₀ hh).mp h1
          linarith
        have htk_ge : a + 2 * h ≤ t - (k : ℝ) * h := by
          have h1 : (⌊(t - (a + 3 * h)) / h⌋₊ : ℝ) ≤ (t - (a + 3 * h)) / h :=
            Nat.floor_le (div_nonneg (by linarith) hh.le)
          have h2 : (⌊(t - (a + 3 * h)) / h⌋₊ : ℝ) * h ≤ t - (a + 3 * h) :=
            (le_div_iff₀ hh).mp h1
          push_cast [k]
          linarith
        have hiter := Conjectures.TriangleLogSaving.Cy2Aux.step_left_iter G w hw_norm v h k t
        have hlip := hG_lip' (t - (k : ℝ) * h + v)
          ⟨by linarith [hv.1], by linarith [hv.2]⟩
          (t - (k : ℝ) * h) ⟨by linarith, by linarith⟩
        have hsub : |(t - (k : ℝ) * h + v) - (t - (k : ℝ) * h)| = v := by
          rw [add_sub_cancel_left, abs_of_nonneg hv.1]
        rw [hsub] at hlip
        have hsum_k : (∑ j ∈ Finset.range k,
            (‖G (t - ((j + 1 : ℕ) : ℝ) * h + h) - w * G (t - ((j + 1 : ℕ) : ℝ) * h)‖ +
              ‖G (t - ((j + 1 : ℕ) : ℝ) * h + v + h) -
                w * G (t - ((j + 1 : ℕ) : ℝ) * h + v)‖)) ≤
            ∑ j ∈ Finset.range K,
              (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
                δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
          calc
            (∑ j ∈ Finset.range k,
                (‖G (t - ((j + 1 : ℕ) : ℝ) * h + h) - w * G (t - ((j + 1 : ℕ) : ℝ) * h)‖ +
                  ‖G (t - ((j + 1 : ℕ) : ℝ) * h + v + h) -
                    w * G (t - ((j + 1 : ℕ) : ℝ) * h + v)‖))
                = ∑ j ∈ Finset.range k,
                    (δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  rw [Finset.mem_range] at hj
                  have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
                  have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
                    have : 1 ≤ j + 1 := Nat.succ_pos j
                    exact_mod_cast this
                  have hr1 : t - ((j + 1 : ℕ) : ℝ) * h ∈ Set.Icc (0 : ℝ) (L - h) := by
                    refine ⟨by nlinarith [htk_ge, ha, hh], by nlinarith [ht.2, hv.1, hh]⟩
                  have hr2 : t + v - ((j + 1 : ℕ) : ℝ) * h ∈ Set.Icc (0 : ℝ) (L - h) := by
                    refine ⟨by nlinarith [htk_ge, ha, hh, hv.1], by nlinarith [ht.2, hh]⟩
                  rw [hGw_eq, hGw_eq]
                  have hcomm : t - ((j + 1 : ℕ) : ℝ) * h + v = t + v - ((j + 1 : ℕ) : ℝ) * h := by
                    ring
                  rw [hcomm]
                  simp only [δ, Set.indicator_of_mem hr1, Set.indicator_of_mem hr2]
            _ ≤ ∑ j ∈ Finset.range k,
                  (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
                    δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
                  refine Finset.sum_le_sum ?_
                  intro j _
                  linarith [hδ_nonneg (t + (j : ℝ) * h), hδ_nonneg (t + v + (j : ℝ) * h)]
            _ ≤ ∑ j ∈ Finset.range K,
                  (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
                    δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le_K) ?_
                  intro j _ _
                  linarith [hδ_nonneg (t + (j : ℝ) * h), hδ_nonneg (t + v + (j : ℝ) * h),
                    hδ_nonneg (t - ((j + 1 : ℕ) : ℝ) * h), hδ_nonneg (t + v - ((j + 1 : ℕ) : ℝ) * h)]
        linarith
  have hpoint_sq : ∀ t ∈ Set.Icc (0 : ℝ) (L - v),
      ‖G (t + v) - G t‖ ^ 2 ≤ 2 * (B ^ 2 * v ^ 2) +
        8 * (K : ℝ) * ∑ j ∈ Finset.range K,
          (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
            δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
    intro t ht
    set S : ℝ := ∑ j ∈ Finset.range K,
      (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
        δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h))
    have h1 : ‖G (t + v) - G t‖ ≤ B * v + S := hpoint_norm t ht
    have h2 : ‖G (t + v) - G t‖ ^ 2 ≤ (B * v + S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (B * v + S) ^ 2 ≤ 2 * (B * v) ^ 2 + 2 * S ^ 2 := by
      nlinarith [sq_nonneg (B * v - S)]
    have h4 : S ^ 2 ≤ (K : ℝ) * ∑ j ∈ Finset.range K,
        (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
          δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) ^ 2 := by
      have hcs := Conjectures.TriangleLogSaving.Cy2Aux.sq_sum_le_card_mul_sum_sq
        (Finset.range K) (fun j => δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
          δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h))
      simpa [S] using hcs
    have h5 : (∑ j ∈ Finset.range K,
        (δ (t + (j : ℝ) * h) + δ (t + v + (j : ℝ) * h) +
          δ (t - ((j + 1 : ℕ) : ℝ) * h) + δ (t + v - ((j + 1 : ℕ) : ℝ) * h)) ^ 2) ≤
        4 * ∑ j ∈ Finset.range K,
          (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
            δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j _
      have hq := Conjectures.TriangleLogSaving.Cy2Aux.sq_four_le
        (δ (t + (j : ℝ) * h)) (δ (t + v + (j : ℝ) * h))
        (δ (t - ((j + 1 : ℕ) : ℝ) * h)) (δ (t + v - ((j + 1 : ℕ) : ℝ) * h))
      simpa only [hδ_sq] using hq
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h6 : 2 * S ^ 2 ≤ 8 * (K : ℝ) * ∑ j ∈ Finset.range K,
        (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
          δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
      nlinarith
    have hBv : 2 * (B * v) ^ 2 = 2 * (B ^ 2 * v ^ 2) := by ring
    linarith
  have hg_cont : Continuous (fun r : ℝ => ‖F (r + h) - z * F r‖ ^ 2) := by
    have h1 : Continuous (fun r : ℝ => F (r + h)) :=
      hF_cont.comp (continuous_id.add continuous_const)
    exact ((h1.sub (continuous_const.mul hF_cont)).norm).pow 2
  have hG_cont : Continuous G := by
    have hee_cont : Continuous (fun t : ℝ => Conjectures.TriangleLogSaving.Cy2Aux.ee (-σ * t)) := by
      change Continuous (fun t : ℝ => Complex.exp (Complex.I * ((-σ * t : ℝ) : ℂ)))
      fun_prop
    exact hF_cont.mul hee_cont
  have hlhs_int : MeasureTheory.IntegrableOn (fun t : ℝ => ‖G (t + v) - G t‖ ^ 2)
      (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
    have hc : Continuous (fun t : ℝ => ‖G (t + v) - G t‖ ^ 2) :=
      (((hG_cont.comp (continuous_id.add continuous_const)).sub hG_cont).norm).pow 2
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hδ2_shift_int : ∀ c : ℝ, MeasureTheory.IntegrableOn (fun t : ℝ => δ2 (t + c))
      (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
    intro c
    have h1 : MeasureTheory.Integrable δ2 MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)
    exact (h1.comp_add_right c).integrableOn
  have hterm_int : ∀ j ∈ Finset.range K, MeasureTheory.IntegrableOn
      (fun t : ℝ => δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
        δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))
      (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
    intro j _
    have h1 := hδ2_shift_int ((j : ℝ) * h)
    have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => δ2 (t + v + (j : ℝ) * h))
        (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
      simpa [add_assoc] using hδ2_shift_int (v + (j : ℝ) * h)
    have h3 : MeasureTheory.IntegrableOn (fun t : ℝ => δ2 (t - ((j + 1 : ℕ) : ℝ) * h))
        (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
      simpa [sub_eq_add_neg] using hδ2_shift_int (-(((j + 1 : ℕ) : ℝ) * h))
    have h4 : MeasureTheory.IntegrableOn (fun t : ℝ => δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))
        (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
      have heq : (fun t : ℝ => δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) =
          (fun t : ℝ => δ2 (t + (v - ((j + 1 : ℕ) : ℝ) * h))) := by
        funext t; congr 1; ring
      rw [heq]
      exact hδ2_shift_int (v - ((j + 1 : ℕ) : ℝ) * h)
    exact ((h1.add h2).add h3).add h4
  have hrhs_sum_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => ∑ j ∈ Finset.range K,
        (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
          δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)))
      (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume :=
    Conjectures.TriangleLogSaving.Cy2Aux.integrable_finset_sum_real (Finset.range K) _ hterm_int
  have hrhs_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => 2 * (B ^ 2 * v ^ 2) + 8 * (K : ℝ) * ∑ j ∈ Finset.range K,
        (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
          δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)))
      (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume :=
    (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hrhs_sum_int.const_mul _)
  have hint_mono : (∫ t in Set.Icc (0 : ℝ) (L - v), ‖G (t + v) - G t‖ ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) (L - v),
        (2 * (B ^ 2 * v ^ 2) + 8 * (K : ℝ) * ∑ j ∈ Finset.range K,
          (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
            δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))) := by
    exact MeasureTheory.setIntegral_mono_on hlhs_int hrhs_int measurableSet_Icc hpoint_sq
  have hterm_bound : ∀ j ∈ Finset.range K,
      (∫ t in Set.Icc (0 : ℝ) (L - v),
        (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
          δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))) ≤
      4 * ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2 := by
    intro j _
    have h1 := hδ2_shift_int ((j : ℝ) * h)
    have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => δ2 (t + v + (j : ℝ) * h))
        (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
      simpa [add_assoc] using hδ2_shift_int (v + (j : ℝ) * h)
    have h3 : MeasureTheory.IntegrableOn (fun t : ℝ => δ2 (t - ((j + 1 : ℕ) : ℝ) * h))
        (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
      simpa [sub_eq_add_neg] using hδ2_shift_int (-(((j + 1 : ℕ) : ℝ) * h))
    have h4 : MeasureTheory.IntegrableOn (fun t : ℝ => δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))
        (Set.Icc (0 : ℝ) (L - v)) MeasureTheory.volume := by
      have heq : (fun t : ℝ => δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) =
          (fun t : ℝ => δ2 (t + (v - ((j + 1 : ℕ) : ℝ) * h))) := by
        funext t; congr 1; ring
      rw [heq]
      exact hδ2_shift_int (v - ((j + 1 : ℕ) : ℝ) * h)
    have hsplit4 : (∫ t in Set.Icc (0 : ℝ) (L - v),
        (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
          δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))) =
        (∫ t in Set.Icc (0 : ℝ) (L - v), δ2 (t + (j : ℝ) * h)) +
        (∫ t in Set.Icc (0 : ℝ) (L - v), δ2 (t + v + (j : ℝ) * h)) +
        (∫ t in Set.Icc (0 : ℝ) (L - v), δ2 (t - ((j + 1 : ℕ) : ℝ) * h)) +
        (∫ t in Set.Icc (0 : ℝ) (L - v), δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) := by
      have ha1 := MeasureTheory.integral_add
        (f := fun t => δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) + δ2 (t - ((j + 1 : ℕ) : ℝ) * h))
        (g := fun t => δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) ((h1.add h2).add h3) h4
      have ha2 := MeasureTheory.integral_add
        (f := fun t => δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h))
        (g := fun t => δ2 (t - ((j + 1 : ℕ) : ℝ) * h)) (h1.add h2) h3
      have ha3 := MeasureTheory.integral_add
        (f := fun t => δ2 (t + (j : ℝ) * h))
        (g := fun t => δ2 (t + v + (j : ℝ) * h)) h1 h2
      linarith
    rw [hsplit4]
    have hb1 := Conjectures.TriangleLogSaving.Cy2Aux.integral_Icc_shift_indicator_le
      hg_cont (fun _ => sq_nonneg _) L h v ((j : ℝ) * h)
    have hb2 : (∫ t in Set.Icc (0 : ℝ) (L - v), δ2 (t + v + (j : ℝ) * h)) ≤
        ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2 := by
      have heq : (fun t : ℝ => δ2 (t + v + (j : ℝ) * h)) =
          (fun t : ℝ => δ2 (t + (v + (j : ℝ) * h))) := by funext t; congr 1; ring
      rw [heq]
      exact Conjectures.TriangleLogSaving.Cy2Aux.integral_Icc_shift_indicator_le
        hg_cont (fun _ => sq_nonneg _) L h v (v + (j : ℝ) * h)
    have hb3 : (∫ t in Set.Icc (0 : ℝ) (L - v), δ2 (t - ((j + 1 : ℕ) : ℝ) * h)) ≤
        ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2 := by
      have heq : (fun t : ℝ => δ2 (t - ((j + 1 : ℕ) : ℝ) * h)) =
          (fun t : ℝ => δ2 (t + -(((j + 1 : ℕ) : ℝ) * h))) := by funext t; congr 1
      rw [heq]
      exact Conjectures.TriangleLogSaving.Cy2Aux.integral_Icc_shift_indicator_le
        hg_cont (fun _ => sq_nonneg _) L h v (-(((j + 1 : ℕ) : ℝ) * h))
    have hb4 : (∫ t in Set.Icc (0 : ℝ) (L - v), δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) ≤
        ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2 := by
      have heq : (fun t : ℝ => δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)) =
          (fun t : ℝ => δ2 (t + (v - ((j + 1 : ℕ) : ℝ) * h))) := by funext t; congr 1; ring
      rw [heq]
      exact Conjectures.TriangleLogSaving.Cy2Aux.integral_Icc_shift_indicator_le
        hg_cont (fun _ => sq_nonneg _) L h v (v - ((j + 1 : ℕ) : ℝ) * h)
    linarith
  have hrhs_eval : (∫ t in Set.Icc (0 : ℝ) (L - v),
      (2 * (B ^ 2 * v ^ 2) + 8 * (K : ℝ) * ∑ j ∈ Finset.range K,
        (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
          δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)))) ≤
      2 * (L - v) * (B ^ 2 * v ^ 2) +
        32 * (K : ℝ) ^ 2 * (∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) := by
    rw [MeasureTheory.integral_add
      (f := fun _ : ℝ => (2 * (B ^ 2 * v ^ 2) : ℝ))
      (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hrhs_sum_int.const_mul _),
      MeasureTheory.integral_const_mul (8 * (K : ℝ)),
      Conjectures.TriangleLogSaving.Cy2Aux.integral_finset_sum_real (Finset.range K) _ hterm_int]
    have hconst : (∫ _ in Set.Icc (0 : ℝ) (L - v), (2 * (B ^ 2 * v ^ 2) : ℝ)) =
        (L - v) * (2 * (B ^ 2 * v ^ 2)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hLv_nonneg,
        sub_zero]
    rw [hconst]
    have hsum_le : (∑ j ∈ Finset.range K,
        ∫ t in Set.Icc (0 : ℝ) (L - v),
          (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
            δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))) ≤
        (K : ℝ) * (4 * ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) := by
      calc
        (∑ j ∈ Finset.range K,
            ∫ t in Set.Icc (0 : ℝ) (L - v),
              (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
                δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h)))
            ≤ ∑ _ ∈ Finset.range K,
                (4 * ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) :=
              Finset.sum_le_sum hterm_bound
        _ = (K : ℝ) * (4 * ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) := by
              simp [Finset.sum_const]
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hmul : 8 * (K : ℝ) * (∑ j ∈ Finset.range K,
        ∫ t in Set.Icc (0 : ℝ) (L - v),
          (δ2 (t + (j : ℝ) * h) + δ2 (t + v + (j : ℝ) * h) +
            δ2 (t - ((j + 1 : ℕ) : ℝ) * h) + δ2 (t + v - ((j + 1 : ℕ) : ℝ) * h))) ≤
        8 * (K : ℝ) * ((K : ℝ) * (4 * ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    linarith
  have hE_nonneg : 0 ≤ ∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2 :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hK2_le : (K : ℝ) ^ 2 ≤ 1 / h ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le_inv 2
    simpa [one_div, inv_pow] using h1
  have hfinal : 2 * (L - v) * (B ^ 2 * v ^ 2) +
      32 * (K : ℝ) ^ 2 * (∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) ≤
      128 * ((∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) / h ^ 2 + B ^ 2 * v ^ 2) := by
    have h1 : 2 * (L - v) * (B ^ 2 * v ^ 2) ≤ 2 * (B ^ 2 * v ^ 2) := by
      have hLv_le : L - v ≤ 1 := by linarith [hv.1]
      have hBv_nonneg : 0 ≤ B ^ 2 * v ^ 2 := by positivity
      nlinarith
    have h2 : 32 * (K : ℝ) ^ 2 * (∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) ≤
        32 * (1 / h ^ 2) * (∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2_le (by norm_num)) hE_nonneg
    have h3 : 32 * (1 / h ^ 2) * (∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) =
        32 * ((∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) / h ^ 2) := by ring
    have h4 : 0 ≤ (∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) / h ^ 2 := by
      exact div_nonneg hE_nonneg (sq_nonneg h)
    have h5 : 0 ≤ B ^ 2 * v ^ 2 := by positivity
    linarith
  have hgoal_eq : (∫ t in Set.Icc (0 : ℝ) (L - v), ‖G (t + v) - 1 * G t‖ ^ 2) =
      ∫ t in Set.Icc (0 : ℝ) (L - v), ‖G (t + v) - G t‖ ^ 2 := by
    simp only [one_mul]
  change (∫ t in Set.Icc (0 : ℝ) (L - v), ‖G (t + v) - 1 * G t‖ ^ 2) ≤
    128 * ((∫ u in Set.Icc (0 : ℝ) (L - h), ‖F (u + h) - z * F u‖ ^ 2) / h ^ 2 + B ^ 2 * v ^ 2)
  rw [hgoal_eq]
  exact le_trans hint_mono (le_trans hrhs_eval hfinal)
