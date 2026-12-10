import Conjectures.Goldbach.KcTargetThm12Existence.PerronBoxCount
import Conjectures.Goldbach.KcTargetThm12Existence.KcTargetCor28BilinearPerron

/- The integral interchange and main term are adapted from KcCor28.block_perron
(Reduction.lean, Apache-2.0). The error separates near from far products. -/

namespace KcSieveInterior

open Complex MeasureTheory Set Finset KcCor28

private theorem cont_cpow_nat (y : ℕ) (hy : 1 ≤ y) : Continuous (fun t : ℝ => (y : ℂ) ^ (I * (t : ℂ))) := by
  apply Continuous.const_cpow (by fun_prop)
  left; exact_mod_cast (show y ≠ 0 by omega)

private theorem natCast_half_ne {y u : ℕ} : ((y : ℝ)) ≠ (u : ℝ) - 1 / 2 := by
  intro h
  have h2 : (2 * y + 1 : ℝ) = 2 * u := by linarith
  have h3 : (2 * y + 1 : ℕ) = 2 * u := by exact_mod_cast h2
  omega

private theorem inverse_perron_bound {z a T δ X : ℝ} (hz : 0 < z) (ha : 0 < a)
    (hT : 0 < T) (hδ : 0 < δ) (hzX : z ≤ X) (haX : a ≤ X) (hd : δ ≤ |z - a|) :
    1 / (Real.pi * T * |Real.log (z / a)|) ≤ X / (T * δ) := by
  have hX : 0 < X := hz.trans_le hzX
  have hlog := abs_log_lower_of_distance hz ha hzX haX hδ.le hd
  have hden : T * (δ / X) ≤ Real.pi * T * |Real.log (z / a)| := by
    calc
      T * (δ / X) ≤ T * |Real.log (z / a)| := mul_le_mul_of_nonneg_left hlog hT.le
      _ = 1 * T * |Real.log (z / a)| := by ring
      _ ≤ _ := by gcongr; linarith [Real.pi_gt_three]
  calc
    _ ≤ 1 / (T * (δ / X)) := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    _ = _ := by field_simp

/-- A Perron truncation bound for subboxes of a dyadic rectangle. The error
counts products close to a boundary separately, so `T` can be a power of `log N`. -/
theorem block_perron_refined {N M R Δ u v : ℕ} (hN : 1 ≤ N) (hM : 0 < M) (hR : 0 < R)
    (hMR : M * R ≤ N) (hΔ : 1 ≤ Δ) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ N)
    (s r : Finset ℕ) (hsSub : s ⊆ Finset.Ioc M (2 * M)) (hrSub : r ⊆ Finset.Ioc R (2 * R))
    (f : ℕ → ℕ → ℂ) (T : ℝ) (hT : 1 ≤ T) (B W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ t : ℝ, |t| ≤ T → ‖∑ m ∈ s, ∑ n ∈ r,
      f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤ B)
    (hD : ∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ W) :
    let K₀ := Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) + 2 * Real.log T + 2
    ‖∑ m ∈ s, ∑ n ∈ r, (if u ≤ m * n ∧ m * n ≤ v then f m n else 0)‖ ≤
      K₀ * B + W * ((K₀ + 1) * (4 * (Δ : ℝ) + 2 * (min M R : ℕ)) +
        (N : ℝ) * (16 * (N : ℝ) / (T * (Δ : ℝ)))) := by
  dsimp only
  have hs : ∀ m ∈ s, 1 ≤ m := fun m hm => (Finset.mem_Ioc.mp (hsSub hm)).1.pos
  have hr : ∀ n ∈ r, 1 ≤ n := fun n hn => (Finset.mem_Ioc.mp (hrSub hn)).1.pos
  set α : ℝ := (u : ℝ) - 1 / 2 with hαdef
  set β : ℝ := ((v + 1 : ℕ) : ℝ) - 1 / 2 with hβdef
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hα : 0 < α := by rw [hαdef]; linarith
  have hαβ : α ≤ β := by
    rw [hαdef, hβdef]; push_cast
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have hT0 : 0 < T := by linarith
  set K := perronKernel α β with hK
  have hKc : Continuous K := continuous_perronKernel hα hαβ
  let Iy : ℕ → ℂ := fun y => ∫ t in (-T)..T, K t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ))
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hS 0 (by simp; linarith))
  let K₀ := Real.log (β / α) + 2 * Real.log T + 2
  have hK₀ : 0 ≤ K₀ := by
    dsimp [K₀]
    have hratio : 1 ≤ β / α := (one_le_div hα).mpr hαβ
    linarith [Real.log_nonneg hratio, Real.log_nonneg hT]
  let near (w y : ℕ) : Prop := w - Δ ≤ y ∧ y ≤ w + Δ
  let hNear : ∀ w y : ℕ, Decidable (near w y) := fun w y => inferInstanceAs (Decidable (_ ∧ _))
  let win (w y : ℕ) : ℝ := @ite ℝ (near w y) (hNear w y) 1 0
  let F₀ := 16 * (N : ℝ) / (T * (Δ : ℝ))
  have hF₀ : 0 ≤ F₀ := by positivity
  have hKint := integral_norm_perronKernel_le hα hαβ hT
  have hnearp : ∀ y : ℕ, 1 ≤ y → ‖Iy y‖ ≤ K₀ := by
    intro y hy
    have hypos : 0 < y := hy
    calc
      ‖Iy y‖ ≤ ∫ t in (-T)..T, ‖K t‖ := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        · apply Filter.Eventually.of_forall
          intro t _
          rw [norm_mul, Complex.ofReal_natCast, Complex.norm_natCast_cpow_of_pos hypos]
          simp
        · exact hKc.norm.intervalIntegrable _ _
      _ ≤ K₀ := hKint
  have hpoint : ∀ m ∈ s, ∀ n ∈ r,
      ‖Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0)‖ ≤
        (K₀ + 1) * win u (m * n) + (K₀ + 1) * win v (m * n) + F₀ := by
    intro m hm n hn
    let y := m * n
    change ‖Iy y - (if u ≤ y ∧ y ≤ v then (1 : ℂ) else 0)‖ ≤
      (K₀ + 1) * win u y + (K₀ + 1) * win v y + F₀
    have hy : 1 ≤ y := Nat.mul_pos (hs m hm) (hr n hn)
    have hnear : ‖Iy y - (if u ≤ y ∧ y ≤ v then (1 : ℂ) else 0)‖ ≤ K₀ + 1 := by
      have hind : ‖(if u ≤ y ∧ y ≤ v then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      exact (norm_sub_le _ _).trans (add_le_add (hnearp y hy) hind)
    by_cases hlu : near u y
    · have hwv : 0 ≤ win v y := by dsimp [win]; split_ifs <;> simp
      have hwu : win u y = 1 := ite_eq_left hlu
      rw [hwu, mul_one]
      exact hnear.trans (by linarith only [mul_nonneg (show 0 ≤ K₀ + 1 by linarith) hwv, hF₀])
    by_cases hlv : near v y
    · dsimp only [win]
      rw [ite_eq_right hlu, ite_eq_left hlv, mul_zero, mul_one, zero_add]
      exact hnear.trans (le_add_of_nonneg_right hF₀)
    have hypos : 0 < (y : ℝ) := by exact_mod_cast hy
    have hβ : 0 < β := hα.trans_le hαβ
    have hyX : (y : ℝ) ≤ 4 * (N : ℝ) := by
      have h1 : y ≤ (2 * M) * (2 * R) := Nat.mul_le_mul
        (Finset.mem_Ioc.mp (hsSub hm)).2 (Finset.mem_Ioc.mp (hrSub hn)).2
      have h2 : y ≤ 4 * N := h1.trans (by rw [show 2 * M * (2 * R) = 4 * (M * R) by ring]; omega)
      exact_mod_cast h2
    have hβX : β ≤ 4 * (N : ℝ) := by
      have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hv' : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hv
      rw [hβdef, Nat.cast_add, Nat.cast_one]
      linarith
    have hδ : 0 < (Δ : ℝ) / 2 := by positivity
    have hdu : (Δ : ℝ) / 2 ≤ |(y : ℝ) - α| := by
      simpa [hαdef, sub_eq_add_neg] using dist_half_ge_of_outside hΔ (e := -(1 / 2)) (by norm_num) hlu
    have hdv : (Δ : ℝ) / 2 ≤ |(y : ℝ) - β| := by
      have hβ' : β = (v : ℝ) + 1 / 2 := by rw [hβdef, Nat.cast_add, Nat.cast_one]; ring
      simpa [hβ'] using dist_half_ge_of_outside hΔ (e := 1 / 2) (by norm_num) hlv
    have hαne : (y : ℝ) ≠ α := natCast_half_ne
    have hβne : (y : ℝ) ≠ β := natCast_half_ne
    have hind : (α < (y : ℝ) ∧ (y : ℝ) < β) ↔ u ≤ y ∧ y ≤ v := by
      rw [hαdef, hβdef]
      constructor
      · rintro ⟨hlo, hhi⟩
        constructor
        · by_contra! hc
          have h : (y : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hc
          linarith
        · by_contra! hc
          have h : ((v + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hc
          linarith
      · rintro ⟨hlo, hhi⟩
        have hlo' : (u : ℝ) ≤ (y : ℝ) := by exact_mod_cast hlo
        have hhi' : (y : ℝ) + 1 ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ hhi)
        constructor <;> linarith
    have hest := perron_truncated_indicator hα hαβ hypos hαne hβne hT0
    simp only [hind] at hest
    dsimp only [win]
    rw [ite_eq_right hlu, ite_eq_right hlv, mul_zero, add_zero, zero_add]
    refine hest.trans ((add_le_add (inverse_perron_bound hypos hα hT0 hδ hyX (hαβ.trans hβX) hdu)
      (inverse_perron_bound hypos hβ hT0 hδ hyX hβX hdv)).trans_eq ?_)
    simp only [F₀]
    ring
  -- interchange
  have hint : ∀ y : ℕ, 1 ≤ y → IntervalIntegrable (fun t : ℝ => K t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ)))
      MeasureTheory.volume (-T) T := by
    intro y hy
    apply Continuous.intervalIntegrable
    have := cont_cpow_nat y hy
    simp only [Complex.ofReal_natCast]
    exact hKc.mul this
  have hswap : ∑ m ∈ s, ∑ n ∈ r, f m n * Iy (m * n) =
      ∫ t in (-T)..T, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) := by
    have e : ∀ t : ℝ, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) =
        ∑ m ∈ s, ∑ n ∈ r, f m n * (K t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))) := by
      intro t
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
      rw [Complex.ofReal_natCast, ← Complex.natCast_mul_natCast_cpow, Nat.cast_mul]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro m hm
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl; intro n hn
        rw [intervalIntegral.integral_const_mul]
      · intro n hn
        have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs m hm; omega) (by have := hr n hn; omega))
        exact (hint _ hmn).const_mul _
    · intro m hm
      have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := -T) (b := T) r
        (f := fun n t => f m n * (K t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))) ?_
      · convert this using 1; ext t; simp [Finset.sum_apply]
      intro n hn
      have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs m hm; omega) (by have := hr n hn; omega))
      exact (hint _ hmn).const_mul _
  have hmain : ‖∫ t in (-T)..T, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤
      (Real.log (β / α) + 2 * Real.log T + 2) * B := by
    have hKint := integral_norm_perronKernel_le hα hαβ hT
    calc _ ≤ ∫ t in (-T)..T, ‖K t‖ * B := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · refine Filter.Eventually.of_forall (fun t ht => ?_)
            have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hS t hta) (norm_nonneg _)
          · exact (hKc.norm.mul continuous_const).intervalIntegrable _ _
      _ = (∫ t in (-T)..T, ‖K t‖) * B := by rw [intervalIntegral.integral_mul_const]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKint hB0
  -- error
  have hdecomp : ∑ m ∈ s, ∑ n ∈ r, (if u ≤ m * n ∧ m * n ≤ v then f m n else 0) =
      ∑ m ∈ s, ∑ n ∈ r, f m n * Iy (m * n) -
        ∑ m ∈ s, ∑ n ∈ r, f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n _
    split_ifs <;> ring
  have hwin (w : ℕ) : (∑ m ∈ s, ∑ n ∈ r, win w (m * n)) ≤ 2 * (Δ : ℝ) + (min M R : ℕ) := by
    have hnonneg (m n : ℕ) : 0 ≤ win w (m * n) := by dsimp [win]; split_ifs <;> simp
    calc
      _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc R (2 * R), win w (m * n) := by
        refine (Finset.sum_le_sum (fun m hm => Finset.sum_le_sum_of_subset_of_nonneg hrSub
          (fun n _ _ => hnonneg m n))).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsSub
          (fun m _ _ => Finset.sum_nonneg fun n _ => hnonneg m n)
      _ = (boxWindowCount M R (w - Δ) (w + Δ) : ℝ) := by rw [boxWindowCount_eq_real_sum]
      _ ≤ 2 * (Δ : ℝ) + (min M R : ℕ) := by
        exact_mod_cast (boxWindowCount_le (lo := w - Δ) (hi := w + Δ) hM hR).trans
          (Nat.add_le_add_right (show w + Δ - (w - Δ) ≤ 2 * Δ by omega) _)
  have hcard : (s.card : ℝ) * (r.card : ℝ) ≤ (N : ℝ) := by
    have hs1 := Finset.card_le_card hsSub
    have hr1 := Finset.card_le_card hrSub
    rw [Nat.card_Ioc, show 2 * M - M = M by omega] at hs1
    rw [Nat.card_Ioc, show 2 * R - R = R by omega] at hr1
    exact_mod_cast (Nat.mul_le_mul hs1 hr1).trans hMR
  have herr : ‖∑ m ∈ s, ∑ n ∈ r,
      f m n * (Iy (m * n) - if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0)‖ ≤
        W * ((K₀ + 1) * (4 * (Δ : ℝ) + 2 * (min M R : ℕ)) + (N : ℝ) * F₀) := by
    have hnum : ∀ m ∈ s, ∀ n ∈ r,
        ‖f m n * (Iy (m * n) - if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0)‖ ≤
          W * ((K₀ + 1) * win u (m * n) + (K₀ + 1) * win v (m * n) + F₀) := by
      intro m hm n hn
      rw [norm_mul]
      exact mul_le_mul (hD m hm n hn) (hpoint m hm n hn) (norm_nonneg _) hW
    calc
      _ ≤ ∑ m ∈ s, ∑ n ∈ r, W * ((K₀ + 1) * win u (m * n) + (K₀ + 1) * win v (m * n) + F₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => hnum m hm n hn)
      _ = W * ((K₀ + 1) * (∑ m ∈ s, ∑ n ∈ r, win u (m * n)) +
          (K₀ + 1) * (∑ m ∈ s, ∑ n ∈ r, win v (m * n)) + (s.card : ℝ) * (r.card : ℝ) * F₀) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hW
        have hu' := mul_le_mul_of_nonneg_left (hwin u) (show 0 ≤ K₀ + 1 by linarith)
        have hv' := mul_le_mul_of_nonneg_left (hwin v) (show 0 ≤ K₀ + 1 by linarith)
        have hfar := mul_le_mul_of_nonneg_right hcard hF₀
        linarith only [hu', hv', hfar]
  rw [hdecomp, hswap]
  exact (norm_sub_le _ _).trans (add_le_add hmain herr)

end KcSieveInterior
