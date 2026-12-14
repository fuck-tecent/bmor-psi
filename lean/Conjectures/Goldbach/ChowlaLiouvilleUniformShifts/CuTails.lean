import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWt

/-!
A dyadic integral estimate for the major arc weight. The geometric
remainder at radius T pays for the next annulus and leaves half its
value at radius 2T. The local bounds also give absolute integrability.
-/

noncomputable section
namespace CU.MA
open MeasureTheory Filter

private theorem weight_cap {R : ℝ} (hR : 0 < R) (t : ℝ) :
    w R t ≤ 1 := by
  have h : 1 ≤ 1 + |t| / (2 * Real.pi * R) :=
    le_add_of_nonneg_right (by positivity)
  rw [w, Real.rpow_neg (zero_le_one.trans h), Real.rpow_two]
  simpa only [inv_one] using inv_anti₀ zero_lt_one (one_le_pow₀ h (n := 2))

private theorem weight_outside {R T t : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ht : T ≤ |t|) : w R t ≤ (2 * Real.pi * R / T)^2 := by
  have h : T / (2 * Real.pi * R) ≤ 1 + |t| / (2 * Real.pi * R) :=
    (div_le_div_of_nonneg_right ht (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
  have hp : 0 < T / (2 * Real.pi * R) := by positivity
  rw [w, Real.rpow_neg (hp.le.trans h), Real.rpow_two]
  simpa only [← inv_pow, inv_div] using
    inv_anti₀ (pow_pos hp 2) (pow_le_pow_left₀ hp.le h 2)

private theorem annulus {F : ℝ → ℝ} (hc : Continuous F) (hn : ∀ t, 0 ≤ F t)
    {R T B : ℝ} (hR : 0 < R) (hT : 0 < T) (hb : on F (2*T) ≤ B*(2*T))
    (hg : Continuous (fun t => w R t * F t)) :
    on (fun t => w R t * F t) (2*T) - on (fun t => w R t * F t) T ≤
      4 * (2 * Real.pi)^2 * B * R^2 / (2*T) := by
  let s := Set.Icc (-(2*T)) (2*T)
  let u := Set.Icc (-T) T
  let c := (2 * Real.pi * R / T)^2
  have hs : MeasurableSet s := measurableSet_Icc
  have hu : MeasurableSet u := measurableSet_Icc
  have hsu : u ⊆ s := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hi : IntegrableOn F s := hc.integrableOn_Icc
  have hi' : IntegrableOn (fun t => w R t * F t) s := hg.integrableOn_Icc
  unfold on
  rw [← setIntegral_sdiff hu hi' hsu]
  calc
    _ ≤ ∫ t in s \ u, c * F t := by
      refine setIntegral_mono_on (hi'.mono_set Set.sdiff_subset)
        (IntegrableOn.mono_set (hi.const_mul c) Set.sdiff_subset) (hs.diff hu) ?_
      intro t ht
      have ho : T ≤ |t| := le_of_not_ge fun he => ht.2 (abs_le.mp he)
      exact mul_le_mul_of_nonneg_right (weight_outside hR hT ho) (hn t)
    _ = c * (on F (2*T) - on F T) := by
      rw [integral_const_mul,setIntegral_sdiff hu hi hsu]
      rfl
    _ ≤ c * (B * (2*T)) := by
      have h0 : 0 ≤ on F T := integral_nonneg hn
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ h0).trans hb) (sq_nonneg _)
    _ = _ := by unfold c; field_simp; ring

theorem tails : ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) →
    (∃ b : ℝ, ∀ t, F t ≤ b) → ∀ R U B D : ℝ, 1 ≤ R → R ≤ U → 0 ≤ B → 0 ≤ D →
    (∀ T : ℝ, R ≤ T → on F T ≤ B*T) → on F U ≤ D →
    (∫ t : ℝ, w R t * F t) ≤ D + C*B*R^2/U := by
  refine ⟨4 * (2 * Real.pi)^2, by positivity, ?_⟩
  intro F hc hn _ R U B D hR hU hB _ hb hd
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hu : 0 < U := hr.trans_le hU
  let G := fun t => w R t * F t
  let K := 4 * (2 * Real.pi)^2 * B * R^2
  let T := fun n : ℕ => (2:ℝ)^n * U
  have hw : Continuous (w R) := by
    unfold w
    exact Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity))
  have hg : Continuous G := hw.mul hc
  have hgn (t : ℝ) : 0 ≤ G t := by
    exact mul_nonneg (by unfold w; positivity) (hn t)
  have ht (n : ℕ) : R ≤ T n :=
    hU.trans (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  have hbound (n : ℕ) : on G (T n) + K / T n ≤ D + K/U := by
    induction n with
    | zero =>
      rw [show T 0 = U by simp [T]]
      apply add_le_add_left
      refine le_trans ?_ hd
      exact setIntegral_mono_on hg.integrableOn_Icc hc.integrableOn_Icc measurableSet_Icc
        fun t _ => mul_le_of_le_one_left (hn t) (weight_cap hr t)
    | succ n ih =>
      have hp := hr.trans_le (ht n)
      have h2 : T (n+1) = 2 * T n := by unfold T; rw [pow_succ]; ring
      have he : K / T n = 2 * (K / (2 * T n)) := by field_simp
      have ha : on G (2 * T n) - on G (T n) ≤ K / (2 * T n) :=
        annulus hc hn hr hp (hb _ ((ht n).trans (by linarith only [hp]))) hg
      rw [h2]
      linarith only [ha,he,ih]
  have hfin (n : ℕ) : on G (T n) ≤ D + K/U :=
    (le_add_of_nonneg_right (by unfold K T; positivity : 0 ≤ K / T n)).trans (hbound n)
  have htend : Tendsto T atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hu
  have hcov : AECover volume atTop (fun n => Set.Icc (-(T n)) (T n)) :=
    aecover_Icc (tendsto_neg_atBot_iff.mpr htend) htend
  have hi : Integrable G := hcov.integrable_of_integral_bounded_of_nonneg_ae (D + K/U)
    (fun _ => hg.integrableOn_Icc) (Eventually.of_forall hgn) (Eventually.of_forall hfin)
  exact le_of_tendsto (hcov.integral_tendsto_of_countably_generated hi)
    (Eventually.of_forall hfin)

end CU.MA
end
