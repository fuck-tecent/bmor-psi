import Conjectures.Goldbach.Ogp02GowersShort.Fourier
import Conjectures.Goldbach.Ogp02GowersShort.Compare

/- The descent in Ogp02GowersShort uses multiplicativity only on
   the vertex paired with a dual function. Select one summand there. -/
noncomputable section
namespace SingleApprox
open Finset OGPWindow OGPWindow.High
open scoped Classical

def Pair (f : ℕ → ℂ) : Prop :=
  ∃ (a b : ℕ → ℂ) (z : ℂ), B a ∧ B b ∧ ‖z‖ ≤ 1 ∧
    ∀ n, f n = (a n - z * b n) / 2

lemma half_norm (a b z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(a - z * b) / 2‖ ≤ max ‖a‖ ‖b‖ := by
  rw [norm_div, Complex.norm_ofNat]
  have h := norm_sub_le a (z*b)
  rw [norm_mul] at h
  have hh := mul_le_of_le_one_left (norm_nonneg b) hz
  linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]

lemma Pair.one {f : ℕ → ℂ} (hf : Pair f) (n : ℕ) (hn : 0 < n) : ‖f n‖ ≤ 1 := by
  obtain ⟨a,b,z,ha,hb,hz,h⟩ := hf
  rw [h]
  exact (half_norm _ _ _ hz).trans (max_le (ha.1 n hn) (hb.1 n hn))

lemma Pair.select {f : ℕ → ℂ} (hf : Pair f) (S : Finset ℕ) (w : ℕ → ℂ) :
    ∃ a : ℕ → ℂ, B a ∧ ‖∑ n ∈ S, f n * w n‖ ≤ ‖∑ n ∈ S, a n * w n‖ := by
  obtain ⟨a,b,z,ha,hb,hz,h⟩ := hf
  have he : ∑ n ∈ S, f n * w n =
      ((∑ n ∈ S, a n * w n) - z * ∑ n ∈ S, b n * w n) / 2 := by
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun n _ => by rw [h]; ring
  rw [he]
  have hh := half_norm (∑ n ∈ S, a n * w n) (∑ n ∈ S, b n * w n) z hz
  rcases max_choice ‖∑ n ∈ S, a n * w n‖ ‖∑ n ∈ S, b n * w n‖ with heq|heq
  · exact ⟨a,ha,hh.trans_eq heq⟩
  · exact ⟨b,hb,hh.trans_eq heq⟩

lemma Pair.ext {f : ℕ → ℂ} (hf : Pair f) : Pair (extZero f) := by
  obtain ⟨a,b,z,ha,hb,hz,h⟩ := hf
  refine ⟨extZero a,extZero b,z,⟨fun n _ => ha.ext_bound n,fun i j _ _ => ha.ext_mul i j⟩,
    ⟨fun n _ => hb.ext_bound n,fun i j _ _ => hb.ext_mul i j⟩,hz,?_⟩
  intro n
  by_cases hn : n = 0
  · simp [extZero, hn]
  · simp [extZero, hn, h]

theorem weight_le {s X : ℕ} {f : ℕ → ℂ} (hf : Pair f) {x : Cube s} (hx : x ∈ cubes s X)
    (S : Finset (Fin s)) : ‖weight f x S‖ ≤ 1 := by
  have h := hf.one _ (cube_pos hx S)
  unfold weight
  split
  · exact h
  · rwa [norm_star]

theorem total_le {s X : ℕ} {f : ℕ → ℂ} (hf : Pair f) :
    ‖total s X f‖ ≤ ((cubes s X).card : ℝ) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ cubes s X, (1:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [norm_prod]
      exact prod_le_one₀ (fun S _ => norm_nonneg _) (fun S _ => weight_le hf hx S)
    _ = _ := by simp

theorem U_le_one {s X : ℕ} {f : ℕ → ℂ} (hX : 1 ≤ X) (hf : Pair f) :
    U s X f ≤ 1 := by
  have hcard : (0:ℝ) < (cubes s X).card := by
    exact_mod_cast card_pos.mpr (cubes_nonempty s hX)
  apply Real.rpow_le_one (by positivity) _ (by positivity)
  exact (div_le_one hcard).mpr (total_le hf)

theorem zeroMod_bound {X R : ℕ} {f : ℕ → ℂ} (hf : Pair f) (x : ZMod R) :
    ‖zeroMod X f x‖ ≤ 1 := by
  unfold zeroMod
  split
  · next h => exact hf.one _ h.1
  · simp

theorem fourier_extract {X : ℕ} {f : ℕ → ℂ} {η : ℝ} (hX : 1 ≤ X)
    (hf : Pair f) (hη : 0 < η) (hu : η ≤ U 2 X f)
    [NeZero (5*X)] (ht : total 2 X f = cyclicTotal 2 (zeroMod (R := 5*X) X f)) :
    ∃ α : ℝ, η ^ 2 * X / 16 ≤ ‖twistSum X f α‖ := by
  obtain ⟨k,hk⟩ := exists_max_coeff (zeroMod (R := 5*X) X f) (zeroMod_bound hf)
  have hh := (large_total hX hη.le hu).trans (ht ▸ hk : ‖total 2 X f‖ ≤ _)
  rw [zero_dft (by omega)] at hh
  refine ⟨-((k.val:ℝ)/((5*X:ℕ):ℝ)), ?_⟩
  norm_num at hh ⊢
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 5*X by positivity)).mp
  nlinarith only [hh, show 0 ≤ η ^ 4 * (X:ℝ) ^ 3 by positivity]

theorem cube_small {s X N : ℕ} [NeZero N] (hs : 2 ≤ s) (hx : 1 ≤ X) (hn : 4 * X < N)
    {f : ℕ → ℂ} (hf : Pair f) :
    ‖cube s (zeroMod (R := N) X f)‖ ≤ U s X f := by
  have hcard : ((cubes s X).card : ℝ) ≤ (N : ℝ) ^ (s + 1) := by
    have h1 : B (fun _ => 1) := by constructor <;> simp
    have hw : ‖cube s (zeroMod (R := N) X (fun _ => 1))‖ ≤ 1 :=
      av_one (fun _ _ => av_one (fun _ _ => full_one (OGPWindow.zeroMod_bound h1) _ _ _))
    rw [cube_ratio, ← transfer_card hs hx hn, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast] at hw
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    exact (div_le_one (by positivity)).mp hw
  rw [cube_ratio, ← transfer hs hx hn, norm_div, norm_pow, Complex.norm_natCast]
  have hpos : (0 : ℝ) < (cubes s X).card := by exact_mod_cast card_pos.mpr (cubes_nonempty s hx)
  have hw := div_le_div_of_nonneg_left (norm_nonneg (total s X f)) hpos hcard
  rw [← U_pow] at hw
  exact hw.trans (pow_le_of_le_one (U_nonneg _ _ _) (U_le_one hx hf) (by positivity))


lemma scale_U (s X : ℕ) (f : ℕ → ℂ) :
    U s X f = 2 * U s X (fun n => f n / 2) := by
  have h : total s X (fun n => f n / 2) = total s X f / (2 : ℂ) ^ (2 ^ s : ℕ) := by
    unfold total
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    have hw : ∀ S, weight (fun n => f n / 2) x S = weight f x S / 2 := by
      intro S
      unfold weight
      split <;> simp
    simp only [hw, prod_div_distrib, prod_const, verts, card_powerset, card_univ, Fintype.card_fin]
  apply (pow_left_inj₀ (U_nonneg _ _ _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (U_nonneg _ _ _))
    (show (2 ^ s : ℕ) ≠ 0 by positivity)).mp
  rw [mul_pow, U_pow, U_pow, h, norm_div, norm_pow, Complex.norm_ofNat,
    div_right_comm _ ((2:ℝ) ^ (2 ^ s : ℕ)), mul_div_cancel₀ _ (by positivity : (2:ℝ) ^ (2 ^ s : ℕ) ≠ 0)]

end SingleApprox
