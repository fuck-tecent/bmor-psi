import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part000
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part018
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part022
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part024
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part026

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open scoped BigOperators

private theorem companion_indices (j : Fin 6) :
    ∃ a b : Fin 6, ∃ L : List (Fin 6), L.length = 3 ∧ a ≠ b ∧ j ∉ a :: b :: L ∧
      ∀ f : Fin 6 → ℂ, (∏ i ∈ Finset.univ.erase j, f i) = ((a :: b :: L).map f).prod := by
  classical
  let S := (Finset.univ : Finset (Fin 6)).erase j
  have hL : S.toList.length = 5 := by
    simp only [Finset.length_toList, S, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  cases he : S.toList with
  | nil => simp [he] at hL
  | cons a rest =>
    cases hr : rest with
    | nil => simp [he, hr] at hL
    | cons b L =>
      have hs : S.toList = a :: b :: L := he.trans (congrArg (a :: ·) hr)
      have hlen : L.length = 3 := by rw [hs] at hL; simp only [List.length_cons] at hL; omega
      have hnd : (a :: b :: L).Nodup := hs ▸ S.nodup_toList
      refine ⟨a, b, L, hlen, ?_, ?_, ?_⟩
      · intro h
        exact (List.nodup_cons.mp hnd).1 (h.symm ▸ List.mem_cons_self)
      · intro h
        have hm : j ∈ S := Finset.mem_toList.mp (hs.symm ▸ h)
        exact (Finset.mem_erase.mp hm).1 rfl
      · intro f
        change (∏ i ∈ S, f i) = _
        rw [← hs, ← List.prod_toFinset f S.nodup_toList, Finset.toList_toFinset]

private noncomputable def mixedCyclicWeight (X p : ℕ) (j i : Fin 6) : ZMod p → ℂ :=
  cyclicWeight X p (if i.val < j.val then primeWeight else cramerWeight (primeUniformityCutoff X))

private theorem mixedCyclicWeight_intCast {X p : ℕ} (hp : X < p) (j i : Fin 6) {n : ℤ}
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ (X : ℤ)) :
    mixedCyclicWeight X p j i (n : ZMod p) =
      ((if i.val < j.val then primeWeight n else cramerWeight (primeUniformityCutoff X) n) : ℝ) := by
  unfold mixedCyclicWeight
  rw [cyclicWeight_intCast hp _ hn₁ hn₂]
  split <;> simp_all

private theorem norm_mixedCyclicWeight_le {X p : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h₁ : ∀ n : ℤ, 1 ≤ n → n ≤ (X : ℤ) → |primeWeight n| ≤ B)
    (h₂ : ∀ n : ℤ, 1 ≤ n → n ≤ (X : ℤ) → |cramerWeight (primeUniformityCutoff X) n| ≤ B)
    (j i : Fin 6) (x : ZMod p) : ‖mixedCyclicWeight X p j i x‖ ≤ B := by
  unfold mixedCyclicWeight
  split
  · exact norm_cyclicWeight_le hB h₁ x
  · exact norm_cyclicWeight_le hB h₂ x

private noncomputable def fieldReplacementFactor (X p : ℕ) (θ : PlaneIndex) (j : Fin 6)
    (x : ZMod p × ZMod p) : ℂ :=
  primeCramerDifference X p ((integralRowMod θ p j).eval x.1 x.2) *
    ∏ i ∈ Finset.univ.erase j, mixedCyclicWeight X p j i ((integralRowMod θ p i).eval x.1 x.2)

private theorem masked_step_eq_cyclic {k p : ℕ} [Fact p.Prime] {θ : PlaneIndex}
    (hk : 40 ≤ k) (hθ : ParameterBox θ ((k : ℤ) ^ 7))
    (hp : 32 * primeRectangleRadius k < p) (j : Fin 6) :
    let T := (2 : ℤ) ^ k
    let X := primeRectangleRadius k
    let Q := primeUniformityCutoff X
    let mask := rectangleMask p T
    ((maskedRectangleMass mask Q θ T (j.val + 1) - maskedRectangleMass mask Q θ T j.val : ℝ) : ℂ) =
      ∑ x, fieldRectangleMask p T x * fieldReplacementFactor X p θ j x := by
  dsimp only
  let T := (2 : ℤ) ^ k
  let X := primeRectangleRadius k
  let Q := primeUniformityCutoff X
  let mask := rectangleMask p T
  change ((maskedRectangleMass mask Q θ T (j.val + 1) - maskedRectangleMass mask Q θ T j.val : ℝ) : ℂ) =
    ∑ x, fieldRectangleMask p T x * fieldReplacementFactor X p θ j x
  obtain ⟨_, ha, hb⟩ := large_dyadic_rectangle hk
  have hk₈ : 8 ≤ k := (by decide : (8 : ℕ) ≤ 40).trans hk
  have hXp : X < p := by change 32 * X < p at hp; omega
  have hXp' : 2 * (X : ℤ) < (p : ℤ) := by
    exact_mod_cast (show 2 * X < p by change 32 * X < p at hp; omega)
  have hR (nm : ℤ × ℤ) (hnm : nm ∈ latticeRectangle T) : |nm.1| ≤ (X : ℤ) ∧ |nm.2| ≤ (X : ℤ) :=
    let h := rectangle_point_radius hk₈ hθ hnm
    ⟨h.1, h.2.1⟩
  rw [fieldRectangle_sum (by positivity) ((by decide : (1 : ℤ) ≤ 8).trans ha)
    ((by decide : (1 : ℤ) ≤ 8).trans hb) hXp' hR,
    maskedRectangleMass_step, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro nm hnm
  have hval (i : Fin 6) :
      1 ≤ (sextupleOn θ nm).coord i ∧ (sextupleOn θ nm).coord i ≤ (X : ℤ) := by
    rw [← integralRow_eval]
    exact (rectangle_point_radius hk₈ hθ hnm).2.2 i
  have he (i : Fin 6) :
      (integralRowMod θ p i).eval (castRectanglePoint p nm).1 (castRectanglePoint p nm).2 =
        ((sextupleOn θ nm).coord i : ZMod p) :=
    integralRowMod_eval_cast θ p nm i
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, fieldReplacementFactor, he,
    primeCramerDifference_intCast hXp (hval j).1 (hval j).2, mask]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (mixedCyclicWeight_intCast hXp j i (hval i).1 (hval i).2).symm

theorem masked_replacement_le {k p : ℕ} [Fact p.Prime] {θ : PlaneIndex}
    (hk : 40 ≤ k) (hθ : ParameterBox θ ((k : ℤ) ^ 7))
    (hp : 32 * primeRectangleRadius k < p)
    (hdet : determinantBound ((k : ℤ) ^ 7) < (p : ℤ))
    {B G : ℝ} (hB : 0 < B) (hG : 0 ≤ G)
    (h₁ : ∀ n : ℤ, 1 ≤ n → n ≤ (primeRectangleRadius k : ℤ) → |primeWeight n| ≤ B)
    (h₂ : ∀ n : ℤ, 1 ≤ n → n ≤ (primeRectangleRadius k : ℤ) →
      |cramerWeight (primeUniformityCutoff (primeRectangleRadius k)) n| ≤ B)
    (hU : gowersCubeMoment 5 (primeCramerDifference (primeRectangleRadius k) p) ≤ G ^ 32)
    (j : Fin 6) :
    let T := (2 : ℤ) ^ k
    let Q := primeUniformityCutoff (primeRectangleRadius k)
    let mask := rectangleMask p T
    |maskedRectangleMass mask Q θ T (j.val + 1) - maskedRectangleMass mask Q θ T j.val| ≤
      (p : ℝ) ^ 2 * B ^ 5 * G := by
  dsimp only
  let T := (2 : ℤ) ^ k
  let X := primeRectangleRadius k
  let Q := primeUniformityCutoff X
  let mask := rectangleMask p T
  let f := primeCramerDifference X p
  let g := mixedCyclicWeight X p j
  let C := fun x : ZMod p × ZMod p => fieldRectangleMask p T x * fieldReplacementFactor X p θ j x
  obtain ⟨a, b, L, hL, hab, hj, hprod⟩ := companion_indices j
  have hF (x : ZMod p × ZMod p) : fieldReplacementFactor X p θ j x =
      f ((integralRowMod θ p j).eval x.1 x.2) *
        ((a :: b :: L).map fun i => g i ((integralRowMod θ p i).eval x.1 x.2)).prod := by
    dsimp only [fieldReplacementFactor, f, g]
    rw [hprod]
  have hz : (100 : ℤ) ≤ (k : ℤ) ^ 7 :=
    (by decide : (100 : ℤ) ≤ (40 : ℤ) ^ 7).trans (pow_le_pow_left₀ (by decide) (by exact_mod_cast hk) 7)
  have hbound : ‖meanC C‖ ≤ B ^ 5 * G := by
    simp only [C, fieldRectangleMask, sideMask, hF]
    exact integralRows_triangle_gowers_bound hz hθ hdet j a b L hL hab hj f g hB
      (fun i x => norm_mixedCyclicWeight_le hB.le h₁ h₂ j i x) hG hU
      (triangleInterval_nonempty _ _) (triangleInterval_nonempty _ _) _ _
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsum : (∑ x, C x) = (p : ℂ) ^ 2 * meanC C := by
    unfold meanC
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two]
    field_simp [hpC] <;> ring
  change |maskedRectangleMass mask Q θ T (j.val + 1) - maskedRectangleMass mask Q θ T j.val| ≤ _
  calc
    _ = ‖((maskedRectangleMass mask Q θ T (j.val + 1) - maskedRectangleMass mask Q θ T j.val : ℝ) : ℂ)‖ :=
      by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ x, C x‖ := congrArg norm (masked_step_eq_cyclic hk hθ hp j)
    _ = (p : ℝ) ^ 2 * ‖meanC C‖ := by rw [hsum, norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)

end Jsp000881

end

section
namespace Jsp000881

open Filter

private theorem abs_primeWeight_le_log_radius {k : ℕ} {n : ℤ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hnR : n ≤ (primeRectangleRadius k : ℤ)) :
    |primeWeight n| ≤ Real.log (primeRectangleRadius k : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR' : (n : ℝ) ≤ (primeRectangleRadius k : ℝ) := by exact_mod_cast hnR
  have hR' : 1 ≤ primeRectangleRadius k := primeRectangleRadius_pos hk
  have hR : (1 : ℝ) ≤ (primeRectangleRadius k : ℝ) := by
    exact_mod_cast hR'
  unfold primeWeight
  split
  · rw [abs_of_nonneg (Real.log_nonneg hn')]
    exact Real.log_le_log (zero_lt_one.trans_le hn') hnR'
  · simpa only [abs_zero] using Real.log_nonneg hR

theorem eventually_rectangle_weight_bound :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℤ,
      1 ≤ n → n ≤ (primeRectangleRadius k : ℤ) →
      |primeWeight n| ≤ B₀ * (k : ℝ) ^ 2 ∧
      |cramerWeight (primeUniformityCutoff (primeRectangleRadius k)) n| ≤ B₀ * (k : ℝ) ^ 2 := by
  let C : ℝ := Real.exp 5 * (2 : ℝ) ^ 8
  let B₀ : ℝ := 5000 + C
  have hC : 0 ≤ C := by positivity
  have hB₀ : 0 < B₀ := by positivity
  have hB₁ : (5000 : ℝ) ≤ B₀ := by dsimp only [B₀]; linarith only [hC]
  have hB₂ : C ≤ B₀ := by dsimp only [B₀]; linarith
  have hR : ∀ᶠ k : ℕ in atTop,
      1 ≤ primeRectangleRadius k ∧ Real.log (primeRectangleRadius k : ℝ) ≤ 5000 * (k : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact ⟨primeRectangleRadius_pos hk, log_primeRectangleRadius_le hk⟩
  have hcut := eventually_primeUniformityCutoff_dyadic_growth (by norm_num : (0 : ℝ) < 5000) hR
  have hN := (tendsto_atTop.mp tendsto_primeCutoffDyadicIndex) 1
  refine ⟨B₀, hB₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hcut, hN] with k hk hcut hNk
  intro n hn hnR
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hk' (by decide)
  let N := primeCutoffDyadicIndex k
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNk
  have hN4 : (N : ℝ) ^ 4 ≤ (k : ℝ) := by exact_mod_cast hcut.2.2
  have hN8 : (N : ℝ) ^ 8 ≤ (k : ℝ) ^ 2 := by
    calc
      _ = ((N : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hN4 2
  constructor
  · calc
      _ ≤ Real.log (primeRectangleRadius k : ℝ) := abs_primeWeight_le_log_radius hk hn hnR
      _ ≤ 5000 * (k : ℝ) := log_primeRectangleRadius_le hk
      _ ≤ 5000 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hk2 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₁ (sq_nonneg _)
  · calc
      _ ≤ Real.exp 5 * (2 * max (N : ℝ) 1) ^ 8 := abs_cramerWeight_le_poly_dyadic hcut.2.1 n
      _ = C * (N : ℝ) ^ 8 := by
        dsimp only [C]
        rw [max_eq_left hN1, mul_pow, mul_assoc]
      _ ≤ C * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hN8 hC
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₂ (sq_nonneg _)

theorem eventually_rectangle_primeGowers_bound (hUniform : QuantitativePrimeGowersUniformity) :
    ∃ G₀ : ℝ, 0 < G₀ ∧ ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) (hp : p.Prime),
      32 * primeRectangleRadius k < p → p ≤ 64 * primeRectangleRadius k →
      letI : Fact p.Prime := ⟨hp⟩
      gowersCubeMoment 5 (primeCramerDifference (primeRectangleRadius k) p) ≤
        (G₀ / (k : ℝ) ^ 40) ^ 32 := by
  obtain ⟨C, hC, hlarge⟩ := hUniform
  let D : ℝ := C / (Real.log 2) ^ 1280
  have bound : ∀ x : ℝ, ∃ g : ℝ, 0 < g ∧ x ≤ g ^ 32 := by
    intro x
    have hg : (1 : ℝ) ≤ max x 1 := le_max_right _ _
    exact ⟨max x 1, zero_lt_one.trans_le hg,
      (le_max_left x 1).trans (le_self_pow₀ hg (by decide))⟩
  obtain ⟨G₀, hG₀, hD⟩ := bound D
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨G₀, hG₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), primeRectangleRadius_tendsto.eventually hlarge] with k hk hmain
  intro p hp hlo hhi
  letI : Fact p.Prime := ⟨hp⟩
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  have hpos : (0 : ℝ) < (k : ℝ) * Real.log 2 := mul_pos hk₀ hlog2
  have hlog := dyadic_log_le_log_primeRectangleRadius hk
  have hpow := pow_le_pow_left₀ hpos.le hlog 1280
  calc
    _ ≤ C / (Real.log (primeRectangleRadius k : ℝ)) ^ 1280 := hmain p hp hlo hhi
    _ ≤ C / ((k : ℝ) * Real.log 2) ^ 1280 := div_le_div_of_nonneg_left hC.le (pow_pos hpos _) hpow
    _ = D / (k : ℝ) ^ 1280 := by
      dsimp only [D]
      rw [mul_pow, div_div, mul_comm ((k : ℝ) ^ 1280) (Real.log 2 ^ 1280)]
    _ ≤ G₀ ^ 32 / (k : ℝ) ^ 1280 := div_le_div_of_nonneg_right hD (by positivity)
    _ = _ := by rw [div_pow, ← pow_mul]

end Jsp000881

end

section
namespace Jsp000881

open Filter Asymptotics

private theorem ambient_prime_family :
    ∃ p : ℕ → ℕ, (∀ k, (p k).Prime) ∧ ∀ᶠ k : ℕ in atTop,
      32 * primeRectangleRadius k < p k ∧ p k ≤ 64 * primeRectangleRadius k := by
  classical
  have h (k : ℕ) : ∃ p : ℕ, p.Prime ∧
      (1 ≤ k → 32 * primeRectangleRadius k < p ∧ p ≤ 64 * primeRectangleRadius k) := by
    by_cases hk : 1 ≤ k
    · obtain ⟨p, hp, h₁, h₂⟩ := exists_ambient_prime _ (primeRectangleRadius_pos hk)
      exact ⟨p, hp, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨2, Nat.prime_two, fun hk' => (hk hk').elim⟩
  choose p hprime hsize using h
  refine ⟨p, hprime, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact hsize k hk

theorem not_linear_asymptotic_of_prime_uniformity (hUniform : QuantitativePrimeGowersUniformity) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) := by
  obtain ⟨p, hp, hsize⟩ := ambient_prime_family
  let mask := fun k : ℕ => rectangleMask (p k) ((2 : ℤ) ^ k)
  let cutoff := fun k : ℕ => primeUniformityCutoff (primeRectangleRadius k)
  have hmain := maskedCramerMass_at_rectangleRadius p (hsize.mono fun _ h => h.1)
  obtain ⟨B₀, hB₀, hweights⟩ := eventually_rectangle_weight_bound
  obtain ⟨G₀, hG₀, hU⟩ := eventually_rectangle_primeGowers_bound hUniform
  apply not_linear_asymptotic_of_weighted_prime_rectangle
  refine weightedPrimeRectangleLowerBound_of_mask (cutoff := cutoff) (mask := mask)
    (fun k nm => (rectangleMask_bounds _ _ nm).2) hmain ?_
  intro ε hε
  have hsmall := eventually_rectangle_replacement_scalar_le hB₀ hG₀ hε (hsize.mono fun _ h => h.2)
  filter_upwards [hsize, hsmall, hweights, hU, eventually_ge_atTop (40 : ℕ),
    eventually_determinantBound_lt_dyadicHeight] with k hsize hsmall hw hU hk hdet
  intro θ hθ _ j hj
  letI : Fact (p k).Prime := ⟨hp k⟩
  have hk₁ : 1 ≤ k := (by decide : (1 : ℕ) ≤ 40).trans hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk₁
  have hpR : (primeRectangleRadius k : ℤ) < (p k : ℤ) := by
    exact_mod_cast (show primeRectangleRadius k < p k by omega)
  have hdet' : determinantBound ((k : ℤ) ^ 7) < (p k : ℤ) :=
    (hdet.trans_le (dyadicHeight_le_primeRectangleRadius hk₁)).trans hpR
  have hB : 0 < B₀ * (k : ℝ) ^ 2 := mul_pos hB₀ (pow_pos hkr 2)
  have hG : 0 ≤ G₀ / (k : ℝ) ^ 40 := div_nonneg hG₀.le (pow_nonneg hkr.le 40)
  exact (masked_replacement_le hk hθ hsize.1 hdet' hB hG
    (fun n hn hr => (hw n hn hr).1) (fun n hn hr => (hw n hn hr).2)
    (hU (p k) (hp k) hsize.1 hsize.2) ⟨j, hj⟩).trans hsmall

end Jsp000881

end
