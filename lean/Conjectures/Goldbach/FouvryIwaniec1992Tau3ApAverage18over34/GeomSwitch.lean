import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExchange
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomWindowSep
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSep
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileDefs

/-!
The complementary-divisor step of the geometric argument.
The exchange of levels is inspired by the discussion of exceptional spectrum
in Lichtman, *Primes in arithmetic progressions to large moduli, and Goldbach
beyond the square-root barrier*, §9.2, https://arxiv.org/abs/2309.08522.
Here the proof acts directly on the integral kernels without spectral expansion.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

namespace Exchange

private theorem block_range {R S T : ℝ} (hS : 0 < S) {z : Pair}
    (hz : z ∈ block R T S) : 1 ≤ (z.fst : ℝ) / S ∧ (z.fst : ℝ) / S ≤ 2 := by
  obtain ⟨_, hl, hu⟩ := level_range (mem_sigma.mp hz).1
  exact ⟨(one_le_div hS).mpr hl, (div_le_iff₀ hS).mpr hu.le⟩

private theorem block_admits {M R S T B : ℝ} (hS : 0 < S)
    (h : ∀ β γ : Beta, GoodBeta β → GoodBeta γ →
      ∑ r ∈ levels S, ‖off M (min T (R * S)) r β γ‖ ≤ B) :
    Window.Admits (block R T S) (fun z => coeff M z.snd)
      (fun z => (z.snd : ℝ) / min T (R * S)) (fun z => (z.fst : ℝ) / S) B := by
  intro p q w hp hq hw
  have he (s : ℕ) : (∑ c ∈ mods (min T (R * S)) s,
      coeff M c * (w (s / S) * J p q (c / min T (R * S)))) =
      w (s / S) * off M (min T (R * S)) s p q := by
    unfold off
    rw [mul_sum]
    exact sum_congr rfl fun c _ => mul_left_comm _ _ _
  rw [block, sum_sigma]
  simp only
  simp_rw [he]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (h p q hp hq))
  intro s hs
  obtain ⟨_, hl, hu⟩ := level_range hs
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (hw _ ((one_le_div hS).mpr hl) ((div_le_iff₀ hS).mpr hu.le))

theorem dyadic_le {ω : ℝ → ℝ} {C : ℝ} (hω : LevelCut ω) (hs : LevelSplit ω C)
    (hC : 0 ≤ C) {M R S T B : ℝ} (hR : 0 < R) (hS : 0 < S) (hT : 0 < T)
    {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ) (hB : 0 ≤ B)
    (h : ∀ p q : Beta, GoodBeta p → GoodBeta q →
      ∑ r ∈ levels S, ‖off M (min T (R * S)) r p q‖ ≤ B) :
    ‖dyadic M R T S ω β γ‖ ≤ 2003 * C * B := by
  let U := min T (R * S)
  have hU : 0 < U := by unfold U; positivity
  have hκ : U / (R * S) ≤ 1 := (div_le_one (by positivity)).mpr (min_le_right _ _)
  have ha : U / T ≤ 1 := (div_le_one hT).mpr (min_le_left _ _)
  have hcase : U / T = 1 ∨ U / (R * S) = 1 := by
    rcases le_total T (R * S) with h₁ | h₁
    · left
      rw [show U = T from min_eq_left h₁, div_self hT.ne']
    · right
      rw [show U = R * S from min_eq_right h₁, div_self (by positivity)]
  have hlevel := Window.transfer hs hω hC (by positivity) hκ (by positivity) ha hcase hb hg
    (fun _ hz => block_range hS hz) hB (block_admits hS h)
  refine le_trans (le_of_eq ?_) hlevel
  apply congrArg norm
  unfold dyadic
  refine sum_congr rfl fun z hz => ?_
  have hp : 0 < (z.fst : ℝ) := by
    have := (level_range (mem_sigma.mp hz).1).1
    exact_mod_cast (show 0 < z.fst from this)
  have h₁ : U / (R * S) * |(z.snd : ℝ) / U| / (z.fst / S) =
      |(z.snd : ℝ)| / (z.fst * R) := by
    rw [abs_div, abs_of_pos hU]
    field_simp
  have h₂ : U / T * ((z.snd : ℝ) / U) = z.snd / T := by field_simp
  change _ = coeff M z.snd *
    ((ω (U / (R * S) * |(z.snd : ℝ) / U| / (z.fst / S)) : ℂ) *
      J β γ (U / T * ((z.snd : ℝ) / U)))
  rw [h₁, h₂]


private theorem height_budget {M R T S : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hT : 1 ≤ T) (hS : 1 ≤ S) (hS' : S ≤ 400000 * T / R) :
    M * S * min T (R * S) * S ≤ 400000 ^ 2 * (M * R * T) ^ 3 := by
  have hr : 0 ≤ R := by linarith
  have h₁ : T ≤ M * R * T := le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hM hR)
  have h₂ : S ≤ 400000 * (M * R * T) := by
    refine (hS'.trans (div_le_self (by positivity) hR)).trans ?_
    exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  have h₃ : M * min T (R * S) ≤ M * R * T := by
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) hR) (min_le_left _ _)
      (by positivity) (by positivity)
  calc
    _ = (M * min T (R * S)) * S * S := by ring
    _ ≤ (M * R * T) * (400000 * (M * R * T)) * (400000 * (M * R * T)) := by
      gcongr
    _ = _ := by ring

private theorem dyadic_power {M R T ε : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hT : 1 ≤ T)
    {j : ℕ} (hj : j ∈ bands R T) (hε : 0 < ε) :
    (M * 2 ^ j * min T (R * 2 ^ j)) ^ (ε / 3) ≤
      (400000 ^ 2 : ℝ) ^ (ε / 3) * (M * R * T) ^ ε * (2 ^ (-(ε / 3))) ^ j := by
  have h₂ : 0 < (2 : ℝ) := by norm_num
  have h₀ := height_budget hM hR hT (one_le_pow₀ (by norm_num)) (mem_bands.mp hj)
  have h := Real.rpow_le_rpow (by positivity) h₀ (by positivity : 0 ≤ ε / 3)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (x := (400000:ℝ)^2) (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity) 3, Nat.cast_ofNat, show 3 * (ε / 3) = ε by ring] at h
  rw [Real.rpow_neg h₂.le, inv_pow, ← Real.rpow_mul_natCast h₂.le, mul_comm (ε / 3) (j:ℝ),
    Real.rpow_natCast_mul h₂.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

private theorem sum_powers {M R T ε : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hε : 0 < ε) :
    (∑ j ∈ bands R T, (M * 2 ^ j * min T (R * 2 ^ j)) ^ (ε / 3)) ≤
      (400000 ^ 2 : ℝ) ^ (ε / 3) * (M * R * T) ^ ε * (1 - 2 ^ (-(ε / 3)))⁻¹ := by
  have hr : (2 : ℝ) ^ (-(ε / 3)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs := hasSum_geometric_of_lt_one (by positivity) hr
  refine (sum_le_sum (fun _ hj => dyadic_power hM hR hT hj hε)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (hs.summable.sum_le_tsum _ (by intros; positivity)).trans_eq hs.tsum_eq

theorem sum_dyadic {ω : ℝ → ℝ} {C : ℝ} (hω : LevelCut ω) (hs : LevelSplit ω C)
    (hC : 0 ≤ C) {M R T ε D Z : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hε : 0 < ε) (hD : 0 ≤ D) (hZ : 0 ≤ Z) {β : Beta} (hb : GoodBeta β)
    (h : ∀ j ∈ bands R T, ∀ p q : Beta, GoodBeta p → GoodBeta q →
      ∑ r ∈ levels (2 ^ j), ‖off M (min T (R * 2 ^ j)) r p q‖ ≤
        D * (M * 2 ^ j * min T (R * 2 ^ j)) ^ (ε / 3) * Z) :
    ‖∑ r ∈ Icc 1 ⌊3 * R⌋₊, (ω ((r : ℝ) / R) : ℂ) * off M T r β β‖ ≤
      (2003 * C * D * (400000 ^ 2 : ℝ) ^ (ε / 3) * (1 - 2 ^ (-(ε / 3)))⁻¹) *
      (M * R * T) ^ ε * Z := by
  have hR₀ : 0 < R := by linarith
  have hT₀ : 0 < T := by linarith
  rw [exchange hR₀ hT₀ hω]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (2003 * C * D * Z) * ∑ j ∈ bands R T,
        (M * 2 ^ j * min T (R * 2 ^ j)) ^ (ε / 3) := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      exact (dyadic_le hω hs hC hR₀ (by positivity) hT₀ hb hb
        (by positivity) (h j hj)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_powers hM hR hT hε)
      (by positivity : 0 ≤ 2003 * C * D * Z)).trans_eq (by ring)

end Exchange

open Exchange in
theorem level_step {E : ℝ → ℝ → ℝ → ℝ}
    (hne : ∀ M R T, 32 ≤ M → 1 ≤ R → 1 ≤ T → R + M ≤ E M R T)
    (hcover : CoverStep E) (hoff : OffStep E) : LevelStep E := by
  obtain ⟨ω, C, hC, hω, hs⟩ := level_split
  intro ε hε
  obtain ⟨A, hA, ha⟩ := hcover ε hε
  obtain ⟨D, hD, hd⟩ := hoff (ε / 3) (by positivity)
  let B : ℝ := 2003 * C * D * (400000 ^ 2 : ℝ) ^ (ε / 3) * (1 - 2 ^ (-(ε / 3)))⁻¹
  have hB : 0 < B := by
    have hq : 0 < 1 - (2 : ℝ) ^ (-(ε / 3)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    unfold B
    positivity
  refine ⟨A + B, 400000, by positivity, by norm_num, ?_⟩
  intro M R T hM hR hT
  have hM' : 1 ≤ M := by linarith
  obtain ⟨β, hb, hβ⟩ := ha M R T hM hR hT ω hω
  by_cases h : (bands R T).Nonempty
  · right
    let F (j : ℕ) := E M (2 ^ j) (min T (R * 2 ^ j))
    have hS (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hU (j : ℕ) : 1 ≤ min T (R * 2 ^ j) :=
      le_min hT (one_le_mul_of_one_le_of_one_le hR (hS j))
    obtain ⟨j, hj, hmax⟩ := exists_max_image (bands R T) F h
    have hF : 0 ≤ F j := (by positivity : 0 ≤ (2 : ℝ) ^ j + M).trans
      (hne _ _ _ hM (hS j) (hU j))
    refine ⟨2 ^ j, hS j, mem_bands.mp hj, ?_⟩
    have hsw := sum_dyadic hω hs hC.le hM' hR hT hε hD.le hF hb
      (fun k hk p q hp hq =>
        (hd _ _ _ hM (hS k) (hU k) p q hp hq).trans
          (mul_le_mul_of_nonneg_left (hmax k hk) (by positivity)))
    refine hβ.trans ((add_le_add le_rfl hsw).trans ?_)
    change A * (M * R * T) ^ ε * (R + M) + B * (M * R * T) ^ ε * F j ≤
      (A + B) * (M * R * T) ^ ε * (R + M + F j)
    have h₁ : 0 ≤ A * (M * R * T) ^ ε * F j := by positivity
    have h₂ : 0 ≤ B * (M * R * T) ^ ε * (R + M) := by positivity
    linarith
  · left
    rw [exchange (by linarith) (by linarith) hω, not_nonempty_iff_eq_empty.mp h, sum_empty,
      norm_zero, add_zero] at hβ
    refine hβ.trans ?_
    gcongr
    exact le_add_of_nonneg_right hB.le

end Dwork.Tau.Mean.Geom
