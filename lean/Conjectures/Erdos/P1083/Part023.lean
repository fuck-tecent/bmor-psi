import Mathlib
import Conjectures.Erdos.P1083.Part002
import Conjectures.Erdos.P1083.Part003
import Conjectures.Erdos.P1083.Part005
import Conjectures.Erdos.P1083.Part007
import Conjectures.Erdos.P1083.Part015

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.Upper
noncomputable section
namespace DistinctDistances
private def gridPoint (d t : ℕ) (a : Fin d → Fin t) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => ((a i).val : ℝ)
private lemma gridPoint_injective (d t : ℕ) : Function.Injective (gridPoint d t) := by
  intro a b h
  funext i
  apply Fin.ext
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
  exact_mod_cast (by simpa [gridPoint] using hi)
private noncomputable def gridSet (d t : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (gridPoint d t)
private def gridSq (d : ℕ) {t : ℕ} (a b : Fin d → Fin t) : ℕ :=
  ∑ i, Nat.dist (a i).val (b i).val ^ 2
private lemma natCastDist_eq (x y : ℕ) :
    dist (x : ℝ) y = (Nat.dist x y : ℝ) := by
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hxy))]
    rw [Nat.dist_eq_sub_of_le hxy, Nat.cast_sub hxy]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hyx))]
    rw [Nat.dist_eq_sub_of_le_right hyx, Nat.cast_sub hyx]
private lemma gridPoint_dist (d t : ℕ) (a b : Fin d → Fin t) :
    dist (gridPoint d t a) (gridPoint d t b) = Real.sqrt (gridSq d a b : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  unfold gridSq
  change (∑ i ∈ (Finset.univ : Finset (Fin d)),
      dist ((a i).val : ℝ) ((b i).val : ℝ) ^ 2) =
    ((∑ i ∈ (Finset.univ : Finset (Fin d)), Nat.dist (a i).val (b i).val ^ 2 : ℕ) : ℝ)
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_pow, natCastDist_eq]
private lemma gridSq_le (d t : ℕ) (a b : Fin d → Fin t) : gridSq d a b ≤ d * t ^ 2 := by
  unfold gridSq
  calc
    (∑ i, Nat.dist (a i).val (b i).val ^ 2) ≤ ∑ _i : Fin d, t ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hdist : Nat.dist (a i).val (b i).val ≤ t := by
        unfold Nat.dist
        omega
      exact (pow_le_pow_left' hdist 2)
    _ = d * t ^ 2 := by simp
private lemma gridSet_card (d t : ℕ) : (gridSet d t).card = t ^ d := by
  classical
  rw [gridSet, Finset.card_image_of_injective _ (gridPoint_injective d t)]
  simp
private lemma gridSet_distinctDistances_le (d t : ℕ) :
    distinctDistances (gridSet d t) ≤ d * t ^ 2 + 1 := by
  classical
  let vals : Finset ℝ := (Finset.range (d * t ^ 2 + 1)).image
    (fun k : ℕ => Real.sqrt (k : ℝ))
  have hsubset : distanceSet (gridSet d t) ⊆ vals := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨pair, hp, rfl⟩
    rcases pair with ⟨x, y⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hx, hy, hxy⟩
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨gridSq d a b, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (gridSq_le d t a b)
    · exact (gridPoint_dist d t a b).symm
  change (distanceSet (gridSet d t)).card ≤ d * t ^ 2 + 1
  calc
    (distanceSet (gridSet d t)).card ≤ vals.card := Finset.card_le_card hsubset
    _ ≤ (Finset.range (d * t ^ 2 + 1)).card := Finset.card_image_le
    _ = d * t ^ 2 + 1 := Finset.card_range _
private noncomputable def gridRoot (d n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
private lemma gridRoot_nonneg (d n : ℕ) : 0 ≤ gridRoot d n := by
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _
private lemma gridRoot_one_le (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    1 ≤ gridRoot d n := by
  apply Real.one_le_rpow
  · exact_mod_cast (show 1 ≤ n by omega)
  · have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
    positivity
private lemma gridRoot_rpow (d n : ℕ) (hd : 1 ≤ d) :
    gridRoot d n ^ (d : ℝ) = (n : ℝ) := by
  rw [gridRoot, ← Real.rpow_mul (Nat.cast_nonneg n)]
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hd))
  have heq : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp
  rw [heq, Real.rpow_one]
private lemma gridRoot_sq (d n : ℕ) (hd : 1 ≤ d) :
    gridRoot d n ^ 2 = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  rw [← Real.rpow_natCast, gridRoot, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hd))
  field_simp
  norm_num
private noncomputable def gridWidth (d n : ℕ) : ℕ := Nat.ceil (gridRoot d n)
private lemma gridWidth_lower (d n : ℕ) : gridRoot d n ≤ (gridWidth d n : ℝ) := by
  exact Nat.le_ceil _
private lemma gridWidth_le_two_root (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (gridWidth d n : ℝ) ≤ 2 * gridRoot d n := by
  have hceil := Nat.ceil_lt_add_one (gridRoot_nonneg d n)
  have hroot := gridRoot_one_le d n hd hn
  unfold gridWidth at hceil ⊢
  linarith
private lemma gridWidth_card_lower (d n : ℕ) (hd : 1 ≤ d) :
    n ≤ gridWidth d n ^ d := by
  have hpow := Real.rpow_le_rpow (gridRoot_nonneg d n) (gridWidth_lower d n) (by positivity :
    0 ≤ (d : ℝ))
  rw [gridRoot_rpow d n hd] at hpow
  have hreal : (n : ℝ) ≤ (gridWidth d n : ℝ) ^ d := by
    simpa only [Real.rpow_natCast] using hpow
  exact_mod_cast hreal
private lemma gridWidth_square_bound (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (gridWidth d n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  have hwidth := gridWidth_le_two_root d n hd hn
  have hsq : (gridWidth d n : ℝ) ^ 2 ≤ (2 * gridRoot d n) ^ 2 := by
    have hsum : 0 ≤ 2 * gridRoot d n + (gridWidth d n : ℝ) :=
      (add_nonneg) (mul_nonneg (by norm_num) (gridRoot_nonneg d n)) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hwidth) hsum]
  nlinarith [gridRoot_sq d n hd]
theorem upper_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧
        (distinctDistances P : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  refine ⟨8 * (d : ℝ), by positivity, ?_⟩
  intro n hn
  let t := gridWidth d n
  let G := gridSet d t
  have ht : n ≤ t ^ d := by
    simpa [t] using gridWidth_card_lower d n hd
  have hGcard : n ≤ G.card := by
    rw [gridSet_card]
    exact ht
  obtain ⟨P, hPG, hPcard⟩ := Finset.exists_subset_card_eq hGcard
  refine ⟨P, hPcard, ?_⟩
  have hdist : distinctDistances P ≤ d * t ^ 2 + 1 := by
    calc
      distinctDistances P ≤ distinctDistances G := by
        change (distanceSet P).card ≤ (distanceSet G).card
        exact Finset.card_mono (Finset.image_mono _ (Finset.offDiag_mono hPG))
      _ ≤ d * t ^ 2 + 1 := by
        exact gridSet_distinctDistances_le d t
  have hcount : (distinctDistances P : ℝ) ≤ (d * t ^ 2 + 1 : ℝ) := by
    exact_mod_cast hdist
  have hdreal : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have ht1 : 1 ≤ (t : ℝ) := by
    have hroot := gridRoot_one_le d n hd hn
    exact hroot.trans (by simpa [t] using gridWidth_lower d n)
  have hfactor : (d * t ^ 2 + 1 : ℝ) ≤ 2 * (d : ℝ) * (t : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdreal) (sq_nonneg (t : ℝ))]
  have hwidthsq := gridWidth_square_bound d n hd hn
  calc
    (distinctDistances P : ℝ) ≤ (d * t ^ 2 + 1 : ℝ) := hcount
    _ ≤ 2 * (d : ℝ) * (t : ℝ) ^ 2 := hfactor
    _ ≤ (8 * (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      calc
        2 * (d : ℝ) * (t : ℝ) ^ 2 ≤ 2 * (d : ℝ) *
            (4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
          gcongr
        _ = (8 * (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by ring
end DistinctDistances
end

-- DistinctDistances.OAIInterface.Distances
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.OAIInterface
theorem failure_gives_regime {d : ℕ} (hd : 3 ≤ d)
    (hfail : ¬ ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ P.card →
        c * (P.card : ℝ) ^ (2 / (d : ℝ)) ≤ (distinctDistances P : ℝ)) :
    ∃ P : ℕ → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ k, 2 ≤ (P k).card) ∧
      Tendsto (fun k => (P k).card) atTop atTop ∧
      Tendsto (fun k => (1 + (distinctDistances (P k) : ℝ)) /
        ((P k).card : ℝ) ^ (2 / (d : ℝ))) atTop (𝓝 0) := by
  exact OAI.ErdosDistinctDistances.failure_gives_regime hd hfail
end DistinctDistances.OAIInterface
end

-- DistinctDistances.Framework.Regime
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances
noncomputable section
abbrev RPoint (d : ℕ) := EuclideanSpace ℝ (Fin d)
def LowerBound (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (RPoint d), 2 ≤ P.card →
    c * (P.card : ℝ) ^ (2 / (d : ℝ)) ≤ (distinctDistances P : ℝ)
def IH (d : ℕ) : Prop := ∀ u : ℕ, 3 ≤ u → u < d → LowerBound u
structure Regime (d : ℕ) where
  dimension_ge_three : 3 ≤ d
  P : ℕ → Finset (RPoint d)
  card_ge_two : ∀ k, 2 ≤ (P k).card
  ratio_tendsto : Tendsto (fun k => (1 + (distinctDistances (P k) : ℝ)) /
    ((P k).card : ℝ) ^ (2 / (d : ℝ))) atTop (𝓝 0)
  inductionHypothesis : IH d
namespace Regime
variable {d : ℕ} (r : Regime d)
def N (k : ℕ) : ℝ := (r.P k).card
def M (k : ℕ) : ℝ := 1 + (distinctDistances (r.P k) : ℝ)
def B (k : ℕ) : ℝ := r.N k ^ (1 / (d : ℝ))
def A (k : ℕ) : ℝ := r.N k ^ (2 / (d : ℝ))
noncomputable def D (k : ℕ) : ℕ := ⌊r.A k⌋₊
theorem N_ge_two (k : ℕ) : 2 ≤ r.N k := by
  dsimp [N]
  exact_mod_cast r.card_ge_two k
theorem N_pos (k : ℕ) : 0 < r.N k := lt_of_lt_of_le (by norm_num) (r.N_ge_two k)
theorem M_ge_two (k : ℕ) : 2 ≤ r.M k := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (r.card_ge_two k)
  have hmem : dist p q ∈ distanceSet (r.P k) := by
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩
  have hcard : 1 ≤ distinctDistances (r.P k) :=
    Finset.card_pos.mpr ⟨dist p q, hmem⟩
  have : (1 : ℝ) ≤ (distinctDistances (r.P k) : ℝ) := by exact_mod_cast hcard
  dsimp [M]
  linarith
theorem A_pos (k : ℕ) : 0 < r.A k := Real.rpow_pos_of_pos (r.N_pos k) _
theorem B_pos (k : ℕ) : 0 < r.B k := Real.rpow_pos_of_pos (r.N_pos k) _
theorem A_eq_B_sq (k : ℕ) : r.A k = r.B k ^ 2 := by
  rw [A, B, ← Real.rpow_natCast, ← Real.rpow_mul (r.N_pos k).le]
  congr 1
  push_cast
  ring
theorem M_div_A_tendsto : Tendsto (fun k => r.M k / r.A k) atTop (𝓝 0) :=
  r.ratio_tendsto
theorem N_tendsto : Tendsto r.N atTop atTop := by
  have hd : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d by have := r.dimension_ge_three; omega)
  have hexp : 2 / (d : ℝ) ≤ 1 := by
    apply (div_le_one hd).mpr
    exact_mod_cast (show 2 ≤ d by have := r.dimension_ge_three; omega)
  have hAN (k : ℕ) : r.A k ≤ r.N k :=
    Real.rpow_le_self_of_one_le (by linarith [r.N_ge_two k]) hexp
  refine tendsto_atTop.2 fun b => ?_
  let C : ℝ := max b 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hsmall := r.M_div_A_tendsto.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / C by positivity))
  filter_upwards [hsmall] with k hk
  have hlt : r.M k < r.A k / C := by
    simpa only [one_div, mul_comm, div_eq_mul_inv, one_mul] using
      (div_lt_iff₀ (r.A_pos k)).mp hk
  have hCA : C < r.A k := by
    have hCA' := (lt_div_iff₀ hC).mp (lt_of_le_of_lt
      (show (1 : ℝ) ≤ r.M k by linarith [r.M_ge_two k]) hlt)
    simpa using hCA'
  exact (le_max_left b 1).trans (hCA.le.trans (hAN k))
theorem card_tendsto : Tendsto (fun k => (r.P k).card) atTop atTop := by
  exact tendsto_natCast_atTop_iff.mp r.N_tendsto
theorem A_tendsto : Tendsto r.A atTop atTop := by
  apply (tendsto_rpow_atTop ?_).comp r.N_tendsto
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := r.dimension_ge_three; omega)
  positivity
theorem B_tendsto : Tendsto r.B atTop atTop := by
  apply (tendsto_rpow_atTop ?_).comp r.N_tendsto
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := r.dimension_ge_three; omega)
  positivity
theorem eventually_M_le_A : ∀ᶠ k in atTop, r.M k ≤ r.A k := by
  have h := r.M_div_A_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h] with k hk
  exact le_of_lt ((div_lt_one (r.A_pos k)).mp hk)
theorem eventually_D_bounds : ∀ᶠ k in atTop,
    r.A k / 2 ≤ (r.D k : ℝ) ∧ (r.D k : ℝ) ≤ r.A k := by
  filter_upwards [r.A_tendsto.eventually (eventually_ge_atTop (2 : ℝ))] with k hk
  constructor
  · have hfloor := Nat.lt_floor_add_one (r.A k)
    dsimp [D]
    linarith
  · exact Nat.floor_le (r.A_pos k).le
def comp (φ : ℕ → ℕ) (hφ : StrictMono φ) : Regime d where
  dimension_ge_three := r.dimension_ge_three
  P := fun k => r.P (φ k)
  card_ge_two := fun k => r.card_ge_two (φ k)
  ratio_tendsto := r.ratio_tendsto.comp hφ.tendsto_atTop
  inductionHypothesis := r.inductionHypothesis
@[simp] theorem comp_P (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) :
    (r.comp φ hφ).P k = r.P (φ k) := rfl
@[simp] theorem comp_N (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) :
    (r.comp φ hφ).N k = r.N (φ k) := rfl
@[simp] theorem comp_M (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) :
    (r.comp φ hφ).M k = r.M (φ k) := rfl
@[simp] theorem comp_A (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) :
    (r.comp φ hφ).A k = r.A (φ k) := rfl
@[simp] theorem comp_B (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) :
    (r.comp φ hφ).B k = r.B (φ k) := rfl
@[simp] theorem comp_D (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) :
    (r.comp φ hφ).D k = r.D (φ k) := rfl
structure Window where
  s : ℕ → ℝ
  grows : Tendsto s atTop atTop
  le_logB : ∀ᶠ k in atTop, s k ≤ Real.log (r.B k)
def Window.comp (w : r.Window) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (r.comp φ hφ).Window where
  s := fun k => w.s (φ k)
  grows := w.grows.comp hφ.tendsto_atTop
  le_logB := hφ.tendsto_atTop.eventually w.le_logB
theorem precludes_lowerBound (r : Regime d) : ¬ LowerBound d := by
  rintro ⟨c, hc, hb⟩
  have hcle : c ≤ 0 := ge_of_tendsto' r.M_div_A_tendsto fun k => by
    apply (le_div_iff₀ (r.A_pos k)).mpr
    have h := hb (r.P k) (r.card_ge_two k)
    dsimp [M, A, N]
    linarith
  exact (not_le_of_gt hc) hcle
end Regime
theorem failure_gives_regime {d : ℕ} (hd : 3 ≤ d) (hIH : IH d)
    (hfail : ¬ LowerBound d) : Nonempty (Regime d) := by
  obtain ⟨P, hP, _, hlim⟩ := OAIInterface.failure_gives_regime hd hfail
  exact ⟨⟨hd, P, hP, hlim, hIH⟩⟩
end
end DistinctDistances
end

-- DistinctDistances.TrackE.Basic
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
def Mcount {d : ℕ} (P : Finset (RPoint d)) : ℝ := (distinctDistances P : ℝ) + 1
def Ascale (d N : ℕ) : ℝ := (N : ℝ) ^ ((2 : ℝ) / (d : ℝ))
def Bscale (d N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
def testDegree (d N : ℕ) : ℕ := ⌊Ascale d N⌋₊
def cplx {d : ℕ} (v : RPoint d) : Fin d → ℂ := fun i => ((v i : ℝ) : ℂ)
def restrictionMap {σ : Type*} (T : Set (σ → ℂ)) (D : ℕ) :
    MvPolynomial.restrictTotalDegree σ ℂ D →ₗ[ℂ] (T → ℂ) :=
  LinearMap.pi fun x : T =>
    (MvPolynomial.aeval (x : σ → ℂ)).toLinearMap.comp
      (MvPolynomial.restrictTotalDegree σ ℂ D).subtype
def restrictionRank {σ : Type*} (T : Set (σ → ℂ)) (D : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.range (restrictionMap T D))
def homEval (d D : ℕ) (v : Fin d → ℂ) :
    Module.Dual ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ D) :=
  (MvPolynomial.aeval v).toLinearMap.comp (MvPolynomial.homogeneousSubmodule (Fin d) ℂ D).subtype
section Stars
variable {d : ℕ}
def IsSymmSelection (P : Finset (RPoint d)) (S : Finset (RPoint d × RPoint d)) : Prop :=
  S ⊆ P.offDiag ∧ ∀ e ∈ S, e.swap ∈ S
open Classical in
def star (S : Finset (RPoint d × RPoint d)) (p : RPoint d) : Finset (RPoint d) :=
  (S.filter fun e => e.1 = p).image Prod.snd
def starRank (D : ℕ) (p : RPoint d) (T : Finset (RPoint d)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ
    (Set.range fun q : T => homEval d D (cplx ((q : RPoint d) - p))))
def IndependentStar (D : ℕ) (p : RPoint d) (T : Finset (RPoint d)) : Prop :=
  LinearIndependent ℂ (fun q : T => homEval d D (cplx ((q : RPoint d) - p)))
end Stars
end
end DistinctDistances
end

-- OAI.NumberTheory.PiExponent.Analysis.ColonSeriesTelescope
noncomputable section
namespace OAI
namespace PiExponentJets.W64
open scoped BigOperators
local instance ddLocal31x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k]
noncomputable def iteratedColon (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    ℕ → Ideal (MvPolynomial σ k)
  | 0 => I
  | n+1 => (iteratedColon I f n).colon {f}
@[simp] theorem iteratedColon_zero (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    iteratedColon I f 0 = I := rfl
@[simp] theorem iteratedColon_succ (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k)
    (n : ℕ) : iteratedColon I f (n+1) = (iteratedColon I f n).colon {f} := rfl
theorem iteratedColon_homogeneous (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    (iteratedColon I f n).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  induction n with
  | zero => exact hI
  | succ n ih => exact PiExponentJets.W22.homogeneous_colon_singleton _ ih hf
variable [Finite σ]
theorem iteratedColon_series_telescope (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1) (m : ℕ) :
    sectionHilbertSeries I =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j *
        sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f j)) +
      PowerSeries.X ^ m * sectionHilbertSeries (iteratedColon I f m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := sectionHilbertSeries_colon_step (iteratedColon I f m)
      (iteratedColon_homogeneous I hI f hf m) f hf
    simp only [pow_one, ← iteratedColon_succ] at hs
    rw [ih, hs, Finset.sum_range_succ, pow_succ]
    ring
theorem stableColon_series (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1)
    (hstable : I.colon {f} = I) :
    sectionHilbertSeries I = sectionHilbertSeries (Ideal.span {f} ⊔ I) *
      (PowerSeries.invOneSubPow ℤ 1).val := by
  have hs := sectionHilbertSeries_colon_step I hI f hf
  rw [hstable, pow_one] at hs
  have he : (1 - PowerSeries.X) * sectionHilbertSeries I =
      sectionHilbertSeries (Ideal.span {f} ⊔ I) := by
    linear_combination hs
  have hunit : (1 - (PowerSeries.X : PowerSeries ℤ)) *
      (PowerSeries.invOneSubPow ℤ 1).val = 1 := by
    rw [← pow_one (1 - (PowerSeries.X : PowerSeries ℤ)),
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℤ 1).inv_val
  calc
    sectionHilbertSeries I = ((1-PowerSeries.X) * sectionHilbertSeries I) *
        (PowerSeries.invOneSubPow ℤ 1).val := by
          rw [mul_right_comm, hunit, one_mul]
    _ = _ := by rw [he]
theorem stabilized_iteratedColon_series (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1) (m : ℕ)
    (hstable : iteratedColon I f (m+1) = iteratedColon I f m) :
    sectionHilbertSeries I =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j *
        sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f j)) +
      PowerSeries.X ^ m *
        (sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f m) *
          (PowerSeries.invOneSubPow ℤ 1).val) := by
  rw [iteratedColon_series_telescope I hI f hf m,
    stableColon_series (iteratedColon I f m)
      (iteratedColon_homogeneous I hI f hf m) f hf hstable]
end PiExponentJets.W64
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertDenominatorReduction
noncomputable section
namespace OAI
namespace PiExponentJets.W64
open scoped BigOperators
local instance ddLocal32x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]
noncomputable def colonHilbertNumerator (P : ℕ → Polynomial ℤ) (m : ℕ) : Polynomial ℤ :=
  (∑ j ∈ Finset.range m, Polynomial.X ^ j * P j) * (1 - Polynomial.X) +
    Polynomial.X ^ m * P m
theorem stabilized_colon_polynomial_numerator
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1) (m r : ℕ)
    (hstable : iteratedColon I f (m+1) = iteratedColon I f m)
    (P : ℕ → Polynomial ℤ)
    (hP : ∀ j : ℕ, sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f j) =
      (P j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ r).val) :
    sectionHilbertSeries I = (colonHilbertNumerator P m : PowerSeries ℤ) *
      (PowerSeries.invOneSubPow ℤ (r+1)).val := by
  have hu : (PowerSeries.invOneSubPow ℤ r).val =
      (1-PowerSeries.X) * (PowerSeries.invOneSubPow ℤ (r+1)).val := by
    symm
    simpa only [pow_one, Nat.add_comm] using
      PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ r 1
  have hv : (PowerSeries.invOneSubPow ℤ r).val * (PowerSeries.invOneSubPow ℤ 1).val =
      (PowerSeries.invOneSubPow ℤ (r+1)).val := by
    rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add]
  rw [stabilized_iteratedColon_series I hI f hf m hstable]
  simp_rw [hP]
  have hsum : (∑ j ∈ Finset.range m,
      PowerSeries.X ^ j * ((P j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ r).val)) =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j * (P j : PowerSeries ℤ)) *
        (PowerSeries.invOneSubPow ℤ r).val := by
    simp only [Finset.sum_mul, mul_assoc]
  rw [hsum, mul_assoc (P m : PowerSeries ℤ), hv, hu]
  have hcoe : (colonHilbertNumerator P m : PowerSeries ℤ) =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j * (P j : PowerSeries ℤ)) *
        (1-PowerSeries.X) + PowerSeries.X ^ m * (P m : PowerSeries ℤ) := by
    change Polynomial.coeToPowerSeries.ringHom
      ((∑ j ∈ Finset.range m, Polynomial.X ^ j * P j) * (1-Polynomial.X) +
        Polynomial.X ^ m * P m) = _
    rw [map_add, map_mul, map_sum]
    simp only [map_mul, map_sub, map_pow, map_one]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [hcoe]
  ring
end PiExponentJets.W64
end OAI
end

-- OAI.NumberTheory.PiExponent.Polynomials.HomogeneousHilbertExistence
noncomputable section
namespace OAI
namespace PiExponentJets.W64
universe u v
local instance ddLocal36x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k : Type v} [Field k]
theorem iteratedColon_eq_colon_power {σ : Type u} [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) (n : ℕ) :
    iteratedColon I f n = I.colon {f^n} := by
  induction n with
  | zero => simp only [iteratedColon_zero, PiExponentJets.W06.colon_pow_zero]
  | succ n ih => rw [iteratedColon_succ, ih, PiExponentJets.W06.colon_pow_succ]
theorem sectionHilbertSeries_rename {σ τ : Type u} [Finite σ] [Finite τ]
    (e : σ ≃ τ) (I : Ideal (MvPolynomial σ k)) :
    sectionHilbertSeries I =
      sectionHilbertSeries (I.map (MvPolynomial.rename e).toRingHom) := by
  ext n
  simp only [coeff_sectionHilbertSeries,
    PiExponentSiegel.W08.renameQuotientSection_finrank e I n]
theorem sectionHilbertSeries_coordinate {σ : Type u} [Finite σ]
    (I : Ideal (MvPolynomial (Option σ) k)) (hX : MvPolynomial.X none ∈ I) :
    sectionHilbertSeries I =
      sectionHilbertSeries (PiExponentSiegel.W08.coordinateImageIdeal I) := by
  ext n
  simp only [coeff_sectionHilbertSeries,
    PiExponentSiegel.W08.coordinateQuotientSection_finrank I hX n]
theorem exists_homogeneous_hilbert_numerator
    (σ : Type u) [Fintype σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ P : Polynomial ℤ, sectionHilbertSeries I =
      (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val := by
  classical
  refine Fintype.induction_empty_option
    (P := fun τ _ => ∀ J : Ideal (MvPolynomial τ k),
      J.IsHomogeneous (MvPolynomial.homogeneousSubmodule τ k) →
      ∃ P : Polynomial ℤ, sectionHilbertSeries J =
        (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card τ)).val)
    ?_ ?_ ?_ σ I hI
  · intro α β _ e ih J hJ
    let : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨P, hP⟩ := ih (J.map (MvPolynomial.rename e.symm).toRingHom)
      (PiExponentSiegel.W08.renameImageIdeal_homogeneous e.symm J hJ)
    refine ⟨P, ?_⟩
    rw [sectionHilbertSeries_rename e.symm J]
    simpa only [Fintype.card_congr e] using hP
  · intro J _
    exact exists_hilbert_numerator_no_variables (by simp) J
  · intro α _ ih J hJ
    let f : MvPolynomial (Option α) k := MvPolynomial.X none
    have hf : f.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k none
    obtain ⟨m, hm⟩ := PiExponentJets.W06.exists_colon_pow_stable J f
    have hstable : iteratedColon J f (m+1) = iteratedColon J f m := by
      simpa only [iteratedColon_eq_colon_power] using hm
    let Jlower : ℕ → Ideal (MvPolynomial (Option α) k) :=
      fun j => Ideal.span {f} ⊔ iteratedColon J f j
    have hlower : ∀ j, (Jlower j).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Option α) k) := by
      intro j
      apply Ideal.IsHomogeneous.sup
      · apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Option α) k)
        intro g hg
        obtain rfl := Set.mem_singleton_iff.mp hg
        exact ⟨1, hf⟩
      · exact iteratedColon_homogeneous J hJ f hf j
    have hX : ∀ j, MvPolynomial.X none ∈ Jlower j := by
      intro j
      have hinc : Ideal.span {f} ≤ Jlower j := le_sup_left
      exact hinc (Ideal.subset_span (Set.mem_singleton f))
    choose P hP using fun j => ih (PiExponentSiegel.W08.coordinateImageIdeal (Jlower j))
      (PiExponentSiegel.W08.coordinateImageIdeal_homogeneous (Jlower j) (hlower j))
    have hseries : ∀ j, sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon J f j) =
        (P j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card α)).val := by
      intro j
      rw [show Ideal.span {f} ⊔ iteratedColon J f j = Jlower j from rfl,
        sectionHilbertSeries_coordinate (Jlower j) (hX j)]
      exact hP j
    refine ⟨colonHilbertNumerator P m, ?_⟩
    simpa only [Fintype.card_option] using
      stabilized_colon_polynomial_numerator J hJ f hf m (Fintype.card α) hstable P hseries
end PiExponentJets.W64
end OAI
end

-- OAI.NumberTheory.PiExponent.Polynomials.HomogeneousHilbertPolynomial
noncomputable section
namespace OAI
namespace PiExponentJets.W64
universe u v
local instance ddLocal37x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k : Type v} [Field k]
theorem rational_hilbert_numerator {σ : Type u} [Fintype σ]
    (I : Ideal (MvPolynomial σ k)) (P : Polynomial ℤ)
    (hP : sectionHilbertSeries I =
      (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val) :
    rationalSectionHilbertSeries I =
      ((P.map (Int.castRingHom ℚ)) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ (Fintype.card σ)).val := by
  rw [rationalSectionHilbertSeries, hP, map_mul, map_int_invOneSubPow,
    ← Polynomial.polynomial_map_coe]
theorem exists_homogeneous_hilbert_polynomial
    (σ : Type u) [Fintype σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨P, hP⟩ := exists_homogeneous_hilbert_numerator σ I hI
  refine ⟨Polynomial.hilbertPoly (P.map (Int.castRingHom ℚ)) (Fintype.card σ),
    (P.map (Int.castRingHom ℚ)).natDegree, ?_⟩
  intro n hn
  rw [← coeff_rationalSectionHilbertSeries, rational_hilbert_numerator I P hP]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn
theorem exists_homogeneous_hilbert_polynomial_degree_le
    (σ : Type u) [Fintype σ] (hσ : 0 < Fintype.card σ)
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) ∧
      p.natDegree ≤ Fintype.card σ - 1 := by
  obtain ⟨P, hP⟩ := exists_homogeneous_hilbert_numerator σ I hI
  refine ⟨Polynomial.hilbertPoly (P.map (Int.castRingHom ℚ)) (Fintype.card σ),
    ⟨(P.map (Int.castRingHom ℚ)).natDegree, ?_⟩,
    hilbertPolynomial_natDegree_le _ _ hσ⟩
  intro n hn
  rw [← coeff_rationalSectionHilbertSeries, rational_hilbert_numerator I P hP]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn
end PiExponentJets.W64
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeDegreeExistence
noncomputable section
namespace OAI
namespace PiExponentJets.W27
open PiExponentJets.W64
local instance ddLocal38x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
theorem exists_prime_hilbert_polynomial_degree_ge_one
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ,
      (∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection P n) : ℚ) = p.eval (n : ℚ)) ∧
      1 ≤ p.leadingCoeff * (p.natDegree.factorial : ℚ) := by
  obtain ⟨p, N, hp⟩ := exists_homogeneous_hilbert_polynomial σ P hP
  refine ⟨p, N, hp, ?_⟩
  apply prime_eventual_hilbert_degree_ge_one P i hi p (N+1)
  intro n hn
  exact (hp n (by omega)).symm
omit [Fintype σ] in
theorem quotient_eventual_hilbert_coefficient_nonneg
    (I : Ideal (MvPolynomial σ k)) (p : Polynomial ℚ) (N d : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection I n) : ℚ))
    (hd : p.natDegree ≤ d) : 0 ≤ p.coeff d * (d.factorial : ℚ) := by
  have hl : 0 ≤ p.leadingCoeff :=
    polynomial_leadingCoeff_nonneg_of_eventually_nonneg p N (by
      intro n hn
      rw [hp n hn]
      positivity)
  rcases eq_or_lt_of_le hd with heq | hlt
  · rw [← heq, ← Polynomial.leadingCoeff]
    exact mul_nonneg hl (by positivity)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
end PiExponentJets.W27
end OAI
end

-- OAI.NumberTheory.PiExponent.Polynomials.HilbertPolynomial
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
local instance ddLocal40x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
theorem polynomial_eq_of_nat_tail (p q : Polynomial ℚ) (N : ℕ)
    (h : ∀ n : ℕ, N < n → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  have hinj : Function.Injective (fun n : ℕ => ((N + 1 + n : ℕ) : ℚ)) := by
    intro a b hab
    change ((N + 1 + a : ℕ) : ℚ) = ((N + 1 + b : ℕ) : ℚ) at hab
    have hab' : N + 1 + a = N + 1 + b := by exact_mod_cast hab
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨n, rfl⟩
  exact h _ (by omega)
noncomputable def actualHP (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) : Polynomial ℚ :=
  (exists_homogeneous_hilbert_polynomial σ I hI).choose
theorem actualHP_eventually (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = (actualHP I hI).eval (n : ℚ) :=
  (exists_homogeneous_hilbert_polynomial σ I hI).choose_spec
theorem actualHP_unique (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) :
    actualHP I hI = p := by
  obtain ⟨M, hM⟩ := actualHP_eventually I hI
  apply polynomial_eq_of_nat_tail _ _ (M + N)
  intro n hn
  exact (hM n (by omega)).symm.trans (hp n (by omega))
theorem actualHP_congr {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (h : I = J) :
    actualHP I hI = actualHP J hJ := by
  subst J
  rfl
theorem actualHP_top
    (h : (⊤ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) : actualHP ⊤ h = 0 := by
  apply actualHP_unique _ h 0 0
  intro n _
  have hz : Module.finrank k (quotientSection (⊤ : Ideal (MvPolynomial σ k)) n) = 0 :=
    Module.finrank_eq_zero_of_subsingleton k _
  simp only [hz, Nat.cast_zero, Polynomial.eval_zero]
theorem actualHP_leadingCoeff_nonneg (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    0 ≤ (actualHP I hI).leadingCoeff := by
  obtain ⟨N, hN⟩ := actualHP_eventually I hI
  apply W27.polynomial_leadingCoeff_nonneg_of_eventually_nonneg _ (N + 1)
  intro n hn
  rw [← hN n (by omega)]
  positivity
theorem actualHP_natDegree_antitone {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (hIJ : I ≤ J) :
    (actualHP J hJ).natDegree ≤ (actualHP I hI).natDegree := by
  by_cases hz : actualHP J hJ = 0
  · simp only [hz, Polynomial.natDegree_zero, Nat.zero_le]
  have hpos : 0 < (actualHP J hJ).leadingCoeff :=
    lt_of_le_of_ne (actualHP_leadingCoeff_nonneg J hJ)
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hz))
  obtain ⟨NI, hNI⟩ := actualHP_eventually I hI
  obtain ⟨NJ, hNJ⟩ := actualHP_eventually J hJ
  apply W24.natDegree_le_of_eventual_polynomial_le _ _ hpos (NI + NJ + 1)
  intro n hn
  rw [← hNI n (by omega), ← hNJ n (by omega)]
  have hdim := (quotientSectionFactor I J hIJ n).finrank_range_le
  rw [LinearMap.range_eq_top.mpr (quotientSectionFactor_surjective I J hIJ n),
    finrank_top] at hdim
  exact_mod_cast hdim
theorem actualHP_colon_step (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hJ : (Ideal.span {f} ⊔ I).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hP : (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualHP I hI = actualHP (Ideal.span {f} ⊔ I) hJ +
      shiftHilbertPolynomial (actualHP (I.colon {f}) hP) d := by
  obtain ⟨NJ, hNJ⟩ := actualHP_eventually (Ideal.span {f} ⊔ I) hJ
  obtain ⟨NP, hNP⟩ := actualHP_eventually (I.colon {f}) hP
  apply actualHP_unique I hI _ (NJ + NP + d)
  exact colon_hilbert_polynomial_eventually I hI f hf _ _ NJ NP hNJ hNP
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertMultiplicityFiltration
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators
local instance ddLocal41x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
noncomputable def actualMultiplicity (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (d : ℕ) : ℚ :=
  (actualHP I hI).coeff d * (d.factorial : ℚ)
theorem actualMultiplicity_congr {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (h : I = J) (d : ℕ) :
    actualMultiplicity I hI d = actualMultiplicity J hJ d := by
  unfold actualMultiplicity
  rw [actualHP_congr hI hJ h]
theorem actualMultiplicity_nonneg (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (d : ℕ)
    (hd : (actualHP I hI).natDegree ≤ d) : 0 ≤ actualMultiplicity I hI d := by
  obtain ⟨N, hN⟩ := actualHP_eventually I hI
  exact W27.quotient_eventual_hilbert_coefficient_nonneg I (actualHP I hI) (N+1) d
    (fun n hn => (hN n (by omega)).symm) hd
theorem actualMultiplicity_top
    (h : (⊤ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) (d : ℕ) :
    actualMultiplicity ⊤ h d = 0 := by
  simp only [actualMultiplicity, actualHP_top h, Polynomial.coeff_zero, zero_mul]
theorem actualMultiplicity_cyclic_step
    (I J : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {s : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous s)
    (hstep : J = I ⊔ Ideal.span {f})
    (hP : (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (d : ℕ) (hd : (actualHP (I.colon {f}) hP).natDegree ≤ d) :
    actualMultiplicity I hI d =
      actualMultiplicity J hJ d + actualMultiplicity (I.colon {f}) hP d := by
  have hJs : (Ideal.span {f} ⊔ I).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by
    simpa only [hstep, sup_comm] using hJ
  have heq : Ideal.span {f} ⊔ I = J := (sup_comm _ _).trans hstep.symm
  unfold actualMultiplicity
  rw [actualHP_colon_step I hI f hf hJs hP, Polynomial.coeff_add,
    shiftHilbertPolynomial_top_coeff _ _ d hd, add_mul,
    actualHP_congr hJs hJ heq]
theorem rational_filtration_telescope (U V : ℕ → ℚ) :
    ∀ n : ℕ, (∀ i < n, U i = U (i+1) + V i) →
      U 0 = (∑ i ∈ Finset.range n, V i) + U n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hs
    have hprev := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rw [hprev, hs n (Nat.lt_succ_self n), Finset.sum_range_succ]
    ring
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.Geometry.ProperHypersurfaceHilbert
noncomputable section
namespace OAI
namespace PiExponentJets.W64
local instance ddLocal111x3z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]
omit [Finite σ] in
theorem prime_quotient_right_regular (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hfP : f ∉ P) :
    IsRightRegular (Ideal.Quotient.mk P f) := by
  have hf0 : Ideal.Quotient.mk P f ≠ 0 := by
    intro hz
    exact hfP (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  intro x y hxy
  exact mul_right_cancel₀ hf0 hxy
theorem regular_hypersurface_polynomial_eventually
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f))
    (p : Polynomial ℚ) (N : ℕ)
    (hP : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) :
    ∀ n : ℕ, N+d < n →
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) =
        (p-shiftHilbertPolynomial p d).eval (n : ℚ) := by
  intro n hn
  have hdn : d ≤ n := by omega
  have hnP : N < n := by omega
  have hnshift : N < n-d := by omega
  have h := regular_hilbert_step I hI f hf hreg (n-d)
  rw [Nat.sub_add_cancel hdn] at h
  have hc : (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) +
      (Module.finrank k (quotientSection I (n-d)) : ℚ) =
      (Module.finrank k (quotientSection I n) : ℚ) := by
    exact_mod_cast h
  rw [hP n hnP, hP (n-d) hnshift] at hc
  rw [Polynomial.eval_sub, shiftHilbertPolynomial_eval p d n hdn]
  exact eq_sub_of_add_eq hc
theorem prime_hypersurface_actual_hilbert_degree
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d)
    (p : Polynomial ℚ) (N s : ℕ)
    (hp : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection P n) : ℚ) = p.eval (n : ℚ))
    (hdegree : p.natDegree = s+1) :
    ∃ q : Polynomial ℚ,
      (∃ M : ℕ, ∀ n : ℕ, M < n →
        (Module.finrank k (quotientSection (Ideal.span {f} ⊔ P) n) : ℚ) = q.eval (n : ℚ)) ∧
      q.natDegree = s ∧
      q.leadingCoeff * (q.natDegree.factorial : ℚ) =
        (d : ℚ) * (p.leadingCoeff * (p.natDegree.factorial : ℚ)) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  refine ⟨p-Polynomial.taylor (-(d : ℚ)) p, ⟨N+d, ?_⟩,
    (PiExponentJets.W27.backward_difference_degree_and_leading p s hdegree (d : ℚ) hdq).1,
    PiExponentJets.W27.backward_difference_multiplicity p s hdegree (d : ℚ) hdq⟩
  intro n hn
  rw [PiExponentJets.W27.backward_difference_eq_comp]
  exact regular_hypersurface_polynomial_eventually P hP f hf
    (prime_quotient_right_regular P f hfP) p N hp n hn
end PiExponentJets.W64
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.NormMap
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
noncomputable def normMap (K : PreAbstractSimplicialComplex V) (e : V ≃ V) :
    Chain K →ₗ[F₂] Chain K := LinearMap.id + mapChains K K e
lemma normMap_eq (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) :
    normMap K e = SmithTheory.involutionNorm (faceEquiv K e he) := by
  unfold normMap SmithTheory.involutionNorm
  rw [mapChains_equiv K e he]
lemma boundary_normMap (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s ∈ K, s.image e ∈ K) :
    (boundary K).comp (normMap K e) = (normMap K e).comp (boundary K) := by
  unfold normMap
  rw [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_id, LinearMap.id_comp,
    mapChains_boundary K K e he]
lemma augmentation_normMap (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s ∈ K, s.image e ∈ K) :
    (augmentation K).comp (normMap K e) = 0 := by
  unfold normMap
  rw [LinearMap.comp_add, LinearMap.comp_id, mapChains_augmentation K K e he]
  ext c
  exact CharTwo.add_self_eq_zero _
lemma antipodal_tower_augmentation_zero (K : PreAbstractSimplicialComplex V)
    (e : V ≃ V) (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (hi : Function.Involutive e)
    (hfree : ∀ s ∈ K, s.image e ≠ s)
    (n : ℕ) (c : ℕ → Chain K)
    (htower : ∀ i < n, boundary K (c (i+1)) = normMap K e (c i))
    (htop : normMap K e (c n) = 0) : augmentation K (c 0) = 0 := by
  apply SmithTheory.tower_augmentation_zero (boundary K) (normMap K e)
    (boundary_sq K) (boundary_normMap K e (fun s hs => (he s).mp hs))
    _ n (augmentation K) (augmentation_normMap K e (fun s hs => (he s).mp hs))
    (augmentation_boundary K) c htower htop
  rw [normMap_eq K e he]
  exact SmithTheory.involutionNorm_exact _ (faceEquiv_involutive K e he hi)
    (faceEquiv_free K e he hfree)
noncomputable def degreeChains (K : PreAbstractSimplicialComplex V) (d : ℕ) :
    Submodule F₂ (Chain K) := Finsupp.supported F₂ F₂ {s | s.val.card = d}
omit [DecidableEq V] in
lemma simplex_mem_degree (K : PreAbstractSimplicialComplex V) {s : Finset V}
    (hs : s ∈ K) : simplex K s ∈ degreeChains K s.card := by
  rw [simplex_of_mem K hs]
  exact Finsupp.single_mem_supported _ _ rfl
omit [DecidableEq V] [DecidableEq W] in
lemma grade_map (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
    (T : Chain K →ₗ[F₂] Chain L) (d e : ℕ)
    (hT : ∀ s ∈ K, s.card = d → T (simplex K s) ∈ degreeChains L e) :
    degreeChains K d ≤ (degreeChains L e).comap T := by
  rw [degreeChains, Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  change T (Finsupp.single s 1) ∈ degreeChains L e
  rw [← simplex_of_mem K s.property]
  exact hT s.val s.property hs
omit [DecidableEq V] in
lemma mapChains_degree (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
    (f : V → W) (hf : ∀ s ∈ K, s.image f ∈ L) (d : ℕ) :
    degreeChains K d ≤ (degreeChains L d).comap (mapChains K L f) := by
  apply grade_map K L _ d d
  intro s hs hd
  rw [mapChains_simplex K L f hs, mapSimplex]
  split_ifs with hh
  · rw [← hd, ← hh]
    exact simplex_mem_degree L (hf s hs)
  · exact Submodule.zero_mem _
omit [DecidableEq V] in
lemma degreeChains_eq_bot_of_card_bound (K : PreAbstractSimplicialComplex V) (d : ℕ)
    (hK : ∀ s ∈ K, s.card < d) : degreeChains K d = ⊥ := by
  apply eq_bot_iff.mpr
  intro c hc
  apply Finsupp.ext
  intro s
  have hne : s.val.card ≠ d := ne_of_lt (hK s.val s.property)
  exact (Finsupp.mem_supported' F₂ c).mp hc s hne
omit [DecidableEq V] in
lemma augmentation_eq_zero_of_degree (K : PreAbstractSimplicialComplex V) (d : ℕ)
    (hd : d ≠ 1) {c : Chain K} (hc : c ∈ degreeChains K d) : augmentation K c = 0 := by
  have hle : degreeChains K d ≤ LinearMap.ker (augmentation K) := by
    rw [degreeChains, Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    change augmentation K (Finsupp.single s 1) = 0
    rw [← simplex_of_mem K s.property, augmentation_simplex K s.property]
    simp [show s.val.card ≠ 1 by simpa only [Set.mem_ofPred_eq] using hs ▸ hd]
  exact hle hc
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.MemSupportSimplex
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
omit [DecidableEq V] in
lemma mem_support_simplex (K : PreAbstractSimplicialComplex V) (s : Finset V)
    (t : {s : Finset V // s ∈ K}) :
    t ∈ (simplex K s).support ↔ t.val = s := by
  classical
  by_cases hs : s ∈ K
  · rw [simplex_of_mem K hs, Finsupp.support_single _ one_ne_zero]
    simp only [Finset.mem_singleton, Subtype.ext_iff]
  · simp only [simplex, dite_eq_right hs, Finsupp.support_zero, Finset.notMem_empty, false_iff]
    intro he
    exact hs (he ▸ t.property)
omit [DecidableEq V] [DecidableEq W] in
lemma support_linearMap (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
    (T : Chain K →ₗ[F₂] Chain L) (c : Chain K)
    {t : {s : Finset W // s ∈ L}} (ht : t ∈ (T c).support) :
    ∃ s ∈ c.support, t ∈ (T (simplex K s.val)).support := by
  classical
  by_contra hn
  push Not at hn
  have hh : (T c) t = 0 := by
    conv_lhs => rw [chain_eq_sum K c]
    rw [map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hn s hs), smul_zero]
  exact (Finsupp.mem_support_iff.mp ht) hh
lemma support_cone (K : PreAbstractSimplicialComplex V) (a : V) (c : Chain K)
    {t : {s : Finset V // s ∈ K}} (ht : t ∈ (cone K a c).support) :
    ∃ s ∈ c.support, a ∉ s.val ∧ t.val = insert a s.val := by
  obtain ⟨s, hs, ht⟩ := support_linearMap K K (cone K a) c ht
  rw [cone_simplex K a s.property] at ht
  split_ifs at ht with ha
  · simp at ht
  · exact ⟨s, hs, ha, (mem_support_simplex K _ t).mp ht⟩
lemma cone_degree (K : PreAbstractSimplicialComplex V) (a : V) (d : ℕ) :
    degreeChains K d ≤ (degreeChains K (d+1)).comap (cone K a) := by
  intro c hc t ht
  obtain ⟨s, hs, ha, he⟩ := support_cone K a c ht
  change t.val.card = d+1
  rw [he, Finset.card_insert_of_notMem ha, hc hs]
end BorsukNine.SimplicialChains
end OAI
end

-- DistinctDistances.Framework.Asymptotics
noncomputable section
open Filter
open scoped Topology BigOperators
namespace DistinctDistances.Framework
abbrev LittleO (f g : ℕ → ℝ) : Prop := Asymptotics.IsLittleO atTop f g
def UniformLittleO (ι : ℕ → Type*) (f g : (k : ℕ) → ι k → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i : ι k, |f k i| ≤ ε * |g k i|
def UniformBigO (ι : ℕ → Type*) (f g : (k : ℕ) → ι k → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ i : ι k, |f k i| ≤ C * |g k i|
def ExpLower (ι : ℕ → Type*) (U V : (k : ℕ) → ι k → ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i : ι k,
    V k i * Real.exp (-ε * s k) ≤ U k i
def ExpUpper (ι : ℕ → Type*) (U V : (k : ℕ) → ι k → ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i : ι k,
    U k i ≤ V k i * Real.exp (ε * s k)
def ExpEquivalent (ι : ℕ → Type*) (U V : (k : ℕ) → ι k → ℝ) (s : ℕ → ℝ) : Prop :=
  ExpLower ι U V s ∧ ExpUpper ι U V s
def ForFixedDensity (ι : ℕ → Type*) (mass total : (k : ℕ) → ι k → ℝ)
    (Q : (k : ℕ) → ι k → Prop) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, ∀ i : ι k,
    ρ * total k i ≤ mass k i → Q k i
def ProfileConverges {m : ℕ} (times : ℕ → Fin m → ℝ) (b : Fin m → ℝ) : Prop :=
  ∀ j, Tendsto (fun k => times k j) atTop (𝓝 (b j))
theorem littleO_iff_ratio {f g : ℕ → ℝ} (hg : ∀ᶠ k in atTop, g k ≠ 0) :
    LittleO f g ↔ Tendsto (fun k => f k / g k) atTop (𝓝 0) := by
  apply Asymptotics.isLittleO_iff_tendsto'
  filter_upwards [hg] with k hk
  exact fun h => (hk h).elim
theorem UniformBigO.comp {ι : ℕ → Type*} {f g : (k : ℕ) → ι k → ℝ}
    (hf : UniformBigO ι f g) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    UniformBigO (fun k => ι (φ k)) (fun k => f (φ k)) (fun k => g (φ k)) := by
  obtain ⟨C, hC, hbound⟩ := hf
  exact ⟨C, hC, hφ.tendsto_atTop.eventually hbound⟩
theorem ForFixedDensity.comp {ι : ℕ → Type*} {mass total : (k : ℕ) → ι k → ℝ}
    {Q : (k : ℕ) → ι k → Prop} (h : ForFixedDensity ι mass total Q)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ForFixedDensity (fun k => ι (φ k)) (fun k => mass (φ k)) (fun k => total (φ k))
      (fun k => Q (φ k)) := by
  intro ρ hρ
  exact hφ.tendsto_atTop.eventually (h ρ hρ)
theorem ProfileConverges.comp {m : ℕ} {times : ℕ → Fin m → ℝ} {b : Fin m → ℝ}
    (h : ProfileConverges times b) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ProfileConverges (fun k => times (φ k)) b := by
  exact fun j => (h j).comp hφ.tendsto_atTop
namespace UniformLittleO
variable {ι : ℕ → Type*} {f g h : (k : ℕ) → ι k → ℝ}
theorem zero (g : (k : ℕ) → ι k → ℝ) : UniformLittleO ι (fun _ _ => 0) g := by
  intro ε hε
  exact Eventually.of_forall fun k i => by simpa using mul_nonneg hε.le (abs_nonneg (g k i))
theorem mono (hf : UniformLittleO ι f g)
    (hbound : ∀ᶠ k in atTop, ∀ i, |h k i| ≤ |f k i|) : UniformLittleO ι h g := by
  intro ε hε
  filter_upwards [hf ε hε, hbound] with k hk hbk
  exact fun i => (hbk i).trans (hk i)
theorem comp (hf : UniformLittleO ι f g) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    UniformLittleO (fun k => ι (φ k)) (fun k => f (φ k)) (fun k => g (φ k)) := by
  intro ε hε
  exact hφ.tendsto_atTop.eventually (hf ε hε)
theorem select (hf : UniformLittleO ι f g) (i : (k : ℕ) → ι k) :
    LittleO (fun k => f k (i k)) (fun k => g k (i k)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hf ε hε] with k hk
  simpa only [Real.norm_eq_abs] using hk (i k)
theorem add (hf : UniformLittleO ι f h) (hg : UniformLittleO ι g h) :
    UniformLittleO ι (fun k i => f k i + g k i) h := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by linarith), hg (ε / 2) (by linarith)] with k hfk hgk
  intro i
  calc
    |f k i + g k i| ≤ |f k i| + |g k i| := abs_add_le _ _
    _ ≤ ε / 2 * |h k i| + ε / 2 * |h k i| := add_le_add (hfk i) (hgk i)
    _ = ε * |h k i| := by ring
theorem const_mul (hf : UniformLittleO ι f g) (c : ℝ) :
    UniformLittleO ι (fun k i => c * f k i) g := by
  by_cases hc : c = 0
  · simpa [hc] using zero g
  have hcabs : 0 < |c| := abs_pos.mpr hc
  intro ε hε
  filter_upwards [hf (ε / |c|) (div_pos hε hcabs)] with k hk
  intro i
  rw [abs_mul]
  calc
    |c| * |f k i| ≤ |c| * (ε / |c| * |g k i|) :=
      mul_le_mul_of_nonneg_left (hk i) (abs_nonneg c)
    _ = ε * |g k i| := by field_simp
end UniformLittleO
theorem uniformLittleO_iff_selections {ι : ℕ → Type*}
    (hne : ∀ k, Nonempty (ι k)) (f g : (k : ℕ) → ι k → ℝ) :
    UniformLittleO ι f g ↔
      ∀ i : (k : ℕ) → ι k, LittleO (fun k => f k (i k)) (fun k => g k (i k)) := by
  classical
  constructor
  · exact fun h i => h.select i
  intro h ε hε
  let pick : (k : ℕ) → ι k := fun k =>
    if hbad : ∃ i : ι k, ¬ |f k i| ≤ ε * |g k i|
    then Classical.choose hbad else Classical.choice (hne k)
  filter_upwards [(h pick).def hε] with k hk
  intro i
  by_contra hi
  have hbad : ∃ i : ι k, ¬ |f k i| ≤ ε * |g k i| := ⟨i, hi⟩
  have hpick : ¬ |f k (pick k)| ≤ ε * |g k (pick k)| := by
    simpa only [pick, dif_pos hbad] using Classical.choose_spec hbad
  exact hpick (by simpa only [Real.norm_eq_abs] using hk)
namespace ExpLower
variable {ι : ℕ → Type*} {U V W : (k : ℕ) → ι k → ℝ} {s : ℕ → ℝ}
theorem comp (h : ExpLower ι U V s) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ExpLower (fun k => ι (φ k)) (fun k => U (φ k)) (fun k => V (φ k))
      (fun k => s (φ k)) := by
  intro ε hε
  exact hφ.tendsto_atTop.eventually (h ε hε)
theorem trans (hUV : ExpLower ι U V s) (hVW : ExpLower ι V W s) :
    ExpLower ι U W s := by
  intro ε hε
  filter_upwards [hUV (ε / 2) (by linarith), hVW (ε / 2) (by linarith)] with k hk hk'
  intro i
  have he : Real.exp (-ε * s k) =
      Real.exp (-(ε / 2) * s k) * Real.exp (-(ε / 2) * s k) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    W k i * Real.exp (-ε * s k) =
        (W k i * Real.exp (-(ε / 2) * s k)) * Real.exp (-(ε / 2) * s k) := by
      rw [he, mul_assoc]
    _ ≤ V k i * Real.exp (-(ε / 2) * s k) :=
      mul_le_mul_of_nonneg_right (hk' i) (Real.exp_pos _).le
    _ ≤ U k i := hk i
theorem mul {U' V' : (k : ℕ) → ι k → ℝ}
    (hUV : ExpLower ι U V s) (hUV' : ExpLower ι U' V' s)
    (hV : ∀ᶠ k in atTop, ∀ i, 0 ≤ V k i)
    (hU' : ∀ᶠ k in atTop, ∀ i, 0 ≤ U' k i) :
    ExpLower ι (fun k i => U k i * U' k i) (fun k i => V k i * V' k i) s := by
  intro ε hε
  filter_upwards [hUV (ε / 2) (by linarith), hUV' (ε / 2) (by linarith), hV, hU']
    with k hk hk' hv hu'
  intro i
  have he : Real.exp (-ε * s k) =
      Real.exp (-(ε / 2) * s k) * Real.exp (-(ε / 2) * s k) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (V k i * V' k i) * Real.exp (-ε * s k) =
        (V k i * Real.exp (-(ε / 2) * s k)) *
          (V' k i * Real.exp (-(ε / 2) * s k)) := by rw [he]; ring
    _ ≤ (V k i * Real.exp (-(ε / 2) * s k)) * U' k i :=
      mul_le_mul_of_nonneg_left (hk' i) (mul_nonneg (hv i) (Real.exp_pos _).le)
    _ ≤ U k i * U' k i := mul_le_mul_of_nonneg_right (hk i) (hu' i)
end ExpLower
namespace ExpUpper
variable {ι : ℕ → Type*} {U V W : (k : ℕ) → ι k → ℝ} {s : ℕ → ℝ}
theorem comp (h : ExpUpper ι U V s) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ExpUpper (fun k => ι (φ k)) (fun k => U (φ k)) (fun k => V (φ k))
      (fun k => s (φ k)) := by
  intro ε hε
  exact hφ.tendsto_atTop.eventually (h ε hε)
theorem trans (hUV : ExpUpper ι U V s) (hVW : ExpUpper ι V W s) :
    ExpUpper ι U W s := by
  intro ε hε
  filter_upwards [hUV (ε / 2) (by linarith), hVW (ε / 2) (by linarith)] with k hk hk'
  intro i
  calc
    U k i ≤ V k i * Real.exp ((ε / 2) * s k) := hk i
    _ ≤ (W k i * Real.exp ((ε / 2) * s k)) * Real.exp ((ε / 2) * s k) :=
      mul_le_mul_of_nonneg_right (hk' i) (Real.exp_pos _).le
    _ = W k i * Real.exp (ε * s k) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
end ExpUpper
theorem strict_margin {δ s : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hs : Tendsto s atTop atTop) {η ε : ℝ} (hgap : ε < η) :
    Tendsto (fun k => δ k * Real.exp (-(η - ε) * s k)) atTop (𝓝 0) := by
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (sub_pos.mpr hgap) hs)
  simpa only [Function.comp_def, neg_mul, mul_zero] using hδ.mul hexp
theorem eventually_finite {α : Type*} (S : Finset α) (Q : α → ℕ → Prop)
    (hQ : ∀ a ∈ S, ∀ᶠ k in atTop, Q a k) :
    ∀ᶠ k in atTop, ∀ a ∈ S, Q a k := by
  exact (eventually_all_finset S).mpr hQ
end DistinctDistances.Framework
end

-- OAI.AlgebraicGeometry.PlaneCurves.MovingConfigurations
noncomputable section
namespace OAI
namespace Nagata.Workers.W14
open scoped BigOperators
 theorem pderiv_polynomial_substitution {K : Type*} [Field K]
    (f : Fin 3 → MvPolynomial (Fin 2) K) (Q : MvPolynomial (Fin 3) K) (j : Fin 2) :
    MvPolynomial.pderiv j (MvPolynomial.eval₂ MvPolynomial.C f Q) =
      ∑ i : Fin 3, MvPolynomial.eval₂ MvPolynomial.C f (MvPolynomial.pderiv i Q) *
        MvPolynomial.pderiv j (f i) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval₂_add, map_add, hP,hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P k hP =>
    fin_cases k <;> simp_all [Pi.single_apply,
      Fin.sum_univ_succ] <;> ring
end Nagata.Workers.W14
end OAI
end

-- OAI.AlgebraicGeometry.PlaneCurves.ChartGradients
noncomputable section
namespace OAI
section
noncomputable section
namespace Nagata.Workers.W25
open scoped BigOperators
theorem pderiv_directChartHom (c : Fin 3) (G : MvPolynomial (Fin 3) ℂ) (i : Fin 2) :
    MvPolynomial.pderiv i (Nagata.W27.directChartHom c G) =
      Nagata.W27.directChartHom c (MvPolynomial.pderiv (c.succAbove i) G) := by
  classical
  let f := Fin.insertNth (α := fun _ : Fin 3 => MvPolynomial (Fin 2) ℂ) c 1 MvPolynomial.X
  have hderiv (j : Fin 3) : MvPolynomial.pderiv i (f j) =
      if j = c.succAbove i then 1 else 0 := by
    by_cases hj : j = c
    · subst j
      simp [f]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [f, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  change MvPolynomial.pderiv i (MvPolynomial.eval₂ MvPolynomial.C f G) =
    MvPolynomial.eval₂ MvPolynomial.C f (MvPolynomial.pderiv (c.succAbove i) G)
  rw [Nagata.Workers.W14.pderiv_polynomial_substitution]
  simp_rw [hderiv, mul_ite, mul_one, mul_zero]
  simp
end Nagata.Workers.W25
end
end
end OAI
end

-- DistinctDistances.Framework.Diagonal
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.Framework
theorem exists_slow_diagonal (Q : ℕ → ℕ → Prop)
    (hQ : ∀ h, ∀ᶠ k in atTop, Q h k) :
    ∃ h : ℕ → ℕ, Monotone h ∧ Tendsto h atTop atTop ∧
      ∀ᶠ k in atTop, ∀ j ≤ h k, Q j k := by
  classical
  let good (k n : ℕ) : Prop := ∀ j ≤ n, ∀ l, k ≤ l → Q j l
  have hfinite (n : ℕ) : ∀ᶠ k in atTop, ∀ j ≤ n, Q j k := by
    filter_upwards [eventually_finite (Finset.range (n + 1)) Q (fun j _ => hQ j)]
      with k hk
    intro j hj
    exact hk j (Finset.mem_range.mpr (by omega))
  have hgood (n : ℕ) : ∀ᶠ k in atTop, good k n := by
    filter_upwards [eventually_forall_ge_atTop.mpr (hfinite n)] with k hk
    exact fun j hj l hl => hk l hl j hj
  let h : ℕ → ℕ := fun k => Nat.findGreatest (good k) k
  refine ⟨h, ?_, ?_, ?_⟩
  · intro k l hkl
    apply Nat.findGreatest_mono ?_ hkl
    exact fun n hn j hj m hm => hn j hj m (hkl.trans hm)
  · refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hgood n, eventually_ge_atTop n] with k hk hkn
    exact Nat.le_findGreatest hkn hk
  · filter_upwards [hgood 0] with k hk
    have hg : good k (h k) := Nat.findGreatest_spec (Nat.zero_le k) hk
    exact fun j hj => hg j hj k le_rfl
theorem diagonal_errors (err : ℕ → ℕ → ℝ)
    (herr : ∀ h, Tendsto (err h) atTop (𝓝 0))
    (Q : ℕ → ℕ → ℕ → Prop) (hQ : ∀ h j, ∀ᶠ k in atTop, Q h j k) :
    ∃ h : ℕ → ℕ, Monotone h ∧ Tendsto h atTop atTop ∧
      Tendsto (fun k => err (h k) k) atTop (𝓝 0) ∧
      ∀ j, ∀ᶠ k in atTop, Q (h k) j k := by
  have he (h : ℕ) : ∀ᶠ k in atTop, |err h k| ≤ 1 / ((h : ℝ) + 1) := by
    have hh : LittleO (err h) (fun _ => 1) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr (herr h)
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using
      hh.def (show (0 : ℝ) < 1 / ((h : ℝ) + 1) by positivity)
  let R (h k : ℕ) : Prop :=
    |err h k| ≤ 1 / ((h : ℝ) + 1) ∧ ∀ j ≤ h, Q h j k
  have hR (h : ℕ) : ∀ᶠ k in atTop, R h k := by
    filter_upwards [he h,
      eventually_finite (Finset.range (h + 1)) (Q h) (fun j _ => hQ h j)] with k hk hq
    exact ⟨hk, fun j hj => hq j (Finset.mem_range.mpr (by omega))⟩
  obtain ⟨h, hmono, hgrows, hchosen⟩ := exists_slow_diagonal R hR
  refine ⟨h, hmono, hgrows, ?_, ?_⟩
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun k => abs_nonneg (err (h k) k))
      (hchosen.mono fun k hk => (hk (h k) le_rfl).1)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hgrows
  · intro j
    filter_upwards [hchosen, hgrows.eventually (eventually_ge_atTop j)] with k hk hj
    exact (hk (h k) le_rfl).2 j hj
theorem exists_profile_subsequence {m : ℕ} (times : ℕ → Fin m → ℝ)
    (a b : ℝ) (hbounds : ∀ᶠ k in atTop, ∀ j, a ≤ times k j ∧ times k j ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ limits : Fin m → ℝ,
      ProfileConverges (fun k => times (φ k)) limits := by
  have hc : IsCompact {x : Fin m → ℝ | ∀ j, x j ∈ Set.Icc a b} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmem : ∃ᶠ k in atTop, times k ∈ {x : Fin m → ℝ | ∀ j, x j ∈ Set.Icc a b} := by
    simpa only [Set.mem_setOf_eq, Set.mem_Icc] using hbounds.frequently
  obtain ⟨limits, _, φ, hφ, hlim⟩ := hc.tendsto_subseq' hmem
  exact ⟨φ, hφ, limits, tendsto_pi_nhds.mp hlim⟩
end DistinctDistances.Framework
end

-- DistinctDistances.Framework.Examples
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.Framework.Examples
def AlmostCompleteCoverage {d : ℕ} (r : Regime d) (uncovered : ℕ → ℝ) : Prop :=
  LittleO uncovered (fun k => r.N k ^ 2)
example {d : ℕ} (r : Regime d) (uncovered : ℕ → ℝ) :
    AlmostCompleteCoverage r uncovered ↔
      Tendsto (fun k => uncovered k / r.N k ^ 2) atTop (𝓝 0) := by
  apply littleO_iff_ratio
  exact Eventually.of_forall fun k => pow_ne_zero _ (ne_of_gt (r.N_pos k))
example (Piece : ℕ → Type*) (hne : ∀ k, Nonempty (Piece k))
    (bad mass : (k : ℕ) → Piece k → ℝ) :
    UniformLittleO Piece bad mass ↔
      ∀ p : (k : ℕ) → Piece k, LittleO (fun k => bad k (p k)) (fun k => mass k (p k)) :=
  uniformLittleO_iff_selections hne bad mass
example (err : ℕ → ℕ → ℝ) (herr : ∀ h, Tendsto (err h) atTop (𝓝 0))
    (requirements : ℕ → ℕ → ℕ → Prop)
    (hrequirements : ∀ h j, ∀ᶠ k in atTop, requirements h j k) :
    ∃ h : ℕ → ℕ, Monotone h ∧ Tendsto h atTop atTop ∧
      Tendsto (fun k => err (h k) k) atTop (𝓝 0) ∧
      ∀ j, ∀ᶠ k in atTop, requirements (h k) j k :=
  diagonal_errors err herr requirements hrequirements
def TypicalCenters (Choice : Type*) (Candidate : Choice → ℕ → Type*)
    (bad totalCenters : Choice → ℕ → ℝ)
    (mass total : (c : Choice) → (k : ℕ) → Candidate c k → ℝ)
    (batchConclusion : (c : Choice) → (k : ℕ) → Candidate c k → Prop) : Prop :=
  ∃ c : Choice, LittleO (bad c) (totalCenters c) ∧
    ForFixedDensity (Candidate c) (mass c) (total c) (batchConclusion c)
example (Choice : Type*) (Candidate : Choice → ℕ → Type*)
    (bad totalCenters : Choice → ℕ → ℝ)
    (mass total : (c : Choice) → (k : ℕ) → Candidate c k → ℝ)
    (Q : (c : Choice) → (k : ℕ) → Candidate c k → Prop) :
    TypicalCenters Choice Candidate bad totalCenters mass total Q ↔
      ∃ c : Choice, LittleO (bad c) (totalCenters c) ∧
        ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, ∀ i : Candidate c k,
          ρ * total c k i ≤ mass c k i → Q c k i := Iff.rfl
example (δ s : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hs : Tendsto s atTop atTop)
    (η ε : ℝ) (hgap : ε < η) :
    Tendsto (fun k => δ k * Real.exp (-(η - ε) * s k)) atTop (𝓝 0) :=
  strict_margin hδ hs hgap
end DistinctDistances.Framework.Examples
end

-- DistinctDistances.TrackE.ERedBAux
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace DistinctDistances
namespace Reduction
def ind (b : Bool) : ℝ := if b then 1 else 0
open Classical in
theorem exists_sample_finiteBernoulli {V : Type*} (W : Finset V) (adj : V → V → Prop)
    (δ θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hdeg : ∀ v ∈ W, δ ≤ ((W.filter fun w => adj v w).card : ℝ))
    (hunion : (W.card : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) < 1 / 2) :
    ∃ T ⊆ W, (T.card : ℝ) ≤ 2 * θ * W.card ∧
      ∀ v ∈ W, θ * δ / 2 ≤ ((T.filter fun w => adj v w).card : ℝ) := by
  classical
  by_cases hWempty : W = ∅
  · subst W
    refine ⟨∅, by simp, by simp, ?_⟩
    intro v hv
    simp at hv
  have hWpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWempty)
  have hn1Nat : 1 ≤ W.card := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hWpos)
  have hn1 : 1 ≤ (W.card : ℝ) := by exact_mod_cast hn1Nat
  have hExpLt : Real.exp (-(θ ^ 2 * δ / 2)) < 1 := by
    have hExpPos := Real.exp_pos (-(θ ^ 2 * δ / 2))
    have hExpLe : Real.exp (-(θ ^ 2 * δ / 2)) ≤
        (W.card : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) := by
      calc
        _ = 1 * Real.exp (-(θ ^ 2 * δ / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn1 hExpPos.le
    exact lt_of_le_of_lt hExpLe (lt_trans hunion (by norm_num))
  have hδpos : 0 < δ := by
    have harg : -(θ ^ 2 * δ / 2) < 0 := (Real.exp_lt_one_iff).mp hExpLt
    nlinarith [sq_pos_of_pos hθ0]
  let α := {v // v ∈ W}
  letI : Fintype α := Fintype.ofFinite α
  have hn : Fintype.card α = W.card := by simp [α]
  let θI : unitInterval := ⟨θ, ⟨le_of_lt hθ0, hθ1⟩⟩
  let ν : Measure Bool := bernoulliMeasure true false θI
  haveI : IsProbabilityMeasure ν := inferInstance
  let Ω := α → Bool
  let μ : Measure Ω := Measure.pi fun _ : α => ν
  haveI : IsProbabilityMeasure μ := by infer_instance
  have hmean : ∫ b : Bool, ind b ∂ν = θ := by
    simp [ν, ind, ProbabilityTheory.integral_bernoulliMeasure, θI]
  have hraw : HasSubgaussianMGF (fun b : Bool => ind b - θ) (1/4 : NNReal) ν := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := ind) (a := (0:ℝ)) (b := 1)
      (by fun_prop) (by filter_upwards with b; cases b <;> simp [ind])
    rw [← hmean]
    convert h using 1 <;> norm_num
  let Z : α → Ω → ℝ := fun i ω => ind (ω i) - θ
  let Zneg : α → Ω → ℝ := fun i ω => -(Z i ω)
  have hprod : ∀ i : α, HasSubgaussianMGF (Z i) (1/4 : NNReal) μ := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) μ ν := by
      simpa [μ] using (measurePreserving_eval (fun _ : α => ν) i)
    have hrawMap : HasSubgaussianMGF (fun b : Bool => ind b - θ) (1/4:NNReal)
        (Measure.map (Function.eval i) μ) := by
      rw [hmp.map_eq]
      exact hraw
    simpa [Z, Ω, Function.comp_def] using HasSubgaussianMGF.of_map hmp.aemeasurable hrawMap
  have hbool : iIndepFun (fun i : α => fun ω : Ω => ω i) μ := by
    simpa [μ, Ω] using (iIndepFun_pi (μ := fun _ : α => ν) (X := fun _ => id)
      (by intro i; exact aemeasurable_id))
  have hindep : iIndepFun Z μ := by
    exact (hbool.comp (fun _ b => ind b) (by intro i; fun_prop)).comp
      (fun _ x => x - θ) (by intro i; fun_prop)
  have hindeNeg : iIndepFun Zneg μ := by
    exact hindep.comp (fun _ x => -x) (by intro i; fun_prop)
  let chosen (ω : Ω) : Finset V :=
    (Finset.univ.filter fun i : α => ω i = true).image Subtype.val
  have hchosenCard (ω : Ω) : ((chosen ω).card : ℝ) = ∑ i : α, ind (ω i) := by
    dsimp [chosen]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp [ind]
  have hcenterSum (ω : Ω) : (∑ i : α, Z i ω) =
      (chosen ω).card - θ * (W.card : ℝ) := by
    calc
      _ = (∑ i : α, ind (ω i)) - ∑ i : α, θ := by
        simp [Z, Finset.sum_sub_distrib]
      _ = _ := by rw [hchosenCard]; simp [hn, mul_comm]
  let neigh (v : V) : Finset α := Finset.univ.filter fun i => adj v i.1
  have hneighCard (v : V) : (neigh v).card = (W.filter fun w => adj v w).card := by
    have himage : (neigh v).image Subtype.val = W.filter fun w => adj v w := by
      ext w
      simp [neigh, and_comm]
    rw [← Finset.card_image_of_injective (neigh v) Subtype.val_injective, himage]
  have hchosenNeighCard (v : V) (ω : Ω) :
      ((chosen ω).filter fun w => adj v w).card =
        ((neigh v).filter fun i => ω i = true).card := by
    dsimp [chosen]
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp [neigh, Finset.filter_filter, and_comm, and_left_comm, and_assoc]
    rfl
  have hneighLower (i : α) : δ ≤ ((neigh i.1).card : ℝ) := by
    have h := hdeg i.1 i.2
    simpa [hneighCard] using h
  have htail (s : Finset α) (ε : ℝ) (hε : 0 ≤ ε) :
      μ.real {ω | ε ≤ ∑ i ∈ s, Zneg i ω} ≤
        Real.exp (-ε ^ 2 / (2 * ((s.card : ℝ) * (4 : ℝ)⁻¹))) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := s)
      (c := fun _ : α => (1/4 : NNReal)) hindeNeg
      (fun i hi => (hprod i).neg) hε
    have hsum : ((∑ i ∈ s, (1/4 : NNReal) : NNReal) : ℝ) =
        (s.card : ℝ) * (4 : ℝ)⁻¹ := by simp [Finset.sum_const]
    simpa [Zneg, hsum] using h
  have htailPos (s : Finset α) (ε : ℝ) (hε : 0 ≤ ε) :
      μ.real {ω | ε ≤ ∑ i ∈ s, Z i ω} ≤
        Real.exp (-ε ^ 2 / (2 * ((s.card : ℝ) * (4 : ℝ)⁻¹))) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := s)
      (c := fun _ : α => (1/4 : NNReal)) hindep
      (fun i hi => hprod i) hε
    have hsum : ((∑ i ∈ s, (1/4 : NNReal) : NNReal) : ℝ) =
        (s.card : ℝ) * (4 : ℝ)⁻¹ := by simp [Finset.sum_const]
    simpa [Z, hsum] using h
  let sizeBad : Set Ω := {ω | 2 * θ * (W.card : ℝ) < (chosen ω).card}
  have hsizeSubset : sizeBad ⊆ {ω | θ * (W.card : ℝ) ≤ ∑ i : α, Z i ω} := by
    intro ω hω
    have hs := hcenterSum ω
    change 2 * θ * (W.card : ℝ) < (chosen ω).card at hω
    change θ * (W.card : ℝ) ≤ ∑ i : α, Z i ω
    rw [hs]
    linarith
  have hδle : δ ≤ (W.card : ℝ) := by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hWempty
    have h := hdeg v hv
    have hc : (W.filter (fun w => adj v w)).card ≤ W.card :=
      Finset.card_le_card (Finset.filter_subset (p := fun w => adj v w) W)
    exact h.trans (by exact_mod_cast hc)
  have hsizeTail : μ.real sizeBad ≤ Real.exp (-(θ ^ 2 * δ / 2)) := by
    have h := htailPos Finset.univ (θ * (W.card : ℝ)) (by positivity)
    have hTailBad := measureReal_mono (μ := μ) hsizeSubset (by finiteness)
    have hcard : (Finset.univ : Finset α).card = W.card := by
      simpa using hn
    calc
      μ.real sizeBad ≤ Real.exp ((-((θ * (W.card : ℝ)) ^ 2)) /
          (2 * ((W.card : ℝ) * (4 : ℝ)⁻¹))) := by
        simpa [hcard, Finset.card_univ] using hTailBad.trans h
      _ ≤ Real.exp (-(θ ^ 2 * δ / 2)) := by
        apply Real.exp_le_exp.mpr
        have hnpos : 0 < (W.card : ℝ) := by exact_mod_cast hWpos
        field_simp
        nlinarith [sq_nonneg θ, hδle]
  let lowBad (i : α) : Set Ω :=
    {ω | ((chosen ω).filter fun w => adj i.1 w).card < θ * δ / 2}
  have hlowSubset (i : α) : lowBad i ⊆
      {ω | θ * ((neigh i.1).card : ℝ) / 2 ≤
        ∑ j ∈ neigh i.1, Zneg j ω} := by
    intro ω hω
    have hN := hneighLower i
    have hcount := hchosenNeighCard i.1 ω
    dsimp [lowBad] at hω
    have hsum : (∑ j ∈ neigh i.1, Zneg j ω) =
        θ * (neigh i.1).card - ((chosen ω).filter fun w => adj i.1 w).card := by
      calc
        _ = ∑ j ∈ neigh i.1, (θ - ind (ω j)) := by simp [Zneg, Z]
        _ = _ := by
          rw [Finset.sum_sub_distrib]
          have hcountReal :
              (∑ j ∈ neigh i.1, ind (ω j)) =
                (((chosen ω).filter fun w => adj i.1 w).card : ℝ) := by
            calc
              _ = ∑ j ∈ neigh i.1, if ω j = true then (1 : ℝ) else 0 := by
                congr 1
              _ = ((neigh i.1).filter fun j => ω j = true).card :=
                Finset.sum_boole _ _
              _ = _ := by exact_mod_cast hcount.symm
          rw [hcountReal]
          simp [Finset.sum_const, mul_comm]
    change θ * ((neigh i.1).card : ℝ) / 2 ≤
      ∑ j ∈ neigh i.1, Zneg j ω
    rw [hsum]
    nlinarith [hθ0]
  have hlowTail (i : α) : μ.real (lowBad i) ≤
      Real.exp (-(θ ^ 2 * δ / 2)) := by
    have hN := hneighLower i
    have hNpos : 0 < (neigh i.1).card := by
      exact_mod_cast (lt_of_lt_of_le hδpos hN)
    have h := htail (neigh i.1) (θ * (neigh i.1).card / 2) (by positivity)
    have hsub := measureReal_mono (μ := μ) (hlowSubset i) (by finiteness)
    have hTail : μ.real {ω | θ * ((neigh i.1).card : ℝ) / 2 ≤
        ∑ j ∈ neigh i.1, Zneg j ω} ≤
        Real.exp (-(θ ^ 2 * (neigh i.1).card / 2)) := by
      calc
        _ ≤ Real.exp (-(θ * (neigh i.1).card / 2) ^ 2 /
            (2 * (((neigh i.1).card : ℝ) * (4 : ℝ)⁻¹))) := by
          simpa only [neg_div] using h
        _ = _ := by
          congr 1
          field_simp
          ring
    exact hsub.trans (hTail.trans (by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg θ, hN]))
  have hbadUnion : μ.real (sizeBad ∪ ⋃ i : α, lowBad i) < 1 := by
    have hlow := measureReal_iUnion_fintype_le (μ := μ) lowBad
    have hsum : (∑ i : α, μ.real (lowBad i)) ≤
        (Fintype.card α : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) := by
      calc
        _ = ∑ i ∈ (Finset.univ : Finset α), μ.real (lowBad i) := rfl
        _ ≤ ∑ i ∈ Finset.univ, Real.exp (-(θ ^ 2 * δ / 2)) :=
          Finset.sum_le_sum fun i hi => hlowTail i
        _ = _ := by simp
    have hExpLe : Real.exp (-(θ ^ 2 * δ / 2)) ≤
        (W.card : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) := by
      have hp := Real.exp_pos (-(θ ^ 2 * δ / 2))
      calc
        _ = 1 * _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn1 hp.le
    calc
      _ ≤ μ.real sizeBad + μ.real (⋃ i : α, lowBad i) := measureReal_union_le _ _
      _ ≤ Real.exp (-(θ ^ 2 * δ / 2)) +
          (Fintype.card α : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) :=
        (add_le_add) hsizeTail (hlow.trans hsum)
      _ ≤ (W.card : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) +
          (W.card : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) := by rw [hn]; gcongr
      _ < 1 := by nlinarith [hunion]
  have hgood : ∃ ω : Ω, ω ∉ sizeBad ∪ ⋃ i : α, lowBad i := by
    by_contra h
    have hall : Set.univ ⊆ sizeBad ∪ ⋃ i : α, lowBad i := by
      intro ω hω
      by_contra hnω
      exact h ⟨ω, hnω⟩
    have hone : 1 ≤ μ.real (sizeBad ∪ ⋃ i : α, lowBad i) := by
      calc
        _ = μ.real Set.univ := by simp
        _ ≤ _ := measureReal_mono hall
    linarith
  obtain ⟨ω, hω⟩ := hgood
  refine ⟨chosen ω, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact i.2
  · have hnotsize : ¬ 2 * θ * (W.card : ℝ) < (chosen ω).card := by
      intro hbad
      exact hω (Or.inl hbad)
    exact le_of_not_gt hnotsize
  · intro v hv
    let i : α := ⟨v, hv⟩
    have hnotlow : ¬ ω ∈ lowBad i := by
      intro hbad
      exact hω (Or.inr (Set.mem_iUnion.mpr ⟨i, hbad⟩))
    exact le_of_not_gt hnotlow
end Reduction
end DistinctDistances
end
end

-- DistinctDistances.TrackE.Contradiction
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
theorem restrictionRank_biUnion_le {σ ι : Type*} [Fintype σ] (s : Finset ι)
    (T : ι → Set (σ → ℂ)) (D : ℕ) :
    restrictionRank (⋃ i ∈ s, T i) D ≤ ∑ i ∈ s, restrictionRank (T i) D := by
  classical
  let U : Set (σ → ℂ) := ⋃ i ∈ s, T i
  let E : (LinearMap.range (restrictionMap U D)) →ₗ[ℂ]
      (∀ i : {i // i ∈ s}, LinearMap.range (restrictionMap (T i) D)) :=
    { toFun := fun u i =>
        ⟨fun x => u.1 ⟨x.1, Set.mem_iUnion.mpr ⟨i.1,
          Set.mem_iUnion.mpr ⟨i.2, x.2⟩⟩⟩,
          by
            rcases u.2 with ⟨f, hf⟩
            refine ⟨f, ?_⟩
            funext x
            change restrictionMap U D f ⟨x.1,
              Set.mem_iUnion.mpr ⟨i.1, Set.mem_iUnion.mpr ⟨i.2, x.2⟩⟩⟩ = _
            rw [hf]⟩
      map_add' := by
        intro u v
        ext i x
        rfl
      map_smul' := by
        intro c u
        ext i x
        rfl }
  have hE : Function.Injective E := by
    intro u v huv
    apply Subtype.ext
    funext z
    rcases Set.mem_iUnion.mp z.2 with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨his, hz⟩
    have hv := congrArg (fun g => (g ⟨i, his⟩ : T i → ℂ) ⟨z.1, hz⟩) huv
    exact hv
  calc
    restrictionRank U D ≤
      Module.finrank ℂ (∀ i : {i // i ∈ s}, LinearMap.range (restrictionMap (T i) D)) :=
      LinearMap.finrank_le_finrank_of_injective hE
    _ = ∑ i ∈ s, restrictionRank (T i) D := by
      rw [Module.finrank_pi_fintype]
      calc
        _ = ∑ i ∈ (Finset.univ : Finset {i // i ∈ s}),
            Module.finrank ℂ (LinearMap.range (restrictionMap (T i) D)) := rfl
        _ = ∑ i ∈ s.attach,
            Module.finrank ℂ (LinearMap.range (restrictionMap (T i) D)) := by
          rw [Finset.univ_eq_attach]
        _ = ∑ i ∈ s, Module.finrank ℂ (LinearMap.range (restrictionMap (T i) D)) :=
          Finset.sum_attach s (fun i : ι => Module.finrank ℂ (LinearMap.range (restrictionMap (T i) D)))
        _ = _ := rfl
theorem exists_poly_of_restrictionRank_lt {σ : Type*} [Fintype σ] {T T' : Set (σ → ℂ)} (D : ℕ)
    (h : restrictionRank T D < restrictionRank T' D) :
    ∃ f : MvPolynomial σ ℂ, f.totalDegree ≤ D ∧ (∀ z ∈ T, MvPolynomial.eval z f = 0) ∧
      ∃ z ∈ T', MvPolynomial.eval z f ≠ 0 := by
  classical
  let fT := restrictionMap T D
  let fT' := restrictionMap T' D
  have hdim : Module.finrank ℂ (LinearMap.ker fT') < Module.finrank ℂ (LinearMap.ker fT) := by
    have h1 := fT'.finrank_range_add_finrank_ker
    have h2 := fT.finrank_range_add_finrank_ker
    change Module.finrank ℂ (LinearMap.range fT) < Module.finrank ℂ (LinearMap.range fT') at h
    omega
  have hnot : ¬ LinearMap.ker fT ≤ LinearMap.ker fT' := by
    intro hk
    have hkdim := Submodule.finrank_mono hk
    omega
  have hexker : ∃ f, f ∈ LinearMap.ker fT ∧ f ∉ LinearMap.ker fT' := by
    by_contra hn
    apply hnot
    intro f hfT
    by_contra hfT'
    exact hn ⟨f, hfT, hfT'⟩
  obtain ⟨f, hfT, hfT'⟩ := hexker
  have hT : ∀ z : T, MvPolynomial.eval z (f : MvPolynomial σ ℂ) = 0 := by
    intro z
    have hz := LinearMap.mem_ker.mp hfT
    have heq := congrFun hz z
    simpa [fT, restrictionMap, MvPolynomial.aeval_def] using heq
  have hnotzero : fT' f ≠ 0 := by
    intro hz
    exact hfT' (LinearMap.mem_ker.mpr hz)
  have hex : ∃ z : T', MvPolynomial.eval z (f : MvPolynomial σ ℂ) ≠ 0 := by
    by_contra hn
    apply hnotzero
    ext z
    have hz : MvPolynomial.eval z (f : MvPolynomial σ ℂ) = 0 := by
      by_contra hne
      exact hn ⟨z, hne⟩
    simpa [fT', restrictionMap, MvPolynomial.aeval_def] using hz
  refine ⟨(f : MvPolynomial σ ℂ), ?_, ?_, ?_⟩
  · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.2
  · intro z hz
    exact hT ⟨z, hz⟩
  · rcases hex with ⟨z, hz⟩
    exact ⟨z, z.2, hz⟩
open Classical in
theorem exists_sample {V : Type*} (W : Finset V) (adj : V → V → Prop) (δ θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hdeg : ∀ v ∈ W, δ ≤ ((W.filter fun w => adj v w).card : ℝ))
    (hunion : (W.card : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) < 1 / 2) :
    ∃ T ⊆ W, (T.card : ℝ) ≤ 2 * θ * W.card ∧
      ∀ v ∈ W, θ * δ / 2 ≤ ((T.filter fun w => adj v w).card : ℝ) := by
  exact exists_sample_finiteBernoulli W adj δ θ hθ0 hθ1 hdeg hunion
open Classical in
theorem main_contradiction {σ V : Type*} [Fintype σ] (flat : V → Set (σ → ℂ)) (W : Finset V)
    (hW : W.Nonempty) (adj : V → V → Prop) (D s₀ : ℕ) (A c₄ C₁ K δ θ : ℝ) (hA : 0 < A)
    (hglobal : c₄ * W.card * A ^ s₀ ≤ (restrictionRank (⋃ v ∈ W, flat v) D : ℝ))
    (hflat : ∀ v ∈ W, (restrictionRank (flat v) D : ℝ) ≤ C₁ * A ^ s₀)
    (hdeg : ∀ v ∈ W, δ ≤ ((W.filter fun w => adj v w).card : ℝ))
    (hlocal : ∀ v ∈ W, ∀ f : MvPolynomial σ ℂ, f.totalDegree ≤ D →
      (∃ z ∈ flat v, MvPolynomial.eval z f ≠ 0) →
      ((W.filter fun w => adj v w ∧ ∀ z ∈ flat v ∩ flat w, MvPolynomial.eval z f = 0).card : ℝ)
        ≤ K)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hrank : 2 * θ * C₁ < c₄) (hcap : K < θ * δ / 2)
    (hunion : (W.card : ℝ) * Real.exp (-(θ ^ 2 * δ / 2)) < 1 / 2) : False := by
  classical
  obtain ⟨T, hTW, hTcard, hTdeg⟩ := exists_sample W adj δ θ hθ0 hθ1 hdeg hunion
  let U : Set (σ → ℂ) := ⋃ v ∈ T, flat v
  let U' : Set (σ → ℂ) := ⋃ v ∈ W, flat v
  have hWcard : 0 < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW
  have hpow : 0 < A ^ s₀ := pow_pos hA _
  have hC₁ : 0 ≤ C₁ := by
    obtain ⟨v, hv⟩ := hW
    have hrank_nonneg : 0 ≤ (restrictionRank (flat v) D : ℝ) := Nat.cast_nonneg _
    by_contra hC₁
    have hC₁neg : C₁ < 0 := lt_of_not_ge hC₁
    have hprod : C₁ * A ^ s₀ < 0 := mul_neg_of_neg_of_pos hC₁neg hpow
    linarith [hflat v hv]
  have hUnionRankNat : restrictionRank U D ≤
      ∑ v ∈ T, restrictionRank (flat v) D := by
    simpa [U] using restrictionRank_biUnion_le T flat D
  have hUnionRank : (restrictionRank U D : ℝ) ≤
      ∑ v ∈ T, (restrictionRank (flat v) D : ℝ) := by
    exact_mod_cast hUnionRankNat
  have hsum : (∑ v ∈ T, (restrictionRank (flat v) D : ℝ)) ≤
      (T.card : ℝ) * (C₁ * A ^ s₀) := by
    calc
      _ ≤ ∑ v ∈ T, C₁ * A ^ s₀ :=
        Finset.sum_le_sum fun v hv => hflat v (hTW hv)
      _ = (T.card : ℝ) * (C₁ * A ^ s₀) := by simp
  have hsampleProduct : (T.card : ℝ) * (C₁ * A ^ s₀) ≤
      (2 * θ * (W.card : ℝ)) * (C₁ * A ^ s₀) :=
    mul_le_mul_of_nonneg_right hTcard (mul_nonneg hC₁ (le_of_lt hpow))
  have hstrict : (2 * θ * (W.card : ℝ)) * (C₁ * A ^ s₀) <
      c₄ * (W.card : ℝ) * A ^ s₀ := by
    have hmul := mul_lt_mul_of_pos_right hrank (mul_pos hWcard hpow)
    nlinarith [hmul]
  have hrealRankLT : (restrictionRank U D : ℝ) < (restrictionRank U' D : ℝ) := by
    calc
      (restrictionRank U D : ℝ) ≤
          ∑ v ∈ T, (restrictionRank (flat v) D : ℝ) := hUnionRank
      _ ≤ (T.card : ℝ) * (C₁ * A ^ s₀) := hsum
      _ ≤ (2 * θ * (W.card : ℝ)) * (C₁ * A ^ s₀) := hsampleProduct
      _ < c₄ * (W.card : ℝ) * A ^ s₀ := hstrict
      _ ≤ (restrictionRank U' D : ℝ) := by simpa [U'] using hglobal
  have hrankLT : restrictionRank U D < restrictionRank U' D := by
    exact_mod_cast hrealRankLT
  obtain ⟨f, hfdeg, hfU, hfnot⟩ := exists_poly_of_restrictionRank_lt D hrankLT
  obtain ⟨z, hzU, hzne⟩ := hfnot
  rcases Set.mem_iUnion.mp hzU with ⟨v, hvU⟩
  rcases Set.mem_iUnion.mp hvU with ⟨hvW, hzflat⟩
  let S := W.filter fun w =>
    adj v w ∧ ∀ z ∈ flat v ∩ flat w, MvPolynomial.eval z f = 0
  have hsampleIntoLocal : T.filter (fun w => adj v w) ⊆ S := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwT, hadj⟩
    apply Finset.mem_filter.mpr
    refine ⟨hTW hwT, hadj, ?_⟩
    intro x hx
    apply hfU x
    exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hwT, hx.2⟩⟩
  have hcount : ((T.filter fun w => adj v w).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsampleIntoLocal
  have hlocalBound : (S.card : ℝ) ≤ K := by
    simpa [S] using hlocal v hvW f hfdeg ⟨z, hzflat, hzne⟩
  have hdegreeContradiction : θ * δ / 2 ≤ K :=
    le_trans (hTdeg v hvW) (le_trans hcount hlocalBound)
  linarith
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.PairFlats
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
abbrev SkewIdx (e : ℕ) := {ij : Fin e × Fin e // ij.1 < ij.2}
def skewMatrix {e : ℕ} (z : SkewIdx e → ℂ) : Matrix (Fin e) (Fin e) ℂ := fun i j =>
  if h : i < j then z ⟨(i, j), h⟩ else if h' : j < i then -z ⟨(j, i), h'⟩ else 0
private def skewMatrixOver {e : ℕ} {R : Type*} [Neg R] [Zero R]
    (z : SkewIdx e → R) : Matrix (Fin e) (Fin e) R := fun i j =>
  if h : i < j then z ⟨(i, j), h⟩ else if h' : j < i then -z ⟨(j, i), h'⟩ else 0
def evalFlat {e : ℕ} (v y : Fin e → ℂ) : Set (SkewIdx e → ℂ) :=
  {z | (skewMatrix z).mulVec v = y}
namespace Reduction
variable {d : ℕ}
def pairMid (p q : RPoint d) : RPoint d := (1 / 2 : ℝ) • (p + q)
def pairHalfDiff (p q : RPoint d) : RPoint d := (1 / 2 : ℝ) • (p - q)
def pairParamV (p q : RPoint d) : Fin (d + 1) → ℂ :=
  Fin.snoc (α := fun _ => ℂ) (cplx (pairMid p q)) 1
def pairParamY (p q : RPoint d) : Fin (d + 1) → ℂ :=
  Fin.snoc (α := fun _ => ℂ) (cplx (pairHalfDiff p q))
    (-((inner ℝ (pairMid p q) (pairHalfDiff p q) : ℝ) : ℂ))
def pairFlat (p q : RPoint d) : Set (SkewIdx (d + 1) → ℂ) :=
  evalFlat (pairParamV p q) (pairParamY p q)
def zBlock (z : SkewIdx (d + 1) → ℂ) : SkewIdx d → ℂ := fun ij =>
  z ⟨(ij.1.1.castSucc, ij.1.2.castSucc), by simpa using ij.2⟩
private lemma skewMatrix_transpose (e : ℕ) (z : SkewIdx e → ℂ) :
    Matrix.transpose (skewMatrix z) = -skewMatrix z := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [skewMatrix, h, lt_asymm h]
  · subst j
    simp [skewMatrix]
  · simp [skewMatrix, h, lt_asymm h]
private lemma skewMatrix_quadratic_eq_zero (e : ℕ) (z : SkewIdx e → ℂ)
    (x : Fin e → ℂ) : x ⬝ᵥ (skewMatrix z).mulVec x = 0 := by
  have hs := Matrix.dotProduct_transpose_mulVec (skewMatrix z) x x
  rw [skewMatrix_transpose] at hs
  have hs' : -(x ⬝ᵥ (skewMatrix z).mulVec x) = x ⬝ᵥ (skewMatrix z).mulVec x := by
    simpa only [Matrix.neg_mulVec, dotProduct_neg] using hs
  have hsum : (x ⬝ᵥ (skewMatrix z).mulVec x) +
      (x ⬝ᵥ (skewMatrix z).mulVec x) = 0 := by
    have h0 : 0 = (x ⬝ᵥ (skewMatrix z).mulVec x) +
        (x ⬝ᵥ (skewMatrix z).mulVec x) := by
      simpa using congrArg (fun y : ℂ => y + (x ⬝ᵥ (skewMatrix z).mulVec x)) hs'
    exact h0.symm
  have h2 : (2 : ℂ) * (x ⬝ᵥ (skewMatrix z).mulVec x) = 0 := by
    simpa [two_mul] using hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
private lemma cplx_dot_inner {e : ℕ} (x y : RPoint e) :
    cplx x ⬝ᵥ cplx y = ((inner ℝ x y : ℝ) : ℂ) := by
  simp [dotProduct, cplx, PiLp.inner_apply, mul_comm]
private lemma skewMatrix_snoc_castSucc (z : SkewIdx (d + 1) → ℂ)
    (x : Fin d → ℂ) (i : Fin d) :
    (skewMatrix z).mulVec (Fin.snoc x (1 : ℂ)) i.castSucc =
      (skewMatrix (zBlock z)).mulVec x i +
        z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, skewMatrix, zBlock]
private lemma skewMatrix_snoc_last (e : ℕ) (z : SkewIdx (e + 1) → ℂ)
    (x : Fin e → ℂ) :
    (skewMatrix z).mulVec (Fin.snoc x (1 : ℂ)) (Fin.last e) =
      - (x ⬝ᵥ fun i : Fin e => z ⟨(i.castSucc, Fin.last e), Fin.castSucc_lt_last i⟩) := by
  have hlast (i : Fin e) : ¬ Fin.last e < i.castSucc := by
    exact not_lt_of_ge (Fin.le_last _)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, skewMatrix, mul_comm, hlast]
private def extendPairFlatCoordinates (Z : SkewIdx d → ℂ) (c : Fin d → ℂ) :
    SkewIdx (d + 1) → ℂ := fun a =>
  if h : a.1.2 = Fin.last d then
    let hfirst : a.1.1 ≠ Fin.last d := ne_of_lt (by simpa [h] using a.2)
    c (a.1.1.castPred hfirst)
  else
    let hj : a.1.2 ≠ Fin.last d := h
    let hi : a.1.1 ≠ Fin.last d := Fin.ne_of_lt (Fin.lt_of_lt_of_le a.2 (Fin.le_last _))
    Z ⟨(a.1.1.castPred hi, a.1.2.castPred hj),
      (Fin.castPred_lt_castPred_iff (hi := hi) (hj := hj)).2 a.2⟩
private lemma zBlock_extendPairFlatCoordinates (Z : SkewIdx d → ℂ) (c : Fin d → ℂ) :
    zBlock (extendPairFlatCoordinates Z c) = Z := by
  ext ij
  simp [zBlock, extendPairFlatCoordinates, Fin.castPred_castSucc]
private lemma lastColumn_extendPairFlatCoordinates (Z : SkewIdx d → ℂ)
    (c : Fin d → ℂ) (i : Fin d) :
    extendPairFlatCoordinates Z c ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩ = c i := by
  simp [extendPairFlatCoordinates, Fin.castPred_castSucc]
theorem mem_pairFlat_iff (p q : RPoint d) (z : SkewIdx (d + 1) → ℂ) :
    z ∈ pairFlat p q ↔
      (skewMatrix (zBlock z)).mulVec (cplx (pairMid p q)) +
          (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) =
        cplx (pairHalfDiff p q) := by
  change (skewMatrix z).mulVec (Fin.snoc (cplx (pairMid p q)) 1) =
      Fin.snoc (cplx (pairHalfDiff p q))
        (-((inner ℝ (pairMid p q) (pairHalfDiff p q) : ℝ) : ℂ)) ↔
    (skewMatrix (zBlock z)).mulVec (cplx (pairMid p q)) +
        (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) =
      cplx (pairHalfDiff p q)
  constructor
  · intro h
    funext i
    have hi := congrFun h i.castSucc
    simpa [skewMatrix_snoc_castSucc] using hi
  · intro h
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hquad := skewMatrix_quadratic_eq_zero d (zBlock z) (cplx (pairMid p q))
      have hdot := congrArg (fun w : Fin d → ℂ => cplx (pairMid p q) ⬝ᵥ w) h
      have hcol :
          cplx (pairMid p q) ⬝ᵥ
              (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) =
            ((inner ℝ (pairMid p q) (pairHalfDiff p q) : ℝ) : ℂ) := by
        rw [dotProduct_add, hquad, zero_add] at hdot
        simpa [cplx_dot_inner] using hdot
      simp [skewMatrix_snoc_last, hcol]
    · have hi := congrFun h i
      simpa [skewMatrix_snoc_castSucc] using hi
theorem mem_pairFlat_inter_iff (p q p' q' : RPoint d) (z : SkewIdx (d + 1) → ℂ)
    (hz : z ∈ pairFlat p q) :
    z ∈ pairFlat p' q' ↔
      zBlock z ∈ evalFlat (cplx ((p' - p) + (q' - q))) (cplx ((p' - p) - (q' - q))) := by
  classical
  let Z := skewMatrix (zBlock z)
  let m := pairMid p q
  let m' := pairMid p' q'
  let y := pairHalfDiff p q
  let y' := pairHalfDiff p' q'
  let u := p' - p
  let w := q' - q
  have hbase := (mem_pairFlat_iff p q z).mp hz
  change Z.mulVec (cplx m) +
      (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) = cplx y at hbase
  rw [mem_pairFlat_iff p' q' z]
  change (Z.mulVec (cplx m') +
      (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) = cplx y') ↔
    Z.mulVec (cplx (u + w)) = cplx (u - w)
  have hm : m' - m = (1 / 2 : ℝ) • (u + w) := by
    dsimp [m, m', u, w, pairMid]
    module
  have hy : y' - y = (1 / 2 : ℝ) • (u - w) := by
    dsimp [y, y', u, w, pairHalfDiff]
    module
  have hmC : cplx (m' - m) = (1 / 2 : ℂ) • cplx (u + w) := by
    ext i
    simp [cplx, hm]
    ring
  have hyC : cplx (y' - y) = (1 / 2 : ℂ) • cplx (u - w) := by
    ext i
    simp [cplx, hy]
  have hmSubC : cplx (m' - m) = cplx m' - cplx m := by
    ext i
    simp [cplx]
  have hySubC : cplx (y' - y) = cplx y' - cplx y := by
    ext i
    simp [cplx]
  have hcancel {a b : Fin d → ℂ}
      (h : (1 / 2 : ℂ) • a = (1 / 2 : ℂ) • b) : a = b := by
    have h' := congrArg (fun x : Fin d → ℂ => (2 : ℂ) • x) h
    simpa [smul_smul] using h'
  constructor
  · intro hsecond
    have hlin : Z.mulVec (cplx m') - Z.mulVec (cplx m) = cplx y' - cplx y := by
      calc
        Z.mulVec (cplx m') - Z.mulVec (cplx m) =
            (Z.mulVec (cplx m') +
              (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩)) -
            (Z.mulVec (cplx m) +
              (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩)) := by abel
        _ = cplx y' - cplx y := by rw [hsecond, hbase]
    have hdiff : Z.mulVec (cplx (m' - m)) = cplx (y' - y) := by
      rw [hmSubC, hySubC, Matrix.mulVec_sub]
      exact hlin
    have hscaled : (1 / 2 : ℂ) • Z.mulVec (cplx (u + w)) =
        (1 / 2 : ℂ) • cplx (u - w) := by
      rw [hmC, hyC, Matrix.mulVec_smul] at hdiff
      exact hdiff
    exact hcancel hscaled
  · intro hEval
    have hscaled := congrArg (fun x : Fin d → ℂ => (1 / 2 : ℂ) • x) hEval
    have hdiff : Z.mulVec (cplx (m' - m)) = cplx (y' - y) := by
      rw [hmC, hyC, Matrix.mulVec_smul]
      exact hscaled
    have hlin : Z.mulVec (cplx m') - Z.mulVec (cplx m) = cplx y' - cplx y := by
      rw [hmSubC, hySubC, Matrix.mulVec_sub] at hdiff
      exact hdiff
    calc
      Z.mulVec (cplx m') +
          (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩) =
        (Z.mulVec (cplx m') - Z.mulVec (cplx m)) +
          (Z.mulVec (cplx m) +
            (fun i : Fin d => z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩)) := by abel
      _ = (cplx y' - cplx y) + cplx y := by rw [hlin, hbase]
      _ = cplx y' := by abel
private lemma aeval_totalDegree_le_of_linearVars {σ τ : Type*} [DecidableEq σ] [Fintype σ]
    (φ : σ → MvPolynomial τ ℂ)
    (hφ : ∀ i, (φ i).totalDegree ≤ 1) (f : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval φ f).totalDegree ≤ f.totalDegree := by
  classical
  have hsum : MvPolynomial.aeval φ f =
      ∑ s ∈ f.support, MvPolynomial.aeval φ (MvPolynomial.monomial s (f.coeff s)) := by
    calc
      MvPolynomial.aeval φ f = MvPolynomial.aeval φ
          (∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s)) :=
            congrArg (MvPolynomial.aeval φ) (MvPolynomial.as_sum f)
      _ = ∑ s ∈ f.support, MvPolynomial.aeval φ (MvPolynomial.monomial s (f.coeff s)) := by
        rw [MvPolynomial.aeval_sum]
  calc
    (MvPolynomial.aeval φ f).totalDegree =
        (∑ s ∈ f.support, MvPolynomial.aeval φ (MvPolynomial.monomial s (f.coeff s))).totalDegree := by
          rw [hsum]
    _ ≤ f.totalDegree := by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro s hs
      have hsD : s.sum (fun _ e => e) ≤ f.totalDegree := by
        exact MvPolynomial.le_totalDegree hs
      rw [MvPolynomial.aeval_monomial, Finsupp.prod]
      calc
        (MvPolynomial.C (f.coeff s) *
            ∏ i ∈ s.support, φ i ^ s i).totalDegree ≤
          (MvPolynomial.C (f.coeff s)).totalDegree +
            (∏ i ∈ s.support, φ i ^ s i).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + ∑ i ∈ s.support, s i := by
          apply Nat.add_le_add
          · simp
          · calc
              (∏ i ∈ s.support, φ i ^ s i).totalDegree ≤
                  ∑ i ∈ s.support, (φ i ^ s i).totalDegree := by
                    exact MvPolynomial.totalDegree_finsetProd _ _
              _ ≤ ∑ i ∈ s.support, s i := by
                apply Finset.sum_le_sum
                intro i hi
                exact (MvPolynomial.totalDegree_pow (φ i) (s i)).trans
                  ((Nat.mul_le_mul_left (s i) (hφ i)).trans_eq (by simp))
              _ = s.sum (fun _ e => e) := by
                rw [Finsupp.sum_fintype _ _ (by simp)]
                exact Finset.sum_subset (Finset.subset_univ _) (by
                  intro i hi hnot
                  simp [Finsupp.notMem_support_iff.mp hnot])
        _ ≤ f.totalDegree := by
          rw [zero_add]
          rw [show (∑ i ∈ s.support, s i) = s.sum (fun _ e => e) by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            exact Finset.sum_subset (Finset.subset_univ _) (by
              intro i hi hnot
              simp [Finsupp.notMem_support_iff.mp hnot])]
          exact hsD
private lemma finsupp_sum_id_eq_sum_self {σ : Type*} [Fintype σ] (f : σ →₀ ℕ) :
    f.sum (fun _ e => e) = f.sum (fun _ => id) := by
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  simp
private lemma finite_restrictTotalDegreeExponents (σ : Type*) [Fintype σ] (D : ℕ) :
    Finite {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} := by
  classical
  have hbounded : Finite {m : σ →₀ ℕ // ∀ a, m a ≤ D} :=
    ((Set.Finite.pi' fun _ => Set.finite_le_nat D).preimage
      DFunLike.coe_injective.injOn).to_subtype
  letI : Finite {m : σ →₀ ℕ // ∀ a, m a ≤ D} := hbounded
  refine Finite.of_injective (fun m : {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} =>
    (⟨m.1, fun a => ?_⟩ : {m : σ →₀ ℕ // ∀ a, m a ≤ D})) ?_
  · by_cases ha : m.1 a = 0
    · exact ha ▸ Nat.zero_le _
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)).trans m.2
  · intro a b h
    apply Subtype.ext
    exact congrArg (fun x : {m : σ →₀ ℕ // ∀ a, m a ≤ D} => x.1) h
private lemma finrank_restrictTotalDegree_eq_choose (σ : Type*) [Fintype σ]
    [DecidableEq σ] (D : ℕ) :
    Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ ℂ D) =
      Nat.choose (D + Fintype.card σ) (Fintype.card σ) := by
  classical
  let S : Set (σ →₀ ℕ) := {m | m.sum (fun _ e => e) ≤ D}
  have hfinite := finite_restrictTotalDegreeExponents σ D
  letI : Finite S := by
    change Finite {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D}
    exact hfinite
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} := Fintype.ofFinite _
  have hdim : Module.finrank ℂ (MvPolynomial.restrictTotalDegree σ ℂ D) =
      Fintype.card {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D} := by
    change Module.finrank ℂ (MvPolynomial.restrictSupport ℂ S) = _
    rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ S)]
    rfl
  let E := {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ D}
  let total (m : E) : Fin (D + 1) := ⟨m.1.sum (fun _ e => e), Nat.lt_succ_of_le m.2⟩
  let fiberEquiv (k : Fin (D + 1)) : {m : E // total m = k} ≃
      {m : σ →₀ ℕ // m.sum (fun _ => id) = k.val} := {
    toFun := fun m => ⟨m.1.1, by
      have h := congrArg Fin.val m.2
      exact (finsupp_sum_id_eq_sum_self m.1.1).symm.trans h⟩
    invFun := fun m => ⟨⟨m.1, by
      have hsum : m.1.sum (fun _ e => e) = k.val :=
        (finsupp_sum_id_eq_sum_self m.1).trans m.2
      rw [hsum]
      exact Nat.lt_succ_iff.mp k.isLt⟩, by
      apply Fin.ext
      have hsum : m.1.sum (fun _ e => e) = k.val :=
        (finsupp_sum_id_eq_sum_self m.1).trans m.2
      exact hsum⟩
    left_inv := by intro m; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro m; apply Subtype.ext; rfl
  }
  let F := (Equiv.sigmaFiberEquiv total).symm
  letI : Finite E := hfinite
  letI : Fintype E := Fintype.ofFinite E
  letI : ∀ k : Fin (D + 1), Fintype {m : E // total m = k} := fun _ => Fintype.ofFinite _
  have hcard : Fintype.card E = Nat.choose (D + Fintype.card σ) (Fintype.card σ) := by
    calc
      Fintype.card E = ∑ k : Fin (D + 1),
          Fintype.card {m : E // total m = k} := by
        rw [Fintype.card_congr F, Fintype.card_sigma]
      _ = ∑ k : Fin (D + 1), Nat.multichoose (Fintype.card σ) k.val := by
        congr 1
        funext k
        letI : Finite {P : σ →₀ ℕ // P.sum (fun _ => id) = k.val} := by
          apply Finite.of_injective (fiberEquiv k).symm
          exact Equiv.injective (fiberEquiv k).symm
        letI : Fintype {P : σ →₀ ℕ // P.sum (fun _ => id) = k.val} := Fintype.ofFinite _
        rw [Fintype.card_congr (fiberEquiv k)]
        rw [Fintype.card_congr (Sym.equivNatSum σ k.val).symm]
        simp [Sym.card_sym_eq_multichoose]
      _ = ∑ k ∈ Finset.range (D + 1), Nat.multichoose (Fintype.card σ) k := by
        rw [← Fin.sum_univ_eq_sum_range]
      _ = Nat.choose (D + Fintype.card σ) (Fintype.card σ) := by
        rw [Nat.sum_range_multichoose]
  rw [hdim]
  exact hcard
private def pairFlatSubstitution (p q : RPoint d) :
    SkewIdx (d + 1) → MvPolynomial (SkewIdx d) ℂ := fun a =>
  if hlast : a.1.2 = Fin.last d then
    let hi : a.1.1 ≠ Fin.last d := ne_of_lt (by simpa [hlast] using a.2)
    let i := a.1.1.castPred hi
    MvPolynomial.C (R := ℂ) (cplx (pairHalfDiff p q) i) -
      (skewMatrixOver (fun ij : SkewIdx d =>
        (MvPolynomial.X ij : MvPolynomial (SkewIdx d) ℂ))).mulVec
        (fun j => MvPolynomial.C (R := ℂ) (cplx (pairMid p q) j)) i
  else
    let hi : a.1.1 ≠ Fin.last d :=
      Fin.ne_of_lt (Fin.lt_of_lt_of_le a.2 (Fin.le_last _))
    let hj : a.1.2 ≠ Fin.last d := hlast
    MvPolynomial.X (⟨(a.1.1.castPred hi, a.1.2.castPred hj),
      (Fin.castPred_lt_castPred_iff (hi := hi) (hj := hj)).2 a.2⟩ : SkewIdx d)
private lemma pairFlatSubstitution_degree (p q : RPoint d) (a : SkewIdx (d + 1)) :
    (pairFlatSubstitution p q a).totalDegree ≤ 1 := by
  classical
  by_cases hlast : a.1.2 = Fin.last d
  · have hi : a.1.1 ≠ Fin.last d := ne_of_lt (by simpa [hlast] using a.2)
    let i := a.1.1.castPred hi
    have hentry (j : Fin d) :
        (skewMatrixOver (fun ij : SkewIdx d =>
          (MvPolynomial.X ij : MvPolynomial (SkewIdx d) ℂ)) i j).totalDegree ≤ 1 := by
      by_cases hij : i < j
      · simp [skewMatrixOver, hij]
      · by_cases hji : j < i
        · simp [skewMatrixOver, hij, hji, MvPolynomial.totalDegree_neg]
        · simp [skewMatrixOver, hij, hji]
    have hrow :
        ((skewMatrixOver (fun ij : SkewIdx d =>
          (MvPolynomial.X ij : MvPolynomial (SkewIdx d) ℂ))).mulVec
          (fun j => MvPolynomial.C (R := ℂ) (cplx (pairMid p q) j)) i).totalDegree ≤ 1 := by
      simp only [Matrix.mulVec, dotProduct]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro j hj
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hentry j)
    rw [pairFlatSubstitution, dif_pos hlast]
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) (by simpa [MvPolynomial.totalDegree_neg, i] using hrow))
  · simp [pairFlatSubstitution, hlast]
private lemma pairFlatSubstitution_eval (p q : RPoint d)
    (z : {z : SkewIdx (d + 1) → ℂ // z ∈ pairFlat p q})
    (a : SkewIdx (d + 1)) :
    MvPolynomial.aeval (zBlock z.1) (pairFlatSubstitution p q a) = z.1 a := by
  classical
  by_cases hlast : a.1.2 = Fin.last d
  · have hi : a.1.1 ≠ Fin.last d := ne_of_lt (by simpa [hlast] using a.2)
    let i := a.1.1.castPred hi
    have hsub : (⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩ : SkewIdx (d + 1)) = a := by
      apply Subtype.ext
      apply Prod.ext
      · simp [i, Fin.castPred_castSucc]
      · exact hlast.symm
    have hmem := (mem_pairFlat_iff p q z.1).mp z.2
    have hrow :
        MvPolynomial.aeval (zBlock z.1)
          ((skewMatrixOver (fun ij : SkewIdx d =>
            (MvPolynomial.X ij : MvPolynomial (SkewIdx d) ℂ))).mulVec
            (fun j => MvPolynomial.C (R := ℂ) (cplx (pairMid p q) j)) i) =
          (skewMatrix (zBlock z.1)).mulVec (cplx (pairMid p q)) i := by
      let ev : MvPolynomial (SkewIdx d) ℂ →+* ℂ :=
        (MvPolynomial.aeval (zBlock z.1)).toRingHom
      change ev
          ((skewMatrixOver (fun ij : SkewIdx d =>
            (MvPolynomial.X ij : MvPolynomial (SkewIdx d) ℂ))).mulVec
            (fun j => MvPolynomial.C (R := ℂ) (cplx (pairMid p q) j)) i) = _
      rw [RingHom.map_mulVec]
      have hmatrix :
          (skewMatrixOver (fun ij : SkewIdx d =>
            (MvPolynomial.X ij : MvPolynomial (SkewIdx d) ℂ))).map ev =
            skewMatrix (zBlock z.1) := by
        ext x y
        by_cases hxy : x < y
        · simp [skewMatrixOver, skewMatrix, ev, hxy]
        · by_cases hyx : y < x
          · simp [skewMatrixOver, skewMatrix, ev, hxy, hyx]
          · simp [skewMatrixOver, skewMatrix, ev, hxy, hyx]
      rw [hmatrix]
      congr 1
      funext j
      simp [ev, MvPolynomial.aeval_C]
    have hcoord := congrFun hmem i
    have hcol : z.1 a = cplx (pairHalfDiff p q) i -
        ((skewMatrix (zBlock z.1)).mulVec (cplx (pairMid p q)) i) := by
      have hlastcol :
          (skewMatrix (zBlock z.1)).mulVec (cplx (pairMid p q)) i + z.1 a =
            cplx (pairHalfDiff p q) i := by
        simpa [hsub] using hcoord
      calc
        z.1 a = (z.1 a + (skewMatrix (zBlock z.1)).mulVec
            (cplx (pairMid p q)) i) -
              (skewMatrix (zBlock z.1)).mulVec (cplx (pairMid p q)) i := by abel
        _ = cplx (pairHalfDiff p q) i -
            (skewMatrix (zBlock z.1)).mulVec (cplx (pairMid p q)) i := by
          have hs : z.1 a + (skewMatrix (zBlock z.1)).mulVec
              (cplx (pairMid p q)) i = cplx (pairHalfDiff p q) i := by
            simpa [add_comm] using hlastcol
          exact congrArg (fun t : ℂ => t -
            (skewMatrix (zBlock z.1)).mulVec (cplx (pairMid p q)) i) hs
    rw [pairFlatSubstitution, dif_pos hlast, map_sub, MvPolynomial.aeval_C, hrow]
    exact hcol.symm
  · let hi : a.1.1 ≠ Fin.last d :=
      Fin.ne_of_lt (Fin.lt_of_lt_of_le a.2 (Fin.le_last _))
    let hj : a.1.2 ≠ Fin.last d := hlast
    let ij : SkewIdx d := ⟨(a.1.1.castPred hi, a.1.2.castPred hj),
      (Fin.castPred_lt_castPred_iff (hi := hi) (hj := hj)).2 a.2⟩
    have hidx : (ij.1.1.castSucc, ij.1.2.castSucc) = a.1 := by
      apply Prod.ext <;> simp [ij, Fin.castPred_castSucc]
    have hidx' : (⟨(ij.1.1.castSucc, ij.1.2.castSucc), by simpa using ij.2⟩ :
        SkewIdx (d + 1)) = a := by
      apply Subtype.ext
      exact hidx
    rw [pairFlatSubstitution, dif_neg hlast]
    rw [MvPolynomial.aeval_X]
    simpa [zBlock, ij] using congrArg (fun x : SkewIdx (d + 1) => z.1 x) hidx'
private lemma card_skewIdx (d : ℕ) : Fintype.card (SkewIdx d) = Nat.choose d 2 := by
  classical
  change Fintype.card {ij : Fin d × Fin d // ij.1 < ij.2} = Nat.choose d 2
  rw [Fintype.card_subtype]
  simpa using (Fintype.card_product_filter_lt (α := Fin d))
set_option maxHeartbeats 2000000 in
theorem restrictionRank_pairFlat_le (p q : RPoint d) (D : ℕ) :
    restrictionRank (pairFlat p q) D ≤ Nat.choose (D + Nat.choose d 2) (Nat.choose d 2) := by
  classical
  let σ := SkewIdx (d + 1)
  let τ := SkewIdx d
  let sub : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
    MvPolynomial.aeval (pairFlatSubstitution p q)
  let L : MvPolynomial.restrictTotalDegree σ ℂ D →ₗ[ℂ]
      MvPolynomial.restrictTotalDegree τ ℂ D :=
    LinearMap.codRestrict _
      (sub.toLinearMap.comp (MvPolynomial.restrictTotalDegree σ ℂ D).subtype)
      (fun f => MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mpr <|
        (aeval_totalDegree_le_of_linearVars (pairFlatSubstitution p q)
          (pairFlatSubstitution_degree p q) f.1).trans
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.2))
  let ev : MvPolynomial.restrictTotalDegree τ ℂ D →ₗ[ℂ] (pairFlat p q → ℂ) :=
    LinearMap.pi fun z : pairFlat p q =>
      (MvPolynomial.aeval (zBlock z.1)).toLinearMap.comp
        (MvPolynomial.restrictTotalDegree τ ℂ D).subtype
  have hfactor : restrictionMap (pairFlat p q) D = ev.comp L := by
    apply LinearMap.ext
    intro f
    funext z
    change MvPolynomial.aeval z.1 f.1 =
      MvPolynomial.aeval (zBlock z.1)
        (MvPolynomial.aeval (pairFlatSubstitution p q) f.1)
    rw [MvPolynomial.comp_aeval_apply]
    apply congrArg (fun g : σ → ℂ => MvPolynomial.aeval g f.1)
    funext i
    exact (pairFlatSubstitution_eval p q z i).symm
  have hrank : restrictionRank (pairFlat p q) D ≤
      Module.finrank ℂ (MvPolynomial.restrictTotalDegree τ ℂ D) := by
    rw [restrictionRank, hfactor]
    let S : Set (τ →₀ ℕ) := {m | m.sum (fun _ e => e) ≤ D}
    letI : Finite S := by
      change Finite {m : τ →₀ ℕ // m.sum (fun _ e => e) ≤ D}
      exact finite_restrictTotalDegreeExponents τ D
    letI : Fintype S := Fintype.ofFinite S
    letI : Module.Finite ℂ (MvPolynomial.restrictTotalDegree τ ℂ D) := by
      change Module.Finite ℂ (MvPolynomial.restrictSupport ℂ S)
      exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ S)
    letI : Module.Finite ℂ (LinearMap.range ev) := Module.Finite.range ev
    have hdimEv : Module.finrank ℂ (LinearMap.range ev) ≤
        Module.finrank ℂ (MvPolynomial.restrictTotalDegree τ ℂ D) :=
      LinearMap.finrank_range_le (R := ℂ)
        (M := MvPolynomial.restrictTotalDegree τ ℂ D) ev
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range L ev)).trans
      hdimEv
  calc
    restrictionRank (pairFlat p q) D ≤
        Module.finrank ℂ (MvPolynomial.restrictTotalDegree τ ℂ D) := hrank
    _ = Nat.choose (D + Nat.choose d 2) (Nat.choose d 2) := by
      rw [finrank_restrictTotalDegree_eq_choose, card_skewIdx]
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.RadiusEnergy
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
def pointDistancePairs (Z : Finset (RPoint d)) (q : RPoint d) :
    Finset (RPoint d × RPoint d) :=
  Z.offDiag.filter fun e => dist q e.1 = dist q e.2
theorem collision_bound_of_energy_with_one_missing (L K E M : ℝ)
    (hM : 1 < M) (hL : 2 * M ≤ L) (hK₀ : 0 ≤ K)
    (hK : L - 1 ≤ K) (hKL : K ≤ L)
    (henergy : K ^ 2 ≤ (M - 1) * (E + K)) :
    L ^ 2 / (2 * M) ≤ E := by
  have hL₀ : 0 ≤ L - 1 := by linarith
  have hfirst : (L - 1) ^ 2 ≤ (M - 1) * (E + L) := by
    calc
      _ ≤ K ^ 2 := (sq_le_sq₀ hL₀ hK₀).mpr hK
      _ ≤ (M - 1) * (E + K) := henergy
      _ ≤ (M - 1) * (E + L) :=
        mul_le_mul_of_nonneg_left (by linarith : E + K ≤ E + L) (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hfirst (by linarith : 0 ≤ 2 * M)
  have hshift : 0 ≤ (M + 1) * L * (L - 2 * M) := by
    apply mul_nonneg
    · apply mul_nonneg <;> linarith
    · linarith
  apply (div_le_iff₀ (by linarith : 0 < 2 * M)).mpr
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < M - 1)).mp
  nlinarith [hscaled, hshift]
open Classical in
theorem pointDistancePairs_erase (Z : Finset (RPoint d)) (q : RPoint d) :
    pointDistancePairs (Z.erase q) q = pointDistancePairs Z q := by
  classical
  ext e
  simp only [pointDistancePairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase]
  constructor
  · tauto
  · rintro ⟨⟨h₁, h₂, hne⟩, heq⟩
    have h₁q : e.1 ≠ q := by
      intro h
      have hz : dist q e.2 = 0 := by simpa [h] using heq.symm
      exact hne (h.trans (dist_eq_zero.mp hz))
    have h₂q : e.2 ≠ q := by
      intro h
      have hz : dist q e.1 = 0 := by simpa [h] using heq
      exact hne ((dist_eq_zero.mp hz).symm.trans h.symm)
    exact ⟨⟨⟨h₁q, h₁⟩, ⟨h₂q, h₂⟩, hne⟩, heq⟩
open Classical in
theorem equalLengthPairs_star_card (Z : Finset (RPoint d)) (q : RPoint d) :
    (OAI.ErdosDistinctDistances.equalLengthPairs ((Z.erase q).image fun z => (q, z))).card =
      (pointDistancePairs Z q).card + (Z.erase q).card := by
  classical
  let U := Z.erase q
  let F := (U ×ˢ U).filter fun e => dist q e.1 = dist q e.2
  have himage : OAI.ErdosDistinctDistances.equalLengthPairs (U.image fun z => (q, z)) =
      F.image (fun e => ((q, e.1), (q, e.2))) := by
    ext e
    simp only [OAI.ErdosDistinctDistances.equalLengthPairs, F, Finset.mem_filter,
      Finset.mem_product, Finset.mem_image]
    aesop
  have hinj : Function.Injective (fun e : RPoint d × RPoint d => ((q, e.1), (q, e.2))) := by
    intro e e' h
    exact Prod.ext (congrArg (fun a => a.1.2) h) (congrArg (fun a => a.2.2) h)
  have hneq : (F.filter fun e => e.1 ≠ e.2) = pointDistancePairs U q := by
    ext e
    simp only [F, pointDistancePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    tauto
  have heq : (F.filter fun e => ¬ e.1 ≠ e.2) = U.diag := by
    ext e
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_diag, not_not]
    aesop
  rw [himage, Finset.card_image_of_injective _ hinj]
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun e => e.1 ≠ e.2)
  rw [hneq, heq, Finset.diag_card, pointDistancePairs_erase] at hsplit
  exact hsplit.symm
open Classical in
theorem pointDistancePairs_lower_bound (P Z : Finset (RPoint d)) (q : RPoint d)
    (hZ : Z ⊆ P) (hq : q ∈ P) (hlarge : 2 * Mcount P ≤ (Z.card : ℝ)) :
    (Z.card : ℝ) ^ 2 / (2 * Mcount P) ≤ (pointDistancePairs Z q).card := by
  classical
  let S := (Z.erase q).image fun z => (q, z)
  have hS : S ⊆ P.offDiag := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hzq, hzZ⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_offDiag.mpr ⟨hq, hZ hzZ, hzq.symm⟩
  have hcardS : S.card = (Z.erase q).card := by
    exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hOAI := OAI.ErdosDistinctDistances.equalLengthPairs_lower_bound S hS
  have hdist : OAI.ErdosDistinctDistances.distances P = distanceSet P := rfl
  rw [hdist, hcardS, equalLengthPairs_star_card] at hOAI
  have henergy : ((Z.erase q).card : ℝ) ^ 2 ≤
      (Mcount P - 1) * ((pointDistancePairs Z q).card + (Z.erase q).card) := by
    have h := Nat.cast_le (α := ℝ).mpr hOAI
    simpa [Mcount, distinctDistances] using h
  have hM₁ : 1 ≤ Mcount P := by
    dsimp [Mcount]
    have h := Nat.cast_nonneg (α := ℝ) (distinctDistances P)
    linarith
  have hZ₂ : 2 ≤ Z.card := by
    have : (2 : ℝ) ≤ Z.card := by linarith
    exact_mod_cast this
  have hP₂ : 2 ≤ P.card := hZ₂.trans (Finset.card_le_card hZ)
  have hdist₁ := OAI.ErdosDistinctDistances.one_le_card_distances hP₂
  rw [hdist] at hdist₁
  have hM : 1 < Mcount P := by
    have h : (1 : ℝ) ≤ distinctDistances P := by exact_mod_cast hdist₁
    dsimp [Mcount]
    linarith
  have hKL : ((Z.erase q).card : ℝ) ≤ Z.card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
  have hK : (Z.card : ℝ) - 1 ≤ (Z.erase q).card := by
    by_cases hqZ : q ∈ Z
    · have h := Z.card_erase_add_one hqZ
      have hr : ((Z.erase q).card : ℝ) + 1 = Z.card := by exact_mod_cast h
      linarith
    · have heq : Z.erase q = Z := by
        ext z
        simp only [Finset.mem_erase]
        constructor
        · tauto
        · intro hz
          exact ⟨fun h => hqZ (h ▸ hz), hz⟩
      rw [heq]
      linarith
  exact collision_bound_of_energy_with_one_missing _ _ _ _ hM hlarge
    (Nat.cast_nonneg _) hK hKL henergy
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.ERedBLocalAux
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
def ambientSkewMatrixPoly (i j : Fin d) : MvPolynomial (SkewIdx d) ℂ :=
  if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
  else if h : j < i then -MvPolynomial.X ⟨(j, i), h⟩ else 0
def ambientSection (p q : RPoint d) (Z : SkewIdx d → ℂ) :
    SkewIdx (d + 1) → ℂ := fun ij =>
  let hi : ij.1.1 ≠ Fin.last d :=
    Fin.ne_of_lt (lt_of_lt_of_le ij.2 (Fin.le_last _))
  if hj : ij.1.2 = Fin.last d then
    cplx (pairHalfDiff p q) (ij.1.1.castPred hi) -
      (skewMatrix Z).mulVec (cplx (pairMid p q)) (ij.1.1.castPred hi)
  else
    Z ⟨(ij.1.1.castPred hi, ij.1.2.castPred hj),
      (Fin.castPred_lt_castPred_iff (hi := hi) (hj := hj)).2 ij.2⟩
def ambientVarLift (p q : RPoint d) (ij : SkewIdx (d + 1)) :
    MvPolynomial (SkewIdx d) ℂ :=
  let hi : ij.1.1 ≠ Fin.last d :=
    Fin.ne_of_lt (lt_of_lt_of_le ij.2 (Fin.le_last _))
  if hj : ij.1.2 = Fin.last d then
    MvPolynomial.C (cplx (pairHalfDiff p q) (ij.1.1.castPred hi)) -
      ∑ j : Fin d, MvPolynomial.C (cplx (pairMid p q) j) *
        ambientSkewMatrixPoly (ij.1.1.castPred hi) j
  else
    MvPolynomial.X ⟨(ij.1.1.castPred hi, ij.1.2.castPred hj),
      (Fin.castPred_lt_castPred_iff (hi := hi) (hj := hj)).2 ij.2⟩
lemma zBlock_ambientSection (p q : RPoint d) (Z : SkewIdx d → ℂ) :
    zBlock (ambientSection p q Z) = Z := by
  funext ij
  simp [zBlock, ambientSection, Fin.castPred_castSucc]
lemma ambientSection_lastColumn (p q : RPoint d) (Z : SkewIdx d → ℂ)
    (i : Fin d) :
    ambientSection p q Z ⟨(i.castSucc, Fin.last d), Fin.castSucc_lt_last i⟩ =
      cplx (pairHalfDiff p q) i -
        (skewMatrix Z).mulVec (cplx (pairMid p q)) i := by
  simp [ambientSection]
lemma ambientSection_mem_pairFlat (p q : RPoint d) (Z : SkewIdx d → ℂ) :
    ambientSection p q Z ∈ pairFlat p q := by
  rw [mem_pairFlat_iff]
  rw [zBlock_ambientSection]
  ext i
  simp only [Pi.add_apply]
  rw [ambientSection_lastColumn]
  ring
lemma ambientSection_eq_of_mem_pairFlat (p q : RPoint d)
    (z : SkewIdx (d + 1) → ℂ) (hz : z ∈ pairFlat p q) :
    ambientSection p q (zBlock z) = z := by
  have hz' := (mem_pairFlat_iff p q z).mp hz
  funext ij
  let hi : ij.1.1 ≠ Fin.last d :=
    Fin.ne_of_lt (lt_of_lt_of_le ij.2 (Fin.le_last _))
  by_cases hj : ij.1.2 = Fin.last d
  · have heq := congrFun hz' (ij.1.1.castPred hi)
    have hidx : ij = ⟨((ij.1.1.castPred hi).castSucc, Fin.last d),
        Fin.castSucc_lt_last (ij.1.1.castPred hi)⟩ := by
      apply Subtype.ext
      exact Prod.ext (Fin.castSucc_castPred _ hi) hj
    have hsame :
        (⟨((ij.1.1.castPred hi).castSucc, Fin.last d),
          Fin.castSucc_lt_last (ij.1.1.castPred hi)⟩ : SkewIdx (d + 1)) =
        ⟨(ij.1.1, Fin.last d), lt_of_lt_of_le ij.2 (Fin.le_last _)⟩ := by
      apply Subtype.ext
      exact Prod.ext (Fin.castSucc_castPred _ hi) rfl
    rw [hidx]
    simp [ambientSection]
    rw [← congrArg z hsame]
    have hcoord := heq
    simp only [Pi.add_apply] at hcoord
    linear_combination -hcoord
  · have hleft : Fin.castSucc (ij.1.1.castPred hi) = ij.1.1 :=
      Fin.castSucc_castPred _ hi
    have hright : Fin.castSucc (ij.1.2.castPred hj) = ij.1.2 :=
      Fin.castSucc_castPred _ hj
    simp [ambientSection, hj, zBlock, hleft, hright]
lemma eval_ambientSkewMatrixPoly (Z : SkewIdx d → ℂ) (i j : Fin d) :
    MvPolynomial.eval Z (ambientSkewMatrixPoly i j) = skewMatrix Z i j := by
  by_cases hij : i < j
  · simp [ambientSkewMatrixPoly, skewMatrix, hij]
  · by_cases hji : j < i
    · simp [ambientSkewMatrixPoly, skewMatrix, hij, hji]
    · have hij' : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      simp [ambientSkewMatrixPoly, skewMatrix, hij, hji]
lemma eval_ambientVarLift (p q : RPoint d) (Z : SkewIdx d → ℂ)
    (ij : SkewIdx (d + 1)) :
    MvPolynomial.eval Z (ambientVarLift p q ij) = ambientSection p q Z ij := by
  let hi : ij.1.1 ≠ Fin.last d :=
    Fin.ne_of_lt (lt_of_lt_of_le ij.2 (Fin.le_last _))
  by_cases hj : ij.1.2 = Fin.last d
  · simp [ambientVarLift, ambientSection, hj, eval_ambientSkewMatrixPoly,
      Matrix.mulVec, dotProduct, mul_comm]
  · simp [ambientVarLift, ambientSection, hj, Fin.castPred_castSucc]
lemma ambientSkewMatrixPoly_degree (i j : Fin d) :
    (ambientSkewMatrixPoly i j).totalDegree ≤ 1 := by
  by_cases hij : i < j
  · simp [ambientSkewMatrixPoly, hij]
  · by_cases hji : j < i
    · simp [ambientSkewMatrixPoly, hij, hji]
    · simp [ambientSkewMatrixPoly, hij, hji]
lemma ambientLinearEntry_degree (p q : RPoint d) (i : Fin d) :
    (∑ j : Fin d, MvPolynomial.C (cplx (pairMid p q) j) *
      ambientSkewMatrixPoly i j).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  calc
    (MvPolynomial.C (cplx (pairMid p q) j) * ambientSkewMatrixPoly i j).totalDegree ≤
        (MvPolynomial.C (cplx (pairMid p q) j)).totalDegree +
          (ambientSkewMatrixPoly i j).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 1 := add_le_add (by simp) (ambientSkewMatrixPoly_degree i j)
    _ = 1 := by norm_num
lemma ambientVarLift_degree (p q : RPoint d) (ij : SkewIdx (d + 1)) :
    (ambientVarLift p q ij).totalDegree ≤ 1 := by
  let hi : ij.1.1 ≠ Fin.last d :=
    Fin.ne_of_lt (lt_of_lt_of_le ij.2 (Fin.le_last _))
  by_cases hj : ij.1.2 = Fin.last d
  · simp only [ambientVarLift, hj]
    calc
      (MvPolynomial.C (cplx (pairHalfDiff p q) (ij.1.1.castPred hi)) -
          ∑ j : Fin d, MvPolynomial.C (cplx (pairMid p q) j) *
            ambientSkewMatrixPoly (ij.1.1.castPred hi) j).totalDegree ≤
          max 0 (∑ j : Fin d, MvPolynomial.C (cplx (pairMid p q) j) *
            ambientSkewMatrixPoly (ij.1.1.castPred hi) j).totalDegree :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) le_rfl)
      _ ≤ 1 := max_le (by omega) (ambientLinearEntry_degree p q _)
  · simp [ambientVarLift, hj]
lemma totalDegree_bind₁_le_of_vars_le_one {σ τ : Type*}
    (g : σ → MvPolynomial τ ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (f : MvPolynomial σ ℂ) : (MvPolynomial.bind₁ g f).totalDegree ≤ f.totalDegree := by
  classical
  have hsum : MvPolynomial.bind₁ g f =
      ∑ m ∈ f.support, MvPolynomial.bind₁ g (MvPolynomial.monomial m (f.coeff m)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hsum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.bind₁_monomial]
  by_cases hc : f.coeff m = 0
  · simp [hc]
  ·
    calc
      (MvPolynomial.C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i).totalDegree ≤
          (MvPolynomial.C (f.coeff m)).totalDegree +
            (∏ i ∈ m.support, g i ^ m i).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ m.support, (g i ^ m i).totalDegree :=
        (add_le_add) (by simp) (MvPolynomial.totalDegree_finsetProd _ _)
      _ ≤ ∑ i ∈ m.support, m i := by
        simp only [zero_add]
        apply Finset.sum_le_sum
        intro i hi
        simpa using (MvPolynomial.totalDegree_pow (g i) (m i)).trans
          (Nat.mul_le_mul_left (m i) (hg i))
      _ = m.sum fun _ e => e := by simp [Finsupp.sum]
      _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
lemma ambientSection_eq_fun_eval (p q : RPoint d) (Z : SkewIdx d → ℂ)
    (f : MvPolynomial (SkewIdx (d + 1)) ℂ) :
    MvPolynomial.eval Z (MvPolynomial.bind₁ (ambientVarLift p q) f) =
      MvPolynomial.eval (ambientSection p q Z) f := by
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) Z
      (MvPolynomial.bind₁ (ambientVarLift p q) f) =
    MvPolynomial.eval₂Hom (RingHom.id ℂ) (ambientSection p q Z) f
  rw [MvPolynomial.eval₂Hom_bind₁]
  apply congrArg (fun h : SkewIdx (d + 1) → ℂ =>
    MvPolynomial.eval₂Hom (RingHom.id ℂ) h f)
  funext ij
  exact eval_ambientVarLift p q Z ij
end Reduction
end
end DistinctDistances
end
