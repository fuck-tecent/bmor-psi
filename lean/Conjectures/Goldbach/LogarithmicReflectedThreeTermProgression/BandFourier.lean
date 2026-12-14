import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.BandMean
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.PolyBasic

/-! ## Fourier expansion on one band

The indicator of divisibility is a constant plus a scalar multiple of the
centered local factor. Expanding first and then grouping by the selected
local factors makes the empty coefficient exactly the independent mean.
-/

noncomputable section
namespace ShortAP
open Finset
namespace SingleBand

private def slope (p : ℕ) : ℝ := 1/(p:ℝ) - 1

private theorem slope_bound {p : ℕ} (hp : p.Prime) : |slope p| ≤ 1 := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have ht : 1/(p:ℝ) < 1 := (div_lt_one hp0).mpr hp1
  unfold slope
  rw [abs_of_neg (by linarith)]
  linarith [show 0 < 1/(p:ℝ) by positivity]

private theorem indicator {p : ℕ} (hp : p.Prime) (x : ℤ) :
    (if (p:ℤ) ∣ x then (1:ℝ) else 0) =
      slope p * FixedCluster.rp p x + 1/(p:ℝ) := by
  unfold slope
  by_cases h : (p:ℤ) ∣ x
  · rw [ite_eq_left h, FixedCluster.rp_dvd hp.two_le h]
    ring
  rw [ite_eq_right h, FixedCluster.rp_not_dvd h]
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp' : 0 < (p:ℝ) - 1 := by linarith
  field_simp
  ring

private theorem indicator_sum (P : Finset ℕ) (j : ℕ) (x : ℤ) :
    bandU j (bandCount P x) =
      ∑ s ∈ P.powerset, bandCoef j s.card * ∏ p ∈ s, if (p:ℤ) ∣ x then (1:ℝ) else 0 := by
  rw [bandCount, bandU_powerset]
  have h : (P.filter (fun p : ℕ => (p:ℤ) ∣ x)).powerset =
      P.powerset.filter (fun s : Finset ℕ => ∀ p ∈ s, (p:ℤ) ∣ x) := by
    ext s
    simp only [mem_filter, mem_powerset, subset_iff]
    grind
  rw [h, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_ite_zero, prod_const_one, mul_ite, mul_one, mul_zero]

private def raw (P : Finset ℕ) (j : ℕ) (t : Finset ℕ) : ℝ :=
  (∑ u ∈ (P \ t).powerset, bandCoef j (t ∪ u).card * ∏ p ∈ u, 1/(p:ℝ)) *
    ∏ p ∈ t, slope p

private theorem raw_empty (P : Finset ℕ) (j : ℕ) : raw P j ∅ = bandMu j P := by
  simp [raw, bandMu_expand]

private theorem raw_vanish (P : Finset ℕ) (j : ℕ) (t : Finset ℕ) (ht : bandDeg j < t.card) :
    raw P j t = 0 := by
  unfold raw
  rw [sum_eq_zero, zero_mul]
  intro u _
  rw [bandCoef_zero_of_lt (ht.trans_le (card_le_card (subset_union_left (s₂ := u)))), zero_mul]

private theorem expand_raw (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (x : ℤ) :
    bandU j (bandCount P x) =
      ∑ t ∈ P.powerset, raw P j t * ∏ p ∈ t, FixedCluster.rp p x := by
  let f := fun p => slope p * FixedCluster.rp p x
  let g := fun p : ℕ => 1/(p:ℝ)
  rw [indicator_sum]
  calc
    _ = ∑ s ∈ P.powerset, ∑ t ∈ s.powerset,
        bandCoef j s.card * ((∏ p ∈ t, f p) * ∏ p ∈ s \ t, g p) := by
      refine sum_congr rfl fun s hs => ?_
      rw [← mul_sum, ← prod_add]
      exact congrArg (_ * ·) (prod_congr rfl fun p hp => indicator (hP p (mem_powerset.mp hs hp)) x)
    _ = _ := by
      rw [split_sum P (fun s t => bandCoef j s.card * ((∏ p ∈ t, f p) * ∏ p ∈ s \ t, g p))]
      refine sum_congr rfl fun t _ => ?_
      rw [raw, sum_mul, sum_mul]
      refine sum_congr rfl fun u hu => ?_
      have hd := disjoint_of_subset_right (mem_powerset.mp hu) disjoint_sdiff_self_right
      rw [union_sdiff_cancel_left hd]
      dsimp only [f, g]
      rw [prod_mul_distrib]
      ring

private theorem raw_bound (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hM : 1/80 ≤ ∏ p ∈ P, (1-1/(p:ℝ))) {t : Finset ℕ} (ht : t ⊆ P) :
    |raw P j t| ≤ (2:ℝ)^t.card * 80^2 := by
  rw [raw, abs_mul, abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
    fun _ h => slope_bound (hP _ (ht h)))).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ (P \ t).powerset, (2:ℝ)^t.card * ∏ p ∈ u, (2/(p:ℝ)) := by
      refine sum_le_sum fun u hu => ?_
      have hd := disjoint_of_subset_right (mem_powerset.mp hu) disjoint_sdiff_self_right
      have hprod : 0 ≤ ∏ p ∈ u, 1/(p:ℝ) := prod_nonneg fun _ _ => by positivity
      rw [abs_mul, abs_of_nonneg hprod]
      refine (mul_le_mul_of_nonneg_right (bandCoef_bound j _) hprod).trans ?_
      rw [card_union_of_disjoint hd, pow_add, mul_assoc]
      apply le_of_eq
      congr 1
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by ring
    _ ≤ _ := by
      rw [← mul_sum, ← prod_one_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ ∏ p ∈ P, (1+2/(p:ℝ)) :=
          prod_le_prod_of_subset_of_one_le₀ sdiff_subset (fun _ _ => by positivity)
            fun _ _ _ => le_add_of_nonneg_right (by positivity)
        _ ≤ _ := by simpa using prod_bound P hP hM 2

private theorem norm_bound (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hM : 1/80 ≤ ∏ p ∈ P, (1-1/(p:ℝ))) {t : Finset ℕ} (ht : t ⊆ P) :
    |raw P j t / bandMu j P| ≤ 2000000^t.card := by
  have hm := hM.trans (bandMu_bounds P j hP hM).1
  have hm0 : 0 < bandMu j P := lt_of_lt_of_le (by norm_num) hm
  by_cases he : t = ∅
  · rw [he, raw_empty, div_self hm0.ne', abs_one, card_empty, pow_zero]
  rw [abs_div, abs_of_pos hm0]
  calc
    _ ≤ ((2:ℝ)^t.card * 80^2) / (1/80) :=
      div_le_div₀ (by positivity) (raw_bound P j hP hM ht) (by norm_num) hm
    _ = (2:ℝ)^t.card * 512000 := by ring
    _ ≤ (2:ℝ)^t.card * 1000000^t.card := by
      have h1 : 1 ≤ t.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (show (512000:ℝ) ≤ 1000000^1 by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) h1)
    _ = _ := by rw [← mul_pow]; norm_num

end SingleBand

open SingleBand

theorem band_expansion (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hM : 1/80 ≤ ∏ p ∈ P, (1-1/(p:ℝ))) :
    ∃ c : Finset ℕ → ℝ, c ∅=1 ∧ (∀ s ⊆ P, |c s| ≤ 2000000^s.card) ∧
      (∀ s ⊆ P, bandDeg j < s.card → c s = 0) ∧
      ∀ x : ℤ, bandU j (bandCount P x)/bandMu j P =
        ∑ s∈P.powerset, c s * ∏ p∈s, FixedCluster.rp p x := by
  have hm0 : 0 < bandMu j P := lt_of_lt_of_le (by norm_num) (hM.trans (bandMu_bounds P j hP hM).1)
  refine ⟨fun s => raw P j s / bandMu j P, ?_, fun _ hs => norm_bound P j hP hM hs, ?_, ?_⟩
  · dsimp only
    rw [raw_empty, div_self hm0.ne']
  · intro s _ hd
    dsimp only
    rw [raw_vanish P j s hd, zero_div]
  · intro x
    rw [expand_raw P j hP x, sum_div]
    exact sum_congr rfl fun s _ => (div_mul_eq_mul_div _ _ _).symm

end ShortAP
