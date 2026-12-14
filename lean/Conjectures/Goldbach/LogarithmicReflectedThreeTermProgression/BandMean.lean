import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cheb

/-! ## Single-band normalization

Independent divisibility events give a finite probability measure.
Its sixth exponential moment bounds the part beyond the Chebyshev range.
-/

noncomputable section
namespace ShortAP
open Finset
namespace SingleBand

theorem split_sum (P : Finset ℕ) (f : Finset ℕ → Finset ℕ → ℝ) :
    (∑ s ∈ P.powerset, ∑ t ∈ s.powerset, f s t) =
    ∑ t ∈ P.powerset, ∑ u ∈ (P \ t).powerset, f (t ∪ u) t := by
  calc
    _ = ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, if t ⊆ s then f s t else 0 := by
      refine sum_congr rfl fun s hs => ?_
      rw [← sum_filter]
      have e : P.powerset.filter (· ⊆ s) = s.powerset := by
        ext t
        rw [mem_filter, mem_powerset, mem_powerset]
        exact and_iff_right_of_imp fun ht => ht.trans (mem_powerset.mp hs)
      rw [e]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_filter]
      symm
      have h : t ⊆ P := mem_powerset.mp ht
      refine sum_nbij' (fun u => t ∪ u) (fun s => s \ t) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu
        have hu' := mem_powerset.mp hu
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h (hu'.trans sdiff_subset)), subset_union_left⟩
      · intro s hs
        obtain ⟨hs', _⟩ := mem_filter.mp hs
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hs') (Subset.refl _))
      · intro u hu
        have hd := disjoint_of_subset_right (mem_powerset.mp hu) disjoint_sdiff_self_right
        exact union_sdiff_cancel_left hd
      · intro s hs
        exact union_sdiff_of_subset (mem_filter.mp hs).2

def mass (P s : Finset ℕ) : ℝ :=
  (∏ p ∈ s, 1/(p:ℝ)) * ∏ p ∈ P \ s, (1-1/(p:ℝ))

theorem total (P : Finset ℕ) : (∑ s ∈ P.powerset, mass P s) = 1 := by
  unfold mass
  rw [← prod_add]
  simp

theorem mass_moment (P : Finset ℕ) (b : ℝ) :
    (∑ s ∈ P.powerset, b^s.card * mass P s) = ∏ p ∈ P, (1+(b-1)/(p:ℝ)) := by
  calc
    _ = ∏ p ∈ P, (b*(1/(p:ℝ)) + (1-1/(p:ℝ))) := by
      rw [prod_add (fun p : ℕ => b*(1/(p:ℝ))) (fun p => 1-1/(p:ℝ))]
      refine sum_congr rfl fun s _ => ?_
      rw [mass, prod_mul_distrib, prod_const, mul_assoc]
    _ = _ := by
      refine prod_congr rfl fun p _ => ?_
      ring

theorem mass_nonneg (P s : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ mass P s := by
  refine mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun p hp => ?_)
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast (hP p (mem_sdiff.mp hp).1).one_lt
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hp1.le)

theorem mean_expand (P : Finset ℕ) (a : ℕ → ℝ) :
    (∑ s ∈ P.powerset, (∑ t ∈ s.powerset, a t.card) * mass P s) =
      ∑ t ∈ P.powerset, a t.card * ∏ p ∈ t, 1/(p:ℝ) := by
  simp only [sum_mul]
  rw [split_sum P (fun s t => a t.card * mass P s)]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ u ∈ (P \ t).powerset, (a t.card * ∏ p ∈ t, 1/(p:ℝ)) * mass (P \ t) u := by
      refine sum_congr rfl fun u hu => ?_
      have hd := disjoint_of_subset_right (mem_powerset.mp hu) disjoint_sdiff_self_right
      have h : P \ (t ∪ u) = (P \ t) \ u := by ext; simp; tauto
      rw [mass, mass, prod_union hd, h]
      ring
    _ = _ := by rw [← mul_sum, total, mul_one]

theorem prod_bound (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hM : 1/80 ≤ ∏ p ∈ P, (1-1/(p:ℝ))) (b : ℕ) :
    (∏ p ∈ P, (1+(b:ℝ)/(p:ℝ))) ≤ 80^b := by
  have h_inv := one_div_le_one_div_of_le (by norm_num) hM
  rw [one_div (∏ p ∈ P, (1-1/(p:ℝ)))] at h_inv
  rw [show (1 : ℝ) / (1/80) = 80 by norm_num] at h_inv
  calc
    _ ≤ ∏ p ∈ P, (1-1/(p:ℝ))⁻¹ ^ b := by
      refine prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro p hp
      have hp1 : 1 < (p:ℝ) := by exact_mod_cast (hP p hp).one_lt
      have hp0 : 0 < (p:ℝ) := by linarith
      have h : 0 < 1 - 1/(p:ℝ) := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
      have ht : 0 < 1/(p:ℝ) := by positivity
      have hk : 1 + 1/(p:ℝ) ≤ (1 - 1/(p:ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ h]
        nlinarith [sq_nonneg (1/(p:ℝ))]
      rw [div_eq_mul_one_div (b:ℝ)]
      exact (one_add_mul_le_pow (by linarith : -2 ≤ 1/(p:ℝ)) b).trans
        (pow_le_pow_left₀ (by positivity) hk b)
    _ ≤ _ := by
      rw [prod_pow, prod_inv_distrib]
      exact pow_le_pow_left₀ (inv_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 1/80).trans hM)) h_inv b

def mean (P : Finset ℕ) (U : ℕ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset, U s.card * mass P s

private theorem tail_budget (j M : ℕ) (h : 2^(62+j) ≤ M) :
    (80:ℝ)^5 / 2^M ≤ ((4:ℝ)⁻¹)^(j+1) := by
  have hM : 40 + 2*(j+1) ≤ M := by
    refine le_trans ?_ h
    rw [pow_add]
    have ht : j < 2^j := Nat.lt_two_pow_self
    omega
  have hpow : (2:ℝ)^40 * 4^(j+1) ≤ 2^M := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hM
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (80:ℝ)^5 ≤ 2^40)
    (by positivity)).trans hpow

private theorem upper_point (U : ℕ → ℝ) (j M : ℕ) (hz : U 0 = 1)
    (hs : ∀ m, 1 ≤ m → m ≤ M → U m ≤ ((4:ℝ)⁻¹)^(j+1))
    (hu : ∀ m, U m ≤ 3^m) (s : Finset ℕ) :
    U s.card ≤ (if s = ∅ then 1 else 0) + ((4:ℝ)⁻¹)^(j+1) + (6:ℝ)^s.card / 2^M := by
  by_cases he : s = ∅
  · rw [ite_eq_left he, he, card_empty, hz]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [ite_eq_right he, zero_add]
  by_cases h : s.card ≤ M
  · exact le_add_of_le_of_nonneg (hs _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he)) h)
      (by positivity)
  refine (hu _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [le_div_iff₀ (by positivity), show (6:ℝ) = 3*2 by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_ge h))
    (by positivity)

theorem mean_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hM : 1/80 ≤ ∏ p ∈ P, (1-1/(p:ℝ))) (U : ℕ → ℝ) (j M : ℕ)
    (hsize : 2^(62+j) ≤ M) (hz : U 0 = 1) (hn : ∀ m, 0 ≤ U m)
    (hs : ∀ m, 1 ≤ m → m ≤ M → U m ≤ ((4:ℝ)⁻¹)^(j+1))
    (hu : ∀ m, U m ≤ 3^m) :
    (∏ p ∈ P, (1-1/(p:ℝ))) ≤ mean P U ∧
    mean P U ≤ (∏ p ∈ P, (1-1/(p:ℝ))) * (1+160*((4:ℝ)⁻¹)^(j+1)) := by
  have h0 : mass P ∅ = ∏ p ∈ P, (1-1/(p:ℝ)) := by simp [mass]
  constructor
  · have ht := single_le_sum (f := fun s : Finset ℕ => U s.card * mass P s)
      (fun s _ => mul_nonneg (hn _) (mass_nonneg P s hP)) (mem_powerset.mpr (empty_subset P))
    rwa [card_empty, hz, one_mul, h0] at ht
  have h6 : (∑ s ∈ P.powerset, (6:ℝ)^s.card * mass P s) ≤ 80^5 := by
    rw [mass_moment]
    convert prod_bound P hP hM 5 using 1
    norm_num
  have h6' := (div_le_div_of_nonneg_right h6
    (by positivity : 0 ≤ (2:ℝ)^M)).trans (tail_budget j M hsize)
  let δ := ((4:ℝ)⁻¹)^(j+1)
  calc
    mean P U ≤ ∑ s ∈ P.powerset, ((if s = ∅ then mass P s else 0) +
        δ * mass P s + (6:ℝ)^s.card * mass P s / 2^M) := by
      refine sum_le_sum fun s _ => ?_
      have h := mul_le_mul_of_nonneg_right (upper_point U j M hz hs hu s) (mass_nonneg P s hP)
      rwa [add_mul, add_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div] at h
    _ ≤ (∏ p ∈ P, (1-1/(p:ℝ))) + δ + δ := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_powerset.mpr (empty_subset P)),
        h0, ← mul_sum, total, mul_one, ← sum_div]
      exact add_le_add le_rfl h6'
    _ ≤ _ := by
      have hd : 0 ≤ δ := by unfold δ; positivity
      change _ ≤ _ * (1 + 160*δ)
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) hd]
end SingleBand

def bandMu (j : ℕ) (P : Finset ℕ) : ℝ := SingleBand.mean P (bandU j)

def bandCount (P : Finset ℕ) (x : ℤ) : ℕ := (P.filter (fun p : ℕ => (p:ℤ) ∣ x)).card

theorem bandMu_bounds (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hM : 1/80 ≤ ∏ p ∈ P, (1-1/(p:ℝ))) :
    (∏ p ∈ P, (1-1/(p:ℝ))) ≤ bandMu j P ∧
    bandMu j P ≤ (∏ p ∈ P, (1-1/(p:ℝ))) * (1+160*((4:ℝ)⁻¹)^(j+1)) := by
  exact SingleBand.mean_bounds P hP hM (bandU j) j (bandM j) le_rfl (bandU_zero j)
    (bandU_nonneg j) (fun _ => bandU_small) (bandU_le_pow j)

theorem bandMu_expand (j : ℕ) (P : Finset ℕ) :
    bandMu j P = ∑ t ∈ P.powerset, bandCoef j t.card * ∏ p ∈ t, 1/(p:ℝ) := by
  unfold bandMu SingleBand.mean
  simp_rw [bandU_powerset]
  exact SingleBand.mean_expand P (bandCoef j)

end ShortAP
