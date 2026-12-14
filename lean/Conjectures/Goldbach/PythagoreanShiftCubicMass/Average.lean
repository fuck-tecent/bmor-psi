import Conjectures.Goldbach.PythagoreanShiftCubicMass.Residues
import Conjectures.Goldbach.PythagoreanShiftCubicMass.SmallProduct
import Conjectures.Goldbach.PythagoreanShiftCubicMass.Bounds
import Conjectures.Goldbach.PythagoreanShiftCubicMass.Large

noncomputable section
open Filter Finset
namespace ShiftCube

private def primesTo (K : ℕ) := (Icc 6 K).filter Nat.Prime
private def weight (N k p : ℕ) : ℝ :=
  if p ∣ badValue N k then 1330 / (p:ℝ) else 0

private lemma weight_nonneg (N k p : ℕ) : 0 ≤ weight N k p := by
  unfold weight
  split <;> positivity

/-- Each additional prime in a squarefree divisor has at most seven possible
residues. Split off the endpoint error before summing over divisors. -/
private lemma divisor_sum (N K : ℕ) (hNK : 50 * K ^ 2 ≤ N)
    (S : Finset ℕ) (hs : S ⊆ primesTo K) :
    (∑ k ∈ Icc 1 K, ∏ p ∈ S, weight N k p) ≤
    (K:ℝ) * (∏ p ∈ S, 9310 / (p:ℝ)^2) + ∏ p ∈ S, 9310 / (p:ℝ) := by
  have hp : ∀ p ∈ S, p.Prime ∧ 5 < p := by
    intro p h
    obtain ⟨hi,hprime⟩ := mem_filter.mp (hs h)
    exact ⟨hprime,(mem_Icc.mp hi).1⟩
  let D := ∏ p ∈ S, p
  let T := (Icc 1 K).filter (fun k => ∀ p ∈ S, p ∣ badValue N k)
  have hc : (T.card:ℝ) ≤ ((K:ℝ) / D + 1) * 7 ^ S.card := by
    calc
      _ ≤ (((K / D : ℕ) : ℝ) + 1) * 7 ^ S.card := by
        exact_mod_cast badValue_card_le N K S hp hNK
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add_left Nat.cast_div_le _) (by positivity)
  calc
    _ = (T.card:ℝ) * (∏ p ∈ S, 1330 / (p:ℝ)) := by
      simp only [weight, prod_ite_zero, ← sum_filter, sum_const, nsmul_eq_mul, T]
    _ ≤ ((K:ℝ) / D + 1) * 7 ^ S.card * (∏ p ∈ S, 1330 / (p:ℝ)) :=
      mul_le_mul_of_nonneg_right hc (prod_nonneg fun _ _ => by positivity)
    _ = _ := by
      simp only [D, Nat.cast_prod, prod_div_distrib, prod_const, prod_pow,
        show (9310:ℝ) = 7 * 1330 by norm_num, mul_pow]
      ring

private lemma small_mean (N K : ℕ) (hNK : 50 * K ^ 2 ≤ N) :
    (∑ k ∈ Icc 1 K, ∏ p ∈ primesTo K, (1 + weight N k p)) ≤
    (K:ℝ) * (∏ p ∈ primesTo K, (1 + 9310 / (p:ℝ)^2)) +
      ∏ p ∈ primesTo K, (1 + 9310 / (p:ℝ)) := by
  simp only [prod_one_add]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun S h => divisor_sum N K hNK S (mem_powerset.mp h)

private lemma cube_local {x : ℝ} (h : 1 ≤ x) :
    (1 + 10 / x)^3 ≤ 1 + 1330 / x := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one h
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hx.le, sq_nonneg (x-1)]

private lemma small_bound (N K k : ℕ) :
    (∏ p ∈ (bad N k).filter (fun p => ¬ K < p), (1 + 10 / (p:ℝ)))^3 ≤
    ∏ p ∈ primesTo K, (1 + weight N k p) := by
  let s := (bad N k).filter (fun p => ¬ K < p)
  have hh (p : ℕ) (h : p ∈ s) : p ∈ primesTo K ∧ p ∣ badValue N k := by
    obtain ⟨hb,hle⟩ := mem_filter.mp h
    obtain ⟨hf,h5⟩ := mem_filter.mp hb
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hf
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, le_of_not_gt hle⟩,hp⟩,hd⟩
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ s, (1 + weight N k p) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      obtain ⟨hm,hd⟩ := hh p hp
      rw [weight, ite_eq_left hd]
      exact cube_local (by exact_mod_cast (mem_filter.mp hm).2.pos)
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le₀ (fun p hp => (hh p hp).1)
      · exact fun p _ => add_nonneg zero_le_one (weight_nonneg N k p)
      · exact fun p _ _ => le_add_of_nonneg_right (weight_nonneg N k p)

private lemma comparison (N K : ℕ) (hNK : 50 * K^2 ≤ N)
    (hsub : shifts N ⊆ Icc 1 K) (D : ℝ) (hD : 0 < D)
    (hlarge : ∀ k ∈ shifts N,
      (∏ p ∈ (bad N k).filter (fun p => K < p), (1 + 10 / (p:ℝ)))^3 ≤ D) :
    (∑ k ∈ shifts N, (∏ p ∈ bad N k, (1 + 10 / (p:ℝ)))^3) ≤
      D * ((K:ℝ) * (∏ p ∈ primesTo K, (1 + 9310 / (p:ℝ)^2)) +
        ∏ p ∈ primesTo K, (1 + 9310 / (p:ℝ))) := by
  calc
    _ ≤ ∑ k ∈ shifts N, D * (∏ p ∈ primesTo K, (1 + weight N k p)) := by
      apply sum_le_sum
      intro k hk
      rw [← prod_filter_mul_prod_filter_not (bad N k) (fun p => K < p)
        (fun p => 1 + 10 / (p:ℝ)), mul_pow]
      exact mul_le_mul (hlarge k hk) (small_bound N K k)
        (pow_nonneg (prod_nonneg fun _ _ => by positivity) _) hD.le
    _ ≤ D * (∑ k ∈ Icc 1 K, ∏ p ∈ primesTo K, (1 + weight N k p)) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        prod_nonneg fun p _ => add_nonneg zero_le_one (weight_nonneg N k p)
    _ ≤ _ := mul_le_mul_of_nonneg_left (small_mean N K hNK) hD.le

/-- The cubic moments of the collision losses have bounded mean. -/
theorem average (hcut : ∀ᶠ N : ℕ in atTop,
    50 * ⌊(Real.log (N : ℝ))^(5/2 : ℝ)⌋₊ ^ 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (∑ k ∈ shifts N, (∏ p ∈ bad N k, (1 + 10 / (p:ℝ)))^3) ≤
      C * ((shifts N).card : ℝ) := by
  obtain ⟨D,hD,hlarge⟩ := large_bound
  obtain ⟨E,hE,hquad⟩ := product_sq_bound 9310 (by norm_num)
  obtain ⟨F,hF,hsmall⟩ := small_product 9310 (by norm_num)
  refine ⟨60 * D * (E + F), by positivity, ?_⟩
  let K (N : ℕ) := ⌊(Real.log (N:ℝ)) ^ (5/2:ℝ)⌋₊
  have ht : Tendsto K atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hcut, hlarge, ht.eventually hsmall, ht.eventually (eventually_ge_atTop 60)]
    with N hn hl hs hk
  have hc : (K N : ℝ) ≤ 60 * ((shifts N).card : ℝ) := by exact_mod_cast shifts_card N hk
  calc
    _ ≤ _ := comparison N (K N) hn (filter_subset _ _) D hD hl
    _ ≤ D * ((K N:ℝ) * E + F * (K N:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hquad _) (by positivity)) hs) hD.le
    _ = D * (E+F) * (K N:ℝ) := by ring
    _ ≤ D * (E+F) * (60 * ((shifts N).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end ShiftCube
