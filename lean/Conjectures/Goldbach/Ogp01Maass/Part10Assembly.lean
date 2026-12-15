import Conjectures.Goldbach.Ogp01Maass.LocalSeries
import Conjectures.Goldbach.Ogp01Maass.Part8Moment
import Conjectures.Goldbach.Ogp01Maass.Part2Window
import Conjectures.Goldbach.Ogp01Maass.Part6Sieve
import Conjectures.Goldbach.Ogp01Maass.Part7Divisor
import Conjectures.Goldbach.Ogp01Maass.Part9Convolution

open Finset Filter
namespace MaassReduction

lemma sieve_transfer {a : ℕ → ℂ} {X : ℝ} {h : ℤ} {I : Finset ℕ}
    (hi : ∀ n ∈ I, 1 ≤ n ∧ (n:ℝ) ≤ X) :
    ∑ t ∈ unmarked (support I h) (pool X), ‖shifted a h t‖^2 ≤
    ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
      tags (pool X) ((n:ℤ)+h).toNat = 0 ∧ 0 < (n:ℤ)+h), ‖a n‖^2 := by
  let S := unmarked (support I h) (pool X)
  let back := fun t : ℕ => ((t:ℤ)-h).toNat
  have hs (t) (ht : t ∈ S) : back t ∈ I ∧ (back t:ℤ)+h = t ∧
      0 < (t:ℤ) ∧ tags (pool X) t = 0 := by
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    refine ⟨?_,?_,?_,he⟩ <;> simp [back,Int.toNat_of_nonneg hp.le,hn,hp]
  have hin : Set.InjOn back (S : Set ℕ) := by
    intro t ht s hs' e
    have he := (hs t ht).2.1
    rw [e, (hs s hs').2.1] at he
    exact (Int.ofNat_inj.mp he).symm
  change ∑ t ∈ S, ‖a (back t)‖^2 ≤ _
  rw [← sum_image (f := fun n => ‖a n‖^2) hin]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
  obtain ⟨hi',he,hp,hz⟩ := hs t ht
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hi _ hi').1,Nat.le_floor (hi _ hi').2⟩,
    by rw [he,Int.toNat_natCast]; exact hz, he.symm ▸ hp⟩

lemma support_le {X : ℝ} {I : Finset ℕ} {h : ℤ}
    (hi : ∀ n ∈ I, 1 ≤ n ∧ (n:ℝ) ≤ X) (hx : |(h:ℝ)| ≤ X) :
    unmarked (support I h) (pool X) ⊆ unmarked (Icc 1 ⌊2*X⌋₊) (pool X) := by
  intro t ht
  obtain ⟨ht,htg⟩ := mem_filter.mp ht
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩,htg⟩
  rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hp.le,Int.cast_add,Int.cast_natCast]
  linarith [(hi n hn).2,le_abs_self (h:ℝ)]

lemma absorb_offdiag {X Z R F U : ℝ} (hz : 0 < Z) (hf : 0 ≤ F)
    (hb : 2 * F ≤ Z^2 * R^2) (hu : U ≤ 2 * X^2 / Z^2) :
    F * U ≤ (1 * X * R)^2 := by
  refine (mul_le_mul_of_nonneg_left hu hf).trans ?_
  calc
    _ = 2 * F * (X^2 / Z^2) := by ring
    _ ≤ Z^2 * R^2 * (X^2 / Z^2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

-- The continuation here is for the actual coefficients, including level primes.
-- Its untwisted instance controls both the local series and the two short ends.
theorem both_estimates (analytic : Rankin.Analytic) (positive : Harcos.Positive) : TwoEstimates := by
  classical
  intro N χ f a hN hf hd ht hm ha _ _ B C ε hB hC he
  have H : Form χ f a := ⟨hN,hf,hd,ht,hm,ha⟩
  have mass := Rankin.short_mass (MaassMode.second hN hf hd.continuousOn hm ha) (analytic H)
  have coeffs := Rankin.series_bounds H mass
  have twist : TwistInput := Rankin.twist_of_continuation analytic
  have conv : ConvolutionInput := Harcos.reduction positive
  obtain ⟨X₀,h0⟩ := eventually_atTop.1 ((eventually_gt_atTop (1:ℝ)).and
    ((window_budget hB hC he).and ((sharp_estimate conv H mass).and
      ((sieve_bound twist H coeffs he).and (divisor_bound hC he)))))
  refine ⟨1,X₀,one_pos,?_⟩
  intro X h q I hx hh hhX _ hq hi ho
  obtain ⟨hx1,hw,hs,hm',hd'⟩ := h0 X hx
  have hx0 := zero_lt_one.trans hx1
  obtain ⟨hw,hu⟩ := hw q hq
  refine ⟨pool X, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨(pool_mem hp).1,Nat.cast_lt.mp (hw.trans_lt (pool_mem hp).2.1)⟩
  · have hnn : 0 ≤ harmonic ⌊2*X⌋₊ C := sum_nonneg fun _ _ => by positivity
    exact absorb_offdiag (show 0 < ceilingZ X from Real.exp_pos _) (by positivity) hu
      (pairs_bound hx0 (fun p hp => ⟨(pool_mem hp).1.pos,(pool_mem hp).2.2⟩)
        (hs h I hh hhX hi ho))
  · rw [one_mul,sq]
    have h₁ := (sieve_transfer (a := a) (h := h) hi).trans (hm' h hh hhX)
    have h₂ := (sum_le_sum_of_subset_of_nonneg (support_le hi hhX)
      (f := fun t => tau C t ^ 2) (fun _ _ _ => sq_nonneg _)).trans hd'
    exact mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hx0.le (Real.rpow_nonneg (Real.log_pos hx1).le _))

end MaassReduction
