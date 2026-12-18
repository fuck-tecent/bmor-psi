import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveEuler

/-! Dimension one for the probability of hitting a prescribed unit.
The limiting ratio controls all subsets of a tail, uniformly once its
upper endpoint is large. Adapted from Disc47.Dimension (Apache-2.0). -/
open Finset Filter Real Topology Mine41
open scoped Classical
noncomputable section
namespace Disc35
namespace Sieve

structure Dimension (f : Idl → ℝ) (k : ℕ) : Prop where
  regular : ∀ {B : ℝ}, 2 ≤ B → ∀ L, Regular f (primeBand B L)
  ratio : ∀ {a : ℝ}, 0 < a → a ≤ 1 →
    Tendsto (fun L => (V f (primeBand (a*L) L))⁻¹) atTop (𝓝 ((1/a)^k))

theorem log_euler_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => -log (euler (a*L) (b*L))) atTop (𝓝 (log (b/a))) := by
  have h := freq_band_limit ha hab
  have he : Tendsto (fun L : ℝ => 2*exp (-(a*L))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def,id_eq] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul 2
  have ht := ((he.const_mul 2).const_add 1).mul h
  rw [mul_zero,add_zero,one_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h ht
  · exact fun L => (log_est (a*L) (b*L) (fun _ hp => freq_small hp)).1
  exact fun L => (log_est (a*L) (b*L) (fun _ hp => freq_small hp)).2

theorem euler_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => (euler (a*L) (b*L))⁻¹) atTop (𝓝 (b/a)) := by
  have h := (log_euler_limit ha hab).rexp
  simpa only [exp_neg,exp_log (euler_pos ..),exp_log (div_pos (ha.trans_le hab) ha)] using h

variable {f : Idl → ℝ} {k : ℕ} {B M : ℝ} {s : Finset Idl}

theorem switch_set (hs : s ⊆ primeBand B M) {M' : ℝ} :
    s \ (s ∩ primeBand B M') ⊆ primeBand M' M := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_primeBand.mp (hs hp)
  exact mem_primeBand.mpr ⟨h₁,lt_of_not_ge (fun h =>
    hn (mem_inter.mpr ⟨hp,mem_primeBand.mpr ⟨h₁,h₂,h⟩⟩)),h₃⟩

theorem shrink_ratio (h : Dimension f k) {M' ρ : ℝ} (hb : 2 ≤ B) (hm : 2 ≤ M')
    (hs : s ⊆ primeBand B M) (hr : (V f (primeBand M' M))⁻¹ ≤ ρ) :
    V f (s ∩ primeBand B M') ≤ V f s * ρ := by
  have hv := ((h.regular hb M).sub hs).V_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hv.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (h.regular hm M).V_pos]
  have hp : 0 < V f (s ∩ primeBand B M') := ((h.regular hb M).sub (inter_subset_left.trans hs)).V_pos
  have he : V f (s \ (s ∩ primeBand B M')) * V f (s ∩ primeBand B M') = V f s :=
    prod_sdiff inter_subset_left
  exact (mul_le_mul_of_nonneg_left ((h.regular hm M).V_le (switch_set hs)) hp.le).trans_eq
    ((mul_comm ..).trans he)

theorem Dimension.uniform (h : Dimension f k) {a ε : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (he : 0 < ε) : ∀ᶠ M in atTop, ∀ B ≥ (2:ℝ), ∀ s ⊆ primeBand B M,
      V f (s ∩ primeBand B (a*M)) ≤ V f s * ((1/a)^k + ε) := by
  filter_upwards [(h.ratio ha hu).eventually_lt_const (lt_add_of_pos_right _ he),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))]
    with M ht hm B hb s hs
  exact shrink_ratio h hb hm hs ht.le

end Sieve

theorem freq_dimension : Sieve.Dimension freq 1 := by
  refine ⟨fun {B} _ L => (Sieve.band_primes B L).regular,?_⟩
  intro a ha hu
  simpa only [one_mul,pow_one,Sieve.euler] using Sieve.euler_ratio ha hu

end Disc35
end
