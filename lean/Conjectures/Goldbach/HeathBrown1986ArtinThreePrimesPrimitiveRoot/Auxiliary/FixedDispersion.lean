import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.HBSpectralFinal
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedGeo
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedBox
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedDispersion.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Dispersion estimate for the good pairs at shift one

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 015,
019 and 050 (Apache-2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).
The left frequency sum is smoothed before it is evaluated. The tail
estimates and the right frequency decomposition retain their original form.
-/

noncomputable section
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open BilateralLocal R15
namespace HBFixedSieve
namespace Price

set_option maxHeartbeats 700000 in
theorem sum_bound {M N Q D R k J P : ℕ} {x : R6Axis}
    {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} [R6Large (2^k)] (j : ℕ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hs : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hH : 3 ≤ (2:ℕ)^k) (hE : 2 ≤ r4E (2^k))
    (h : R6DispRanges (2^k) M N Q D R (r6BoxU (2^k)))
    (hx : R6Fit (2^k) M N Q D R (r5DispShort (2^k) N) x)
    (hsc : ScaledRows (2^k) M N Q D R) (hspec : SpectralRows k) :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    let F := r6DispF N Q D (r4ZeroE H N)
    let δ := r6BoxU H
    let B := r6DispB M Q D R δ
    HBFixedSieve.r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ
          (r5SquareBound s H N R e
            (fun C => r5GeoCost s N R e F B C k (r6DispM N e C (r5WSize (!s) R) δ)
              j δ (2*budget H N R e C))) := by
  intro H s F δ B
  have hδ : 0 < δ := Real.rpow_pos_of_pos r6_pos _
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N (hn.trans_le hp.order)).trans hp.upper
  refine HBFixedSieve.r5_good_geo j j (fun e C => r6DispY N e C δ)
    (fun e C => r6DispM N e C (r5WSize (!s) R) δ) (fun e C => 2*budget H N R e C)
    hp hs hv h.f_lower hδ h.first hδ h.nlarge h.height ?_ ?_
  · intro e he C hc
    refine ⟨mul_nonneg (by norm_num) (budget_nonneg _ _ _ _ _),h.second _ he _ hc,?_⟩
    intro σ hσ
    exact ⟨le_rfl,Nat.floor_mono (r6_Y_mono N e C hδ (mem_Icc.mp hσ).2)⟩
  intro e he inst C hc U hu hcross ξ _ t ht p hrow τ hτ i hi v _ T b hT z hz
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  by_cases hne : T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [r16Box,r6CompleteBox,r3GeoBox,sum_empty,sum_const_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (budget_nonneg _ _ _ _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  obtain ⟨n,hnT⟩ := hne
  have hV := (hT.2 _ hnT).1.le.trans (Nat.cast_le.mpr
    (r6_height_support hs.rpos hu hcross (mem_filter.mp hnT).1))
  obtain ⟨hρ,hσ,_⟩ := r6_rows_ranges hs.rpos hu hcross hrow
  obtain ⟨hoρ,hoσ,_,_⟩ := r6_rows_arith hu hrow
  obtain ⟨hcop,hlev⟩ := r6_rows_level h he hs.rpos hu hcross hrow hz
  exact row_bound rfl hH hE hn hN hs.rpos h hx hsc hspec he hc (mem_Icc.mp hρ).1 hσ
    hoρ hoσ hz hcop hlev ht hτ hi hT hV

set_option maxHeartbeats 700000 in
theorem reduced_bound {k M N Q D R J P j : ℕ} {A₀ A : ℕ → ℝ} {x : R6Axis}
    {ell : ℕ → ℕ → ℂ} [R6Large (2^k)]
    (hp : R4Physical (2^k) P M N A₀ A)
    (hs : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hH : 64 ≤ (2:ℕ)^k) (hE₀ : 2 ≤ r4E (2^k))
    (h : R6DispRanges (2^k) M N Q D R (r6BoxU (2^k)))
    (hx : R6Fit (2^k) M N Q D R (r5DispShort (2^k) N) x)
    (hsc : ScaledRows (2^k) M N Q D R) (hspec : SpectralRows k)
    (ht : R6Rapid (2^k) j (r6BoxU (2^k)) (1/((2^k:ℕ):ℝ)^2)) :
    HBFixedSieve.r5GoodCost (2^k) M N Q D R A ell ≤
      r6DispCost (2^k) M N Q D R J k 2 (r6BoxU (2^k)) (budget (2^k) N R) := by
  let H : ℕ := 2^k
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  let s := r5DispShort H N
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have he' := r4_zero_e_pos (by positivity : 0 < (2^k:ℕ)) N
  have hqd : Q*D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans h.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hs.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hs.qpos).trans hqd
  have hE : r4ZeroE H N ≤ H :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hs.qpos hs.dpos)).trans h.qde).trans hN
  obtain ⟨hf,hb⟩ := r6_cut_pos hn hm hs.qpos hs.dpos hs.rpos he' hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hs.rpos hf hb h.height
  have h₂ : 2 ≤ H := (by decide : 2 ≤ 64).trans hH
  have h₃ : 3 ≤ H := (by decide : 3 ≤ 64).trans hH
  refine (sum_bound j hp hs hv h₃ hE₀ h hx hsc hspec).trans ?_
  refine sum_le_sum fun d _ => sum_le_sum fun e he => ?_
  refine mul_le_mul_of_nonneg_left (r6_phys_reduced ht hH hm hs.rpos hq hd hR hN hF
    d e _ _ (r6_color_mono s H N R e ?_)) (by norm_num)
  intro C hc
  have hc' := (r5_centers_range h.nlarge hc).2.2
  have hC : C ≤ H^3 :=
    hc'.trans ((Nat.mul_le_mul h₃ (Nat.mul_le_mul hN
      ((r6_T_size s hs.rpos).1.trans hR))).trans_eq (by ring))
  have he'' : e ≤ H^2 :=
    (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h₂ hE).trans_eq (sq H).symm)
  exact r6_geo_reduced ht hH hs.rpos hn hR hF hB hC he'' _ _ _

theorem good_of_rows (hrow : ∀ᶠ k : ℕ in atTop, SpectralRows k) :
    FixedBound HBFixedSieve.r5GoodCost := by
  intro J P a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  obtain ⟨j,hj⟩ := r6_rapid 2 (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [ht.eventually r6_large,ht.eventually r6_disp_ranges,r6_slow J,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    scaled_rows P,hrow,ht.eventually (r4_E_large.eventually_ge_atTop 2),
    ht.eventually_ge_atTop 64,ht.eventually hj]
    with k hh hr hl hP ha hsc hspec hE hH htail H M N A₀ A hp Q D R hs hlim ell hv
  have : R6Large H := hh
  obtain ⟨x,hx⟩ := r6_fit hp hs hP
  have hg := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    (Real.rpow_pos_of_pos r6_pos _) (r6_mono (by norm_num : (1/1000000:ℝ) ≤ 1/1000))
  refine (reduced_bound hp hs hv hH hE hg hx (hsc M N Q D R A₀ A hp hs) hspec htail).trans ?_
  exact (cost_total (sharp_fit hx hlim) rfl hl hx hg).le.trans (r6_cost_pay hx
    (by simpa only [Function.comp_apply,one_mul] using ha))

end Price

theorem r6_good : FixedBound HBFixedSieve.r5GoodCost :=
  Price.good_of_rows Spectral.r16_box_bound

end HBFixedSieve
