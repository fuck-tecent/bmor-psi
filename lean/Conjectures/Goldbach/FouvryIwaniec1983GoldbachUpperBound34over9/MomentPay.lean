import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MomentPayAxis
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MomentPayDefs
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.FracMoment
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.LongMoment
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveBranch

/-!
# The moving-residue good-pair estimate

The reduction after the square estimate is adapted from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 015 and 019 (Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
namespace FIGold

theorem Price.square_bound {H L M N Q D R F B k J e : ℕ} {x : R6Axis} [R6Large H]
    (hk : H = 2^k) (hH : 64 ≤ H) (hL : 0 < L) (hLH : L ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (hF : F ≤ H) (hB : B ≤ H) (hx : Price.sharp x)
    (h : R6Fit H M N Q D R (r5DispShort H N) x)
    (hl : R6Slow H k J) (hτ : R6Up H (r3Tau (H^128)) (13*r6ι))
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (he : e ∈ r4Aux H N)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ n ∈ r3SignedFrequencies B, ∀ r ∈ momentP (r5DispShort H N) H L R e,
      ‖ξ n r‖ ≤ 1) :
    momentSquare (r5DispShort H N) H L N R e F B ξ ≤ (H:ℝ)^(x.z-1591*r6ι) := by
  by_cases hS : r5DispShort H N = true
  · have hs : x.n < 4399/10000 := by
      rw [Price.n_eq_log h]
      exact of_decide_eq_true hS
    have hbr := Price.short_denom h hs hb
    have hlf : L*F ≤ H^4 := by
      refine (Nat.mul_le_mul hLH hF).trans ?_
      rw [← sq]
      exact pow_le_pow_right₀ (by omega) (by decide)
    have hdiv (n : ℕ) (hn : 0 < n) (hn' : n ≤ H^128) : n.divisors.card ≤ r3Tau (H^128) :=
      Finset.le_sup (f := fun i : ℕ => i.divisors.card) (mem_Icc.mpr ⟨hn,hn'⟩)
    have h₁ := r5_disp_short_aux he hS
    subst e
    rw [hS] at hξ ⊢
    obtain ⟨m,hm,hm',hcost⟩ := Price.short_cost_bound hx h hl hτ hf hb hs
    refine le_of_pow_le_pow_left₀ hm.ne' (by positivity) ?_
    unfold momentSquare
    rw [Nat.cast_one,mul_one]
    exact (frac_square_pow_le (by omega) hN hR hRH hbr (hB.trans_eq hk) hm hm' hL hlf hdiv
      (momentP true H L R 1) (filter_subset _ _) ξ hξ).trans hcost
  · have hS' := Bool.eq_false_iff.mpr hS
    have hs : 4399/10000 ≤ x.n := by
      rw [Price.n_eq_log h]
      exact le_of_not_gt fun hn => hS (decide_eq_true hn)
    rw [hS'] at hξ ⊢
    refine (long_moment (by omega) hL hLH hN hNH hR hRH (r4_aux_pos he)
      (Price.aux_le h he) hF hB (momentP false H L R e) ?_ ξ hξ).trans
      (Price.long_cost_bound hx h hl he hf hb hs)
    intro r hr
    obtain ⟨hr',hc⟩ := mem_filter.mp hr
    obtain ⟨hr'',hd⟩ := mem_filter.mp hr'
    obtain ⟨h₁,h₂⟩ := mem_product.mp hr''
    have h₂' : r.2 ∈ r4Rs H R := by simpa [r5W] using h₂
    exact ⟨mem_Icc.mpr (r4_zero_r_range h₁).2,mem_Icc.mpr (r4_zero_r_range h₂').2,
      hd.2.2,hc.2.symm,hd.2.1⟩

theorem r6_good : MoveBound goodCost := by
  intro J P a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  obtain ⟨j,hj⟩ := r6_rapid 2 (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [ht.eventually r6_large,ht.eventually r6_disp_ranges,r6_slow J,
    ht.eventually Price.tau_slow,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    ht.eventually_ge_atTop 64,ht.eventually hj]
    with k hh hr hl hτ hP ha hH htail H L _ hL' hLH M N A₀ A hp _ Q D R hs hlim ell hv hc
  have : R6Large H := hh
  obtain ⟨x,hx⟩ := r6_fit hp hs hP
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hg := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    hδ (r6_mono (by norm_num : (1/1000000:ℝ) ≤ 1/1000))
  let Z : ℕ → ℝ := fun _ => (H:ℝ)^(x.z-1591*r6ι)
  refine (good_cost_of_square j Z hp hs hv hc hLH hg.f_lower hδ hg.first ?_).trans
    (Price.phys_sum_bound hp hs hH hg hx hl htail
      (by simpa only [Function.comp_apply,one_mul] using ha)
      (dBand H L D) (filter_subset _ _) Z (fun _ _ => r6_exact _ _))
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have he := r4_zero_e_pos (by positivity : 0 < (2^k:ℕ)) N
  obtain ⟨hf,hb⟩ := r6_cut_pos hn hm hs.qpos hs.dpos hs.rpos he hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hs.rpos hf hb hg.height
  have hL : 0 < L := by
    have h₁ : 64 ≤ H := hH
    omega
  exact fun _ he' => Price.square_bound rfl hH hL hLH hn hN hs.rpos hR hF hB
    (Price.sharp_fit hx hlim) hx hl hτ (r6_fit_F hx hg) (r6_fit_B hx) he'

end FIGold
