import Conjectures.Goldbach.BuchstabD1aMultibandL1.Expansion
/- Adapted from tazocin and Goldbach-Proofs contributors, WeakChenUnrestrictedComplementMass and PortWangSieveS1BaseCountLowerPremise, Apache-2.0. -/
noncomputable section
namespace ChenMass.Pack.Hybrid
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (block_half rough_cut)
variable {N k : ℕ} {η z x y d t : ℝ}
theorem block_cost (R : ℕ) :
    ∃ J : ℕ, 4*(R+2)+3 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      4 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J := by
  obtain ⟨C,_,hc⟩ := rosserWholeCost_dyadic R
  let m := (R+1)^2
  refine ⟨max (4*(R+2)+3) (m+1),le_max_left _ _,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4*C)] with k hk
  calc
    _ ≤ 4 * (C * (1+(k:ℝ))^m) := mul_le_mul_of_nonneg_left (hc k) (by norm_num)
    _ ≤ (1+(k:ℝ))^(m+1) := by
      rw [← mul_assoc,pow_succ']
      exact mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_right _ _)

private theorem frame_mark {ν : ℝ} (h : wideCell z x y d t) (hsmall : z ≤ 9/100)
    (η : ℝ) (h2 : 2 ≤ N) (hu : N ≤ 2^k) (hd : 2 ≤ ⌊(N:ℝ)^d⌋₊) :
    Ready z 0 d ν k ⌊(N:ℝ)^d⌋₊ (band η z N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hm : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have hle {a : ℝ} (ha : a ≤ 1) : (N:ℝ)^a ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  obtain ⟨hz,hy,hzd⟩ := widecell_levels h
  refine ⟨⟨hz.le,(hz.trans hzd).le,by norm_num,by linarith only [h.pos,h.low,h.order,h.cost],fun _ _ => Or.inl (Or.inl hsmall)⟩,hd,?_,?_,fun p hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^d)).trans
      (Real.rpow_le_rpow (by positivity) hm (hz.trans hzd).le)
  · exact (Nat.floor_le_of_le (hle (show d ≤ 1 by linarith only [h.pos,h.low,h.order,h.cost]))).trans hu
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm hz.le)
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans
    (hle (by linarith only [h.cap])))).trans hu

theorem window_data (fit : Fits z y d) (hsmall : z ≤ 9/100) (h : wideCell z x y d t) (hη : 0 < η) (hη' : η ≤ z) :
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ seed : ArithmeticFunction ℝ, Seed η N seed →
        WangS7.FlexSplit (WangS7.FourChoice WangS7.hybridShape) J k (↑(upperWeight η z x y d N seed) : ℕ → ℝ) := by
  obtain ⟨hz,hy,hzd⟩ := widecell_levels h
  have hmark := h.mode
  · let R := ⌈1/(η/2)⌉₊
    obtain ⟨J,hJ,hcost⟩ := block_cost R
    refine ⟨J,?_⟩
    have hη2 := half_pos hη
    have hd := Point.level_ready hz.le hzd
    filter_upwards [hcost,rough_cut hη2, eventually_ge_atTop ((R+2)*100000),
      eventually_on_block hd] with k hc hr hk hd'
    intro N h2 hl hu seed hs
    have hD := (hd' N hl η d le_rfl).1
    have hp (p : ℕ) (hm : p ∈ band η z N) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
      (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
    rw [upperWeight,← mul_assoc]
    intro ν hn hn2
    apply raw_fixed (frame_mark h hsmall η h2 hu hD) fit (by linarith only [h.cost]) hn hn2 hk hη2 (le_refl R)
      (fun p hm => (hp p hm).le) _ hJ hc
    · intro n
      change ‖((markWeight N x y * seed) n:ℂ)‖ ≤ _
      simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero] using
        mark_seed_bound h2 hη' hs h.low y n
    · exact mark_seed_length hu hs hy.le
    intro p hm he
    exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)

set_option maxHeartbeats 1200000 in
theorem upgrade {w : ArithmeticFunction ℝ} {J : ℕ} {ε : ℝ}
    (hlow : WangS7.LowerAt (WangS7.FourChoice WangS7.hybridShape) J k ε)
    (he : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hsup : Supported (raisedLevel k) w)
    (hc : ∀ r, w r ≠ 0 → Nat.Coprime N r)
    (hb : ∀ r, |w r| ≤ (r.divisors.card : ℝ)^2)
    (hf : WangS7.FlexSplit (WangS7.FourChoice WangS7.hybridShape) J k (↑w : ℕ → ℝ)) :
    FIGold.upperSum N w ≤ (N:ℝ) * oddTotientMass (raisedLevel k) w + ε * base N := by
  have hle : raisedLevel k ≤ WangS7.hbMax k :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by norm_num [WangS7.limit]))
  have hs : Supported (WangS7.hbMax k) (-w) := by
    intro r hr
    have h : w r = 0 := hsup r (fun h => hr ⟨h.1,h.2.trans hle⟩)
    simp [h]
  have hn : WangS7.FlexSplit (WangS7.FourChoice WangS7.hybridShape) J k (↑(-w) : ℕ → ℝ) := by
    intro ν hν hν'
    have a : WangS2.Bins.Expansion WangS7.hybridShape k J ν (↑w : ℕ → ℝ) ((1+(k:ℝ))^J) :=
      hf ν hν hν'
    simpa only [WangS2.Bins.Expansion,neg_one_mul,neg_apply] using a.scale (-1) (by norm_num)
  have hh := hlow N he hl hu (-w) hs (by simpa using hc) ⟨2,by decide,by simpa using hb⟩ hn
  have hm : oddTotientMass (WangS7.hbMax k) (-w) = -oddTotientMass (raisedLevel k) w := by
    simp only [oddTotientMass,ArithmeticFunction.neg_apply,neg_div,sum_neg_distrib]
    apply congrArg Neg.neg
    apply Eq.symm
    apply sum_subset
    · intro r hr
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl hle h₁,h₂⟩
    intro r hr hn
    have hr' := mem_filter.mp hr
    rw [hsup r (fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr'.1).1,h.2⟩,h.1⟩)),zero_div]
  have hu' : FIGold.upperSum N (-w) = -FIGold.upperSum N w := by
    simp [FIGold.upperSum,divisorSum,mul_neg]
  rw [hm,hu'] at hh
  linarith only [hh]

theorem weighted (fit : Fits z y d) (hsmall : z ≤ 9/100) (h : wideCell z x y d t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      targetSum N z x y ≤ (rate0 z x y t + ε) * base N := by
  have he' := half_pos hε
  obtain ⟨η,hη,hη',hseed⟩ := widecell_seed h he'
  obtain ⟨J,hsp⟩ := window_data fit hsmall h hη hη'
  obtain ⟨hz,hy,hzd⟩ := widecell_levels h
  apply eventually_of_block
  filter_upwards [eventually_on_block hseed,
    WangS7.hybrid_lower LFunction_eq_zero_re J _ he', hsp,
    eventually_on_block (eventually_gt_atTop 1)]
    with k hseed' hup hsp' hn N hl hu hEven
  obtain ⟨aU,haU,hpoint,hm⟩ := hseed' N hl k hu
  have hN : 1 < N := hn N hl
  have hap := hsp' N hN hl hu aU haU
  have hsup := Ordinary.wideupper_support (x := x) (z := z) haU hu hy.le
    (hz.trans hzd).le h.cost
  have hs := upgrade hup hEven hl hu hsup
    (fun _ hnz => marked_coprime hN.le haU hη' hnz)
    (marked_divisors haU x y (rosserArithmeticWeight_abs_le_one _ _ _)) hap
  refine hpoint.trans (hs.trans ?_)
  refine (add_le_add_left hm _).trans_eq ?_
  ring

end ChenMass.Pack.Hybrid
end
