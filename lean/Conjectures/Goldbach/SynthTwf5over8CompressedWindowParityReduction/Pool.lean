import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.HBLow
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.PairComplete
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Ranks

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveSbbSameBandPairLowerPremise/CountSaving.lean
Half-window endpoint and its prime sum at the new spectral level. -/
/- CountDefs -/
section

/-!
The prime pool uses the shorter right endpoint of BB.WinBlocks. Adapted from
WeakChenLi2026S2SieveLower/CountTarget.lean and CentralCount.lean,
Goldbach-Proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
-/
open Finset WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace BB.WinCount
open Wang2.Pack (Weight)
open BB.WinBlocks

def pool (N : ℕ) : Finset ℕ :=
  (Ioc (lo N) (hi N)).filter (fun n => n.Prime ∧ N.Coprime n)

def volume (N : ℕ) : ℝ := ∑ p ∈ pool N, Real.log p

def revenue (N : ℕ) (w : Weight) : ℝ :=
  ∑ p ∈ pool N, Real.log p * divisorSum w (N-p)

def Price (k : ℕ) (w : Weight) := oddTotientMass (2^k) w

lemma mem_pool {N p : ℕ} : p ∈ pool N ↔
    (N < 100000*p ∧ 2*p ≤ N) ∧ p.Prime ∧ N.Coprime p := by
  rw [pool,mem_filter,core_mem]

lemma pool_lt {N p : ℕ} (hp : p ∈ pool N) : p < N := by
  have := (mem_pool.mp hp).1
  omega

lemma pool_subset (N : ℕ) : pool N ⊆ primeInputs N := by
  intro p hp
  obtain ⟨_,hpr,hcp⟩ := mem_pool.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (pool_lt hp),hpr,hpr.coprime_iff_not_dvd.mp hcp.symm⟩

end BB.WinCount
end

end

/- CountKernel -/
section

/-!
Prime reflection at level 0.625, with a fixed upper cutoff.
Adapted from WeakChenLi2026S2SieveLower/CentralCount.lean at Goldbach-Proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0), in turn from
logtrusoul's RoughSemiprimeJointTenth/CentralCount.lean at Goldbach-Proofs
535756d182695a46dcc52db63def774131db933d (Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace BB.WinCount
open Wang2.Pack (Weight Capped assess save clean clean_apply)
open BB.WinBlocks

variable {k L n d p : ℕ} {w : Weight}

private lemma price_sum (h : Site k L) (hw : Wang2.Pack.Unit L w) :
    Price k w = ∑ d ∈ Icc 1 (2^k), w d / d.totient := by
  refine sum_subset (filter_subset Odd (Icc 1 (2^k : ℕ))) fun d hd hn => ?_
  have he : w d = 0 := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨hd,hw.odd h.even d hh⟩)
  rw [he,zero_div]

private lemma pool_unit [R6Large (2^k)] (s : Site k L) (hw : Capped (2^k) 0.625 w)
    (hp : p ∈ pool L) (hd : w d ≠ 0) : p.Coprime d := by
  have h₀ := r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have he := ((h₀.times h₀).times h₀).times (hw d hd)
  have hu : 64*64*64*d ≤ 2^k := by
    exact_mod_cast (he.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
  obtain ⟨hh,ht,_⟩ := mem_pool.mp hp
  have := s.low
  exact ht.coprime_iff_not_dvd.mpr (fun hv => by
    have := Nat.le_of_dvd (Wang2.Pack.pos hd) hv
    omega)

private lemma kernel_reflection (h : Site k L) (hw : Wang2.Pack.Unit L w) (hn : n < L)
    (hu : ∀ d, w d ≠ 0 → n.Coprime d) :
    assess (2^k) w (fun d => hbKernel L d n) = divisorSum w (L-n) - Price k w := by
  unfold assess hbKernel
  simp only [mul_sub,sum_sub_distrib]
  rw [Wang2.Count.residue (k:=k) ⟨h.even,h.low,h.high,h.big⟩ w hn,price_sum h hw]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : w d = 0
  · simp [hd]
  rw [ite_eq_left (hu d hd),div_eq_mul_inv]

private lemma pool_sum (s : Site k L) (d : ℕ) :
    hbCentered L d (core L (clean L thetaWeight)) =
      ∑ p ∈ pool L, Real.log p * hbKernel L d p := by
  have he : pool L ⊆ (Ico 1 L).filter Odd := by
    intro p hp
    obtain ⟨_,hh,hu⟩ := mem_pool.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.pos,pool_lt hp⟩,
      Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hu.symm)⟩
  have ht (n : ℕ) :
      core L (clean L thetaWeight) n = if n ∈ pool L then Real.log n else 0 := by
    simp only [core,cut_apply,clean_apply,theta_apply,pool,lo,hi,mem_filter]
    split_ifs <;> tauto
  have hf : ((Ico 1 L).filter Odd).filter (· ∈ pool L) = pool L := by
    ext n;rw [mem_filter,and_iff_right_iff_imp];exact fun h => he h
  simp only [hbCentered,ht,ite_mul,zero_mul,← sum_filter,hf]

lemma pool_price [R6Large (2^k)] (s : Site k L) (hw : Wang2.Pack.Unit L w)
    (hc : Capped (2^k) 0.625 w) :
    probe (2^k) L w (clean L thetaWeight) = revenue L w - volume L * Price k w := by
  simp only [probe,action,assess,pool_sum s,mul_sum]
  rw [sum_comm,revenue,volume,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sub,← kernel_reflection s hw (pool_lt hp) (fun d hd => pool_unit s hc hp hd),
    assess,mul_sum]
  exact sum_congr rfl fun d _ => by ring

end BB.WinCount
end
end

/- HBLine -/
section

/-!
Assemble the two dyadic branches at a fixed pair of label bins.
The normalization and triangle inequality follow the approach in
WeakChenLi2026S2SieveLower.CentralCount (local alias
PortWangSieveS2SecondCutoffBaseLower.CentralCount), Goldbach-Proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
-/

open Filter Finset Goldbach.Dyadic2k.HighModulus WangSieve
open Wang2.Pack (Weight assess clean Small Capped save)
open BB.WinBlocks
open scoped Classical
noncomputable section
namespace BB.WinCount

theorem theta_split (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.WinRates.Contract)
    (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ hi lo : Weight,
      BB.WinPack.Ready k N J hi → Wang2.Pack.Unit N lo → Small 1 lo →
      Capped (2^k) 0.49501 lo →
      |probe (2^k) N (hi+lo) (clean N thetaWeight)| ≤ save (2^k) a := by
  filter_upwards [theta_saving hgrh hGood J (a+1),theta_low hgrh (a+1),
    logs.eventually_ge_atTop 2] with k hh hl he N h x y hx hu hs hc
  have hadd : probe (2^k) N (x+y) (clean N thetaWeight) =
      probe (2^k) N x (clean N thetaWeight) + probe (2^k) N y (clean N thetaWeight) := by
    simp only [probe,action,assess,add_apply,add_mul,sum_add_distrib]
  rw [hadd]
  exact (abs_add_le ..).trans ((add_le_add (hh N h x hx) (hl N h y hu hs hc)).trans
    (save_join he a))

end BB.WinCount
end
end

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveSbbSameBandPairLowerPremise/BBFinal.lean
Half-window endpoint and its prime sum at the new spectral level. -/
/- CountVolume -/
section

/-!
Lower bound for the logarithmic prime volume in the shortened prime window
`(N / 100000, 1 * N / 2]`. Adapted from
`Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CountVolume`
(Goldbach-Proofs `64cc7901a8629e7d3865e45143b165b6924d9e6c`, Apache-2.0),
where the logarithmic cost of primes dividing the target follows logtrusoul,
`PortWangSieveS1BaseCountLowerPremise/Prefixes.lean`, Goldbach-Proofs,
commit `535756d182695a46dcc52db63def774131db933d`, Apache-2.0.
-/

open Finset Filter Real Chebyshev
open scoped Topology
noncomputable section
namespace BB.WinCount

private lemma union_log (A B : Finset ℕ) :
    ∑ p ∈ A ∪ B, log p ≤ (∑ p ∈ A, log p) + ∑ p ∈ B, log p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => Real.log_natCast_nonneg p)

private lemma pool_cover {N : ℕ} (hN : 0 < N) :
    Nat.primesLE ⌊(1 : ℝ) * (N : ℝ) / 2⌋₊ ⊆
      pool N ∪ Nat.primesLE ⌊(N : ℝ) / 100000⌋₊ ∪ N.primeFactors := by
  intro p hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases hd : p ∣ N
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hd, hN.ne'⟩)
  have hhi : 2 * p ≤ 1 * N := by
    have h1 : (p : ℝ) ≤ (1 : ℝ) * (N : ℝ) / 2 :=
      (Nat.le_floor_iff (by positivity)).mp hle
    have h2 : (p : ℝ) * 2 ≤ (1 : ℝ) * (N : ℝ) :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h1
    exact_mod_cast (by linarith : (2 : ℝ) * (p : ℝ) ≤ (1 : ℝ) * (N : ℝ))
  refine mem_union_left _ ?_
  by_cases hv : N < 100000 * p
  · exact mem_union_left _ (mem_pool.mpr ⟨⟨hv, by simpa using hhi⟩, hpr, (hpr.coprime_iff_not_dvd.mpr hd).symm⟩)
  refine mem_union_right _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hpr⟩)
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact_mod_cast le_of_not_gt hv

private lemma volume_floor {N : ℕ} (hN : 0 < N) :
    theta ((1 : ℝ) * (N : ℝ) / 2) ≤
      volume N + theta ((N : ℝ) / 100000) + log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have hdiv : ∑ p ∈ N.primeFactors, log p ≤ log N := by
    rw [← log_prod (fun p h => (hp p h).ne')]
    exact log_le_log (prod_pos hp)
      (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE]
  refine (sum_le_sum_of_subset_of_nonneg (pool_cover hN)
    (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
  exact (union_log _ _).trans (add_le_add (union_log _ _) hdiv)

theorem volume_lower {c : ℝ} (hc : c < 1/2 - 1/100000) :
    ∀ᶠ N : ℕ in Filter.atTop, c * (N : ℝ) ≤ volume N := by
  have hc' : c < 1 * ((1 : ℝ) / 2) - 1 / (100000 : ℝ) - 0 := by linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hb := tendsto_theta_div_atTop.comp
    ((hn.const_mul_atTop (by norm_num : (0 : ℝ) < 1)).atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
  have hf := tendsto_theta_div_atTop.comp
    (hn.atTop_div_const (by norm_num : (0 : ℝ) < 100000))
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hn
  have h := ((hb.mul_const ((1 : ℝ) / 2)).sub (hf.div_const (100000 : ℝ))).sub he
  filter_upwards [h.eventually (eventually_gt_nhds hc'), eventually_gt_atTop (0 : ℕ)] with N hN hpos_nat
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hpos_nat
  change c < theta ((1 : ℝ) * (N : ℝ) / 2) / ((1 : ℝ) * (N : ℝ) / 2) * (1 / 2) -
    theta ((N : ℝ) / 100000) / ((N : ℝ) / 100000) / 100000 - log N / N at hN
  have hhi : theta ((1 : ℝ) * (N : ℝ) / 2) / ((1 : ℝ) * (N : ℝ) / 2) * (1 / 2) =
      theta ((1 : ℝ) * (N : ℝ) / 2) / N := by field_simp
  have hlo : theta ((N : ℝ) / 100000) / ((N : ℝ) / 100000) / 100000 =
      theta ((N : ℝ) / 100000) / N := by field_simp
  rw [hhi, hlo, ← sub_div, ← sub_div, lt_div_iff₀ hpos] at hN
  linarith only [hN, volume_floor hpos_nat]

end BB.WinCount
end
end
